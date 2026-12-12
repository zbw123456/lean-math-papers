#!/usr/bin/env python3
"""Confirm that the proof-route audit rejects deliberate violations.

Only temporary copies of the audit are changed; accepted Lean sources are never
modified. A failed Lean command alone is insufficient: the expected rejection
message must also occur (missing imports or syntax errors do not count).
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def single_route(code: str) -> str:
    """Prune literal table rows only when the Lean code already selects a single name.

    The filter and all matching entries, including repeated names, stay in the
    generated test. Unknown Lean syntax falls back to the full input verbatim.
    """
    start = "  let routes : Array (Name × Array Name) := #[\n"
    if code.count(start) != 1:
        return code
    head, tail = code.split(start)
    selector = re.search(r"(?m)^  for \(name, required\) in routes\.filter \(fun row => row\.1 == `([\w.']+)\) do$", tail)
    if selector is None or tail[:selector.start()].count("]\n  for ") or not tail[:selector.start()].endswith("]\n"):
        return code
    table = tail[:selector.start()-2]
    # Recognise only names, literal name quotations and the six local name aliases.
    ident = r"[\w.?!']+"
    entry = rf"(?:localName )?`{ident}|cn|grid|euler|lists|per|gi"
    row = re.compile(rf"    \(`({ident}), #\[(?:(?:{entry})(?:,\s*(?:{entry}))*)?\]\)")
    matches = list(row.finditer(table))
    if not matches or ",\n".join(x[0] for x in matches) != table:
        return code
    kept = [x[0] for x in matches if x[1] == selector[1]]
    if not kept:
        return code
    return head + start + ",\n".join(kept) + "]\n" + tail[selector.start():]


class SharedRouteChecks:
    """Compile the identical collector once and run each literal mutation separately."""

    command = "open Lean in\nrun_cmd do\n"
    table = "  let routes : Array (Name × Array Name) := #["
    loop = "  for (name, required) in routes do\n"
    filtered = re.compile(r"\n  for \(name, required\) in routes\.filter \(fun row => row\.1 == `([\w.']+)\) do\n")

    def __init__(self, final):
        self.prefix = None
        if any(final.count(marker) != 1 for marker in (self.command, self.table, self.loop)):
            return
        imports, rest = final.split(self.command)
        intro, rest = rest.split(self.table)
        _, self.body = rest.split(self.loop)
        env = "  let env ← getEnv\n"
        name = "  let localName := fun n : Name => `MathPapers.Combinatorics ++ n\n"
        if not intro.startswith(env + name):
            return
        # The remaining local aliases only build the literal dependency rows.
        if not all(re.fullmatch(r"  let \w+ := (?:localName )?`[\w.']+", line)
                   for line in intro[len(env + name):].splitlines()):
            return
        self.declare = imports + ("open Lean in\nprivate def checkFixture (target : Name) "
            "(routes : Array (Name × Array Name)) : Elab.Command.CommandElabM Unit := do\n") + env + name
        self.declare += self.loop.replace("in routes do", "in routes.filter (fun row => row.1 == target) do") + self.body
        self.prefix = imports + self.command + intro + self.table
        self.names = intro[len(env):]

    def command_for(self, case):
        label, code, expected = case
        if self.prefix is None or not expected.startswith("Alon route omits required helper: "):
            return None
        focused = single_route(code)
        if focused == code or not focused.startswith(self.prefix) or not focused.endswith(self.body):
            return None
        middle = focused[len(self.prefix):-len(self.body)]
        match = self.filtered.search(middle)
        if match is None or match.end() != len(middle) or not middle[:match.start()].endswith("]"):
            return None
        rows = self.table + middle[:match.start()]
        bindings = []
        needed = rows
        for line in reversed(self.names.splitlines()):
            name = line.split()[1]
            if re.search(r"(?<![`\w.])" + name + r"\b", needed):
                bindings.append(line)
                needed += "\n" + line.split(":=", 1)[1]
        return self.command + "".join(line + "\n" for line in reversed(bindings)) + rows + "\n  checkFixture `" + match[1] + " routes\n"

    def groups(self, cases, original):
        group = []
        for case in cases:
            if case[1] in original:
                raise RuntimeError(f"Control {case[0]} did not change the audit")
            command = self.command_for(case)
            if command is None or len(group) == 16:
                if group:
                    yield group
                    group = []
            if command is None:
                yield [(case, None)]
            else:
                group.append((case, command))
        if group:
            yield group

    @staticmethod
    def results(proc, path, markers):
        errors = {}
        for line in proc.stdout.splitlines():
            record = json.loads(line)
            if record["severity"] != "error":
                continue
            pos = record["pos"]
            if Path(record["fileName"]).resolve() != path.resolve() or pos["column"] != 0:
                raise RuntimeError(f"Unexpected Lean diagnostic in {path.name}: {line}")
            errors.setdefault(pos["line"], []).append(record["data"])
        expected = {line: [case[2]] for line, case in markers.items()}
        if proc.returncode != 1 or errors != expected:
            raise RuntimeError(f"Incorrect individual rejections in {path.name}:\n{proc.stdout}")
        return [f"ALON_NEGATIVE_CONTROL_OK {case[0]}: {case[2]}" for case in markers.values()]

    def reject(self, group, temp, single):
        if len(group) == 1:
            return [single(group[0][0])]
        path = Path(temp) / ("group_" + group[0][0][0] + ".lean")
        pieces = [self.declare.rstrip() + "\n\n"]
        line = pieces[0].count("\n") + 1
        markers = {}
        for case, command in group:
            # Lean attaches a run_cmd exception to the keyword at column zero.
            markers[line+1] = case
            pieces.append(command + "\n")
            line += pieces[-1].count("\n")
        path.write_text("".join(pieces))
        proc = subprocess.run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
                               "--json", str(path)], cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return self.results(proc, path, markers)


def main() -> None:
    source = (ROOT / "scripts/CheckAlonDependencies.lean").read_text()
    cases = [
        ("additive_import",
         "import Mathlib.Combinatorics.Additive.CauchyDavenport\n" + source,
         "Unexpected additive-combinatorics import"),
        ("earlier_local_bound", source.replace(
            "`MathPapers.Combinatorics.AlonRestricted.restricted_sum_card_lower_bound,",
            "`MathPapers.Combinatorics.Alon.cauchy_davenport_polynomial,", 1),
         "Theorem 4.1 must not use the earlier Cauchy-Davenport proof"),
        ("missing_vandermonde_application", source.replace(
            "`MathPapers.Combinatorics.AlonDistinct.distinct_sum_card_lower_bound,",
            "`MathPapers.Combinatorics.AlonRestricted.theorem_4_1,", 1),
         "Proposition 4.2 does not reach its required helper"),
        ("missing_coefficient_derivation", source.replace(
            "`MathPapers.Combinatorics.AlonVandermonde.vandermonde_coeff_identity,",
            "`MathPapers.Combinatorics.AlonVandermonde.linearSum_pow_coeff,", 1),
         "Vandermonde coefficient proof does not reach its required helper"),
        ("missing_binary_reduction", source.replace(
            "let binaryRoots := #[`MathPapers.Combinatorics.AlonErdosHeilbronn.bound_of_small_card]",
            "let binaryRoots := #[`MathPapers.Combinatorics.AlonDistinct.proposition_4_2]", 1),
         "Theorem 4.3 does not reach its required binary reduction"),
        ("missing_saturation", source.replace(
            "`MathPapers.Combinatorics.AlonErdosHeilbronn.erdos_heilbronn,",
            "`MathPapers.Combinatorics.AlonErdosHeilbronn.bound_of_small_card,", 1),
         "Theorem 4.3 does not reach its saturation helper"),
        ("missing_general_family_reduction", source.replace(
            "let generalRoots := #[`MathPapers.Combinatorics.AlonGeneral.bound_of_small_profile]",
            "let generalRoots := #[`MathPapers.Combinatorics.AlonDistinct.proposition_4_2]", 1),
         "Theorem 4.5 does not reach its family reduction helper"),
        ("missing_profile_shrinking", source.replace(
            "`MathPapers.Combinatorics.AlonGeneral.saturated_eq_univ_of_profile,",
            "`MathPapers.Combinatorics.AlonGeneral.bound_of_small_profile,", 1),
         "Theorem 4.5 does not reach its profile shrinking helper"),
        ("missing_greedy_profile", source.replace(
            "`MathPapers.Combinatorics.AlonGeneral.greedy_sum_bound,",
            "`MathPapers.Combinatorics.AlonGeneral.bound_of_profile,", 1),
         "Theorem 4.5 does not reach its greedy profile helper"),
        ("missing_constant_family_specialization", source.replace(
            "let fixedRoots := #[`MathPapers.Combinatorics.AlonFixed.bound_of_le_card]",
            "let fixedRoots := #[`MathPapers.Combinatorics.AlonGeneral.theorem_4_5]", 1),
         "Theorem 4.6 does not reach its constant-family specialization"),
        ("missing_selection_size_boundary", source.replace(
            "`MathPapers.Combinatorics.AlonFixed.fixed_cardinality_bound,",
            "`MathPapers.Combinatorics.AlonFixed.bound_of_le_card,", 1),
         "Theorem 4.6 does not reach its selection-size boundary helper"),
        ("missing_product_restriction", source.replace(
            "let productRoots := #[`MathPapers.Combinatorics.AlonProduct.polynomial_bound,",
            "let productRoots := #[`MathPapers.Combinatorics.AlonRestricted.theorem_4_1,", 1),
         "Proposition 4.7 does not reach its restriction-polynomial helper"),
        ("wrong_local_product_route", source.replace(
            "let productRoots := #[`MathPapers.Combinatorics.AlonProduct.polynomial_bound,",
            "let productRoots := #[`MathPapers.Combinatorics.AlonGeneral.theorem_4_5,", 1),
         "Proposition 4.7 must use Theorem 4.1 directly, not another local sumset bound"),
        ("missing_product_coefficient_extraction", source.replace(
            "let productCoefficientRoots := #[`MathPapers.Combinatorics.AlonProduct.productRestriction_coeff]",
            "let productCoefficientRoots := #[`MathPapers.Combinatorics.AlonVandermonde.linearSum_pow_coeff]", 1),
         "Proposition 4.7 does not reach its coefficient extraction helper"),
        ("missing_product_saturation", source.replace(
            "let productSaturatedRoots := #[`MathPapers.Combinatorics.AlonProduct.saturated_eq_univ]",
            "let productSaturatedRoots := #[`MathPapers.Combinatorics.AlonProduct.bound_of_small_cards]", 1),
         "Proposition 4.7 does not reach its saturation helper"),
        ("missing_product_small_side", source.replace(
            "`MathPapers.Combinatorics.AlonProduct.product_restricted_sum_bound,",
            "`MathPapers.Combinatorics.AlonProduct.saturated_eq_univ,", 1),
         "Proposition 4.7 does not reach its small-side boundary helper"),
        ("missing_sharp_interval", source.replace(
            "let upperRoot := `MathPapers.Combinatorics.AlonSharp.initial_upper_bound",
            "let upperRoot := `MathPapers.Combinatorics.AlonSharp.lift_sum_bounds", 1),
         "Sharpness proof omits the integer interval"),
        ("lower_bound_only_as_sharpness", source.replace(
            "let sharpRoots := #[`MathPapers.Combinatorics.AlonSharp.initial_exact,",
            "let sharpRoots := #[`MathPapers.Combinatorics.AlonGeneral.theorem_4_5,", 1),
         "Sharpness proof omits descending rearrangement"),
        ("missing_critical_complement", source.replace(
            "let criticalProductRoot := `MathPapers.Combinatorics.AlonProductSharp.critical_pair",
            "let criticalProductRoot := `MathPapers.Combinatorics.AlonProductSharp.progression_exact", 1),
         "Product sharpness omits critical reflected complement"),
        ("missing_product_size_ranges", source.replace(
            "let allProductSizesRoot := `MathPapers.Combinatorics.AlonProductSharp.exists_extremal_pair",
            "let allProductSizesRoot := `MathPapers.Combinatorics.AlonProductSharp.critical_pair", 1),
         "Product sharpness omits all three size ranges"),
        ("missing_product_exceptions", source.replace(
            "let productRangeRoot := `MathPapers.Combinatorics.AlonProductSharp.proposition_4_7_sharp_iff",
            "let productRangeRoot := `MathPapers.Combinatorics.AlonProductSharp.exists_extremal_pair", 1),
         "Product sharpness omits necessity of size exceptions"),
        ("missing_hopf_coefficient", source.replace(
            "let hopfCoeffRoot := `MathPapers.Combinatorics.AlonHopfStiefel.grid_top_coeff_ne_zero",
            "let hopfCoeffRoot := `MathPapers.Combinatorics.Alon.sumPolynomial_top_coeff", 1),
         "Theorem 5.1 omits binomial coefficient in characteristic p"),
        ("wrong_hopf_sumset_route", source.replace(
            "let hopfFieldRoot := `MathPapers.Combinatorics.AlonHopfStiefel.field_sum_bound",
            "let hopfFieldRoot := `MathPapers.Combinatorics.Alon.cauchy_davenport_polynomial", 1),
         "Theorem 5.1 uses an earlier local sumset bound"),
        ("missing_finite_field_model", source.replace(
            "let finiteVectorRoot := `MathPapers.Combinatorics.AlonVector.finite_dimensional_bound",
            "let finiteVectorRoot := `MathPapers.Combinatorics.AlonHopfStiefel.field_sum_bound", 1),
         "Theorem 5.1 omits finite field identification"),
        ("missing_finite_span", source.replace(
            "let vectorPaperRoot := `MathPapers.Combinatorics.AlonVector.theorem_5_1",
            "let vectorPaperRoot := `MathPapers.Combinatorics.AlonVector.finite_dimensional_bound", 1),
         "Theorem 5.1 omits finite span reduction"),
        ("missing_digit_upper_split", source.replace(
            "let digitUpper := `MathPapers.Combinatorics.AlonDigit.sum_subset_initial",
            "let digitUpper := `MathPapers.Combinatorics.AlonDigit.split_value_add", 1),
         "Digit sharpness omits upper inclusion via a bounded no-carry split"),
        ("missing_digit_lower_witness", source.replace(
            "let digitLower := `MathPapers.Combinatorics.AlonDigit.initial_subset_sum",
            "let digitLower := `MathPapers.Combinatorics.AlonDigit.digits_add_of_no_carry", 1),
         "Digit sharpness omits summands for every target index"),
        ("one_inclusion_as_equality", source.replace(
            "let digitExact := `MathPapers.Combinatorics.AlonDigit.initial_add_initial",
            "let digitExact := `MathPapers.Combinatorics.AlonDigit.sum_subset_initial", 1),
         "Digit sharpness omits both set inclusions"),
        ("lower_bound_as_ambient_minimum", source.replace(
            "let digitMinimum := `MathPapers.Combinatorics.AlonDigit.minimum_for_inputs",
            "let digitMinimum := `MathPapers.Combinatorics.AlonVector.vector_space_sum_bound", 1),
         "Digit sharpness omits attainment in the original ambient space"),
    ]
    graph = (ROOT / "scripts/CheckAlonGraphDependencies.lean").read_text()
    for label, root, old, replacement, reason in [
        ("missing_graph_coefficient", "coeff", "graphPolynomial_coeff", "vertexProduct_degree_le", "squarefree coefficient"),
        ("missing_graph_boolean_grid", "grid", "boolean_nonzero", "graphPolynomial_coeff", "Boolean Nullstellensatz"),
        ("missing_graph_fermat_test", "modular", "graphPolynomial_eval_ne_zero_iff", "originProduct_eval", "modular degree test"),
        ("divisibility_without_regular_subgraph", "paper", "theorem_6_1", "exists_divisible_selection",
         "regular subgraph on the selected endpoints"),
    ]:
        old_line = f"let {root} := localName `{old}"
        new_line = f"let {root} := localName `{replacement}"
        cases.append((label, graph.replace(old_line, new_line, 1), f"Alon 6.1 omits {reason}"))
    probe = graph.replace("open Lean in", "theorem AuditProbe.existsRegularSubgraph : True := True.intro\n"
                          "theorem AuditProbe.wrapper : True := AuditProbe.existsRegularSubgraph\n\nopen Lean in", 1)
    cases.append(("external_graph_dependency", probe.replace("let paper := localName `theorem_6_1",
                  "let paper := `AuditProbe.wrapper", 1), "External regular-subgraph dependency in Alon 6.1"))
    clique = (ROOT / "scripts/CheckAlonCliqueDependencies.lean").read_text()
    clique_cases = []
    for label, root, old, replacement, reason in [
        ("missing_clique_regroup", "regroup", "inclusionPolynomial_regroup", "signed_powerset_sum",
         "regrouping by containing cliques"),
        ("missing_clique_degree", "degree", "power_degree_lt", "extensionCount_zero",
         "zero extension counts above order d"),
        ("missing_clique_coefficient", "coeff", "cliquePolynomial_coeff", "power_degree_lt", "full squarefree coefficient"),
        ("missing_clique_grid", "grid", "boolean_nonzero", "cliquePolynomial_coeff", "Boolean Nullstellensatz"),
        ("missing_clique_fermat", "modular", "cliquePolynomial_eval_ne_zero_iff", "inclusionPolynomial_eval",
         "Fermat and the origin"),
    ]:
        code = clique.replace(f"let {root} := own `{old}", f"let {root} := own `{replacement}", 1)
        clique_cases.append((label, code, f"Alon 6.2 omits {reason}"))
    probe = clique.replace("open Lean in", "theorem SimpleGraph.AuditProbe.importedResult : True := True.intro\n"
                           "theorem AuditProbe.wrapper : True := SimpleGraph.AuditProbe.importedResult\n\nopen Lean in", 1)
    clique_cases.append(("external_clique_dependency", probe.replace("let paper := own `proposition_6_2",
                         "let paper := `AuditProbe.wrapper", 1), "External graph result outside the clique interface in 6.2"))
    cases = clique_cases + cases
    print("Clique audit source SHA-256:", hashlib.sha256(clique.encode()).hexdigest(), flush=True)
    print("Graph audit source SHA-256:", hashlib.sha256(graph.encode()).hexdigest(), flush=True)
    print("Audit source SHA-256:", hashlib.sha256(source.encode()).hexdigest(), flush=True)
    cube = (ROOT / "scripts/CheckAlonCubeDependencies.lean").read_text()
    cube_cases = []
    for label, root, old, replacement, reason in [
        ("missing_cube_reflection", "reduction", "cover_at_origin", "flip_vertex", "coordinate reflection of the cover"),
        ("missing_cube_origin", "atZero", "coverPolynomial_eval_zero", "factorProduct_at_origin", "cancellation at the origin"),
        ("missing_cube_coefficient", "coeff", "coverPolynomial_coeff", "factorProduct_degree_le", "squarefree coefficient"),
        ("missing_cube_grid", "grid", "boolean_nonzero", "coverPolynomial_coeff", "Boolean Nullstellensatz"),
        ("missing_cube_vanishing", "vanish", "coverPolynomial_vanishes", "factorProduct_at_origin", "vanishing at every vertex"),
        ("missing_cube_construction", "minimum", "least_cover_size", "theorem_6_3", "attained minimum"),
    ]:
        code = cube.replace(f"let {root} := own `{old}", f"let {root} := own `{replacement}", 1)
        cube_cases.append((label, code, f"Alon 6.3 omits {reason}"))
    probe = cube.replace("open Lean in", "theorem AuditProbe.existsHyperplaneCover : True := True.intro\n"
                         "theorem AuditProbe.wrapper : True := AuditProbe.existsHyperplaneCover\n\nopen Lean in", 1)
    cube_cases.append(("external_cube_dependency", probe.replace("let paper := own `theorem_6_3",
                       "let paper := `AuditProbe.wrapper", 1), "External hyperplane covering dependency in Alon 6.3"))
    cases = cube_cases + cases
    print("Cube audit source SHA-256:", hashlib.sha256(cube.encode()).hexdigest(), flush=True)
    tarsi = (ROOT / "scripts/CheckAlonTarsiDependencies.lean").read_text()
    tarsi_cases = []
    for label, root, old, replacement, reason in [
        ("missing_tarsi_expansion", "expansion", "orientation_expansion", "product_variables", "signed expansion over edge subsets"),
        ("missing_tarsi_balance", "balance", "flipped_exponent_eq_iff", "exponentVector_apply", "balanced flipped edges"),
        ("missing_tarsi_coefficient", "coefficient", "orientation_coefficient", "eulerian_sign_sum", "Eulerian parity coefficient"),
        ("missing_tarsi_order_sign", "ordered", "ordered_coefficient", "orientation_coefficient", "vertex-order sign"),
        ("missing_tarsi_grid", "lists", "list_coloring", "orientation_coefficient", "list grid and proper coloring"),
    ]:
        code = tarsi.replace(f"let {root} := own `{old}", f"let {root} := own `{replacement}", 1)
        tarsi_cases.append((label, code, f"Alon 7.2 omits {reason}"))
    probe = tarsi.replace("open Lean in", "theorem AuditProbe.existsListColoring : True := True.intro\n"
                          "theorem AuditProbe.wrapper : True := AuditProbe.existsListColoring\n\nopen Lean in", 1)
    tarsi_cases.append(("external_tarsi_dependency", probe.replace("let paper := own `theorem_7_2",
                        "let paper := `AuditProbe.wrapper", 1), "External list-coloring dependency in Alon 7.2"))
    cases = tarsi_cases + cases
    print("Alon–Tarsi audit source SHA-256:", hashlib.sha256(tarsi.encode()).hexdigest(), flush=True)
    final = (ROOT / "scripts/CheckAlonFinalDependencies.lean").read_text()
    # Replace the root, preserving the required transitive helper for that row.
    for label, old, weaker, missing in [
        ("subring_descent", "AlonFoundations.theorem_1_1", "AlonFoundations.finite_selection", "MonomialOrder.div"),
        ("cycle_parity", "AlonCycleTriangle.theorem_7_3", "AlonTarsi.list_coloring", "AlonCycleTriangle.canonical_minima"),
        ("plane_subgraphs", "PlanarDualColoring.theorem_7_4", "ColoringApplications.orientation_of_sparse",
         "PlanarDualColoring.map_plane_dual"),
        ("cubic_planar_sign", "PlanarColorSigns.corollary_7_5_of_four_faces", "CubicEdgeColoring.signed_grid_coefficient",
         "PlanarColorSigns.tait_iff_four_faces"),
        ("zero_sum_permanent", "AlonZeroSum.proposition_8_2", "AlonZeroSum.constant_block", "AlonPermanent.lemma_8_1"),
        ("clique_ideal_converse", "AlonCliqueColor.theorem_9_2", "AlonCliqueColor.sorted_cliqueProduct",
         "AlonCliqueColor.complete_finite"),
        ("universal_four_color_bridge", "PlaneFourColorBridge.corollary_7_5_from_universal_4ct",
         "PlanarColorSigns.corollary_7_5_of_four_faces", "PlaneFourColorBridge.no_primal_bridge_of_vertex_deletion"),
        ("composite_zero_sum", "AlonCompositeZeroSum.f_one", "AlonCompositeZeroSum.prime_sequence",
         "AlonCompositeZeroSum.mul_sequence"),
        ("regular_search_witness", "AlonGraphSearch.findRegular_correct", "AlonGraph.theorem_6_1",
         "AlonSearch.findWitness_complete"),
        ("edge_search_enumeration", "AlonGraphSearch.findPlaneEdges", "AlonSearch.gridPoints",
         "AlonGraphSearch.findColor"),
        ("edge_search_completeness", "AlonGraphSearch.findPlaneEdges_correct", "AlonSearch.findWitness_sound",
         "AlonGraphSearch.findColor_correct"),
        ("bkw_reference_construction", "BKWReference.reference_proper", "BKWReference.closure_closed",
         "BKWReference.extend_proper"),
        ("bkw_absorbing_matching", "BKWKernel.kernel_spec", "BKWKernel.proposals_absorb",
         "BKWKernel.restore_loser"),
        ("bkw_polynomial_implementation", "BKWAlgorithm.solve_correct", "BKWListColoring.color_correct",
         "BKWAlgorithm.solve_eq_color"),
        ("bkw_whole_program_time", "BKWAlgorithm.time_bound", "BKWMachine.visits_le",
         "BKWAlgorithm.execute"),
        ("bkw3_matching_bids", "BKWTightMatching.lemma_3_1", "BKWTightMatching.initial_valid",
         "BKWTightMatching.auction_spec"),
        ("bkw3_minimal_hall_block", "BKWHallBlock.lemma_3_1_minimal", "BKWTightMatching.lemma_3_1",
         "BKWHallBlock.block_spec"),
        ("bkw3_local_degree", "BKWLocalRank.ranks_good", "BKWLocalRank.demand_mono",
         "BKWHallBlock.lemma_3_1_minimal"),
        ("bkw3_executable", "BKWTheoremThree.solve", "BKWHallTime.hallRows", "BKWRankTime.rankRows"),
        ("bkw3_list_assignment", "BKWTheoremThree.theorem_3", "BKWLocalRank.ranks_good",
         "BKWVariableLists.paint_correct"),
        ("bkw3_full_cost", "BKWTheoremThree.time_bound", "BKWMatchingTime.charges_le",
         "BKWTheoremThree.execute"),
        ("bkw_weighted_budget", "BKWMultipleRounds.theorem_1", "BKWDemand.weighted_drop",
         "BKWDemand.feasible_after"),
        ("bkw_uniform_demand", "BKWMultipleRounds.corollary_1_1", "BKWDemand.decrease_le",
         "BKWMultipleRounds.theorem_1"),
        ("bkw_multiple_execution", "BKWMultiple.solve", "BKWMultipleRounds.lowerRows", "BKWMultipleRounds.paint"),
        ("bkw_multiple_local_degree", "BKWMultiple.theorem_3_multiple", "BKWLocalRank.ranks_good",
         "BKWMultipleRounds.corollary_1_1"),
        ("bkw_multiple_cost", "BKWMultiple.time_bound", "BKWMachine.visits_le", "BKWMultiple.execute"),
        ("bkw4_cut_gain", "BKWCut.greedyCut_correct", "BKWCut.badRows_mem", "BKWCut.flip_gain"),
        ("bkw4_decomposition", "BKWDecomposition.lemma_4_1", "BKWBipartitePart.remaining_demand",
         "BKWTheoremThree.theorem_3"),
        ("bkw4_cover", "BKWDecomposition.lemma_4_1_cover", "BKWGreedyEdges.bound_split",
         "BKWDecomposition.lemma_4_1"),
        ("bkw4_execution", "BKWShannon.solve", "BKWTheoremThree.solve", "BKWCut.improve"),
        ("bkw4_local_degrees", "BKWShannon.theorem_4", "BKWCut.greedyCut_correct", "BKWShannon.local_bound_le"),
        ("bkw4_shannon", "BKWShannon.shannon_list_bound", "BKWShannon.local_bound_le", "BKWShannon.theorem_4"),
        ("bkw4_clock", "BKWShannon.time_bound", "BKWTheoremThree.time_bound", "BKWShannon.execute"),
        ("bkw5_block", "BKWBlockSearch.isolate_block", "BKWBlockSearch.branchSet",
         "BKWVertexGraph.connected_insert"),
        ("bkw5_pair", "BKWBlockPair.nonseparating_pair", "BKWBlockPair.wedge_exists",
         "BKWBlockPair.erase_twin"),
        ("bkw5_vertex", "BKWVertexTheorem.theorem_5", "BKWVertexPaint.drain_correct",
         "BKWVertexTheorem.piece_correct"),
        ("bkw5_partition", "BKWTotalColoring.partition_correct", "BKWVertexGraph.component_spec",
         "BKWBlockColors.spread_sides"),
        ("bkw5_bipartite", "BKWTotalColoring.corollary_5_1", "BKWTheoremThree.theorem_3",
         "BKWTotalColoring.partition_correct"),
        ("bkw5_general", "BKWTotalColoring.corollary_5_2", "BKWShannon.theorem_4",
         "BKWTotalColoring.trim_card"),
        ("bkw5_uniform_bip", "BKWTotalColoring.bipartite_uniform", "BKWTotalColoring.uniform_vertices",
         "BKWTotalColoring.corollary_5_1"),
        ("bkw5_uniform_general", "BKWTotalColoring.shannon_uniform", "BKWShannon.shannon_list_bound",
         "BKWTotalColoring.corollary_5_2"),
        ("bkw5_execution", "BKWTotalTime.execute", "BKWTotalTime.edgesM",
         "BKWVertexTime.tableM"),
        ("bkw5_agreement", "BKWTotalTime.execute_value", "BKWVertexTheorem.table",
         "BKWTotalTime.execute"),
        ("bkw5_time", "BKWTotalTime.time_bound", "BKWTotalTime.cap_polynomial",
         "BKWTotalTime.execute"),
        ("bkw6_regular", "BKWRegularize.regular", "BKWRegularize.right_degree",
         "BKWRegularize.left_degree"),
        ("bkw6_single_cut", "BKWRegularize.single_cut", "BKWRegularize.right_degree",
         "BKWRegularize.cut_size"),
        ("bkw6_completion", "BKWSixCompletion.complete_regular", "BKWRegularize.regular",
         "BKWSixCompletion.complete_degree"),
        ("bkw6_ports", "BKWTuttePorts.extract_correct", "BKWTuttePorts.port_unique",
         "BKWTuttePorts.ports_together"),
        ("bkw6_subgraph", "BKWSixSubgraph.subgraph_correct", "BKWSixSubgraph.grow_spec",
         "BKWSixSubgraph.maximal_on_factor"),
        ("bkw6_leaves", "BKWSixLeaves.leaf_separation", "BKWSixLeaves.missing_diff",
         "BKWSixLeaves.separate_sources"),
        ("bkw6_finish", "BKWSixRemainder.finish_correct", "BKWSixRemainder.lists_suffice",
         "BKWShannon.theorem_4"),
        ("bkw6_colored_ports", "BKWSixEvenColor.colorPorts_correct", "BKWSixEvenColor.colorFactor_correct",
         "BKWTuttePorts.extract_correct"),
        ("bkw6_orientation", "BKWEvenOrientation.shore_degree", "BKWEvenOrientation.shore_sum",
         "BKWEvenOrientation.shore_bound"),
        ("bkw6_even_factor", "BKWEvenFactor.twoFactor_correct", "BKWEvenFactor.paint_correct",
         "BKWEvenFactor.select_factor"),
        ("bkw6_two", "BKWSixFactorColor.degree_two", "BKWSixCompletion.restrict_correct",
         "BKWSixFactorColor.degree_two_factor"),
        ("bkw6_even", "BKWSixEvenColor.even_correct", "BKWSixEvenColor.colorFactor_correct",
         "BKWEvenFactor.twoFactor_correct"),
        ("bkw6_bip", "BKWSixBoundary.bip_correct", "BKWSixBoundary.parallel_lower",
         "BKWTotalColoring.bipartite_uniform"),
        ("bkw6_two_time", "BKWSixEvenTime.two_time", "BKWSixEvenTime.full_polynomial",
         "BKWSixEvenTime.twoRun"),
        ("bkw6_even_time", "BKWSixEvenTime.even_time", "BKWSixEvenTime.two_time",
         "BKWSixEvenTime.evenRun"),
        ("bkw6_tutte", "BKWTutteMatching.tutte", "BKWTutteMatching.violator_mono",
         "BKWTutteMatching.exists_isTutteViolator"),
        ("bkw6_cut_count", "BKWTutteCuts.no_violator", "BKWTutteCuts.oneLabel",
         "BKWTutteCuts.budget_labels"),
        ("bkw6_weighted_ports", "BKWTutteGadget.has_matching", "BKWTutteGadget.weighted_degree",
         "BKWTutteCuts.no_violator"),
        ("bkw6_factor", "BKWTutteGadget.regular_factor", "BKWTuttePorts.extract_correct",
         "BKWTutteGadget.has_matching"),
        ("bkw6_bridgeless", "BKWRegularBridge.two_factor_completion", "BKWSixCompletion.complete_regular",
         "BKWRegularBridge.complete_oneBridge"),
        ("bkw6_glue", "BKWBridgeGlue.glue", "BKWBridgeGlue.sync",
         "BKWBridgeGlue.paste_correct"),
        ("bkw6_split", "BKWSixCutsInduction.reduce", "BKWBridgeGlue.glue",
         "BKWInducedTotal.lift_correct"),
        ("bkw6_cubic", "BKWTheoremSix.degree_three", "BKWSixCutsInduction.reduce",
         "BKWTheoremSix.cubic_core"),
        ("bkw6_all_degrees", "BKWTheoremSix.theorem_6", "BKWSixCutsInduction.at_least_four",
         "BKWTheoremSix.degree_three"),
        ("bkw6_matching_search", "BKWMatchingSearch.solve_correct", "BKWMatchingSearch.partner_end",
         "BKWMatchingSearch.prune_correct"),
        ("bkw6_factor_algorithm", "BKWFactorSearch.factor_correct", "BKWTutteGadget.regular_factor",
         "BKWMatchingSearch.solve_correct"),
        ("bkw6_cut_search", "BKWCutSearch.exhaustive", "BKWCutSearch.found",
         "BKWVertexGraph.component_connected"),
        ("bkw6_core_algorithm", "BKWCoreAlgorithm.solve_correct", "BKWSixEvenColor.colorFactor_correct",
         "BKWCoreAlgorithm.cubic_correct"),
        ("bkw6_algorithm", "BKWFullAlgorithm.algorithm_correct", "BKWCoreAlgorithm.solve_correct",
         "BKWCutSearch.exhaustive"),
        ("bkw6_protocol", "BKWQueryProgram.program_correct", "BKWFullAlgorithm.algorithm_correct",
         "BKWQueryProgram.eval_tree"),
        ("bkw6_query_width", "BKWQueryBudget.fits_tree", "BKWQueryClock.rows_bound",
         "BKWQueryBudget.fits_factor"),
        ("bkw6_clock", "BKWFullTime.end_to_end", "BKWQueryProgram.program_correct",
         "BKWFullTime.time_bound"),
        ("bkw6_drive", "BKWProtocolTime.drive_correct", "BKWQueryProgram.program_correct",
         "BKWProtocolTime.drive_id"),
        ("bkw6_time", "BKWProtocolTime.program_time", "BKWFullTime.time_bound",
         "BKWProtocolTime.tree_visits"),
        ("bkw7_half_bound", "BKWSevenThreshold.half_bound", "BKWSevenThreshold.q",
         "BKWSevenThreshold.row_spec"),
        ("bkw7_mad_degenerate", "BKWSevenDensity.mad_degenerate", "BKWSevenThreshold.q",
         "BKWSevenDensity.handshake"),
        ("bkw7_measure", "BKWSevenBalance.measure", "BKWSevenThreshold.q",
         "BKWSevenWeights.pointwise"),
        ("bkw7_prune_correct", "BKWSevenPrune.prune_correct", "BKWSevenThreshold.q",
         "BKWSevenAlternator.loss"),
        ("bkw7_search_correct", "BKWSevenSearch.search_correct", "BKWSevenThreshold.q",
         "BKWSevenPrune.prune_correct"),
        ("bkw7_batch_correct", "BKWSevenBatch.batch_correct", "BKWSevenThreshold.q",
         "BKWTheoremThree.theorem_3"),
        ("bkw7_four_lists", "BKWSevenFour.four_lists", "BKWSevenThreshold.q",
         "BKWSevenDiamond.exists_tile"),
        ("bkw7_theorem_7a_edges", "BKWTheoremSeven.theorem_7a_edges", "BKWSevenThreshold.q",
         "BKWSevenPeel.greedy_correct"),
        ("bkw7_theorem_7a_total", "BKWTheoremSeven.theorem_7a_total", "BKWSevenThreshold.q",
         "BKWSevenFour.four_lists"),
        ("bkw7_theorem_7b_edges", "BKWTheoremSeven.theorem_7b_edges", "BKWSevenThreshold.q",
         "BKWSevenAlgorithm.run_correct"),
        ("bkw7_theorem_7b_total", "BKWTheoremSeven.theorem_7b_total", "BKWSevenThreshold.q",
         "BKWSevenAlgorithm.run_correct"),
        ("bkw7_theorem_7_table", "BKWSevenChoice.theorem_7_table", "BKWSevenThreshold.q",
         "BKWTheoremSeven.theorem_7b_edges"),
        ("bkw7_walk_closed", "BKWSevenFaceWalks.walk_closed", "BKWSevenThreshold.q",
         "BKWSevenFaceWalks.flip_sign"),
        ("bkw7_restricted_euler", "BKWSevenEuler.restricted_euler", "BKWSevenThreshold.q",
         "BKWSevenEuler.deleted_injective"),
        ("bkw7_facial_bound", "BKWSevenGirth.facial_bound", "BKWSevenThreshold.q",
         "BKWSevenGirth.dense_cycle"),
        ("bkw7_nonnegative_mad", "BKWSevenSurface.nonnegative_mad", "BKWSevenThreshold.q",
         "BKWSevenSurface.drawing_faces"),
        ("bkw7_negative_mad", "BKWSevenSurface.negative_mad", "BKWSevenThreshold.q",
         "BKWSevenSurface.simple_count"),
        ("bkw7_corollary_7_1", "BKWSevenCorollaries.corollary_7_1", "BKWSevenThreshold.q",
         "BKWSevenSurface.nonnegative_mad"),
        ("bkw7_corollary_7_2", "BKWSevenCorollaries.corollary_7_2", "BKWSevenThreshold.q",
         "BKWSevenSurface.negative_mad"),
        ("bkw7_edge_time", "BKWSevenTime.edge_time", "BKWSevenThreshold.q",
         "BKWSevenTime.polynomial"),
        ("bkw7_total_time", "BKWSevenTime.total_time", "BKWSevenThreshold.q",
         "BKWSevenTime.polynomial"),
        ("bkw7_corollary_7_1_walks", "BKWSevenCycles.corollary_7_1_walks", "BKWSevenThreshold.q",
         "BKWSevenCycles.support_cycle"),
        ("bkw7_edge_agrees", "BKWSevenTime.edge_agrees", "BKWSevenThreshold.q",
         "BKWSevenTime.edgeRun"),
        ("bkw7_total_agrees", "BKWSevenTime.total_agrees", "BKWSevenThreshold.q",
         "BKWSevenTime.totalRun"),
        ("bkw8_paper_iff", "BKWEightConfigurations.paper_iff", "BKWSevenThreshold.q",
         "BKWEightConfigurations.three_alternator_subgraph"),
        ("bkw8_deleted_two_charge", "BKWEightEuler.deleted_two_charge", "BKWSevenThreshold.q",
         "BKWSevenSurface.nonnegative_mad"),
        ("bkw8_bipartite_charge", "BKWEightEuler.bipartite_charge", "BKWSevenThreshold.q",
         "BKWEightEuler.bipartite_girth"),
        ("bkw8_peel_result", "BKWEightMasters.peel_result", "BKWSevenThreshold.q",
         "BKWEightMasters.batch_capacity"),
        ("bkw8_peel_preserves", "BKWEightMasters.peel_preserves", "BKWSevenThreshold.q",
         "BKWEightMasters.accepts_mono"),
        ("bkw8_discharge", "BKWEightDischarge.discharge", "BKWSevenThreshold.q",
         "BKWEightEuler.deleted_two_charge"),
        ("bkw8_reach_iff", "BKWEightReach.reach_iff", "BKWSevenThreshold.q",
         "BKWEightReach.fill_closed"),
        ("bkw8_test_spec", "BKWEightCycles.test_spec", "BKWSevenThreshold.q",
         "BKWEightReach.reach_iff"),
        ("bkw8_find_sound", "BKWEightAlternating.find_sound", "BKWSevenThreshold.q",
         "BKWEightCycles.exact_of_minimal"),
        ("bkw8_ordinary_cycle", "BKWEightAlternating.ordinary_cycle", "BKWSevenThreshold.q",
         "BKWEightAlternating.parity"),
        ("bkw8_complete_without_light", "BKWEightAlternating.complete_without_light", "BKWSevenThreshold.q",
         "BKWEightAlternating.find_complete"),
        ("bkw8_search_sound", "BKWTheoremEight.search_sound", "BKWSevenThreshold.q",
         "BKWEightAlternating.find_sound"),
        ("bkw8_search_finds", "BKWTheoremEight.search_finds", "BKWSevenThreshold.q",
         "BKWEightMasters.peel_preserves"),
        ("bkw8_search_complete", "BKWTheoremEight.search_complete", "BKWSevenThreshold.q",
         "BKWEightDischarge.discharge"),
        ("bkw8_paper_theorem_8", "BKWTheoremEight.paper_theorem_8", "BKWSevenThreshold.q",
         "BKWTheoremEight.theorem_8"),
        ("bkw8_agrees", "BKWEightTime.agrees", "BKWSevenThreshold.q",
         "BKWEightTime.run"),
        ("bkw8_time_bound", "BKWEightTime.time_bound", "BKWSevenThreshold.q",
         "BKWEightTime.polynomial"),
        ("bkw9_compact_simple", "BKWNineRestriction.compact_simple", "BKWSevenThreshold.q",
         "BKWNineRestriction.incident_iff"),
        ("bkw9_compact_degree", "BKWNineRestriction.compact_degree", "BKWSevenThreshold.q",
         "BKWNineRestriction.mapped_degree"),
        ("bkw9_cycle_block", "BKWNineBlocks.cycle_block", "BKWSevenThreshold.q",
         "BKWNineBlocks.cycle_degree"),
        ("bkw9_alternator_block", "BKWNineBlocks.alternator_block", "BKWSevenThreshold.q",
         "BKWNineBlocks.exceptional_supply"),
        ("bkw9_lift_block", "BKWNineExtension.lift_block", "BKWSevenThreshold.q",
         "BKWNineRestriction.mapped_degree"),
        ("bkw9_single_edge", "BKWNineExtension.single_edge", "BKWSevenThreshold.q",
         "BKWSevenState.edge_neighbors"),
        ("bkw9_block_extension", "BKWNineExtension.block_extension", "BKWSevenThreshold.q",
         "BKWSevenBlock.residual_count"),
        ("bkw9_structural_step", "BKWNineSearch.structural_step", "BKWSevenThreshold.q",
         "BKWTheoremEight.search_complete"),
        ("bkw9_choose_correct", "BKWNineSearch.choose_correct", "BKWSevenThreshold.q",
         "BKWNineSearch.structural_step"),
        ("bkw9_run_correct", "BKWTheoremNine.run_correct", "BKWSevenThreshold.q",
         "BKWNineSearch.choose_correct"),
        ("bkw9_theorem_9_edges", "BKWTheoremNine.theorem_9_edges", "BKWSevenThreshold.q",
         "BKWTheoremNine.run_correct"),
        ("bkw9_theorem_9_total", "BKWTheoremNine.theorem_9_total", "BKWSevenThreshold.q",
         "BKWTheoremNine.run_correct"),
        ("bkw9_exact_at_maximum", "BKWTheoremNine.exact_at_maximum", "BKWSevenThreshold.q",
         "BKWTheoremNine.theorem_9_edges"),
        ("bkw9_edge_agrees", "BKWNineTime.edge_agrees", "BKWSevenThreshold.q",
         "BKWNineTime.edgeRun"),
        ("bkw9_total_agrees", "BKWNineTime.total_agrees", "BKWSevenThreshold.q",
         "BKWNineTime.totalRun"),
        ("bkw9_edge_time", "BKWNineTime.edge_time", "BKWSevenThreshold.q",
         "BKWNineTime.polynomial"),
        ("bkw9_total_time", "BKWNineTime.total_time", "BKWSevenThreshold.q",
         "BKWNineTime.polynomial"),
        ("bkw_cd_terminal_piece", "BKWEndBlock.terminal_piece", "BKWSevenThreshold.q",
         "BKWVertexGraph.component_spec"),
        ("bkw_cd_terminal_block", "BKWEndBlock.terminal_block", "BKWSevenThreshold.q",
         "BKWEndBlock.closedExcept"),
        ("bkw_cd_proper_terminal_irregular", "BKWEndBlock.proper_terminal_irregular", "BKWSevenThreshold.q",
         "BKWEndBlock.closedExcept"),
        ("bkw_cd_regular_good_block", "BKWEndBlock.regular_good_block", "BKWSevenThreshold.q",
         "BKWEndBlock.terminal_piece"),
        ("bkw_cd_bipartite_components", "BKWSectionSeven.bipartite_components", "BKWSevenThreshold.q",
         "BKWSectionSeven.tight_or_slack"),
        ("bkw_cd_tight_simple", "BKWSectionSeven.tight_simple", "BKWSevenThreshold.q",
         "BKWEightConfigurations.neighbors_eq"),
        ("bkw_cd_connected_components", "BKWSectionSeven.connected_components", "BKWSevenThreshold.q",
         "BKWSectionSeven.tight_or_slack"),
        ("bkw_cd_theorem_C", "BKWSectionSeven.theorem_C", "BKWSevenThreshold.q",
         "BKWTotalColoring.corollary_5_1"),
        ("bkw_cd_theorem_C_uniform", "BKWSectionSeven.theorem_C_uniform", "BKWSevenThreshold.q",
         "BKWSectionSeven.theorem_C"),
        ("bkw_cd_theorem_D", "BKWSectionSeven.theorem_D", "BKWSevenThreshold.q",
         "BKWTotalColoring.corollary_5_2"),
        ("bkw_cd_theorem_D_uniform", "BKWSectionSeven.theorem_D_uniform", "BKWSevenThreshold.q",
         "BKWTotalColoring.shannon_uniform"),
        ("bkw_cd_algorithm_time", "BKWSectionSeven.algorithm_time", "BKWSevenThreshold.q",
         "BKWTotalTime.execute_value"),
        ("bkw_counter_maximum", "BKWCompleteBipartite.maximum", "BKWSevenThreshold.q",
         "BKWCompleteBipartite.degree"),
        ("bkw_counter_represents", "BKWCounterPalettes.represents", "BKWSevenThreshold.q",
         "BKWCounterPalettes.family"),
        ("bkw_counter_monochromatic_row", "BKWCounterPalettes.monochromatic_row", "BKWSevenThreshold.q",
         "BKWCounterPalettes.represents"),
        ("bkw_counter_vertex_size", "BKWCounterPalettes.vertex_size", "BKWSevenThreshold.q",
         "BKWCounterPalettes.row_size"),
        ("bkw_counter_star_saturates", "BKWTheoremCCounterexamples.star_saturates", "BKWSevenThreshold.q",
         "BKWSevenChoice.star_injection"),
        ("bkw_counter_mixed_impossible", "BKWTheoremCCounterexamples.mixed_impossible", "BKWSevenThreshold.q",
         "BKWCounterPalettes.monochromatic_row"),
        ("bkw_counter_fixed_constant_witness", "BKWTheoremCCounterexamples.fixed_constant_witness", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.mixed_impossible"),
        ("bkw_counter_no_fixed_constant", "BKWTheoremCCounterexamples.no_fixed_constant", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.fixed_constant_witness"),
        ("bkw_counter_star_missing_one", "BKWTheoremCCounterexamples.star_missing_one", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.avoids_incident"),
        ("bkw_counter_uniform_impossible", "BKWTheoremCCounterexamples.uniform_impossible", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.star_missing_one"),
        ("bkw_counter_uniform_failure", "BKWTheoremCCounterexamples.uniform_failure", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.uniform_impossible"),
        ("mzn_maximum_two", "MZNCompleteBipartite.maximum_two", "BKWSevenThreshold.q",
         "MZNCompleteBipartite.left_degree"),
        ("mzn_edgeStage_correct", "MZNCompleteBipartite.edgeStage_correct", "BKWSevenThreshold.q",
         "BKWTheoremThree.theorem_3"),
        ("mzn_residual_count", "MZNCompleteBipartite.residual_count", "BKWSevenThreshold.q",
         "MZNCompleteBipartite.residual_mem"),
        ("mzn_extend_edges", "MZNCompleteBipartite.extend_edges", "BKWSevenThreshold.q",
         "MZNCompleteBipartite.residual_mem"),
        ("mzn_small_vertices", "MZNCompleteBipartite.small_vertices", "BKWSevenThreshold.q",
         "BKWSectionSeven.bipartite_components"),
        ("mzn_pickRows_correct", "MZNCompleteBipartite.pickRows_correct", "BKWSevenThreshold.q",
         "BKWTheoremSeven.decode_full"),
        ("mzn_shoreVertices_correct", "MZNCompleteBipartite.shoreVertices_correct", "BKWSevenThreshold.q",
         "MZNCompleteBipartite.pickRows_correct"),
        ("mzn_solve_correct", "MZNCompleteBipartite.solve_correct", "BKWSevenThreshold.q",
         "MZNCompleteBipartite.edgeStage_correct"),
        ("mzn_k_two_n", "MZNCompleteBipartite.k_two_n", "BKWSevenThreshold.q",
         "MZNCompleteBipartite.solve_correct"),
        ("cgmn_unique_coefficient", "CliqueRankPolynomial.unique_coefficient", "BKWSevenThreshold.q",
         "CliqueRankPolynomial.powers"),
        ("cgmn_eval_factors", "CliqueRankPolynomial.eval_factors", "BKWSevenThreshold.q",
         "CliqueRankPolynomial.polynomial"),
        ("cgmn_choose", "CliqueRankPolynomial.choose", "BKWSevenThreshold.q",
         "CliqueRankPolynomial.unique_coefficient"),
        ("cgmn_rigidity", "JanssenRectangle.rigidity", "BKWSevenThreshold.q",
         "JanssenRectangle.potential"),
        ("cgmn_rank_bijective", "CGMNRankProfile.rank_bijective", "BKWSevenThreshold.q",
         "CGMNRankProfile.rank_injective"),
        ("cgmn_canonical_scores", "CGMNUniqueOrder.canonical_scores", "BKWSevenThreshold.q",
         "CGMNRankProfile.score_a"),
        ("cgmn_forced", "CGMNUniqueOrder.forced", "BKWSevenThreshold.q",
         "CGMNUniqueOrder.canonical_scores"),
        ("cgmn_proposition_12", "CGMNUniqueOrder.proposition_12", "BKWSevenThreshold.q",
         "JanssenRectangle.rigidity"),
        ("cgmn_coefficient_one", "CGMNUniqueOrder.coefficient_one", "BKWSevenThreshold.q",
         "CGMNUniqueOrder.proposition_12"),
        ("cgmn_augmented_coloring", "CGMNLemmaEight.augmented_coloring", "BKWSevenThreshold.q",
         "CGMNUniqueOrder.proposition_12"),
        ("cgmn_rectangle_coloring", "CGMNLemmaEight.rectangle_coloring", "BKWSevenThreshold.q",
         "CGMNLemmaEight.augmented_coloring"),
        ("cgmn_lemma_8", "CGMNLemmaEight.lemma_8", "BKWSevenThreshold.q",
         "CGMNLemmaEight.rectangle_coloring"),
        ("cgmn_to_totalLegal", "CompleteTotalLists.to_totalLegal", "BKWSevenThreshold.q",
         "BKWCompleteBipartite.first_edge"),
        ("cgmn_lemma_8_total", "CGMNLemmaEight.lemma_8_total", "BKWSevenThreshold.q",
         "CGMNLemmaEight.lemma_8"),
        ("cgmn_restrict_coloring", "CompleteTotalLists.restrict_coloring", "BKWSevenThreshold.q",
         "CompleteTotalLists.pad_old"),
        ("cgmn_padded_rectangle", "CGMNLemmaEight.padded_rectangle", "BKWSevenThreshold.q",
         "CGMNLemmaEight.lemma_8"),
        ("cgmn_conjecture_C_rectangular", "CGMNLemmaEight.conjecture_C_rectangular", "BKWSevenThreshold.q",
         "CGMNLemmaEight.padded_rectangle"),
        ("replacement_CGMNReplacement_mate_involution", "CGMNReplacement.mate_involution", "BKWSevenThreshold.q",
         "CGMNReplacement.port_cases"),
        ("replacement_CGMNReplacementDegrees_replacement_regular", "CGMNReplacementDegrees.replacement_regular", "BKWSevenThreshold.q",
         "CGMNReplacementDegrees.star_card"),
        ("replacement_CGMNBlockTransfer_assemble", "CGMNBlockTransfer.assemble", "BKWSevenThreshold.q",
         "CGMNBlockTransfer.private_incidence"),
        ("replacement_CGMNBlockPalette_terminal_injective", "CGMNBlockPalette.terminal_injective", "BKWSevenThreshold.q",
         "CGMNBlockPalette.row_saturation"),
        ("replacement_CGMNBlockPalette_lemma_4", "CGMNBlockPalette.lemma_4", "BKWSevenThreshold.q",
         "CGMNBlockPalette.private_color"),
        ("replacement_CGMNBlockPalette_corollary_5", "CGMNBlockPalette.corollary_5", "BKWSevenThreshold.q",
         "CGMNBlockPalette.terminal_palette"),
        ("replacement_CGMNOrdinaryBlocks_terminal_coloring", "CGMNOrdinaryBlocks.terminal_coloring", "BKWSevenThreshold.q",
         "BKWTheoremThree.theorem_3"),
        ("replacement_CGMNOrdinaryBlocks_proposition_3_upper", "CGMNOrdinaryBlocks.proposition_3_upper", "BKWSevenThreshold.q",
         "CGMNOrdinaryBlocks.terminal_coloring"),
        ("replacement_CGMNReplacementBounds_uniform_iff", "CGMNReplacementBounds.uniform_iff", "BKWSevenThreshold.q",
         "CGMNBlockTransfer.from_totalLegal"),
        ("replacement_CGMNReplacementBounds_proposition_3", "CGMNReplacementBounds.proposition_3", "BKWSevenThreshold.q",
         "CGMNOrdinaryBlocks.proposition_3_upper"),
        ("replacement_CGMNBlockUpper_colour_block", "CGMNBlockUpper.colour_block", "BKWSevenThreshold.q",
         "CGMNLemmaEight.lemma_8"),
        ("replacement_CGMNBlockUpper_join_blocks", "CGMNBlockUpper.join_blocks", "BKWSevenThreshold.q",
         "WellFounded.fix_eq"),
        ("replacement_CGMNBlockUpper_proposition_7", "CGMNBlockUpper.proposition_7", "BKWSevenThreshold.q",
         "CGMNBlockUpper.colour_connectors"),
        ("replacement_CGMNReplacementBounds_proposition_7", "CGMNReplacementBounds.proposition_7", "BKWSevenThreshold.q",
         "CGMNBlockUpper.proposition_7"),
        ("replacement_CGMNReplacementBounds_regular_replacement_bounds", "CGMNReplacementBounds.regular_replacement_bounds", "BKWSevenThreshold.q",
         "CGMNReplacementBounds.proposition_3"),
        ("cgmn_gap_CGMNSubdivision_edgeSet_disjoint", "CGMNSubdivision.edgeSet_disjoint", "BKWSevenThreshold.q",
         "CGMNSubdivision.common_node"),
        ("cgmn_gap_CGMNSubdivisionLift_restore_link", "CGMNSubdivisionLift.restore_link", "BKWSevenThreshold.q",
         "CGMNSubdivisionLift.chain_stretch"),
        ("cgmn_gap_CGMNSubdivisionLow_low_step", "CGMNSubdivisionLow.low_step", "BKWSevenThreshold.q",
         "CGMNSubdivisionTriangle.triangle_reduce"),
        ("cgmn_gap_CGMNSubdivisionHigh_high_step", "CGMNSubdivisionHigh.high_step", "BKWSevenThreshold.q",
         "CGMNSubdivisionReduction.clique_witness"),
        ("cgmn_gap_CGMNSubdivisionDirac_min_degree_three_subdivision", "CGMNSubdivisionDirac.min_degree_three_subdivision", "BKWSevenThreshold.q",
         "CGMNSubdivisionDirac.dirac_subdivision"),
        ("cgmn_gap_CGMNFourLists_trace_impossible", "CGMNFourLists.trace_impossible", "BKWSevenThreshold.q",
         "CGMNBlockPalette.corollary_5"),
        ("cgmn_gap_CGMNChainPropagation_read_total", "CGMNChainPropagation.read_total", "BKWSevenThreshold.q",
         "CGMNBlockTransfer.from_totalLegal"),
        ("cgmn_gap_CGMNChainPropagation_chain_ends", "CGMNChainPropagation.chain_ends", "BKWSevenThreshold.q",
         "CGMNBlockPalette.corollary_5"),
        ("cgmn_gap_CGMNBadAssignment_path_ends", "CGMNBadAssignment.path_ends", "BKWSevenThreshold.q",
         "CGMNChainPropagation.chain_ends"),
        ("cgmn_gap_CGMNBadAssignment_incompatible", "CGMNBadAssignment.incompatible", "BKWSevenThreshold.q",
         "CGMNBadAssignment.ends"),
        ("cgmn_gap_CGMNBadAssignment_bad_lists", "CGMNBadAssignment.bad_lists", "BKWSevenThreshold.q",
         "CGMNBadAssignment.incompatible"),
        ("cgmn_gap_CGMNBipartiteReplacement_bipartite_iff_all", "CGMNBipartiteReplacement.bipartite_iff_all", "BKWSevenThreshold.q",
         "CGMNBipartiteReplacement.bipartite_iff"),
        ("cgmn_gap_CGMNCompleteBase_complete_model", "CGMNCompleteBase.complete_model", "BKWSevenThreshold.q",
         "CGMNCompleteBase.six_vertex_model"),
        ("cgmn_gap_CGMNCompleteBase_bad_lists", "CGMNCompleteBase.bad_lists", "BKWSevenThreshold.q",
         "CGMNCompleteBase.complete_model"),
        ("cgmn_gap_CGMNCompleteBase_bipartite_gap", "CGMNCompleteBase.bipartite_gap", "BKWSevenThreshold.q",
         "CGMNCompleteBase.bad_lists"),
        ("cgmn_gap_CGMNReplacementSimple_replacement_simple", "CGMNReplacementSimple.replacement_simple", "BKWSevenThreshold.q",
         "CGMNReplacementSimple.row_injective"),
        ("cgmn_gap_CGMNTheoremTwo_base_subdivision", "CGMNTheoremTwo.base_subdivision", "BKWSevenThreshold.q",
         "CGMNSubdivisionDirac.dirac_subdivision"),
        ("cgmn_gap_CGMNTheoremTwo_proposition_6_bad_lists", "CGMNTheoremTwo.proposition_6_bad_lists", "BKWSevenThreshold.q",
         "CGMNTheoremTwo.base_subdivision"),
        ("cgmn_gap_CGMNTheoremTwo_proposition_6", "CGMNTheoremTwo.proposition_6", "BKWSevenThreshold.q",
         "CGMNTheoremTwo.proposition_6_bad_lists"),
        ("cgmn_gap_CGMNTheoremTwo_theorem_2", "CGMNTheoremTwo.theorem_2", "BKWSevenThreshold.q",
         "CGMNTheoremTwo.theorem_2_numbered"),
        ("cgmn_gap_CGMNTheoremTwo_multigraph_extension", "CGMNTheoremTwo.multigraph_extension", "BKWSevenThreshold.q",
         "CGMNBadAssignment.bad_lists"),
        ("cgmn_gap_CGMNConnectivityBlocks_surviving_constant", "CGMNConnectivityBlocks.surviving_constant", "BKWSevenThreshold.q",
         "CGMNConnectivityBlocks.reaches_clean"),
        ("cgmn_gap_CGMNConnectivityRemark_replacement_connectivity", "CGMNConnectivityRemark.replacement_connectivity", "BKWSevenThreshold.q",
         "CGMNConnectivityBlocks.surviving_constant"),
        ("positive_BKWLocalShore_remaining_nonempty", "BKWLocalShore.remaining_nonempty", "BKWSevenThreshold.q",
         "BKWLocalShore.remaining"),
        ("positive_BKWLocalShore_paint_correct", "BKWLocalShore.paint_correct", "BKWSevenThreshold.q",
         "BKWLocalShore.remaining_nonempty"),
        ("positive_BKWLocalShore_solve_correct", "BKWLocalShore.solve_correct", "BKWSevenThreshold.q",
         "BKWLocalShore.paint_correct"),
        ("positive_BKWLocalShore_local_shore", "BKWLocalShore.local_shore", "BKWSevenThreshold.q",
         "BKWLocalShore.solve_correct"),
        ("positive_BKWLocalShore_conjecture_C", "BKWLocalShore.conjecture_C", "BKWSevenThreshold.q",
         "BKWLocalShore.local_shore"),
        ("positive_BKWLocalShore_restriction_bounds", "BKWLocalShore.restriction_bounds", "BKWSevenThreshold.q",
         "BKWVertexGraph.linked"),
        ("positive_BKWLocalShore_delete_edges", "BKWLocalShore.delete_edges", "BKWSevenThreshold.q",
         "BKWLocalShore.restriction_bounds"),
        ("positive_BKWRectangleRestriction_pullback_lists", "BKWRectangleRestriction.pullback_lists", "BKWSevenThreshold.q",
         "BKWRectangleRestriction.fill_at"),
        ("positive_BKWRectangleSubgraphs_rectangles", "BKWRectangleSubgraphs.rectangles", "BKWSevenThreshold.q",
         "BKWRectangleRestriction.pullback_lists"),
        ("positive_BKWRectangleComponents_small_degree", "BKWRectangleComponents.small_degree", "BKWSevenThreshold.q",
         "BKWTheoremThree.theorem_3"),
        ("positive_BKWRectangleComponents_isolated_component", "BKWRectangleComponents.isolated_component", "BKWSevenThreshold.q",
         "BKWVertexGraph.connected_subset"),
        ("positive_BKWRectangleComponents_componentwise", "BKWRectangleComponents.componentwise", "BKWSevenThreshold.q",
         "BKWRectangleSubgraphs.rectangles"),
        ("positive_BKWRectangleComponents_single_rectangle", "BKWRectangleComponents.single_rectangle", "BKWSevenThreshold.q",
         "BKWRectangleComponents.componentwise"),
        ("positive_BKWRectangleComponents_punctured_case", "BKWRectangleComponents.punctured_case", "BKWSevenThreshold.q",
         "BKWRectangleComponents.single_rectangle"),
        ("positive_CGMNColorGap_greedy_vertices", "CGMNColorGap.greedy_vertices", "BKWSevenThreshold.q",
         "BKWVertexPaint.drain_correct"),
        ("positive_CGMNColorGap_trimmed_extension", "CGMNColorGap.trimmed_extension", "BKWSevenThreshold.q",
         "CGMNColorGap.greedy_vertices"),
        ("positive_CGMNColorGap_list_total_le", "CGMNColorGap.list_total_le", "BKWSevenThreshold.q",
         "CGMNColorGap.trimmed_extension"),
        ("positive_CGMNColorGap_edge_le_total", "CGMNColorGap.edge_le_total", "BKWSevenThreshold.q",
         "CGMNColorGap.restrict_edges"),
        ("positive_CGMNColorGap_gap_three", "CGMNColorGap.gap_three", "BKWSevenThreshold.q",
         "CGMNColorGap.list_total_le"),
        ("positive_CGMNColorGap_bad_edge_lists", "CGMNColorGap.bad_edge_lists", "BKWSevenThreshold.q",
         "CGMNColorGap.gap_three"),
        ("positive_CGMNColorGap_gap_at_most_two_of_edge_equality", "CGMNColorGap.gap_at_most_two_of_edge_equality", "BKWSevenThreshold.q",
         "CGMNColorGap.list_total_le"),
        ("positive_CGMNColorGapBoundary_edgeless_parameters", "CGMNColorGapBoundary.edgeless_parameters", "BKWSevenThreshold.q",
         "MZNCompleteBipartite.pickRows_correct"),
        ("positive_CGMNColorGapBoundary_bundle_parameters", "CGMNColorGapBoundary.bundle_parameters", "BKWSevenThreshold.q",
         "CGMNColorGapBoundary.bundle_edges"),
        ("positive_CGMNBipartiteGap_point_lower", "CGMNBipartiteGap.point_lower", "BKWSevenThreshold.q",
         "BKWSevenChoice.star_injection"),
        ("positive_CGMNBipartiteGap_degree_plus_one", "CGMNBipartiteGap.degree_plus_one", "BKWSevenThreshold.q",
         "CGMNBipartiteGap.point_lower"),
        ("positive_CGMNBipartiteGap_edge_list_eq_degree", "CGMNBipartiteGap.edge_list_eq_degree", "BKWSevenThreshold.q",
         "MZNCompleteBipartite.edgeStage_correct"),
        ("positive_CGMNBipartiteGap_no_vertices", "CGMNBipartiteGap.no_vertices", "BKWSevenThreshold.q",
         "CGMNColorGap.parameters"),
        ("positive_CGMNBipartiteGap_bipartite_gap_le_one", "CGMNBipartiteGap.bipartite_gap_le_one", "BKWSevenThreshold.q",
         "CGMNBipartiteGap.no_vertices"),
        ("positive_CGMNBipartiteGap_replacement_attains", "CGMNBipartiteGap.replacement_attains", "BKWSevenThreshold.q",
         "CGMNCompleteBase.bipartite_gap"),
        ("positive_BKWGridDifference_coefficient", "BKWGridDifference.coefficient", "BKWSevenThreshold.q",
         "BKWGridDifference.grid_moment"),
        ("positive_BKWGridDifference_scan_eq_sum", "BKWGridDifference.scan_eq_sum", "BKWSevenThreshold.q",
         "BKWGridDifference.foldFive_eq_sum"),
        ("positive_BKWGridDifference_trace_correct", "BKWGridDifference.trace_correct", "BKWSevenThreshold.q",
         "BKWGridDifference.trace"),
        ("positive_BKWThreeThreeCertificate_trace_permutation", "BKWThreeThreeCertificate.trace_permutation", "BKWSevenThreshold.q",
         "BKWThreeThreeCertificate.expected"),
        ("positive_BKWThreeThreeCertificate_sample_eq", "BKWThreeThreeCertificate.sample_eq", "BKWSevenThreshold.q",
         "BKWThreeThreeCertificate.trace_permutation"),
        ("positive_BKWThreeThreeCertificate_certificate_value", "BKWThreeThreeCertificate.certificate_value", "BKWSevenThreshold.q",
         "BKWGridDifference.scan"),
        ("positive_BKWThreeThreeCertificate_key_coefficient", "BKWThreeThreeCertificate.key_coefficient", "BKWSevenThreshold.q",
         "BKWThreeThreeCertificate.certificate_value"),
        ("positive_BKWThreeThree_all_conflicts", "BKWThreeThree.all_conflicts", "BKWSevenThreshold.q",
         "BKWThreeThree.Clash"),
        ("positive_BKWThreeThree_choose_slots", "BKWThreeThree.choose_slots", "BKWSevenThreshold.q",
         "BKWThreeThreeCertificate.key_coefficient"),
        ("positive_BKWThreeThree_local_lists", "BKWThreeThree.local_lists", "BKWSevenThreshold.q",
         "BKWThreeThree.choose_slots"),
        ("positive_BKWThreeThree_five_four", "BKWThreeThree.five_four", "BKWSevenThreshold.q",
         "BKWThreeThree.local_lists"),
        ("positive_BKWThreeThree_conjecture_C_three_three", "BKWThreeThree.conjecture_C_three_three", "BKWSevenThreshold.q",
         "BKWThreeThree.five_four"),
        ("positive_BKWThreeThree_sharp_budgets", "BKWThreeThree.sharp_budgets", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.uniform_failure"),
        ("cgmn_section5_CGMNSubgraphColoring_choose_mono", "CGMNSubgraphColoring.choose_mono", "BKWSevenThreshold.q",
         "CGMNSubgraphColoring.restrict_legal"),
        ("cgmn_section5_CGMNSubgraphColoring_ordinary_mono", "CGMNSubgraphColoring.ordinary_mono", "BKWSevenThreshold.q",
         "CGMNSubgraphColoring.restrict_legal"),
        ("cgmn_section5_CGMNPartialTrace_impossible", "CGMNPartialTrace.impossible", "BKWSevenThreshold.q",
         "CGMNPartialTrace.chain_ends"),
        ("cgmn_section5_CGMNSubgraphRows_read_from", "CGMNSubgraphRows.read_from", "BKWSevenThreshold.q",
         "CGMNSubgraphRows.first_row"),
        ("cgmn_section5_CGMNSubdivisionSupport_core", "CGMNSubdivisionSupport.core", "BKWSevenThreshold.q",
         "CGMNSubdivisionSupport.connector_ends"),
        ("cgmn_section5_CGMNSubgraphObstruction_trace", "CGMNSubgraphObstruction.trace", "BKWSevenThreshold.q",
         "CGMNSubgraphObstruction.fits"),
        ("cgmn_section5_CGMNSubgraphObstruction_bad_lists", "CGMNSubgraphObstruction.bad_lists", "BKWSevenThreshold.q",
         "CGMNPartialTrace.impossible"),
        ("cgmn_section5_CGMNSubgraphGap_ordinary_lower", "CGMNSubgraphGap.ordinary_lower", "BKWSevenThreshold.q",
         "CGMNOrdinaryBlocks.private_star_lower"),
        ("cgmn_section5_CGMNSubgraphGap_subgraph_gap", "CGMNSubgraphGap.subgraph_gap", "BKWSevenThreshold.q",
         "CGMNSubgraphObstruction.bad_lists"),
        ("cgmn_section5_CGMNSubgraphGap_support_gap", "CGMNSubgraphGap.support_gap", "BKWSevenThreshold.q",
         "CGMNSubgraphGap.subgraph_gap"),
        ("cgmn_section5_CGMNSubgraphDegrees_maximum_degree", "CGMNSubgraphDegrees.maximum_degree", "BKWSevenThreshold.q",
         "CGMNSubgraphDegrees.private_degree"),
        ("cgmn_section5_CGMNSubgraphDegrees_missing_connector_degree", "CGMNSubgraphDegrees.missing_connector_degree", "BKWSevenThreshold.q",
         "CGMNBlockTransfer.terminal_incidence"),
        ("cgmn_section5_CGMNSubgraphDegrees_added_isolated", "CGMNSubgraphDegrees.added_isolated", "BKWSevenThreshold.q",
         "CGMNSubgraphDegrees.row_degree"),
        ("cgmn_section5_CGMNNonregularExamples_nonregular_gap", "CGMNNonregularExamples.nonregular_gap", "BKWSevenThreshold.q",
         "CGMNNonregularExamples.unequal_degrees"),
        ("cgmn_section5_CGMNPartialLower_bad_lists", "CGMNPartialLower.bad_lists", "BKWSevenThreshold.q",
         "CGMNPartialColors.read"),
        ("cgmn_section5_CGMNPartialLower_subdivision_only", "CGMNPartialLower.subdivision_only", "BKWSevenThreshold.q",
         "CGMNPartialLower.list_lower"),
        ("cgmn_section5_CGMNPartialDegrees_partial_regular", "CGMNPartialDegrees.partial_regular", "BKWSevenThreshold.q",
         "CGMNPartialDegrees.star_card"),
        ("cgmn_section5_CGMNPartialOrdinary_no_ordinary", "CGMNPartialOrdinary.no_ordinary", "BKWSevenThreshold.q",
         "CGMNPartialOrdinary.boundary_collision"),
        ("cgmn_section5_CGMNPartialExample_partial_k44", "CGMNPartialExample.partial_k44", "BKWSevenThreshold.q",
         "CGMNPartialExample.contains_model"),
        ("cgmn_section5_CGMNPartialExample_replacement_size", "CGMNPartialExample.replacement_size", "BKWSevenThreshold.q",
         "CGMNPartialDegrees.vertex_count"),
        ("cgmn_orient_batch_CGMNTournament_swap_degrees", "CGMNTournament.swap_degrees", "BKWSevenThreshold.q",
         "CGMNTournament.degree_relabel"),
        ("cgmn_orient_batch_CGMNTournament_sign_swap", "CGMNTournament.sign_swap", "BKWSevenThreshold.q",
         "CGMNTournament.sign_relabel"),
        ("cgmn_orient_batch_CGMNTournament_sign_backwards", "CGMNTournament.sign_backwards", "BKWSevenThreshold.q",
         "CGMNTournament.weight"),
        ("cgmn_orient_batch_CGMNTournament_ordered_of_distinct", "CGMNTournament.ordered_of_distinct", "BKWSevenThreshold.q",
         "CGMNTournament.below_card"),
        ("cgmn_orient_batch_CGMNTournament_ordered_iff_transitive", "CGMNTournament.ordered_iff_transitive", "BKWSevenThreshold.q",
         "CGMNTournament.ordered_of_distinct"),
        ("cgmn_orient_batch_CGMNTournament_ordered_unique", "CGMNTournament.ordered_unique", "BKWSevenThreshold.q",
         "CGMNTournament.ordered_of_distinct"),
        ("cgmn_orient_batch_CGMNParity_toggle_twice", "CGMNParity.toggle_twice", "BKWSevenThreshold.q",
         "CGMNParity.flip_twice"),
        ("cgmn_orient_batch_CGMNParity_toggle_parity", "CGMNParity.toggle_parity", "BKWSevenThreshold.q",
         "CGMNParity.sign_parity"),
        ("cgmn_orient_batch_CGMNParity_lemma_10", "CGMNParity.lemma_10", "BKWSevenThreshold.q",
         "CGMNParity.toggle_twice"),
        ("cgmn_orient_batch_CGMNParity_corollary_unique", "CGMNParity.corollary_unique", "BKWSevenThreshold.q",
         "CGMNParity.lemma_10"),
        ("cgmn_orient_batch_CGMNOrientationParity_coefficient", "CGMNOrientationParity.coefficient", "BKWSevenThreshold.q",
         "AlonTarsi.orientation_expansion"),
        ("cgmn_orient_batch_CGMNOrientationParity_integer_lists", "CGMNOrientationParity.integer_lists", "BKWSevenThreshold.q",
         "CGMNOrientationParity.coefficient"),
        ("cgmn_orient_batch_CGMNOrientationParity_theorem_9", "CGMNOrientationParity.theorem_9", "BKWSevenThreshold.q",
         "CGMNOrientationParity.integer_lists"),
        ("cgmn_orient_batch_CGMNCliqueDirections_directionEquiv", "CGMNCliqueDirections.directionEquiv", "BKWSevenThreshold.q",
         "CGMNCliqueDirections.fromFlips_flips"),
        ("cgmn_orient_batch_CGMNCliqueDirections_score_eq", "CGMNCliqueDirections.score_eq", "BKWSevenThreshold.q",
         "CGMNOrientationParity.score_eq_outdegree"),
        ("cgmn_orient_batch_CGMNCliqueParity_reference_count", "CGMNCliqueParity.reference_count", "BKWSevenThreshold.q",
         "CGMNCliqueParity.disagreement_parity"),
        ("cgmn_orient_batch_CGMNCliqueParity_lemma_10", "CGMNCliqueParity.lemma_10", "BKWSevenThreshold.q",
         "CGMNParity.lemma_10"),
        ("cgmn_orient_batch_CGMNCliqueParity_orientation_gap", "CGMNCliqueParity.orientation_gap", "BKWSevenThreshold.q",
         "CGMNParity.corollary_unique"),
        ("cgmn_orient_batch_CGMNParityExamples_k3_nontransitive", "CGMNParityExamples.k3_nontransitive", "BKWSevenThreshold.q",
         "CGMNParityExamples.one_count"),
        ("cgmn_orient_batch_CGMNParityExamples_k2_nontransitive", "CGMNParityExamples.k2_nontransitive", "BKWSevenThreshold.q",
         "CGMNParityExamples.k2_counts"),
        ("cgmn_orient_batch_CGMNCliqueParity_underlying_eq", "CGMNCliqueParity.underlying_eq", "BKWSevenThreshold.q",
         "CGMNCliqueParity.Partition.label"),
        ("cgmn_orient_batch_CGMNCliqueParity_corollary_11", "CGMNCliqueParity.corollary_11", "BKWSevenThreshold.q",
         "CGMNCliqueParity.orientation_gap"),
        ("cgmn_orient_batch_CGMNSingleClique_lemma_2_2", "CGMNSingleClique.lemma_2_2", "BKWSevenThreshold.q",
         "CGMNSingleClique.all_bad"),
        ("cgmn_orient_batch_CGMNParityExamples_k2_reversed", "CGMNParityExamples.k2_reversed", "BKWSevenThreshold.q",
         "CGMNCliqueParity.reference_count"),
        ("cgmn_orient_batch_CGMNParityExamples_k3_any_reference", "CGMNParityExamples.k3_any_reference", "BKWSevenThreshold.q",
         "CGMNCliqueParity.reference_count"),
        ("bkw_forest_batch_BKWForestLeaves_exists_leaf", "BKWForestLeaves.exists_leaf", "BKWSevenThreshold.q",
         "BKWForestLeaves.sparse"),
        ("bkw_forest_batch_BKWForestRank_unique_parent", "BKWForestRank.unique_parent", "BKWSevenThreshold.q",
         "BKWForestRank.ranked"),
        ("bkw_forest_batch_BKWForestOrder_key_injective", "BKWForestOrder.key_injective", "BKWSevenThreshold.q",
         "BKWForestOrder.level_le"),
        ("bkw_forest_batch_BKWForestOrder_key_lt", "BKWForestOrder.key_lt", "BKWSevenThreshold.q",
         "BKWForestOrder.offset_le"),
        ("bkw_forest_batch_BKWForestOrder_child_budget", "BKWForestOrder.child_budget", "BKWSevenThreshold.q",
         "BKWForestOrder.parallel_at"),
        ("bkw_forest_batch_BKWForestOrder_edge_predecessors", "BKWForestOrder.edge_predecessors", "BKWSevenThreshold.q",
         "BKWForestOrder.parent_of_earlier_edge"),
        ("bkw_forest_batch_BKWForestOrder_vertex_predecessors", "BKWForestOrder.vertex_predecessors", "BKWSevenThreshold.q",
         "BKWForestOrder.mem_older"),
        ("bkw_forest_batch_BKWForestOrder_slack", "BKWForestOrder.slack", "BKWSevenThreshold.q",
         "BKWForestOrder.edge_predecessors"),
        ("bkw_forest_batch_BKWForestColoring_solve_rooted", "BKWForestColoring.solve_rooted", "BKWSevenThreshold.q",
         "BKWForestRank.rank_injective"),
        ("bkw_forest_batch_BKWForestColoring_forest_conjecture_C", "BKWForestColoring.forest_conjecture_C", "BKWSevenThreshold.q",
         "BKWForestColoring.solve_local"),
        ("bkw_forest_batch_BKWForestBipartite_forest_bipartite", "BKWForestBipartite.forest_bipartite", "BKWSevenThreshold.q",
         "BKWForestBipartite.two_colour_on"),
        ("bkw_forest_batch_BKWForestTime_time_bound", "BKWForestTime.time_bound", "BKWSevenThreshold.q",
         "BKWForestTime.polynomial"),
        ("bkw_forest_batch_BKWForestTime_measured_agrees", "BKWForestTime.measured_agrees", "BKWSevenThreshold.q",
         "BKWForestTime.measured"),
        ("bkw_forest_batch_BKWShorePrecolor_local_edges", "BKWShorePrecolor.local_edges", "BKWSevenThreshold.q",
         "BKWTheoremThree.theorem_3"),
        ("bkw_forest_batch_BKWShorePrecolor_candidate_card", "BKWShorePrecolor.candidate_card", "BKWSevenThreshold.q",
         "BKWShorePrecolor.candidates_mem"),
        ("bkw_forest_batch_BKWShorePrecolor_solve_correct", "BKWShorePrecolor.solve_correct", "BKWSevenThreshold.q",
         "BKWShorePrecolor.local_edges"),
        ("bkw_forest_batch_BKWShorePrecolor_precolored_shore", "BKWShorePrecolor.precolored_shore", "BKWSevenThreshold.q",
         "BKWShorePrecolor.solve_correct"),
        ("bkw_forest_batch_BKWShorePrecolor_component_picks", "BKWShorePrecolor.component_picks", "BKWSevenThreshold.q",
         "BKWShorePrecolor.options_nonempty"),
        ("bkw_forest_batch_BKWShorePrecolor_component_shore_local", "BKWShorePrecolor.component_shore_local", "BKWSevenThreshold.q",
         "BKWShorePrecolor.component_picks"),
        ("bkw_forest_batch_BKWShorePrecolor_conjecture_C_lists", "BKWShorePrecolor.conjecture_C_lists", "BKWSevenThreshold.q",
         "BKWShorePrecolor.component_shore"),
        ("bkw_forest_batch_BKWSupportLists_good_block", "BKWSupportLists.good_block", "BKWSevenThreshold.q",
         "BKWEndBlock.terminal_piece"),
        ("bkw_forest_batch_BKWSupportLists_support_vertices", "BKWSupportLists.support_vertices", "BKWSevenThreshold.q",
         "BKWSupportLists.good_block"),
        ("bkw_forest_batch_BKWSupportLists_solve_correct", "BKWSupportLists.solve_correct", "BKWSevenThreshold.q",
         "BKWShorePrecolor.local_edges"),
        ("bkw_forest_batch_BKWSupportLists_mixed_budget", "BKWSupportLists.mixed_budget", "BKWSevenThreshold.q",
         "BKWSupportLists.solve_correct"),
        ("bkw_forest_batch_BKWSupportLists_two_neighbours", "BKWSupportLists.two_neighbours", "BKWSevenThreshold.q",
         "BKWSupportLists.mixed_budget"),
        ("bkw_forest_batch_BKWEvenMulticircuit_even_multicircuit", "BKWEvenMulticircuit.even_multicircuit", "BKWSevenThreshold.q",
         "BKWEvenMulticircuit.two_shores"),
        ("bkw_forest_batch_BKWSupportExamples_circuit_lists", "BKWSupportExamples.circuit_lists", "BKWSevenThreshold.q",
         "BKWEvenMulticircuit.even_multicircuit"),
        ("bkw_forest_batch_BKWForestBundles_component_iff", "BKWForestBundles.component_iff", "BKWSevenThreshold.q",
         "BKWForestBundles.isolated_pair"),
        ("bkw_forest_batch_BKWForestBundles_bundle_lower", "BKWForestBundles.bundle_lower", "BKWSevenThreshold.q",
         "BKWSevenChoice.star_injection"),
        ("bkw_forest_batch_BKWForestSharp_solve_optimal", "BKWForestSharp.solve_optimal", "BKWSevenThreshold.q",
         "BKWForestColoring.solve_local"),
        ("bkw_forest_batch_BKWForestSharp_ordinary_lower", "BKWForestSharp.ordinary_lower", "BKWSevenThreshold.q",
         "BKWForestBundles.star_lower"),
        ("bkw_forest_batch_BKWForestSharp_exact_numbers", "BKWForestSharp.exact_numbers", "BKWSevenThreshold.q",
         "BKWForestSharp.solve_optimal"),
        ("bkw_core_batch_BKWCoreSets_core_greatest", "BKWCoreSets.core_greatest", "BKWSevenThreshold.q",
         "BKWCoreSets.coreOn_minTwo"),
        ("bkw_core_batch_BKWCoreSets_core_forest", "BKWCoreSets.core_forest", "BKWSevenThreshold.q",
         "BKWCoreSets.core_greatest"),
        ("bkw_core_batch_BKWCoreFill_addLeaf_correct", "BKWCoreFill.addLeaf_correct", "BKWSevenThreshold.q",
         "BKWCoreFill.scan_correct"),
        ("bkw_core_batch_BKWCoreInduced_seed_valid", "BKWCoreInduced.seed_valid", "BKWSevenThreshold.q",
         "BKWCoreInduced.conflict_equiv"),
        ("bkw_core_batch_BKWCoreTransfer_solve_correct", "BKWCoreTransfer.solve_correct", "BKWSevenThreshold.q",
         "BKWCoreFill.restoreOn_correct"),
        ("bkw_core_batch_BKWCoreTransfer_mixed_iff_core", "BKWCoreTransfer.mixed_iff_core", "BKWSevenThreshold.q",
         "BKWCoreTransfer.legal_restrict"),
        ("bkw_core_batch_BKWCoreCircuits_mixed", "BKWCoreCircuits.mixed", "BKWSevenThreshold.q",
         "BKWCoreCircuits.solve_correct"),
        ("bkw_core_batch_BKWCoreSparse_obstructing_vertex", "BKWCoreSparse.obstructing_vertex", "BKWSevenThreshold.q",
         "BKWCoreSparse.solve_correct"),
        ("bkw_core_batch_BKWCoreReduction_conjecture_iff", "BKWCoreReduction.conjecture_iff", "BKWSevenThreshold.q",
         "BKWCoreReduction.lift_at_core_degree"),
        ("bkw_core_batch_BKWCoreReduction_counterexample_core", "BKWCoreReduction.counterexample_core", "BKWSevenThreshold.q",
         "BKWCoreCircuits.mixed"),
        ("bkw_core_batch_BKWCoreCircuitsTime_time_bound", "BKWCoreCircuitsTime.time_bound", "BKWSevenThreshold.q",
         "BKWCoreCircuitsTime.measured"),
        ("bkw_core_batch_BKWCoreCircuitsTime_agrees", "BKWCoreCircuitsTime.agrees", "BKWSevenThreshold.q",
         "BKWCoreCircuitsTime.measured"),
        ("bkw_core_batch_BKWCoreLeaf_edge_room", "BKWCoreLeaf.edge_room", "BKWSevenThreshold.q",
         "BKWCoreLeaf.other_mem"),
        ("bkw_core_batch_BKWCoreFill_restoreOn_correct", "BKWCoreFill.restoreOn_correct", "BKWSevenThreshold.q",
         "BKWCoreFill.addLeaf_correct"),
        ("bkw_core_batch_BKWCoreTransfer_induced_mixed", "BKWCoreTransfer.induced_mixed", "BKWSevenThreshold.q",
         "BKWCoreTransfer.legal_restrict"),
        ("bkw_core_batch_BKWCoreReduction_lift_at_core_degree", "BKWCoreReduction.lift_at_core_degree", "BKWSevenThreshold.q",
         "BKWCoreTransfer.lift_mixed"),
        ("bkw_core_batch_BKWCoreCircuits_solve_correct", "BKWCoreCircuits.solve_correct", "BKWSevenThreshold.q",
         "BKWCoreCircuits.solve_of_budget"),
        ("bkw_core_batch_BKWCoreSparse_solve_correct", "BKWCoreSparse.solve_correct", "BKWSevenThreshold.q",
         "BKWCoreSparse.induced_count"),
        ("bkw_core_batch_BKWCoreExamples_square_tail_mixed", "BKWCoreExamples.square_tail_mixed", "BKWSevenThreshold.q",
         "BKWCoreCircuits.mixed"),
        ("bkw_core_batch_BKWCoreExamples_theta_leaf_mixed", "BKWCoreExamples.theta_leaf_mixed", "BKWSevenThreshold.q",
         "BKWCoreSparse.mixed"),
        ("bkw_core_batch_BKWCoreTime_restoreM", "BKWCoreTime.restoreM", "BKWSevenThreshold.q",
         "BKWCoreTime.addM"),
        ("bkw_core_batch_BKWCoreCircuitsTime_supportM", "BKWCoreCircuitsTime.supportM", "BKWSevenThreshold.q",
         "BKWTotalTime.edgesM"),
        ("bkw_edge_palette_batch_BKWEdgePalette_trim_one", "BKWEdgePalette.trim_one", "BKWSevenThreshold.q",
         "BKWTotalColoring.trim_mem"),
        ("bkw_edge_palette_batch_BKWEdgePalette_edge_room", "BKWEdgePalette.edge_room", "BKWSevenThreshold.q",
         "BKWEdgePalette.reduced_mem"),
        ("bkw_edge_palette_batch_BKWEdgePalette_solve_correct", "BKWEdgePalette.solve_correct", "BKWSevenThreshold.q",
         "BKWEdgePalette.edge_room"),
        ("bkw_edge_palette_batch_BKWEdgePaletteCommon_local_palettes", "BKWEdgePaletteCommon.local_palettes", "BKWSevenThreshold.q",
         "BKWEdgePalette.solve_correct"),
        ("bkw_edge_palette_batch_BKWEdgePaletteCommon_common_palette", "BKWEdgePaletteCommon.common_palette", "BKWSevenThreshold.q",
         "BKWEdgePaletteCommon.local_palettes"),
        ("bkw_edge_palette_batch_BKWEdgePaletteRestrict_common_edges", "BKWEdgePaletteRestrict.common_edges", "BKWSevenThreshold.q",
         "BKWEdgePaletteCommon.common_palette"),
        ("bkw_edge_palette_batch_BKWEdgePaletteRestrict_local_edges", "BKWEdgePaletteRestrict.local_edges", "BKWSevenThreshold.q",
         "BKWEdgePaletteCommon.local_palettes"),
        ("bkw_edge_palette_batch_BKWEdgePaletteStars_excluded_bound", "BKWEdgePaletteStars.excluded_bound", "BKWSevenThreshold.q",
         "BKWEdgePaletteStars.tight_subset"),
        ("bkw_edge_palette_batch_BKWEdgePaletteStars_solve_high", "BKWEdgePaletteStars.solve_high", "BKWSevenThreshold.q",
         "BKWEdgePaletteStars.excluded_bound"),
        ("bkw_edge_palette_batch_BKWEdgePaletteStars_mixed", "BKWEdgePaletteStars.mixed", "BKWSevenThreshold.q",
         "BKWEdgePaletteStars.solve_high"),
        ("bkw_edge_palette_batch_BKWEdgePaletteMaximum_single_row", "BKWEdgePaletteMaximum.single_row", "BKWSevenThreshold.q",
         "BKWEdgePaletteMaximum.high_endpoint"),
        ("bkw_edge_palette_batch_BKWEdgePaletteMaximum_solve_maximum", "BKWEdgePaletteMaximum.solve_maximum", "BKWSevenThreshold.q",
         "BKWEdgePaletteMaximum.maximum_shore"),
        ("bkw_edge_palette_batch_BKWEdgePaletteMaximum_simple_unique_maximum", "BKWEdgePaletteMaximum.simple_unique_maximum", "BKWSevenThreshold.q",
         "BKWEdgePaletteMaximum.unique_maximum"),
        ("bkw_edge_palette_batch_BKWEdgePaletteExamples_fork_colored", "BKWEdgePaletteExamples.fork_colored", "BKWSevenThreshold.q",
         "BKWEdgePalette.solve_correct"),
        ("bkw_edge_palette_batch_BKWEdgePaletteExamples_parallel_restricted", "BKWEdgePaletteExamples.parallel_restricted", "BKWSevenThreshold.q",
         "BKWEdgePaletteRestrict.common_edges"),
        ("bkw_edge_palette_batch_BKWEdgePaletteExamples_remote_double_mixed", "BKWEdgePaletteExamples.remote_double_mixed", "BKWSevenThreshold.q",
         "BKWEdgePaletteMaximum.unique_maximum"),
        ("bkw_edge_palette_batch_BKWEdgePaletteTime_agrees", "BKWEdgePaletteTime.agrees", "BKWSevenThreshold.q",
         "BKWEdgePaletteTime.measured"),
        ("bkw_edge_palette_batch_BKWEdgePaletteTime_time_bound", "BKWEdgePaletteTime.time_bound", "BKWSevenThreshold.q",
         "BKWEdgePaletteTime.polynomial"),
        ("bkw_edge_palette_batch_BKWEdgePaletteTime_tight_time_bound", "BKWEdgePaletteTime.tight_time_bound", "BKWSevenThreshold.q",
         "BKWEdgePaletteTime.measured_tight"),
        ("bkw_edge_palette_batch_BKWEdgePaletteTime_maximum_time_bound", "BKWEdgePaletteTime.maximum_time_bound", "BKWSevenThreshold.q",
         "BKWEdgePaletteTime.measured_maximum"),
        ("ert_core_batch_ERTPathLists_path_wide_or_uniform", "ERTPathLists.path_wide_or_uniform", "BKWSevenThreshold.q",
         "ERTPathLists.step_wide"),
        ("ert_core_batch_ERTThetaPairs_ends", "ERTThetaPairs.ends", "BKWSevenThreshold.q",
         "ERTThetaPairs.three_wide"),
        ("ert_core_batch_ERTTheta_theta_two_choosable", "ERTTheta.theta_two_choosable", "BKWSevenThreshold.q",
         "ERTThetaPairs.ends"),
        ("ert_core_batch_ERTTheta_ert_theta", "ERTTheta.ert_theta", "BKWSevenThreshold.q",
         "ERTTheta.theta_two_choosable"),
        ("ert_core_batch_ERTThetaParity_iff_even", "ERTThetaParity.iff_even", "BKWSevenThreshold.q",
         "ERTThetaParity.even_of_binary"),
        ("ert_core_batch_ERTCoreLists_core_iff", "ERTCoreLists.core_iff", "BKWSevenThreshold.q",
         "ERTCoreLists.peel_iff"),
        ("ert_core_batch_ERTCoreLists_theta_components", "ERTCoreLists.theta_components", "BKWSevenThreshold.q",
         "ERTTheta.theta_two_choosable"),
        ("ert_core_batch_ERTTotal_local_lists", "ERTTotal.local_lists", "BKWSevenThreshold.q",
         "ERTTotal.bipartite"),
        ("ert_core_batch_ERTTotal_theta_core", "ERTTotal.theta_core", "BKWSevenThreshold.q",
         "ERTTotal.core_budget"),
        ("ert_core_batch_ERTTwoByMany_four_obstruction", "ERTTwoByMany.four_obstruction", "BKWSevenThreshold.q",
         "ERTTwoByMany.lists_size"),
        ("ert_core_batch_ERTTwoByMany_iff_three", "ERTTwoByMany.iff_three", "BKWSevenThreshold.q",
         "ERTTwoByMany.four_obstruction"),
        ("ert_core_batch_ERTTwoByMany_five_three", "ERTTwoByMany.five_three", "BKWSevenThreshold.q",
         "ERTTwoByMany.two_small"),
        ("ert_core_batch_ERTThetaAlgorithm_solve_sound", "ERTThetaAlgorithm.solve_sound", "BKWSevenThreshold.q",
         "ERTThetaAlgorithm.fixed_sound"),
        ("ert_core_batch_ERTThetaAlgorithm_solve_complete", "ERTThetaAlgorithm.solve_complete", "BKWSevenThreshold.q",
         "ERTThetaPairs.ends"),
        ("ert_core_batch_ERTThetaAlgorithm_solve_tests", "ERTThetaAlgorithm.solve_tests", "BKWSevenThreshold.q",
         "ERTThetaAlgorithm.fixed_tests"),
        ("four_square_batch_BKWTensorDifference_coefficient", "BKWTensorDifference.coefficient", "BKWSevenThreshold.q",
         "BKWTensorDifference.grid_moment"),
        ("four_square_batch_BKWFourWeights_cubic_quotient", "BKWFourWeights.cubic_quotient", "BKWSevenThreshold.q",
         "BKWFourWeights.quotient_moments"),
        ("four_square_batch_BKWFourWeights_column_value", "BKWFourWeights.column_value", "BKWSevenThreshold.q",
         "BKWFourWeights.product_five"),
        ("four_square_batch_BKWFourMissing_forced_of_nonzero", "BKWFourMissing.forced_of_nonzero", "BKWSevenThreshold.q",
         "BKWFourMissing.missing_in_row"),
        ("four_square_batch_BKWFourMissing_product_columns", "BKWFourMissing.product_columns", "BKWSevenThreshold.q",
         "BKWFourMissing.forced_of_nonzero"),
        ("four_square_batch_BKWFourPolynomial_moments", "BKWFourPolynomial.moments", "BKWSevenThreshold.q",
         "BKWFourWeights.moments"),
        ("four_square_batch_BKWFourPolynomial_split_grid", "BKWFourPolynomial.split_grid", "BKWSevenThreshold.q",
         "BKWFourPolynomial.eval_eq"),
        ("four_square_batch_BKWFourGuards_admissible", "BKWFourGuards.admissible", "BKWSevenThreshold.q",
         "BKWFourGuards.links"),
        ("four_square_batch_BKWFourGuards_guard_square", "BKWFourGuards.guard_square", "BKWSevenThreshold.q",
         "BKWFourGuards.admissible"),
        ("four_square_batch_BKWFourGuards_scalar_identity", "BKWFourGuards.scalar_identity", "BKWSevenThreshold.q",
         "BKWFourGuards.guard_square"),
        ("four_square_batch_BKWFourTrace_sample_eq", "BKWFourTrace.sample_eq", "BKWSevenThreshold.q",
         "BKWFourTrace.trace_permutation"),
        ("four_square_batch_BKWFourTrace_folded_eq", "BKWFourTrace.folded_eq", "BKWSevenThreshold.q",
         "BKWFourTrace.sample_eq"),
        ("four_square_batch_BKWScanBlocks_cut", "BKWScanBlocks.cut", "BKWSevenThreshold.q",
         "BKWScanBlocks.frontier"),
        ("four_square_batch_BKWScanBlocks_assemble", "BKWScanBlocks.assemble", "BKWSevenThreshold.q",
         "BKWScanBlocks.cut"),
        ("four_square_batch_BKWFourScan_numerical", "BKWFourScan.numerical", "BKWSevenThreshold.q",
         "BKWScanBlocks.assemble"),
        ("four_square_batch_BKWFourCoefficient_coefficient_of_scan", "BKWFourCoefficient.coefficient_of_scan", "BKWSevenThreshold.q",
         "BKWTensorDifference.coefficient"),
        ("four_square_batch_BKWFourLists_sufficient", "BKWFourLists.sufficient", "BKWSevenThreshold.q",
         "MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero"),
        ("four_square_batch_BKWFourFour_key_coefficient", "BKWFourFour.key_coefficient", "BKWSevenThreshold.q",
         "BKWFourCoefficient.coefficient_of_scan"),
        ("four_square_batch_BKWFourFour_four_six_five", "BKWFourFour.four_six_five", "BKWSevenThreshold.q",
         "BKWFourFour.key_coefficient"),
        ("four_square_batch_BKWFourFour_conjecture_C_four_four", "BKWFourFour.conjecture_C_four_four", "BKWSevenThreshold.q",
         "BKWFourFour.four_six_five"),
        ("four_square_batch_BKWFourBoundary_edge_floor", "BKWFourBoundary.edge_floor", "BKWSevenThreshold.q",
         "BKWFourBoundary.impossible_codes"),
        ("four_square_batch_BKWFourBoundary_vertex_floor", "BKWFourBoundary.vertex_floor", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.uniform_failure"),
        ("four_square_batch_BKWFourFour_sharp_budgets", "BKWFourFour.sharp_budgets", "BKWSevenThreshold.q",
         "BKWFourBoundary.vertex_floor"),
        ('cgmn_square_lists_CGMNLemmaEight_augmented_profile', 'CGMNLemmaEight.augmented_profile', "BKWSevenThreshold.q", 'CGMNUniqueOrder.canonical_scores'),
        ('cgmn_square_lists_CGMNLemmaEight_profile_coloring', 'CGMNLemmaEight.profile_coloring', "BKWSevenThreshold.q", 'CGMNLemmaEight.augmented_profile'),
        ('cgmn_square_lists_CGMNSquareExtension_extend_star', 'CGMNSquareExtension.extend_star', "BKWSevenThreshold.q", 'CGMNLemmaEight.profile_coloring'),
        ('cgmn_square_lists_CGMNSquareExtension_hall_extension', 'CGMNSquareExtension.hall_extension', "BKWSevenThreshold.q", 'CGMNSquareExtension.extend_star'),
        ('cgmn_square_lists_CGMNSquareExtension_triangular_square', 'CGMNSquareExtension.triangular_square', "BKWSevenThreshold.q", 'CGMNSquareExtension.large_star_extension'),
        ('cgmn_square_lists_CGMNSquareExtension_separated_square', 'CGMNSquareExtension.separated_square', "BKWSevenThreshold.q", 'CGMNSquareExtension.large_star_extension'),
        ('cgmn_square_lists_CGMNSquareExtension_separated_square_total', 'CGMNSquareExtension.separated_square_total', "BKWSevenThreshold.q", 'CGMNSquareExtension.separated_square'),
        ('cgmn_square_lists_CGMNSquareExtension_high_total', 'CGMNSquareExtension.high_total', "BKWSevenThreshold.q", 'CGMNSquareExtension.high_count'),
        ('cgmn_augmented_directions_CGMNCliqueRankTransport_unique_orientation', 'CGMNCliqueRankTransport.unique_orientation', "BKWSevenThreshold.q", 'CGMNCliqueRankTransport.all_ordered'),
        ('cgmn_augmented_directions_CGMNCliqueRankTransport_edge_bijective', 'CGMNCliqueRankTransport.edge_bijective', "BKWSevenThreshold.q", 'CGMNCliqueRankTransport.edgeLabel'),
        ('cgmn_augmented_directions_CGMNCliqueRankTransport_choose', 'CGMNCliqueRankTransport.choose', "BKWSevenThreshold.q", 'CGMNCliqueParity.corollary_11'),
        ('cgmn_augmented_directions_CGMNAugmentedDirections_clique_partition', 'CGMNAugmentedDirections.clique_partition', "BKWSevenThreshold.q", 'CGMNAugmentedDirections.owner_nodes'),
        ('cgmn_augmented_directions_CGMNAugmentedDirections_canonical_outdegrees', 'CGMNAugmentedDirections.canonical_outdegrees', "BKWSevenThreshold.q", 'CGMNCliqueRankTransport.draw_total'),
        ('cgmn_augmented_directions_CGMNAugmentedDirections_proposition_12', 'CGMNAugmentedDirections.proposition_12', "BKWSevenThreshold.q", 'CGMNAugmentedDirections.canonical_outdegrees'),
        ('cgmn_augmented_directions_CGMNAugmentedDirections_profile_coloring', 'CGMNAugmentedDirections.profile_coloring', "BKWSevenThreshold.q", 'CGMNAugmentedDirections.proposition_12'),
        ('cgmn_augmented_directions_CGMNAugmentedDirections_lemma_8', 'CGMNAugmentedDirections.lemma_8', "BKWSevenThreshold.q", 'CGMNAugmentedDirections.profile_coloring'),
        ('bkw_small_bipartite_BKWRectangleRestriction_pullback_profile', 'BKWRectangleRestriction.pullback_profile', "BKWSevenThreshold.q", 'BKWRectangleRestriction.fill_large_at'),
        ('bkw_small_bipartite_BKWBalancedSubgraphs_pullback_uniform', 'BKWBalancedSubgraphs.pullback_uniform', "BKWSevenThreshold.q", 'BKWRectangleRestriction.pullback_profile'),
        ('bkw_small_bipartite_BKWBalancedSubgraphs_components', 'BKWBalancedSubgraphs.components', "BKWSevenThreshold.q", 'BKWBalancedSubgraphs.pullback_uniform'),
        ('bkw_small_bipartite_BKWBalancedSubgraphs_three_profile', 'BKWBalancedSubgraphs.three_profile', "BKWSevenThreshold.q", 'BKWRectangleRestriction.pullback_profile'),
        ('bkw_small_bipartite_BKWBalancedSubgraphs_three_components', 'BKWBalancedSubgraphs.three_components', "BKWSevenThreshold.q", 'BKWBalancedSubgraphs.components'),
        ('bkw_small_bipartite_BKWBalancedSubgraphs_core_components', 'BKWBalancedSubgraphs.core_components', "BKWSevenThreshold.q", 'BKWCoreTransfer.lift_mixed'),
        ('bkw_small_bipartite_BKWBalancedExamples_punctured_leaf_mixed', 'BKWBalancedExamples.punctured_leaf_mixed', "BKWSevenThreshold.q", 'BKWCoreTransfer.lift_mixed'),
        ('bkw_small_bipartite_BKWBalancedOrder_degree_le_opposite', 'BKWBalancedOrder.degree_le_opposite', "BKWSevenThreshold.q", 'BKWEightConfigurations.neighbor_count'),
        ('bkw_small_bipartite_BKWBalancedOrder_thin_shore', 'BKWBalancedOrder.thin_shore', "BKWSevenThreshold.q", 'BKWBalancedOrder.degree_le_opposite'),
        ('bkw_small_bipartite_BKWBalancedOrder_either_shore', 'BKWBalancedOrder.either_shore', "BKWSevenThreshold.q", 'BKWBalancedOrder.thin_shore'),
        ('bkw_small_bipartite_BKWBalancedOrder_order_bound', 'BKWBalancedOrder.order_bound', "BKWSevenThreshold.q", 'BKWBalancedOrder.either_shore'),
        ('bkw_small_bipartite_BKWBalancedOrder_six_vertices', 'BKWBalancedOrder.six_vertices', "BKWSevenThreshold.q", 'BKWBalancedOrder.either_shore'),
        ('bkw_small_bipartite_BKWThinRectangles_solve_local', 'BKWThinRectangles.solve_local', "BKWSevenThreshold.q", 'BKWShorePrecolor.local_edges'),
        ('bkw_small_bipartite_BKWThinRectangles_rectangle', 'BKWThinRectangles.rectangle', "BKWSevenThreshold.q", 'BKWThinRectangles.solve_local'),
        ('bkw_small_bipartite_BKWThinRectangles_mixed', 'BKWThinRectangles.mixed', "BKWSevenThreshold.q", 'BKWThinRectangles.rectangle'),
        ('bkw_regular_residual_BKWRegularLists_used_all', 'BKWRegularLists.used_all', "BKWSevenThreshold.q", 'BKWSevenChoice.star_injection'),
        ('bkw_regular_residual_BKWRegularLists_fixed_iff', 'BKWRegularLists.fixed_iff', "BKWSevenThreshold.q", 'BKWRegularLists.used_all'),
        ('bkw_regular_residual_BKWRegularLists_from_vertex', 'BKWRegularLists.from_vertex', "BKWSevenThreshold.q", 'MZNCompleteBipartite.edgeStage_correct'),
        ('bkw_regular_residual_BKWRegularLists_recover_vertex', 'BKWRegularLists.recover_vertex', "BKWSevenThreshold.q", 'BKWRegularLists.rest_mem'),
        ('bkw_regular_residual_BKWRegularLists_regular_iff', 'BKWRegularLists.regular_iff', "BKWSevenThreshold.q", 'BKWRegularLists.fixed_iff'),
        ('bkw_regular_residual_BKWSquareBadLists_split_iff', 'BKWSquareBadLists.split_iff', "BKWSevenThreshold.q", 'BKWCompleteBipartite.cross_linked'),
        ('bkw_regular_residual_BKWSquareBadLists_cannot_split', 'BKWSquareBadLists.cannot_split', "BKWSevenThreshold.q", 'BKWSquareBadLists.split_iff'),
        ('bkw_regular_residual_BKWSquareBadLists_explicit_bad', 'BKWSquareBadLists.explicit_bad', "BKWSevenThreshold.q", 'BKWSquareBadLists.cannot_split'),
        ('bkw_regular_residual_BKWSquareBadLists_surplus_two_iff', 'BKWSquareBadLists.surplus_two_iff', "BKWSevenThreshold.q", 'BKWSquareBadLists.padded_failure'),
        ('bkw_regular_residual_BKWSquareBadLists_vertex_two_iff', 'BKWSquareBadLists.vertex_two_iff', "BKWSevenThreshold.q", 'BKWRegularLists.regular_iff'),
        ('bkw_regular_residual_ATColorPartitions_partition', 'ATColorPartitions.partition', "BKWSevenThreshold.q", 'ATColorPartitions.missing_bound'),
        ('bkw_regular_residual_ATColorPartitions_equal_shores', 'ATColorPartitions.equal_shores', "BKWSevenThreshold.q", 'ATColorPartitions.partition'),
        ('bkw_regular_residual_ATColorPartitions_square_total', 'ATColorPartitions.square_total', "BKWSevenThreshold.q", 'BKWRegularLists.regular_iff'),
        ('bkw_regular_residual_ERTSevenTriples_row_obstruction', 'ERTSevenTriples.row_obstruction', "BKWSevenThreshold.q", 'ERTSevenTriples.monochrome'),
        ('bkw_regular_residual_ERTSevenTriples_nonchoosable', 'ERTSevenTriples.nonchoosable', "BKWSevenThreshold.q", 'ERTSevenTriples.row_obstruction'),
        ('bkw_regular_residual_ERTSevenTriples_total_obstruction', 'ERTSevenTriples.total_obstruction', "BKWSevenThreshold.q", 'ERTSevenTriples.nonchoosable'),
        ('bkw_regular_residual_ERTSevenTriples_exact_three_four', 'ERTSevenTriples.exact_three_four', "BKWSevenThreshold.q", 'ATColorPartitions.square_total'),
        ('bkw_regular_residual_ERTSevenTriples_exact_seven_eight', 'ERTSevenTriples.exact_seven_eight', "BKWSevenThreshold.q", 'ATColorPartitions.square_total'),
        ("five_square_batch_BKWFiveOrbit_sum_cyclic", "BKWFiveOrbit.sum_cyclic", "BKWSevenThreshold.q",
         "BKWFiveOrbit.index_bijective"),
        ("five_square_batch_BKWFiveNorm_exponent_sum", "BKWFiveNorm.exponent_sum", "BKWSevenThreshold.q",
         "BKWFiveNorm.difference"),
        ("five_square_batch_BKWFiveNorm_coeff_mono", "BKWFiveNorm.coeff_mono", "BKWSevenThreshold.q",
         "BKWFiveNorm.prod_monomials"),
        ("five_square_batch_BKWFiveNorm_mixed_sum", "BKWFiveNorm.mixed_sum", "BKWSevenThreshold.q",
         "BKWFiveNorm.mixed"),
        ("five_square_batch_BKWFiveNorm_mixed_move", "BKWFiveNorm.mixed_move", "BKWSevenThreshold.q",
         "BKWFiveNorm.plus"),
        ("five_square_batch_BKWFiveNorm_invariant", "BKWFiveNorm.invariant", "BKWSevenThreshold.q",
         "BKWFiveNorm.lift_apply"),
        ("five_square_batch_BKWFiveNorm_coeff_additive", "BKWFiveNorm.coeff_additive", "BKWSevenThreshold.q",
         "BKWFiveNorm.mixed_sum"),
        ("five_square_batch_BKWFiveNorm_coeff_fold", "BKWFiveNorm.coeff_fold", "BKWSevenThreshold.q",
         "BKWFiveNorm.coeff_additive"),
        ("five_square_batch_BKWFiveGraph_fold_block", "BKWFiveGraph.fold_block", "BKWSevenThreshold.q",
         "BKWFiveGraph.rowNodes"),
        ("five_square_batch_BKWFiveGraph_reduce_mod_five", "BKWFiveGraph.reduce_mod_five", "BKWSevenThreshold.q",
         "BKWFiveGraph.fold_block"),
        ("five_square_batch_BKWFiveGraph_degree_bound", "BKWFiveGraph.degree_bound", "BKWSevenThreshold.q",
         "@MvPolynomial.totalDegree_rename_le"),
        ("five_square_batch_BKWFiveGraph_all_conflicts", "BKWFiveGraph.all_conflicts", "BKWSevenThreshold.q",
         "BKWFiveGraph.shifted_slots"),
        ("five_square_batch_BKWFiveGraph_separate", "BKWFiveGraph.separate", "BKWSevenThreshold.q",
         "BKWFiveGraph.polynomial"),
        ("five_square_batch_BKWFiveLists_local_lists", "BKWFiveLists.local_lists", "BKWSevenThreshold.q",
         "BKWFiveLists.exponent_profile"),
        ("five_square_batch_BKWFiveFoldedTerms_clique_terms", "BKWFiveFoldedTerms.clique_terms", "BKWSevenThreshold.q",
         "@Matrix.det_vandermonde"),
        ("five_square_batch_BKWFiveFoldedTerms_coefficient_sum", "BKWFiveFoldedTerms.coefficient_sum", "BKWSevenThreshold.q",
         "BKWFiveFoldedTerms.coefficient_side"),
        ("five_square_batch_BKWFiveFoldedPermutations_good_of_powers", "BKWFiveFoldedPermutations.good_of_powers", "BKWSevenThreshold.q",
         "BKWFiveFoldedPermutations.powers_iff"),
        ("five_square_batch_BKWFiveFoldedPermutations_partner_powers", "BKWFiveFoldedPermutations.partner_powers", "BKWSevenThreshold.q",
         "BKWFiveFoldedPermutations.partner_value"),
        ("five_square_batch_BKWFiveFoldedPermutations_partner_sign", "BKWFiveFoldedPermutations.partner_sign", "BKWSevenThreshold.q",
         "@Equiv.Perm.sign_swap'"),
        ("five_square_batch_BKWFiveFoldedValue_column_sum", "BKWFiveFoldedValue.column_sum", "BKWSevenThreshold.q",
         "BKWFiveFoldedPermutations.good_of_powers"),
        ("five_square_batch_BKWFiveFoldedValue_count_rows", "BKWFiveFoldedValue.count_rows", "BKWSevenThreshold.q",
         "BKWFiveFoldedValue.split_perm"),
        ("five_square_batch_BKWFiveFoldedValue_coefficient", "BKWFiveFoldedValue.coefficient", "BKWSevenThreshold.q",
         "BKWFiveFoldedTerms.coefficient_sum"),
        ("five_square_batch_BKWFiveFive_coefficient_mod_five", "BKWFiveFive.coefficient_mod_five", "BKWSevenThreshold.q",
         "BKWFiveGraph.reduce_mod_five"),
        ("five_square_batch_BKWFiveFive_coefficient_nonzero", "BKWFiveFive.coefficient_nonzero", "BKWSevenThreshold.q",
         "BKWFiveFive.coefficient_mod_five"),
        ("five_square_batch_BKWFiveFive_matching_lists", "BKWFiveFive.matching_lists", "BKWSevenThreshold.q",
         "BKWFiveLists.local_lists"),
        ("five_square_batch_BKWFiveFive_conjecture_C_five_five", "BKWFiveFive.conjecture_C_five_five", "BKWSevenThreshold.q",
         "BKWFiveFive.matching_lists"),
        ("five_square_batch_BKWFiveFive_vertex_floor", "BKWFiveFive.vertex_floor", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.uniform_failure"),
        ("five_square_batch_BKWFiveFive_sharp_budgets", "BKWFiveFive.sharp_budgets", "BKWSevenThreshold.q",
         "BKWFiveFive.vertex_floor"),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedRanks_good_of_compatible', 'BKWPrimeFoldedRanks.good_of_compatible', "BKWSevenThreshold.q", 'BKWPrimeFoldedRanks.compatible'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedRanks_partner_compatible', 'BKWPrimeFoldedRanks.partner_compatible', "BKWSevenThreshold.q", 'BKWPrimeFoldedRanks.value_at_small'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedOffsets_offsets_once', 'BKWPrimeFoldedOffsets.offsets_once', "BKWSevenThreshold.q", 'BKWPrimeFoldedOffsets.cyclicOffset'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedOffsets_negate_offset', 'BKWPrimeFoldedOffsets.negate_offset', "BKWSevenThreshold.q", 'BKWPrimeFoldedOffsets.cyclicOffset'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedOffsets_canonical_sign', 'BKWPrimeFoldedOffsets.canonical_sign', "BKWSevenThreshold.q", 'BKWPrimeFoldedOffsets.twice_value'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedCount_count_rows', 'BKWPrimeFoldedCount.count_rows', "BKWSevenThreshold.q", 'BKWPrimeFoldedCount.two_images'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedTerms_clique_terms', 'BKWPrimeFoldedTerms.clique_terms', "BKWSevenThreshold.q", 'BKWPrimeFoldedTerms.exp'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedTerms_coefficient_sum', 'BKWPrimeFoldedTerms.coefficient_sum', "BKWSevenThreshold.q", 'BKWPrimeFoldedTerms.coefficient_side'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedValue_column_sum', 'BKWPrimeFoldedValue.column_sum', "BKWSevenThreshold.q", 'BKWPrimeFoldedTerms.powers_iff'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedValue_coefficient_factorial', 'BKWPrimeFoldedValue.coefficient_factorial', "BKWSevenThreshold.q", 'BKWPrimeFoldedTerms.coefficient_sum'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedValue_coefficient_nonzero', 'BKWPrimeFoldedValue.coefficient_nonzero', "BKWSevenThreshold.q", 'BKWPrimeFoldedValue.coefficient_factorial'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedValue_prime_coefficient', 'BKWPrimeFoldedValue.prime_coefficient', "BKWSevenThreshold.q", 'BKWPrimeFoldedValue.reversed_coefficient'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedExamples_two', 'BKWPrimeFoldedExamples.two', "BKWSevenThreshold.q", 'BKWPrimeFoldedValue.reversed_coefficient'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedExamples_five', 'BKWPrimeFoldedExamples.five', "BKWSevenThreshold.q", 'BKWPrimeFoldedValue.reversed_coefficient'),
        ('bkw_prime_folded_coefficient_BKWPrimeFoldedExamples_same_order_three', 'BKWPrimeFoldedExamples.same_order_three', "BKWSevenThreshold.q", 'BKWPrimeFoldedValue.coefficient_factorial'),
        ("prime_square_batch_BKWPrimeOrbit_fiber_count", "BKWPrimeOrbit.fiber_count", "BKWSevenThreshold.q",
         "BKWPrimeOrbit.fiberAction"),
        ("prime_square_batch_BKWPrimeOrbit_by_value", "BKWPrimeOrbit.by_value", "BKWSevenThreshold.q",
         "@Fintype.sum_fiberwise"),
        ("prime_square_batch_BKWPrimeOrbit_sum_cyclic", "BKWPrimeOrbit.sum_cyclic", "BKWSevenThreshold.q",
         "BKWPrimeOrbit.fiber_count"),
        ("prime_square_batch_BKWPrimeNorm_exponent_sum", "BKWPrimeNorm.exponent_sum", "BKWSevenThreshold.q",
         "BKWPrimeNorm.difference"),
        ("prime_square_batch_BKWPrimeNorm_coeff_mono", "BKWPrimeNorm.coeff_mono", "BKWSevenThreshold.q",
         "BKWPrimeNorm.prod_monomials"),
        ("prime_square_batch_BKWPrimeNorm_mixed_sum", "BKWPrimeNorm.mixed_sum", "BKWSevenThreshold.q",
         "BKWPrimeNorm.mixed"),
        ("prime_square_batch_BKWPrimeNorm_mixed_move", "BKWPrimeNorm.mixed_move", "BKWSevenThreshold.q",
         "BKWPrimeNorm.plus"),
        ("prime_square_batch_BKWPrimeNorm_invariant", "BKWPrimeNorm.invariant", "BKWSevenThreshold.q",
         "BKWPrimeNorm.lift_apply"),
        ("prime_square_batch_BKWPrimeNorm_coeff_additive", "BKWPrimeNorm.coeff_additive", "BKWSevenThreshold.q",
         "BKWPrimeNorm.mixed_sum"),
        ("prime_square_batch_BKWPrimeNorm_coeff_fold", "BKWPrimeNorm.coeff_fold", "BKWSevenThreshold.q",
         "BKWPrimeNorm.coeff_additive"),
        ("prime_square_batch_BKWPrimeCells_negate_index", "BKWPrimeCells.negate_index", "BKWSevenThreshold.q",
         "BKWPrimeFoldedOffsets.negate_offset"),
        ("prime_square_batch_BKWPrimeCells_folded_nodes", "BKWPrimeCells.folded_nodes", "BKWSevenThreshold.q",
         "BKWPrimeCells.negate_index"),
        ("prime_square_batch_BKWPrimeCells_fold_block", "BKWPrimeCells.fold_block", "BKWSevenThreshold.q",
         "BKWPrimeCells.folded_nodes"),
        ("prime_square_batch_BKWPrimeCells_reduce_mod_prime", "BKWPrimeCells.reduce_mod_prime", "BKWSevenThreshold.q",
         "BKWPrimeCells.fold_block"),
        ("prime_square_batch_BKWPrimeDegree_pair_count", "BKWPrimeDegree.pair_count", "BKWSevenThreshold.q",
         "BKWPrimeDegree.pairs"),
        ("prime_square_batch_BKWPrimeDegree_degree_bound", "BKWPrimeDegree.degree_bound", "BKWSevenThreshold.q",
         "BKWPrimeDegree.pair_count"),
        ("prime_square_batch_BKWPrimeDegree_target_degree", "BKWPrimeDegree.target_degree", "BKWSevenThreshold.q",
         "BKWPrimeNorm.lift"),
        ("prime_square_batch_BKWPrimeClash_all_conflicts", "BKWPrimeClash.all_conflicts", "BKWSevenThreshold.q",
         "BKWPrimeClash.shifted_slots"),
        ("prime_square_batch_BKWPrimeClash_separate", "BKWPrimeClash.separate", "BKWSevenThreshold.q",
         "BKWPrimeCells.polynomial"),
        ("prime_square_batch_BKWPrimeLists_grid_budget", "BKWPrimeLists.grid_budget", "BKWSevenThreshold.q",
         "BKWPrimeLists.slots"),
        ("prime_square_batch_BKWPrimeLists_local_lists", "BKWPrimeLists.local_lists", "BKWSevenThreshold.q",
         "BKWPrimeLists.grid_budget"),
        ("prime_square_batch_BKWPrimeSquare_coefficient_mod_prime", "BKWPrimeSquare.coefficient_mod_prime", "BKWSevenThreshold.q",
         "BKWPrimeCells.reduce_mod_prime"),
        ("prime_square_batch_BKWPrimeSquare_coefficient_nonzero", "BKWPrimeSquare.coefficient_nonzero", "BKWSevenThreshold.q",
         "BKWPrimeSquare.coefficient_mod_prime"),
        ("prime_square_batch_BKWPrimeSquare_matching_lists", "BKWPrimeSquare.matching_lists", "BKWSevenThreshold.q",
         "BKWPrimeLists.local_lists"),
        ("prime_square_batch_BKWPrimeSquare_conjecture_C_prime_square", "BKWPrimeSquare.conjecture_C_prime_square", "BKWSevenThreshold.q",
         "BKWPrimeSquare.matching_lists"),
        ("prime_square_batch_BKWPrimeSquare_sharp_budgets", "BKWPrimeSquare.sharp_budgets", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.uniform_failure"),
        ('bkw_arbitrary_matching_lists_BKWMatchingExtension_exists_permutation', 'BKWMatchingExtension.exists_permutation', "BKWSevenThreshold.q", 'BKWMatchingExtension.extendList_spec'),
        ('bkw_arbitrary_matching_lists_BKWMatchingExtension_matching_iff_permutation', 'BKWMatchingExtension.matching_iff_permutation', "BKWSevenThreshold.q", 'BKWMatchingExtension.exists_permutation'),
        ('bkw_arbitrary_matching_lists_BKWMatchingBudget_on_matching', 'BKWMatchingBudget.on_matching', "BKWSevenThreshold.q", 'BKWMatchingExtension.exists_permutation'),
        ('bkw_arbitrary_matching_lists_BKWMatchingBudget_either_shore', 'BKWMatchingBudget.either_shore', "BKWSevenThreshold.q", 'BKWMatchingBudget.on_matching'),
        ('bkw_arbitrary_matching_lists_BKWMatchingBudget_from_actual_sizes', 'BKWMatchingBudget.from_actual_sizes', "BKWSevenThreshold.q", 'BKWMatchingBudget.either_shore'),
        ('bkw_arbitrary_matching_lists_BKWMatchingObstruction_stars_card', 'BKWMatchingObstruction.stars_card', "BKWSevenThreshold.q", 'BKWMatchingObstruction.stars'),
        ('bkw_arbitrary_matching_lists_BKWMatchingObstruction_impossible', 'BKWMatchingObstruction.impossible', "BKWSevenThreshold.q", 'BKWMatchingObstruction.avoids_full_star'),
        ('bkw_arbitrary_matching_lists_BKWMatchingObstruction_all_orders', 'BKWMatchingObstruction.all_orders', "BKWSevenThreshold.q", 'BKWMatchingObstruction.stars_card'),
        ('bkw_arbitrary_matching_lists_BKWMatchingTables_indexed_iff', 'BKWMatchingTables.indexed_iff', "BKWSevenThreshold.q", 'BKWMatchingTables.read_legal'),
        ('bkw_arbitrary_matching_lists_BKWMatchingTables_bad_tables', 'BKWMatchingTables.bad_tables', "BKWSevenThreshold.q", 'BKWMatchingTables.indexed_iff'),
        ('bkw_arbitrary_matching_lists_BKWPrimeMatchingLists_prescribed', 'BKWPrimeMatchingLists.prescribed', "BKWSevenThreshold.q", 'BKWMatchingBudget.either_shore'),
        ('bkw_arbitrary_matching_lists_BKWPrimeMatchingLists_endpoint_tables', 'BKWPrimeMatchingLists.endpoint_tables', "BKWSevenThreshold.q", 'BKWPrimeMatchingLists.actual'),
        ('bkw_arbitrary_matching_lists_BKWMatchingExamples_one', 'BKWMatchingExamples.one', "BKWSevenThreshold.q", 'BKWMatchingBudget.Diagonal'),
        ('bkw_arbitrary_matching_lists_BKWMatchingExamples_saving_five', 'BKWMatchingExamples.saving_five', "BKWSevenThreshold.q", 'BKWPrimeMatchingLists.prescribed'),
        ('bkw_arbitrary_matching_lists_BKWMatchingExamples_seven_of_nine', 'BKWMatchingExamples.seven_of_nine', "BKWSevenThreshold.q", 'BKWMatchingObstruction.impossible'),
        ("six_square_batch_BKWLatinBorder_restore", "BKWLatinBorder.restore", "BKWSevenThreshold.q",
         "BKWLatinBorder.normalize"),
        ("six_square_batch_BKWLatinSign_normalize_sign", "BKWLatinSign.normalize_sign", "BKWSevenThreshold.q",
         "BKWLatinSign.sign_with_border"),
        ("six_square_batch_BKWLatinSign_signed_sum", "BKWLatinSign.signed_sum", "BKWSevenThreshold.q",
         "BKWLatinSign.normalize_sign"),
        ("six_square_batch_BKWLatinRelabel_conjugate_sum", "BKWLatinRelabel.conjugate_sum", "BKWSevenThreshold.q",
         "BKWLatinRelabel.fiberIso"),
        ("six_square_batch_BKWLatinTrade_flips", "BKWLatinTrade.flips", "BKWSevenThreshold.q",
         "BKWLatinTrade.transformed"),
        ("six_square_batch_BKWLatinTrade_vanishes", "BKWLatinTrade.vanishes", "BKWSevenThreshold.q",
         "BKWLatinTrade.involution"),
        ("six_square_batch_BKWLatinTypes_short_vanishes", "BKWLatinTypes.short_vanishes", "BKWSevenThreshold.q",
         "BKWLatinTrade.vanishes"),
        ("six_square_batch_BKWLatinIndex_pack_correct", "BKWLatinIndex.pack_correct", "BKWSevenThreshold.q",
         "BKWLatinIndex.read_correct"),
        ("six_square_batch_BKWLatinClassify_block", "BKWLatinClassify.block", "BKWSevenThreshold.q",
         "BKWLatinRowCert0.block_0"),
        ("six_square_batch_BKWLatinClassify_classified", "BKWLatinClassify.classified", "BKWSevenThreshold.q",
         "BKWLatinClassify.block"),
        ("six_square_batch_BKWLatinClassify_long_count", "BKWLatinClassify.long_count", "BKWSevenThreshold.q",
         "BKWLatinClassify.block"),
        ("six_square_batch_BKWLatinSixReduction_index_sum", "BKWLatinSixReduction.index_sum", "BKWSevenThreshold.q",
         "BKWLatinSixReduction.wrong_first"),
        ("six_square_batch_BKWLatinSixReduction_compare_rows", "BKWLatinSixReduction.compare_rows", "BKWSevenThreshold.q",
         "BKWLatinRelabel.conjugate_sum"),
        ("six_square_batch_BKWLatinSixReduction_classified_sum", "BKWLatinSixReduction.classified_sum", "BKWSevenThreshold.q",
         "BKWLatinSixReduction.fixed_vanishes"),
        ("six_square_batch_BKWLatinSixReduction_reduced_sum", "BKWLatinSixReduction.reduced_sum", "BKWSevenThreshold.q",
         "BKWLatinSixReduction.index_sum"),
        ("six_square_batch_BKWLatinSixReduction_shift_sum", "BKWLatinSixReduction.shift_sum", "BKWSevenThreshold.q",
         "BKWLatinSixReduction.shiftEquiv"),
        ("six_square_batch_BKWSquareSixWeights_divided_eval", "BKWSquareSixWeights.divided_eval", "BKWSevenThreshold.q",
         "BKWSquareSixWeights.divided_moment"),
        ("six_square_batch_BKWSquareSixColumns_column_value", "BKWSquareSixColumns.column_value", "BKWSevenThreshold.q",
         "BKWSquareSixWeights.divided_eval"),
        ("six_square_batch_BKWSquareSixColumns_forced_of_nonzero", "BKWSquareSixColumns.forced_of_nonzero", "BKWSevenThreshold.q",
         "BKWSquareSixColumns.column_value"),
        ("six_square_batch_BKWSquareSixColumns_forced_column", "BKWSquareSixColumns.forced_column", "BKWSevenThreshold.q",
         "BKWSquareSixColumns.column_value"),
        ("six_square_batch_BKWSquareSixBorder_read_ready", "BKWSquareSixBorder.read_ready", "BKWSevenThreshold.q",
         "BKWSquareSixBorder.advance_nonzero"),
        ("six_square_batch_BKWSquareSixBorder_interior_value", "BKWSquareSixBorder.interior_value", "BKWSevenThreshold.q",
         "BKWSquareSixBorder.advance_sign"),
        ("six_square_batch_BKWSquareSixPolynomial_degree_bound", "BKWSquareSixPolynomial.degree_bound", "BKWSevenThreshold.q",
         "BKWSquareSixPolynomial.corePoly"),
        ("six_square_batch_BKWSquareSixPolynomial_moments", "BKWSquareSixPolynomial.moments", "BKWSevenThreshold.q",
         "BKWSquareSixWeights.left_moment"),
        ("six_square_batch_BKWSquareSixPolynomial_grid_extraction", "BKWSquareSixPolynomial.grid_extraction", "BKWSevenThreshold.q",
         "BKWTensorDifference.coefficient"),
        ("six_square_batch_BKWSquareSixValue_vand_sign", "BKWSquareSixValue.vand_sign", "BKWSevenThreshold.q",
         "BKWSquareSixValue.vand_permute"),
        ("six_square_batch_BKWSquareSixValue_column_weight", "BKWSquareSixValue.column_weight", "BKWSevenThreshold.q",
         "BKWSquareSixValue.vand_sign"),
        ("six_square_batch_BKWSquareSixValue_ready_score", "BKWSquareSixValue.ready_score", "BKWSevenThreshold.q",
         "BKWSquareSixValue.column_weight"),
        ("six_square_batch_BKWSquareSixValue_nonzero_ready", "BKWSquareSixValue.nonzero_ready", "BKWSevenThreshold.q",
         "BKWSquareSixColumns.forced_of_nonzero"),
        ("six_square_batch_BKWSquareSixValue_coefficient_sum", "BKWSquareSixValue.coefficient_sum", "BKWSevenThreshold.q",
         "BKWSquareSixPolynomial.grid_extraction"),
        ("six_square_batch_BKWSquareSixLists_output", "BKWSquareSixLists.output", "BKWSevenThreshold.q",
         "BKWSquareSixPolynomial.polynomial"),
        ("six_square_batch_BKWSquareSixLists_local_lists", "BKWSquareSixLists.local_lists", "BKWSevenThreshold.q",
         "BKWSquareSixLists.output"),
        ("six_square_batch_BKWSquareSixConditional_coefficient_formula", "BKWSquareSixConditional.coefficient_formula", "BKWSevenThreshold.q",
         "BKWSquareSixValue.coefficient_sum"),
        ("six_square_batch_BKWSquareSixConditional_coefficient_of_count", "BKWSquareSixConditional.coefficient_of_count", "BKWSevenThreshold.q",
         "BKWSquareSixConditional.coefficient_formula"),
        ("six_square_batch_BKWSquareSixConditional_mixed_of_nonzero", "BKWSquareSixConditional.mixed_of_nonzero", "BKWSevenThreshold.q",
         "BKWSquareSixLists.local_lists"),
        ("six_square_batch_BKWSquareSixConditional_sharp_budgets", "BKWSquareSixConditional.sharp_budgets", "BKWSevenThreshold.q",
         "BKWTheoremCCounterexamples.uniform_failure"),
        ("six_square_batch_BKWSixSix_reduced_excess", "BKWSixSix.reduced_excess", "BKWSevenThreshold.q",
         "BKWLatinSevenValue.signed_count"),
        ("six_square_batch_BKWSixSix_coefficient", "BKWSixSix.coefficient", "BKWSevenThreshold.q",
         "BKWSquareSixConditional.coefficient_of_count"),
        ("six_square_batch_BKWSixSix_side_lists", "BKWSixSix.side_lists", "BKWSevenThreshold.q",
         "BKWSixSix.coefficient"),
        ("six_square_batch_BKWSixSix_other_side_lists", "BKWSixSix.other_side_lists", "BKWSevenThreshold.q",
         "BKWSixSix.side_lists"),
        ("six_square_batch_BKWSixSix_conjecture_C_six_six", "BKWSixSix.conjecture_C_six_six", "BKWSevenThreshold.q",
         "BKWSixSix.coefficient"),
        ("six_square_batch_BKWSixSix_sharp_budgets", "BKWSixSix.sharp_budgets", "BKWSevenThreshold.q",
         "BKWSquareSixConditional.sharp_budgets"),
        ("search_completeness", "AlonSearch.search_of_top_coefficient", "AlonSearch.mem_gridPoints",
         "MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero"),
    ]:
        modified = final.replace(f"(`{old}, #[", f"(`{weaker}, #[", 1)
        # The positive run traverses every root. Each rejection needs only its mutated row.
        modified = modified.replace("for (name, required) in routes do",
                                    f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        helper = missing[1:] if missing.startswith("@") else (missing if missing.startswith(("MonomialOrder.", "MvPolynomial.", "WellFounded.")) else "MathPapers.Combinatorics." + missing)
        expected = f"Alon route omits required helper: MathPapers.Combinatorics.{weaker}, {helper}"
        cases.append((label, modified, expected))
    # The acceptance audit must reject a wrapper around a previous colouring theorem.
    fallback = final.replace("open Lean in\nrun_cmd do",
        "def MathPapers.Combinatorics.BKWTheoremNine.audit_fallback := "
        "@MathPapers.Combinatorics.BKWTheoremSeven.theorem_7b_edges\n\nopen Lean in\nrun_cmd do", 1)
    fallback = fallback.replace("(`BKWTheoremNine.theorem_9_edges, #[", "(`BKWTheoremNine.audit_fallback, #[", 1)
    fallback = fallback.replace("for (name, required) in routes do",
        "for (name, required) in routes.filter (fun row => row.1 == `BKWTheoremNine.audit_fallback) do", 1)
    cases.append(("bkw9_wrapped_colouring", fallback, "BKW Theorem 9 uses a different colouring theorem:"))
    counter_solver = final.replace("open Lean in\nrun_cmd do",
        "def MathPapers.Combinatorics.BKWTheoremCCounterexamples.audit_solver := "
        "@MathPapers.Combinatorics.BKWTotalColoring.solve\n\nopen Lean in\nrun_cmd do", 1)
    counter_solver = counter_solver.replace("(`BKWTheoremCCounterexamples.uniform_impossible, #[",
        "(`BKWTheoremCCounterexamples.audit_solver, #[", 1)
    counter_solver = counter_solver.replace("for (name, required) in routes do",
        "for (name, required) in routes.filter (fun row => row.1 == `BKWTheoremCCounterexamples.audit_solver) do", 1)
    cases.append(("bkw_counter_wrapped_solver", counter_solver, "BKW counterexample uses a colouring solver:"))
    mixed_wrapper = final.replace("open Lean in\nrun_cmd do",
        "def MathPapers.Combinatorics.MZNCompleteBipartite.audit_old_budget := "
        "@MathPapers.Combinatorics.BKWSectionSeven.theorem_C\n\nopen Lean in\nrun_cmd do", 1)
    mixed_wrapper = mixed_wrapper.replace("(`MZNCompleteBipartite.k_two_n, #[",
        "(`MZNCompleteBipartite.audit_old_budget, #[", 1)
    mixed_wrapper = mixed_wrapper.replace("for (name, required) in routes do",
        "for (name, required) in routes.filter (fun row => row.1 == `MZNCompleteBipartite.audit_old_budget) do", 1)
    cases.append(("mzn_wrapped_old_budget", mixed_wrapper, "Mixed K2n route uses a vertex-first total-colouring theorem:"))
    rectangle_wrapper = final.replace("open Lean in\nrun_cmd do",
        "def MathPapers.Combinatorics.CGMNLemmaEight.audit_two_rows := "
        "@MathPapers.Combinatorics.MZNCompleteBipartite.k_two_n\n\nopen Lean in\nrun_cmd do", 1)
    rectangle_wrapper = rectangle_wrapper.replace("(`CGMNLemmaEight.conjecture_C_rectangular, #[",
        "(`CGMNLemmaEight.audit_two_rows, #[", 1)
    rectangle_wrapper = rectangle_wrapper.replace("for (name, required) in routes do",
        "for (name, required) in routes.filter (fun row => row.1 == `CGMNLemmaEight.audit_two_rows) do", 1)
    cases.append(("cgmn_wrapped_two_rows", rectangle_wrapper, "CGMN rectangular route uses a different colouring result:"))
    for root, weak, wrong, expected in (
            ("CGMNOrdinaryBlocks.proposition_3_upper", "CGMNOrdinaryBlocks.audit_list",
             "CGMNBlockUpper.proposition_7", "CGMN ordinary proof uses a list upper bound:"),
            ("CGMNBlockUpper.proposition_7", "CGMNBlockUpper.audit_ordinary",
             "CGMNOrdinaryBlocks.proposition_3_upper", "CGMN list upper proof uses a different colouring route:")):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("replacement_" + weak.split(".")[-1], wrapper, expected))
    for root, weak, wrong, expected in (
            ("CGMNBadAssignment.bad_lists", "CGMNBadAssignment.audit_upper",
             "CGMNReplacementBounds.proposition_7", "CGMN bad lists use a colouring upper bound:"),
            ("CGMNCompleteBase.complete_model", "CGMNCompleteBase.audit_dirac",
             "CGMNTheoremTwo.base_subdivision", "CGMN proof with a supplied subdivision depends on Dirac:")):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("cgmn_gap_" + weak.split(".")[-1], wrapper, expected))
    for root, weak, wrong, expected in (
            ('BKWThreeThree.five_four', 'BKWThreeThree.audit_balanced_rectangle', 'CGMNLemmaEight.lemma_8', 'Balanced K3,3 positivity uses a different colouring route:'),
            ('BKWThreeThree.choose_slots', 'BKWThreeThree.audit_uniform_failure', 'BKWTheoremCCounterexamples.uniform_failure', 'Balanced K3,3 positivity uses a different colouring route:'),
            ('BKWLocalShore.solve_correct', 'BKWLocalShore.audit_rectangle', 'CGMNLemmaEight.padded_rectangle', 'Single-shore proof uses a rectangle:'),
            ('BKWRectangleRestriction.pullback_lists', 'BKWRectangleRestriction.audit_total', 'BKWTotalColoring.solve', 'Local list-colouring lemma uses a different total-colouring theorem:'),
            ('CGMNColorGap.gap_three', 'CGMNColorGap.audit_question', 'CGMNColorGap.gap_two_question', 'Colour comparison uses an open gap question:'),
            ('CGMNColorGap.gap_three', 'CGMNColorGap.audit_multi_question', 'CGMNColorGap.gap_two_multigraph_question', 'Colour comparison uses an open gap question:'),
            ('CGMNColorGap.list_total_le', 'CGMNColorGap.audit_replacement', 'CGMNReplacementBounds.proposition_7', 'General list comparison uses a replacement result:')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("positive_" + weak.split(".")[-1], wrapper, expected))
    for root, weak, wrong in (
            ('CGMNSubgraphObstruction.bad_lists', 'CGMNSubgraphObstruction.audit_full_bad_lists', 'CGMNBadAssignment.bad_lists'),
            ('CGMNPartialOrdinary.no_ordinary', 'CGMNPartialOrdinary.audit_full_ordinary', 'CGMNReplacementBounds.proposition_3'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("cgmn_section5_" + weak.split(".")[-1], wrapper,
                      "CGMN local obstruction uses a whole-graph bound:"))
    for root, weak, wrong, diagnostic in (
            ('CGMNParity.lemma_10', 'CGMNParity.audit_determinant', 'CliqueRankPolynomial.unique_coefficient', 'CGMN orientation counting uses a rank determinant or colouring shortcut:'),
            ('CGMNOrientationParity.theorem_9', 'CGMNOrientationParity.audit_existing_theorem', 'AlonTarsi.list_coloring', 'CGMN arbitrary degree-vector proof uses a fixed-reference colouring conclusion:'),
            ('CGMNCliqueParity.corollary_11', 'CGMNCliqueParity.audit_rectangle_lists', 'CGMNLemmaEight.lemma_8', 'CGMN orientation counting uses a rank determinant or colouring shortcut:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("cgmn_orient_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    for root, weak, wrong, diagnostic in (
            ('BKWForestColoring.solve_rooted', 'BKWForestColoring.audit_other_coloring', 'BKWTheoremThree.theorem_3', 'Forest proof uses a different colouring algorithm:'),
            ('BKWShorePrecolor.solve_correct', 'BKWShorePrecolor.audit_uniform_edges', 'MZNCompleteBipartite.edgeStage_correct', 'Shore or support proof uses a different list budget or solver:'),
            ('BKWSupportLists.solve_correct', 'BKWSupportLists.audit_vertices_first', 'BKWTotalColoring.solve', 'Shore or support proof uses a different list budget or solver:'),
            ('BKWForestSharp.exact_numbers', 'BKWForestSharp.audit_replacement_bounds', 'CGMNReplacementBounds.proposition_3', 'Forest proof uses a different colouring algorithm:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("bkw_forest_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    for root, weak, wrong, diagnostic in (
            ('BKWCoreFill.addLeaf_correct', 'BKWCoreFill.audit_forest_solver', 'BKWForestColoring.forest_conjecture_C', 'Core reduction uses an alternative colouring result:'),
            ('BKWCoreTransfer.mixed_iff_core', 'BKWCoreTransfer.audit_rectangular', 'CGMNLemmaEight.lemma_8', 'Core reduction uses an alternative colouring result:'),
            ('BKWCoreCircuits.solve_correct', 'BKWCoreCircuits.audit_global_coloring', 'BKWSectionSeven.theorem_C', 'Core reduction uses an alternative colouring result:'),
            ('BKWCoreReduction.conjecture_iff', 'BKWCoreReduction.audit_open_assumption', 'BKWSectionSevenQuestions.conjecture_C', 'BKW route uses a section 7 conjecture:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("bkw_core_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    for root, weak, wrong, diagnostic in (
            ('BKWEdgePalette.solve_correct', 'BKWEdgePalette.audit_edges_first', 'BKWLocalShore.solve_correct', 'Edge palette route uses an alternative colouring result:'),
            ('BKWEdgePaletteCommon.common_palette', 'BKWEdgePaletteCommon.audit_prescribed_shore', 'BKWShorePrecolor.solve_correct', 'Edge palette route uses an alternative colouring result:'),
            ('BKWEdgePaletteStars.mixed', 'BKWEdgePaletteStars.audit_unrestricted', 'BKWSectionSeven.theorem_C', 'Edge palette route uses an alternative colouring result:'),
            ('BKWEdgePaletteMaximum.simple_unique_maximum', 'BKWEdgePaletteMaximum.audit_open', 'BKWSectionSevenQuestions.conjecture_C', 'BKW route uses a section 7 conjecture:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("bkw_edge_palette_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    for root, weak, wrong, diagnostic in (
            ('ERTTotal.local_lists', 'ERTTotal.audit_local', 'BKWSupportLists.mixed_budget', 'ERT two-list proof uses a different colouring conclusion:'),
            ('ERTTwoByMany.five_three', 'ERTTwoByMany.audit_rectangle', 'CGMNLemmaEight.conjecture_C_rectangular', 'ERT two-list proof uses a different colouring conclusion:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("ert_core_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    for root, weak, wrong, diagnostic in (
            ('BKWFourFour.conjecture_C_four_four', 'BKWFourFour.audit_old_square', 'BKWThreeThree.conjecture_C_three_three', 'Balanced K4,4 positivity uses a different colouring route:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("four_square_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    cases.extend([
        ('four_square_batch_actual_edge_budget', 'import MathPapers.Combinatorics.BKWFourFour\nopen MathPapers.Combinatorics\nexample : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 4 4) 6 4 :=\n  BKWFourFour.conjecture_C_four_four\n', '(BKWCompleteBipartite.graph 4 4) 6 4 : Prop'),
        ('four_square_batch_actual_vertex_budget', 'import MathPapers.Combinatorics.BKWFourFour\nopen MathPapers.Combinatorics\nexample : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 4 4) 5 5 :=\n  BKWFourFour.conjecture_C_four_four\n', '(BKWCompleteBipartite.graph 4 4) 5 5 : Prop'),
        ('four_square_batch_actual_missing_permutation', 'import MathPapers.Combinatorics.BKWFourSchedule\nimport MathPapers.Combinatorics.BKWScanBlocks\nopen MathPapers.Combinatorics.BKWFourSchedule MathPapers.Combinatorics.BKWScanBlocks\nexample : (frontier leftRows anchors).length = 23 := by decide\n', '(frontier leftRows anchors).length = 23'),
        ('four_square_batch_actual_wrong_sign', 'import MathPapers.Combinatorics.BKWFourFour\nopen MathPapers.Combinatorics.BKWFourPolynomial\nexample : polynomial.coeff target = -576 := MathPapers.Combinatorics.BKWFourFour.key_coefficient\n', 'MvPolynomial.coeff target polynomial = -576 : Prop'),
        ('four_square_batch_actual_wrong_tail', 'import MathPapers.Combinatorics.BKWFourSchedule\nopen MathPapers.Combinatorics.BKWGridDifference MathPapers.Combinatorics.BKWFourSchedule\nset_option maxHeartbeats 1500000\nset_option maxRecDepth 10000\nexample : scan suffix [4, 3, 0, 2, 3, 0, 2, 1, 0, 1, 2, 3] = -20937441238753144133910527 := by decide\n', '-20937441238753144133910527'),
    ])
    for root, weak, wrong in (('CGMNSquareExtension.separated_square_total', 'CGMNSquareExtension.audit_rectangle', 'CGMNLemmaEight.conjecture_C_rectangular'),):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('cgmn_square_lists_' + weak.split(".")[-1], wrapper, 'cgmn_square_lists uses a different colouring route:'))
    for root, weak, wrong in (('CGMNAugmentedDirections.lemma_8', 'CGMNAugmentedDirections.audit_old', 'CGMNLemmaEight.lemma_8'),):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('cgmn_augmented_directions_' + weak.split(".")[-1], wrapper, 'cgmn_augmented_directions uses a different colouring route:'))
    for root, weak, wrong in (('BKWBalancedOrder.six_vertices', 'BKWBalancedOrder.audit_padded', 'CGMNLemmaEight.conjecture_C_rectangular'), ('BKWThinRectangles.solve_local', 'BKWThinRectangles.audit_theorem_C', 'BKWSectionSeven.theorem_C')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_small_bipartite_' + weak.split(".")[-1], wrapper, 'bkw_small_bipartite uses a different colouring route:'))
    for root, weak, wrong in (('BKWSquareBadLists.surplus_two_iff', 'BKWSquareBadLists.audit_one_graph', 'BKWTheoremCCounterexamples.fixed_constant_witness'), ('ERTSevenTriples.exact_three_four', 'BKWRegularLists.audit_mixed_square', 'BKWThreeThree.five_four')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_regular_residual_' + weak.split(".")[-1], wrapper, 'bkw_regular_residual uses a different colouring route:'))
    for root, weak, wrong, diagnostic in (
            ('BKWFiveFive.conjecture_C_five_five', 'BKWFiveFive.audit_old_square', 'BKWFourFour.conjecture_C_four_four', 'Balanced K5,5 positivity uses a different colouring route:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("five_square_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    cases.extend([
        ('five_square_batch_actual_edge_budget', 'import MathPapers.Combinatorics.BKWFiveFive\nopen MathPapers.Combinatorics BKWFiveFolded BKWFiveNorm BKWFiveOrbit\nexample : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 5 5) 7 5 :=\n  BKWFiveFive.conjecture_C_five_five\n', '(BKWCompleteBipartite.graph 5 5) 7 5 : Prop'),
        ('five_square_batch_actual_missing_orbit', 'import MathPapers.Combinatorics.BKWFiveFive\nopen MathPapers.Combinatorics BKWFiveFolded BKWFiveNorm BKWFiveOrbit\nexample : Fintype.card Word = 31 := by decide\n', 'Fintype.card Word = 31'),
        ('five_square_batch_actual_right_budget', 'import MathPapers.Combinatorics.BKWFiveFive\nopen MathPapers.Combinatorics BKWFiveFolded BKWFiveNorm BKWFiveOrbit\nexample : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 5 5) 6 6 :=\n  BKWFiveFive.conjecture_C_five_five\n', '(BKWCompleteBipartite.graph 5 5) 6 6 : Prop'),
        ('five_square_batch_actual_wrong_folded', 'import MathPapers.Combinatorics.BKWFiveFive\nopen MathPapers.Combinatorics BKWFiveFolded BKWFiveNorm BKWFiveOrbit\nexample : folded.coeff target = 0 := BKWFiveFoldedValue.coefficient\n', '= 0 : Prop'),
        ('five_square_batch_actual_wrong_residue', 'import MathPapers.Combinatorics.BKWFiveFive\nopen MathPapers.Combinatorics BKWFiveFolded BKWFiveNorm BKWFiveOrbit\nexample : ((BKWFiveGraph.polynomial.coeff (lift target) : ℤ) : ZMod 5) = 1 :=\n  BKWFiveFive.coefficient_mod_five\n', '= 1 : Prop'),
        ('five_square_batch_actual_wrong_rows', 'import MathPapers.Combinatorics.BKWFiveFive\nopen MathPapers.Combinatorics\nlocal instance (q : BKWFiveFoldedTerms.P) : Decidable (BKWFiveFoldedPermutations.good q) :=\n  inferInstanceAs (Decidable (q 0 = 5 ∧ q 1 = 4))\nexample : (∑ q : BKWFiveFoldedTerms.P, if BKWFiveFoldedPermutations.good q then (1:ℕ) else 0) = 25 := by\n  rw [BKWFiveFoldedValue.count_rows]\n  decide\n', '24 = 25'),
    ])
    for root, weak, wrong in (('BKWPrimeFoldedValue.prime_coefficient', 'BKWPrimeFoldedValue.audit_three', 'BKWThreeThreeCertificate.key_coefficient'), ('BKWPrimeFoldedValue.coefficient_factorial', 'BKWPrimeFoldedValue.audit_conjecture', 'BKWSectionSevenQuestions.conjecture_C')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        expected = "BKW route uses a section 7 conjecture:" if wrong == "BKWSectionSevenQuestions.conjecture_C" else 'bkw_prime_folded_coefficient uses a different colouring route:'
        cases.append(('bkw_prime_folded_coefficient_' + weak.split(".")[-1], wrapper, expected))
    for root, weak, wrong, diagnostic in (
            ('BKWPrimeSquare.conjecture_C_prime_square', 'BKWPrimeSquare.audit_old_square', 'BKWFiveFive.conjecture_C_five_five', 'Prime square positivity uses an unrelated colouring route:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("prime_square_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    cases.extend([
        ('prime_square_batch_actual_composite', 'import MathPapers.Combinatorics.BKWPrimeSquare\nopen MathPapers.Combinatorics BKWPrimeNorm BKWPrimeFoldedTerms BKWPrimeCells\nexample : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 8 7 :=\n  BKWPrimeSquare.conjecture_C_prime_square (by decide : Nat.Prime 6)\n', 'Nat.Prime 6\nis false'),
        ('prime_square_batch_actual_five_zero', 'import MathPapers.Combinatorics.BKWPrimeSquare\nopen MathPapers.Combinatorics BKWPrimeNorm BKWPrimeFoldedTerms BKWPrimeCells\nexample : (((polynomial 4).coeff (lift (target 4)) : ℤ) : ZMod 5) = 0 := by\n  letI : Fact (4+1).Prime := ⟨by decide⟩\n  exact BKWPrimeSquare.coefficient_mod_prime (n:=4)\n', '= 0 : Prop'),
        ('prime_square_batch_actual_wrong_degree', 'import MathPapers.Combinatorics.BKWPrimeSquare\nopen MathPapers.Combinatorics BKWPrimeNorm BKWPrimeFoldedTerms BKWPrimeCells\nexample : (lift (n:=6) (target 6)).degree = 440 := by\n  rw [BKWPrimeDegree.target_degree]\n  decide\n', 'BKWPrimeDegree.perBlock 6 = 440\nis false'),
        ('prime_square_batch_actual_wrong_edge', 'import MathPapers.Combinatorics.BKWPrimeSquare\nopen MathPapers.Combinatorics BKWPrimeNorm BKWPrimeFoldedTerms BKWPrimeCells\nexample : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 7 7) 9 7 :=\n  BKWPrimeSquare.conjecture_C_prime_square (by decide : Nat.Prime 7)\n', '(BKWCompleteBipartite.graph 7 7) 9 7 : Prop'),
        ('prime_square_batch_actual_wrong_vertex', 'import MathPapers.Combinatorics.BKWPrimeSquare\nopen MathPapers.Combinatorics BKWPrimeNorm BKWPrimeFoldedTerms BKWPrimeCells\nexample : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 7 7) 8 8 :=\n  BKWPrimeSquare.conjecture_C_prime_square (by decide : Nat.Prime 7)\n', '(BKWCompleteBipartite.graph 7 7) 8 8 : Prop'),
    ])
    for root, weak, wrong in (('BKWPrimeMatchingLists.prescribed', 'BKWPrimeMatchingLists.audit_small_square', 'BKWFourFour.key_coefficient'), ('BKWMatchingObstruction.impossible', 'BKWMatchingObstruction.audit_conjecture', 'BKWSectionSevenQuestions.conjecture_C')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        expected = "BKW route uses a section 7 conjecture:" if wrong == "BKWSectionSevenQuestions.conjecture_C" else 'bkw_arbitrary_matching_lists uses a different colouring route:'
        cases.append(('bkw_arbitrary_matching_lists_' + weak.split(".")[-1], wrapper, expected))
    for label, old, weaker, required in [
        ('six_square_batch_require_BKWLatinSevenFiber_weight_correct_via_BKWLatinSevenFiber_signRow', 'BKWLatinSevenFiber.weight_correct', 'BKWLatinSevenFiber.signRow', '@Equiv.Perm.sign_eq_prod_prod_Iio'),
        ('six_square_batch_require_BKWLatinSevenRows_sum_choices_via_BKWLatinSevenFiber_sum_rows', 'BKWLatinSevenRows.sum_choices', 'BKWLatinSevenFiber.sum_rows', 'BKWLatinSevenRows.choicesEquiv'),
        ('six_square_batch_require_BKWLatinSevenCatalogue_quick_perm_via_BKWLatinSevenCatalogue_quick_nodup', 'BKWLatinSevenCatalogue.quick_perm', 'BKWLatinSevenCatalogue.quick_nodup', 'BKWLatinSevenCatalogue.mem_catalogue'),
        ('six_square_batch_require_BKWLatinSevenCover_row_parity_via_BKWLatinSevenCover_parity_grid', 'BKWLatinSevenCover.row_parity', 'BKWLatinSevenCover.parity_grid', 'BKWLatinSevenCover.inversions_at'),
        ('six_square_batch_require_BKWLatinSevenMatch_hit_iff_via_BKWLatinSevenXor_xor_iff', 'BKWLatinSevenMatch.hit_iff', 'BKWLatinSevenXor.xor_iff', 'BKWLatinSevenMatch.complete_xor'),
        ('six_square_batch_require_BKWLatinSevenWeight_joined_weight_via_BKWLatinSevenWeight_fixed_sign', 'BKWLatinSevenWeight.joined_weight', 'BKWLatinSevenWeight.fixed_sign', 'BKWLatinSevenFactors.triangular'),
        ('six_square_batch_require_BKWLatinSevenJoinSum_counts_expanded_via_BKWLatinSevenJoin_histogram_spec', 'BKWLatinSevenJoinSum.counts_expanded', 'BKWLatinSevenJoin.histogram_spec', 'BKWLatinSevenJoinSum.total_pairs'),
        ('six_square_batch_require_BKWLatinSevenCorrect_fiber_tally_via_BKWLatinSevenCorrect_score_transform', 'BKWLatinSevenCorrect.fiber_tally', 'BKWLatinSevenCorrect.score_transform', 'BKWLatinSevenWeight.joined_weight'),
        ('six_square_batch_require_BKWLatinSevenLookup_certified_lookup_via_BKWLatinSevenCertificate_certificate_perm', 'BKWLatinSevenLookup.certified_lookup', 'BKWLatinSevenCertificate.certificate_perm', 'BKWLatinSevenLookup.lookup_items'),
        ('six_square_batch_require_BKWLatinSevenLastTable_checked_via_BKWLatinSevenLast0_witness_0', 'BKWLatinSevenLastTable.checked', 'BKWLatinSevenLast0.witness_0', 'BKWLatinSevenLast7.witness_115'),
        ('six_square_batch_require_BKWLatinSevenLastTable_certified_via_BKWLatinSevenLastTable_checked', 'BKWLatinSevenLastTable.certified', 'BKWLatinSevenLastTable.checked', 'BKWLatinSevenChunks.chunk_from_table'),
        ('six_square_batch_require_BKWLatinSevenFirstTable_checked_via_BKWLatinSevenData0_checked', 'BKWLatinSevenFirstTable.checked', 'BKWLatinSevenData0.checked', 'BKWLatinSevenEarly7.row_114'),
        ('six_square_batch_require_BKWLatinSevenCount0_group_0_via_BKWLatinSevenCount0_row_0', 'BKWLatinSevenCount0.group_0', 'BKWLatinSevenCount0.row_0', 'BKWLatinSevenFirstTable.certify_row'),
        ('six_square_batch_require_BKWLatinSevenValue_tally_via_BKWLatinSevenCount14_group_14', 'BKWLatinSevenValue.tally', 'BKWLatinSevenCount14.group_14', 'BKWLatinSevenCount0.group_0'),
        ('six_square_batch_require_BKWLatinSevenValue_signed_count_via_BKWLatinSevenCorrect_signed_correct', 'BKWLatinSevenValue.signed_count', 'BKWLatinSevenCorrect.signed_correct', 'BKWLatinSevenValue.tally'),
        ('six_square_batch_require_BKWLatinSevenValue_populations_via_BKWLatinSevenValue_tally', 'BKWLatinSevenValue.populations', 'BKWLatinSevenValue.tally', 'BKWLatinSevenCorrect.fiber_tally'),
        ('six_square_batch_require_BKWLatinSevenValue_fiber_card_via_BKWLatinSevenCorrect_card_from_counts', 'BKWLatinSevenValue.fiber_card', 'BKWLatinSevenCorrect.card_from_counts', 'BKWLatinSevenValue.populations'),
        ('six_square_batch_require_BKWLatinSevenValue_positive_card_via_BKWLatinSevenCorrect_positive_card_eq', 'BKWLatinSevenValue.positive_card', 'BKWLatinSevenCorrect.positive_card_eq', 'BKWLatinSevenValue.tally'),
        ('six_square_batch_require_BKWLatinSevenValue_negative_card_via_BKWLatinSevenCorrect_negative_card_eq', 'BKWLatinSevenValue.negative_card', 'BKWLatinSevenCorrect.negative_card_eq', 'BKWLatinSevenValue.tally'),
        ('six_square_batch_require_BKWLatinSevenValue_signed_count_via_BKWLatinSevenValue_tally', 'BKWLatinSevenValue.signed_count', 'BKWLatinSevenValue.tally', 'BKWLatinSevenCorrect.signed_correct'),
    ]:
        full = required[1:] if required.startswith("@") else "MathPapers.Combinatorics." + required
        original = next(row for row in final.splitlines() if row.lstrip().startswith(f"({chr(96)}{old}, #["))
        replacement = f"    ({chr(96)}{weaker}, #[{chr(96)}{full}]),"
        reduced = final.replace(original, replacement, 1)
        reduced = reduced.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == {chr(96)}{weaker}) do", 1)
        expected = f"Alon route omits required helper: MathPapers.Combinatorics.{weaker}, {full}"
        cases.append((label, reduced, expected))
    for root, weak, wrong, diagnostic in (
            ('BKWSixSix.conjecture_C_six_six', 'BKWSixSix.audit_old_square', 'BKWFourFour.conjecture_C_four_four', 'Six-square positivity uses an unrelated colouring route:'),
    ):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(("six_square_batch_" + weak.split(".")[-1], wrapper,
                      diagnostic))
    cases.extend([
        ('six_square_batch_actual_degree', 'import MathPapers.Combinatorics.BKWSquareSixPolynomial\nopen Finset MathPapers.Combinatorics.BKWSquareSixPolynomial\nopen scoped BigOperators\nexample : (∑ i, target i) = 287 := target_sum\n', '∑ i, target i = 287 : Prop'),
        ('six_square_batch_actual_incorrect_edge_budget', 'import MathPapers.Combinatorics.BKWSquareSixConditional\nopen MathPapers.Combinatorics\nopen BKWSquareSixPolynomial\nexample (h : polynomial.coeff target ≠ 0) :\n    BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 8 6 :=\n  BKWSquareSixConditional.mixed_of_nonzero h\n', '(BKWCompleteBipartite.graph 6 6) 8 6 : Prop'),
        ('six_square_batch_actual_incorrect_vertex_budget', 'import MathPapers.Combinatorics.BKWSquareSixConditional\nopen MathPapers.Combinatorics\nopen BKWSquareSixPolynomial\nexample (h : polynomial.coeff target ≠ 0) :\n    BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 6 6) 7 7 :=\n  BKWSquareSixConditional.mixed_of_nonzero h\n', '(BKWCompleteBipartite.graph 6 6) 7 7 : Prop'),
        ('six_square_batch_actual_long_classes', 'import MathPapers.Combinatorics.BKWLatinClassify\nopen MathPapers.Combinatorics.BKWLatinClassify MathPapers.Combinatorics.BKWLatinIndex\nopen scoped BigOperators\nexample : (∑ k : Fin 720, if long k then (1:ℕ) else 0) = 720 := long_count\n', '(∑ k, if long k = true then 1 else 0) = 720 : Prop'),
        ('six_square_batch_actual_right_moment', 'import MathPapers.Combinatorics.BKWSquareSixWeights\nopen MathPapers.Combinatorics.BKWSquareSixWeights\nopen scoped BigOperators\nexample : (∑ z, rightWeight 0 z * (z.val : ℤ)^7) = 0 := by decide\n', '∑ z, rightWeight 0 z * ↑↑z ^ 7 = 0\nis false'),
        ('six_square_batch_actual_seven_FalseMass', 'import MathPapers.Combinatorics.BKWLatinSevenJoin\n\nopen MathPapers.Combinatorics.BKWLatinSevenJoin\nexample : (histogram [⟨1,0,false⟩]).getD 1 0 = (0,1) := by decide\n', "tactic 'decide' proved that the proposition"),
        ('six_square_batch_actual_seven_FlippedRow', 'import MathPapers.Combinatorics.BKWLatinSevenJoin\n\nopen MathPapers.Combinatorics.BKWLatinSevenJoin\nexample : (rowTerm [2,3,4,5,6,0,1]).neg = false := by decide\n', "tactic 'decide' proved that the proposition"),
        ('six_square_batch_actual_seven_OmittedWitness', 'import MathPapers.Combinatorics.BKWLatinSevenChunks\n\nopen MathPapers.Combinatorics.BKWLatinSevenJoin MathPapers.Combinatorics.BKWLatinSevenChunks\nopen MathPapers.Combinatorics.BKWLatinSevenCertificate\nexample : Pass .empty 0 1 [⟨1,0,false⟩] := by decide\n', "tactic 'decide' proved that the proposition"),
        ('six_square_batch_actual_swap_border', 'import MathPapers.Combinatorics.BKWSquareSixBorder\nopen MathPapers.Combinatorics.BKWSquareSixBorder\nexample : advance.sign = -1 := advance_sign\n', 'Equiv.Perm.sign advance = -1 : Prop'),
        ('six_square_batch_actual_wrong_reduced_count', 'import MathPapers.Combinatorics.BKWSquareSixConditional\nopen MathPapers.Combinatorics\nopen BKWSquareSixPolynomial BKWLatinSixReduction BKWLatinSign\nopen scoped BigOperators\nexample (count : (∑ r : Shifted, (sign r.val.val.val : ℤ)) = 2304) :\n    polynomial.coeff target = 265420800 :=\n  BKWSquareSixConditional.coefficient_of_count count\n', 'MvPolynomial.coeff target polynomial = 265420800 : Prop'),
    ])
    for letter in ("C", "D"):
        # A wrapper tests transitive reachability of each registered statement.
        root = f"BKWSectionSeven.audit_question_{letter}"
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{root} : Prop := "
            f"MathPapers.Combinatorics.BKWSectionSevenQuestions.conjecture_{letter}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`BKWSectionSeven.theorem_{letter}, #[", f"(`{root}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{root}) do", 1)
        cases.append((f"bkw_wrapped_conjecture_{letter}", wrapper, "BKW route uses a section 7 conjecture:"))
    cases.append(("conjecture_dependency", final.replace("(`AlonFoundations.theorem_1_1, #[",
        "(`AlonQuestions.conjecture_8_4, #[", 1), "Alon route uses a conjecture:"))
    print("Final sections audit source SHA-256:", hashlib.sha256(final.encode()).hexdigest(), flush=True)
    with tempfile.TemporaryDirectory(prefix="alon-audit-controls-") as temp:
        def reject(case):
            label, code, expected = case
            if code in (source, graph, clique, cube, tarsi, final):
                raise RuntimeError(f"Control {label} did not change the audit")
            path = Path(temp) / f"{label}.lean"
            path.write_text(single_route(code))
            proc = subprocess.run(
                ["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true", str(path)],
                cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if proc.returncode == 0 or expected not in proc.stdout:
                raise RuntimeError(f"Control {label} did not reject as expected:\n{proc.stdout}")
            return f"ALON_NEGATIVE_CONTROL_OK {label}: {expected}"

        checker = SharedRouteChecks(final)
        groups = checker.groups(cases, (source, graph, clique, cube, tarsi, final))
        with ThreadPoolExecutor(max_workers=2) as workers:
            for messages in workers.map(lambda group: checker.reject(group, temp, reject), groups):
                for message in messages:
                    print(message, flush=True)
    print(f"ALON_NEGATIVE_CONTROLS_OK {len(cases)}", flush=True)


if __name__ == "__main__":
    main()
