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
        ('hmt_three_choosability_HMTPartitionLayers_containing_count', 'HMTPartitionLayers.containing_count', "BKWSevenThreshold.q", 'HMTPartitionLayers.missing_count'),
        ('hmt_three_choosability_HMTPartitionLayers_layer_bound', 'HMTPartitionLayers.layer_bound', "BKWSevenThreshold.q", 'HMTPartitionLayers.covering'),
        ('hmt_three_choosability_HMTPartitionLayers_theorem_1', 'HMTPartitionLayers.theorem_1', "BKWSevenThreshold.q", 'HMTPartitionLayers.layer_bound'),
        ('hmt_three_choosability_HMTMinimalPalette_minimal', 'HMTMinimalPalette.minimal', "BKWSevenThreshold.q", 'HMTMinimalPalette.merge_row'),
        ('hmt_three_choosability_HMTMinimalPalette_pair_count', 'HMTMinimalPalette.pair_count', "BKWSevenThreshold.q", 'Finset.card_biUnion_le_card_mul'),
        ('hmt_three_choosability_HMTSmallOrders_nine_only', 'HMTSmallOrders.nine_only', "BKWSevenThreshold.q", 'HMTSmallOrders.lemma_2'),
        ('hmt_three_choosability_HMTThirteenReduction_padded_nine', 'HMTThirteenReduction.padded_nine', "BKWSevenThreshold.q", 'HMTThirteenReduction.repeat_cast'),
        ('hmt_three_choosability_HMTThirteenReduction_hits_thirteen', 'HMTThirteenReduction.hits_thirteen', "BKWSevenThreshold.q", 'HMTMinimalPalette.minimal'),
        ('hmt_three_choosability_HMTThirteenReduction_complete_thirteen', 'HMTThirteenReduction.complete_thirteen', "BKWSevenThreshold.q", 'HMTThirteenReduction.hits_thirteen'),
        ('hmt_three_choosability_HMTTheoremTwo_rectangles', 'HMTTheoremTwo.rectangles', "BKWSevenThreshold.q", 'HMTNineSixSeven.nine_six_seven'),
        ('hmt_three_choosability_HMTTheoremTwo_bipartite_thirteen', 'HMTTheoremTwo.bipartite_thirteen', "BKWSevenThreshold.q", 'HMTThirteenReduction.hits_thirteen'),
        ('hmt_three_choosability_HMTTheoremTwo_fourteen', 'HMTTheoremTwo.fourteen', "BKWSevenThreshold.q", 'ERTSevenTriples.total_obstruction'),
        ('hmt_three_choosability_HMTTheoremTwo_theorem_2', 'HMTTheoremTwo.theorem_2', "BKWSevenThreshold.q", 'HMTTheoremTwo.bipartite_thirteen'),
        ('hmt_three_choosability_HMTTheoremTwo_square_three', 'HMTTheoremTwo.square_three', "BKWSevenThreshold.q", 'HMTTheoremTwo.rectangles'),
        ('hmt_three_choosability_HMTTheoremTwo_least_budget', 'HMTTheoremTwo.least_budget', "BKWSevenThreshold.q", 'HMTTheoremTwo.square_three'),
        ('hmt_three_choosability_HMTNineOverlap_weight', 'HMTNineOverlap.weight', "BKWSevenThreshold.q", 'HMTPartitionLayers.missing_count'),
        ('hmt_three_choosability_HMTNineOverlap_meeting', 'HMTNineOverlap.meeting', "BKWSevenThreshold.q", 'Finset.card_biUnion'),
        ('hmt_three_choosability_HMTNineOverlap_remove_one', 'HMTNineOverlap.remove_one', "BKWSevenThreshold.q", 'HMTNineOverlap.meeting'),
        ('hmt_three_choosability_HMTNineOverlap_heavy_bound', 'HMTNineOverlap.heavy_bound', "BKWSevenThreshold.q", 'HMTNineOverlap.remove_one'),
        ('hmt_three_choosability_HMTNineLinear_repeated', 'HMTNineLinear.repeated', "BKWSevenThreshold.q", 'HMTNineLinear.same_pair'),
        ('hmt_three_choosability_HMTNineLinear_account', 'HMTNineLinear.account', "BKWSevenThreshold.q", 'HMTNineLinear.repeated'),
        ('hmt_three_choosability_HMTNineLinear_linear_bound', 'HMTNineLinear.linear_bound', "BKWSevenThreshold.q", 'HMTNineLinear.account'),
        ('hmt_three_choosability_HMTNineSixSeven_bad_bound', 'HMTNineSixSeven.bad_bound', "BKWSevenThreshold.q", 'HMTNineOverlap.heavy_bound'),
        ('hmt_three_choosability_HMTNineSixSeven_four_partition', 'HMTNineSixSeven.four_partition', "BKWSevenThreshold.q", 'HMTNineSixSeven.bad_bound'),
        ('hmt_three_choosability_HMTNineSixSeven_nine_six_seven', 'HMTNineSixSeven.nine_six_seven', "BKWSevenThreshold.q", 'HMTNineSixSeven.four_partition'),
        ('hmt_recurrence_HMTSelectorParity_covers', 'HMTSelectorParity.covers', "BKWSevenThreshold.q", 'HMTSelectorParity.can_choose'),
        ('hmt_recurrence_HMTParityCount_inside_count', 'HMTParityCount.inside_count', "BKWSevenThreshold.q", 'HMTParityCount.parity_count'),
        ('hmt_recurrence_HMTParityCount_outside_count', 'HMTParityCount.outside_count', "BKWSevenThreshold.q", 'HMTParityCount.parity_count'),
        ('hmt_recurrence_HMTRecurrenceRows_row_size', 'HMTRecurrenceRows.row_size', "BKWSevenThreshold.q", 'HMTRecurrenceRows.enlarged_card'),
        ('hmt_recurrence_HMTRecurrenceRows_left_trans', 'HMTRecurrenceRows.left_trans', "BKWSevenThreshold.q", 'HMTSelectorParity.encode_all'),
        ('hmt_recurrence_HMTRecurrenceRows_right_trans', 'HMTRecurrenceRows.right_trans', "BKWSevenThreshold.q", 'HMTSelectorParity.encode_all'),
        ('hmt_recurrence_HMTRecurrenceConstruction_inherited_cover', 'HMTRecurrenceConstruction.inherited_cover', "BKWSevenThreshold.q", 'HMTRecurrenceRows.pair_member'),
        ('hmt_recurrence_HMTRecurrenceConstruction_non_hits', 'HMTRecurrenceConstruction.non_hits', "BKWSevenThreshold.q", 'HMTRecurrenceConstruction.inherited_cover'),
        ('hmt_recurrence_HMTBadFamilies_from_graph', 'HMTBadFamilies.from_graph', "BKWSevenThreshold.q", 'Finset.exists_subset_card_eq'),
        ('hmt_recurrence_HMTBadFamilies_to_graph', 'HMTBadFamilies.to_graph', "BKWSevenThreshold.q", 'BKWSquareBadLists.split_iff'),
        ('hmt_recurrence_HMTTheoremThree_order_step', 'HMTTheoremThree.order_step', "BKWSevenThreshold.q", 'HMTRecurrenceConstruction.non_hits'),
        ('hmt_recurrence_HMTTheoremThree_exists_bad', 'HMTTheoremThree.exists_bad', "BKWSevenThreshold.q", 'HMTTheoremThree.bad_step'),
        ('hmt_recurrence_HMTTheoremThree_least_assignment', 'HMTTheoremThree.least_assignment', "BKWSevenThreshold.q", 'HMTTheoremThree.attained'),
        ('hmt_recurrence_HMTTheoremThree_theorem_3', 'HMTTheoremThree.theorem_3', "BKWSevenThreshold.q", 'HMTTheoremThree.least_assignment'),
        ('hmt_recurrence_HMTTheoremThree_least_three', 'HMTTheoremThree.least_three', "BKWSevenThreshold.q", 'HMTTheoremTwo.theorem_2'),
        ('hmt_recurrence_HMTCorollaryThree_least_one', 'HMTCorollaryThree.least_one', "BKWSevenThreshold.q", 'HMTTheoremThree.one_base'),
        ('hmt_recurrence_HMTCorollaryThree_least_two', 'HMTCorollaryThree.least_two', "BKWSevenThreshold.q", 'HMTCorollaryThree.six'),
        ('hmt_recurrence_HMTCorollaryThree_forty', 'HMTCorollaryThree.forty', "BKWSevenThreshold.q", 'HMTCorollaryThree.forty_rows'),
        ('hmt_recurrence_HMTCorollaryThree_three_hundred_four', 'HMTCorollaryThree.three_hundred_four', "BKWSevenThreshold.q", 'HMTCorollaryThree.three_hundred_four_rows'),
        ('hmt_recurrence_HMTCorollaryThree_corollary_3_1', 'HMTCorollaryThree.corollary_3_1', "BKWSevenThreshold.q", 'HMTTheoremThree.theorem_3'),
        ('hmt_recurrence_HMTSquareWitness_square_rows', 'HMTSquareWitness.square_rows', "BKWSevenThreshold.q", 'HMTRecurrenceConstruction.sizes'),
        ('hmt_recurrence_HMTSquareWitness_vertex_bad', 'HMTSquareWitness.vertex_bad', "BKWSevenThreshold.q", 'HMTSquareWitness.square_rows'),
        ('hmt_recurrence_HMTSquareWitness_total_witness', 'HMTSquareWitness.total_witness', "BKWSevenThreshold.q", 'HMTSquareWitness.vertex_size'),
        ('hmt_recurrence_HMTSquareWitness_four_surplus', 'HMTSquareWitness.four_surplus', "BKWSevenThreshold.q", 'HMTSquareWitness.total_witness'),
        ('hmt_recurrence_HMTSquareWitness_six_surplus', 'HMTSquareWitness.six_surplus', "BKWSevenThreshold.q", 'HMTSquareWitness.total_witness'),
        ('hmt_recurrence_HMTRecurrenceExamples_fano_ert', 'HMTRecurrenceExamples.fano_ert', "BKWSevenThreshold.q", 'HMTRecurrenceExamples.rename'),
        ('hmt_recurrence_HMTCrossLists_preserve', 'HMTCrossLists.preserve', "BKWSevenThreshold.q", 'HMTCrossLists.trans_meet'),
        ('hmt_recurrence_HMTCrossLists_square_cross', 'HMTCrossLists.square_cross', "BKWSevenThreshold.q", 'HMTCrossLists.preserve'),
        ('ack_asymmetric_threshold_ACKTransversals_blocked', 'ACKTransversals.blocked', "BKWSevenThreshold.q", 'Finset.eq_of_subset_of_card_le'),
        ('ack_asymmetric_threshold_ACKTransversals_disjoint_rows', 'ACKTransversals.disjoint_rows', "BKWSevenThreshold.q", 'ACKTransversals.blocked'),
        ('ack_asymmetric_threshold_ACKTransversals_small_sharp', 'ACKTransversals.small_sharp', "BKWSevenThreshold.q", 'ACKTransversals.disjoint_rows'),
        ('ack_asymmetric_threshold_ACKProductLists_block_card', 'ACKProductLists.block_card', "BKWSevenThreshold.q", 'ACKProductLists.cell_eq'),
        ('ack_asymmetric_threshold_ACKProductLists_transversal_card', 'ACKProductLists.transversal_card', "BKWSevenThreshold.q", 'ACKProductLists.cell_eq'),
        ('ack_asymmetric_threshold_ACKProductLists_indexed', 'ACKProductLists.indexed', "BKWSevenThreshold.q", 'ACKProductLists.rightRow'),
        ('ack_asymmetric_threshold_ACKProductLists_obstruction', 'ACKProductLists.obstruction', "BKWSevenThreshold.q", 'ACKProductLists.indexed'),
        ('ack_asymmetric_threshold_ACKProductLists_proposition_5', 'ACKProductLists.proposition_5', "BKWSevenThreshold.q", 'ACKProductLists.obstruction'),
        ('ack_asymmetric_threshold_ACKProductLists_sharp', 'ACKProductLists.sharp', "BKWSevenThreshold.q", 'ACKTransversals.small_sharp'),
        ('ack_asymmetric_threshold_ACKProductLists_fewer', 'ACKProductLists.fewer', "BKWSevenThreshold.q", 'Finset.card_image_le'),
        ('ack_asymmetric_threshold_ACKResidualShore_edge_first', 'ACKResidualShore.edge_first', "BKWSevenThreshold.q", 'ACKResidualShore.vertices'),
        ('ack_asymmetric_threshold_ACKResidualShore_mixed', 'ACKResidualShore.mixed', "BKWSevenThreshold.q", 'ACKResidualShore.edge_first'),
        ('ack_asymmetric_threshold_BKWFourSubgraphs_four_profile', 'BKWFourSubgraphs.four_profile', "BKWSevenThreshold.q", 'BKWRectangleRestriction.pullback_profile'),
        ('ack_asymmetric_threshold_BKWFourSubgraphs_four_components', 'BKWFourSubgraphs.four_components', "BKWSevenThreshold.q", 'BKWBalancedSubgraphs.components'),
        ('ack_asymmetric_threshold_BKWFourSubgraphs_four_core', 'BKWFourSubgraphs.four_core', "BKWSevenThreshold.q", 'BKWBalancedSubgraphs.core_components'),
        ('ack_asymmetric_threshold_BKWFourSubgraphs_three_five', 'BKWFourSubgraphs.three_five', "BKWSevenThreshold.q", 'ACKResidualShore.mixed'),
        ('ack_asymmetric_threshold_BKWFourSubgraphs_eight_vertices', 'BKWFourSubgraphs.eight_vertices', "BKWSevenThreshold.q", 'BKWFourSubgraphs.three_five'),
        ('ack_asymmetric_threshold_BKWFourSubgraphs_punctured_budget', 'BKWFourSubgraphs.punctured_budget', "BKWSevenThreshold.q", 'BKWFourSubgraphs.three_five'),
        ('hmt_fixed_palette_HMTLayerOrders_ceil_bound', 'HMTLayerOrders.ceil_bound', "BKWSevenThreshold.q", 'HMTLayerOrders.layerCeil'),
        ('hmt_fixed_palette_HMTLayerOrders_certificate', 'HMTLayerOrders.certificate', "BKWSevenThreshold.q", 'HMTBadFamilies.from_graph'),
        ('hmt_fixed_palette_HMTLayerOrders_corollary_1_1', 'HMTLayerOrders.corollary_1_1', "BKWSevenThreshold.q", 'HMTLayerOrders.certificate'),
        ('hmt_fixed_palette_HMTLayerOrders_mid_eq', 'HMTLayerOrders.mid_eq', "BKWSevenThreshold.q", 'HMTLayerOrders.binom_eq'),
        ('hmt_fixed_palette_HMTLayerOrders_lower_of_table', 'HMTLayerOrders.lower_of_table', "BKWSevenThreshold.q", 'HMTLayerOrders.certificate'),
        ('hmt_fixed_palette_HMTLayerOrders_four_lower', 'HMTLayerOrders.four_lower', "BKWSevenThreshold.q", 'HMTLayerOrders.lower_of_table'),
        ('hmt_fixed_palette_HMTLayerOrders_five_lower', 'HMTLayerOrders.five_lower', "BKWSevenThreshold.q", 'HMTLayerOrders.lower_of_table'),
        ('hmt_fixed_palette_HMTLayerOrders_six_lower', 'HMTLayerOrders.six_lower', "BKWSevenThreshold.q", 'HMTLayerOrders.lower_of_table'),
        ('hmt_fixed_palette_HMTLayerOrders_seven_lower', 'HMTLayerOrders.seven_lower', "BKWSevenThreshold.q", 'HMTLayerOrders.lower_of_table'),
        ('hmt_fixed_palette_HMTLayerOrders_eight_lower', 'HMTLayerOrders.eight_lower', "BKWSevenThreshold.q", 'HMTLayerOrders.lower_of_table'),
        ('hmt_fixed_palette_HMTPropertyB_attained', 'HMTPropertyB.attained', "BKWSevenThreshold.q", 'HMTPropertyB.layer_fails'),
        ('hmt_fixed_palette_HMTPropertyB_ground_mono', 'HMTPropertyB.ground_mono', "BKWSevenThreshold.q", 'HMTPropertyB.attained'),
        ('hmt_fixed_palette_HMTPropertyB_middle_bound', 'HMTPropertyB.middle_bound', "BKWSevenThreshold.q", 'HMTPropertyB.attained'),
        ('hmt_fixed_palette_HMTPropertyB_corollary_1_2', 'HMTPropertyB.corollary_1_2', "BKWSevenThreshold.q", 'HMTPropertyB.ground_mono'),
        ('hmt_fixed_palette_HMTPropertyB_graph_witness', 'HMTPropertyB.graph_witness', "BKWSevenThreshold.q", 'HMTBadFamilies.to_graph'),
        ('hmt_fixed_palette_HMTPropertyB_seven', 'HMTPropertyB.seven', "BKWSevenThreshold.q", 'ERTSevenTriples.row_obstruction'),
        ('hmt_fixed_palette_HMTPropertyB_m_three', 'HMTPropertyB.m_three', "BKWSevenThreshold.q", 'HMTTheoremTwo.theorem_2'),
        ('hmt_fixed_palette_HMTPropertyB_exact_double', 'HMTPropertyB.exact_double', "BKWSevenThreshold.q", 'HMTPropertyB.m_three'),
        ('hmt_fixed_palette_HMTMiddleProduct_product_ratio', 'HMTMiddleProduct.product_ratio', "BKWSevenThreshold.q", 'HMTMiddleProduct.balance'),
        ('hmt_fixed_palette_HMTMiddleProduct_formula', 'HMTMiddleProduct.formula', "BKWSevenThreshold.q", 'HMTMiddleProduct.product_ratio'),
        ('hmt_fixed_palette_HMTMiddleProduct_erdos_product', 'HMTMiddleProduct.erdos_product', "BKWSevenThreshold.q", 'HMTMiddleProduct.formula'),
        ('hmt_fixed_palette_HMTSquareBudgets_order_suffices', 'HMTSquareBudgets.order_suffices', "BKWSevenThreshold.q", 'HMTTheoremThree.minimum'),
        ('hmt_fixed_palette_HMTSquareBudgets_square_upper', 'HMTSquareBudgets.square_upper', "BKWSevenThreshold.q", 'HMTSquareBudgets.order_suffices'),
        ('hmt_fixed_palette_HMTSquareBudgets_four_exact', 'HMTSquareBudgets.four_exact', "BKWSevenThreshold.q", 'HMTLayerOrders.four_lower'),
        ('hmt_fixed_palette_HMTSquareBudgets_five_exact', 'HMTSquareBudgets.five_exact', "BKWSevenThreshold.q", 'HMTLayerOrders.five_lower'),
        ('hmt_fixed_palette_HMTSquareBudgets_order_intervals', 'HMTSquareBudgets.order_intervals', "BKWSevenThreshold.q", 'HMTLayerOrders.six_lower'),
        ('bkw_eight_vertices_BKWCubicResidual_spared', 'BKWCubicResidual.spared', "BKWSevenThreshold.q", 'ACKTransversals.small_sharp'),
        ('bkw_eight_vertices_BKWCubicResidual_three_four', 'BKWCubicResidual.three_four', "BKWSevenThreshold.q", 'BKWCubicResidual.shared'),
        ('bkw_eight_vertices_BKWCubicShores_degree_profile', 'BKWCubicShores.degree_profile', "BKWSevenThreshold.q", 'BKWCubicShores.shore_degree_sum'),
        ('bkw_eight_vertices_BKWCubicThreeFour_mixed', 'BKWCubicThreeFour.mixed', "BKWSevenThreshold.q", 'BKWCubicShores.degree_profile'),
        ('bkw_eight_vertices_BKWCubicSmallOrder_unbalanced', 'BKWCubicSmallOrder.unbalanced', "BKWSevenThreshold.q", 'BKWCubicThreeFour.mixed'),
        ('bkw_eight_vertices_BKWCubicSmallOrder_seven', 'BKWCubicSmallOrder.seven', "BKWSevenThreshold.q", 'BKWCubicSmallOrder.unbalanced'),
        ('bkw_eight_vertices_BKWCubicGrid_signed_sum', 'BKWCubicGrid.signed_sum', "BKWSevenThreshold.q", 'BKWCubicGrid.sample_eq'),
        ('bkw_eight_vertices_BKWCubicGrid_choose_slots', 'BKWCubicGrid.choose_slots', "BKWSevenThreshold.q", 'BKWCubicGrid.degree_bound'),
        ('bkw_eight_vertices_BKWCubicPullback_table', 'BKWCubicPullback.table', "BKWSevenThreshold.q", 'BKWCubicPullback.extend_lists'),
        ('bkw_eight_vertices_BKWCubicCube_coefficient_value', 'BKWCubicCube.coefficient_value', "BKWSevenThreshold.q", 'BKWCubicGrid.signed_sum'),
        ('bkw_eight_vertices_BKWCubicCube_lists', 'BKWCubicCube.lists', "BKWSevenThreshold.q", 'BKWCubicCube.coefficient_value'),
        ('bkw_eight_vertices_BKWCubicSplit_coefficient_value', 'BKWCubicSplit.coefficient_value', "BKWSevenThreshold.q", 'BKWCubicGrid.signed_sum'),
        ('bkw_eight_vertices_BKWCubicSplit_lists', 'BKWCubicSplit.lists', "BKWSevenThreshold.q", 'BKWCubicSplit.coefficient_value'),
        ('bkw_eight_vertices_BKWCubicPatterns_matching', 'BKWCubicPatterns.matching', "BKWSevenThreshold.q", "Finset.all_card_le_biUnion_card_iff_existsInjective'"),
        ('bkw_eight_vertices_BKWCubicPatterns_hall_failure', 'BKWCubicPatterns.hall_failure', "BKWSevenThreshold.q", 'BKWCubicPatterns.trans_mem'),
        ('bkw_eight_vertices_BKWCubicTwins_twin_model', 'BKWCubicTwins.twin_model', "BKWSevenThreshold.q", 'BKWCubicTwins.three_columns'),
        ('bkw_eight_vertices_BKWCubicTwins_classify', 'BKWCubicTwins.classify', "BKWSevenThreshold.q", 'BKWCubicPatterns.matching'),
        ('bkw_eight_vertices_BKWCubicTableIndex_missing_count', 'BKWCubicTableIndex.missing_count', "BKWSevenThreshold.q", 'BKWCubicTableIndex.covered'),
        ('bkw_eight_vertices_BKWCubicSubgraph_subgraph', 'BKWCubicSubgraph.subgraph', "BKWSevenThreshold.q", 'BKWCubicSubgraph.rows'),
        ('bkw_eight_vertices_BKWCubicHostCover_use_model', 'BKWCubicHostCover.use_model', "BKWSevenThreshold.q", 'BKWCubicTableIndex.join_bijective'),
        ('bkw_eight_vertices_BKWCubicHostCover_four_four', 'BKWCubicHostCover.four_four', "BKWSevenThreshold.q", 'BKWCubicHostCover.use_model'),
        ('bkw_eight_vertices_BKWCubicEight_subcubic', 'BKWCubicEight.subcubic', "BKWSevenThreshold.q", 'BKWCubicHostCover.four_four'),
        ('bkw_eight_vertices_BKWCubicEight_eight', 'BKWCubicEight.eight', "BKWSevenThreshold.q", 'BKWCubicEight.subcubic'),
        ('bkw_eight_vertices_BKWCubicEight_small_core', 'BKWCubicEight.small_core', "BKWSevenThreshold.q", 'BKWCubicEight.eight'),
        ('bkw_eight_vertices_BKWCubicEight_cube_exact', 'BKWCubicEight.cube_exact', "BKWSevenThreshold.q", 'BKWCubicCube.lists'),
        ('bkw_eight_vertices_BKWCubicChoiceSearch_found', 'BKWCubicChoiceSearch.found', "BKWSevenThreshold.q", 'BKWCubicChoiceSearch.attempt_found'),
        ('bkw_eight_vertices_BKWCubicChoiceSearch_complete', 'BKWCubicChoiceSearch.complete', "BKWSevenThreshold.q", 'BKWCubicChoiceSearch.attempt_none'),
        ('bkw_eight_vertices_BKWCubicSearchTime_cost_bound', 'BKWCubicSearchTime.cost_bound', "BKWSevenThreshold.q", 'BKWCubicChoiceSearch.attempt_cost'),
        ('bkw_eight_vertices_BKWCubicSearchTime_objects_le', 'BKWCubicSearchTime.objects_le', "BKWSevenThreshold.q", 'BKWCubicShores.shore_degree_sum'),
        ('bkw_eight_vertices_BKWCubicAlgorithm_solve_correct', 'BKWCubicAlgorithm.solve_correct', "BKWSevenThreshold.q", 'BKWCubicEight.eight'),
        ('bkw_eight_vertices_BKWCubicAlgorithm_time', 'BKWCubicAlgorithm.time', "BKWSevenThreshold.q", 'BKWCubicSearchTime.cost_bound'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedRanks_forced', 'BKWIntegerFoldedRanks.forced', "BKWSevenThreshold.q", 'BKWIntegerFoldedRanks.goodAt'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedRanks_constructed', 'BKWIntegerFoldedRanks.constructed', "BKWSevenThreshold.q", 'BKWIntegerFoldedRanks.ordinary_value'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedRanks_pair_sign', 'BKWIntegerFoldedRanks.pair_sign', "BKWSevenThreshold.q", 'BKWIntegerFoldedRanks.constant_sign'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedRanks_count_slice', 'BKWIntegerFoldedRanks.count_slice', "BKWSevenThreshold.q", 'BKWPrimeFoldedCount.two_images'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedSlices_slice_terms', 'BKWIntegerFoldedSlices.slice_terms', "BKWSevenThreshold.q", 'BKWIntegerFoldedSlices.integer_terms'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedSlices_terminal', 'BKWIntegerFoldedSlices.terminal', "BKWSevenThreshold.q", 'BKWIntegerFoldedSlices.slice_terms'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedSlices_coefficient_slice', 'BKWIntegerFoldedSlices.coefficient_slice', "BKWSevenThreshold.q", 'BKWIntegerFoldedSlices.column_sum'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedValue_exact_coefficient', 'BKWIntegerFoldedValue.exact_coefficient', "BKWSevenThreshold.q", 'BKWIntegerFoldedValue.binomial_form'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedValue_standard', 'BKWIntegerFoldedValue.standard', "BKWSevenThreshold.q", 'BKWIntegerFoldedValue.exact_coefficient'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedValue_proper_divisor', 'BKWIntegerFoldedValue.proper_divisor', "BKWSevenThreshold.q", 'BKWIntegerFoldedValue.smaller_modulus'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedValue_prime_power', 'BKWIntegerFoldedValue.prime_power', "BKWSevenThreshold.q", 'BKWIntegerFoldedValue.smaller_modulus'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedModuli_composite_factorial', 'BKWIntegerFoldedModuli.composite_factorial', "BKWSevenThreshold.q", 'BKWIntegerFoldedModuli.composite_product'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedModuli_same_order', 'BKWIntegerFoldedModuli.same_order', "BKWSevenThreshold.q", 'BKWIntegerFoldedModuli.maps_to_folded'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedModuli_four_exact', 'BKWIntegerFoldedModuli.four_exact', "BKWSevenThreshold.q", 'BKWIntegerFoldedValue.standard'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedExamples_middle_slice', 'BKWIntegerFoldedExamples.middle_slice', "BKWSevenThreshold.q", 'BKWIntegerFoldedSlices.coefficient_slice'),
        ('bkw_integer_folded_coefficient_BKWIntegerFoldedExamples_order_nine', 'BKWIntegerFoldedExamples.order_nine', "BKWSevenThreshold.q", 'BKWIntegerFoldedValue.prime_power'),
        ('bkw_prime_solver_BKWTrimRows_kept', 'BKWTrimRows.kept', "BKWSevenThreshold.q", 'BKWTrimRows.invariant'),
        ('bkw_prime_solver_BKWTrimRows_room', 'BKWTrimRows.room', "BKWSevenThreshold.q", 'BKWTrimRows.kept'),
        ('bkw_prime_solver_BKWTrimRows_originally', 'BKWTrimRows.originally', "BKWSevenThreshold.q", 'BKWTrimRows.invariant'),
        ('bkw_prime_solver_BKWTrimRows_linear', 'BKWTrimRows.linear', "BKWSevenThreshold.q", 'BKWTrimRows.invariant'),
        ('bkw_prime_solver_BKWTrimSearch_answer', 'BKWTrimSearch.answer', "BKWSevenThreshold.q", 'BKWTrimSearch.prepared_colors'),
        ('bkw_prime_solver_BKWTrimSearch_lift_legal', 'BKWTrimSearch.lift_legal', "BKWSevenThreshold.q", 'BKWTrimRows.originally'),
        ('bkw_prime_solver_BKWTrimSearch_complete', 'BKWTrimSearch.complete', "BKWSevenThreshold.q", 'BKWTrimSearch.lift_legal'),
        ('bkw_prime_solver_BKWTrimSearch_cap_width', 'BKWTrimSearch.cap_width', "BKWSevenThreshold.q", 'BKWTrimRows.width'),
        ('bkw_prime_solver_BKWTrimSearch_time', 'BKWTrimSearch.time', "BKWSevenThreshold.q", 'BKWTrimRows.linear'),
        ('bkw_prime_solver_BKWPrimeSearch_same_matching', 'BKWPrimeSearch.same_matching', "BKWSevenThreshold.q", 'BKWTrimRows.kept'),
        ('bkw_prime_solver_BKWPrimeSearch_matching_correct', 'BKWPrimeSearch.matching_correct', "BKWSevenThreshold.q", 'BKWTrimSearch.complete'),
        ('bkw_prime_solver_BKWPrimeSearch_uniform_correct', 'BKWPrimeSearch.uniform_correct', "BKWSevenThreshold.q", 'BKWTrimSearch.complete'),
        ('bkw_prime_solver_BKWPrimeSearch_linear_input', 'BKWPrimeSearch.linear_input', "BKWSevenThreshold.q", 'BKWTrimSearch.time'),
        ('bkw_prime_solver_BKWPrimeComponents_profile', 'BKWPrimeComponents.profile', "BKWSevenThreshold.q", 'BKWPrimeMatchingLists.prescribed'),
        ('bkw_prime_solver_BKWPrimeComponents_uniform_host', 'BKWPrimeComponents.uniform_host', "BKWSevenThreshold.q", 'BKWPrimeSquare.matching_lists'),
        ('bkw_prime_solver_BKWPrimeComponents_separate_components', 'BKWPrimeComponents.separate_components', "BKWSevenThreshold.q", 'BKWBalancedSubgraphs.components'),
        ('bkw_prime_solver_BKWPrimeComponents_prime_degree', 'BKWPrimeComponents.prime_degree', "BKWSevenThreshold.q", 'BKWPrimeComponents.separate_components'),
        ('bkw_named_lists_CGMNRectangleSearch_rectangle', 'CGMNRectangleSearch.rectangle', "BKWSevenThreshold.q", 'CGMNLemmaEight.padded_rectangle'),
        ('bkw_named_lists_CGMNRectangleSearch_lemma_8', 'CGMNRectangleSearch.lemma_8', "BKWSevenThreshold.q", 'CGMNRectangleSearch.rectangle'),
        ('bkw_named_lists_CGMNRectangleSearch_empty_shore', 'CGMNRectangleSearch.empty_shore', "BKWSevenThreshold.q", 'BKWTrimSearch.complete'),
        ('bkw_named_lists_CGMNRectangleSearch_linear_input', 'CGMNRectangleSearch.linear_input', "BKWSevenThreshold.q", 'BKWTrimSearch.time'),
        ('bkw_named_lists_BKWColorLabels_cardinal', 'BKWColorLabels.cardinal', "BKWSevenThreshold.q", 'BKWColorLabels.contains'),
        ('bkw_named_lists_BKWColorLabels_in_range', 'BKWColorLabels.in_range', "BKWSevenThreshold.q", 'BKWColorLabels.contains'),
        ('bkw_named_lists_BKWColorLabels_decoded_row', 'BKWColorLabels.decoded_row', "BKWSevenThreshold.q", 'BKWColorLabels.in_range'),
        ('bkw_named_lists_BKWColorLabels_restore', 'BKWColorLabels.restore', "BKWSevenThreshold.q", 'BKWColorLabels.decoded_row'),
        ('bkw_named_lists_BKWColorLabels_mixed', 'BKWColorLabels.mixed', "BKWSevenThreshold.q", 'BKWColorLabels.restore'),
        ('bkw_named_lists_BKWPaletteSolver_unpack_encoded', 'BKWPaletteSolver.unpack_encoded', "BKWSevenThreshold.q", 'BKWColorLabels.in_range'),
        ('bkw_named_lists_BKWPaletteSolver_recover_good', 'BKWPaletteSolver.recover_good', "BKWSevenThreshold.q", 'BKWPaletteSolver.unpack_encoded'),
        ('bkw_named_lists_BKWPaletteSolver_succeeds', 'BKWPaletteSolver.succeeds', "BKWSevenThreshold.q", 'BKWPaletteSolver.recover_good'),
        ('bkw_named_lists_BKWPaletteSolver_same_edges', 'BKWPaletteSolver.same_edges', "BKWSevenThreshold.q", 'BKWColorLabels.cardinal'),
        ('bkw_named_lists_BKWPaletteSolver_matching_correct', 'BKWPaletteSolver.matching_correct', "BKWSevenThreshold.q", 'BKWPaletteSolver.succeeds'),
        ('bkw_named_lists_BKWPaletteSolver_prime_correct', 'BKWPaletteSolver.prime_correct', "BKWSevenThreshold.q", 'BKWPaletteSolver.succeeds'),
        ('bkw_named_lists_BKWPaletteSolver_rectangle_correct', 'BKWPaletteSolver.rectangle_correct', "BKWSevenThreshold.q", 'CGMNRectangleSearch.rectangle'),
        ('bkw_named_lists_BKWPaletteSolver_empty', 'BKWPaletteSolver.empty', "BKWSevenThreshold.q", 'CGMNRectangleSearch.empty_shore'),
        ('bkw_named_lists_BKWPaletteWork_colors', 'BKWPaletteWork.colors', "BKWSevenThreshold.q", 'BKWPaletteWork.row_spec'),
        ('bkw_named_lists_BKWPaletteWork_cost', 'BKWPaletteWork.cost', "BKWSevenThreshold.q", 'BKWPaletteWork.row_spec'),
        ('bkw_named_lists_BKWPaletteWork_trimmed_entries', 'BKWPaletteWork.trimmed_entries', "BKWSevenThreshold.q", 'BKWTrimRows.width'),
        ('bkw_named_lists_BKWPaletteCost_answer', 'BKWPaletteCost.answer', "BKWSevenThreshold.q", 'BKWTrimSearch.prepared_colors'),
        ('bkw_named_lists_BKWPaletteCost_linear_input', 'BKWPaletteCost.linear_input', "BKWSevenThreshold.q", 'BKWTrimRows.linear'),
        ('bkw_named_lists_BKWNamedLists_short_edges', 'BKWNamedLists.short_edges', "BKWSevenThreshold.q", 'BKWTrimRows.kept'),
        ('bkw_named_lists_BKWNamedLists_matching', 'BKWNamedLists.matching', "BKWSevenThreshold.q", 'BKWPaletteSolver.matching_correct'),
        ('bkw_named_lists_BKWNamedLists_prime', 'BKWNamedLists.prime', "BKWSevenThreshold.q", 'BKWPaletteSolver.prime_correct'),
        ('bkw_named_lists_BKWNamedLists_rectangle', 'BKWNamedLists.rectangle', "BKWSevenThreshold.q", 'BKWPaletteSolver.rectangle_correct'),
        ('bkw_named_lists_BKWNamedLists_empty', 'BKWNamedLists.empty', "BKWSevenThreshold.q", 'BKWPaletteSolver.empty'),
        ('bkw_named_lists_BKWNamedLists_linear_input', 'BKWNamedLists.linear_input', "BKWSevenThreshold.q", 'BKWPaletteCost.linear_input'),
        ('bkw_nine_vertices_BKWTwoHighShore_common_bound', 'BKWTwoHighShore.common_bound', "BKWSevenThreshold.q", 'BKWTotalColoring.neighbor_degree'),
        ('bkw_nine_vertices_BKWTwoHighShore_vertices', 'BKWTwoHighShore.vertices', "BKWSevenThreshold.q", 'BKWTwoHighShore.common_bound'),
        ('bkw_nine_vertices_BKWTwoHighShore_mixed', 'BKWTwoHighShore.mixed', "BKWSevenThreshold.q", 'BKWTwoHighShore.vertices'),
        ('bkw_nine_vertices_BKWCubicNineOrder_count_high', 'BKWCubicNineOrder.count_high', "BKWSevenThreshold.q", 'BKWCubicShores.shore_degree_sum'),
        ('bkw_nine_vertices_BKWCubicNineOrder_four_five', 'BKWCubicNineOrder.four_five', "BKWSevenThreshold.q", 'BKWCubicNineOrder.count_high'),
        ('bkw_nine_vertices_BKWCubicNineOrder_subcubic', 'BKWCubicNineOrder.subcubic', "BKWSevenThreshold.q", 'BKWCubicNineOrder.four_five'),
        ('bkw_nine_vertices_BKWComponentAssembly_assemble', 'BKWComponentAssembly.assemble', "BKWSevenThreshold.q", 'BKWComponentAssembly.same_group'),
        ('bkw_nine_vertices_BKWComponentAssembly_mixed', 'BKWComponentAssembly.mixed', "BKWSevenThreshold.q", 'BKWComponentAssembly.assemble'),
        ('bkw_nine_vertices_BKWSmallComponents_eight', 'BKWSmallComponents.eight', "BKWSevenThreshold.q", 'BKWComponentAssembly.mixed'),
        ('bkw_nine_vertices_BKWSmallComponents_core_eight', 'BKWSmallComponents.core_eight', "BKWSevenThreshold.q", 'BKWSmallComponents.eight'),
        ('bkw_nine_vertices_BKWSmallComponents_core_nine_subcubic', 'BKWSmallComponents.core_nine_subcubic', "BKWSevenThreshold.q", 'BKWSmallComponents.nine_subcubic'),
        ('bkw_nine_vertices_BKWPartialHost_on_subset', 'BKWPartialHost.on_subset', "BKWSevenThreshold.q", 'BKWCubicPullback.extend_lists'),
        ('bkw_nine_vertices_BKWPartialHost_one_last', 'BKWPartialHost.one_last', "BKWSevenThreshold.q", 'BKWCubicPullback.total_of_items'),
        ('bkw_nine_vertices_BKWPartialHost_representatives', 'BKWPartialHost.representatives', "BKWSevenThreshold.q", "Finset.all_card_le_biUnion_card_iff_existsInjective'"),
        ('bkw_nine_vertices_BKWPartialHost_first_set', 'BKWPartialHost.first_set', "BKWSevenThreshold.q", 'BKWPartialHost.representatives'),
        ('bkw_nine_vertices_BKWLightGrid_assemble', 'BKWLightGrid.assemble', "BKWSevenThreshold.q", 'BKWLightGrid.cut'),
        ('bkw_nine_vertices_BKWLightGridBridge_scan_eq', 'BKWLightGridBridge.scan_eq', "BKWSevenThreshold.q", 'BKWLightGridBridge.factor_eq'),
        ('bkw_nine_vertices_BKWFourFiveBlocks_numerical', 'BKWFourFiveBlocks.numerical', "BKWSevenThreshold.q", 'BKWLightGrid.assemble'),
        ('bkw_nine_vertices_BKWFourFiveCollision_coefficient_value', 'BKWFourFiveCollision.coefficient_value', "BKWSevenThreshold.q", 'BKWFourFiveBlocks.numerical'),
        ('bkw_nine_vertices_BKWFourFiveCollision_lists', 'BKWFourFiveCollision.lists', "BKWSevenThreshold.q", 'BKWFourFiveCollision.coefficient_value'),
        ('bkw_nine_vertices_BKWFourFivePatterns_col_injective', 'BKWFourFivePatterns.col_injective', "BKWSevenThreshold.q", 'BKWFourFivePatterns.order_injective'),
        ('bkw_nine_vertices_BKWFourFivePatterns_normalize', 'BKWFourFivePatterns.normalize', "BKWSevenThreshold.q", 'BKWFourFivePatterns.kind'),
        ('bkw_nine_vertices_BKWFourFivePatterns_classify', 'BKWFourFivePatterns.classify', "BKWSevenThreshold.q", 'BKWFourFivePatterns.renumber'),
        ('bkw_nine_vertices_BKWFourFiveHosts_split_lists', 'BKWFourFiveHosts.split_lists', "BKWSevenThreshold.q", 'BKWPartialHost.one_last'),
        ('bkw_nine_vertices_BKWFourFiveHosts_star_lists', 'BKWFourFiveHosts.star_lists', "BKWSevenThreshold.q", 'BKWPartialHost.first_set'),
        ('bkw_nine_vertices_BKWFourFiveHosts_lists', 'BKWFourFiveHosts.lists', "BKWSevenThreshold.q", 'BKWFourFiveHosts.split_lists'),
        ('bkw_nine_vertices_BKWFourFiveTransfer_mixed', 'BKWFourFiveTransfer.mixed', "BKWSevenThreshold.q", 'BKWFourFiveTransfer.joined'),
        ('bkw_nine_vertices_BKWMixedNine_large_ordered', 'BKWMixedNine.large_ordered', "BKWSevenThreshold.q", 'BKWFourFiveTransfer.mixed'),
        ('bkw_nine_vertices_BKWMixedNine_nine', 'BKWMixedNine.nine', "BKWSevenThreshold.q", 'BKWMixedNine.large_ordered'),
        ('bkw_nine_vertices_BKWMixedNine_components', 'BKWMixedNine.components', "BKWSevenThreshold.q", 'BKWComponentAssembly.mixed'),
        ('bkw_nine_vertices_BKWMixedNine_core_components', 'BKWMixedNine.core_components', "BKWSevenThreshold.q", 'BKWMixedNine.components'),
        ('bkw_nine_vertices_BKWMixedNine_necessary_component', 'BKWMixedNine.necessary_component', "BKWSevenThreshold.q", 'BKWMixedNine.core_components'),
        ('bkw_nine_vertices_BKWMixedNineAlgorithm_solve_correct', 'BKWMixedNineAlgorithm.solve_correct', "BKWSevenThreshold.q", 'BKWMixedNine.nine'),
        ('bkw_nine_vertices_BKWMixedNineAlgorithm_time', 'BKWMixedNineAlgorithm.time', "BKWSevenThreshold.q", 'BKWCubicSearchTime.cost_bound'),
        ('cgmn_short_rectangle_lists_CGMNTailRectangle_fill_room', 'CGMNTailRectangle.fill_room', "BKWSevenThreshold.q", 'CGMNTailRectangle.read'),
        ('cgmn_short_rectangle_lists_CGMNTailRectangle_embedded', 'CGMNTailRectangle.embedded', "BKWSevenThreshold.q", 'CGMNTailRectangle.fill_room'),
        ('cgmn_short_rectangle_lists_CGMNTailRectangle_ordered', 'CGMNTailRectangle.ordered', "BKWSevenThreshold.q", 'CGMNTailRectangle.embedded'),
        ('cgmn_short_rectangle_lists_CGMNTailRectangle_total', 'CGMNTailRectangle.total', "BKWSevenThreshold.q", 'CGMNTailRectangle.count'),
        ('cgmn_short_rectangle_lists_CGMNProfileMinimum_lower', 'CGMNProfileMinimum.lower', "BKWSevenThreshold.q", 'CGMNProfileMinimum.distinct_sum'),
        ('cgmn_short_rectangle_lists_CGMNProfileMinimum_attained', 'CGMNProfileMinimum.attained', "BKWSevenThreshold.q", 'CGMNTailRectangle.total'),
        ('cgmn_short_rectangle_lists_CGMNProfileMinimum_minimum', 'CGMNProfileMinimum.minimum', "BKWSevenThreshold.q", 'CGMNProfileMinimum.lower'),
        ('cgmn_short_rectangle_lists_CGMNColumnSelection_nested_hall', 'CGMNColumnSelection.nested_hall', "BKWSevenThreshold.q", 'CGMNColumnSelection.eligible_mono'),
        ('cgmn_short_rectangle_lists_CGMNColumnSelection_permute', 'CGMNColumnSelection.permute', "BKWSevenThreshold.q", 'CGMNColumnSelection.position_injective'),
        ('cgmn_short_rectangle_lists_CGMNColumnSelection_profile', 'CGMNColumnSelection.profile', "BKWSevenThreshold.q", 'CGMNTailRectangle.ordered'),
        ('cgmn_short_rectangle_lists_CGMNShortRows_union_test', 'CGMNShortRows.union_test', "BKWSevenThreshold.q", 'CGMNShortRows.excluded'),
        ('cgmn_short_rectangle_lists_CGMNShortRows_at_most_one', 'CGMNShortRows.at_most_one', "BKWSevenThreshold.q", 'CGMNShortRows.union_test'),
        ('cgmn_short_rectangle_lists_CGMNShortRows_rectangle', 'CGMNShortRows.rectangle', "BKWSevenThreshold.q", 'CGMNColumnSelection.profile'),
        ('cgmn_short_rectangle_lists_CGMNShortRows_short_per_row', 'CGMNShortRows.short_per_row', "BKWSevenThreshold.q", 'CGMNShortRows.rectangle'),
        ('cgmn_short_rectangle_lists_CGMNShortRows_shared_long', 'CGMNShortRows.shared_long', "BKWSevenThreshold.q", 'CGMNShortRows.rectangle'),
        ('cgmn_short_rectangle_lists_CGMNProfileSearch_trimmed', 'CGMNProfileSearch.trimmed', "BKWSevenThreshold.q", 'BKWTrimRows.kept'),
        ('cgmn_short_rectangle_lists_CGMNProfileSearch_encoded', 'CGMNProfileSearch.encoded', "BKWSevenThreshold.q", 'BKWColorLabels.cardinal'),
        ('cgmn_short_rectangle_lists_CGMNProfileSearch_natural', 'CGMNProfileSearch.natural', "BKWSevenThreshold.q", 'CGMNShortRows.rectangle'),
        ('cgmn_short_rectangle_lists_CGMNProfileSearch_arbitrary', 'CGMNProfileSearch.arbitrary', "BKWSevenThreshold.q", 'CGMNProfileSearch.natural'),
        ('cgmn_short_rectangle_lists_CGMNProfileSearch_one_short', 'CGMNProfileSearch.one_short', "BKWSevenThreshold.q", 'CGMNProfileSearch.arbitrary'),
        ('cgmn_short_rectangle_lists_CGMNColumnAlgorithm_probe_spec', 'CGMNColumnAlgorithm.probe_spec', "BKWSevenThreshold.q", 'CGMNColumnAlgorithm.every_spec'),
        ('cgmn_short_rectangle_lists_CGMNColumnAlgorithm_push_valid', 'CGMNColumnAlgorithm.push_valid', "BKWSevenThreshold.q", 'CGMNColumnAlgorithm.probe_spec'),
        ('cgmn_short_rectangle_lists_CGMNColumnCorrect_fresh', 'CGMNColumnCorrect.fresh', "BKWSevenThreshold.q", 'CGMNColumnAlgorithm.first_spec'),
        ('cgmn_short_rectangle_lists_CGMNColumnCorrect_sound', 'CGMNColumnCorrect.sound', "BKWSevenThreshold.q", 'CGMNColumnAlgorithm.push_valid'),
        ('cgmn_short_rectangle_lists_CGMNColumnCorrect_complete', 'CGMNColumnCorrect.complete', "BKWSevenThreshold.q", 'CGMNColumnCorrect.fresh'),
        ('cgmn_short_rectangle_lists_CGMNColumnCorrect_decision', 'CGMNColumnCorrect.decision', "BKWSevenThreshold.q", 'CGMNColumnCorrect.complete'),
        ('cgmn_short_rectangle_lists_CGMNColumnCorrect_time', 'CGMNColumnCorrect.time', "BKWSevenThreshold.q", 'CGMNColumnAlgorithm.first_cost'),
        ('cgmn_short_rectangle_lists_CGMNRecognizedRectangle_reordered', 'CGMNRecognizedRectangle.reordered', "BKWSevenThreshold.q", 'CGMNColumnCorrect.decision'),
        ('cgmn_short_rectangle_lists_CGMNRecognizedRectangle_recognized', 'CGMNRecognizedRectangle.recognized', "BKWSevenThreshold.q", 'CGMNProfileSearch.arbitrary'),
        ('cgmn_short_rectangle_lists_CGMNRecognizedRectangle_measured', 'CGMNRecognizedRectangle.measured', "BKWSevenThreshold.q", 'CGMNColumnCorrect.time'),
        ('bkw_ten_cubic_hosts_BKWRegularShoreEquality_missing', 'BKWRegularShoreEquality.missing', "BKWSevenThreshold.q", 'BKWTheoremCCounterexamples.avoids_incident'),
        ('bkw_ten_cubic_hosts_BKWRegularShoreEquality_matched', 'BKWRegularShoreEquality.matched', "BKWSevenThreshold.q", 'BKWRegularShoreEquality.missing'),
        ('bkw_ten_cubic_hosts_BKWRegularShoreEquality_balanced', 'BKWRegularShoreEquality.balanced', "BKWSevenThreshold.q", 'BKWRegularShoreEquality.matched'),
        ('bkw_ten_cubic_hosts_BKWRegularShoreEquality_rectangle', 'BKWRegularShoreEquality.rectangle', "BKWSevenThreshold.q", 'BKWRegularShoreEquality.balanced'),
        ('bkw_ten_cubic_hosts_BKWCubicTenOrdinary_four_impossible', 'BKWCubicTenOrdinary.four_impossible', "BKWSevenThreshold.q", 'BKWRegularShoreEquality.rectangle'),
        ('bkw_ten_cubic_hosts_BKWCubicTenOrdinary_cycle_exact', 'BKWCubicTenOrdinary.cycle_exact', "BKWSevenThreshold.q", 'BKWCubicTenOrdinary.four_impossible'),
        ('bkw_ten_cubic_hosts_BKWCubicTenOrdinary_split_exact', 'BKWCubicTenOrdinary.split_exact', "BKWSevenThreshold.q", 'BKWCubicTenOrdinary.split_legal'),
        ('bkw_ten_cubic_hosts_BKWTenMissingCycleBlocks_numerical', 'BKWTenMissingCycleBlocks.numerical', "BKWSevenThreshold.q", 'BKWLightGrid.assemble'),
        ('bkw_ten_cubic_hosts_BKWTenMissingSplitBlocks_numerical', 'BKWTenMissingSplitBlocks.numerical', "BKWSevenThreshold.q", 'BKWLightGrid.assemble'),
        ('bkw_ten_cubic_hosts_BKWTenMissingCycle_coefficient_value', 'BKWTenMissingCycle.coefficient_value', "BKWSevenThreshold.q", 'BKWTenMissingCycleBlocks.numerical'),
        ('bkw_ten_cubic_hosts_BKWTenMissingSplit_coefficient_value', 'BKWTenMissingSplit.coefficient_value', "BKWSevenThreshold.q", 'BKWTenMissingSplitBlocks.numerical'),
        ('bkw_ten_cubic_hosts_BKWTenMissingCycle_lists', 'BKWTenMissingCycle.lists', "BKWSevenThreshold.q", 'BKWTenMissingCycle.coefficient_value'),
        ('bkw_ten_cubic_hosts_BKWTenMissingSplit_lists', 'BKWTenMissingSplit.lists', "BKWSevenThreshold.q", 'BKWTenMissingSplit.coefficient_value'),
        ('bkw_ten_cubic_hosts_BKWCubicTenBounds_mixed', 'BKWCubicTenBounds.mixed', "BKWSevenThreshold.q", 'BKWTenMissingCycle.lists'),
        ('bkw_ten_cubic_hosts_BKWCubicTenBounds_cycle_list_exact', 'BKWCubicTenBounds.cycle_list_exact', "BKWSevenThreshold.q", 'BKWCubicTenBounds.mixed'),
        ('bkw_ten_cubic_hosts_BKWCubicTenBounds_split_list_bounds', 'BKWCubicTenBounds.split_list_bounds', "BKWSevenThreshold.q", 'BKWCubicTenBounds.mixed'),
        ('bkw_ten_cubic_hosts_BKWCubicTenAlgorithms_correct', 'BKWCubicTenAlgorithms.correct', "BKWSevenThreshold.q", 'BKWCubicTenBounds.mixed'),
        ('bkw_ten_cubic_hosts_BKWCubicTenAlgorithms_time_for_slots', 'BKWCubicTenAlgorithms.time_for_slots', "BKWSevenThreshold.q", 'BKWCubicSearchTime.cost_bound'),
        ('bkw_ten_cubic_hosts_BKWCubicTenAlgorithms_time', 'BKWCubicTenAlgorithms.time', "BKWSevenThreshold.q", 'BKWCubicTenAlgorithms.time_for_slots'),
        ('cgmn_partial_upper_CGMNPartialGlue_at_private', 'CGMNPartialGlue.at_private', "BKWSevenThreshold.q", 'CGMNPartialDegrees.private_star'),
        ('cgmn_partial_upper_CGMNPartialGlue_at_terminal', 'CGMNPartialGlue.at_terminal', "BKWSevenThreshold.q", 'CGMNPartialDegrees.terminal_star'),
        ('cgmn_partial_upper_CGMNPartialGlue_at_external', 'CGMNPartialGlue.at_external', "BKWSevenThreshold.q", 'CGMNPartialDegrees.unreplaced_star'),
        ('cgmn_partial_upper_CGMNPartialGlue_assemble', 'CGMNPartialGlue.assemble', "BKWSevenThreshold.q", 'CGMNPartialGlue.at_private'),
        ('cgmn_partial_upper_CGMNExteriorStars_port_value', 'CGMNExteriorStars.port_value', "BKWSevenThreshold.q", 'CGMNExteriorStars.on_first'),
        ('cgmn_partial_upper_CGMNExteriorStars_prepare', 'CGMNExteriorStars.prepare', "BKWSevenThreshold.q", 'CGMNExteriorStars.port_value'),
        ('cgmn_partial_upper_CGMNPartialBlockJoin_join', 'CGMNPartialBlockJoin.join', "BKWSevenThreshold.q", 'CGMNPartialBlockJoin.port_inside'),
        ('cgmn_partial_upper_CGMNPartialListUpper_connector_ends', 'CGMNPartialListUpper.connector_ends', "BKWSevenThreshold.q", 'CGMNPartialBlockJoin.port_inside'),
        ('cgmn_partial_upper_CGMNPartialListUpper_extend', 'CGMNPartialListUpper.extend', "BKWSevenThreshold.q", 'CGMNPartialGlue.assemble'),
        ('cgmn_partial_upper_CGMNPartialListUpper_independent_lists', 'CGMNPartialListUpper.independent_lists', "BKWSevenThreshold.q", 'CGMNPartialListUpper.extend'),
        ('cgmn_partial_upper_CGMNPartialListUpper_total', 'CGMNPartialListUpper.total', "BKWSevenThreshold.q", 'CGMNPartialListUpper.independent_lists'),
        ('cgmn_partial_upper_CGMNPartialEqual_equal_of_obstruction', 'CGMNPartialEqual.equal_of_obstruction', "BKWSevenThreshold.q", 'CGMNPartialEqual.palette_monotone'),
        ('cgmn_partial_upper_CGMNPartialEqual_exact_thresholds', 'CGMNPartialEqual.exact_thresholds', "BKWSevenThreshold.q", 'CGMNPartialEqual.equal_of_obstruction'),
        ('cgmn_partial_upper_CGMNPartialComplete_independent', 'CGMNPartialComplete.independent', "BKWSevenThreshold.q", 'CGMNPartialComplete.right_mem'),
        ('cgmn_partial_upper_CGMNPartialComplete_connected', 'CGMNPartialComplete.connected', "BKWSevenThreshold.q", 'CGMNPartialComplete.left_mem'),
        ('cgmn_partial_upper_CGMNPartialComplete_partial_square', 'CGMNPartialComplete.partial_square', "BKWSevenThreshold.q", 'CGMNPartialComplete.independent'),
        ('cgmn_partial_upper_CGMNPartialComplete_fifty_vertices', 'CGMNPartialComplete.fifty_vertices', "BKWSevenThreshold.q", 'CGMNPartialComplete.partial_square'),
        ('cgmn_partial_upper_CGMNPartialBipartition_lift', 'CGMNPartialBipartition.lift', "BKWSevenThreshold.q", 'CGMNPartialBipartition.at_port'),
        ('cgmn_partial_upper_CGMNPartialBipartition_port_color', 'CGMNPartialBipartition.port_color', "BKWSevenThreshold.q", 'CGMNPartialBipartition.same_block'),
        ('cgmn_partial_upper_CGMNPartialBipartition_descend', 'CGMNPartialBipartition.descend', "BKWSevenThreshold.q", 'CGMNPartialBipartition.port_color'),
        ('cgmn_partial_upper_CGMNPartialBipartition_equivalence', 'CGMNPartialBipartition.equivalence', "BKWSevenThreshold.q", 'CGMNPartialBipartition.lift'),
        ('cgmn_partial_upper_CGMNPartialTransfer_from_base', 'CGMNPartialTransfer.from_base', "BKWSevenThreshold.q", 'CGMNPartialListUpper.extend'),
        ('cgmn_partial_upper_CGMNPartialTransfer_bipartite_upper', 'CGMNPartialTransfer.bipartite_upper', "BKWSevenThreshold.q", 'CGMNPartialBipartition.equivalence'),
        ('cgmn_partial_upper_CGMNPartialTransfer_support_exact', 'CGMNPartialTransfer.support_exact', "BKWSevenThreshold.q", 'CGMNPartialTransfer.bipartite_upper'),
        ('cgmn_partial_upper_CGMNPartialShortBlocks_block', 'CGMNPartialShortBlocks.block', "BKWSevenThreshold.q", 'CGMNPartialShortBlocks.residual_long'),
        ('cgmn_partial_upper_CGMNPartialShortBlocks_independent_lists', 'CGMNPartialShortBlocks.independent_lists', "BKWSevenThreshold.q", 'CGMNPartialShortBlocks.block'),
        ('cgmn_partial_upper_CGMNPartialColorSearch_natural', 'CGMNPartialColorSearch.natural', "BKWSevenThreshold.q", 'BKWTrimSearch.complete'),
        ('cgmn_partial_upper_CGMNPartialColorSearch_solve', 'CGMNPartialColorSearch.solve', "BKWSevenThreshold.q", 'CGMNPartialColorSearch.natural'),
        ('cgmn_partial_upper_CGMNPartialColorSearch_on_replacement', 'CGMNPartialColorSearch.on_replacement', "BKWSevenThreshold.q", 'CGMNPartialColorSearch.solve'),
        ('cgmn_partial_upper_CGMNPartialColorSearch_work', 'CGMNPartialColorSearch.work', "BKWSevenThreshold.q", 'BKWPaletteCost.linear_input'),
        ('cgmn_partial_upper_CGMNPartialNumbering_numbered_upper', 'CGMNPartialNumbering.numbered_upper', "BKWSevenThreshold.q", 'CGMNPartialNumbering.inclusion'),
        ('cgmn_partial_upper_CGMNPartialNumbering_correct', 'CGMNPartialNumbering.correct', "BKWSevenThreshold.q", 'CGMNPartialNumbering.numbered_upper'),
        ('cgmn_partial_upper_CGMNPartialNumbering_input_bound', 'CGMNPartialNumbering.input_bound', "BKWSevenThreshold.q", 'CGMNPartialColorSearch.work'),
        ('bkw_component_solver_BKWComponentTables_root_part', 'BKWComponentTables.root_part', "BKWSevenThreshold.q", 'BKWVertexGraph.component_eq_of_mem'),
        ('bkw_component_solver_BKWComponentTables_root_root', 'BKWComponentTables.root_root', "BKWSevenThreshold.q", 'BKWComponentTables.same_root'),
        ('bkw_component_solver_BKWComponentTables_read_key', 'BKWComponentTables.read_key', "BKWSevenThreshold.q", 'BKWComponentTables.root'),
        ('bkw_component_solver_BKWComponentTables_selected', 'BKWComponentTables.selected', "BKWSevenThreshold.q", 'BKWComponentTables.root_root'),
        ('bkw_component_solver_BKWComponentTables_local_valid', 'BKWComponentTables.local_valid', "BKWSevenThreshold.q", 'BKWCoreInduced.seed_valid'),
        ('bkw_component_solver_BKWComponentSearch_read', 'BKWComponentSearch.read', "BKWSevenThreshold.q", 'BKWComponentTables.selected'),
        ('bkw_component_solver_BKWComponentSearch_assemble_correct', 'BKWComponentSearch.assemble_correct', "BKWSevenThreshold.q", 'BKWComponentSearch.read'),
        ('bkw_component_solver_BKWComponentSearch_of_components', 'BKWComponentSearch.of_components', "BKWSevenThreshold.q", 'BKWComponentSearch.assemble_correct'),
        ('bkw_component_solver_BKWComponentSearch_nine', 'BKWComponentSearch.nine', "BKWSevenThreshold.q", 'BKWComponentSearch.of_components'),
        ('bkw_component_solver_BKWComponentSearch_global_budget', 'BKWComponentSearch.global_budget', "BKWSevenThreshold.q", 'BKWSmallComponents.induced_cap'),
        ('bkw_component_solver_BKWComponentWork_under_ceiling', 'BKWComponentWork.under_ceiling', "BKWSevenThreshold.q", 'BKWComponentWork.ceiling'),
        ('bkw_component_solver_BKWComponentWork_input_subset', 'BKWComponentWork.input_subset', "BKWSevenThreshold.q", 'BKWNineRestriction.embed_index'),
        ('bkw_component_solver_BKWComponentWork_vertex_owner', 'BKWComponentWork.vertex_owner', "BKWSevenThreshold.q", 'BKWComponentTables.same_root'),
        ('bkw_component_solver_BKWComponentWork_edge_owner', 'BKWComponentWork.edge_owner', "BKWSevenThreshold.q", 'BKWComponentWork.vertex_owner'),
        ('bkw_component_solver_BKWComponentWork_partition_bound', 'BKWComponentWork.partition_bound', "BKWSevenThreshold.q", 'Finset.sum_comm'),
        ('bkw_component_solver_BKWComponentWork_input_once', 'BKWComponentWork.input_once', "BKWSevenThreshold.q", 'BKWComponentWork.partition_bound'),
        ('bkw_component_solver_BKWComponentBound_local_work', 'BKWComponentBound.local_work', "BKWSevenThreshold.q", 'BKWPaletteCost.linear_input'),
        ('bkw_component_solver_BKWComponentBound_all_components', 'BKWComponentBound.all_components', "BKWSevenThreshold.q", 'BKWComponentWork.input_once'),
        ('bkw_component_solver_BKWComponentBound_degree_bound', 'BKWComponentBound.degree_bound', "BKWSevenThreshold.q", 'BKWBalancedOrder.degree_le_opposite'),
        ('bkw_component_solver_BKWComponentBound_nine', 'BKWComponentBound.nine', "BKWSevenThreshold.q", 'BKWComponentBound.all_components'),
        ('bkw_component_solver_BKWComponentCore_correct', 'BKWComponentCore.correct', "BKWSevenThreshold.q", 'BKWComponentSearch.nine'),
        ('bkw_component_solver_BKWComponentClock_agrees', 'BKWComponentClock.agrees', "BKWSevenThreshold.q", 'BKWComponentClock.finish'),
        ('bkw_component_solver_BKWComponentClock_charged', 'BKWComponentClock.charged', "BKWSevenThreshold.q", 'BKWComponentClock.partitions'),
        ('bkw_component_solver_BKWComponentClock_structural_polynomial', 'BKWComponentClock.structural_polynomial', "BKWSevenThreshold.q", 'BKWComponentClock.structural'),
        ('bkw_component_solver_BKWComponentClock_nine', 'BKWComponentClock.nine', "BKWSevenThreshold.q", 'BKWComponentClock.charged'),
        ('bkw_component_solver_BKWComponentCoreClock_agrees', 'BKWComponentCoreClock.agrees', "BKWSevenThreshold.q", 'BKWComponentClock.agrees'),
        ('bkw_component_solver_BKWComponentCoreClock_entries_le', 'BKWComponentCoreClock.entries_le', "BKWSevenThreshold.q", 'BKWComponentWork.input_subset'),
        ('bkw_component_solver_BKWComponentCoreClock_nine', 'BKWComponentCoreClock.nine', "BKWSevenThreshold.q", 'BKWComponentClock.nine'),
        ('bkw_component_solver_BKWComponentCoreClock_colored', 'BKWComponentCoreClock.colored', "BKWSevenThreshold.q", 'BKWComponentCore.correct'),
        ('bkw_ten_subcubic_BKWCubicTenShores_imbalanced', 'BKWCubicTenShores.imbalanced', "BKWSevenThreshold.q", 'BKWCubicNineOrder.count_high'),
        ('bkw_ten_subcubic_BKWCubicTenShores_small_shore', 'BKWCubicTenShores.small_shore', "BKWSevenThreshold.q", 'BKWCubicSmallOrder.unbalanced'),
        ('bkw_ten_subcubic_BKWCubicTenShores_reduce_balanced', 'BKWCubicTenShores.reduce_balanced', "BKWSevenThreshold.q", 'BKWCubicTenShores.small_shore'),
        ('bkw_ten_subcubic_BKWCubicTenPeel_restore_valid', 'BKWCubicTenPeel.restore_valid', "BKWSevenThreshold.q", 'BKWSevenPaint.extend'),
        ('bkw_ten_subcubic_BKWCubicTenPeel_peel', 'BKWCubicTenPeel.peel', "BKWSevenThreshold.q", 'BKWCubicTenPeel.restore_valid'),
        ('bkw_ten_subcubic_BKWCubicTenPeel_from_eight', 'BKWCubicTenPeel.from_eight', "BKWSevenThreshold.q", 'BKWCubicTenPeel.peel'),
        ('bkw_ten_subcubic_BKWCubicTenExceptions_host0', 'BKWCubicTenExceptions.host0', "BKWSevenThreshold.q", 'BKWCubicTenPeel.from_eight'),
        ('bkw_ten_subcubic_BKWCubicTenExceptions_host1', 'BKWCubicTenExceptions.host1', "BKWSevenThreshold.q", 'BKWCubicTenPeel.from_eight'),
        ('bkw_ten_subcubic_BKWCubicTenExceptions_host2', 'BKWCubicTenExceptions.host2', "BKWSevenThreshold.q", 'BKWCubicTenPeel.from_eight'),
        ('bkw_ten_subcubic_BKWCubicTenBoardCase0_verified', 'BKWCubicTenBoardCase0.verified', "BKWSevenThreshold.q", 'BKWCubicTenBoardData.slice'),
        ('bkw_ten_subcubic_BKWCubicTenBoardCase1_verified', 'BKWCubicTenBoardCase1.verified', "BKWSevenThreshold.q", 'BKWCubicTenBoardData.slice'),
        ('bkw_ten_subcubic_BKWCubicTenBoardCase2_verified', 'BKWCubicTenBoardCase2.verified', "BKWSevenThreshold.q", 'BKWCubicTenBoardData.slice'),
        ('bkw_ten_subcubic_BKWCubicTenBoardProof_first_row', 'BKWCubicTenBoardProof.first_row', "BKWSevenThreshold.q", 'BKWCubicTenBoardProof.columnRank'),
        ('bkw_ten_subcubic_BKWCubicTenBoardProof_sorted', 'BKWCubicTenBoardProof.sorted', "BKWSevenThreshold.q", 'BKWFourFivePatterns.order_strict'),
        ('bkw_ten_subcubic_BKWCubicTenBoardProof_select', 'BKWCubicTenBoardProof.select', "BKWSevenThreshold.q", 'BKWCubicTenBoardProof.first_row'),
        ('bkw_ten_subcubic_BKWCubicTenBoardCover_sorted_test', 'BKWCubicTenBoardCover.sorted_test', "BKWSevenThreshold.q", 'BKWCubicTenBoardCover.test'),
        ('bkw_ten_subcubic_BKWCubicTenBoardCover_read', 'BKWCubicTenBoardCover.read', "BKWSevenThreshold.q", 'BKWCubicTenBoardProof.all_iff'),
        ('bkw_ten_subcubic_BKWCubicTenBoardCover_cover', 'BKWCubicTenBoardCover.cover', "BKWSevenThreshold.q", 'BKWCubicTenBoardCover.read'),
        ('bkw_ten_subcubic_BKWCubicTenHostFamily_lists', 'BKWCubicTenHostFamily.lists', "BKWSevenThreshold.q", 'BKWCubicTenExceptions.host0'),
        ('bkw_ten_subcubic_BKWCubicTenTransfer_degree_count', 'BKWCubicTenTransfer.degree_count', "BKWSevenThreshold.q", 'BKWCubicTenBoardProof.count_eq'),
        ('bkw_ten_subcubic_BKWCubicTenTransfer_transfer', 'BKWCubicTenTransfer.transfer', "BKWSevenThreshold.q", 'BKWCubicTenHostFamily.link'),
        ('bkw_ten_subcubic_BKWCubicTenTransfer_balanced', 'BKWCubicTenTransfer.balanced', "BKWSevenThreshold.q", 'BKWCubicTenTransfer.transfer'),
        ('bkw_ten_subcubic_BKWCubicTenCore_five_four', 'BKWCubicTenCore.five_four', "BKWSevenThreshold.q", 'BKWCubicTenTransfer.balanced'),
        ('bkw_ten_subcubic_BKWCubicTenCore_mixed', 'BKWCubicTenCore.mixed', "BKWSevenThreshold.q", 'BKWCubicTenCore.five_four'),
        ('bkw_ten_subcubic_BKWCubicTenCore_core_components', 'BKWCubicTenCore.core_components', "BKWSevenThreshold.q", 'BKWCubicTenCore.mixed'),
        ('bkw_ten_subcubic_BKWCubicTenCore_slot_bound', 'BKWCubicTenCore.slot_bound', "BKWSevenThreshold.q", 'BKWEightEuler.all_degrees'),
        ('bkw_ten_subcubic_BKWCubicTen_checked', 'BKWCubicTen.checked', "BKWSevenThreshold.q", 'BKWCubicTenBoardCase0.verified'),
        ('bkw_ten_subcubic_BKWCubicTen_mixed', 'BKWCubicTen.mixed', "BKWSevenThreshold.q", 'BKWCubicTen.checked'),
        ('bkw_ten_subcubic_BKWCubicTen_core_components', 'BKWCubicTen.core_components', "BKWSevenThreshold.q", 'BKWCubicTen.checked'),
        ('bkw_ten_subcubic_BKWCubicTen_necessary_component', 'BKWCubicTen.necessary_component', "BKWSevenThreshold.q", 'BKWCubicTen.checked'),
        ('bkw_ten_subcubic_BKWCubicTen_solve_correct', 'BKWCubicTen.solve_correct', "BKWSevenThreshold.q", 'BKWCubicTen.mixed'),
        ('bkw_ten_subcubic_BKWCubicTen_time', 'BKWCubicTen.time', "BKWSevenThreshold.q", 'BKWCubicTenAlgorithms.time_for_slots'),
        ('bkw_ten_high_degree_ACKFourPairPacking_disjoint_templates', 'ACKFourPairPacking.disjoint_templates', "BKWSevenThreshold.q", 'ACKFourPairPacking.image_overlap'),
        ('bkw_ten_high_degree_ACKFourPairPacking_overlap_templates', 'ACKFourPairPacking.overlap_templates', "BKWSevenThreshold.q", 'ACKFourPairPacking.image_overlap'),
        ('bkw_ten_high_degree_ACKFourPairPacking_project', 'ACKFourPairPacking.project', "BKWSevenThreshold.q", 'ACKFourPairPacking.separated'),
        ('bkw_ten_high_degree_ACKFourPairThreshold_overlap', 'ACKFourPairThreshold.overlap', "BKWSevenThreshold.q", 'ACKFourPairPacking.project'),
        ('bkw_ten_high_degree_ACKFourPairThreshold_positive', 'ACKFourPairThreshold.positive', "BKWSevenThreshold.q", 'ACKFourPairThreshold.overlap'),
        ('bkw_ten_high_degree_ACKFourPairBoundary_obstruction', 'ACKFourPairBoundary.obstruction', "BKWSevenThreshold.q", 'ACKFourPairBoundary.pairs'),
        ('bkw_ten_high_degree_ACKFourPairBoundary_exact_threshold', 'ACKFourPairBoundary.exact_threshold', "BKWSevenThreshold.q", 'ACKFourPairBoundary.obstruction'),
        ('bkw_ten_high_degree_BKWHardShore_vertices', 'BKWHardShore.vertices', "BKWSevenThreshold.q", 'BKWTwoHighShore.unused'),
        ('bkw_ten_high_degree_BKWHardShore_local_edges_first', 'BKWHardShore.local_edges_first', "BKWSevenThreshold.q", 'BKWHardShore.vertices'),
        ('bkw_ten_high_degree_BKWFourShoreFive_universal', 'BKWFourShoreFive.universal', "BKWSevenThreshold.q", 'BKWEightConfigurations.neighbor_count'),
        ('bkw_ten_high_degree_BKWFourShoreFive_full_bound', 'BKWFourShoreFive.full_bound', "BKWSevenThreshold.q", 'BKWFourShoreFive.universal'),
        ('bkw_ten_high_degree_BKWFourShoreFive_local_profile', 'BKWFourShoreFive.local_profile', "BKWSevenThreshold.q", 'ACKFourPairThreshold.positive'),
        ('bkw_ten_high_degree_BKWFourShoreFive_mixed', 'BKWFourShoreFive.mixed', "BKWSevenThreshold.q", 'BKWFourShoreFive.local_profile'),
        ('bkw_ten_high_degree_BKWTenHighOrder_square', 'BKWTenHighOrder.square', "BKWSevenThreshold.q", 'BKWBalancedSubgraphs.components'),
        ('bkw_ten_high_degree_BKWTenHighOrder_ordered', 'BKWTenHighOrder.ordered', "BKWSevenThreshold.q", 'BKWFourShoreFive.mixed'),
        ('bkw_ten_high_degree_BKWTenHighOrder_high', 'BKWTenHighOrder.high', "BKWSevenThreshold.q", 'BKWTenHighOrder.ordered'),
        ('bkw_ten_high_degree_BKWTenHighAlgorithm_slots', 'BKWTenHighAlgorithm.slots', "BKWSevenThreshold.q", 'BKWCubicShores.shore_degree_sum'),
        ('bkw_ten_high_degree_BKWTenHighAlgorithm_solve_correct', 'BKWTenHighAlgorithm.solve_correct', "BKWSevenThreshold.q", 'BKWTenHighOrder.high'),
        ('bkw_ten_high_degree_BKWTenHighAlgorithm_time', 'BKWTenHighAlgorithm.time', "BKWSevenThreshold.q", 'BKWTenHighAlgorithm.slots'),
        ('bkw_ten_high_degree_BKWTenHighExamples_five_edges', 'BKWTenHighExamples.five_edges', "BKWSevenThreshold.q", 'BKWFourShoreFive.mixed'),
        ('cgmn_short_density_CGMNShortDensity_prefix_le_suffix', 'CGMNShortDensity.prefix_le_suffix', "BKWSevenThreshold.q", 'Finset.sum_le_sum'),
        ('cgmn_short_density_CGMNShortDensity_prefix_average', 'CGMNShortDensity.prefix_average', "BKWSevenThreshold.q", 'CGMNShortDensity.prefix_le_suffix'),
        ('cgmn_short_density_CGMNShortDensity_sorted_prefix', 'CGMNShortDensity.sorted_prefix', "BKWSevenThreshold.q", 'CGMNShortDensity.prefix_average'),
        ('cgmn_short_density_CGMNDensityProfile_prefix_room', 'CGMNDensityProfile.prefix_room', "BKWSevenThreshold.q", 'CGMNDensityProfile.slopes'),
        ('cgmn_short_density_CGMNDensityProfile_common_sub', 'CGMNDensityProfile.common_sub', "BKWSevenThreshold.q", 'CGMNShortDensity.common'),
        ('cgmn_short_density_CGMNDensityProfile_sorted_checks', 'CGMNDensityProfile.sorted_checks', "BKWSevenThreshold.q", 'CGMNDensityProfile.prefix_room'),
        ('cgmn_short_density_CGMNDensityProfile_total_checks', 'CGMNDensityProfile.total_checks', "BKWSevenThreshold.q", 'CGMNDensityProfile.sorted_checks'),
        ('cgmn_short_density_CGMNDensityBoundary_at_zero', 'CGMNDensityBoundary.at_zero', "BKWSevenThreshold.q", 'CGMNShortDensity.common'),
        ('cgmn_short_density_CGMNDensityBoundary_necessary', 'CGMNDensityBoundary.necessary', "BKWSevenThreshold.q", 'CGMNDensityBoundary.at_zero'),
        ('cgmn_short_density_CGMNDensityBoundary_missing_columns', 'CGMNDensityBoundary.missing_columns', "BKWSevenThreshold.q", 'CGMNShortDensity.common'),
        ('cgmn_short_density_CGMNDensityBoundary_separated_count', 'CGMNDensityBoundary.separated_count', "BKWSevenThreshold.q", 'CGMNDensityBoundary.missing_columns'),
        ('cgmn_short_density_CGMNDensityBoundary_separated_iff', 'CGMNDensityBoundary.separated_iff', "BKWSevenThreshold.q", 'CGMNDensityBoundary.necessary'),
        ('cgmn_short_density_CGMNDensityBoundary_full_row_count', 'CGMNDensityBoundary.full_row_count', "BKWSevenThreshold.q", 'CGMNDensityBoundary.full_row'),
        ('cgmn_short_density_CGMNDensityBoundary_full_row_fails', 'CGMNDensityBoundary.full_row_fails', "BKWSevenThreshold.q", 'CGMNDensityBoundary.necessary'),
        ('cgmn_short_density_CGMNDensityColoring_matrix', 'CGMNDensityColoring.matrix', "BKWSevenThreshold.q", 'CGMNRecognizedRectangle.reordered'),
        ('cgmn_short_density_CGMNDensityColoring_trimmed_search', 'CGMNDensityColoring.trimmed_search', "BKWSevenThreshold.q", 'CGMNDensityColoring.matrix'),
        ('cgmn_short_density_CGMNDensityColoring_paint', 'CGMNDensityColoring.paint', "BKWSevenThreshold.q", 'CGMNDensityColoring.trimmed_search'),
        ('cgmn_short_density_CGMNDensityColoring_few_short', 'CGMNDensityColoring.few_short', "BKWSevenThreshold.q", 'CGMNDensityColoring.paint'),
        ('cgmn_short_density_CGMNDensityColoring_with_common', 'CGMNDensityColoring.with_common', "BKWSevenThreshold.q", 'CGMNDensityColoring.paint'),
        ('cgmn_connector_budgets_CGMNConnectorLoss_short_iff', 'CGMNConnectorLoss.short_iff', "BKWSevenThreshold.q", 'CGMNConnectorLoss.hits'),
        ('cgmn_connector_budgets_CGMNConnectorLoss_loss_count', 'CGMNConnectorLoss.loss_count', "BKWSevenThreshold.q", 'CGMNConnectorLoss.short_iff'),
        ('cgmn_connector_budgets_CGMNConnectorLoss_residual_block', 'CGMNConnectorLoss.residual_block', "BKWSevenThreshold.q", 'CGMNDensityColoring.matrix'),
        ('cgmn_connector_budgets_CGMNConnectorLoss_block', 'CGMNConnectorLoss.block', "BKWSevenThreshold.q", 'CGMNConnectorLoss.loss_count'),
        ('cgmn_connector_budgets_CGMNAssignedConnectors_incident_hall', 'CGMNAssignedConnectors.incident_hall', "BKWSevenThreshold.q", 'BKWSevenDensity.handshake'),
        ('cgmn_connector_budgets_CGMNAssignedConnectors_assignment', 'CGMNAssignedConnectors.assignment', "BKWSevenThreshold.q", 'CGMNAssignedConnectors.incident_hall'),
        ('cgmn_connector_budgets_CGMNAssignedConnectors_select_ports', 'CGMNAssignedConnectors.select_ports', "BKWSevenThreshold.q", 'CGMNAssignedConnectors.assignment'),
        ('cgmn_connector_budgets_CGMNAssignedConnectors_distinct_ends', 'CGMNAssignedConnectors.distinct_ends', "BKWSevenThreshold.q", 'CGMNReplacement.port_first'),
        ('cgmn_connector_budgets_CGMNConnectorChoice_per_edge', 'CGMNConnectorChoice.per_edge', "BKWSevenThreshold.q", 'CGMNAssignedConnectors.distinct_ends'),
        ('cgmn_connector_budgets_CGMNConnectorChoice_one_zero', 'CGMNConnectorChoice.one_zero', "BKWSevenThreshold.q", 'Finset.sum_erase_add'),
        ('cgmn_connector_budgets_CGMNConnectorChoice_all_ports', 'CGMNConnectorChoice.all_ports', "BKWSevenThreshold.q", 'CGMNAssignedConnectors.select_ports'),
        ('cgmn_connector_budgets_CGMNConnectorBudget_extend', 'CGMNConnectorBudget.extend', "BKWSevenThreshold.q", 'CGMNConnectorLoss.block'),
        ('cgmn_connector_budgets_CGMNConnectorBudget_oriented', 'CGMNConnectorBudget.oriented', "BKWSevenThreshold.q", 'CGMNConnectorChoice.all_ports'),
        ('cgmn_connector_budgets_CGMNConnectorMass_heavy_bound', 'CGMNConnectorMass.heavy_bound', "BKWSevenThreshold.q", 'Finset.sum_le_sum_of_subset_of_nonneg'),
        ('cgmn_connector_budgets_CGMNConnectorMass_choose', 'CGMNConnectorMass.choose', "BKWSevenThreshold.q", 'CGMNConnectorMass.heavy_bound'),
        ('cgmn_connector_budgets_CGMNConnectorMass_local_mass', 'CGMNConnectorMass.local_mass', "BKWSevenThreshold.q", 'CGMNConnectorLoss.hits'),
        ('cgmn_connector_budgets_CGMNConnectorMass_charged_palette', 'CGMNConnectorMass.charged_palette', "BKWSevenThreshold.q", 'CGMNConnectorBudget.oriented'),
        ('cgmn_connector_budgets_CGMNConnectorMass_large_connectors', 'CGMNConnectorMass.large_connectors', "BKWSevenThreshold.q", 'CGMNConnectorMass.charged_palette'),
        ('cgmn_connector_budgets_BKWLocalBudgetSearch_kept', 'BKWLocalBudgetSearch.kept', "BKWSevenThreshold.q", 'BKWTrimRows.room'),
        ('cgmn_connector_budgets_BKWLocalBudgetSearch_encoded', 'BKWLocalBudgetSearch.encoded', "BKWSevenThreshold.q", 'BKWColorLabels.cardinal'),
        ('cgmn_connector_budgets_BKWLocalBudgetSearch_natural', 'BKWLocalBudgetSearch.natural', "BKWSevenThreshold.q", 'BKWLocalBudgetSearch.kept'),
        ('cgmn_connector_budgets_BKWLocalBudgetSearch_solve', 'BKWLocalBudgetSearch.solve', "BKWSevenThreshold.q", 'BKWLocalBudgetSearch.natural'),
        ('cgmn_connector_budgets_CGMNConnectorAlgorithm_numbered', 'CGMNConnectorAlgorithm.numbered', "BKWSevenThreshold.q", 'CGMNConnectorMass.large_connectors'),
        ('cgmn_connector_budgets_CGMNConnectorAlgorithm_correct', 'CGMNConnectorAlgorithm.correct', "BKWSevenThreshold.q", 'CGMNConnectorAlgorithm.numbered'),
        ('cgmn_connector_budgets_CGMNConnectorAlgorithm_cost', 'CGMNConnectorAlgorithm.cost', "BKWSevenThreshold.q", 'BKWPaletteCost.linear_input'),
        ('bkw_six_core_profile_BKWCoreListProfile_padded_supply', 'BKWCoreListProfile.padded_supply', "BKWSevenThreshold.q", 'BKWCoreListProfile.padded'),
        ('bkw_six_core_profile_BKWCoreListProfile_scan_pad', 'BKWCoreListProfile.scan_pad', "BKWSevenThreshold.q", 'BKWCoreFill.scan'),
        ('bkw_six_core_profile_BKWCoreListProfile_scan_edges', 'BKWCoreListProfile.scan_edges', "BKWSevenThreshold.q", 'BKWCoreFill.scan_correct'),
        ('bkw_six_core_profile_BKWCoreListProfile_vertex_room', 'BKWCoreListProfile.vertex_room', "BKWSevenThreshold.q", 'BKWCoreListProfile.survivingRows'),
        ('bkw_six_core_profile_BKWCoreListProfile_add_leaf', 'BKWCoreListProfile.add_leaf', "BKWSevenThreshold.q", 'BKWCoreListProfile.scan_edges'),
        ('bkw_six_core_profile_BKWCoreListProfile_restore', 'BKWCoreListProfile.restore', "BKWSevenThreshold.q", 'BKWCoreListProfile.add_leaf'),
        ('bkw_six_core_profile_BKWCoreListProfile_solve_correct', 'BKWCoreListProfile.solve_correct', "BKWSevenThreshold.q", 'BKWCoreListProfile.restore'),
        ('bkw_six_core_profile_BKWCoreFringeBudget_bundle_bound', 'BKWCoreFringeBudget.bundle_bound', "BKWSevenThreshold.q", 'BKWCoreFringeBudget.row_mem'),
        ('bkw_six_core_profile_BKWCoreFringeBudget_simple_bundle', 'BKWCoreFringeBudget.simple_bundle', "BKWSevenThreshold.q", 'BKWCoreFringeBudget.bundle'),
        ('bkw_six_core_profile_BKWCoreFringeBudget_enough', 'BKWCoreFringeBudget.enough', "BKWSevenThreshold.q", 'BKWCoreFringeBudget.bundle_bound'),
        ('bkw_six_core_profile_BKWCoreFringeBudget_simple_room', 'BKWCoreFringeBudget.simple_room', "BKWSevenThreshold.q", 'BKWCoreFringeBudget.enough'),
        ('bkw_six_core_profile_BKWSixSubgraphs_layout_profile', 'BKWSixSubgraphs.layout_profile', "BKWSevenThreshold.q", 'BKWSixSubgraphs.widen'),
        ('bkw_six_core_profile_BKWSixSubgraphs_layout_uniform', 'BKWSixSubgraphs.layout_uniform', "BKWSevenThreshold.q", 'BKWSixSubgraphs.layout_profile'),
        ('bkw_six_core_profile_BKWSixSubgraphs_components_profile', 'BKWSixSubgraphs.components_profile', "BKWSevenThreshold.q", 'BKWSixSubgraphs.layout_profile'),
        ('bkw_six_core_profile_BKWSixSubgraphs_components_uniform', 'BKWSixSubgraphs.components_uniform', "BKWSevenThreshold.q", 'BKWSixSubgraphs.components_profile'),
        ('bkw_six_core_profile_BKWSixCoreSubgraphs_core_profile', 'BKWSixCoreSubgraphs.core_profile', "BKWSevenThreshold.q", 'BKWSixSubgraphs.components_profile'),
        ('bkw_six_core_profile_BKWSixCoreSubgraphs_core_parallel', 'BKWSixCoreSubgraphs.core_parallel', "BKWSevenThreshold.q", 'BKWSixCoreSubgraphs.core_profile'),
        ('bkw_six_core_profile_BKWSixCoreSubgraphs_induced_simple', 'BKWSixCoreSubgraphs.induced_simple', "BKWSevenThreshold.q", 'BKWCoreInduced.first_end'),
        ('bkw_six_core_profile_BKWSixCoreSubgraphs_core_simple', 'BKWSixCoreSubgraphs.core_simple', "BKWSevenThreshold.q", 'BKWSixCoreSubgraphs.core_profile'),
        ('bkw_six_core_profile_BKWSixCoreSubgraphs_core_uniform', 'BKWSixCoreSubgraphs.core_uniform', "BKWSevenThreshold.q", 'BKWSixSubgraphs.components_uniform'),
        ('bkw_six_core_profile_BKWSixTransferEdges_sample_coloring', 'BKWSixTransferEdges.sample_coloring', "BKWSevenThreshold.q", 'BKWSixCoreSubgraphs.core_profile'),
        ('bkw_prime_crown_excess_BKWCrownOrbit_fixed_weight', 'BKWCrownOrbit.fixed_weight', "BKWSevenThreshold.q", 'BKWCrownOrbit.fixedFiber'),
        ('bkw_prime_crown_excess_BKWCrownCharacter_character_unit', 'BKWCrownCharacter.character_unit', "BKWSevenThreshold.q", 'BKWCrownCharacter.multiplier'),
        ('bkw_prime_crown_excess_BKWCrownCharacter_quadratic', 'BKWCrownCharacter.quadratic', "BKWSevenThreshold.q", 'BKWCrownCharacter.character_unit'),
        ('bkw_prime_crown_excess_BKWCrownCharacter_mobius_sum', 'BKWCrownCharacter.mobius_sum', "BKWSevenThreshold.q", "Finset.sum_bij'"),
        ('bkw_prime_crown_excess_BKWCrownCharacter_sign_sum_eq', 'BKWCrownCharacter.sign_sum_eq', "BKWSevenThreshold.q", 'BKWCrownCharacter.mobius_sum'),
        ('bkw_prime_crown_excess_BKWCrownCharacter_residue_ne_zero', 'BKWCrownCharacter.residue_ne_zero', "BKWSevenThreshold.q", 'BKWCrownCharacter.sign_sum_eq'),
        ('bkw_prime_crown_excess_BKWCrownFunction_linear_fixed', 'BKWCrownFunction.linear_fixed', "BKWSevenThreshold.q", 'BKWCrownFunction.linear'),
        ('bkw_prime_crown_excess_BKWCrownFunction_additive', 'BKWCrownFunction.additive', "BKWSevenThreshold.q", 'BKWCrownFunction.shift'),
        ('bkw_prime_crown_excess_BKWCrownFunction_fixed_form', 'BKWCrownFunction.fixed_form', "BKWSevenThreshold.q", 'BKWCrownFunction.additive'),
        ('bkw_prime_crown_excess_BKWCrownFixed_shift_sign', 'BKWCrownFixed.shift_sign', "BKWSevenThreshold.q", 'BKWCrownFixed.translate_sign'),
        ('bkw_prime_crown_excess_BKWCrownFixed_even_translation', 'BKWCrownFixed.even_translation', "BKWSevenThreshold.q", 'BKWCrownFixed.translate_sign'),
        ('bkw_prime_crown_excess_BKWCrownFixed_linear_sign', 'BKWCrownFixed.linear_sign', "BKWSevenThreshold.q", 'BKWCrownCharacter.character_unit'),
        ('bkw_prime_crown_excess_BKWCrownFixed_complete_sum', 'BKWCrownFixed.complete_sum', "BKWSevenThreshold.q", 'BKWCrownFunction.classification'),
        ('bkw_prime_crown_excess_BKWCrownFixed_complete_nonzero', 'BKWCrownFixed.complete_nonzero', "BKWSevenThreshold.q", 'BKWCrownFixed.complete_sum'),
        ('bkw_prime_crown_excess_BKWCrownDiagonal_formula', 'BKWCrownDiagonal.formula', "BKWSevenThreshold.q", 'BKWCrownDiagonal.move'),
        ('bkw_prime_crown_excess_BKWCrownDiagonal_extend_fixed', 'BKWCrownDiagonal.extend_fixed', "BKWSevenThreshold.q", 'BKWCrownDiagonal.extend'),
        ('bkw_prime_crown_excess_BKWCrownExcess_invariant', 'BKWCrownExcess.invariant', "BKWSevenThreshold.q", 'BKWCrownExcess.conjugate'),
        ('bkw_prime_crown_excess_BKWCrownExcess_extend_weight', 'BKWCrownExcess.extend_weight', "BKWSevenThreshold.q", 'BKWCrownExcess.conjugate'),
        ('bkw_prime_crown_excess_BKWCrownExcess_excess_mod', 'BKWCrownExcess.excess_mod', "BKWSevenThreshold.q", 'BKWCrownDiagonal.extract'),
        ('bkw_prime_crown_excess_BKWCrownExcess_excess_ne_zero', 'BKWCrownExcess.excess_ne_zero', "BKWSevenThreshold.q", 'BKWCrownExcess.excess_mod'),
        ('bkw_prime_crown_excess_BKWCrownTransport_transport_sign', 'BKWCrownTransport.transport_sign', "BKWSevenThreshold.q", 'BKWCrownTransport.transport'),
        ('bkw_prime_crown_excess_BKWCrownTransport_signed_count', 'BKWCrownTransport.signed_count', "BKWSevenThreshold.q", 'BKWCrownExcess.excess_ne_zero'),
        ('bkw_four_shore_degree_four_BKWTenFourResidual_separated', 'BKWTenFourResidual.separated', "BKWSevenThreshold.q", 'BKWTenFourResidual.triples'),
        ('bkw_four_shore_degree_four_BKWTenFourResidual_free_bound', 'BKWTenFourResidual.free_bound', "BKWSevenThreshold.q", 'BKWTenFourResidual.free'),
        ('bkw_four_shore_degree_four_BKWTenFourResidual_two_free', 'BKWTenFourResidual.two_free', "BKWSevenThreshold.q", 'ACKTransversals.small_sharp'),
        ('bkw_four_shore_degree_four_BKWTenFourResidual_one_free', 'BKWTenFourResidual.one_free', "BKWSevenThreshold.q", 'BKWTenFourResidual.free'),
        ('bkw_four_shore_degree_four_BKWTenFourResidual_weighted', 'BKWTenFourResidual.weighted', "BKWSevenThreshold.q", 'BKWTenFourResidual.separated'),
        ('bkw_four_shore_degree_four_BKWTenFourPairs_rigid', 'BKWTenFourPairs.rigid', "BKWSevenThreshold.q", 'BKWTenFourPairs.splitLists'),
        ('bkw_four_shore_degree_four_BKWTenFourForce_avoid_color', 'BKWTenFourForce.avoid_color', "BKWSevenThreshold.q", 'BKWShorePrecolor.local_edges'),
        ('bkw_four_shore_degree_four_BKWTenFourForce_prescribe', 'BKWTenFourForce.prescribe', "BKWSevenThreshold.q", 'BKWTenFourForce.avoid_color'),
        ('bkw_four_shore_degree_four_BKWTenFourForce_tight', 'BKWTenFourForce.tight', "BKWSevenThreshold.q", 'BKWTenFourForce.prescribe'),
        ('bkw_four_shore_degree_four_BKWTenFourPartition_vertices', 'BKWTenFourPartition.vertices', "BKWSevenThreshold.q", 'BKWTwoHighShore.unused'),
        ('bkw_four_shore_degree_four_BKWTenFourPartition_finish', 'BKWTenFourPartition.finish', "BKWSevenThreshold.q", 'BKWTenFourPartition.vertices'),
        ('bkw_four_shore_degree_four_BKWTenFourOne_pad', 'BKWTenFourOne.pad', "BKWSevenThreshold.q", 'BKWTenFourResidual.weighted'),
        ('bkw_four_shore_degree_four_BKWTenFourOne_one', 'BKWTenFourOne.one', "BKWSevenThreshold.q", 'BKWTenFourOne.pad'),
        ('bkw_four_shore_degree_four_BKWTenFourTwo_obstruction', 'BKWTenFourTwo.obstruction', "BKWSevenThreshold.q", 'BKWTenFourPairs.rigid'),
        ('bkw_four_shore_degree_four_BKWTenFourTwo_two', 'BKWTenFourTwo.two', "BKWSevenThreshold.q", 'BKWTenFourTwo.obstruction'),
        ('bkw_four_shore_degree_four_BKWTenFourColumns_excess', 'BKWTenFourColumns.excess', "BKWSevenThreshold.q", 'BKWCubicShores.shore_degree_sum'),
        ('bkw_four_shore_degree_four_BKWTenFourColumns_no_full', 'BKWTenFourColumns.no_full', "BKWSevenThreshold.q", 'ACKFourPairThreshold.positive'),
        ('bkw_four_shore_degree_four_BKWTenFourColumns_minimum', 'BKWTenFourColumns.minimum', "BKWSevenThreshold.q", 'BKWTenFourColumns.excess'),
        ('bkw_four_shore_degree_four_BKWTenFourShore_narrow', 'BKWTenFourShore.narrow', "BKWSevenThreshold.q", 'BKWTenFourColumns.minimum'),
        ('bkw_four_shore_degree_four_BKWTenFourShore_degree_four', 'BKWTenFourShore.degree_four', "BKWSevenThreshold.q", 'BKWTenFourShore.narrow'),
        ('bkw_four_shore_degree_four_BKWTenFourExamples_lists0', 'BKWTenFourExamples.lists0', "BKWSevenThreshold.q", 'BKWTenFourExamples.board0'),
        ('bkw_four_shore_degree_four_BKWTenFourExamples_lists1', 'BKWTenFourExamples.lists1', "BKWSevenThreshold.q", 'BKWTenFourExamples.board1'),
        ('bkw_four_shore_degree_four_BKWTenFourExamples_lists2', 'BKWTenFourExamples.lists2', "BKWSevenThreshold.q", 'BKWTenFourExamples.board2'),
        ('bkw_ten_five_reduction_BKWTenFourMaximal_blocked', 'BKWTenFourMaximal.blocked', "BKWSevenThreshold.q", 'BKWTenFourMaximal.add_cell'),
        ('bkw_ten_five_reduction_BKWTenFourMaximal_five_by_five', 'BKWTenFourMaximal.five_by_five', "BKWSevenThreshold.q", 'BKWTenFourMaximal.blocked'),
        ('bkw_ten_five_reduction_BKWTenFourBoardGraph_data_bounded', 'BKWTenFourBoardGraph.data_bounded', "BKWSevenThreshold.q", 'BKWCubicTenTransfer.number_filter'),
        ('bkw_ten_five_reduction_BKWTenFourBoardGraph_inclusion', 'BKWTenFourBoardGraph.inclusion', "BKWSevenThreshold.q", 'BKWCubicTenTransfer.joined'),
        ('bkw_ten_five_reduction_BKWTenFivePeel_base', 'BKWTenFivePeel.base', "BKWSevenThreshold.q", 'BKWMixedNine.nine'),
        ('bkw_ten_five_reduction_BKWTenFivePeel_peel', 'BKWTenFivePeel.peel', "BKWSevenThreshold.q", 'BKWTenFivePeel.base'),
        ('bkw_ten_five_reduction_BKWTenFiveHosts_lists0', 'BKWTenFiveHosts.lists0', "BKWSevenThreshold.q", 'BKWTenFivePeel.peel'),
        ('bkw_ten_five_reduction_BKWTenFiveHosts_lists1', 'BKWTenFiveHosts.lists1', "BKWSevenThreshold.q", 'BKWTenFivePeel.peel'),
        ('bkw_ten_five_reduction_BKWTenFiveHosts_lists2', 'BKWTenFiveHosts.lists2', "BKWSevenThreshold.q", 'BKWTenFivePeel.peel'),
        ('bkw_ten_five_reduction_BKWTenFiveHosts_lists3', 'BKWTenFiveHosts.lists3', "BKWSevenThreshold.q", 'BKWTenFivePeel.peel'),
        ('bkw_ten_five_reduction_BKWTenFiveFrame_fork', 'BKWTenFiveFrame.fork', "BKWSevenThreshold.q", 'BKWTenFourMaximal.five_by_five'),
        ('bkw_ten_five_reduction_BKWTenFiveShape_corner', 'BKWTenFiveShape.corner', "BKWSevenThreshold.q", 'BKWTenFourMaximal.five_by_five'),
        ('bkw_ten_five_reduction_BKWTenFiveShape_marked', 'BKWTenFiveShape.marked', "BKWSevenThreshold.q", 'BKWTenFiveShape.corner'),
        ('bkw_ten_five_reduction_BKWTenFiveShape_shapes', 'BKWTenFiveShape.shapes', "BKWSevenThreshold.q", 'BKWTenFiveShape.marked'),
        ('bkw_ten_five_reduction_BKWTenFiveTransfer_crown', 'BKWTenFiveTransfer.crown', "BKWSevenThreshold.q", 'BKWCrown.lists'),
        ('bkw_ten_five_reduction_BKWTenFiveTransfer_maximal_case', 'BKWTenFiveTransfer.maximal_case', "BKWSevenThreshold.q", 'BKWTenFiveTransfer.crown'),
        ('bkw_ten_five_reduction_BKWTenFiveReduction_square', 'BKWTenFiveReduction.square', "BKWSevenThreshold.q", 'BKWTenFourMaximal.extend'),
        ('bkw_ten_five_reduction_BKWTenFiveReduction_necessary', 'BKWTenFiveReduction.necessary', "BKWSevenThreshold.q", 'BKWTenFiveReduction.square'),
        ('bkw_ten_five_reduction_BKWTenFiveReduction_dense', 'BKWTenFiveReduction.dense', "BKWSevenThreshold.q", 'BKWTenFiveReduction.necessary'),
        ('bkw_ten_five_reduction_BKWTenFiveReduction_equivalence', 'BKWTenFiveReduction.equivalence', "BKWSevenThreshold.q", 'BKWTenFiveReduction.necessary'),
        ('bkw_ten_five_reduction_BKWTenFiveAlgorithm_outside', 'BKWTenFiveAlgorithm.outside', "BKWSevenThreshold.q", 'BKWTenFiveReduction.necessary'),
        ('bkw_ten_five_reduction_BKWTenFiveAlgorithm_solve_correct', 'BKWTenFiveAlgorithm.solve_correct', "BKWSevenThreshold.q", 'BKWTenFiveAlgorithm.outside'),
        ('bkw_ten_five_reduction_BKWTenFiveAlgorithm_time', 'BKWTenFiveAlgorithm.time', "BKWSevenThreshold.q", 'BKWTenHighAlgorithm.time'),
        ('bkw_four_width_BKWWidthPacking_bound', 'BKWWidthPacking.bound', "BKWSevenThreshold.q", 'BKWWidthPacking.free'),
        ('bkw_four_width_BKWWidthPacking_packed', 'BKWWidthPacking.packed', "BKWSevenThreshold.q", 'BKWWidthPacking.bound'),
        ('bkw_four_width_BKWWidthDeficit_reduce', 'BKWWidthDeficit.reduce', "BKWSevenThreshold.q", 'HMTPartitionLayers.hits'),
        ('bkw_four_width_BKWWidthDeficit_sufficient', 'BKWWidthDeficit.sufficient', "BKWSevenThreshold.q", 'BKWWidthDeficit.reduce'),
        ('bkw_four_width_BKWWidthThreshold_volume', 'BKWWidthThreshold.volume', "BKWSevenThreshold.q", 'BKWCubicShores.shore_degree_sum'),
        ('bkw_four_width_BKWWidthThreshold_local_lists', 'BKWWidthThreshold.local_lists', "BKWSevenThreshold.q", 'BKWHardShore.local_edges_first'),
        ('bkw_four_width_BKWWidthThreshold_threshold', 'BKWWidthThreshold.threshold', "BKWSevenThreshold.q", 'BKWWidthThreshold.volume'),
        ('bkw_four_width_BKWWidthThreshold_boundary', 'BKWWidthThreshold.boundary', "BKWSevenThreshold.q", 'BKWWidthThreshold.threshold'),
        ('bkw_four_width_BKWWidthLarge_critical', 'BKWWidthLarge.critical', "BKWSevenThreshold.q", 'BKWWidthThreshold.threshold'),
        ('bkw_four_width_BKWWidthLarge_directed', 'BKWWidthLarge.directed', "BKWSevenThreshold.q", 'BKWWidthThreshold.boundary'),
        ('bkw_four_width_BKWWidthLarge_either', 'BKWWidthLarge.either', "BKWSevenThreshold.q", 'BKWWidthLarge.directed'),
        ('bkw_four_width_BKWWidthLarge_order_bound', 'BKWWidthLarge.order_bound', "BKWSevenThreshold.q", 'BKWWidthLarge.either'),
        ('bkw_four_width_BKWWidthFour_core_order', 'BKWWidthFour.core_order', "BKWSevenThreshold.q", 'BKWCubicSmallOrder.core_minimum'),
        ('bkw_four_width_BKWWidthFour_cubic', 'BKWWidthFour.cubic', "BKWSevenThreshold.q", 'BKWWidthFour.core_order'),
        ('bkw_four_width_BKWWidthFour_mixed', 'BKWWidthFour.mixed', "BKWSevenThreshold.q", 'BKWWidthFour.cubic'),
        ('bkw_four_width_BKWWidthFour_four', 'BKWWidthFour.four', "BKWSevenThreshold.q", 'BKWWidthFour.mixed'),
        ('bkw_four_width_BKWWidthOrder_direct', 'BKWWidthOrder.direct', "BKWSevenThreshold.q", 'BKWWidthThreshold.threshold'),
        ('bkw_four_width_BKWWidthOrder_either', 'BKWWidthOrder.either', "BKWSevenThreshold.q", 'BKWWidthOrder.direct'),
        ('bkw_four_width_BKWWidthOrder_order_bound', 'BKWWidthOrder.order_bound', "BKWSevenThreshold.q", 'BKWWidthOrder.either'),
        ('bkw_four_width_BKWWidthOrder_twenty', 'BKWWidthOrder.twenty', "BKWSevenThreshold.q", 'BKWWidthOrder.order_bound'),
        ('ack_binary_deficit_ACKBinarySplit_forced', 'ACKBinarySplit.forced', "BKWSevenThreshold.q", 'ACKTransversals.disjoint_rows'),
        ('ack_binary_deficit_ACKBinarySplit_other', 'ACKBinarySplit.other', "BKWSevenThreshold.q", 'BKWWidthPacking.packed'),
        ('ack_binary_deficit_ACKBinaryPositive_joined', 'ACKBinaryPositive.joined', "BKWSevenThreshold.q", 'ACKBinarySplit.forced'),
        ('ack_binary_deficit_ACKBinaryPositive_positive', 'ACKBinaryPositive.positive', "BKWSevenThreshold.q", 'ACKBinaryPositive.joined'),
        ('ack_binary_deficit_ACKBinaryExact_triangle_bad', 'ACKBinaryExact.triangle_bad', "BKWSevenThreshold.q", 'ACKBinaryExact.triangle'),
        ('ack_binary_deficit_ACKBinaryExact_obstruction', 'ACKBinaryExact.obstruction', "BKWSevenThreshold.q", 'ACKBinaryExact.shrink'),
        ('ack_binary_deficit_ACKBinaryExact_exact_threshold', 'ACKBinaryExact.exact_threshold', "BKWSevenThreshold.q", 'ACKBinaryPositive.positive'),
        ('ack_binary_deficit_ACKBinaryExact_five_rows', 'ACKBinaryExact.five_rows', "BKWSevenThreshold.q", 'ACKBinaryExact.exact_threshold'),
        ('ack_binary_deficit_ACKBinaryDeficit_sufficient', 'ACKBinaryDeficit.sufficient', "BKWSevenThreshold.q", 'ACKBinaryPositive.positive'),
        ('ack_binary_deficit_ACKBinaryDeficit_directed', 'ACKBinaryDeficit.directed', "BKWSevenThreshold.q", 'ACKBinaryDeficit.sufficient'),
        ('ack_binary_deficit_ACKBinaryDeficit_seven', 'ACKBinaryDeficit.seven', "BKWSevenThreshold.q", 'ACKBinaryDeficit.directed'),
        ('ack_binary_deficit_ACKBinaryDeficit_seventeen', 'ACKBinaryDeficit.seventeen', "BKWSevenThreshold.q", 'ACKBinaryDeficit.seven'),
        ('bkw_host_four_BKWHostSixGrid_coefficient', 'BKWHostSixGrid.coefficient', "BKWSevenThreshold.q", 'BKWHostSixGrid.moments'),
        ('bkw_host_four_BKWHostSixGrid_signed_sum', 'BKWHostSixGrid.signed_sum', "BKWSevenThreshold.q", 'BKWHostSixGrid.coefficient'),
        ('bkw_host_four_BKWHostSixLight_assemble', 'BKWHostSixLight.assemble', "BKWSevenThreshold.q", 'BKWHostSixLight.cut'),
        ('bkw_host_four_BKWHostSixLightBridge_scan_eq', 'BKWHostSixLightBridge.scan_eq', "BKWSevenThreshold.q", 'BKWHostSixLightBridge.weight_eq'),
        ('bkw_host_four_BKWHostFourBlocks_numerical', 'BKWHostFourBlocks.numerical', "BKWSevenThreshold.q", 'BKWHostSixLight.assemble'),
        ('bkw_host_four_BKWHostFour_scan_value', 'BKWHostFour.scan_value', "BKWSevenThreshold.q", 'BKWHostFourBlocks.numerical'),
        ('bkw_host_four_BKWHostFour_coefficient_value', 'BKWHostFour.coefficient_value', "BKWSevenThreshold.q", 'BKWHostSixGrid.signed_sum'),
        ('bkw_host_four_BKWHostFour_lists4', 'BKWHostFour.lists4', "BKWSevenThreshold.q", 'BKWTenFiveHosts.host4'),
        ('bkw_ten_final_BKWTenFinal_mixed', 'BKWTenFinal.mixed', "BKWSevenThreshold.q", 'BKWTenFiveReduction.equivalence'),
        ('bkw_ten_final_BKWTenFinal_solve_correct', 'BKWTenFinal.solve_correct', "BKWSevenThreshold.q", 'BKWTenFinal.mixed'),
        ('bkw_ten_final_BKWTenFinal_time', 'BKWTenFinal.time', "BKWSevenThreshold.q", 'BKWTenHighAlgorithm.time'),
        ('bkw_ten_final_BKWTenFinalCore_local_case', 'BKWTenFinalCore.local_case', "BKWSevenThreshold.q", 'BKWTenFinal.mixed'),
        ('bkw_ten_final_BKWTenFinalCore_core_components', 'BKWTenFinalCore.core_components', "BKWSevenThreshold.q", 'BKWTenFinalCore.local_case'),
        ('bkw_ten_final_BKWTenFinalCore_small_components', 'BKWTenFinalCore.small_components', "BKWSevenThreshold.q", 'BKWTenFinalCore.core_components'),
        ('bkw_ten_final_BKWTenFinalCore_necessary', 'BKWTenFinalCore.necessary', "BKWSevenThreshold.q", 'BKWTenFinalCore.core_components'),
        ("search_completeness", "AlonSearch.search_of_top_coefficient", "AlonSearch.mem_gridPoints",
         "MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero"),
    ]:
        modified = final.replace(f"(`{old}, #[", f"(`{weaker}, #[", 1)
        # The positive run traverses every root. Each rejection needs only its mutated row.
        modified = modified.replace("for (name, required) in routes do",
                                    f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        helper = missing[1:] if missing.startswith("@") else (missing if missing.startswith(("MonomialOrder.", "MvPolynomial.", "WellFounded.", "Finset.")) else "MathPapers.Combinatorics." + missing)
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
    for root, weak, wrong in (('HMTTheoremTwo.theorem_2', 'HMTTheoremTwo.audit_wrong_upper', 'BKWSectionSeven.theorem_C'), ('HMTTheoremTwo.least_budget', 'HMTTheoremTwo.audit_wrong_square', 'BKWThreeThree.five_four')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('hmt_three_choosability_' + weak.split(".")[-1], wrapper, 'hmt_three_choosability uses a different colouring route:'))
    for root, weak, wrong in (('HMTTheoremThree.theorem_3', 'HMTTheoremThree.audit_weak', 'BKWSquareBadLists.explicit_bad'), ('HMTSquareWitness.four_surplus', 'HMTSquareWitness.audit_old_square', 'BKWSquareBadLists.padded_failure')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('hmt_recurrence_' + weak.split(".")[-1], wrapper, 'hmt_recurrence uses a different colouring route:'))
    for root, weak, wrong in (('ACKProductLists.sharp', 'ACKProductLists.audit_thirteen', 'HMTTheoremTwo.theorem_2'), ('BKWFourSubgraphs.eight_vertices', 'BKWFourSubgraphs.audit_rectangle', 'CGMNLemmaEight.conjecture_C_rectangular')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('ack_asymmetric_threshold_' + weak.split(".")[-1], wrapper, 'ack_asymmetric_threshold uses a different colouring route:'))
    for root, weak, wrong in (('HMTPropertyB.m_three', 'HMTPropertyB.audit_total', 'BKWThreeThree.five_four'), ('HMTSquareBudgets.four_exact', 'HMTSquareBudgets.audit_four', 'BKWFourFour.conjecture_C_four_four')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('hmt_fixed_palette_' + weak.split(".")[-1], wrapper, 'hmt_fixed_palette uses a different colouring route:'))
    for root, weak, wrong in (('BKWCubicEight.eight', 'BKWCubicEight.audit_uniform', 'BKWSectionSeven.theorem_C'), ('BKWCubicTwins.classify', 'BKWCubicTwins.audit_unrelated', 'BKWSquareBadLists.padded_failure'), ('BKWCubicAlgorithm.time', 'BKWCubicAlgorithm.audit_other_bound', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_eight_vertices_' + weak.split(".")[-1], wrapper, 'bkw_eight_vertices uses a different colouring route:'))
    for root, weak, wrong in (('BKWIntegerFoldedValue.exact_coefficient', 'BKWIntegerFoldedValue.audit_three', 'BKWThreeThreeCertificate.key_coefficient'), ('BKWIntegerFoldedModuli.same_order', 'BKWIntegerFoldedModuli.audit_conjecture', 'BKWSectionSevenQuestions.conjecture_C')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        expected = "BKW route uses a section 7 conjecture:" if wrong == "BKWSectionSevenQuestions.conjecture_C" else 'bkw_integer_folded_coefficient uses a different colouring route:'
        cases.append(('bkw_integer_folded_coefficient_' + weak.split(".")[-1], wrapper, expected))
    for root, weak, wrong in (('BKWPrimeSearch.uniform_correct', 'BKWPrimeSearch.audit_small', 'BKWCubicAlgorithm.solve_correct'), ('BKWPrimeComponents.prime_degree', 'BKWPrimeComponents.audit_rectangle', 'CGMNLemmaEight.conjecture_C_rectangular')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_prime_solver_' + weak.split(".")[-1], wrapper, 'bkw_prime_solver uses a different colouring route:'))
    for root, weak, wrong in (('BKWNamedLists.matching', 'BKWNamedLists.audit_small', 'BKWCubicAlgorithm.solve_correct'), ('CGMNRectangleSearch.rectangle', 'CGMNRectangleSearch.audit_uniform', 'CGMNLemmaEight.conjecture_C_rectangular')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_named_lists_' + weak.split(".")[-1], wrapper, 'bkw_named_lists uses a different colouring route:'))
    for root, weak, wrong in (('BKWMixedNine.nine', 'BKWMixedNine.audit_uniform', 'BKWSectionSeven.theorem_C'), ('BKWFourFiveHosts.lists', 'BKWFourFiveHosts.audit_unrelated', 'BKWSquareBadLists.padded_failure'), ('BKWMixedNineAlgorithm.time', 'BKWMixedNineAlgorithm.audit_other_bound', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_nine_vertices_' + weak.split(".")[-1], wrapper, 'bkw_nine_vertices uses a different colouring route:'))
    for root, weak, wrong in (('CGMNShortRows.short_per_row', 'CGMNShortRows.audit_uniform', 'CGMNLemmaEight.conjecture_C_rectangular'), ('CGMNRecognizedRectangle.recognized', 'CGMNRecognizedRectangle.audit_square', 'BKWPrimeSquare.conjecture_C_prime_square')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('cgmn_short_rectangle_lists_' + weak.split(".")[-1], wrapper, 'cgmn_short_rectangle_lists uses a different colouring route:'))
    for root, weak, wrong in (('BKWCubicTenBounds.mixed', 'BKWCubicTenBounds.audit_other', 'BKWSectionSeven.theorem_C'), ('BKWCubicTenOrdinary.four_impossible', 'BKWCubicTenOrdinary.audit_square', 'BKWSquareBadLists.padded_failure'), ('BKWCubicTenAlgorithms.time', 'BKWCubicTenAlgorithms.audit_unrelated', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_ten_cubic_hosts_' + weak.split(".")[-1], wrapper, 'bkw_ten_cubic_hosts uses a different colouring route:'))
    for root, weak, wrong in (('CGMNPartialComplete.partial_square', 'CGMNPartialComplete.audit_rectangle', 'CGMNLemmaEight.conjecture_C_rectangular'), ('CGMNPartialTransfer.support_exact', 'CGMNPartialTransfer.audit_square', 'BKWPrimeSquare.conjecture_C_prime_square')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('cgmn_partial_upper_' + weak.split(".")[-1], wrapper, 'cgmn_partial_upper uses a different colouring route:'))
    for root, weak, wrong in (('BKWComponentBound.nine', 'BKWComponentBound.audit_d', 'BKWSectionSeven.theorem_D'), ('BKWComponentCoreClock.colored', 'BKWComponentCoreClock.audit_palette', 'CGMNPartialColorSearch.on_replacement')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_component_solver_' + weak.split(".")[-1], wrapper, 'bkw_component_solver uses a different colouring route:'))
    for root, weak, wrong in (('BKWCubicTen.mixed', 'BKWCubicTen.audit_other', 'BKWSectionSeven.theorem_C'), ('BKWCubicTenBoardCover.cover', 'BKWCubicTenBoardCover.audit_square', 'BKWSquareBadLists.padded_failure'), ('BKWCubicTen.time', 'BKWCubicTen.audit_unrelated', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_ten_subcubic_' + weak.split(".")[-1], wrapper, 'bkw_ten_subcubic uses a different colouring route:'))
    for root, weak, wrong in (('BKWTenHighOrder.high', 'BKWTenHighOrder.audit_other', 'BKWSectionSeven.theorem_C'), ('ACKFourPairThreshold.positive', 'ACKFourPairThreshold.audit_alt', 'BKWSquareBadLists.padded_failure'), ('BKWFourShoreFive.mixed', 'BKWFourShoreFive.audit_unrelated', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_ten_high_degree_' + weak.split(".")[-1], wrapper, 'bkw_ten_high_degree uses a different colouring route:'))
    for root, weak, wrong in (('CGMNDensityColoring.few_short', 'CGMNDensityColoring.audit_old_rectangle', 'CGMNLemmaEight.conjecture_C_rectangular'), ('CGMNDensityBoundary.separated_iff', 'CGMNDensityBoundary.audit_prime', 'BKWPrimeSquare.conjecture_C_prime_square')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('cgmn_short_density_' + weak.split(".")[-1], wrapper, 'cgmn_short_density uses a different colouring route:'))
    for root, weak, wrong in (('CGMNConnectorBudget.oriented', 'CGMNConnectorBudget.audit_old_rectangle', 'CGMNLemmaEight.conjecture_C_rectangular'), ('CGMNConnectorMass.large_connectors', 'CGMNConnectorMass.audit_prime', 'BKWPrimeSquare.conjecture_C_prime_square')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('cgmn_connector_budgets_' + weak.split(".")[-1], wrapper, 'cgmn_connector_budgets uses a different colouring route:'))
    for root, weak, wrong in (('BKWSixSubgraphs.components_uniform', 'BKWSixSubgraphs.audit_rectangle', 'CGMNLemmaEight.conjecture_C_rectangular'), ('BKWSixCoreSubgraphs.core_profile', 'BKWSixCoreSubgraphs.audit_bipartite', 'BKWSectionSeven.theorem_C')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_six_core_profile_' + weak.split(".")[-1], wrapper, 'bkw_six_core_profile uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_five_BKWCrownCatalogue_encode_mem', '(`BKWCrownCatalogue.encode_mem, #[localName `BKWCrownCatalogue.search_contains, localName `BKWCrownCatalogue.rows_apart, localName `BKWCrownCatalogue.mem_catalogue])', '(`BKWCrownCatalogue.rows_apart, #[localName `BKWCrownCatalogue.search_contains])', 'BKWCrownCatalogue.rows_apart', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCatalogue.rows_apart, MathPapers.Combinatorics.BKWCrownCatalogue.search_contains'), ('bkw_crown_five_BKWCrownLatinExhaustion_exhaustive', '(`BKWCrownLatinExhaustion.exhaustive, #[localName `BKWCrownLatinData.table_eq, localName `BKWCrownLatinBranch0.branch_0, localName `BKWCrownLatinBranch0.branch_1, localName `BKWCrownLatinBranch0.branch_2, localName `BKWCrownLatinBranch0.branch_3, localName `BKWCrownLatinBranch1.branch_4, localName `BKWCrownLatinBranch1.branch_5, localName `BKWCrownLatinBranch1.branch_6, localName `BKWCrownLatinBranch1.branch_7, localName `BKWCrownLatinBranch2.branch_8, localName `BKWCrownLatinBranch2.branch_9, localName `BKWCrownLatinBranch2.branch_10, localName `BKWCrownLatinBranch2.branch_11, localName `BKWCrownLatinBranch3.branch_12, localName `BKWCrownLatinBranch3.branch_13, localName `BKWCrownLatinBranch3.branch_14, localName `BKWCrownLatinBranch3.branch_15, localName `BKWCrownLatinBranch4.branch_16, localName `BKWCrownLatinBranch4.branch_17, localName `BKWCrownLatinBranch4.branch_18, localName `BKWCrownLatinBranch4.branch_19, localName `BKWCrownLatinBranch5.branch_20, localName `BKWCrownLatinBranch5.branch_21, localName `BKWCrownLatinBranch5.branch_22, localName `BKWCrownLatinBranch5.branch_23])', '(`BKWCrownLatinBranch0.branch_0, #[localName `BKWCrownLatinData.table_eq])', 'BKWCrownLatinBranch0.branch_0', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownLatinBranch0.branch_0, MathPapers.Combinatorics.BKWCrownLatinData.table_eq'), ('bkw_crown_five_BKWCrownLatinSign_score_sum', '(`BKWCrownLatinSign.score_sum, #[localName `BKWCrownLatinSign.score_encode, localName `BKWCrownLatinSign.sum_over_grid, localName `BKWCrownCatalogue.encode_mem])', '(`BKWCrownLatinSign.score_encode, #[localName `BKWCrownLatinSign.sum_over_grid])', 'BKWCrownLatinSign.score_encode', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownLatinSign.score_encode, MathPapers.Combinatorics.BKWCrownLatinSign.sum_over_grid'), ('bkw_crown_five_BKWCrownLatinValue_positive_card', '(`BKWCrownLatinValue.positive_card, #[localName `BKWCrownLatinSign.count_sign, localName `BKWCrownLatinExhaustion.exhaustive, localName `BKWCrownLatinValue.positive_table])', '(`BKWCrownLatinValue.positive_table, #[localName `BKWCrownLatinSign.count_sign])', 'BKWCrownLatinValue.positive_table', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownLatinValue.positive_table, MathPapers.Combinatorics.BKWCrownLatinSign.count_sign'), ('bkw_crown_five_BKWCrownLatinValue_negative_card', '(`BKWCrownLatinValue.negative_card, #[localName `BKWCrownLatinSign.count_sign, localName `BKWCrownLatinExhaustion.exhaustive, localName `BKWCrownLatinValue.negative_table])', '(`BKWCrownLatinValue.negative_table, #[localName `BKWCrownLatinSign.count_sign])', 'BKWCrownLatinValue.negative_table', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownLatinValue.negative_table, MathPapers.Combinatorics.BKWCrownLatinSign.count_sign'), ('bkw_crown_five_BKWCrownLatinValue_card', '(`BKWCrownLatinValue.card, #[localName `BKWCrownCatalogue.equivOfValid, localName `BKWCrownLatinExhaustion.valid_squares, localName `BKWCrownLatinExhaustion.exhaustive])', '(`BKWCrownLatinExhaustion.valid_squares, #[localName `BKWCrownCatalogue.equivOfValid])', 'BKWCrownLatinExhaustion.valid_squares', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownLatinExhaustion.valid_squares, MathPapers.Combinatorics.BKWCrownCatalogue.equivOfValid'), ('bkw_crown_five_BKWCrownLatinValue_signed_count', '(`BKWCrownLatinValue.signed_count, #[localName `BKWCrownLatinSign.score_sum, localName `BKWCrownLatinExhaustion.valid_squares, localName `BKWCrownLatinExhaustion.exhaustive])', '(`BKWCrownLatinSign.score_sum, #[localName `BKWCrownLatinExhaustion.valid_squares])', 'BKWCrownLatinSign.score_sum', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownLatinSign.score_sum, MathPapers.Combinatorics.BKWCrownLatinExhaustion.valid_squares'), ('bkw_crown_five_BKWCrownGrid_aligned', '(`BKWCrownGrid.aligned, #[`Finite.surjective_of_injective, localName `BKWCrownGrid.column])', '(`BKWCrownGrid.column, #[`Finite.surjective_of_injective])', 'BKWCrownGrid.column', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGrid.column, Finite.surjective_of_injective'), ('bkw_crown_five_BKWCrownGrid_diagonal_injective', '(`BKWCrownGrid.diagonal_injective, #[localName `BKWCrownGrid.aligned])', '(`BKWCrownGrid.column, #[localName `BKWCrownGrid.aligned])', 'BKWCrownGrid.column', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGrid.column, MathPapers.Combinatorics.BKWCrownGrid.aligned'), ('bkw_crown_five_BKWCrownPolynomial_formula_ne_zero', '(`BKWCrownPolynomial.formula_ne_zero, #[localName `BKWCrownPolynomial.vand_ne_zero, `Matrix.det_vandermonde_ne_zero_iff])', '(`BKWCrownGrid.column, #[localName `BKWCrownPolynomial.vand_ne_zero])', 'BKWCrownGrid.column', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGrid.column, MathPapers.Combinatorics.BKWCrownPolynomial.vand_ne_zero'), ('bkw_crown_five_BKWCrownPolynomial_extract', '(`BKWCrownPolynomial.extract, #[localName `BKWGridDifference.coefficient, localName `BKWGridDifference.moments, localName `BKWCrownPolynomial.degree_bound, localName `BKWCrownPolynomial.eval_poly])', '(`BKWCrownPolynomial.eval_poly, #[localName `BKWGridDifference.coefficient])', 'BKWCrownPolynomial.eval_poly', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPolynomial.eval_poly, MathPapers.Combinatorics.BKWGridDifference.coefficient'), ('bkw_crown_five_BKWCrownWeights_vand_permutation', '(`BKWCrownWeights.vand_permutation, #[`Matrix.det_vandermonde, `Matrix.det_permute])', '(`BKWCrownPolynomial.vand, #[`Matrix.det_permute])', 'BKWCrownPolynomial.vand', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPolynomial.vand, Matrix.det_permute'), ('bkw_crown_five_BKWCrownWeights_paint_score', '(`BKWCrownWeights.paint_score, #[localName `BKWCrownWeights.painted_mass, localName `BKWCrownWeights.painted_cross, localName `BKWCrownWeights.row_vand, localName `BKWCrownWeights.column_vand, localName `BKWCrownWeights.vand_permutation])', '(`BKWCrownWeights.painted_cross, #[localName `BKWCrownWeights.painted_mass])', 'BKWCrownWeights.painted_cross', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownWeights.painted_cross, MathPapers.Combinatorics.BKWCrownWeights.painted_mass'), ('bkw_crown_five_BKWCrownCoefficient_coefficient_by_sign', '(`BKWCrownCoefficient.coefficient_by_sign, #[localName `BKWCrownGrid.gridEquiv, localName `BKWCrownGrid.aligned, localName `BKWCrownWeights.paint_score, localName `BKWCrownCoefficient.good_sum, localName `BKWCrownPolynomial.extract, localName `BKWCrownGrid.normalize, localName `BKWCrownGrid.paint_good, localName `BKWCrownGrid.column_entry])', '(`BKWCrownCoefficient.good_sum, #[localName `BKWCrownGrid.gridEquiv])', 'BKWCrownCoefficient.good_sum', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoefficient.good_sum, MathPapers.Combinatorics.BKWCrownGrid.gridEquiv'), ('bkw_crown_five_BKWCrownSelection_select', '(`BKWCrownSelection.select, #[`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero, localName `BKWCrownPolynomial.degree_bound, localName `BKWCrownPolynomial.formula_ne_zero])', '(`BKWCrownPolynomial.formula_ne_zero, #[`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero])', 'BKWCrownPolynomial.formula_ne_zero', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPolynomial.formula_ne_zero, MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero'), ('bkw_crown_five_BKWCrownEndpoints_cross_iff', '(`BKWCrownEndpoints.cross_iff, #[localName `BKWCrownEndpoints.link, localName `BKWCrownEndpoints.graph])', '(`BKWCrownEndpoints.graph, #[localName `BKWCrownEndpoints.link])', 'BKWCrownEndpoints.graph', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownEndpoints.graph, MathPapers.Combinatorics.BKWCrownEndpoints.link'), ('bkw_crown_five_BKWCrownEndpoints_realize', '(`BKWCrownEndpoints.realize, #[localName `BKWCrownEndpoints.conflicts, localName `BKWCrownEndpoints.separate, localName `BKWCubicPullback.extend_lists, localName `BKWCubicPullback.total_of_items])', '(`BKWCrownEndpoints.separate, #[localName `BKWCubicPullback.extend_lists])', 'BKWCrownEndpoints.separate', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownEndpoints.separate, MathPapers.Combinatorics.BKWCubicPullback.extend_lists'), ('bkw_crown_five_BKWCrown_coefficient', '(`BKWCrown.coefficient, #[localName `BKWCrownCoefficient.coefficient_by_sign, localName `BKWCrownLatinValue.signed_count, localName `BKWCrownGrid.gridEquiv, localName `BKWCrownPolynomial.extract, localName `BKWCrownWeights.paint_score])', '(`BKWCrownCoefficient.coefficient_by_sign, #[localName `BKWCrownLatinValue.signed_count])', 'BKWCrownCoefficient.coefficient_by_sign', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoefficient.coefficient_by_sign, MathPapers.Combinatorics.BKWCrownLatinValue.signed_count'), ('bkw_crown_five_BKWCrown_lists', '(`BKWCrown.lists, #[localName `BKWCrown.coefficient, localName `BKWCrownSelection.select, localName `BKWCrownEndpoints.realize, `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero])', '(`BKWCrownEndpoints.realize, #[localName `BKWCrown.coefficient])', 'BKWCrownEndpoints.realize', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownEndpoints.realize, MathPapers.Combinatorics.BKWCrown.coefficient'), ('bkw_crown_five_BKWCrown_list_number', '(`BKWCrown.list_number, #[localName `BKWCrown.lists, localName `BKWSevenChoice.total_lower, localName `BKWCrown.maximum])', '(`BKWCrown.lists, #[localName `BKWSevenChoice.total_lower])', 'BKWCrown.lists', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrown.lists, MathPapers.Combinatorics.BKWSevenChoice.total_lower')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_five_FalseCrown', 'import MathPapers.Combinatorics.BKWCrownEndpoints\nopen MathPapers.Combinatorics.BKWCrownEndpoints MathPapers.Combinatorics.BKWVertexGraph\nexample : linked graph (0 : Fin 10) (5 : Fin 10) := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_five_FlippedPositive', 'import MathPapers.Combinatorics.BKWCrownExamples\nopen MathPapers.Combinatorics.BKWCrownExamples MathPapers.Combinatorics.BKWCrownPolynomial\nexample : score affine = -(24^30) := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_five_Unsigned', 'import MathPapers.Combinatorics.BKWCrownExamples\nopen MathPapers.Combinatorics.BKWCrownExamples MathPapers.Combinatorics.BKWCrownPolynomial\nexample : score opposite = 24^30 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_five_WrongGuard', 'import MathPapers.Combinatorics.BKWCrownWeights\nopen MathPapers.Combinatorics.BKWCrownLatin MathPapers.Combinatorics.BKWCrownWeights\nopen Finset\nexample : (∏ i : I, ∏ j : I, guard i j) = -(82944 : ℤ) := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrown.lists', 'BKWCrown.audit_existing_bound', 'BKWSectionSeven.theorem_C'),):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_five_' + weak.split(".")[-1], wrapper, 'bkw_crown_five uses a different colouring route:'))
    for root, weak, wrong in (('BKWCrownTransport.signed_count', 'BKWCrownTransport.audit_seven', 'BKWLatinSevenValue.signed_count'), ('BKWCrownExcess.excess_mod', 'BKWCrownExcess.audit_fold', 'BKWPrimeFoldedValue.prime_coefficient')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_prime_crown_excess_' + weak.split(".")[-1], wrapper, 'bkw_prime_crown_excess uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_general_BKWCrownGeneralMoment_weight_ne_zero', '(`BKWCrownGeneralMoment.weight_ne_zero, #[`Matrix.adjugate_fin_succ_eq_det_submatrix, `Matrix.det_vandermonde_ne_zero_iff, localName `BKWCrownGeneralMoment.natural_injective])', '(`BKWCrownGeneralMoment.lead_ne_zero, #[`Matrix.adjugate_fin_succ_eq_det_submatrix])', 'BKWCrownGeneralMoment.lead_ne_zero', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralMoment.lead_ne_zero, Matrix.adjugate_fin_succ_eq_det_submatrix'), ('bkw_crown_general_BKWCrownGeneralMoment_moment', '(`BKWCrownGeneralMoment.moment, #[`Matrix.adjugate_mul, localName `BKWCrownGeneralMoment.weight])', '(`BKWCrownGeneralMoment.weight, #[`Matrix.adjugate_mul])', 'BKWCrownGeneralMoment.weight', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralMoment.weight, Matrix.adjugate_mul'), ('bkw_crown_general_BKWCrownGeneralGrid_aligned', '(`BKWCrownGeneralGrid.aligned, #[`Finite.surjective_of_injective, localName `BKWCrownGeneralGrid.column])', '(`BKWCrownGeneralGrid.column, #[`Finite.surjective_of_injective])', 'BKWCrownGeneralGrid.column', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGrid.column, Finite.surjective_of_injective'), ('bkw_crown_general_BKWCrownGeneralGrid_diagonal_injective', '(`BKWCrownGeneralGrid.diagonal_injective, #[localName `BKWCrownGeneralGrid.aligned])', '(`BKWCrownGeneralGrid.left, #[localName `BKWCrownGeneralGrid.aligned])', 'BKWCrownGeneralGrid.left', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGrid.left, MathPapers.Combinatorics.BKWCrownGeneralGrid.aligned'), ('bkw_crown_general_BKWCrownGeneralPolynomial_formula_ne_zero', '(`BKWCrownGeneralPolynomial.formula_ne_zero, #[localName `BKWCrownGeneralPolynomial.vand_ne_zero, `Matrix.det_vandermonde_ne_zero_iff])', '(`BKWCrownGeneralPolynomial.formula, #[localName `BKWCrownGeneralPolynomial.vand_ne_zero])', 'BKWCrownGeneralPolynomial.formula', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralPolynomial.formula, MathPapers.Combinatorics.BKWCrownGeneralPolynomial.vand_ne_zero'), ('bkw_crown_general_BKWCrownGeneralPolynomial_degree_bound', '(`BKWCrownGeneralPolynomial.degree_bound, #[localName `BKWCrownGeneralPolynomial.double_pairs, localName `BKWCrownGeneralPolynomial.target_sum])', '(`BKWCrownGeneralPolynomial.target_sum, #[localName `BKWCrownGeneralPolynomial.double_pairs])', 'BKWCrownGeneralPolynomial.target_sum', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralPolynomial.target_sum, MathPapers.Combinatorics.BKWCrownGeneralPolynomial.double_pairs'), ('bkw_crown_general_BKWCrownGeneralPolynomial_extract', '(`BKWCrownGeneralPolynomial.extract, #[localName `BKWTensorDifference.coefficient, localName `BKWCrownGeneralMoment.moment, localName `BKWCrownGeneralPolynomial.degree_bound, localName `BKWCrownGeneralPolynomial.eval_poly])', '(`BKWCrownGeneralPolynomial.eval_poly, #[localName `BKWTensorDifference.coefficient])', 'BKWCrownGeneralPolynomial.eval_poly', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralPolynomial.eval_poly, MathPapers.Combinatorics.BKWTensorDifference.coefficient'), ('bkw_crown_general_BKWCrownGeneralWeights_scale_ne_zero', '(`BKWCrownGeneralWeights.scale_ne_zero, #[localName `BKWCrownGeneralMoment.weight_ne_zero, localName `BKWCrownGeneralMoment.lead_ne_zero])', '(`BKWCrownGeneralMoment.lead_ne_zero, #[localName `BKWCrownGeneralMoment.weight_ne_zero])', 'BKWCrownGeneralMoment.lead_ne_zero', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralMoment.lead_ne_zero, MathPapers.Combinatorics.BKWCrownGeneralMoment.weight_ne_zero'), ('bkw_crown_general_BKWCrownGeneralWeights_vand_permutation', '(`BKWCrownGeneralWeights.vand_permutation, #[`Matrix.det_vandermonde, `Matrix.det_permute])', '(`BKWCrownGeneralPolynomial.vand, #[`Matrix.det_vandermonde])', 'BKWCrownGeneralPolynomial.vand', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralPolynomial.vand, Matrix.det_vandermonde'), ('bkw_crown_general_BKWCrownGeneralWeights_paint_score', '(`BKWCrownGeneralWeights.paint_score, #[localName `BKWCrownGeneralWeights.painted_mass, localName `BKWCrownGeneralWeights.painted_cross, localName `BKWCrownGeneralWeights.row_vand, localName `BKWCrownGeneralWeights.column_vand, localName `BKWCrownGeneralWeights.vand_permutation])', '(`BKWCrownGeneralWeights.row_vand, #[localName `BKWCrownGeneralWeights.painted_mass])', 'BKWCrownGeneralWeights.row_vand', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralWeights.row_vand, MathPapers.Combinatorics.BKWCrownGeneralWeights.painted_mass'), ('bkw_crown_general_BKWCrownGeneralCoefficient_weighted_identity', '(`BKWCrownGeneralCoefficient.weighted_identity, #[localName `BKWCrownGeneralGrid.gridEquiv, localName `BKWCrownGeneralGrid.aligned, localName `BKWCrownGeneralWeights.paint_score, localName `BKWCrownGeneralCoefficient.good_sum, localName `BKWCrownGeneralPolynomial.extract, localName `BKWCrownGeneralGrid.normalize, localName `BKWCrownGeneralGrid.paint_good, localName `BKWCrownGeneralGrid.column_entry])', '(`BKWCrownGeneralCoefficient.good_sum, #[localName `BKWCrownGeneralGrid.gridEquiv])', 'BKWCrownGeneralCoefficient.good_sum', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.good_sum, MathPapers.Combinatorics.BKWCrownGeneralGrid.gridEquiv'), ('bkw_crown_general_BKWCrownGeneralCoefficient_coefficient_iff', '(`BKWCrownGeneralCoefficient.coefficient_iff, #[localName `BKWCrownGeneralCoefficient.weighted_identity, localName `BKWCrownGeneralWeights.scale_ne_zero])', '(`BKWCrownGeneralWeights.scale_ne_zero, #[localName `BKWCrownGeneralCoefficient.weighted_identity])', 'BKWCrownGeneralWeights.scale_ne_zero', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralWeights.scale_ne_zero, MathPapers.Combinatorics.BKWCrownGeneralCoefficient.weighted_identity'), ('bkw_crown_general_BKWCrownGeneralCoefficient_coefficient', '(`BKWCrownGeneralCoefficient.coefficient, #[localName `BKWCrownTransport.signed_count, localName `BKWCrownGeneralCoefficient.coefficient_iff])', '(`BKWCrownGeneralCoefficient.excess, #[localName `BKWCrownTransport.signed_count])', 'BKWCrownGeneralCoefficient.excess', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.excess, MathPapers.Combinatorics.BKWCrownTransport.signed_count'), ('bkw_crown_general_BKWCrownGeneralSelection_select', '(`BKWCrownGeneralSelection.select, #[`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero, localName `BKWCrownGeneralPolynomial.degree_bound, localName `BKWCrownGeneralPolynomial.formula_ne_zero])', '(`BKWCrownGeneralPolynomial.target_apply, #[`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero])', 'BKWCrownGeneralPolynomial.target_apply', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralPolynomial.target_apply, MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero'), ('bkw_crown_general_BKWCrownGeneralSelection_prime_grid', '(`BKWCrownGeneralSelection.prime_grid, #[localName `BKWCrownGeneralSelection.select, localName `BKWCrownGeneralCoefficient.coefficient])', '(`BKWCrownGeneralSelection.select, #[localName `BKWCrownGeneralCoefficient.coefficient])', 'BKWCrownGeneralSelection.select', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralSelection.select, MathPapers.Combinatorics.BKWCrownGeneralCoefficient.coefficient'), ('bkw_crown_general_BKWCrownGeneralGraph_cross_iff', '(`BKWCrownGeneralGraph.cross_iff, #[localName `BKWCrownGeneralGraph.occurs, localName `BKWCrownGeneralGraph.off, localName `BKWCrownGeneralGraph.unique])', '(`BKWCrownGeneralGraph.off, #[localName `BKWCrownGeneralGraph.occurs])', 'BKWCrownGeneralGraph.off', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGraph.off, MathPapers.Combinatorics.BKWCrownGeneralGraph.occurs'), ('bkw_crown_general_BKWCrownGeneralGraph_maximum', '(`BKWCrownGeneralGraph.maximum, #[localName `BKWCrownGeneralGraph.degree, localName `BKWCrownGeneralGraph.right_degree, localName `BKWCrownGeneralGraph.left_degree])', '(`BKWCrownGeneralGraph.left_degree, #[localName `BKWCrownGeneralGraph.degree])', 'BKWCrownGeneralGraph.left_degree', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGraph.left_degree, MathPapers.Combinatorics.BKWCrownGeneralGraph.degree'), ('bkw_crown_general_BKWCrownGeneralEndpoints_realize', '(`BKWCrownGeneralEndpoints.realize, #[localName `BKWCrownGeneralEndpoints.conflicts, localName `BKWCrownGeneralEndpoints.separate, localName `BKWCubicPullback.extend_lists, localName `BKWCubicPullback.total_of_items])', '(`BKWCrownGeneralEndpoints.separate, #[localName `BKWCrownGeneralEndpoints.conflicts])', 'BKWCrownGeneralEndpoints.separate', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralEndpoints.separate, MathPapers.Combinatorics.BKWCrownGeneralEndpoints.conflicts'), ('bkw_crown_general_BKWCrownGeneralLists_lists_of_excess', '(`BKWCrownGeneralLists.lists_of_excess, #[localName `BKWCrownGeneralCoefficient.coefficient_iff, localName `BKWCrownGeneralSelection.select, localName `BKWCrownGeneralEndpoints.realize])', '(`BKWCrownGeneralEndpoints.injective, #[localName `BKWCrownGeneralCoefficient.coefficient_iff])', 'BKWCrownGeneralEndpoints.injective', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralEndpoints.injective, MathPapers.Combinatorics.BKWCrownGeneralCoefficient.coefficient_iff'), ('bkw_crown_general_BKWCrownGeneralLists_lists', '(`BKWCrownGeneralLists.lists, #[localName `BKWCrownGeneralSelection.prime_grid, localName `BKWCrownGeneralEndpoints.realize, localName `BKWCrownTransport.signed_count, `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero])', '(`BKWCrownGeneralEndpoints.injective, #[localName `BKWCrownGeneralSelection.prime_grid])', 'BKWCrownGeneralEndpoints.injective', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralEndpoints.injective, MathPapers.Combinatorics.BKWCrownGeneralSelection.prime_grid'), ('bkw_crown_general_BKWCrownGeneralLists_list_number', '(`BKWCrownGeneralLists.list_number, #[localName `BKWCrownGeneralLists.lists, localName `BKWSevenChoice.total_lower, localName `BKWCrownGeneralGraph.maximum, localName `BKWCrownGeneralLists.sharp_of_lists])', '(`BKWCrownGeneralGraph.degree, #[localName `BKWCrownGeneralLists.lists])', 'BKWCrownGeneralGraph.degree', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGraph.degree, MathPapers.Combinatorics.BKWCrownGeneralLists.lists'), ('bkw_crown_general_BKWCrownGeneralLists_conjecture_C', '(`BKWCrownGeneralLists.conjecture_C, #[localName `BKWCrownGeneralLists.lists, localName `BKWCrownGeneralGraph.maximum])', '(`BKWCrownGeneralGraph.left_degree, #[localName `BKWCrownGeneralLists.lists])', 'BKWCrownGeneralGraph.left_degree', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGraph.left_degree, MathPapers.Combinatorics.BKWCrownGeneralLists.lists'), ('bkw_crown_general_BKWCrownGeneralGraph_bipartite', '(`BKWCrownGeneralGraph.bipartite, #[localName `BKWCrownGeneralGraph.first, localName `BKWCrownGeneralGraph.second])', '(`BKWCrownGeneralGraph.graph, #[localName `BKWCrownGeneralGraph.first])', 'BKWCrownGeneralGraph.graph', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGraph.graph, MathPapers.Combinatorics.BKWCrownGeneralGraph.first')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_general_BadSign', 'import MathPapers.Combinatorics.BKWCrownGeneralLists\nopen MathPapers.Combinatorics.BKWCrownGeneralGraph MathPapers.Combinatorics.BKWVertexGraph\nopen MathPapers.Combinatorics.BKWCrownGeneralWeights\nexample : links 2 = 4 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_general_Diagonal', 'import MathPapers.Combinatorics.BKWCrownGeneralLists\nopen MathPapers.Combinatorics.BKWCrownGeneralGraph MathPapers.Combinatorics.BKWVertexGraph\nopen MathPapers.Combinatorics.BKWCrownGeneralWeights\nexample : linked (graph 2) (L (0 : Shore 2)) (R 0) := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_general_MissingEdge', 'import MathPapers.Combinatorics.BKWCrownGeneralLists\nopen MathPapers.Combinatorics.BKWCrownGeneralGraph MathPapers.Combinatorics.BKWVertexGraph\nopen MathPapers.Combinatorics.BKWCrownGeneralWeights\nexample : ¬ linked (graph 2) (L (1 : Shore 2)) (R 0) := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownGeneralLists.lists', 'BKWCrownGeneralLists.audit_existing_bound', 'BKWSectionSeven.theorem_C'),):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_general_' + weak.split(".")[-1], wrapper, 'bkw_crown_general uses a different colouring route:'))
    for root, weak, wrong in (('BKWTenFourShore.degree_four', 'BKWTenFourShore.audit_other', 'BKWSectionSeven.theorem_C'), ('BKWTenFourTwo.two', 'BKWTenFourTwo.audit_two', 'BKWSquareBadLists.padded_failure'), ('BKWTenFourOne.one', 'BKWTenFourOne.audit_one', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_four_shore_degree_four_' + weak.split(".")[-1], wrapper, 'bkw_four_shore_degree_four uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_exact_BKWCrownExact_moment_prod', '(`BKWCrownExact.moment_prod, #[localName `BKWCrownGeneralMoment.moment, `Finset.induction_on])', '(`BKWCrownGeneralMoment.weight, #[localName `BKWCrownGeneralMoment.moment])', 'BKWCrownGeneralMoment.weight', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralMoment.weight, MathPapers.Combinatorics.BKWCrownGeneralMoment.moment'), ('bkw_crown_exact_BKWCrownExact_weight_row', '(`BKWCrownExact.weight_row, #[localName `BKWCrownExact.moment_prod, `Finset.sum_eq_single_of_mem])', '(`BKWCrownGeneralMoment.moment, #[localName `BKWCrownExact.moment_prod])', 'BKWCrownGeneralMoment.moment', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralMoment.moment, MathPapers.Combinatorics.BKWCrownExact.moment_prod'), ('bkw_crown_exact_BKWCrownExact_mass_links', '(`BKWCrownExact.mass_links, #[localName `BKWCrownExact.weight_row, `Finset.prod_comm])', '(`BKWCrownGeneralWeights.mass, #[localName `BKWCrownExact.weight_row])', 'BKWCrownGeneralWeights.mass', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralWeights.mass, MathPapers.Combinatorics.BKWCrownExact.weight_row'), ('bkw_crown_exact_BKWCrownExact_links_sign', '(`BKWCrownExact.links_sign, #[localName `BKWCrownExact.triangular, `Matrix.det_vandermonde])', '(`BKWCrownGeneralWeights.links, #[localName `BKWCrownExact.triangular])', 'BKWCrownGeneralWeights.links', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralWeights.links, MathPapers.Combinatorics.BKWCrownExact.triangular'), ('bkw_crown_exact_BKWCrownExact_signed_mass', '(`BKWCrownExact.signed_mass, #[localName `BKWCrownExact.mass_links, localName `BKWCrownExact.links_sign])', '(`BKWCrownExact.links_sign, #[localName `BKWCrownExact.mass_links])', 'BKWCrownExact.links_sign', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownExact.links_sign, MathPapers.Combinatorics.BKWCrownExact.mass_links'), ('bkw_crown_exact_BKWCrownExact_scale_value', '(`BKWCrownExact.scale_value, #[localName `BKWCrownExact.signed_mass, localName `BKWCrownExact.mass_links])', '(`BKWCrownGeneralWeights.scale, #[localName `BKWCrownExact.signed_mass])', 'BKWCrownGeneralWeights.scale', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralWeights.scale, MathPapers.Combinatorics.BKWCrownExact.signed_mass'), ('bkw_crown_exact_BKWCrownExact_exact_coefficient', '(`BKWCrownExact.exact_coefficient, #[localName `BKWCrownGeneralCoefficient.weighted_identity, localName `BKWCrownExact.scale_value, localName `BKWCrownGeneralMoment.lead_ne_zero])', '(`BKWCrownGeneralCoefficient.excess, #[localName `BKWCrownExact.scale_value])', 'BKWCrownGeneralCoefficient.excess', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.excess, MathPapers.Combinatorics.BKWCrownExact.scale_value'), ('bkw_crown_exact_BKWCrownExactPrime_signed_sum', '(`BKWCrownExactPrime.signed_sum, #[localName `BKWCrownExcess.excess_mod, localName `BKWCrownTransport.transport_sign, localName `BKWCrownTransport.transport])', '(`BKWCrownTransport.transport_sign, #[localName `BKWCrownExcess.excess_mod])', 'BKWCrownTransport.transport_sign', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownTransport.transport_sign, MathPapers.Combinatorics.BKWCrownExcess.excess_mod'), ('bkw_crown_exact_BKWCrownExactPrime_factor', '(`BKWCrownExactPrime.factor, #[localName `BKWCrownExact.exact_coefficient, `Nat.factorial_succ])', '(`BKWCrownExactPrime.quotient, #[localName `BKWCrownExact.exact_coefficient])', 'BKWCrownExactPrime.quotient', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownExactPrime.quotient, MathPapers.Combinatorics.BKWCrownExact.exact_coefficient'), ('bkw_crown_exact_BKWCrownExactPrime_quotient_nonzero', '(`BKWCrownExactPrime.quotient_nonzero, #[localName `BKWCrownExactPrime.signed_sum, `Nat.Prime.dvd_factorial])', '(`BKWCrownExactPrime.quotient, #[localName `BKWCrownExactPrime.signed_sum])', 'BKWCrownExactPrime.quotient', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownExactPrime.quotient, MathPapers.Combinatorics.BKWCrownExactPrime.signed_sum'), ('bkw_crown_exact_BKWCrownExactPrime_exact_power', '(`BKWCrownExactPrime.exact_power, #[localName `BKWCrownExactPrime.quotient_nonzero, localName `BKWCrownExactPrime.factor, localName `BKWCrownExact.exact_coefficient, localName `BKWCrownExcess.excess_mod])', '(`BKWCrownExactPrime.factor, #[localName `BKWCrownExactPrime.quotient_nonzero])', 'BKWCrownExactPrime.factor', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownExactPrime.factor, MathPapers.Combinatorics.BKWCrownExactPrime.quotient_nonzero')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_exact_OrderFour', 'import MathPapers.Combinatorics.BKWCrownGeneralPolynomial\nopen MathPapers.Combinatorics.BKWCrownGeneralPolynomial\nexample : (-1 : ℤ)^(pairs 3 * 4) = -1 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_exact_OrderThree', 'import MathPapers.Combinatorics.BKWCrownGeneralPolynomial\nopen MathPapers.Combinatorics.BKWCrownGeneralPolynomial\nexample : (-1 : ℤ)^(pairs 2 * 3) = 1 := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownExact.exact_coefficient', 'BKWCrownExact.audit_existing_bound', 'BKWSectionSeven.theorem_C'),):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_exact_' + weak.split(".")[-1], wrapper, 'bkw_crown_exact uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_four_BKWCrownFourLatin_forced', '(`BKWCrownFourLatin.forced, #[localName `BKWCrownFourLatin.Viable, localName `BKWCrownFourLatin.Possible])', '(`BKWCrownFourLatin.Possible, #[localName `BKWCrownFourLatin.Viable])', 'BKWCrownFourLatin.Possible', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourLatin.Possible, MathPapers.Combinatorics.BKWCrownFourLatin.Viable'), ('bkw_crown_four_BKWCrownFourLatin_row', '(`BKWCrownFourLatin.row, #[localName `BKWCrownFourLatin.admissible, localName `BKWCrownFourLatin.forced])', '(`BKWCrownFourLatin.admissible, #[localName `BKWCrownFourLatin.forced])', 'BKWCrownFourLatin.admissible', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourLatin.admissible, MathPapers.Combinatorics.BKWCrownFourLatin.forced'), ('bkw_crown_four_BKWCrownFourLatin_classify', '(`BKWCrownFourLatin.classify, #[localName `BKWCrownFourLatin.key_choice, localName `BKWCrownFourLatin.row, localName `BKWCrownFourLatin.forced])', '(`BKWCrownFourLatin.key_choice, #[localName `BKWCrownFourLatin.row])', 'BKWCrownFourLatin.key_choice', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourLatin.key_choice, MathPapers.Combinatorics.BKWCrownFourLatin.row'), ('bkw_crown_four_BKWCrownFourLatin_card', '(`BKWCrownFourLatin.card, #[localName `BKWCrownFourLatin.classify, localName `BKWCrownFourLatin.distinct, localName `BKWCrownFourLatin.models])', '(`BKWCrownFourLatin.distinct, #[localName `BKWCrownFourLatin.classify])', 'BKWCrownFourLatin.distinct', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourLatin.distinct, MathPapers.Combinatorics.BKWCrownFourLatin.classify'), ('bkw_crown_four_BKWCrownFourLatin_positive', '(`BKWCrownFourLatin.positive, #[localName `BKWCrownFourLatin.inverse, `Equiv.Perm.sign_symm])', '(`BKWCrownFourLatin.inverse, #[`Equiv.Perm.sign_symm])', 'BKWCrownFourLatin.inverse', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourLatin.inverse, Equiv.Perm.sign_symm'), ('bkw_crown_four_BKWCrownFourLatin_signed_sum', '(`BKWCrownFourLatin.signed_sum, #[localName `BKWCrownFourLatin.positive, localName `BKWCrownFourLatin.models, localName `BKWCrownFourLatin.classify])', '(`BKWCrownFourLatin.models, #[localName `BKWCrownFourLatin.positive])', 'BKWCrownFourLatin.models', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourLatin.models, MathPapers.Combinatorics.BKWCrownFourLatin.positive'), ('bkw_crown_four_BKWCrownFour_coefficient', '(`BKWCrownFour.coefficient, #[localName `BKWCrownFourLatin.signed_sum, localName `BKWCrownExactPrime.order_four, localName `BKWCrownExact.exact_coefficient])', '(`BKWCrownFourLatin.signed_sum, #[localName `BKWCrownExactPrime.order_four])', 'BKWCrownFourLatin.signed_sum', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourLatin.signed_sum, MathPapers.Combinatorics.BKWCrownExactPrime.order_four'), ('bkw_crown_four_BKWCrownFour_lists', '(`BKWCrownFour.lists, #[localName `BKWCrownFour.coefficient, localName `BKWCrownGeneralSelection.select, localName `BKWCrownGeneralEndpoints.realize, `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero])', '(`BKWCrownFour.coefficient, #[localName `BKWCrownGeneralEndpoints.realize])', 'BKWCrownFour.coefficient', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFour.coefficient, MathPapers.Combinatorics.BKWCrownGeneralEndpoints.realize'), ('bkw_crown_four_BKWCrownFour_list_number', '(`BKWCrownFour.list_number, #[localName `BKWCrownFour.lists, localName `BKWCrownGeneralLists.sharp_of_lists, localName `BKWSevenChoice.total_lower])', '(`BKWCrownGeneralLists.sharp_of_lists, #[localName `BKWCrownFour.lists])', 'BKWCrownGeneralLists.sharp_of_lists', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralLists.sharp_of_lists, MathPapers.Combinatorics.BKWCrownFour.lists'), ('bkw_crown_four_BKWCrownFourComparison_position_slot', '(`BKWCrownFourComparison.position_slot, #[localName `BKWCrownGeneralEndpoints.slot, localName `BKWCubicCube.position])', '(`BKWCrownFourComparison.position, #[localName `BKWCubicCube.position])', 'BKWCrownFourComparison.position', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourComparison.position, MathPapers.Combinatorics.BKWCubicCube.position'), ('bkw_crown_four_BKWCrownFourComparison_orientations', '(`BKWCrownFourComparison.orientations, #[localName `BKWCrownFourComparison.oriented, localName `BKWCrownFourComparison.star, localName `BKWCrownFourComparison.descending, localName `BKWCubicCube.pairs])', '(`BKWCrownFourComparison.star, #[localName `BKWCubicCube.pairs])', 'BKWCrownFourComparison.star', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourComparison.star, MathPapers.Combinatorics.BKWCubicCube.pairs'), ('bkw_crown_four_BKWCrownFourComparison_coefficients', '(`BKWCrownFourComparison.coefficients, #[localName `BKWCrownFour.coefficient, localName `BKWCubicCube.coefficient_value])', '(`BKWCubicCube.coefficient_value, #[localName `BKWCrownFour.coefficient])', 'BKWCubicCube.coefficient_value', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCubicCube.coefficient_value, MathPapers.Combinatorics.BKWCrownFour.coefficient'), ('bkw_crown_four_BKWCrownFourComparison_cube', '(`BKWCrownFourComparison.cube, #[localName `BKWCrownFourComparison.graph_eq, localName `BKWCrownFour.list_number])', '(`BKWCrownFourComparison.graph_eq, #[localName `BKWCrownFour.list_number])', 'BKWCrownFourComparison.graph_eq', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownFourComparison.graph_eq, MathPapers.Combinatorics.BKWCrownFour.list_number')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_four_Coincide', 'import MathPapers.Combinatorics.BKWCrownFourLatin\nopen MathPapers.Combinatorics.BKWCrownFourLatin\nexample : table false 0 1 = table true 0 1 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_four_FlipCount', 'import MathPapers.Combinatorics.BKWCrownFourComparison\nopen MathPapers.Combinatorics.BKWCrownFourComparison\nset_option maxRecDepth 8000 in\nexample : (oriented.filter (fun uv => uv.1 < uv.2)).length = 20 := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownFour.lists', 'BKWCrownFour.audit_old_cube', 'BKWCubicCube.lists'), ('BKWCrownFour.coefficient', 'BKWCrownFour.audit_old_coefficient', 'BKWCubicCube.coefficient_value')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_four_' + weak.split(".")[-1], wrapper, 'bkw_crown_four uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_boundary_BKWCrownBoundary_excess_one', '(`BKWCrownBoundary.excess_one, #[localName `BKWCrownBoundary.unique_singleton, localName `BKWCrownBoundary.singleton, localName `BKWLatinSign.sign])', '(`BKWCrownBoundary.singleton, #[localName `BKWCrownBoundary.unique_singleton])', 'BKWCrownBoundary.singleton', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.singleton, MathPapers.Combinatorics.BKWCrownBoundary.unique_singleton'), ('bkw_crown_boundary_BKWCrownBoundary_excess_two', '(`BKWCrownBoundary.excess_two, #[localName `BKWCrownBoundary.empty_two, localName `BKWCrownGeneralCoefficient.excess])', '(`BKWCrownGeneralCoefficient.excess, #[localName `BKWCrownBoundary.empty_two])', 'BKWCrownGeneralCoefficient.excess', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.excess, MathPapers.Combinatorics.BKWCrownBoundary.empty_two'), ('bkw_crown_boundary_BKWCrownBoundary_coefficient_one', '(`BKWCrownBoundary.coefficient_one, #[localName `BKWCrownBoundary.excess_one, localName `BKWCrownExact.exact_coefficient])', '(`BKWCrownBoundary.unique_singleton, #[localName `BKWCrownExact.exact_coefficient])', 'BKWCrownBoundary.unique_singleton', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.unique_singleton, MathPapers.Combinatorics.BKWCrownExact.exact_coefficient'), ('bkw_crown_boundary_BKWCrownBoundary_coefficient_two', '(`BKWCrownBoundary.coefficient_two, #[localName `BKWCrownBoundary.excess_two, localName `BKWCrownExact.exact_coefficient])', '(`BKWCrownBoundary.empty_two, #[localName `BKWCrownExact.exact_coefficient])', 'BKWCrownBoundary.empty_two', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.empty_two, MathPapers.Combinatorics.BKWCrownExact.exact_coefficient'), ('bkw_crown_boundary_BKWCrownBoundary_forest', '(`BKWCrownBoundary.forest, #[localName `BKWTotalColoring.neighbor_degree, localName `BKWForestLeaves.row_adj_iff, localName `BKWCrownGeneralGraph.degree, `SimpleGraph.Walk.IsCycle.snd_ne_penultimate])', '(`BKWCrownGeneralGraph.degree, #[localName `BKWTotalColoring.neighbor_degree])', 'BKWCrownGeneralGraph.degree', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGraph.degree, MathPapers.Combinatorics.BKWTotalColoring.neighbor_degree'), ('bkw_crown_boundary_BKWCrownBoundary_one', '(`BKWCrownBoundary.one, #[localName `BKWCrownBoundary.forest, localName `BKWForestSharp.exact_numbers, localName `BKWCrownGeneralLists.lists_of_excess, localName `BKWCrownBoundary.excess_one])', '(`BKWCrownBoundary.excess_one, #[localName `BKWForestSharp.exact_numbers])', 'BKWCrownBoundary.excess_one', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.excess_one, MathPapers.Combinatorics.BKWForestSharp.exact_numbers'), ('bkw_crown_boundary_BKWCrownBoundary_two', '(`BKWCrownBoundary.two, #[localName `BKWCrownBoundary.forest, localName `BKWForestSharp.exact_numbers])', '(`BKWCrownGeneralGraph.degree, #[localName `BKWCrownBoundary.forest])', 'BKWCrownGeneralGraph.degree', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralGraph.degree, MathPapers.Combinatorics.BKWCrownBoundary.forest'), ('bkw_crown_boundary_BKWCrownBoundary_no_two', '(`BKWCrownBoundary.no_two, #[localName `BKWCrownBoundary.two, localName `BKWForestSharp.ordinary_lower])', '(`BKWCrownBoundary.empty_two, #[localName `BKWCrownBoundary.two])', 'BKWCrownBoundary.empty_two', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.empty_two, MathPapers.Combinatorics.BKWCrownBoundary.two'), ('bkw_crown_boundary_BKWCrownBoundary_small', '(`BKWCrownBoundary.small, #[localName `BKWCrownBoundary.one, localName `BKWCrownBoundary.two, localName `BKWCrownGeneralLists.six_cycle, localName `BKWCrownFour.list_number, localName `BKWCrownGeneralLists.list_number])', '(`BKWCrownBoundary.two, #[localName `BKWCrownFour.list_number])', 'BKWCrownBoundary.two', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.two, MathPapers.Combinatorics.BKWCrownFour.list_number'), ('bkw_crown_boundary_BKWCrownBoundary_small_conjecture_C', '(`BKWCrownBoundary.small_conjecture_C, #[localName `BKWCrownBoundary.small, localName `BKWForestColoring.forest_conjecture_C, localName `BKWCrownGeneralGraph.maximum])', '(`BKWCrownBoundary.forest, #[localName `BKWForestColoring.forest_conjecture_C])', 'BKWCrownBoundary.forest', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.forest, MathPapers.Combinatorics.BKWForestColoring.forest_conjecture_C')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_boundary_TwoEdges', 'import MathPapers.Combinatorics.BKWCrownBoundary\nopen MathPapers.Combinatorics.BKWForestSharp MathPapers.Combinatorics.BKWCrownGeneralGraph\nexample : number (graph 1) = 2 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_boundary_TwoVertices', 'import MathPapers.Combinatorics.BKWCrownBoundary\nopen MathPapers.Combinatorics.BKWForestSharp MathPapers.Combinatorics.BKWCrownGeneralGraph\nexample : number (graph 0) = 0 := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownBoundary.small_conjecture_C', 'BKWCrownBoundary.audit_existing_bound', 'BKWSectionSeven.theorem_C'),):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_boundary_' + weak.split(".")[-1], wrapper, 'bkw_crown_boundary uses a different colouring route:'))
    for root, weak, wrong in (('BKWTenFiveReduction.equivalence', 'BKWTenFiveReduction.equivalence_audit', 'BKWSectionSeven.theorem_C'), ('BKWTenFiveTransfer.maximal_case', 'BKWTenFiveTransfer.maximal_case_audit', 'BKWSquareBadLists.padded_failure'), ('BKWTenFiveAlgorithm.solve_correct', 'BKWTenFiveAlgorithm.solve_correct_audit', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_ten_five_reduction_' + weak.split(".")[-1], wrapper, 'bkw_ten_five_reduction uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_plus_BKWCrownPlusAction_invariant', '(`BKWCrownPlusAction.invariant, #[localName `BKWCrownPlusAction.move, `Equiv.Perm.sign_permCongr])', '(`BKWCrownPlusAction.parity, #[localName `BKWCrownPlusAction.move])', 'BKWCrownPlusAction.parity', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusAction.parity, MathPapers.Combinatorics.BKWCrownPlusAction.move'), ('bkw_crown_plus_BKWCrownPlusAction_sum_fixed', '(`BKWCrownPlusAction.sum_fixed, #[localName `BKWCrownOrbit.fixed_weight, localName `BKWCrownPlusAction.invariant])', '(`BKWCrownPlusAction.parity, #[localName `BKWCrownOrbit.fixed_weight])', 'BKWCrownPlusAction.parity', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusAction.parity, MathPapers.Combinatorics.BKWCrownOrbit.fixed_weight'), ('bkw_crown_plus_BKWCrownPlusFill_filled', '(`BKWCrownPlusFill.filled, #[localName `BKWCrownPlusFill.hole_value, localName `BKWCrownPlusFill.f, `Equiv.removeNone_some])', '(`BKWCrownPlusFill.hole_exists, #[localName `BKWCrownPlusFill.hole_value])', 'BKWCrownPlusFill.hole_exists', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusFill.hole_exists, MathPapers.Combinatorics.BKWCrownPlusFill.hole_value'), ('bkw_crown_plus_BKWCrownPlusFill_complement_off', '(`BKWCrownPlusFill.complement_off, #[localName `BKWCrownPlusAction.covar, localName `BKWCrownPlusFill.filled, localName `BKWCrownPlusFill.g])', '(`BKWCrownPlusFill.filled, #[localName `BKWCrownPlusAction.covar])', 'BKWCrownPlusFill.filled', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusFill.filled, MathPapers.Combinatorics.BKWCrownPlusAction.covar'), ('bkw_crown_plus_BKWCrownPlusFill_complement', '(`BKWCrownPlusFill.complement, #[localName `BKWCrownPlusFill.sum_all, localName `BKWCrownPlusFill.complement_off])', '(`BKWCrownPlusFill.filled, #[localName `BKWCrownPlusFill.sum_all])', 'BKWCrownPlusFill.filled', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusFill.filled, MathPapers.Combinatorics.BKWCrownPlusFill.sum_all'), ('bkw_crown_plus_BKWCrownPlusFill_bottom', '(`BKWCrownPlusFill.bottom, #[localName `BKWCrownPlusFill.complement, localName `BKWCrownPlusFill.hole_value, localName `BKWCrownPlusAction.covar, `Equiv.removeNone_none])', '(`BKWCrownPlusFill.right, #[localName `BKWCrownPlusFill.complement])', 'BKWCrownPlusFill.right', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusFill.right, MathPapers.Combinatorics.BKWCrownPlusFill.complement'), ('bkw_crown_plus_BKWCrownPlusLift_row_eq', '(`BKWCrownPlusLift.row_eq, #[localName `BKWCrownPlusLift.liftPerm, localName `BKWCrownPlusLift.entry, localName `BKWCrownDiagonal.extend])', '(`BKWCrownPlusLift.entry, #[localName `BKWCrownPlusLift.liftPerm])', 'BKWCrownPlusLift.entry', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLift.entry, MathPapers.Combinatorics.BKWCrownPlusLift.liftPerm'), ('bkw_crown_plus_BKWCrownPlusLift_col_eq', '(`BKWCrownPlusLift.col_eq, #[localName `BKWCrownPlusLift.liftPerm, localName `BKWCrownPlusLift.entry, localName `BKWCrownDiagonal.extend])', '(`BKWCrownPlusLift.entry, #[localName `BKWCrownPlusLift.liftPerm])', 'BKWCrownPlusLift.entry', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLift.entry, MathPapers.Combinatorics.BKWCrownPlusLift.liftPerm'), ('bkw_crown_plus_BKWCrownPlusLift_last_row', '(`BKWCrownPlusLift.last_row, #[localName `BKWCrownPlusAction.shift, localName `BKWCrownPlusLift.entry])', '(`BKWCrownPlusLift.entry, #[localName `BKWCrownPlusAction.shift])', 'BKWCrownPlusLift.entry', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLift.entry, MathPapers.Combinatorics.BKWCrownPlusAction.shift'), ('bkw_crown_plus_BKWCrownPlusLift_last_col', '(`BKWCrownPlusLift.last_col, #[localName `BKWCrownPlusAction.shift, localName `BKWCrownPlusLift.entry])', '(`BKWCrownPlusLift.entry, #[localName `BKWCrownPlusAction.shift])', 'BKWCrownPlusLift.entry', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLift.entry, MathPapers.Combinatorics.BKWCrownPlusAction.shift'), ('bkw_crown_plus_BKWCrownPlusLift_liftPerm_sign', '(`BKWCrownPlusLift.liftPerm_sign, #[`Equiv.optionCongr_sign, `Equiv.Perm.sign_swap])', '(`BKWCrownPlusLift.liftPerm, #[`Equiv.optionCongr_sign])', 'BKWCrownPlusLift.liftPerm', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLift.liftPerm, Equiv.optionCongr_sign'), ('bkw_crown_plus_BKWCrownPlusLift_parity_lift', '(`BKWCrownPlusLift.parity_lift, #[localName `BKWCrownPlusLift.row_eq, localName `BKWCrownPlusLift.col_eq, localName `BKWCrownPlusLift.last_row, localName `BKWCrownPlusLift.last_col, localName `BKWCrownPlusLift.liftPerm_sign, localName `BKWCrownPlusLift.shift_sign, localName `BKWCrownFixed.even_translation, localName `BKWCrownExcess.extend_weight])', '(`BKWCrownPlusLift.liftPerm_sign, #[localName `BKWCrownPlusLift.row_eq])', 'BKWCrownPlusLift.liftPerm_sign', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLift.liftPerm_sign, MathPapers.Combinatorics.BKWCrownPlusLift.row_eq'), ('bkw_crown_plus_BKWCrownPlusBijection_fixed_ext', '(`BKWCrownPlusBijection.fixed_ext, #[localName `BKWCrownPlusAction.covar])', '(`BKWCrownPlusAction.shift, #[localName `BKWCrownPlusAction.covar])', 'BKWCrownPlusAction.shift', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusAction.shift, MathPapers.Combinatorics.BKWCrownPlusAction.covar'), ('bkw_crown_plus_BKWCrownPlusBijection_restore', '(`BKWCrownPlusBijection.restore, #[localName `BKWCrownPlusBijection.fixed_ext, localName `BKWCrownPlusFill.bottom, localName `BKWCrownPlusFill.right, localName `BKWCrownPlusFill.filled, localName `BKWCrownPlusFill.hole_value, localName `BKWCrownPlusFill.extract])', '(`BKWCrownPlusFill.filled, #[localName `BKWCrownPlusBijection.fixed_ext])', 'BKWCrownPlusFill.filled', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusFill.filled, MathPapers.Combinatorics.BKWCrownPlusBijection.fixed_ext'), ('bkw_crown_plus_BKWCrownPlusBijection_extract_lift', '(`BKWCrownPlusBijection.extract_lift, #[localName `BKWCrownPlusBijection.hole_lift, localName `BKWCrownPlusFill.filled, localName `BKWCrownPlusFill.right])', '(`BKWCrownPlusFill.right, #[localName `BKWCrownPlusBijection.hole_lift])', 'BKWCrownPlusFill.right', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusFill.right, MathPapers.Combinatorics.BKWCrownPlusBijection.hole_lift'), ('bkw_crown_plus_BKWCrownPlusBijection_weighted', '(`BKWCrownPlusBijection.weighted, #[localName `BKWCrownPlusAction.sum_fixed, localName `BKWCrownPlusBijection.correspondence, localName `BKWCrownPlusBijection.restore, localName `BKWCrownPlusBijection.extract_lift, localName `BKWCrownPlusLift.parity_lift, localName `BKWCrownPlusBijection.count_offsets])', '(`BKWCrownPlusBijection.count_offsets, #[localName `BKWCrownPlusAction.sum_fixed])', 'BKWCrownPlusBijection.count_offsets', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusBijection.count_offsets, MathPapers.Combinatorics.BKWCrownPlusAction.sum_fixed'), ('bkw_crown_plus_BKWCrownPlusBijection_nonzero', '(`BKWCrownPlusBijection.nonzero, #[localName `BKWCrownPlusBijection.weighted, localName `BKWCrownFixed.complete_nonzero])', '(`BKWCrownPlusBijection.count_offsets, #[localName `BKWCrownPlusBijection.weighted])', 'BKWCrownPlusBijection.count_offsets', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusBijection.count_offsets, MathPapers.Combinatorics.BKWCrownPlusBijection.weighted'), ('bkw_crown_plus_BKWCrownPlusLists_transport_sign', '(`BKWCrownPlusLists.transport_sign, #[`Equiv.Perm.sign_permCongr, localName `BKWCrownPlusLists.transport])', '(`BKWCrownPlusLists.transport, #[`Equiv.Perm.sign_permCongr])', 'BKWCrownPlusLists.transport', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLists.transport, Equiv.Perm.sign_permCongr'), ('bkw_crown_plus_BKWCrownPlusLists_residue', '(`BKWCrownPlusLists.residue, #[localName `BKWCrownPlusLists.transport_sign, localName `BKWCrownPlusBijection.weighted])', '(`BKWCrownPlusLists.labels, #[localName `BKWCrownPlusLists.transport_sign])', 'BKWCrownPlusLists.labels', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLists.labels, MathPapers.Combinatorics.BKWCrownPlusLists.transport_sign'), ('bkw_crown_plus_BKWCrownPlusLists_signed_mod', '(`BKWCrownPlusLists.signed_mod, #[localName `BKWCrownPlusLists.residue, localName `BKWCrownFixed.complete_nonzero])', '(`BKWCrownPlusLists.transport, #[localName `BKWCrownPlusLists.residue])', 'BKWCrownPlusLists.transport', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLists.transport, MathPapers.Combinatorics.BKWCrownPlusLists.residue'), ('bkw_crown_plus_BKWCrownPlusLists_lists', '(`BKWCrownPlusLists.lists, #[localName `BKWCrownPlusLists.signed_count, localName `BKWCrownGeneralLists.lists_of_excess, localName `BKWCrownPlusLists.signed_mod, `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero])', '(`BKWCrownPlusLists.labels, #[localName `BKWCrownPlusLists.signed_count])', 'BKWCrownPlusLists.labels', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLists.labels, MathPapers.Combinatorics.BKWCrownPlusLists.signed_count'), ('bkw_crown_plus_BKWCrownPlusLists_list_number', '(`BKWCrownPlusLists.list_number, #[localName `BKWCrownPlusLists.lists, localName `BKWCrownGeneralLists.sharp_of_lists, localName `BKWSevenChoice.total_lower])', '(`BKWCrownPlusLists.signed_count, #[localName `BKWCrownPlusLists.lists])', 'BKWCrownPlusLists.signed_count', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLists.signed_count, MathPapers.Combinatorics.BKWCrownPlusLists.lists'), ('bkw_crown_plus_BKWCrownPlusLists_conjecture_C', '(`BKWCrownPlusLists.conjecture_C, #[localName `BKWCrownPlusLists.lists, localName `BKWCrownGeneralGraph.maximum])', '(`BKWCrownPlusLists.labels, #[localName `BKWCrownPlusLists.lists])', 'BKWCrownPlusLists.labels', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusLists.labels, MathPapers.Combinatorics.BKWCrownPlusLists.lists'), ('bkw_crown_plus_BKWCrownPlusPower_factor', '(`BKWCrownPlusPower.factor, #[localName `BKWCrownExact.exact_coefficient, `Nat.factorial_succ])', '(`BKWCrownPlusPower.quotient, #[localName `BKWCrownExact.exact_coefficient])', 'BKWCrownPlusPower.quotient', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusPower.quotient, MathPapers.Combinatorics.BKWCrownExact.exact_coefficient'), ('bkw_crown_plus_BKWCrownPlusPower_quotient_nonzero', '(`BKWCrownPlusPower.quotient_nonzero, #[localName `BKWCrownPlusLists.signed_mod, `Nat.Prime.dvd_factorial])', '(`BKWCrownPlusPower.quotient, #[localName `BKWCrownPlusLists.signed_mod])', 'BKWCrownPlusPower.quotient', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusPower.quotient, MathPapers.Combinatorics.BKWCrownPlusLists.signed_mod'), ('bkw_crown_plus_BKWCrownPlusPower_exact_power', '(`BKWCrownPlusPower.exact_power, #[localName `BKWCrownPlusPower.factor, localName `BKWCrownPlusPower.quotient_nonzero])', '(`BKWCrownPlusPower.quotient, #[localName `BKWCrownPlusPower.factor])', 'BKWCrownPlusPower.quotient', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusPower.quotient, MathPapers.Combinatorics.BKWCrownPlusPower.factor'), ('bkw_crown_plus_BKWCrownPlusSmall_small', '(`BKWCrownPlusSmall.small, #[localName `BKWCrownPlusLists.six, localName `BKWCrownPlusLists.eight, localName `BKWCrownGeneralLists.order_seven, localName `BKWCrownBoundary.small])', '(`BKWCrownBoundary.small, #[localName `BKWCrownPlusLists.six])', 'BKWCrownBoundary.small', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.small, MathPapers.Combinatorics.BKWCrownPlusLists.six'), ('bkw_crown_plus_BKWCrownPlusSmall_small_conjecture_C', '(`BKWCrownPlusSmall.small_conjecture_C, #[localName `BKWCrownPlusSmall.small, localName `BKWCrownBoundary.small_conjecture_C])', '(`BKWCrownBoundary.small_conjecture_C, #[localName `BKWCrownPlusSmall.small])', 'BKWCrownBoundary.small_conjecture_C', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.small_conjecture_C, MathPapers.Combinatorics.BKWCrownPlusSmall.small')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_plus_FixedFinite', 'import MathPapers.Combinatorics.BKWCrownPlusAction\nopen MathPapers.Combinatorics.BKWCrownPlusAction\nlocal instance : Fact (Nat.Prime 5) := ⟨by decide⟩\nexample : shift (1 : ZMod 5) (some 0) = some 0 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_plus_MovedInfinity', 'import MathPapers.Combinatorics.BKWCrownPlusAction\nopen MathPapers.Combinatorics.BKWCrownPlusAction\nlocal instance : Fact (Nat.Prime 5) := ⟨by decide⟩\nexample : shift (1 : ZMod 5) none ≠ none := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownPlusLists.lists', 'BKWCrownPlusLists.audit_existing_bound', 'BKWSectionSeven.theorem_C'), ('BKWCrownPlusLists.signed_mod', 'BKWCrownPlusLists.audit_base_count', 'BKWCrownTransport.signed_count')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_plus_' + weak.split(".")[-1], wrapper, 'bkw_crown_plus uses a different colouring route:'))
    for root, weak, wrong in (('BKWWidthFour.four', 'BKWWidthFour.four_audit', 'BKWSectionSeven.theorem_C'), ('BKWWidthLarge.either', 'BKWWidthLarge.either_audit', 'BKWSquareBadLists.padded_failure'), ('BKWWidthOrder.order_bound', 'BKWWidthOrder.order_bound_audit', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_four_width_' + weak.split(".")[-1], wrapper, 'bkw_four_width uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_residue_BKWCrownMultiplier_scaled', '(`BKWCrownMultiplier.scaled, #[`Matrix.det_vandermonde, `Finset.prod_pow_eq_pow_sum])', '(`BKWLatinSign.sign, #[`Matrix.det_vandermonde])', 'BKWLatinSign.sign', 'Alon route omits required helper: MathPapers.Combinatorics.BKWLatinSign.sign, Matrix.det_vandermonde'), ('bkw_crown_residue_BKWCrownMultiplier_multiplier_power', '(`BKWCrownMultiplier.multiplier_power, #[localName `BKWCrownMultiplier.scaled, `Matrix.det_permute, `Equiv.Perm.sign_permCongr, `Matrix.det_vandermonde_ne_zero_iff])', '(`BKWCrownCharacter.multiplier, #[localName `BKWCrownMultiplier.scaled])', 'BKWCrownCharacter.multiplier', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCharacter.multiplier, MathPapers.Combinatorics.BKWCrownMultiplier.scaled'), ('bkw_crown_residue_BKWCrownMultiplier_pair_count', '(`BKWCrownMultiplier.pair_count, #[localName `BKWCrownGeneralPolynomial.double_pairs])', '(`BKWCrownGeneralPolynomial.pairs, #[localName `BKWCrownGeneralPolynomial.double_pairs])', 'BKWCrownGeneralPolynomial.pairs', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralPolynomial.pairs, MathPapers.Combinatorics.BKWCrownGeneralPolynomial.double_pairs'), ('bkw_crown_residue_BKWCrownMultiplier_value', '(`BKWCrownMultiplier.value, #[localName `BKWCrownMultiplier.multiplier_power, localName `BKWCrownMultiplier.pair_count, `ZMod.pow_card])', '(`BKWCrownCharacter.character, #[localName `BKWCrownMultiplier.multiplier_power])', 'BKWCrownCharacter.character', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCharacter.character, MathPapers.Combinatorics.BKWCrownMultiplier.multiplier_power'), ('bkw_crown_residue_BKWCrownMultiplier_character_sum', '(`BKWCrownMultiplier.character_sum, #[localName `BKWCrownMultiplier.value, `FiniteField.sum_pow_lt_card_sub_one])', '(`BKWCrownMultiplier.pair_count, #[localName `BKWCrownMultiplier.value])', 'BKWCrownMultiplier.pair_count', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownMultiplier.pair_count, MathPapers.Combinatorics.BKWCrownMultiplier.value'), ('bkw_crown_residue_BKWCrownMultiplier_weight_sum', '(`BKWCrownMultiplier.weight_sum, #[localName `BKWCrownMultiplier.character_sum, localName `BKWCrownCharacter.sign_sum_eq, localName `BKWCrownFixed.complete_sum])', '(`BKWCrownCharacter.character, #[localName `BKWCrownMultiplier.character_sum])', 'BKWCrownCharacter.character', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCharacter.character, MathPapers.Combinatorics.BKWCrownMultiplier.character_sum'), ('bkw_crown_residue_BKWCrownResidue_finite_sum', '(`BKWCrownResidue.finite_sum, #[localName `BKWCrownMultiplier.weight_sum, localName `BKWCrownExcess.extend_weight, localName `BKWCrownDiagonal.correspondence, localName `BKWCrownOrbit.fixed_weight])', '(`BKWCrownExcess.parity, #[localName `BKWCrownMultiplier.weight_sum])', 'BKWCrownExcess.parity', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownExcess.parity, MathPapers.Combinatorics.BKWCrownMultiplier.weight_sum'), ('bkw_crown_residue_BKWCrownResidue_prime_excess', '(`BKWCrownResidue.prime_excess, #[localName `BKWCrownResidue.finite_sum, localName `BKWCrownTransport.transport_sign])', '(`BKWCrownTransport.transport_sign, #[localName `BKWCrownResidue.finite_sum])', 'BKWCrownTransport.transport_sign', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownTransport.transport_sign, MathPapers.Combinatorics.BKWCrownResidue.finite_sum'), ('bkw_crown_residue_BKWCrownResidue_plus_excess', '(`BKWCrownResidue.plus_excess, #[localName `BKWCrownPlusLists.residue, localName `BKWCrownMultiplier.weight_sum])', '(`BKWCrownGeneralCoefficient.excess, #[localName `BKWCrownPlusLists.residue])', 'BKWCrownGeneralCoefficient.excess', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.excess, MathPapers.Combinatorics.BKWCrownPlusLists.residue'), ('bkw_crown_residue_BKWCrownResidue_prime_quotient', '(`BKWCrownResidue.prime_quotient, #[localName `BKWCrownResidue.prime_excess, `ZMod.wilsons_lemma, localName `BKWCrownMultiplier.pair_count])', '(`BKWCrownExactPrime.quotient, #[localName `BKWCrownResidue.prime_excess])', 'BKWCrownExactPrime.quotient', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownExactPrime.quotient, MathPapers.Combinatorics.BKWCrownResidue.prime_excess'), ('bkw_crown_residue_BKWCrownResidue_plus_quotient', '(`BKWCrownResidue.plus_quotient, #[localName `BKWCrownResidue.plus_excess, `ZMod.wilsons_lemma])', '(`BKWCrownPlusPower.quotient, #[localName `BKWCrownResidue.plus_excess])', 'BKWCrownPlusPower.quotient', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusPower.quotient, MathPapers.Combinatorics.BKWCrownResidue.plus_excess'), ('bkw_crown_residue_BKWCrownResidue_lift_congruence', '(`BKWCrownResidue.lift_congruence, #[`Int.modEq_iff_dvd, `ZMod.intCast_eq_intCast_iff_dvd_sub])', '(`BKWCrownGeneralCoefficient.excess, #[`Int.modEq_iff_dvd])', 'BKWCrownGeneralCoefficient.excess', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.excess, Int.modEq_iff_dvd'), ('bkw_crown_residue_BKWCrownResidue_prime_coefficient', '(`BKWCrownResidue.prime_coefficient, #[localName `BKWCrownResidue.prime_quotient, localName `BKWCrownExactPrime.factor, localName `BKWCrownResidue.lift_congruence])', '(`BKWCrownExactPrime.factor, #[localName `BKWCrownResidue.prime_quotient])', 'BKWCrownExactPrime.factor', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownExactPrime.factor, MathPapers.Combinatorics.BKWCrownResidue.prime_quotient'), ('bkw_crown_residue_BKWCrownResidue_plus_coefficient', '(`BKWCrownResidue.plus_coefficient, #[localName `BKWCrownResidue.plus_quotient, localName `BKWCrownPlusPower.factor, localName `BKWCrownResidue.lift_congruence])', '(`BKWCrownPlusPower.factor, #[localName `BKWCrownResidue.plus_quotient])', 'BKWCrownPlusPower.factor', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownPlusPower.factor, MathPapers.Combinatorics.BKWCrownResidue.plus_quotient')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_residue_WrongFive', 'import MathPapers.Combinatorics.BKWCrownResidue\nexample : (2880 : ℤ) % 25 = 20 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_residue_WrongFour', 'import MathPapers.Combinatorics.BKWCrownResidue\nexample : (48 : ℤ) % 9 = 6 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_residue_WrongThree', 'import MathPapers.Combinatorics.BKWCrownResidue\nexample : (-6 : ℤ) % 9 = 6 := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownResidue.prime_coefficient', 'BKWCrownResidue.audit_weaker_prime', 'BKWCrownExactPrime.exact_power'), ('BKWCrownResidue.plus_coefficient', 'BKWCrownResidue.audit_weaker_plus', 'BKWCrownPlusPower.exact_power')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_residue_' + weak.split(".")[-1], wrapper, 'bkw_crown_residue uses a different colouring route:'))
    for root, weak, wrong in (('ACKBinaryExact.exact_threshold', 'ACKBinaryExact.exact_threshold_audit', 'BKWSquareBadLists.cannot_split'), ('ACKBinaryDeficit.seventeen', 'ACKBinaryDeficit.seventeen_audit', 'BKWSquareBadLists.padded_failure'), ('ACKBinaryPositive.joined', 'ACKBinaryPositive.joined_audit', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('ack_binary_deficit_' + weak.split(".")[-1], wrapper, 'ack_binary_deficit uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_divisor_BKWCrownDivisorAction_invariant', '(`BKWCrownDivisorAction.invariant, #[localName `BKWCrownDivisorAction.move, `Equiv.Perm.sign_permCongr])', '(`BKWCrownDivisorAction.parity, #[localName `BKWCrownDivisorAction.move])', 'BKWCrownDivisorAction.parity', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorAction.parity, MathPapers.Combinatorics.BKWCrownDivisorAction.move'), ('bkw_crown_divisor_BKWCrownDivisorAction_sum_fixed', '(`BKWCrownDivisorAction.sum_fixed, #[localName `BKWCrownOrbit.fixed_weight, localName `BKWCrownDivisorAction.invariant])', '(`BKWCrownDivisorAction.parity, #[localName `BKWCrownOrbit.fixed_weight])', 'BKWCrownDivisorAction.parity', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorAction.parity, MathPapers.Combinatorics.BKWCrownOrbit.fixed_weight'), ('bkw_crown_divisor_BKWCrownDivisorTwist_boundary', '(`BKWCrownDivisorTwist.boundary, #[localName `BKWCrownDivisorAction.covar])', '(`BKWCrownDivisorAction.shift, #[localName `BKWCrownDivisorAction.covar])', 'BKWCrownDivisorAction.shift', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorAction.shift, MathPapers.Combinatorics.BKWCrownDivisorAction.covar'), ('bkw_crown_divisor_BKWCrownDivisorTwist_col_shift', '(`BKWCrownDivisorTwist.col_shift, #[localName `BKWCrownDivisorTwist.boundary, localName `BKWCrownDivisorAction.shift])', '(`BKWCrownDivisorTwist.table, #[localName `BKWCrownDivisorTwist.boundary])', 'BKWCrownDivisorTwist.table', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorTwist.table, MathPapers.Combinatorics.BKWCrownDivisorTwist.boundary'), ('bkw_crown_divisor_BKWCrownDivisorTwist_untwist', '(`BKWCrownDivisorTwist.untwist, #[localName `BKWCrownDivisorTwist.twist, localName `BKWCrownDivisorTwist.columns])', '(`BKWCrownDivisorTwist.table, #[localName `BKWCrownDivisorTwist.twist])', 'BKWCrownDivisorTwist.table', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorTwist.table, MathPapers.Combinatorics.BKWCrownDivisorTwist.twist'), ('bkw_crown_divisor_BKWCrownDivisorTwist_col_sign', '(`BKWCrownDivisorTwist.col_sign, #[localName `BKWCrownDivisorTwist.col_shift, `Equiv.Perm.sign_sumCongr, localName `BKWCrownFixed.even_translation])', '(`BKWCrownDivisorTwist.columns, #[localName `BKWCrownDivisorTwist.col_shift])', 'BKWCrownDivisorTwist.columns', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorTwist.columns, MathPapers.Combinatorics.BKWCrownDivisorTwist.col_shift'), ('bkw_crown_divisor_BKWCrownDivisorTwist_row_sign', '(`BKWCrownDivisorTwist.row_sign, #[`Equiv.Perm.sign_sumCongr, localName `BKWCrownDivisorTwist.columns])', '(`BKWCrownDivisorTwist.columns, #[`Equiv.Perm.sign_sumCongr])', 'BKWCrownDivisorTwist.columns', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorTwist.columns, Equiv.Perm.sign_sumCongr'), ('bkw_crown_divisor_BKWCrownDivisorTwist_sign_twist', '(`BKWCrownDivisorTwist.sign_twist, #[localName `BKWCrownDivisorTwist.row_sign, localName `BKWCrownDivisorTwist.col_sign])', '(`BKWCrownDivisorTwist.columns, #[localName `BKWCrownDivisorTwist.row_sign])', 'BKWCrownDivisorTwist.columns', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorTwist.columns, MathPapers.Combinatorics.BKWCrownDivisorTwist.row_sign'), ('bkw_crown_divisor_BKWCrownDivisorCancel_moved', '(`BKWCrownDivisorCancel.moved, #[localName `BKWCrownDivisorTwist.twist, `Equiv.swap_apply_left])', '(`BKWCrownDivisorTwist.columns, #[localName `BKWCrownDivisorTwist.twist])', 'BKWCrownDivisorTwist.columns', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorTwist.columns, MathPapers.Combinatorics.BKWCrownDivisorTwist.twist'), ('bkw_crown_divisor_BKWCrownDivisorCancel_opposite', '(`BKWCrownDivisorCancel.opposite, #[localName `BKWCrownDivisorTwist.sign_twist, localName `BKWCrownDivisorCancel.unit_two, `Equiv.Perm.sign_swap])', '(`BKWCrownDivisorCancel.unit_two, #[localName `BKWCrownDivisorTwist.sign_twist])', 'BKWCrownDivisorCancel.unit_two', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorCancel.unit_two, MathPapers.Combinatorics.BKWCrownDivisorTwist.sign_twist'), ('bkw_crown_divisor_BKWCrownDivisorCancel_cancel', '(`BKWCrownDivisorCancel.cancel, #[localName `BKWCrownDivisorCancel.opposite, localName `BKWCrownDivisorCancel.moved, localName `BKWCrownDivisorTwist.untwist, `Finset.sum_involution])', '(`BKWCrownDivisorTwist.columns, #[localName `BKWCrownDivisorCancel.opposite])', 'BKWCrownDivisorTwist.columns', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorTwist.columns, MathPapers.Combinatorics.BKWCrownDivisorCancel.opposite'), ('bkw_crown_divisor_BKWCrownDivisorCancel_transport_sign', '(`BKWCrownDivisorCancel.transport_sign, #[`Equiv.Perm.sign_permCongr, localName `BKWCrownDivisorCancel.transport])', '(`BKWCrownDivisorCancel.transport, #[`Equiv.Perm.sign_permCongr])', 'BKWCrownDivisorCancel.transport', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorCancel.transport, Equiv.Perm.sign_permCongr'), ('bkw_crown_divisor_BKWCrownDivisorCancel_excess_zero', '(`BKWCrownDivisorCancel.excess_zero, #[localName `BKWCrownDivisorAction.sum_fixed, localName `BKWCrownDivisorCancel.cancel, localName `BKWCrownDivisorCancel.transport_sign])', '(`BKWCrownDivisorCancel.transport, #[localName `BKWCrownDivisorAction.sum_fixed])', 'BKWCrownDivisorCancel.transport', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorCancel.transport, MathPapers.Combinatorics.BKWCrownDivisorAction.sum_fixed'), ('bkw_crown_divisor_BKWCrownDivisorCancel_excess_dvd', '(`BKWCrownDivisorCancel.excess_dvd, #[localName `BKWCrownDivisorCancel.excess_zero, `ZMod.intCast_zmod_eq_zero_iff_dvd])', '(`BKWCrownGeneralCoefficient.excess, #[localName `BKWCrownDivisorCancel.excess_zero])', 'BKWCrownGeneralCoefficient.excess', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.excess, MathPapers.Combinatorics.BKWCrownDivisorCancel.excess_zero'), ('bkw_crown_divisor_BKWCrownDivisorThree_positive', '(`BKWCrownDivisorThree.positive, #[localName `BKWCrownDivisorThree.symmetry, localName `BKWLatinSign.sign])', '(`BKWCrownDivisorThree.table, #[localName `BKWCrownDivisorThree.symmetry])', 'BKWCrownDivisorThree.table', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorThree.table, MathPapers.Combinatorics.BKWCrownDivisorThree.symmetry'), ('bkw_crown_divisor_BKWCrownDivisorThree_signed_sum', '(`BKWCrownDivisorThree.signed_sum, #[localName `BKWCrownDivisorThree.unique, localName `BKWCrownDivisorThree.positive])', '(`BKWCrownDivisorThree.model, #[localName `BKWCrownDivisorThree.unique])', 'BKWCrownDivisorThree.model', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorThree.model, MathPapers.Combinatorics.BKWCrownDivisorThree.unique'), ('bkw_crown_divisor_BKWCrownDivisorThree_coefficient', '(`BKWCrownDivisorThree.coefficient, #[localName `BKWCrownDivisorThree.signed_sum, localName `BKWCrownExact.exact_coefficient])', '(`BKWCrownDivisorThree.table, #[localName `BKWCrownDivisorThree.signed_sum])', 'BKWCrownDivisorThree.table', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorThree.table, MathPapers.Combinatorics.BKWCrownDivisorThree.signed_sum'), ('bkw_crown_divisor_BKWCrownDivisor_square_of_excess', '(`BKWCrownDivisor.square_of_excess, #[localName `BKWCrownExact.exact_coefficient, `Nat.dvd_factorial])', '(`BKWCrownGeneralCoefficient.excess, #[localName `BKWCrownExact.exact_coefficient])', 'BKWCrownGeneralCoefficient.excess', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.excess, MathPapers.Combinatorics.BKWCrownExact.exact_coefficient'), ('bkw_crown_divisor_BKWCrownDivisor_square_of_gap', '(`BKWCrownDivisor.square_of_gap, #[localName `BKWCrownDivisorCancel.excess_dvd, localName `BKWCrownDivisor.square_of_excess])', '(`BKWCrownGeneralCoefficient.excess, #[localName `BKWCrownDivisorCancel.excess_dvd])', 'BKWCrownGeneralCoefficient.excess', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownGeneralCoefficient.excess, MathPapers.Combinatorics.BKWCrownDivisorCancel.excess_dvd'), ('bkw_crown_divisor_BKWCrownDivisor_necessary', '(`BKWCrownDivisor.necessary, #[localName `BKWCrownDivisorThree.coefficient, localName `BKWCrownExactPrime.exact_power, localName `BKWCrownPlusPower.exact_power])', '(`BKWCrownDivisorThree.unique, #[localName `BKWCrownDivisorThree.coefficient])', 'BKWCrownDivisorThree.unique', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorThree.unique, MathPapers.Combinatorics.BKWCrownDivisorThree.coefficient'), ('bkw_crown_divisor_BKWCrownDivisor_sufficient', '(`BKWCrownDivisor.sufficient, #[localName `BKWCrownDivisorCancel.excess_dvd, localName `BKWCrownBoundary.excess_two])', '(`BKWCrownBoundary.excess_two, #[localName `BKWCrownDivisorCancel.excess_dvd])', 'BKWCrownBoundary.excess_two', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownBoundary.excess_two, MathPapers.Combinatorics.BKWCrownDivisorCancel.excess_dvd'), ('bkw_crown_divisor_BKWCrownDivisor_signed_iff', '(`BKWCrownDivisor.signed_iff, #[localName `BKWCrownDivisor.necessary, localName `BKWCrownDivisor.square_of_excess, localName `BKWCrownDivisor.sufficient])', '(`BKWCrownDivisorThree.unique, #[localName `BKWCrownDivisor.necessary])', 'BKWCrownDivisorThree.unique', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorThree.unique, MathPapers.Combinatorics.BKWCrownDivisor.necessary'), ('bkw_crown_divisor_BKWCrownDivisor_square_iff', '(`BKWCrownDivisor.square_iff, #[localName `BKWCrownDivisor.necessary, localName `BKWCrownDivisor.square_of_excess, localName `BKWCrownDivisor.sufficient])', '(`BKWCrownDivisorThree.unique, #[localName `BKWCrownDivisor.necessary])', 'BKWCrownDivisorThree.unique', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorThree.unique, MathPapers.Combinatorics.BKWCrownDivisor.necessary'), ('bkw_crown_divisor_BKWCrownDivisor_square_iff_signed', '(`BKWCrownDivisor.square_iff_signed, #[localName `BKWCrownDivisor.signed_iff, localName `BKWCrownDivisor.square_iff])', '(`BKWCrownDivisorThree.unique, #[localName `BKWCrownDivisor.signed_iff])', 'BKWCrownDivisorThree.unique', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisorThree.unique, MathPapers.Combinatorics.BKWCrownDivisor.signed_iff'), ('bkw_crown_divisor_BKWCrownDivisor_residue', '(`BKWCrownDivisor.residue, #[localName `BKWCrownDivisor.square_of_gap, localName `BKWCrownBoundary.coefficient_two, localName `BKWCrownDivisorThree.coefficient, localName `BKWCrownResidue.prime_coefficient, localName `BKWCrownResidue.plus_coefficient])', '(`BKWCrownDivisor.remainder, #[localName `BKWCrownDivisor.square_of_gap])', 'BKWCrownDivisor.remainder', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownDivisor.remainder, MathPapers.Combinatorics.BKWCrownDivisor.square_of_gap')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_divisor_Gap', 'import MathPapers.Combinatorics.BKWCrownDivisor\nopen MathPapers.Combinatorics.BKWCrownDivisor\nexample : remainder 5 7 = 5 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_divisor_Prolonged', 'import MathPapers.Combinatorics.BKWCrownDivisor\nopen MathPapers.Combinatorics.BKWCrownDivisor\nexample : remainder 5 6 = 5 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_divisor_ThreeEven', 'import MathPapers.Combinatorics.BKWCrownDivisor\nopen MathPapers.Combinatorics.BKWCrownDivisor\nexample : remainder 2 3 = 0 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_divisor_TwoException', 'import MathPapers.Combinatorics.BKWCrownDivisor\nopen MathPapers.Combinatorics.BKWCrownDivisor\nexample : remainder 2 2 = 2 := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownDivisor.square_iff', 'BKWCrownDivisor.audit_existing_bound', 'BKWSectionSeven.theorem_C'), ('BKWCrownDivisorCancel.excess_zero', 'BKWCrownDivisorCancel.audit_colouring', 'BKWCrownGeneralLists.lists')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_divisor_' + weak.split(".")[-1], wrapper, 'bkw_crown_divisor uses a different colouring route:'))
    for root, weak, wrong in (('BKWHostFour.lists4', 'BKWHostFour.audit_C', 'BKWSectionSeven.theorem_C'), ('BKWHostFour.coefficient_value', 'BKWHostFour.audit_bad', 'BKWSquareBadLists.padded_failure')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_host_four_' + weak.split(".")[-1], wrapper, 'bkw_host_four uses a different colouring route:'))
    for root, weak, wrong in (('BKWTenFinal.mixed', 'BKWTenFinal.mixed_audit', 'BKWSectionSeven.theorem_C'), ('BKWTenFinalCore.necessary', 'BKWTenFinalCore.necessary_audit', 'BKWSquareBadLists.padded_failure'), ('BKWTenFinal.solve_correct', 'BKWTenFinal.solve_correct_audit', 'BKWSquareBadLists.explicit_bad')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_ten_final_' + weak.split(".")[-1], wrapper, 'bkw_ten_final uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_host_BKWCrownHostEmbedding_join_bijective', '(`BKWCrownHostEmbedding.join_bijective, #[localName `BKWCrownHostEmbedding.side_of, localName `BKWCrownHostEmbedding.join])', '(`BKWCrownHostEmbedding.join, #[localName `BKWCrownHostEmbedding.side_of])', 'BKWCrownHostEmbedding.join', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostEmbedding.join, MathPapers.Combinatorics.BKWCrownHostEmbedding.side_of'), ('bkw_crown_host_BKWCrownHostEmbedding_embed', '(`BKWCrownHostEmbedding.embed, #[localName `BKWCrownHostEmbedding.join_bijective, localName `BKWCrownGeneralGraph.cross_iff, localName `BKWCrownHostEmbedding.MissingMatching])', '(`BKWCrownHostEmbedding.join, #[localName `BKWCrownHostEmbedding.join_bijective])', 'BKWCrownHostEmbedding.join', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostEmbedding.join, MathPapers.Combinatorics.BKWCrownHostEmbedding.join_bijective'), ('bkw_crown_host_BKWCrownHostEmbedding_restrict', '(`BKWCrownHostEmbedding.restrict, #[localName `BKWCrownHostEmbedding.embed, localName `BKWCubicSubgraph.subgraph, localName `BKWCubicSubgraph.rows])', '(`BKWCrownHostEmbedding.MissingMatching, #[localName `BKWCrownHostEmbedding.embed])', 'BKWCrownHostEmbedding.MissingMatching', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostEmbedding.MissingMatching, MathPapers.Combinatorics.BKWCrownHostEmbedding.embed'), ('bkw_crown_host_BKWCrownHostRegular_degree_sum', '(`BKWCrownHostRegular.degree_sum, #[localName `BKWCubicShores.shore_degree_sum])', '(`BKWCrownHostRegular.Regular, #[localName `BKWCubicShores.shore_degree_sum])', 'BKWCrownHostRegular.Regular', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostRegular.Regular, MathPapers.Combinatorics.BKWCubicShores.shore_degree_sum'), ('bkw_crown_host_BKWCrownHostRegular_balanced', '(`BKWCrownHostRegular.balanced, #[localName `BKWCrownHostRegular.degree_sum, localName `BKWBalancedOrder.shore_sum])', '(`BKWCrownHostRegular.Regular, #[localName `BKWCrownHostRegular.degree_sum])', 'BKWCrownHostRegular.Regular', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostRegular.Regular, MathPapers.Combinatorics.BKWCrownHostRegular.degree_sum'), ('bkw_crown_host_BKWCrownHostRegular_unique_missing', '(`BKWCrownHostRegular.unique_missing, #[localName `BKWEightConfigurations.neighbor_count, localName `BKWCubicTableIndex.key_simple, `Finset.card_sdiff])', '(`BKWCrownHostRegular.Regular, #[localName `BKWEightConfigurations.neighbor_count])', 'BKWCrownHostRegular.Regular', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostRegular.Regular, MathPapers.Combinatorics.BKWEightConfigurations.neighbor_count'), ('bkw_crown_host_BKWCrownHostRegular_partition', '(`BKWCrownHostRegular.partition, #[localName `BKWCrownHostRegular.balanced, localName `BKWCrownHostRegular.degree_sum])', '(`BKWCrownHostRegular.Regular, #[localName `BKWCrownHostRegular.balanced])', 'BKWCrownHostRegular.Regular', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostRegular.Regular, MathPapers.Combinatorics.BKWCrownHostRegular.balanced'), ('bkw_crown_host_BKWCrownHostRegular_matching', '(`BKWCrownHostRegular.matching, #[localName `BKWCrownHostRegular.unique_missing, localName `BKWVertexGraph.swap])', '(`BKWCrownHostRegular.Regular, #[localName `BKWCrownHostRegular.unique_missing])', 'BKWCrownHostRegular.Regular', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostRegular.Regular, MathPapers.Combinatorics.BKWCrownHostRegular.unique_missing'), ('bkw_crown_host_BKWCrownHost_host', '(`BKWCrownHost.host, #[localName `BKWCrownGeneralLists.lists, localName `BKWCrownPlusLists.lists, localName `BKWCrownBoundary.small])', '(`BKWCrownHost.budget, #[localName `BKWCrownGeneralLists.lists])', 'BKWCrownHost.budget', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHost.budget, MathPapers.Combinatorics.BKWCrownGeneralLists.lists'), ('bkw_crown_host_BKWCrownHost_upper', '(`BKWCrownHost.upper, #[localName `BKWCrownHost.host, localName `BKWCrownHostEmbedding.restrict])', '(`BKWCrownHost.budget, #[localName `BKWCrownHost.host])', 'BKWCrownHost.budget', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHost.budget, MathPapers.Combinatorics.BKWCrownHost.host'), ('bkw_crown_host_BKWCrownHost_upper_of_excess', '(`BKWCrownHost.upper_of_excess, #[localName `BKWCrownGeneralLists.lists_of_excess, localName `BKWCrownHostEmbedding.restrict])', '(`BKWCrownHostEmbedding.MissingMatching, #[localName `BKWCrownGeneralLists.lists_of_excess])', 'BKWCrownHostEmbedding.MissingMatching', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostEmbedding.MissingMatching, MathPapers.Combinatorics.BKWCrownGeneralLists.lists_of_excess'), ('bkw_crown_host_BKWCrownHost_one_lower', '(`BKWCrownHost.one_lower, #[localName `BKWForestBundles.bundle_lower, localName `BKWForestBundles.ordinary_of_lists])', '(`BKWForestBundles.bundle, #[localName `BKWForestBundles.bundle_lower])', 'BKWForestBundles.bundle', 'Alon route omits required helper: MathPapers.Combinatorics.BKWForestBundles.bundle, MathPapers.Combinatorics.BKWForestBundles.bundle_lower'), ('bkw_crown_host_BKWCrownHost_lower', '(`BKWCrownHost.lower, #[localName `BKWCrownHost.one_lower, localName `BKWSevenChoice.total_lower, localName `BKWForestBundles.star_lower])', '(`BKWCrownHost.budget, #[localName `BKWCrownHost.one_lower])', 'BKWCrownHost.budget', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHost.budget, MathPapers.Combinatorics.BKWCrownHost.one_lower'), ('bkw_crown_host_BKWCrownHost_exact_matching', '(`BKWCrownHost.exact_matching, #[localName `BKWCrownHost.upper, localName `BKWCrownHost.lower])', '(`BKWCrownHost.budget, #[localName `BKWCrownHost.upper])', 'BKWCrownHost.budget', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHost.budget, MathPapers.Combinatorics.BKWCrownHost.upper'), ('bkw_crown_host_BKWCrownHost_mixed_matching', '(`BKWCrownHost.mixed_matching, #[localName `BKWCrownHost.upper, localName `BKWCrownBoundary.small_conjecture_C, localName `BKWCrownHostEmbedding.restrict])', '(`BKWCrownHost.budget, #[localName `BKWCrownHost.upper])', 'BKWCrownHost.budget', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHost.budget, MathPapers.Combinatorics.BKWCrownHost.upper'), ('bkw_crown_host_BKWCrownHost_exact_regular', '(`BKWCrownHost.exact_regular, #[localName `BKWCrownHost.exact_matching, localName `BKWCrownHostRegular.partition, localName `BKWCrownHostRegular.matching, localName `BKWCrownHostRegular.maximum])', '(`BKWCrownHostRegular.Regular, #[localName `BKWCrownHost.exact_matching])', 'BKWCrownHostRegular.Regular', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostRegular.Regular, MathPapers.Combinatorics.BKWCrownHost.exact_matching'), ('bkw_crown_host_BKWCrownHost_regular_conjecture_C', '(`BKWCrownHost.regular_conjecture_C, #[localName `BKWCrownHost.mixed_matching, localName `BKWCrownHostRegular.partition, localName `BKWCrownHostRegular.matching, localName `BKWCrownHostRegular.maximum])', '(`BKWCrownHostRegular.Regular, #[localName `BKWCrownHost.mixed_matching])', 'BKWCrownHostRegular.Regular', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostRegular.Regular, MathPapers.Combinatorics.BKWCrownHost.mixed_matching'), ('bkw_crown_host_BKWCrownHostExamples_path_exact', '(`BKWCrownHostExamples.path_exact, #[localName `BKWCrownHost.exact_matching, localName `BKWCrownHostExamples.path_simple, localName `BKWCrownHostExamples.path_matching])', '(`BKWCrownHostExamples.path, #[localName `BKWCrownHost.exact_matching])', 'BKWCrownHostExamples.path', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostExamples.path, MathPapers.Combinatorics.BKWCrownHost.exact_matching'), ('bkw_crown_host_BKWCrownHostExamples_no_matching', '(`BKWCrownHostExamples.no_matching, #[localName `BKWCrownHostEmbedding.MissingMatching, localName `BKWCubicSplit.graph])', '(`BKWCrownHostExamples.splitSide, #[localName `BKWCrownHostEmbedding.MissingMatching])', 'BKWCrownHostExamples.splitSide', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostExamples.splitSide, MathPapers.Combinatorics.BKWCrownHostEmbedding.MissingMatching'), ('bkw_crown_host_BKWCrownHostExamples_small_regular', '(`BKWCrownHostExamples.small_regular, #[localName `BKWCrownHost.exact_regular])', '(`BKWCrownHostRegular.Regular, #[localName `BKWCrownHost.exact_regular])', 'BKWCrownHostRegular.Regular', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHostRegular.Regular, MathPapers.Combinatorics.BKWCrownHost.exact_regular')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_host_PathRegular', 'import MathPapers.Combinatorics.BKWCrownHostExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownHost\nexample : (BKWCut.star BKWCrownHostExamples.path 1).card = 2 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_host_SplitNonedge', 'import MathPapers.Combinatorics.BKWCrownHostExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownHost\nexample : ¬ BKWVertexGraph.linked BKWCubicSplit.graph 0 6 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_host_WrongOne', 'import MathPapers.Combinatorics.BKWCrownHostExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownHost\nexample : budget 1 = 2 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_host_WrongZero', 'import MathPapers.Combinatorics.BKWCrownHostExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownHost\nexample : budget 0 = 0 := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownHost.exact_regular', 'BKWCrownHost.audit_existing_bound', 'BKWSectionSeven.theorem_C'), ('BKWCrownHost.upper', 'BKWCrownHost.audit_small_host', 'BKWCubicSplit.lists')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_host_' + weak.split(".")[-1], wrapper, 'bkw_crown_host uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_hall_BKWCrownHall_outside', '(`BKWCrownHall.outside, #[localName `BKWCrownHall.mem_missing, localName `BKWCrownHall.Rectangle])', '(`BKWCrownHall.missing, #[localName `BKWCrownHall.mem_missing])', 'BKWCrownHall.missing', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.missing, MathPapers.Combinatorics.BKWCrownHall.mem_missing'), ('bkw_crown_hall_BKWCrownHall_into_hall', '(`BKWCrownHall.into_hall, #[localName `BKWCrownHall.outside, `Finset.card_sdiff])', '(`BKWCrownHall.missing, #[localName `BKWCrownHall.outside])', 'BKWCrownHall.missing', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.missing, MathPapers.Combinatorics.BKWCrownHall.outside'), ('bkw_crown_hall_BKWCrownHall_matching', "(`BKWCrownHall.matching, #[localName `BKWCrownHall.into_hall, `Finset.all_card_le_biUnion_card_iff_existsInjective'])", '(`BKWCrownHall.missing, #[localName `BKWCrownHall.into_hall])', 'BKWCrownHall.missing', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.missing, MathPapers.Combinatorics.BKWCrownHall.into_hall'), ('bkw_crown_hall_BKWCrownHall_no_large', '(`BKWCrownHall.no_large, #[`Finset.card_union_of_disjoint, `Finset.card_image_of_injective])', '(`BKWCrownHall.missing, #[`Finset.card_union_of_disjoint])', 'BKWCrownHall.missing', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.missing, Finset.card_union_of_disjoint'), ('bkw_crown_hall_BKWCrownHall_matching_iff', '(`BKWCrownHall.matching_iff, #[localName `BKWCrownHall.no_large, localName `BKWCrownHall.matching])', '(`BKWCrownHall.missing, #[localName `BKWCrownHall.no_large])', 'BKWCrownHall.missing', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.missing, MathPapers.Combinatorics.BKWCrownHall.no_large'), ('bkw_crown_hall_BKWCrownHall_exact_no_large', '(`BKWCrownHall.exact_no_large, #[localName `BKWCrownHall.matching_iff, localName `BKWCrownHost.exact_matching])', '(`BKWCrownHall.Rectangle, #[localName `BKWCrownHall.matching_iff])', 'BKWCrownHall.Rectangle', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.Rectangle, MathPapers.Combinatorics.BKWCrownHall.matching_iff'), ('bkw_crown_hall_BKWCrownHall_mixed_no_large', '(`BKWCrownHall.mixed_no_large, #[localName `BKWCrownHall.matching_iff, localName `BKWCrownHost.mixed_matching])', '(`BKWCrownHall.Rectangle, #[localName `BKWCrownHall.matching_iff])', 'BKWCrownHall.Rectangle', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.Rectangle, MathPapers.Combinatorics.BKWCrownHall.matching_iff'), ('bkw_crown_hall_BKWCrownHallCommon_common_one', '(`BKWCrownHallCommon.common_one, #[localName `BKWCrownHallCommon.CommonBound, `Finset.card_le_one])', '(`BKWCrownHallCommon.NoFour, #[localName `BKWCrownHallCommon.CommonBound])', 'BKWCrownHallCommon.NoFour', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHallCommon.NoFour, MathPapers.Combinatorics.BKWCrownHallCommon.CommonBound'), ('bkw_crown_hall_BKWCrownHallCommon_degree_bound', '(`BKWCrownHallCommon.degree_bound, #[localName `BKWTotalColoring.neighbor_degree, `Finset.card_image_of_injective])', '(`BKWCrownHall.missing, #[localName `BKWTotalColoring.neighbor_degree])', 'BKWCrownHall.missing', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.missing, MathPapers.Combinatorics.BKWTotalColoring.neighbor_degree'), ('bkw_crown_hall_BKWCrownHallCommon_common_bound', '(`BKWCrownHallCommon.common_bound, #[`Finset.one_lt_card, `Finset.card_image_of_injective])', '(`BKWCrownHallCommon.CommonBound, #[`Finset.one_lt_card])', 'BKWCrownHallCommon.CommonBound', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHallCommon.CommonBound, Finset.one_lt_card'), ('bkw_crown_hall_BKWCrownHallCommon_no_large_of_common', '(`BKWCrownHallCommon.no_large_of_common, #[localName `BKWCrownHallCommon.common_bound, localName `BKWCrownHallCommon.degree_bound])', '(`BKWCrownHall.Rectangle, #[localName `BKWCrownHallCommon.common_bound])', 'BKWCrownHall.Rectangle', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.Rectangle, MathPapers.Combinatorics.BKWCrownHallCommon.common_bound'), ('bkw_crown_hall_BKWCrownHallCommon_no_large_of_no_four', '(`BKWCrownHallCommon.no_large_of_no_four, #[localName `BKWCrownHallCommon.no_large_of_common, localName `BKWCrownHallCommon.common_one])', '(`BKWCrownHallCommon.NoFour, #[localName `BKWCrownHallCommon.no_large_of_common])', 'BKWCrownHallCommon.NoFour', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHallCommon.NoFour, MathPapers.Combinatorics.BKWCrownHallCommon.no_large_of_common'), ('bkw_crown_hall_BKWCrownHallCommon_exact_common', '(`BKWCrownHallCommon.exact_common, #[localName `BKWCrownHallCommon.no_large_of_common, localName `BKWCrownHall.exact_no_large])', '(`BKWCrownHallCommon.CommonBound, #[localName `BKWCrownHallCommon.no_large_of_common])', 'BKWCrownHallCommon.CommonBound', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHallCommon.CommonBound, MathPapers.Combinatorics.BKWCrownHallCommon.no_large_of_common'), ('bkw_crown_hall_BKWCrownHallCommon_exact_no_four', '(`BKWCrownHallCommon.exact_no_four, #[localName `BKWCrownHallCommon.no_large_of_no_four, localName `BKWCrownHall.exact_no_large])', '(`BKWCrownHallCommon.NoFour, #[localName `BKWCrownHallCommon.no_large_of_no_four])', 'BKWCrownHallCommon.NoFour', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHallCommon.NoFour, MathPapers.Combinatorics.BKWCrownHallCommon.no_large_of_no_four'), ('bkw_crown_hall_BKWCrownHallCommon_mixed_no_four', '(`BKWCrownHallCommon.mixed_no_four, #[localName `BKWCrownHallCommon.no_large_of_no_four, localName `BKWCrownHall.mixed_no_large])', '(`BKWCrownHallCommon.NoFour, #[localName `BKWCrownHallCommon.no_large_of_no_four])', 'BKWCrownHallCommon.NoFour', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHallCommon.NoFour, MathPapers.Combinatorics.BKWCrownHallCommon.no_large_of_no_four'), ('bkw_crown_hall_BKWCrownHallSparse_area', '(`BKWCrownHallSparse.area, #[localName `BKWCubicShores.shore_degree_sum, localName `BKWTotalColoring.neighbor_degree])', '(`BKWCrownHall.Rectangle, #[localName `BKWCubicShores.shore_degree_sum])', 'BKWCrownHall.Rectangle', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.Rectangle, MathPapers.Combinatorics.BKWCubicShores.shore_degree_sum'), ('bkw_crown_hall_BKWCrownHallSparse_no_large_sparse', '(`BKWCrownHallSparse.no_large_sparse, #[localName `BKWCrownHallSparse.area, localName `BKWCrownHallCommon.degree_bound])', '(`BKWCrownHall.Rectangle, #[localName `BKWCrownHallSparse.area])', 'BKWCrownHall.Rectangle', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.Rectangle, MathPapers.Combinatorics.BKWCrownHallSparse.area'), ('bkw_crown_hall_BKWCrownHallSparse_exact_sparse', '(`BKWCrownHallSparse.exact_sparse, #[localName `BKWCrownHallSparse.no_large_sparse, localName `BKWCrownHall.exact_no_large])', '(`BKWCrownHall.Rectangle, #[localName `BKWCrownHallSparse.no_large_sparse])', 'BKWCrownHall.Rectangle', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.Rectangle, MathPapers.Combinatorics.BKWCrownHallSparse.no_large_sparse'), ('bkw_crown_hall_BKWCrownHallSparse_mixed_sparse', '(`BKWCrownHallSparse.mixed_sparse, #[localName `BKWCrownHallSparse.no_large_sparse, localName `BKWCrownHall.mixed_no_large])', '(`BKWCrownHall.Rectangle, #[localName `BKWCrownHallSparse.no_large_sparse])', 'BKWCrownHall.Rectangle', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHall.Rectangle, MathPapers.Combinatorics.BKWCrownHallSparse.no_large_sparse'), ('bkw_crown_hall_BKWCrownHallSparse_tight', '(`BKWCrownHallSparse.tight, #[localName `BKWCrownHall.no_large, localName `BKWCrownHallSparse.obstruction, localName `BKWCrownHostExamples.side])', '(`BKWCrownHallSparse.obstruction, #[localName `BKWCrownHall.no_large])', 'BKWCrownHallSparse.obstruction', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownHallSparse.obstruction, MathPapers.Combinatorics.BKWCrownHall.no_large')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_hall_NoRectangle', 'import MathPapers.Combinatorics.BKWCrownHallSparse\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownHallSparse\nexample : ¬ BKWVertexGraph.linked obstruction 1 4 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_hall_PathCommon', 'import MathPapers.Combinatorics.BKWCrownHallSparse\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownHallSparse\nexample : (BKWVertexGraph.nbr BKWCrownHostExamples.path Finset.univ 0 ∩ BKWVertexGraph.nbr BKWCrownHostExamples.path Finset.univ 2).card = 2 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_hall_WrongDegree', 'import MathPapers.Combinatorics.BKWCrownHallSparse\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownHallSparse\nexample : BKWShannon.maxDegree obstruction = 3 := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownHall.exact_no_large', 'BKWCrownHall.audit_existing_bound', 'BKWSectionSeven.theorem_C'), ('BKWCrownHallCommon.exact_no_four', 'BKWCrownHallCommon.audit_regular', 'BKWCrownHost.exact_regular')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_hall_' + weak.split(".")[-1], wrapper, 'bkw_crown_hall uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_core_BKWCrownCoreLeaf_vertex_bound', '(`BKWCrownCoreLeaf.vertex_bound, #[localName `BKWForestBundles.mem_bundle, localName `BKWCoreLeaf.other_mem, localName `BKWSevenAlternator.reverse_end])', '(`BKWCrownCoreLeaf.Reserve, #[localName `BKWForestBundles.mem_bundle])', 'BKWCrownCoreLeaf.Reserve', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreLeaf.Reserve, MathPapers.Combinatorics.BKWForestBundles.mem_bundle'), ('bkw_crown_core_BKWCrownCoreLeaf_scan_edges', '(`BKWCrownCoreLeaf.scan_edges, #[localName `BKWCoreLeaf.edge_room, localName `BKWSevenPaint.extend, localName `BKWCoreLeaf.step_stage])', '(`BKWCrownCoreLeaf.vertex_bound, #[localName `BKWCoreLeaf.edge_room])', 'BKWCrownCoreLeaf.vertex_bound', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreLeaf.vertex_bound, MathPapers.Combinatorics.BKWCoreLeaf.edge_room'), ('bkw_crown_core_BKWCrownCoreLeaf_add_leaf', '(`BKWCrownCoreLeaf.add_leaf, #[localName `BKWCrownCoreLeaf.vertex_bound, localName `BKWCrownCoreLeaf.scan_edges, localName `BKWSevenPaint.extend])', '(`BKWCrownCoreLeaf.scan_edges, #[localName `BKWCrownCoreLeaf.vertex_bound])', 'BKWCrownCoreLeaf.scan_edges', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreLeaf.scan_edges, MathPapers.Combinatorics.BKWCrownCoreLeaf.vertex_bound'), ('bkw_crown_core_BKWCrownCoreLeaf_restore_uniform', '(`BKWCrownCoreLeaf.restore_uniform, #[localName `BKWCrownCoreLeaf.add_leaf, localName `BKWForestRank.picked, localName `BKWCoreSets.active_mono])', '(`BKWCrownCoreLeaf.scan_edges, #[localName `BKWCrownCoreLeaf.add_leaf])', 'BKWCrownCoreLeaf.scan_edges', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreLeaf.scan_edges, MathPapers.Combinatorics.BKWCrownCoreLeaf.add_leaf'), ('bkw_crown_core_BKWCrownCoreTransfer_solve_uniform', '(`BKWCrownCoreTransfer.solve_uniform, #[localName `BKWCrownCoreLeaf.restore_uniform, localName `BKWCoreInduced.seed_valid, localName `BKWTheoremSeven.total_result, localName `BKWTheoremSeven.decode_full, localName `BKWCoreInduced.seed_get])', '(`BKWCrownCoreLeaf.add_leaf, #[localName `BKWCrownCoreLeaf.restore_uniform])', 'BKWCrownCoreLeaf.add_leaf', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreLeaf.add_leaf, MathPapers.Combinatorics.BKWCrownCoreLeaf.restore_uniform'), ('bkw_crown_core_BKWCrownCoreTransfer_lift_uniform', '(`BKWCrownCoreTransfer.lift_uniform, #[localName `BKWCrownCoreTransfer.solve_uniform])', '(`BKWCrownCoreLeaf.restore_uniform, #[localName `BKWCrownCoreTransfer.solve_uniform])', 'BKWCrownCoreLeaf.restore_uniform', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreLeaf.restore_uniform, MathPapers.Combinatorics.BKWCrownCoreTransfer.solve_uniform'), ('bkw_crown_core_BKWCrownCoreTransfer_reserve_of_lists', '(`BKWCrownCoreTransfer.reserve_of_lists, #[localName `BKWForestBundles.bundle_lower, localName `BKWForestBundles.ordinary_of_lists])', '(`BKWCrownCoreLeaf.vertex_bound, #[localName `BKWForestBundles.bundle_lower])', 'BKWCrownCoreLeaf.vertex_bound', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreLeaf.vertex_bound, MathPapers.Combinatorics.BKWForestBundles.bundle_lower'), ('bkw_crown_core_BKWCrownCoreTransfer_uniform_iff', '(`BKWCrownCoreTransfer.uniform_iff, #[localName `BKWCrownCoreTransfer.reserve_of_lists, localName `BKWCrownCoreTransfer.lift_uniform, localName `BKWCoreTransfer.induced_mixed])', '(`BKWCrownCoreTransfer.lift_uniform, #[localName `BKWCrownCoreTransfer.reserve_of_lists])', 'BKWCrownCoreTransfer.lift_uniform', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreTransfer.lift_uniform, MathPapers.Combinatorics.BKWCrownCoreTransfer.reserve_of_lists'), ('bkw_crown_core_BKWCrownCoreTransfer_saturation', '(`BKWCrownCoreTransfer.saturation, #[localName `BKWForestBundles.full_stars, localName `BKWForestBundles.isolated_pair, localName `BKWForestBundles.bundle_le])', '(`BKWCrownCoreTransfer.reserve_of_lists, #[localName `BKWForestBundles.full_stars])', 'BKWCrownCoreTransfer.reserve_of_lists', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreTransfer.reserve_of_lists, MathPapers.Combinatorics.BKWForestBundles.full_stars'), ('bkw_crown_core_BKWCrownCoreTransfer_max_iff', '(`BKWCrownCoreTransfer.max_iff, #[localName `BKWForestBundles.isolated_pair, localName `BKWCrownCoreTransfer.uniform_iff])', '(`BKWCrownCoreTransfer.uniform_iff, #[localName `BKWForestBundles.isolated_pair])', 'BKWCrownCoreTransfer.uniform_iff', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreTransfer.uniform_iff, MathPapers.Combinatorics.BKWForestBundles.isolated_pair'), ('bkw_crown_core_BKWCrownCore_simple_room', '(`BKWCrownCore.simple_room, #[localName `BKWVertexGraph.no_self, localName `BKWForestBundles.mem_bundle])', '(`BKWCrownCoreLeaf.vertex_bound, #[localName `BKWVertexGraph.no_self])', 'BKWCrownCoreLeaf.vertex_bound', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreLeaf.vertex_bound, MathPapers.Combinatorics.BKWVertexGraph.no_self'), ('bkw_crown_core_BKWCrownCore_upper', '(`BKWCrownCore.upper, #[localName `BKWCrownCoreTransfer.lift_uniform])', '(`BKWCrownCore.simple_room, #[localName `BKWCrownCoreTransfer.lift_uniform])', 'BKWCrownCore.simple_room', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCore.simple_room, MathPapers.Combinatorics.BKWCrownCoreTransfer.lift_uniform'), ('bkw_crown_core_BKWCrownCore_exact_core', '(`BKWCrownCore.exact_core, #[localName `BKWCrownCoreTransfer.max_iff, localName `BKWCrownCore.upper, localName `BKWForestBundles.bundle_lower, localName `BKWSevenChoice.total_lower])', '(`BKWCrownCore.upper, #[localName `BKWCrownCoreTransfer.max_iff])', 'BKWCrownCore.upper', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCore.upper, MathPapers.Combinatorics.BKWCrownCoreTransfer.max_iff'), ('bkw_crown_core_BKWCrownCore_exact_hall', '(`BKWCrownCore.exact_hall, #[localName `BKWCrownHall.matching, localName `BKWCrownCore.exact_core, localName `BKWCrownHost.upper])', '(`BKWCrownCore.exact_core, #[localName `BKWCrownHall.matching])', 'BKWCrownCore.exact_core', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCore.exact_core, MathPapers.Combinatorics.BKWCrownHall.matching'), ('bkw_crown_core_BKWCrownCore_exact_regular_core', '(`BKWCrownCore.exact_regular_core, #[localName `BKWCrownHost.exact_regular, localName `BKWCrownCore.exact_core])', '(`BKWCrownCore.exact_core, #[localName `BKWCrownHost.exact_regular])', 'BKWCrownCore.exact_core', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCore.exact_core, MathPapers.Combinatorics.BKWCrownHost.exact_regular'), ('bkw_crown_core_BKWCrownCore_simple_iff', '(`BKWCrownCore.simple_iff, #[localName `BKWCrownCore.simple_room, localName `BKWCrownCoreTransfer.uniform_iff])', '(`BKWCrownCoreTransfer.uniform_iff, #[localName `BKWCrownCore.simple_room])', 'BKWCrownCoreTransfer.uniform_iff', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreTransfer.uniform_iff, MathPapers.Combinatorics.BKWCrownCore.simple_room'), ('bkw_crown_core_BKWCrownCoreExamples_fails', '(`BKWCrownCoreExamples.fails, #[localName `BKWCrownCoreTransfer.max_iff])', '(`BKWCrownCoreTransfer.uniform_iff, #[localName `BKWCrownCoreTransfer.max_iff])', 'BKWCrownCoreTransfer.uniform_iff', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreTransfer.uniform_iff, MathPapers.Combinatorics.BKWCrownCoreTransfer.max_iff'), ('bkw_crown_core_BKWCrownCoreExamples_succeeds', '(`BKWCrownCoreExamples.succeeds, #[localName `BKWCrownCoreTransfer.lift_uniform, localName `BKWCrownCoreExamples.no_items])', '(`BKWCrownCoreExamples.no_items, #[localName `BKWCrownCoreTransfer.lift_uniform])', 'BKWCrownCoreExamples.no_items', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreExamples.no_items, MathPapers.Combinatorics.BKWCrownCoreTransfer.lift_uniform'), ('bkw_crown_core_BKWCrownCoreExamples_relaxed', '(`BKWCrownCoreExamples.relaxed, #[localName `BKWCrownCoreTransfer.lift_uniform, localName `BKWCrownCoreExamples.no_items])', '(`BKWCrownCoreExamples.no_items, #[localName `BKWCrownCoreTransfer.lift_uniform])', 'BKWCrownCoreExamples.no_items', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreExamples.no_items, MathPapers.Combinatorics.BKWCrownCoreTransfer.lift_uniform'), ('bkw_crown_core_BKWCrownCoreExamples_edgeless', '(`BKWCrownCoreExamples.edgeless, #[localName `BKWCrownCoreTransfer.lift_uniform, localName `BKWCrownCoreExamples.no_items])', '(`BKWCrownCoreExamples.no_items, #[localName `BKWCrownCoreTransfer.lift_uniform])', 'BKWCrownCoreExamples.no_items', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownCoreExamples.no_items, MathPapers.Combinatorics.BKWCrownCoreTransfer.lift_uniform')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_core_OneEnd', 'import MathPapers.Combinatorics.BKWCrownCoreExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownCoreExamples\nexample : BKWForestBundles.MaxBundle tail := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_core_Parallel', 'import MathPapers.Combinatorics.BKWCrownCoreExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownCoreExamples\nexample : (BKWForestBundles.bundle pair 0 1).card = 1 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_core_Zero', 'import MathPapers.Combinatorics.BKWCrownCoreExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownCoreExamples\nexample : ¬ BKWForestBundles.MaxBundle empty := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownCoreTransfer.uniform_iff', 'BKWCrownCoreTransfer.audit_mixed', 'BKWCoreTransfer.mixed_iff_core'), ('BKWCrownCoreTransfer.solve_uniform', 'BKWCrownCoreTransfer.audit_solve', 'BKWCoreTransfer.solve_correct')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_core_' + weak.split(".")[-1], wrapper, 'bkw_crown_core uses a different colouring route:'))
    for label, original, changed, weaker, expected in (('bkw_crown_numbers_BKWCrownNumbersPalette_ordinary_induced', '(`BKWCrownNumbersPalette.ordinary_induced, #[localName `BKWCoreTransfer.legal_restrict, localName `BKWCrownNumbersPalette.palette_restrict])', '(`BKWCrownNumbersPalette.palette_restrict, #[localName `BKWCoreTransfer.legal_restrict])', 'BKWCrownNumbersPalette.palette_restrict', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersPalette.palette_restrict, MathPapers.Combinatorics.BKWCoreTransfer.legal_restrict'), ('bkw_crown_numbers_BKWCrownNumbersPalette_ordinary_lift', '(`BKWCrownNumbersPalette.ordinary_lift, #[localName `BKWCrownCoreTransfer.solve_uniform, localName `BKWCrownNumbersPalette.palette_restrict, localName `BKWSevenChoice.palette_get])', '(`BKWCrownNumbersPalette.ordinary_induced, #[localName `BKWCrownCoreTransfer.solve_uniform])', 'BKWCrownNumbersPalette.ordinary_induced', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersPalette.ordinary_induced, MathPapers.Combinatorics.BKWCrownCoreTransfer.solve_uniform'), ('bkw_crown_numbers_BKWCrownNumbersPalette_cap_room', '(`BKWCrownNumbersPalette.cap_room, #[localName `BKWForestBundles.bundle_le, localName `BKWVertexGraph.no_self])', '(`BKWCrownNumbersPalette.ordinary_induced, #[localName `BKWForestBundles.bundle_le])', 'BKWCrownNumbersPalette.ordinary_induced', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersPalette.ordinary_induced, MathPapers.Combinatorics.BKWForestBundles.bundle_le'), ('bkw_crown_numbers_BKWCrownNumbersThreshold_no_vertices', '(`BKWCrownNumbersThreshold.no_vertices, #[localName `BKWCrownCoreExamples.no_items])', '(`BKWCrownNumbersPalette.ordinary_induced, #[localName `BKWCrownCoreExamples.no_items])', 'BKWCrownNumbersPalette.ordinary_induced', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersPalette.ordinary_induced, MathPapers.Combinatorics.BKWCrownCoreExamples.no_items'), ('bkw_crown_numbers_BKWCrownNumbersThreshold_list_iff', '(`BKWCrownNumbersThreshold.list_iff, #[localName `BKWCrownCoreTransfer.lift_uniform, localName `BKWCoreTransfer.induced_mixed, localName `BKWForestSharp.ordinary_lower, localName `BKWCrownNumbersPalette.cap_room, localName `BKWCrownNumbersThreshold.no_vertices])', '(`BKWCrownNumbersThreshold.no_vertices, #[localName `BKWCrownCoreTransfer.lift_uniform])', 'BKWCrownNumbersThreshold.no_vertices', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersThreshold.no_vertices, MathPapers.Combinatorics.BKWCrownCoreTransfer.lift_uniform'), ('bkw_crown_numbers_BKWCrownNumbersThreshold_ordinary_iff', '(`BKWCrownNumbersThreshold.ordinary_iff, #[localName `BKWCrownNumbersPalette.ordinary_lift, localName `BKWCrownNumbersPalette.ordinary_induced, localName `BKWForestSharp.ordinary_lower, localName `BKWCrownNumbersPalette.cap_room, localName `BKWCrownNumbersThreshold.no_vertices])', '(`BKWCrownNumbersThreshold.list_iff, #[localName `BKWCrownNumbersPalette.ordinary_lift])', 'BKWCrownNumbersThreshold.list_iff', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersThreshold.list_iff, MathPapers.Combinatorics.BKWCrownNumbersPalette.ordinary_lift'), ('bkw_crown_numbers_BKWCrownNumbersThreshold_list_least', '(`BKWCrownNumbersThreshold.list_least, #[localName `BKWCrownNumbersPalette.lists_mono, localName `BKWCrownNumbersThreshold.list_iff])', '(`BKWCrownNumbersThreshold.list_iff, #[localName `BKWCrownNumbersPalette.lists_mono])', 'BKWCrownNumbersThreshold.list_iff', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersThreshold.list_iff, MathPapers.Combinatorics.BKWCrownNumbersPalette.lists_mono'), ('bkw_crown_numbers_BKWCrownNumbersThreshold_ordinary_least', '(`BKWCrownNumbersThreshold.ordinary_least, #[localName `BKWCrownNumbersPalette.ordinary_mono, localName `BKWCrownNumbersThreshold.ordinary_iff])', '(`BKWCrownNumbersThreshold.ordinary_iff, #[localName `BKWCrownNumbersPalette.ordinary_mono])', 'BKWCrownNumbersThreshold.ordinary_iff', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersThreshold.ordinary_iff, MathPapers.Combinatorics.BKWCrownNumbersPalette.ordinary_mono'), ('bkw_crown_numbers_BKWCrownNumbersThreshold_finite_budget', '(`BKWCrownNumbersThreshold.finite_budget, #[localName `BKWSevenPaint.extend, localName `BKWTheoremSeven.total_result])', '(`BKWCrownNumbersThreshold.no_vertices, #[localName `BKWSevenPaint.extend])', 'BKWCrownNumbersThreshold.no_vertices', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersThreshold.no_vertices, MathPapers.Combinatorics.BKWSevenPaint.extend'), ('bkw_crown_numbers_BKWCrownNumbers_list_min', '(`BKWCrownNumbers.list_min, #[localName `BKWCrownNumbersThreshold.finite_budget, `Nat.sInf_mem])', '(`BKWCrownNumbersThreshold.list_iff, #[localName `BKWCrownNumbersThreshold.finite_budget])', 'BKWCrownNumbersThreshold.list_iff', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbersThreshold.list_iff, MathPapers.Combinatorics.BKWCrownNumbersThreshold.finite_budget'), ('bkw_crown_numbers_BKWCrownNumbers_ordinary_min', '(`BKWCrownNumbers.ordinary_min, #[localName `BKWForestBundles.ordinary_of_lists, localName `BKWCrownNumbersThreshold.finite_budget, `Nat.sInf_mem])', '(`BKWCrownNumbers.list_min, #[localName `BKWForestBundles.ordinary_of_lists])', 'BKWCrownNumbers.list_min', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.list_min, MathPapers.Combinatorics.BKWForestBundles.ordinary_of_lists'), ('bkw_crown_numbers_BKWCrownNumbers_list_formula', '(`BKWCrownNumbers.list_formula, #[localName `BKWCrownNumbersThreshold.list_least, localName `BKWCrownNumbers.list_min])', '(`BKWCrownNumbers.list_min, #[localName `BKWCrownNumbersThreshold.list_least])', 'BKWCrownNumbers.list_min', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.list_min, MathPapers.Combinatorics.BKWCrownNumbersThreshold.list_least'), ('bkw_crown_numbers_BKWCrownNumbers_ordinary_formula', '(`BKWCrownNumbers.ordinary_formula, #[localName `BKWCrownNumbersThreshold.ordinary_least, localName `BKWCrownNumbers.ordinary_min])', '(`BKWCrownNumbers.ordinary_min, #[localName `BKWCrownNumbersThreshold.ordinary_least])', 'BKWCrownNumbers.ordinary_min', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.ordinary_min, MathPapers.Combinatorics.BKWCrownNumbersThreshold.ordinary_least'), ('bkw_crown_numbers_BKWCrownNumbers_comparison', '(`BKWCrownNumbers.comparison, #[localName `BKWCrownNumbers.list_min, localName `BKWCrownNumbers.ordinary_min, localName `BKWForestBundles.ordinary_of_lists])', '(`BKWCrownNumbers.ordinary_min, #[localName `BKWCrownNumbers.list_min])', 'BKWCrownNumbers.ordinary_min', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.ordinary_min, MathPapers.Combinatorics.BKWCrownNumbers.list_min'), ('bkw_crown_numbers_BKWCrownNumbers_gap', '(`BKWCrownNumbers.gap, #[localName `BKWCrownNumbers.list_formula, localName `BKWCrownNumbers.ordinary_formula])', '(`BKWCrownNumbers.ordinary_formula, #[localName `BKWCrownNumbers.list_formula])', 'BKWCrownNumbers.ordinary_formula', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.ordinary_formula, MathPapers.Combinatorics.BKWCrownNumbers.list_formula'), ('bkw_crown_numbers_BKWCrownNumbers_gap_le', '(`BKWCrownNumbers.gap_le, #[localName `BKWCrownNumbers.gap])', '(`BKWCrownNumbers.ordinary_formula, #[localName `BKWCrownNumbers.gap])', 'BKWCrownNumbers.ordinary_formula', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.ordinary_formula, MathPapers.Combinatorics.BKWCrownNumbers.gap'), ('bkw_crown_numbers_BKWCrownNumbers_equal_iff', '(`BKWCrownNumbers.equal_iff, #[localName `BKWCrownNumbers.comparison, localName `BKWCrownNumbers.list_formula, localName `BKWCrownNumbers.ordinary_formula])', '(`BKWCrownNumbers.gap, #[localName `BKWCrownNumbers.comparison])', 'BKWCrownNumbers.gap', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.gap, MathPapers.Combinatorics.BKWCrownNumbers.comparison'), ('bkw_crown_numbers_BKWCrownNumbers_empty_core', '(`BKWCrownNumbers.empty_core, #[localName `BKWCrownNumbers.comparison, localName `BKWCrownNumbersThreshold.no_vertices, localName `BKWCrownNumbers.list_formula, localName `BKWCrownNumbers.ordinary_formula])', '(`BKWCrownNumbers.gap, #[localName `BKWCrownNumbers.comparison])', 'BKWCrownNumbers.gap', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.gap, MathPapers.Combinatorics.BKWCrownNumbers.comparison'), ('bkw_crown_numbers_BKWCrownNumbersExamples_void_values', '(`BKWCrownNumbersExamples.void_values, #[localName `BKWCrownNumbers.empty_core])', '(`BKWCrownNumbers.comparison, #[localName `BKWCrownNumbers.empty_core])', 'BKWCrownNumbers.comparison', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.comparison, MathPapers.Combinatorics.BKWCrownNumbers.empty_core'), ('bkw_crown_numbers_BKWCrownNumbersExamples_isolated_values', '(`BKWCrownNumbersExamples.isolated_values, #[localName `BKWCrownNumbers.empty_core])', '(`BKWCrownNumbers.comparison, #[localName `BKWCrownNumbers.empty_core])', 'BKWCrownNumbers.comparison', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.comparison, MathPapers.Combinatorics.BKWCrownNumbers.empty_core'), ('bkw_crown_numbers_BKWCrownNumbersExamples_pair_values', '(`BKWCrownNumbersExamples.pair_values, #[localName `BKWCrownNumbers.empty_core])', '(`BKWCrownNumbers.comparison, #[localName `BKWCrownNumbers.empty_core])', 'BKWCrownNumbers.comparison', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.comparison, MathPapers.Combinatorics.BKWCrownNumbers.empty_core'), ('bkw_crown_numbers_BKWCrownNumbersExamples_tail_values', '(`BKWCrownNumbersExamples.tail_values, #[localName `BKWCrownNumbers.empty_core])', '(`BKWCrownNumbers.comparison, #[localName `BKWCrownNumbers.empty_core])', 'BKWCrownNumbers.comparison', 'Alon route omits required helper: MathPapers.Combinatorics.BKWCrownNumbers.comparison, MathPapers.Combinatorics.BKWCrownNumbers.empty_core')):
        modified = final.replace(original, changed, 1)
        modified = modified.replace("for (name, required) in routes do", f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        cases.append((label, modified, expected))
    cases.append(('bkw_crown_numbers_Isolated', 'import MathPapers.Combinatorics.BKWCrownNumbersExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownCoreExamples MathPapers.Combinatorics.BKWCrownNumbersExamples\nexample : BKWForestSharp.number empty = 0 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_numbers_Pair', 'import MathPapers.Combinatorics.BKWCrownNumbersExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownCoreExamples MathPapers.Combinatorics.BKWCrownNumbersExamples\nexample : BKWForestSharp.number pair = 3 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_numbers_Tail', 'import MathPapers.Combinatorics.BKWCrownNumbersExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownCoreExamples MathPapers.Combinatorics.BKWCrownNumbersExamples\nexample : BKWForestSharp.number tail = 5 := by decide\n', 'proved that the proposition'))
    cases.append(('bkw_crown_numbers_Void', 'import MathPapers.Combinatorics.BKWCrownNumbersExamples\nopen MathPapers.Combinatorics MathPapers.Combinatorics.BKWCrownCoreExamples MathPapers.Combinatorics.BKWCrownNumbersExamples\nexample : BKWForestSharp.number void = 1 := by decide\n', 'proved that the proposition'))
    for root, weak, wrong in (('BKWCrownNumbers.list_formula', 'BKWCrownNumbers.audit_parameters', 'CGMNColorGap.parameters'), ('BKWCrownNumbers.ordinary_formula', 'BKWCrownNumbers.audit_forest', 'BKWForestSharp.exact_numbers')):
        wrapper = final.replace("open Lean in\nrun_cmd do",
            f"def MathPapers.Combinatorics.{weak} := @MathPapers.Combinatorics.{wrong}\n\nopen Lean in\nrun_cmd do", 1)
        wrapper = wrapper.replace(f"(`{root}, #[", f"(`{weak}, #[", 1)
        wrapper = wrapper.replace("for (name, required) in routes do",
            f"for (name, required) in routes.filter (fun row => row.1 == `{weak}) do", 1)
        cases.append(('bkw_crown_numbers_' + weak.split(".")[-1], wrapper, 'bkw_crown_numbers uses a different colouring route:'))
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
