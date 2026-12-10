#!/usr/bin/env python3
"""Confirm that the proof-route audit rejects deliberate violations.

Only temporary copies of the audit are changed; accepted Lean sources are never
modified. A failed Lean command alone is insufficient: the expected rejection
message must also occur (missing imports or syntax errors do not count).
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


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
        ("search_completeness", "AlonSearch.search_of_top_coefficient", "AlonSearch.mem_gridPoints",
         "MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero"),
    ]:
        modified = final.replace(f"(`{old}, #[", f"(`{weaker}, #[", 1)
        # The positive run traverses every root. Each rejection needs only its mutated row.
        modified = modified.replace("for (name, required) in routes do",
                                    f"for (name, required) in routes.filter (fun row => row.1 == `{weaker}) do", 1)
        helper = missing if missing.startswith(("MonomialOrder.", "MvPolynomial.", "WellFounded.")) else "MathPapers.Combinatorics." + missing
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
            path.write_text(code)
            proc = subprocess.run(
                ["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true", str(path)],
                cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if proc.returncode == 0 or expected not in proc.stdout:
                raise RuntimeError(f"Control {label} did not reject as expected:\n{proc.stdout}")
            return f"ALON_NEGATIVE_CONTROL_OK {label}: {expected}"

        with ThreadPoolExecutor(max_workers=2) as workers:
            for message in workers.map(reject, cases):
                print(message, flush=True)
    print(f"ALON_NEGATIVE_CONTROLS_OK {len(cases)}", flush=True)


if __name__ == "__main__":
    main()
