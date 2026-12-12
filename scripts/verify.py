#!/usr/bin/env python3
"""Build the project and audit every local named theorem/definition.

Source scanning is a guardrail for this repository's deliberately simple
namespace/declaration style; the Lean kernel and #print axioms are the proof
checks. This script does not prove that a paper was translated faithfully.
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

from bkw_matching_evidence import audit as matching_audit, checked as checked_matching
from prepare_alon_parity import prepare

ROOT = Path(__file__).resolve().parents[1]
REPORTS = ROOT / "reports"
sys.path.insert(0, str(ROOT / "integrations/fourcolor"))
from check_closed import (
    COMPILED as FOUR_COLOR_COMPILED, ENDPOINT as FOUR_COLOR_ENDPOINT, INPUTS as FOUR_COLOR_INPUTS,
    SEARCH_ENDPOINT, materialize as materialize_four_color, read_joint_evidence,
)

FOUR_COLOR_RECORD = REPORTS / "alon-7-5-joint.json"
FORBIDDEN_PROOF = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|debug\.skipKernelTC)\b"
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALON_ROOTS = [
    "MathPapers.Combinatorics.Alon.cauchy_davenport_polynomial",
    "MathPapers.Combinatorics.cauchy_davenport",
    "MathPapers.Combinatorics.AlonRestricted.restricted_sum_card_lower_bound",
    "MathPapers.Combinatorics.AlonRestricted.theorem_4_1",
    "MathPapers.Combinatorics.AlonDistinct.distinct_sum_card_lower_bound",
    "MathPapers.Combinatorics.AlonDistinct.proposition_4_2",
    "MathPapers.Combinatorics.AlonVandermonde.vandermonde_coeff_identity",
    "MathPapers.Combinatorics.AlonVandermonde.vandermonde_coeff_formula",
    "MathPapers.Combinatorics.AlonErdosHeilbronn.bound_of_small_card",
    "MathPapers.Combinatorics.AlonErdosHeilbronn.saturated_eq_univ",
    "MathPapers.Combinatorics.AlonErdosHeilbronn.erdos_heilbronn",
    "MathPapers.Combinatorics.AlonErdosHeilbronn.theorem_4_3",
    "MathPapers.Combinatorics.AlonGeneral.bound_of_small_profile",
    "MathPapers.Combinatorics.AlonGeneral.saturated_eq_univ_of_profile",
    "MathPapers.Combinatorics.AlonGeneral.bound_of_profile",
    "MathPapers.Combinatorics.AlonGeneral.greedy_sum_bound",
    "MathPapers.Combinatorics.AlonGeneral.theorem_4_5",
    "MathPapers.Combinatorics.AlonFixed.bound_of_le_card",
    "MathPapers.Combinatorics.AlonFixed.fixed_cardinality_bound",
    "MathPapers.Combinatorics.AlonFixed.theorem_4_6",
    "MathPapers.Combinatorics.AlonFixed.fixed_cardinality_bound_nat",
    "MathPapers.Combinatorics.AlonFixed.saturated_eq_univ",
    "MathPapers.Combinatorics.AlonProduct.productRestriction_coeff",
    "MathPapers.Combinatorics.AlonProduct.polynomial_bound",
    "MathPapers.Combinatorics.AlonProduct.bound_of_small_cards",
    "MathPapers.Combinatorics.AlonProduct.saturated_eq_univ",
    "MathPapers.Combinatorics.AlonProduct.product_restricted_sum_bound",
    "MathPapers.Combinatorics.AlonProduct.proposition_4_7",
    "MathPapers.Combinatorics.AlonSharp.initial_upper_bound",
    "MathPapers.Combinatorics.AlonSharp.infeasible_empty",
    "MathPapers.Combinatorics.AlonSharp.initial_exact",
    "MathPapers.Combinatorics.AlonSharp.theorem_4_5_sharp",
    "MathPapers.Combinatorics.AlonSharp.unsaturated_interval",
    "MathPapers.Combinatorics.AlonSharp.saturated_univ",
    "MathPapers.Combinatorics.AlonProductSharp.progression_exact",
    "MathPapers.Combinatorics.AlonProductSharp.critical_pair",
    "MathPapers.Combinatorics.AlonProductSharp.exists_extremal_pair",
    "MathPapers.Combinatorics.AlonProductSharp.proposition_4_7_sharp_iff",
    "MathPapers.Combinatorics.AlonProductSharp.endpoint_step_degenerates",
    "MathPapers.Combinatorics.AlonProductSharp.missing_inverse_sum",
    "MathPapers.Combinatorics.AlonProductSharp.small_prime_critical",
    "MathPapers.Combinatorics.AlonProductSharp.singleton_minimum",
    "MathPapers.Combinatorics.AlonHopfStiefel.condition_iff_integer_indices",
    "MathPapers.Combinatorics.AlonHopfStiefel.beta_isLeast_positive",
    "MathPapers.Combinatorics.AlonHopfStiefel.grid_top_coeff_ne_zero",
    "MathPapers.Combinatorics.AlonHopfStiefel.field_sum_bound",
    "MathPapers.Combinatorics.AlonVector.finite_field_model",
    "MathPapers.Combinatorics.AlonVector.finite_dimensional_bound",
    "MathPapers.Combinatorics.AlonVector.vector_space_sum_bound",
    "MathPapers.Combinatorics.AlonVector.theorem_5_1",
    "MathPapers.Combinatorics.AlonDigit.no_carry_iff",
    "MathPapers.Combinatorics.AlonDigit.sum_subset_initial",
    "MathPapers.Combinatorics.AlonDigit.initial_subset_sum",
    "MathPapers.Combinatorics.AlonDigit.initial_add_initial",
    "MathPapers.Combinatorics.AlonDigit.beta_le_capacity",
    "MathPapers.Combinatorics.AlonDigit.initial_attainment",
    "MathPapers.Combinatorics.AlonDigit.feasible_iff",
    "MathPapers.Combinatorics.AlonDigit.sharp_for_all_sizes",
    "MathPapers.Combinatorics.AlonDigit.embedded_attainment",
    "MathPapers.Combinatorics.AlonDigit.minimum_for_inputs",
]
GRAPH_ROOTS = [
    "MathPapers.Combinatorics.AlonGraph.edge_count_of_average",
    "MathPapers.Combinatorics.AlonGraph.graphPolynomial_coeff",
    "MathPapers.Combinatorics.AlonGraph.boolean_nonzero",
    "MathPapers.Combinatorics.AlonGraph.graphPolynomial_eval_ne_zero_iff",
    "MathPapers.Combinatorics.AlonGraph.exists_divisible_selection",
    "MathPapers.Combinatorics.AlonGraph.regular_on_endpoints",
    "MathPapers.Combinatorics.AlonGraph.theorem_6_1",
]
CLIQUE_ROOTS = [
    "MathPapers.Combinatorics.AlonClique.signed_powerset_sum",
    "MathPapers.Combinatorics.AlonClique.inclusionPolynomial_regroup",
    "MathPapers.Combinatorics.AlonClique.inclusionPolynomial_eval",
    "MathPapers.Combinatorics.AlonClique.power_degree_lt",
    "MathPapers.Combinatorics.AlonClique.cliquePolynomial_coeff",
    "MathPapers.Combinatorics.AlonClique.boolean_nonzero",
    "MathPapers.Combinatorics.AlonClique.cliquePolynomial_eval_ne_zero_iff",
    "MathPapers.Combinatorics.AlonClique.proposition_6_2",
]
CUBE_ROOTS = [f"MathPapers.Combinatorics.AlonCube.{name}" for name in (
    "cover_at_origin", "coverPolynomial_eval_zero", "normalized_indicator", "coverPolynomial_coeff",
    "boolean_nonzero", "coverPolynomial_vanishes", "theorem_6_3", "oppositeFaces_cover", "least_cover_size",
)]
TARSI_ROOTS = [f"MathPapers.Combinatorics.AlonTarsi.{name}" for name in (
    "orientation_expansion", "flipped_exponent_eq_iff", "orientation_coefficient", "ordered_coefficient",
    "eval_ne_zero_iff", "list_coloring", "theorem_7_2",
)]


COVERAGE = ROOT / "papers/alon-1999-coverage.json"
FINAL_AUDIT = ROOT / "scripts/CheckAlonFinalDependencies.lean"


def check_coverage(declarations, reachable):
    coverage = json.loads(COVERAGE.read_text())
    entries = coverage["entries"]
    numbers = [f"{section}.{i}" for section, last in enumerate([2, 1, 2, 7, 1, 3, 5, 5, 5], 1)
               for i in range(1, last + 1)]
    if [e["number"] for e in entries] != numbers:
        raise RuntimeError("Missing, duplicated, or misordered paper result")
    names = {d["name"]: d["kind"] for d in declarations}
    for entry in entries:
        number, status, name = (entry[k] for k in ("number", "status", "declaration"))
        if number in ("7.1", "8.4"):
            if status != "stated_conjecture" or names.get(name) != "def":
                raise RuntimeError(f"Conjecture status/declaration mismatch: {number}")
        elif number == "7.5":
            reduction = entry.get("lean_4_19_reduction")
            if (status != "kernel_checked_joint" or name != FOUR_COLOR_ENDPOINT
                    or names.get(reduction) != "theorem" or reduction not in reachable):
                raise RuntimeError("Missing local reduction or incorrect closed theorem for Alon 7.5")
        elif (status != "kernel_checked"
              or names.get(name) not in ("lemma", "theorem") or name not in reachable):
            raise RuntimeError(f"Missing audited theorem or inaccurate scope for {number}: {name}")
    if coverage["section_10"]["polynomial_time_result"] or coverage["section_10"]["numbered_results"]:
        raise RuntimeError("Section 10 is a discussion of algorithmic questions")
    extra_roots = [entry["declaration"] for entry in coverage["section_8_followups"]]
    search = coverage["section_10"]
    plane = search["planar_edge_search"]
    if (search["graph_witness_searches"].count(SEARCH_ENDPOINT) != 1
            or plane["status"] != "kernel_checked_joint"
            or names.get(plane["executable"]) != "def" or plane["executable"] not in reachable):
        raise RuntimeError("Missing executable or closed completeness theorem for the plane edge search")
    extra_roots += [search["local_exhaustive_search"], search["boolean_candidate_count"],
                    plane["lean_4_19_reduction"], *(n for n in search["graph_witness_searches"] if n != SEARCH_ENDPOINT)]
    bipartite = search["bipartite_list_algorithm"]
    if (bipartite["status"] != "kernel_checked" or
            names.get(bipartite["implementation"]) != "def" or bipartite["implementation"] not in reachable):
        raise RuntimeError("Missing executable BKW algorithm or dependency audit")
    extra_roots.extend([bipartite["correctness"], bipartite["time_bound"]])
    general = search["bkw_theorem_3"]
    if (general["status"] != "kernel_checked" or names.get(general["implementation"]) != "def"
            or general["implementation"] not in reachable):
        raise RuntimeError("Missing general BKW list-colouring algorithm or dependency audit")
    extra_roots.extend(general[key] for key in ("matching", "minimal_block", "local_ranks", "correctness", "time_bound"))
    multiple = general["multiple"]
    if (multiple["status"] != "kernel_checked" or names.get(multiple["implementation"]) != "def"
            or multiple["implementation"] not in reachable):
        raise RuntimeError("Missing executable multiple-demand solver or dependency audit")
    extra_roots.extend(multiple[key] for key in ("theorem_1", "corollary_1_1", "correctness", "time_bound"))
    fourth = search["bkw_theorem_4"]
    if (fourth["status"] != "kernel_checked" or names.get(fourth["implementation"]) != "def"
            or fourth["implementation"] not in reachable):
        raise RuntimeError("Missing general multigraph solver or dependency audit")
    extra_roots.extend(fourth[key] for key in ("cut", "lemma_4_1", "cover", "correctness", "shannon", "time_bound"))
    fifth = search["bkw_theorem_5"]
    if (fifth["status"] != "kernel_checked" or names.get(fifth["execution"]) != "def"
            or fifth["execution"] not in reachable):
        raise RuntimeError("Missing executable total-colouring algorithm or dependency audit")
    extra_roots.extend(fifth[key] for key in ("block", "pair", "vertex", "partition", "bipartite", "general",
                                            "uniform_bip", "uniform_general", "agreement", "time"))
    sixth = search["bkw_theorem_6"]
    if sixth["status"] != "verified" or sixth["odd_polytime"] != "checked_via_matching_wire":
        raise RuntimeError("Unreviewed change to the scope of BKW Theorem 6")
    extra_roots.extend(sixth["audited"].values())
    seventh = search["bkw_theorem_7"]
    if seventh["status"] != "kernel_checked":
        raise RuntimeError("Missing BKW Theorem 7 verification scope")
    extra_roots.extend(seventh["audited"].values())
    eighth = search["bkw_theorem_8"]
    if eighth["status"] != "kernel_checked":
        raise RuntimeError("Missing BKW Theorem 8 verification scope")
    extra_roots.extend(eighth["audited"].values())
    ninth = search["bkw_theorem_9"]
    if ninth["status"] != "kernel_checked":
        raise RuntimeError("Missing BKW Theorem 9 verification scope")
    extra_roots.extend(ninth["audited"].values())
    section = search["bkw_section_7"]
    questions = search["bkw_section_7_conjectures"]
    if section["status"] != "kernel_checked" or set(questions) != {"C", "D"}:
        raise RuntimeError("Incorrect BKW section 7 registration")
    for letter, question in questions.items():
        name = f"MathPapers.Combinatorics.BKWSectionSevenQuestions.conjecture_{letter}"
        if (question["status"] != "stated_conjecture" or question["declaration"] != name
                or names.get(name) != "def" or name in reachable):
            raise RuntimeError(f"BKW Conjecture {letter} must be a statement only")
    extra_roots.extend(section["audited"].values())
    counterexamples = section["after_theorem_C"]
    if (counterexamples["status"] != "kernel_checked" or
            not {"fixed_constant_witness", "no_fixed_constant", "uniform_impossible", "uniform_failure"}
            <= counterexamples["audited"].keys()):
        raise RuntimeError("Missing complete bipartite counterexamples after BKW Theorem C")
    extra_roots.extend(counterexamples["audited"].values())
    family = section["conjecture_C_complete_bipartite"]
    if (family["status"] != "kernel_checked" or
            not {"k_two_n", "solve_correct", "edgeStage_correct", "shoreVertices_correct", "small_vertices"}
            <= family["audited"].keys()):
        raise RuntimeError("Missing mixed-list K2n specialization or solver audit")
    extra_roots.extend(family["audited"].values())
    rectangles = section["conjecture_C_rectangles"]
    if (rectangles["status"] != "kernel_checked" or
            not {"lemma_8_total", "proposition_12", "rigidity", "choose", "padded_rectangle",
                 "restrict_coloring", "conjecture_C_rectangular"} <= rectangles["audited"].keys()):
        raise RuntimeError("Missing CGMN Lemma 8 or the padding and restriction audit")
    extra_roots.extend(rectangles["audited"].values())
    replacement = search["cgmn_replacement_bounds"]
    if replacement["status"] != "kernel_checked" or not {
            "CGMNReplacementBounds.proposition_3", "CGMNReplacementBounds.proposition_7",
            "CGMNBlockPalette.lemma_4", "CGMNBlockPalette.corollary_5"} <= replacement["audited"].keys():
        raise RuntimeError("Missing CGMN replacement graph or common block palette route")
    extra_roots.extend(replacement["audited"].values())
    gap = search["cgmn_exact_gap"]
    if gap["status"] != "kernel_checked" or not {
            "CGMNTheoremTwo.theorem_2", "CGMNTheoremTwo.proposition_6", "CGMNCompleteBase.bipartite_gap",
            "CGMNFourLists.trace_impossible", "CGMNSubdivisionDirac.min_degree_three_subdivision",
            "CGMNTheoremTwo.multigraph_extension"} <= gap["audited"].keys():
        raise RuntimeError("Missing CGMN exact gap, bad-list construction or subdivision route")
    # This route builds a subdivision certificate with six paths and proofs.
    model = "MathPapers.Combinatorics.CGMNCompleteBase.complete_model"
    if model not in gap["audited"].values() or names.get(model) != "def" or model not in reachable:
        raise RuntimeError("Missing audited K4 subdivision data for the complete bipartite base")
    extra_roots.extend(root for root in gap["audited"].values() if root != model)
    for key, expected in (
        ("bkw_balanced_three", {"BKWGridDifference.coefficient", "BKWGridDifference.scan_eq_sum", "BKWGridDifference.trace_correct", "BKWThreeThreeCertificate.trace_permutation", "BKWThreeThreeCertificate.sample_eq", "BKWThreeThreeCertificate.certificate_value", "BKWThreeThreeCertificate.key_coefficient", "BKWThreeThree.all_conflicts", "BKWThreeThree.choose_slots", "BKWThreeThree.local_lists", "BKWThreeThree.five_four", "BKWThreeThree.conjecture_C_three_three", "BKWThreeThree.sharp_budgets"}),
        ("bkw_local_shore", {"BKWLocalShore.remaining_nonempty", "BKWLocalShore.paint_correct", "BKWLocalShore.solve_correct", "BKWLocalShore.local_shore", "BKWLocalShore.conjecture_C", "BKWLocalShore.restriction_bounds", "BKWLocalShore.delete_edges"}),
        ("bkw_rectangle_components", {"BKWRectangleRestriction.pullback_lists", "BKWRectangleSubgraphs.rectangles", "BKWRectangleComponents.small_degree", "BKWRectangleComponents.isolated_component", "BKWRectangleComponents.componentwise", "BKWRectangleComponents.single_rectangle", "BKWRectangleComponents.punctured_case"}),
        ("cgmn_color_gap", {"CGMNColorGap.greedy_vertices", "CGMNColorGap.trimmed_extension", "CGMNColorGap.list_total_le", "CGMNColorGap.edge_le_total", "CGMNColorGap.gap_three", "CGMNColorGap.bad_edge_lists", "CGMNColorGap.gap_at_most_two_of_edge_equality", "CGMNColorGapBoundary.edgeless_parameters", "CGMNColorGapBoundary.bundle_parameters"}),
        ("cgmn_bipartite_gap", {"CGMNBipartiteGap.point_lower", "CGMNBipartiteGap.degree_plus_one", "CGMNBipartiteGap.edge_list_eq_degree", "CGMNBipartiteGap.no_vertices", "CGMNBipartiteGap.bipartite_gap_le_one", "CGMNBipartiteGap.replacement_attains"}),
    ):
        group = search[key]
        if group["status"] != "kernel_checked" or set(group["audited"]) != expected:
            raise RuntimeError(f"Incomplete local colouring audit: {key}")
        extra_roots.extend(group["audited"].values())
    gap_questions = search["cgmn_total_gap_questions"]
    for key, suffix in (("simple", "gap_two_question"), ("loopless_multigraph", "gap_two_multigraph_question")):
        name = "MathPapers.Combinatorics.CGMNColorGap." + suffix
        if (gap_questions[key] != {"status": "open_question", "declaration": name}
                or names.get(name) != "def" or name in reachable):
            raise RuntimeError(f"Open total-gap question must stay a statement: {name}")
    remarks = search["cgmn_nonregular_and_partial"]
    if remarks["status"] != "kernel_checked" or set(remarks["audited"]) != {
            "CGMNSubgraphColoring.choose_mono",
            "CGMNSubgraphColoring.ordinary_mono",
            "CGMNPartialTrace.impossible",
            "CGMNSubgraphRows.read_from",
            "CGMNSubdivisionSupport.core",
            "CGMNSubgraphObstruction.trace",
            "CGMNSubgraphObstruction.bad_lists",
            "CGMNSubgraphGap.ordinary_lower",
            "CGMNSubgraphGap.subgraph_gap",
            "CGMNSubgraphGap.support_gap",
            "CGMNSubgraphDegrees.maximum_degree",
            "CGMNSubgraphDegrees.missing_connector_degree",
            "CGMNSubgraphDegrees.added_isolated",
            "CGMNNonregularExamples.nonregular_gap",
            "CGMNPartialLower.bad_lists",
            "CGMNPartialLower.subdivision_only",
            "CGMNPartialDegrees.partial_regular",
            "CGMNPartialOrdinary.no_ordinary",
            "CGMNPartialExample.partial_k44",
            "CGMNPartialExample.replacement_size",
        }:
        raise RuntimeError("Incomplete CGMN final-remarks construction or colouring audit")
    implementation_roots = ("CGMNSubdivisionSupport.core",)
    for suffix, full_name in remarks["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect audit registration for {suffix}")
        if suffix in implementation_roots:
            if names.get(full_name) != "def" or full_name not in reachable:
                raise RuntimeError(f"Missing audited construction {full_name}")
        else:
            extra_roots.append(full_name)
    counted = search["cgmn_orientation_parity"]
    if counted["status"] != "kernel_checked" or set(counted["audited"]) != {
            "CGMNTournament.swap_degrees",
            "CGMNTournament.sign_swap",
            "CGMNTournament.sign_backwards",
            "CGMNTournament.ordered_of_distinct",
            "CGMNTournament.ordered_iff_transitive",
            "CGMNTournament.ordered_unique",
            "CGMNParity.toggle_twice",
            "CGMNParity.toggle_parity",
            "CGMNParity.lemma_10",
            "CGMNParity.corollary_unique",
            "CGMNOrientationParity.coefficient",
            "CGMNOrientationParity.integer_lists",
            "CGMNOrientationParity.theorem_9",
            "CGMNCliqueDirections.directionEquiv",
            "CGMNCliqueDirections.score_eq",
            "CGMNCliqueParity.reference_count",
            "CGMNCliqueParity.lemma_10",
            "CGMNCliqueParity.orientation_gap",
            "CGMNParityExamples.k3_nontransitive",
            "CGMNParityExamples.k2_nontransitive",
            "CGMNCliqueParity.underlying_eq",
            "CGMNCliqueParity.corollary_11",
            "CGMNSingleClique.lemma_2_2",
            "CGMNParityExamples.k2_reversed",
            "CGMNParityExamples.k3_any_reference",
        }:
        raise RuntimeError("Incomplete orientation-parity proof registration")
    implementation_roots = ("CGMNCliqueDirections.directionEquiv",)
    for suffix, full_name in counted["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect audit registration for {suffix}")
        if suffix in implementation_roots:
            if names.get(full_name) != "def" or full_name not in reachable:
                raise RuntimeError(f"Missing audited construction {full_name}")
        else:
            extra_roots.append(full_name)
    parts = search["bkw_forest_total"]
    if parts["status"] != "kernel_checked" or set(parts["audited"]) != {
            "BKWForestLeaves.exists_leaf",
            "BKWForestRank.unique_parent",
            "BKWForestOrder.key_injective",
            "BKWForestOrder.key_lt",
            "BKWForestOrder.child_budget",
            "BKWForestOrder.edge_predecessors",
            "BKWForestOrder.vertex_predecessors",
            "BKWForestOrder.slack",
            "BKWForestColoring.solve_rooted",
            "BKWForestColoring.forest_conjecture_C",
            "BKWForestBipartite.forest_bipartite",
            "BKWForestTime.time_bound",
            "BKWForestTime.measured_agrees",
            "BKWForestBundles.component_iff",
            "BKWForestBundles.bundle_lower",
            "BKWForestSharp.solve_optimal",
            "BKWForestSharp.ordinary_lower",
            "BKWForestSharp.exact_numbers",
        }:
        raise RuntimeError("Incomplete BKW forest proof registration")
    extra_roots.extend(parts["audited"].values())
    parts = search["bkw_prescribed_shore"]
    if parts["status"] != "kernel_checked" or set(parts["audited"]) != {
            "BKWShorePrecolor.local_edges",
            "BKWShorePrecolor.candidate_card",
            "BKWShorePrecolor.solve_correct",
            "BKWShorePrecolor.precolored_shore",
            "BKWShorePrecolor.component_picks",
            "BKWShorePrecolor.component_shore_local",
            "BKWShorePrecolor.conjecture_C_lists",
        }:
        raise RuntimeError("Incomplete BKW shore proof registration")
    extra_roots.extend(parts["audited"].values())
    parts = search["bkw_support_lists"]
    if parts["status"] != "kernel_checked" or set(parts["audited"]) != {
            "BKWSupportLists.good_block",
            "BKWSupportLists.support_vertices",
            "BKWSupportLists.solve_correct",
            "BKWSupportLists.mixed_budget",
            "BKWSupportLists.two_neighbours",
            "BKWEvenMulticircuit.even_multicircuit",
            "BKWSupportExamples.circuit_lists",
        }:
        raise RuntimeError("Incomplete BKW support proof registration")
    extra_roots.extend(parts["audited"].values())
    parts = search["bkw_core_lift"]
    if parts["status"] != "kernel_checked" or set(parts["audited"]) != {
            "BKWCoreSets.core_greatest",
            "BKWCoreSets.core_forest",
            "BKWCoreFill.addLeaf_correct",
            "BKWCoreInduced.seed_valid",
            "BKWCoreTransfer.solve_correct",
            "BKWCoreTransfer.mixed_iff_core",
            "BKWCoreCircuits.mixed",
            "BKWCoreSparse.obstructing_vertex",
            "BKWCoreReduction.conjecture_iff",
            "BKWCoreReduction.counterexample_core",
            "BKWCoreCircuitsTime.time_bound",
            "BKWCoreCircuitsTime.agrees",
            "BKWCoreLeaf.edge_room",
            "BKWCoreFill.restoreOn_correct",
            "BKWCoreTransfer.induced_mixed",
            "BKWCoreReduction.lift_at_core_degree",
            "BKWCoreCircuits.solve_correct",
            "BKWCoreSparse.solve_correct",
            "BKWCoreExamples.square_tail_mixed",
            "BKWCoreExamples.theta_leaf_mixed",
            "BKWCoreTime.restoreM",
            "BKWCoreCircuitsTime.supportM",
        }:
        raise RuntimeError("Incomplete BKW core proof registration")
    implementation_roots = ("BKWCoreTime.restoreM", "BKWCoreCircuitsTime.supportM")
    for suffix, full_name in parts["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect audit registration for {suffix}")
        if suffix in implementation_roots:
            if names.get(full_name) != "def" or full_name not in reachable:
                raise RuntimeError(f"Missing audited construction {full_name}")
        else:
            extra_roots.append(full_name)
    parts = search["bkw_edge_palettes"]
    if parts["status"] != "kernel_checked" or set(parts["audited"]) != {
            "BKWEdgePalette.trim_one",
            "BKWEdgePalette.edge_room",
            "BKWEdgePalette.solve_correct",
            "BKWEdgePaletteCommon.local_palettes",
            "BKWEdgePaletteCommon.common_palette",
            "BKWEdgePaletteRestrict.common_edges",
            "BKWEdgePaletteRestrict.local_edges",
            "BKWEdgePaletteStars.excluded_bound",
            "BKWEdgePaletteStars.solve_high",
            "BKWEdgePaletteStars.mixed",
            "BKWEdgePaletteMaximum.single_row",
            "BKWEdgePaletteMaximum.solve_maximum",
            "BKWEdgePaletteMaximum.simple_unique_maximum",
            "BKWEdgePaletteExamples.fork_colored",
            "BKWEdgePaletteExamples.parallel_restricted",
            "BKWEdgePaletteExamples.remote_double_mixed",
            "BKWEdgePaletteTime.agrees",
            "BKWEdgePaletteTime.time_bound",
            "BKWEdgePaletteTime.tight_time_bound",
            "BKWEdgePaletteTime.maximum_time_bound",
        }:
        raise RuntimeError("Incomplete BKW palettes proof registration")
    extra_roots.extend(parts["audited"].values())
    counted = search["ert_theta_core"]
    if counted["status"] != "kernel_checked" or set(counted["audited"]) != {
            "ERTPathLists.path_wide_or_uniform",
            "ERTThetaPairs.ends",
            "ERTTheta.theta_two_choosable",
            "ERTTheta.ert_theta",
            "ERTThetaParity.iff_even",
            "ERTCoreLists.core_iff",
            "ERTCoreLists.theta_components",
            "ERTTotal.local_lists",
            "ERTTotal.theta_core",
            "ERTTwoByMany.four_obstruction",
            "ERTTwoByMany.iff_three",
            "ERTTwoByMany.five_three",
            "ERTThetaAlgorithm.solve_sound",
            "ERTThetaAlgorithm.solve_complete",
            "ERTThetaAlgorithm.solve_tests",
        }:
        raise RuntimeError("Incomplete two-choosability and local total-list proof registration")
    extra_roots.extend(counted["audited"].values())
    counted = search["bkw_four_four"]
    if counted["status"] != "kernel_checked" or set(counted["audited"]) != {
            "BKWTensorDifference.coefficient",
            "BKWFourWeights.cubic_quotient",
            "BKWFourWeights.column_value",
            "BKWFourMissing.forced_of_nonzero",
            "BKWFourMissing.product_columns",
            "BKWFourPolynomial.moments",
            "BKWFourPolynomial.split_grid",
            "BKWFourGuards.admissible",
            "BKWFourGuards.guard_square",
            "BKWFourGuards.scalar_identity",
            "BKWFourTrace.sample_eq",
            "BKWFourTrace.folded_eq",
            "BKWScanBlocks.cut",
            "BKWScanBlocks.assemble",
            "BKWFourScan.numerical",
            "BKWFourCoefficient.coefficient_of_scan",
            "BKWFourLists.sufficient",
            "BKWFourFour.key_coefficient",
            "BKWFourFour.four_six_five",
            "BKWFourFour.conjecture_C_four_four",
            "BKWFourBoundary.edge_floor",
            "BKWFourBoundary.vertex_floor",
            "BKWFourFour.sharp_budgets",
        }:
        raise RuntimeError("Incomplete balanced K4,4 proof registration")
    extra_roots.extend(counted["audited"].values())
    result = search["cgmn_square_lists"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "CGMNLemmaEight.augmented_profile",
            "CGMNLemmaEight.profile_coloring",
            "CGMNSquareExtension.extend_star",
            "CGMNSquareExtension.hall_extension",
            "CGMNSquareExtension.triangular_square",
            "CGMNSquareExtension.separated_square",
            "CGMNSquareExtension.separated_square_total",
            "CGMNSquareExtension.high_total",
        }:
        raise RuntimeError("Incomplete cgmn_square_lists audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["cgmn_augmented_directions"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "CGMNCliqueRankTransport.unique_orientation",
            "CGMNCliqueRankTransport.edge_bijective",
            "CGMNCliqueRankTransport.choose",
            "CGMNAugmentedDirections.clique_partition",
            "CGMNAugmentedDirections.canonical_outdegrees",
            "CGMNAugmentedDirections.proposition_12",
            "CGMNAugmentedDirections.profile_coloring",
            "CGMNAugmentedDirections.lemma_8",
        }:
        raise RuntimeError("Incomplete cgmn_augmented_directions audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_small_bipartite"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWRectangleRestriction.pullback_profile",
            "BKWBalancedSubgraphs.pullback_uniform",
            "BKWBalancedSubgraphs.components",
            "BKWBalancedSubgraphs.three_profile",
            "BKWBalancedSubgraphs.three_components",
            "BKWBalancedSubgraphs.core_components",
            "BKWBalancedExamples.punctured_leaf_mixed",
            "BKWBalancedOrder.degree_le_opposite",
            "BKWBalancedOrder.thin_shore",
            "BKWBalancedOrder.either_shore",
            "BKWBalancedOrder.order_bound",
            "BKWBalancedOrder.six_vertices",
            "BKWThinRectangles.solve_local",
            "BKWThinRectangles.rectangle",
            "BKWThinRectangles.mixed",
        }:
        raise RuntimeError("Incomplete bkw_small_bipartite audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_regular_residual"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWRegularLists.used_all",
            "BKWRegularLists.fixed_iff",
            "BKWRegularLists.from_vertex",
            "BKWRegularLists.recover_vertex",
            "BKWRegularLists.regular_iff",
            "BKWSquareBadLists.split_iff",
            "BKWSquareBadLists.cannot_split",
            "BKWSquareBadLists.explicit_bad",
            "BKWSquareBadLists.surplus_two_iff",
            "BKWSquareBadLists.vertex_two_iff",
            "ATColorPartitions.partition",
            "ATColorPartitions.equal_shores",
            "ATColorPartitions.square_total",
            "ERTSevenTriples.row_obstruction",
            "ERTSevenTriples.nonchoosable",
            "ERTSevenTriples.total_obstruction",
            "ERTSevenTriples.exact_three_four",
            "ERTSevenTriples.exact_seven_eight",
        }:
        raise RuntimeError("Incomplete bkw_regular_residual audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    counted = search["bkw_five_five"]
    if counted["status"] != "kernel_checked" or set(counted["audited"]) != {
            "BKWFiveOrbit.sum_cyclic",
            "BKWFiveNorm.exponent_sum",
            "BKWFiveNorm.coeff_mono",
            "BKWFiveNorm.mixed_sum",
            "BKWFiveNorm.mixed_move",
            "BKWFiveNorm.invariant",
            "BKWFiveNorm.coeff_additive",
            "BKWFiveNorm.coeff_fold",
            "BKWFiveGraph.fold_block",
            "BKWFiveGraph.reduce_mod_five",
            "BKWFiveGraph.degree_bound",
            "BKWFiveGraph.all_conflicts",
            "BKWFiveGraph.separate",
            "BKWFiveLists.local_lists",
            "BKWFiveFoldedTerms.clique_terms",
            "BKWFiveFoldedTerms.coefficient_sum",
            "BKWFiveFoldedPermutations.good_of_powers",
            "BKWFiveFoldedPermutations.partner_powers",
            "BKWFiveFoldedPermutations.partner_sign",
            "BKWFiveFoldedValue.column_sum",
            "BKWFiveFoldedValue.count_rows",
            "BKWFiveFoldedValue.coefficient",
            "BKWFiveFive.coefficient_mod_five",
            "BKWFiveFive.coefficient_nonzero",
            "BKWFiveFive.matching_lists",
            "BKWFiveFive.conjecture_C_five_five",
            "BKWFiveFive.vertex_floor",
            "BKWFiveFive.sharp_budgets",
        }:
        raise RuntimeError("Incomplete balanced K5,5 proof registration")
    extra_roots.extend(counted["audited"].values())
    result = search["bkw_prime_folded_coefficient"]
    if result["status"] != "kernel_checked" or result["folded_polynomial_only"] is not True or set(result["audited"]) != {
            "BKWPrimeFoldedRanks.good_of_compatible",
            "BKWPrimeFoldedRanks.partner_compatible",
            "BKWPrimeFoldedOffsets.offsets_once",
            "BKWPrimeFoldedOffsets.negate_offset",
            "BKWPrimeFoldedOffsets.canonical_sign",
            "BKWPrimeFoldedCount.count_rows",
            "BKWPrimeFoldedTerms.clique_terms",
            "BKWPrimeFoldedTerms.coefficient_sum",
            "BKWPrimeFoldedValue.column_sum",
            "BKWPrimeFoldedValue.coefficient_factorial",
            "BKWPrimeFoldedValue.coefficient_nonzero",
            "BKWPrimeFoldedValue.prime_coefficient",
            "BKWPrimeFoldedExamples.two",
            "BKWPrimeFoldedExamples.five",
            "BKWPrimeFoldedExamples.same_order_three",
        }:
        raise RuntimeError("Incomplete bkw_prime_folded_coefficient audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    counted = search["bkw_prime_square"]
    if counted["status"] != "kernel_checked" or set(counted["audited"]) != {
            "BKWPrimeOrbit.fiber_count",
            "BKWPrimeOrbit.by_value",
            "BKWPrimeOrbit.sum_cyclic",
            "BKWPrimeNorm.exponent_sum",
            "BKWPrimeNorm.coeff_mono",
            "BKWPrimeNorm.mixed_sum",
            "BKWPrimeNorm.mixed_move",
            "BKWPrimeNorm.invariant",
            "BKWPrimeNorm.coeff_additive",
            "BKWPrimeNorm.coeff_fold",
            "BKWPrimeCells.negate_index",
            "BKWPrimeCells.folded_nodes",
            "BKWPrimeCells.fold_block",
            "BKWPrimeCells.reduce_mod_prime",
            "BKWPrimeDegree.pair_count",
            "BKWPrimeDegree.degree_bound",
            "BKWPrimeDegree.target_degree",
            "BKWPrimeClash.all_conflicts",
            "BKWPrimeClash.separate",
            "BKWPrimeLists.grid_budget",
            "BKWPrimeLists.local_lists",
            "BKWPrimeSquare.coefficient_mod_prime",
            "BKWPrimeSquare.coefficient_nonzero",
            "BKWPrimeSquare.matching_lists",
            "BKWPrimeSquare.conjecture_C_prime_square",
            "BKWPrimeSquare.sharp_budgets",
        }:
        raise RuntimeError("Incomplete balanced prime square proof registration")
    extra_roots.extend(counted["audited"].values())
    result = search["bkw_arbitrary_matching_lists"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMatchingExtension.exists_permutation",
            "BKWMatchingExtension.matching_iff_permutation",
            "BKWMatchingBudget.on_matching",
            "BKWMatchingBudget.either_shore",
            "BKWMatchingBudget.from_actual_sizes",
            "BKWMatchingObstruction.stars_card",
            "BKWMatchingObstruction.impossible",
            "BKWMatchingObstruction.all_orders",
            "BKWMatchingTables.indexed_iff",
            "BKWMatchingTables.bad_tables",
            "BKWPrimeMatchingLists.prescribed",
            "BKWPrimeMatchingLists.endpoint_tables",
            "BKWMatchingExamples.one",
            "BKWMatchingExamples.saving_five",
            "BKWMatchingExamples.seven_of_nine",
        }:
        raise RuntimeError("Incomplete bkw_arbitrary_matching_lists audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    counted = search["bkw_six_square"]
    if counted["status"] != "kernel_checked" or set(counted["audited"]) != {
            "BKWLatinBorder.restore",
            "BKWLatinSign.normalize_sign",
            "BKWLatinSign.signed_sum",
            "BKWLatinRelabel.conjugate_sum",
            "BKWLatinTrade.flips",
            "BKWLatinTrade.vanishes",
            "BKWLatinTypes.short_vanishes",
            "BKWLatinIndex.pack_correct",
            "BKWLatinClassify.block",
            "BKWLatinClassify.classified",
            "BKWLatinClassify.long_count",
            "BKWLatinSixReduction.index_sum",
            "BKWLatinSixReduction.compare_rows",
            "BKWLatinSixReduction.classified_sum",
            "BKWLatinSixReduction.reduced_sum",
            "BKWLatinSixReduction.shift_sum",
            "BKWSquareSixWeights.divided_eval",
            "BKWSquareSixColumns.column_value",
            "BKWSquareSixColumns.forced_of_nonzero",
            "BKWSquareSixColumns.forced_column",
            "BKWSquareSixBorder.read_ready",
            "BKWSquareSixBorder.interior_value",
            "BKWSquareSixPolynomial.degree_bound",
            "BKWSquareSixPolynomial.moments",
            "BKWSquareSixPolynomial.grid_extraction",
            "BKWSquareSixValue.vand_sign",
            "BKWSquareSixValue.column_weight",
            "BKWSquareSixValue.ready_score",
            "BKWSquareSixValue.nonzero_ready",
            "BKWSquareSixValue.coefficient_sum",
            "BKWSquareSixLists.output",
            "BKWSquareSixLists.local_lists",
            "BKWSquareSixConditional.coefficient_formula",
            "BKWSquareSixConditional.coefficient_of_count",
            "BKWSquareSixConditional.mixed_of_nonzero",
            "BKWSquareSixConditional.sharp_budgets",
            "BKWLatinSevenFiber.weight_correct",
            "BKWLatinSevenRows.sum_choices",
            "BKWLatinSevenCatalogue.quick_perm",
            "BKWLatinSevenCover.row_parity",
            "BKWLatinSevenMatch.hit_iff",
            "BKWLatinSevenWeight.joined_weight",
            "BKWLatinSevenJoinSum.counts_expanded",
            "BKWLatinSevenCorrect.fiber_tally",
            "BKWLatinSevenLookup.certified_lookup",
            "BKWLatinSevenLastTable.checked",
            "BKWLatinSevenLastTable.certified",
            "BKWLatinSevenFirstTable.checked",
            "BKWLatinSevenCount0.group_0",
            "BKWLatinSevenValue.tally",
            "BKWLatinSevenValue.signed_count",
            "BKWLatinSevenValue.populations",
            "BKWLatinSevenValue.fiber_card",
            "BKWLatinSevenValue.positive_card",
            "BKWLatinSevenValue.negative_card",
            "BKWSixSix.reduced_excess",
            "BKWSixSix.coefficient",
            "BKWSixSix.side_lists",
            "BKWSixSix.other_side_lists",
            "BKWSixSix.conjecture_C_six_six",
            "BKWSixSix.sharp_budgets",
        }:
        raise RuntimeError("Incomplete balanced six-square proof registration")
    extra_roots.extend(counted["audited"].values())
    result = search["hmt_three_choosability"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "HMTPartitionLayers.containing_count",
            "HMTPartitionLayers.layer_bound",
            "HMTPartitionLayers.theorem_1",
            "HMTMinimalPalette.minimal",
            "HMTMinimalPalette.pair_count",
            "HMTSmallOrders.nine_only",
            "HMTThirteenReduction.padded_nine",
            "HMTThirteenReduction.hits_thirteen",
            "HMTThirteenReduction.complete_thirteen",
            "HMTTheoremTwo.rectangles",
            "HMTTheoremTwo.bipartite_thirteen",
            "HMTTheoremTwo.fourteen",
            "HMTTheoremTwo.theorem_2",
            "HMTTheoremTwo.square_three",
            "HMTTheoremTwo.least_budget",
            "HMTNineOverlap.weight",
            "HMTNineOverlap.meeting",
            "HMTNineOverlap.remove_one",
            "HMTNineOverlap.heavy_bound",
            "HMTNineLinear.repeated",
            "HMTNineLinear.account",
            "HMTNineLinear.linear_bound",
            "HMTNineSixSeven.bad_bound",
            "HMTNineSixSeven.four_partition",
            "HMTNineSixSeven.nine_six_seven",
        }:
        raise RuntimeError("Incomplete hmt_three_choosability audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["hmt_recurrence"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "HMTSelectorParity.covers",
            "HMTParityCount.inside_count",
            "HMTParityCount.outside_count",
            "HMTRecurrenceRows.row_size",
            "HMTRecurrenceRows.left_trans",
            "HMTRecurrenceRows.right_trans",
            "HMTRecurrenceConstruction.inherited_cover",
            "HMTRecurrenceConstruction.non_hits",
            "HMTBadFamilies.from_graph",
            "HMTBadFamilies.to_graph",
            "HMTTheoremThree.order_step",
            "HMTTheoremThree.exists_bad",
            "HMTTheoremThree.least_assignment",
            "HMTTheoremThree.theorem_3",
            "HMTTheoremThree.least_three",
            "HMTCorollaryThree.least_one",
            "HMTCorollaryThree.least_two",
            "HMTCorollaryThree.forty",
            "HMTCorollaryThree.three_hundred_four",
            "HMTCorollaryThree.corollary_3_1",
            "HMTSquareWitness.square_rows",
            "HMTSquareWitness.vertex_bad",
            "HMTSquareWitness.total_witness",
            "HMTSquareWitness.four_surplus",
            "HMTSquareWitness.six_surplus",
            "HMTRecurrenceExamples.fano_ert",
            "HMTCrossLists.preserve",
            "HMTCrossLists.square_cross",
        }:
        raise RuntimeError("Incomplete hmt_recurrence audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["ack_asymmetric_threshold"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "ACKTransversals.blocked",
            "ACKTransversals.disjoint_rows",
            "ACKTransversals.small_sharp",
            "ACKProductLists.block_card",
            "ACKProductLists.transversal_card",
            "ACKProductLists.indexed",
            "ACKProductLists.obstruction",
            "ACKProductLists.proposition_5",
            "ACKProductLists.sharp",
            "ACKProductLists.fewer",
            "ACKResidualShore.edge_first",
            "ACKResidualShore.mixed",
            "BKWFourSubgraphs.four_profile",
            "BKWFourSubgraphs.four_components",
            "BKWFourSubgraphs.four_core",
            "BKWFourSubgraphs.three_five",
            "BKWFourSubgraphs.eight_vertices",
            "BKWFourSubgraphs.punctured_budget",
        }:
        raise RuntimeError("Incomplete ack_asymmetric_threshold audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["hmt_fixed_palette"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "HMTLayerOrders.ceil_bound",
            "HMTLayerOrders.certificate",
            "HMTLayerOrders.corollary_1_1",
            "HMTLayerOrders.mid_eq",
            "HMTLayerOrders.lower_of_table",
            "HMTLayerOrders.four_lower",
            "HMTLayerOrders.five_lower",
            "HMTLayerOrders.six_lower",
            "HMTLayerOrders.seven_lower",
            "HMTLayerOrders.eight_lower",
            "HMTPropertyB.attained",
            "HMTPropertyB.ground_mono",
            "HMTPropertyB.middle_bound",
            "HMTPropertyB.corollary_1_2",
            "HMTPropertyB.graph_witness",
            "HMTPropertyB.seven",
            "HMTPropertyB.m_three",
            "HMTPropertyB.exact_double",
            "HMTMiddleProduct.product_ratio",
            "HMTMiddleProduct.formula",
            "HMTMiddleProduct.erdos_product",
            "HMTSquareBudgets.order_suffices",
            "HMTSquareBudgets.square_upper",
            "HMTSquareBudgets.four_exact",
            "HMTSquareBudgets.five_exact",
            "HMTSquareBudgets.order_intervals",
        }:
        raise RuntimeError("Incomplete hmt_fixed_palette audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_eight_vertices"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCubicResidual.spared",
            "BKWCubicResidual.three_four",
            "BKWCubicShores.degree_profile",
            "BKWCubicThreeFour.mixed",
            "BKWCubicSmallOrder.unbalanced",
            "BKWCubicSmallOrder.seven",
            "BKWCubicGrid.signed_sum",
            "BKWCubicGrid.choose_slots",
            "BKWCubicPullback.table",
            "BKWCubicCube.coefficient_value",
            "BKWCubicCube.lists",
            "BKWCubicSplit.coefficient_value",
            "BKWCubicSplit.lists",
            "BKWCubicPatterns.matching",
            "BKWCubicPatterns.hall_failure",
            "BKWCubicTwins.twin_model",
            "BKWCubicTwins.classify",
            "BKWCubicTableIndex.missing_count",
            "BKWCubicSubgraph.subgraph",
            "BKWCubicHostCover.use_model",
            "BKWCubicHostCover.four_four",
            "BKWCubicEight.subcubic",
            "BKWCubicEight.eight",
            "BKWCubicEight.small_core",
            "BKWCubicEight.cube_exact",
            "BKWCubicChoiceSearch.found",
            "BKWCubicChoiceSearch.complete",
            "BKWCubicSearchTime.cost_bound",
            "BKWCubicSearchTime.objects_le",
            "BKWCubicAlgorithm.solve_correct",
            "BKWCubicAlgorithm.time",
        }:
        raise RuntimeError("Incomplete bkw_eight_vertices audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_integer_folded_coefficient"]
    if result["status"] != "kernel_checked" or result["folded_polynomial_only"] is not True or set(result["audited"]) != {
            "BKWIntegerFoldedRanks.forced",
            "BKWIntegerFoldedRanks.constructed",
            "BKWIntegerFoldedRanks.pair_sign",
            "BKWIntegerFoldedRanks.count_slice",
            "BKWIntegerFoldedSlices.slice_terms",
            "BKWIntegerFoldedSlices.terminal",
            "BKWIntegerFoldedSlices.coefficient_slice",
            "BKWIntegerFoldedValue.exact_coefficient",
            "BKWIntegerFoldedValue.standard",
            "BKWIntegerFoldedValue.proper_divisor",
            "BKWIntegerFoldedValue.prime_power",
            "BKWIntegerFoldedModuli.composite_factorial",
            "BKWIntegerFoldedModuli.same_order",
            "BKWIntegerFoldedModuli.four_exact",
            "BKWIntegerFoldedExamples.middle_slice",
            "BKWIntegerFoldedExamples.order_nine",
        }:
        raise RuntimeError("Incomplete bkw_integer_folded_coefficient audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_prime_solver"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWTrimRows.kept",
            "BKWTrimRows.room",
            "BKWTrimRows.originally",
            "BKWTrimRows.linear",
            "BKWTrimSearch.answer",
            "BKWTrimSearch.lift_legal",
            "BKWTrimSearch.complete",
            "BKWTrimSearch.cap_width",
            "BKWTrimSearch.time",
            "BKWPrimeSearch.same_matching",
            "BKWPrimeSearch.matching_correct",
            "BKWPrimeSearch.uniform_correct",
            "BKWPrimeSearch.linear_input",
            "BKWPrimeComponents.profile",
            "BKWPrimeComponents.uniform_host",
            "BKWPrimeComponents.separate_components",
            "BKWPrimeComponents.prime_degree",
        }:
        raise RuntimeError("Incomplete bkw_prime_solver audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_named_lists"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "CGMNRectangleSearch.rectangle",
            "CGMNRectangleSearch.lemma_8",
            "CGMNRectangleSearch.empty_shore",
            "CGMNRectangleSearch.linear_input",
            "BKWColorLabels.cardinal",
            "BKWColorLabels.in_range",
            "BKWColorLabels.decoded_row",
            "BKWColorLabels.restore",
            "BKWColorLabels.mixed",
            "BKWPaletteSolver.unpack_encoded",
            "BKWPaletteSolver.recover_good",
            "BKWPaletteSolver.succeeds",
            "BKWPaletteSolver.same_edges",
            "BKWPaletteSolver.matching_correct",
            "BKWPaletteSolver.prime_correct",
            "BKWPaletteSolver.rectangle_correct",
            "BKWPaletteSolver.empty",
            "BKWPaletteWork.colors",
            "BKWPaletteWork.cost",
            "BKWPaletteWork.trimmed_entries",
            "BKWPaletteCost.answer",
            "BKWPaletteCost.linear_input",
            "BKWNamedLists.short_edges",
            "BKWNamedLists.matching",
            "BKWNamedLists.prime",
            "BKWNamedLists.rectangle",
            "BKWNamedLists.empty",
            "BKWNamedLists.linear_input",
        }:
        raise RuntimeError("Incomplete bkw_named_lists audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_nine_vertices"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWTwoHighShore.common_bound",
            "BKWTwoHighShore.vertices",
            "BKWTwoHighShore.mixed",
            "BKWCubicNineOrder.count_high",
            "BKWCubicNineOrder.four_five",
            "BKWCubicNineOrder.subcubic",
            "BKWComponentAssembly.assemble",
            "BKWComponentAssembly.mixed",
            "BKWSmallComponents.eight",
            "BKWSmallComponents.core_eight",
            "BKWSmallComponents.core_nine_subcubic",
            "BKWPartialHost.on_subset",
            "BKWPartialHost.one_last",
            "BKWPartialHost.representatives",
            "BKWPartialHost.first_set",
            "BKWLightGrid.assemble",
            "BKWLightGridBridge.scan_eq",
            "BKWFourFiveBlocks.numerical",
            "BKWFourFiveCollision.coefficient_value",
            "BKWFourFiveCollision.lists",
            "BKWFourFivePatterns.col_injective",
            "BKWFourFivePatterns.normalize",
            "BKWFourFivePatterns.classify",
            "BKWFourFiveHosts.split_lists",
            "BKWFourFiveHosts.star_lists",
            "BKWFourFiveHosts.lists",
            "BKWFourFiveTransfer.mixed",
            "BKWMixedNine.large_ordered",
            "BKWMixedNine.nine",
            "BKWMixedNine.components",
            "BKWMixedNine.core_components",
            "BKWMixedNine.necessary_component",
            "BKWMixedNineAlgorithm.solve_correct",
            "BKWMixedNineAlgorithm.time",
        }:
        raise RuntimeError("Incomplete bkw_nine_vertices audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["cgmn_short_rectangle_lists"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "CGMNTailRectangle.fill_room",
            "CGMNTailRectangle.embedded",
            "CGMNTailRectangle.ordered",
            "CGMNTailRectangle.total",
            "CGMNProfileMinimum.lower",
            "CGMNProfileMinimum.attained",
            "CGMNProfileMinimum.minimum",
            "CGMNColumnSelection.nested_hall",
            "CGMNColumnSelection.permute",
            "CGMNColumnSelection.profile",
            "CGMNShortRows.union_test",
            "CGMNShortRows.at_most_one",
            "CGMNShortRows.rectangle",
            "CGMNShortRows.short_per_row",
            "CGMNShortRows.shared_long",
            "CGMNProfileSearch.trimmed",
            "CGMNProfileSearch.encoded",
            "CGMNProfileSearch.natural",
            "CGMNProfileSearch.arbitrary",
            "CGMNProfileSearch.one_short",
            "CGMNColumnAlgorithm.probe_spec",
            "CGMNColumnAlgorithm.push_valid",
            "CGMNColumnCorrect.fresh",
            "CGMNColumnCorrect.sound",
            "CGMNColumnCorrect.complete",
            "CGMNColumnCorrect.decision",
            "CGMNColumnCorrect.time",
            "CGMNRecognizedRectangle.reordered",
            "CGMNRecognizedRectangle.recognized",
            "CGMNRecognizedRectangle.measured",
        }:
        raise RuntimeError("Incomplete cgmn_short_rectangle_lists audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_ten_cubic_hosts"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWRegularShoreEquality.missing",
            "BKWRegularShoreEquality.matched",
            "BKWRegularShoreEquality.balanced",
            "BKWRegularShoreEquality.rectangle",
            "BKWCubicTenOrdinary.four_impossible",
            "BKWCubicTenOrdinary.cycle_exact",
            "BKWCubicTenOrdinary.split_exact",
            "BKWTenMissingCycleBlocks.numerical",
            "BKWTenMissingSplitBlocks.numerical",
            "BKWTenMissingCycle.coefficient_value",
            "BKWTenMissingSplit.coefficient_value",
            "BKWTenMissingCycle.lists",
            "BKWTenMissingSplit.lists",
            "BKWCubicTenBounds.mixed",
            "BKWCubicTenBounds.cycle_list_exact",
            "BKWCubicTenBounds.split_list_bounds",
            "BKWCubicTenAlgorithms.correct",
            "BKWCubicTenAlgorithms.time_for_slots",
            "BKWCubicTenAlgorithms.time",
        }:
        raise RuntimeError("Incomplete bkw_ten_cubic_hosts audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["cgmn_partial_upper"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "CGMNPartialGlue.at_private",
            "CGMNPartialGlue.at_terminal",
            "CGMNPartialGlue.at_external",
            "CGMNPartialGlue.assemble",
            "CGMNExteriorStars.port_value",
            "CGMNExteriorStars.prepare",
            "CGMNPartialBlockJoin.join",
            "CGMNPartialListUpper.connector_ends",
            "CGMNPartialListUpper.extend",
            "CGMNPartialListUpper.independent_lists",
            "CGMNPartialListUpper.total",
            "CGMNPartialEqual.equal_of_obstruction",
            "CGMNPartialEqual.exact_thresholds",
            "CGMNPartialComplete.independent",
            "CGMNPartialComplete.connected",
            "CGMNPartialComplete.partial_square",
            "CGMNPartialComplete.fifty_vertices",
            "CGMNPartialBipartition.lift",
            "CGMNPartialBipartition.port_color",
            "CGMNPartialBipartition.descend",
            "CGMNPartialBipartition.equivalence",
            "CGMNPartialTransfer.from_base",
            "CGMNPartialTransfer.bipartite_upper",
            "CGMNPartialTransfer.support_exact",
            "CGMNPartialShortBlocks.block",
            "CGMNPartialShortBlocks.independent_lists",
            "CGMNPartialColorSearch.natural",
            "CGMNPartialColorSearch.solve",
            "CGMNPartialColorSearch.on_replacement",
            "CGMNPartialColorSearch.work",
            "CGMNPartialNumbering.numbered_upper",
            "CGMNPartialNumbering.correct",
            "CGMNPartialNumbering.input_bound",
        }:
        raise RuntimeError("Incomplete cgmn_partial_upper audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_component_solver"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWComponentTables.root_part",
            "BKWComponentTables.root_root",
            "BKWComponentTables.read_key",
            "BKWComponentTables.selected",
            "BKWComponentTables.local_valid",
            "BKWComponentSearch.read",
            "BKWComponentSearch.assemble_correct",
            "BKWComponentSearch.of_components",
            "BKWComponentSearch.nine",
            "BKWComponentSearch.global_budget",
            "BKWComponentWork.under_ceiling",
            "BKWComponentWork.input_subset",
            "BKWComponentWork.vertex_owner",
            "BKWComponentWork.edge_owner",
            "BKWComponentWork.partition_bound",
            "BKWComponentWork.input_once",
            "BKWComponentBound.local_work",
            "BKWComponentBound.all_components",
            "BKWComponentBound.degree_bound",
            "BKWComponentBound.nine",
            "BKWComponentCore.correct",
            "BKWComponentClock.agrees",
            "BKWComponentClock.charged",
            "BKWComponentClock.structural_polynomial",
            "BKWComponentClock.nine",
            "BKWComponentCoreClock.agrees",
            "BKWComponentCoreClock.entries_le",
            "BKWComponentCoreClock.nine",
            "BKWComponentCoreClock.colored",
        }:
        raise RuntimeError("Incomplete bkw_component_solver audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_ten_subcubic"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCubicTenShores.imbalanced",
            "BKWCubicTenShores.small_shore",
            "BKWCubicTenShores.reduce_balanced",
            "BKWCubicTenPeel.restore_valid",
            "BKWCubicTenPeel.peel",
            "BKWCubicTenPeel.from_eight",
            "BKWCubicTenExceptions.host0",
            "BKWCubicTenExceptions.host1",
            "BKWCubicTenExceptions.host2",
            "BKWCubicTenBoardCase0.verified",
            "BKWCubicTenBoardCase1.verified",
            "BKWCubicTenBoardCase2.verified",
            "BKWCubicTenBoardProof.first_row",
            "BKWCubicTenBoardProof.sorted",
            "BKWCubicTenBoardProof.select",
            "BKWCubicTenBoardCover.sorted_test",
            "BKWCubicTenBoardCover.read",
            "BKWCubicTenBoardCover.cover",
            "BKWCubicTenHostFamily.lists",
            "BKWCubicTenTransfer.degree_count",
            "BKWCubicTenTransfer.transfer",
            "BKWCubicTenTransfer.balanced",
            "BKWCubicTenCore.five_four",
            "BKWCubicTenCore.mixed",
            "BKWCubicTenCore.core_components",
            "BKWCubicTenCore.slot_bound",
            "BKWCubicTen.checked",
            "BKWCubicTen.mixed",
            "BKWCubicTen.core_components",
            "BKWCubicTen.necessary_component",
            "BKWCubicTen.solve_correct",
            "BKWCubicTen.time",
        }:
        raise RuntimeError("Incomplete bkw_ten_subcubic audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_ten_high_degree"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "ACKFourPairPacking.disjoint_templates",
            "ACKFourPairPacking.overlap_templates",
            "ACKFourPairPacking.project",
            "ACKFourPairThreshold.overlap",
            "ACKFourPairThreshold.positive",
            "ACKFourPairBoundary.obstruction",
            "ACKFourPairBoundary.exact_threshold",
            "BKWHardShore.vertices",
            "BKWHardShore.local_edges_first",
            "BKWFourShoreFive.universal",
            "BKWFourShoreFive.full_bound",
            "BKWFourShoreFive.local_profile",
            "BKWFourShoreFive.mixed",
            "BKWTenHighOrder.square",
            "BKWTenHighOrder.ordered",
            "BKWTenHighOrder.high",
            "BKWTenHighAlgorithm.slots",
            "BKWTenHighAlgorithm.solve_correct",
            "BKWTenHighAlgorithm.time",
            "BKWTenHighExamples.five_edges",
        }:
        raise RuntimeError("Incomplete bkw_ten_high_degree audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["cgmn_short_density"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "CGMNShortDensity.prefix_le_suffix",
            "CGMNShortDensity.prefix_average",
            "CGMNShortDensity.sorted_prefix",
            "CGMNDensityProfile.prefix_room",
            "CGMNDensityProfile.common_sub",
            "CGMNDensityProfile.sorted_checks",
            "CGMNDensityProfile.total_checks",
            "CGMNDensityBoundary.at_zero",
            "CGMNDensityBoundary.necessary",
            "CGMNDensityBoundary.missing_columns",
            "CGMNDensityBoundary.separated_count",
            "CGMNDensityBoundary.separated_iff",
            "CGMNDensityBoundary.full_row_count",
            "CGMNDensityBoundary.full_row_fails",
            "CGMNDensityColoring.matrix",
            "CGMNDensityColoring.trimmed_search",
            "CGMNDensityColoring.paint",
            "CGMNDensityColoring.few_short",
            "CGMNDensityColoring.with_common",
        }:
        raise RuntimeError("Incomplete cgmn_short_density audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["cgmn_connector_budgets"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "CGMNConnectorLoss.short_iff",
            "CGMNConnectorLoss.loss_count",
            "CGMNConnectorLoss.residual_block",
            "CGMNConnectorLoss.block",
            "CGMNAssignedConnectors.incident_hall",
            "CGMNAssignedConnectors.assignment",
            "CGMNAssignedConnectors.select_ports",
            "CGMNAssignedConnectors.distinct_ends",
            "CGMNConnectorChoice.per_edge",
            "CGMNConnectorChoice.one_zero",
            "CGMNConnectorChoice.all_ports",
            "CGMNConnectorBudget.extend",
            "CGMNConnectorBudget.oriented",
            "CGMNConnectorMass.heavy_bound",
            "CGMNConnectorMass.choose",
            "CGMNConnectorMass.local_mass",
            "CGMNConnectorMass.charged_palette",
            "CGMNConnectorMass.large_connectors",
            "BKWLocalBudgetSearch.kept",
            "BKWLocalBudgetSearch.encoded",
            "BKWLocalBudgetSearch.natural",
            "BKWLocalBudgetSearch.solve",
            "CGMNConnectorAlgorithm.numbered",
            "CGMNConnectorAlgorithm.correct",
            "CGMNConnectorAlgorithm.cost",
        }:
        raise RuntimeError("Incomplete cgmn_connector_budgets audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_six_core_profile"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCoreListProfile.padded_supply",
            "BKWCoreListProfile.scan_pad",
            "BKWCoreListProfile.scan_edges",
            "BKWCoreListProfile.vertex_room",
            "BKWCoreListProfile.add_leaf",
            "BKWCoreListProfile.restore",
            "BKWCoreListProfile.solve_correct",
            "BKWCoreFringeBudget.bundle_bound",
            "BKWCoreFringeBudget.simple_bundle",
            "BKWCoreFringeBudget.enough",
            "BKWCoreFringeBudget.simple_room",
            "BKWSixSubgraphs.layout_profile",
            "BKWSixSubgraphs.layout_uniform",
            "BKWSixSubgraphs.components_profile",
            "BKWSixSubgraphs.components_uniform",
            "BKWSixCoreSubgraphs.core_profile",
            "BKWSixCoreSubgraphs.core_parallel",
            "BKWSixCoreSubgraphs.induced_simple",
            "BKWSixCoreSubgraphs.core_simple",
            "BKWSixCoreSubgraphs.core_uniform",
            "BKWSixTransferEdges.sample_coloring",
        }:
        raise RuntimeError("Incomplete bkw_six_core_profile audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_five"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownCatalogue.encode_mem",
            "BKWCrownLatinExhaustion.exhaustive",
            "BKWCrownLatinSign.score_sum",
            "BKWCrownLatinValue.positive_card",
            "BKWCrownLatinValue.negative_card",
            "BKWCrownLatinValue.card",
            "BKWCrownLatinValue.signed_count",
            "BKWCrownGrid.aligned",
            "BKWCrownGrid.diagonal_injective",
            "BKWCrownPolynomial.formula_ne_zero",
            "BKWCrownPolynomial.extract",
            "BKWCrownWeights.vand_permutation",
            "BKWCrownWeights.paint_score",
            "BKWCrownCoefficient.coefficient_by_sign",
            "BKWCrownSelection.select",
            "BKWCrownEndpoints.cross_iff",
            "BKWCrownEndpoints.realize",
            "BKWCrown.coefficient",
            "BKWCrown.lists",
            "BKWCrown.list_number",
        }:
        raise RuntimeError("Incomplete bkw_crown_five audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_prime_crown_excess"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownOrbit.fixed_weight",
            "BKWCrownCharacter.character_unit",
            "BKWCrownCharacter.quadratic",
            "BKWCrownCharacter.mobius_sum",
            "BKWCrownCharacter.sign_sum_eq",
            "BKWCrownCharacter.residue_ne_zero",
            "BKWCrownFunction.linear_fixed",
            "BKWCrownFunction.additive",
            "BKWCrownFunction.fixed_form",
            "BKWCrownFixed.shift_sign",
            "BKWCrownFixed.even_translation",
            "BKWCrownFixed.linear_sign",
            "BKWCrownFixed.complete_sum",
            "BKWCrownFixed.complete_nonzero",
            "BKWCrownDiagonal.formula",
            "BKWCrownDiagonal.extend_fixed",
            "BKWCrownExcess.invariant",
            "BKWCrownExcess.extend_weight",
            "BKWCrownExcess.excess_mod",
            "BKWCrownExcess.excess_ne_zero",
            "BKWCrownTransport.transport_sign",
            "BKWCrownTransport.signed_count",
        }:
        raise RuntimeError("Incomplete bkw_prime_crown_excess audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_general"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownGeneralMoment.weight_ne_zero",
            "BKWCrownGeneralMoment.moment",
            "BKWCrownGeneralGrid.aligned",
            "BKWCrownGeneralGrid.diagonal_injective",
            "BKWCrownGeneralPolynomial.formula_ne_zero",
            "BKWCrownGeneralPolynomial.degree_bound",
            "BKWCrownGeneralPolynomial.extract",
            "BKWCrownGeneralWeights.scale_ne_zero",
            "BKWCrownGeneralWeights.vand_permutation",
            "BKWCrownGeneralWeights.paint_score",
            "BKWCrownGeneralCoefficient.weighted_identity",
            "BKWCrownGeneralCoefficient.coefficient_iff",
            "BKWCrownGeneralCoefficient.coefficient",
            "BKWCrownGeneralSelection.select",
            "BKWCrownGeneralSelection.prime_grid",
            "BKWCrownGeneralGraph.cross_iff",
            "BKWCrownGeneralGraph.maximum",
            "BKWCrownGeneralEndpoints.realize",
            "BKWCrownGeneralLists.lists_of_excess",
            "BKWCrownGeneralLists.lists",
            "BKWCrownGeneralLists.list_number",
            "BKWCrownGeneralLists.conjecture_C",
            "BKWCrownGeneralGraph.bipartite",
        }:
        raise RuntimeError("Incomplete bkw_crown_general audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_four_shore_degree_four"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWTenFourResidual.separated",
            "BKWTenFourResidual.free_bound",
            "BKWTenFourResidual.two_free",
            "BKWTenFourResidual.one_free",
            "BKWTenFourResidual.weighted",
            "BKWTenFourPairs.rigid",
            "BKWTenFourForce.avoid_color",
            "BKWTenFourForce.prescribe",
            "BKWTenFourForce.tight",
            "BKWTenFourPartition.vertices",
            "BKWTenFourPartition.finish",
            "BKWTenFourOne.pad",
            "BKWTenFourOne.one",
            "BKWTenFourTwo.obstruction",
            "BKWTenFourTwo.two",
            "BKWTenFourColumns.excess",
            "BKWTenFourColumns.no_full",
            "BKWTenFourColumns.minimum",
            "BKWTenFourShore.narrow",
            "BKWTenFourShore.degree_four",
            "BKWTenFourExamples.lists0",
            "BKWTenFourExamples.lists1",
            "BKWTenFourExamples.lists2",
        }:
        raise RuntimeError("Incomplete bkw_four_shore_degree_four audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_exact"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownExact.moment_prod",
            "BKWCrownExact.weight_row",
            "BKWCrownExact.mass_links",
            "BKWCrownExact.links_sign",
            "BKWCrownExact.signed_mass",
            "BKWCrownExact.scale_value",
            "BKWCrownExact.exact_coefficient",
            "BKWCrownExactPrime.signed_sum",
            "BKWCrownExactPrime.factor",
            "BKWCrownExactPrime.quotient_nonzero",
            "BKWCrownExactPrime.exact_power",
        }:
        raise RuntimeError("Incomplete bkw_crown_exact audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_four"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownFourLatin.forced",
            "BKWCrownFourLatin.row",
            "BKWCrownFourLatin.classify",
            "BKWCrownFourLatin.card",
            "BKWCrownFourLatin.positive",
            "BKWCrownFourLatin.signed_sum",
            "BKWCrownFour.coefficient",
            "BKWCrownFour.lists",
            "BKWCrownFour.list_number",
            "BKWCrownFourComparison.position_slot",
            "BKWCrownFourComparison.orientations",
            "BKWCrownFourComparison.coefficients",
            "BKWCrownFourComparison.cube",
        }:
        raise RuntimeError("Incomplete bkw_crown_four audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_boundary"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownBoundary.excess_one",
            "BKWCrownBoundary.excess_two",
            "BKWCrownBoundary.coefficient_one",
            "BKWCrownBoundary.coefficient_two",
            "BKWCrownBoundary.forest",
            "BKWCrownBoundary.one",
            "BKWCrownBoundary.two",
            "BKWCrownBoundary.no_two",
            "BKWCrownBoundary.small",
            "BKWCrownBoundary.small_conjecture_C",
        }:
        raise RuntimeError("Incomplete bkw_crown_boundary audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_ten_five_reduction"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWTenFourMaximal.blocked",
            "BKWTenFourMaximal.five_by_five",
            "BKWTenFourBoardGraph.data_bounded",
            "BKWTenFourBoardGraph.inclusion",
            "BKWTenFivePeel.base",
            "BKWTenFivePeel.peel",
            "BKWTenFiveHosts.lists0",
            "BKWTenFiveHosts.lists1",
            "BKWTenFiveHosts.lists2",
            "BKWTenFiveHosts.lists3",
            "BKWTenFiveFrame.fork",
            "BKWTenFiveShape.corner",
            "BKWTenFiveShape.marked",
            "BKWTenFiveShape.shapes",
            "BKWTenFiveTransfer.crown",
            "BKWTenFiveTransfer.maximal_case",
            "BKWTenFiveReduction.square",
            "BKWTenFiveReduction.necessary",
            "BKWTenFiveReduction.dense",
            "BKWTenFiveReduction.equivalence",
            "BKWTenFiveAlgorithm.outside",
            "BKWTenFiveAlgorithm.solve_correct",
            "BKWTenFiveAlgorithm.time",
        }:
        raise RuntimeError("Incomplete bkw_ten_five_reduction audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_plus"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownPlusAction.invariant",
            "BKWCrownPlusAction.sum_fixed",
            "BKWCrownPlusFill.filled",
            "BKWCrownPlusFill.complement_off",
            "BKWCrownPlusFill.complement",
            "BKWCrownPlusFill.bottom",
            "BKWCrownPlusLift.row_eq",
            "BKWCrownPlusLift.col_eq",
            "BKWCrownPlusLift.last_row",
            "BKWCrownPlusLift.last_col",
            "BKWCrownPlusLift.liftPerm_sign",
            "BKWCrownPlusLift.parity_lift",
            "BKWCrownPlusBijection.fixed_ext",
            "BKWCrownPlusBijection.restore",
            "BKWCrownPlusBijection.extract_lift",
            "BKWCrownPlusBijection.weighted",
            "BKWCrownPlusBijection.nonzero",
            "BKWCrownPlusLists.transport_sign",
            "BKWCrownPlusLists.residue",
            "BKWCrownPlusLists.signed_mod",
            "BKWCrownPlusLists.lists",
            "BKWCrownPlusLists.list_number",
            "BKWCrownPlusLists.conjecture_C",
            "BKWCrownPlusPower.factor",
            "BKWCrownPlusPower.quotient_nonzero",
            "BKWCrownPlusPower.exact_power",
            "BKWCrownPlusSmall.small",
            "BKWCrownPlusSmall.small_conjecture_C",
        }:
        raise RuntimeError("Incomplete bkw_crown_plus audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_four_width"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWWidthPacking.bound",
            "BKWWidthPacking.packed",
            "BKWWidthDeficit.reduce",
            "BKWWidthDeficit.sufficient",
            "BKWWidthThreshold.volume",
            "BKWWidthThreshold.local_lists",
            "BKWWidthThreshold.threshold",
            "BKWWidthThreshold.boundary",
            "BKWWidthLarge.critical",
            "BKWWidthLarge.directed",
            "BKWWidthLarge.either",
            "BKWWidthLarge.order_bound",
            "BKWWidthFour.core_order",
            "BKWWidthFour.cubic",
            "BKWWidthFour.mixed",
            "BKWWidthFour.four",
            "BKWWidthOrder.direct",
            "BKWWidthOrder.either",
            "BKWWidthOrder.order_bound",
            "BKWWidthOrder.twenty",
        }:
        raise RuntimeError("Incomplete bkw_four_width audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_residue"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownMultiplier.scaled",
            "BKWCrownMultiplier.multiplier_power",
            "BKWCrownMultiplier.pair_count",
            "BKWCrownMultiplier.value",
            "BKWCrownMultiplier.character_sum",
            "BKWCrownMultiplier.weight_sum",
            "BKWCrownResidue.finite_sum",
            "BKWCrownResidue.prime_excess",
            "BKWCrownResidue.plus_excess",
            "BKWCrownResidue.prime_quotient",
            "BKWCrownResidue.plus_quotient",
            "BKWCrownResidue.lift_congruence",
            "BKWCrownResidue.prime_coefficient",
            "BKWCrownResidue.plus_coefficient",
        }:
        raise RuntimeError("Incomplete bkw_crown_residue audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["ack_binary_deficit"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "ACKBinarySplit.forced",
            "ACKBinarySplit.other",
            "ACKBinaryPositive.joined",
            "ACKBinaryPositive.positive",
            "ACKBinaryExact.triangle_bad",
            "ACKBinaryExact.obstruction",
            "ACKBinaryExact.exact_threshold",
            "ACKBinaryExact.five_rows",
            "ACKBinaryDeficit.sufficient",
            "ACKBinaryDeficit.directed",
            "ACKBinaryDeficit.seven",
            "ACKBinaryDeficit.seventeen",
        }:
        raise RuntimeError("Incomplete ack_binary_deficit audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_divisor"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownDivisorAction.invariant",
            "BKWCrownDivisorAction.sum_fixed",
            "BKWCrownDivisorTwist.boundary",
            "BKWCrownDivisorTwist.col_shift",
            "BKWCrownDivisorTwist.untwist",
            "BKWCrownDivisorTwist.col_sign",
            "BKWCrownDivisorTwist.row_sign",
            "BKWCrownDivisorTwist.sign_twist",
            "BKWCrownDivisorCancel.moved",
            "BKWCrownDivisorCancel.opposite",
            "BKWCrownDivisorCancel.cancel",
            "BKWCrownDivisorCancel.transport_sign",
            "BKWCrownDivisorCancel.excess_zero",
            "BKWCrownDivisorCancel.excess_dvd",
            "BKWCrownDivisorThree.positive",
            "BKWCrownDivisorThree.signed_sum",
            "BKWCrownDivisorThree.coefficient",
            "BKWCrownDivisor.square_of_excess",
            "BKWCrownDivisor.square_of_gap",
            "BKWCrownDivisor.necessary",
            "BKWCrownDivisor.sufficient",
            "BKWCrownDivisor.signed_iff",
            "BKWCrownDivisor.square_iff",
            "BKWCrownDivisor.square_iff_signed",
            "BKWCrownDivisor.residue",
        }:
        raise RuntimeError("Incomplete bkw_crown_divisor audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_host_four"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWHostSixGrid.coefficient",
            "BKWHostSixGrid.signed_sum",
            "BKWHostSixLight.assemble",
            "BKWHostSixLightBridge.scan_eq",
            "BKWHostFourBlocks.numerical",
            "BKWHostFour.scan_value",
            "BKWHostFour.coefficient_value",
            "BKWHostFour.lists4",
        }:
        raise RuntimeError("Incomplete bkw_host_four audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_ten_final"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWTenFinal.mixed",
            "BKWTenFinal.solve_correct",
            "BKWTenFinal.time",
            "BKWTenFinalCore.local_case",
            "BKWTenFinalCore.core_components",
            "BKWTenFinalCore.small_components",
            "BKWTenFinalCore.necessary",
        }:
        raise RuntimeError("Incomplete bkw_ten_final audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_host"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownHostEmbedding.join_bijective",
            "BKWCrownHostEmbedding.embed",
            "BKWCrownHostEmbedding.restrict",
            "BKWCrownHostRegular.degree_sum",
            "BKWCrownHostRegular.balanced",
            "BKWCrownHostRegular.unique_missing",
            "BKWCrownHostRegular.partition",
            "BKWCrownHostRegular.matching",
            "BKWCrownHost.host",
            "BKWCrownHost.upper",
            "BKWCrownHost.upper_of_excess",
            "BKWCrownHost.one_lower",
            "BKWCrownHost.lower",
            "BKWCrownHost.exact_matching",
            "BKWCrownHost.mixed_matching",
            "BKWCrownHost.exact_regular",
            "BKWCrownHost.regular_conjecture_C",
            "BKWCrownHostExamples.path_exact",
            "BKWCrownHostExamples.no_matching",
            "BKWCrownHostExamples.small_regular",
        }:
        raise RuntimeError("Incomplete bkw_crown_host audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_hall"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownHall.outside",
            "BKWCrownHall.into_hall",
            "BKWCrownHall.matching",
            "BKWCrownHall.no_large",
            "BKWCrownHall.matching_iff",
            "BKWCrownHall.exact_no_large",
            "BKWCrownHall.mixed_no_large",
            "BKWCrownHallCommon.common_one",
            "BKWCrownHallCommon.degree_bound",
            "BKWCrownHallCommon.common_bound",
            "BKWCrownHallCommon.no_large_of_common",
            "BKWCrownHallCommon.no_large_of_no_four",
            "BKWCrownHallCommon.exact_common",
            "BKWCrownHallCommon.exact_no_four",
            "BKWCrownHallCommon.mixed_no_four",
            "BKWCrownHallSparse.area",
            "BKWCrownHallSparse.no_large_sparse",
            "BKWCrownHallSparse.exact_sparse",
            "BKWCrownHallSparse.mixed_sparse",
            "BKWCrownHallSparse.tight",
        }:
        raise RuntimeError("Incomplete bkw_crown_hall audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_core"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownCoreLeaf.vertex_bound",
            "BKWCrownCoreLeaf.scan_edges",
            "BKWCrownCoreLeaf.add_leaf",
            "BKWCrownCoreLeaf.restore_uniform",
            "BKWCrownCoreTransfer.solve_uniform",
            "BKWCrownCoreTransfer.lift_uniform",
            "BKWCrownCoreTransfer.reserve_of_lists",
            "BKWCrownCoreTransfer.uniform_iff",
            "BKWCrownCoreTransfer.saturation",
            "BKWCrownCoreTransfer.max_iff",
            "BKWCrownCore.simple_room",
            "BKWCrownCore.upper",
            "BKWCrownCore.exact_core",
            "BKWCrownCore.exact_hall",
            "BKWCrownCore.exact_regular_core",
            "BKWCrownCore.simple_iff",
            "BKWCrownCoreExamples.fails",
            "BKWCrownCoreExamples.succeeds",
            "BKWCrownCoreExamples.relaxed",
            "BKWCrownCoreExamples.edgeless",
        }:
        raise RuntimeError("Incomplete bkw_crown_core audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_numbers"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownNumbersPalette.ordinary_induced",
            "BKWCrownNumbersPalette.ordinary_lift",
            "BKWCrownNumbersPalette.cap_room",
            "BKWCrownNumbersThreshold.no_vertices",
            "BKWCrownNumbersThreshold.list_iff",
            "BKWCrownNumbersThreshold.ordinary_iff",
            "BKWCrownNumbersThreshold.list_least",
            "BKWCrownNumbersThreshold.ordinary_least",
            "BKWCrownNumbersThreshold.finite_budget",
            "BKWCrownNumbers.list_min",
            "BKWCrownNumbers.ordinary_min",
            "BKWCrownNumbers.list_formula",
            "BKWCrownNumbers.ordinary_formula",
            "BKWCrownNumbers.comparison",
            "BKWCrownNumbers.gap",
            "BKWCrownNumbers.gap_le",
            "BKWCrownNumbers.equal_iff",
            "BKWCrownNumbers.empty_core",
            "BKWCrownNumbersExamples.void_values",
            "BKWCrownNumbersExamples.isolated_values",
            "BKWCrownNumbersExamples.pair_values",
            "BKWCrownNumbersExamples.tail_values",
        }:
        raise RuntimeError("Incomplete bkw_crown_numbers audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_witness"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownWitnessCore.induced_simple",
            "BKWCrownWitnessCore.smaller",
            "BKWCrownWitnessCore.survives",
            "BKWCrownWitnessCore.same_list",
            "BKWCrownWitnessCore.nonbipartite",
            "BKWCrownWitnessCore.witness",
            "BKWCrownWitness.first_exists",
            "BKWCrownWitness.to_core",
            "BKWCrownWitness.first_degree",
            "BKWCrownWitness.first_induced",
            "BKWCrownWitness.edge_floor",
            "BKWCrownWitness.reduction",
            "BKWCrownWitness.simple_iff",
            "BKWCrownWitness.multi_iff",
        }:
        raise RuntimeError("Incomplete bkw_crown_witness audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_split"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownSplitTable.complement",
            "BKWCrownSplitTable.conflict_inside",
            "BKWCrownSplitTable.paste",
            "BKWCrownSplitTable.assemble",
            "BKWCrownSplit.list_iff",
            "BKWCrownSplit.ordinary_iff",
            "BKWCrownSplit.list_max",
            "BKWCrownSplit.ordinary_max",
            "BKWCrownSplit.either_side",
            "BKWCrownSplitFirst.size_lt",
            "BKWCrownSplitFirst.first_connected",
            "BKWCrownSplitFirst.connected_iff",
        }:
        raise RuntimeError("Incomplete bkw_crown_split audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_edge"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownEdgeRows.select_simple",
            "BKWCrownEdgeRows.select_ordinary",
            "BKWCrownEdgeRows.back",
            "BKWCrownEdgeFill.restore",
            "BKWCrownEdgeFill.light",
            "BKWCrownEdge.critical_exists",
            "BKWCrownEdge.row_gap",
            "BKWCrownEdge.row_lists",
            "BKWCrownEdge.endpoint",
            "BKWCrownEdge.heavy",
            "BKWCrownEdge.critical_iff",
        }:
        raise RuntimeError("Incomplete bkw_crown_edge audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_eleven_cubic"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWElevenCubicCase0.lists",
            "BKWElevenCubicCase1.lists",
            "BKWElevenCubicCase2.lists",
            "BKWElevenCubicCase3.lists",
            "BKWElevenCubicCase4.lists",
            "BKWElevenCubicCase5.lists",
            "BKWElevenCubicCase6.lists",
            "BKWElevenCubicCases.lists",
            "BKWElevenCubicCover.cover",
            "BKWElevenCubicHard.transferProfile",
            "BKWElevenCubicHard.hard",
            "BKWElevenCubicFinish.merge",
            "BKWElevenCubicFinish.finish",
            "BKWElevenCubicFinish.fill_vertices",
            "BKWElevenCubicCounts.split",
            "BKWElevenCubicCounts.right_zero",
            "BKWElevenCubicCounts.e_cost",
            "BKWElevenCubicRestore.first",
            "BKWElevenCubicRestore.filtered",
            "BKWElevenCubicRestore.reduce",
            "BKWElevenCubicThree.three",
            "BKWElevenCubicThree.at_most_three",
            "BKWElevenCubicWidth.count",
            "BKWElevenCubicWidth.directed",
            "BKWElevenCubicWidth.five",
            "BKWElevenCubicWidth.eleven",
            "BKWElevenCubicAlgorithm.solve_correct",
            "BKWElevenCubicAlgorithm.time",
            "BKWElevenCubicAlgorithm.test_lists",
        }:
        raise RuntimeError("Incomplete bkw_eleven_cubic audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_brooks"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownBrooksCut.closed_all",
            "BKWCrownBrooksPeel.budget",
            "BKWCrownBrooksPeel.room",
            "BKWCrownBrooksPeel.peel",
            "BKWCrownBrooksPaint.residual",
            "BKWCrownBrooksPaint.precolour",
            "BKWCrownBrooksPaint.common",
            "BKWCrownBrooksPaint.colour",
            "BKWCrownBrooks.conflict_bound",
            "BKWCrownBrooks.connected_upper",
            "BKWCrownBrooks.upper",
            "BKWCrownBrooks.list_bound",
            "BKWCrownBrooks.positive_gap",
            "BKWCrownBrooksCritical.obstruction",
            "BKWCrownBrooksCritical.local_bound",
            "BKWCrownBrooksCritical.minimum_three",
            "BKWCrownBrooksCritical.stronger",
            "BKWCrownBrooksCritical.minimum_iff",
        }:
        raise RuntimeError("Incomplete bkw_crown_brooks audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_multi"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownMultiCounts.overlap",
            "BKWCrownMultiCounts.distinct_bound",
            "BKWCrownMultiCounts.vertex_count",
            "BKWCrownMultiCounts.edge_count",
            "BKWCrownMultiFill.fill_precise",
            "BKWCrownMultiFill.forced",
            "BKWCrownMulti.opposite_of_mem",
            "BKWCrownMulti.outside",
            "BKWCrownMulti.precise",
            "BKWCrownMulti.linked_bound",
        }:
        raise RuntimeError("Incomplete bkw_crown_multi audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_crown_bundle"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWCrownBundleHall.near_full",
            "BKWCrownBundleHall.choose_extra",
            "BKWCrownBundleHall.reserve",
            "BKWCrownBundlePaste.paste",
            "BKWCrownBundlePaste.block",
            "BKWCrownBundleCounts.cluster_card",
            "BKWCrownBundleCounts.clique",
            "BKWCrownBundleCounts.outside_touch",
            "BKWCrownBundleCounts.total_edge",
            "BKWCrownBundleCounts.total_bound",
            "BKWCrownBundleCounts.outside_bound",
            "BKWCrownBundleRoom.count_free",
            "BKWCrownBundleRoom.finish",
            "BKWCrownBundle.row_subset",
            "BKWCrownBundle.holds",
            "BKWCrownBundle.external",
            "BKWCrownBundle.pair_bound",
            "BKWCrownBundle.multiplicity",
            "BKWCrownBundle.subcubic",
            "BKWCrownBundle.subcubic_simple",
            "BKWCrownBundle.cubic_case",
        }:
        raise RuntimeError("Incomplete bkw_crown_bundle audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_eleven_five"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWElevenFivePartitions.cover",
            "BKWElevenFiveHosts.reduce",
            "BKWElevenFiveMerge.lists",
            "BKWElevenFiveCrown.lists",
            "BKWElevenFiveSwap.sign",
            "BKWElevenFivePair.some_test",
            "BKWElevenFiveLists.stronger",
            "BKWElevenFiveSplice.mixed",
            "BKWElevenFiveReduction.six",
            "BKWElevenFiveReduction.necessary",
            "BKWElevenFiveReduction.equivalence",
            "BKWElevenFiveCut.decompose",
            "BKWElevenFiveTriangle.identity",
            "BKWElevenFiveTriangle.some_test",
            "BKWElevenFiveTriangleGrid.pick",
            "BKWElevenFiveTriangleSlots.good",
            "BKWElevenFiveFinal.last",
            "BKWElevenFiveFinal.mixed",
        }:
        raise RuntimeError("Incomplete bkw_eleven_five audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_eleven_four"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWElevenFourFrame.arrange",
            "BKWElevenFourNormalize.four",
            "BKWElevenFourNormalize.normalized",
            "BKWElevenFourTables.cover",
            "BKWElevenFourReduction.rectangle",
            "BKWElevenFourReduction.obstruction",
            "BKWElevenFourReduction.core_reduction",
            "BKWElevenFourReduction.equivalence",
            "BKWElevenFourMaximal.representative",
            "BKWElevenFourMaximal.small_core",
        }:
        raise RuntimeError("Incomplete bkw_eleven_four audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_cycle"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSCycleTerm.recover",
            "JMSCycleTerm.special",
            "JMSCycleTerm.live",
            "JMSCycleIdentity.expansion",
            "JMSCycleWalk.exists_walk",
            "JMSCycleWalk.unique",
            "JMSCyclePolynomial.powers_iff",
            "JMSCyclePolynomial.expanded",
            "JMSCycleCoefficient.collect",
            "JMSCycleCoefficient.picked_weight",
            "JMSCycleCoefficient.coefficient",
            "JMSCycleGrid.cell_degree",
            "JMSCycleGrid.target_degree",
            "JMSCycleGrid.top",
            "JMSCycleGrid.nonzero",
            "JMSCycleGrid.grid",
            "JMSCycleLists.finite_labels",
            "JMSCycleLists.sharpened",
            "JMSCycleLists.lemma_3_2",
        }:
        raise RuntimeError("Incomplete jms_cycle audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_thick"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSThickStates.start",
            "JMSThickStates.second",
            "JMSThickStates.regular",
            "JMSThickStates.no_one",
            "JMSThickWalk.good",
            "JMSThickWalk.suffix",
            "JMSThickWalk.exhaustive",
            "JMSThickCoefficient.powers_goal",
            "JMSThickCoefficient.signs",
            "JMSThickCoefficient.cancel",
            "JMSThickCoefficient.coefficient",
            "JMSThickGrid.goal_degree",
            "JMSThickGrid.top",
            "JMSThickGrid.grid",
            "JMSThickGrid.finite_labels",
            "JMSThickGrid.prescribed",
            "JMSThickLists.prev",
            "JMSThickLists.at_site",
            "JMSThickLists.preassigned",
            "JMSThickLists.lemma_3_3",
        }:
        raise RuntimeError("Incomplete jms_thick audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_small"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSSmallPolynomial.half",
            "JMSSmallPolynomial.entry",
            "JMSSmallPolynomial.single",
            "JMSSmallPolynomial.transition",
            "JMSSmallTri.unique",
            "JMSSmallQuad.unique",
            "JMSSmallTri.coefficient",
            "JMSSmallQuad.coefficient",
            "JMSSmallDegree.tri",
            "JMSSmallDegree.quad",
            "JMSSmallDegree.top",
            "JMSSmallDegree.tri_top",
            "JMSSmallDegree.quad_top",
            "JMSSmallLists.labelled",
            "JMSSmallLists.triangle",
            "JMSSmallLists.square",
        }:
        raise RuntimeError("Incomplete jms_small audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_ring"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSRingShortest.make",
            "JMSRingShortest.exists_cycle",
            "JMSRingShortest.shortest",
            "JMSRingArcs.chord",
            "JMSRingOutside.arc_length",
            "JMSRingOutside.lengths",
            "JMSRingOutside.common",
            "JMSRingFrame.third",
            "JMSRingFrame.construct",
            "JMSRingRows.along",
            "JMSRingRows.spoke",
            "JMSRingRows.spoke_inj",
            "JMSRingRows.disjoint",
            "JMSRingRows.edge_inj",
            "JMSRingRows.star_rows",
        }:
        raise RuntimeError("Incomplete jms_ring audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_pattern"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSPatternCases.possible",
            "JMSPatternCases.many_tri",
            "JMSPatternCases.many_quad",
            "JMSPatternBudget.two",
            "JMSPatternBudget.three",
            "JMSPatternBudget.four",
            "JMSPatternBudget.plain",
            "JMSPatternBudget.single",
            "JMSPatternColor.tri",
            "JMSPatternColor.quad",
            "JMSPatternColor.color",
            "JMSPatternColor.frame_color",
        }:
        raise RuntimeError("Incomplete jms_pattern audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_paste"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSPasteLayout.inj",
            "JMSPasteLayout.absent",
            "JMSPasteLayout.preserve",
            "JMSPasteLayout.proper_subset",
            "JMSPasteExternal.vertex_count",
            "JMSPasteExternal.rim_count",
            "JMSPasteExternal.external",
            "JMSPasteExternal.spoke_count",
            "JMSPasteConflicts.vertices",
            "JMSPasteConflicts.rims",
            "JMSPasteConflicts.rim_outer",
            "JMSPasteConflicts.outers",
            "JMSPasteConflicts.proper",
            "JMSPasteFill.budget",
            "JMSPasteFill.extend",
            "JMSPasteCubic.reduce",
            "JMSPasteCubic.cubic",
            "JMSPasteCubic.critical",
        }:
        raise RuntimeError("Incomplete jms_paste audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_bound"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSBoundRows.select_bound",
            "JMSBoundRows.low",
            "JMSBoundParallel.duplicate",
            "JMSBoundParallel.spare",
            "JMSBoundParallel.repeated",
            "JMSBoundSubcubic.core_case",
            "JMSBoundSubcubic.restore",
            "JMSBoundSubcubic.below",
            "JMSBoundSubcubic.subcubic",
            "JMSBoundSubcubic.list_number",
            "JMSBoundLabels.lift",
            "JMSBoundSpokes.representatives",
            "JMSBoundSpokes.fill",
            "JMSBoundTheorem.mixed",
            "JMSBoundTheorem.theorem_3_1",
            "JMSBoundSharp.sharp",
            "JMSBoundSharp.gap",
            "JMSBoundSharp.equality",
        }:
        raise RuntimeError("Incomplete jms_bound audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_eleven_easy"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWElevenEasyCycle.zero",
            "BKWElevenEasyCycle.one",
            "BKWElevenEasyFold.five",
            "BKWElevenEasyGrid.coefficient_value",
            "BKWElevenEasyTwo.grid",
            "BKWElevenEasyTwo.build",
            "BKWElevenEasyTwo.two",
            "BKWElevenEasyReduction.easy",
            "BKWElevenEasyReduction.equivalence",
        }:
        raise RuntimeError("Incomplete bkw_eleven_easy audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_dp"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSDPPath.sound",
            "JMSDPPath.complete",
            "JMSDPCycle.sound",
            "JMSDPCycle.complete",
            "JMSDPCycle.cyclic_sound",
            "JMSDPCycle.cyclic_complete",
            "JMSDPClock.frontier",
            "JMSDPClock.layer",
            "JMSDPClock.time",
            "JMSDPLocal.encode",
            "JMSDPLocal.decode",
            "JMSDPSolver.correct",
            "JMSDPSolver.succeeds",
            "JMSDPSolver.failure",
            "JMSDPSolver.total",
            "JMSDPSolver.extend_frame",
            "JMSDPWork.states_le",
            "JMSDPWork.time_bound",
            "JMSDPWork.verified",
        }:
        raise RuntimeError("Incomplete jms_dp audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_walk"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSWalkWord.sound",
            "JMSWalkWord.complete",
            "JMSWalkRepeat.first",
            "JMSWalkRepeat.shorter",
            "JMSWalkRepeat.minimal",
            "JMSWalkSearch.origin",
            "JMSWalkSearch.least",
            "JMSWalkSearch.success",
            "JMSWalkWork.width_ok",
            "JMSWalkWork.trial_bound",
            "JMSWalkWork.time_bound",
            "JMSWalkWork.verified",
            "JMSWalkFrame.first_ok",
            "JMSWalkFrame.shortest",
            "JMSWalkFrame.row_ok",
            "JMSWalkFrame.size",
        }:
        raise RuntimeError("Incomplete jms_walk audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_local"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSLocalEnumerate.cover",
            "JMSLocalEnumerate.size",
            "JMSLocalEnumerate.trials",
            "JMSLocalPaint.paint_ok",
            "JMSLocalPaint.success",
            "JMSLocalPaint.correct",
            "JMSLocalParallel.block",
            "JMSLocalParallel.feasible",
            "JMSLocalParallel.size",
            "JMSLocalParallel.success",
            "JMSLocalCubic.read",
            "JMSLocalCubic.success",
            "JMSLocalCubic.fits",
            "JMSLocalCubic.correct",
            "JMSLocalLight.hold",
            "JMSLocalLight.restore",
            "JMSLocalLight.correct",
        }:
        raise RuntimeError("Incomplete jms_local audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_run"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSRunChoose.has_row",
            "JMSRunChoose.two_rows",
            "JMSRunRecursion.correct",
            "JMSRunAPI.success",
            "JMSRunAPI.correct",
            "JMSRunExamples.uniform",
        }:
        raise RuntimeError("Incomplete jms_run audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_half"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSHalfAvailable.room",
            "JMSHalfAvailable.count",
            "JMSHalfAvailable.allowed",
            "JMSHalfGreedy.same",
            "JMSHalfGreedy.prefix_ok",
            "JMSHalfGreedy.correct",
            "JMSHalfAPI.success",
            "JMSHalfAPI.correct",
            "JMSHalfAPI.failure",
            "JMSHalfAPI.five",
        }:
        raise RuntimeError("Incomplete jms_half audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_time"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSTimeBudget.initial",
            "JMSTimeBudget.rows",
            "JMSTimeBudget.induced",
            "JMSTimeBudget.available",
            "JMSTimeLocal.cluster_bound",
            "JMSTimeLocal.cycle_bound",
            "JMSTimeLocal.walk_bound",
            "JMSTimeCorollary.agrees",
            "JMSTimeCorollary.time_bound",
            "JMSTimeCorollary.mixed",
            "JMSTimeCorollary.corollary_3_1",
        }:
        raise RuntimeError("Incomplete jms_time audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_eleven_single"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWElevenSingleProof.solve",
            "BKWElevenSingleGrid3.lists",
            "BKWElevenSingleGrid4.lists",
            "BKWElevenSingleGrid6.lists",
            "BKWElevenSingleGrid7.lists",
            "BKWElevenSingleGrid8.lists",
            "BKWElevenSingleGrid9.lists",
            "BKWElevenSingleReduction.single",
            "BKWElevenSingleReduction.equivalence",
        }:
        raise RuntimeError("Incomplete bkw_eleven_single audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_eleven_high"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWElevenHighProof.solve",
            "BKWElevenHighGrid10.lists",
            "BKWElevenHighGrid11.lists",
            "BKWElevenHighGrid12.lists",
            "BKWElevenHighGrid13.lists",
            "BKWElevenHighGrid14.lists",
            "BKWElevenHighFinal.pending",
            "BKWElevenHighFinal.mixed",
        }:
        raise RuntimeError("Incomplete bkw_eleven_high audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_eleven_final"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWElevenBoundary.lists",
            "BKWElevenLarge.high",
            "BKWElevenTime.time",
            "BKWElevenFinal.mixed",
            "BKWElevenFinal.solve_correct",
            "BKWElevenFinal.time",
            "BKWElevenFinalCore.local_case",
            "BKWElevenFinalCore.core_components",
            "BKWElevenFinalCore.small_components",
            "BKWElevenFinalCore.necessary",
        }:
        raise RuntimeError("Incomplete bkw_eleven_final audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["jms_codec"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "JMSCodecPalette.length",
            "JMSCodecPalette.room",
            "JMSCodecPalette.small",
            "JMSCodecPalette.budget",
            "JMSCodecRestore.correct",
            "JMSCodecAPI.iff_allowed",
            "JMSCodecAPI.failure",
            "JMSCodecAPI.correct",
            "JMSCodecAPI.success",
            "JMSCodecWork.label_bound",
            "JMSCodecWork.trim_bound",
            "JMSCodecWork.encode_bound",
            "JMSCodecWork.pre_bound",
            "JMSCodecCorollary.agrees",
            "JMSCodecCorollary.inner_bound",
            "JMSCodecCorollary.mixed",
            "JMSCodecCorollary.corollary_3_1",
        }:
        raise RuntimeError("Incomplete jms_codec audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdPeel.safe_mono",
            "BKWThresholdKernel.stable",
            "BKWThresholdKernel.retained",
            "BKWThresholdKernel.greatest",
            "BKWThresholdKernel.unique",
            "BKWThresholdKernel.thresholds",
            "BKWThresholdRoom.edge",
            "BKWThresholdRestore.scan_correct",
            "BKWThresholdRestore.insert_correct",
            "BKWThresholdRestore.restoreOn_correct",
            "BKWThresholdTransfer.solve_correct",
            "BKWThresholdTransfer.lift",
            "BKWThresholdTransfer.iff_kernel",
            "BKWThresholdSupport.leaf",
            "BKWThresholdSupport.inside",
            "BKWThresholdSupport.uniform",
            "BKWThresholdSupport.minimum",
            "BKWThresholdSupport.tight",
            "BKWThresholdApplications.residual",
            "BKWThresholdApplications.mixed",
            "BKWThresholdApplications.uniform",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_run"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdAPI.success",
            "BKWThresholdAPI.failure",
            "BKWThresholdAPI.correct",
            "BKWThresholdMeter.polynomial",
            "BKWThresholdCorollary.agrees",
            "BKWThresholdCorollary.time_bound",
            "BKWThresholdCorollary.guarantee",
            "BKWThresholdCorollary.mixed",
            "BKWThresholdExamples.succeeds",
            "BKWThresholdExamples.rejects",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_run audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_bouquet"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWBouquetTight.tight",
            "BKWBouquetVertices.good",
            "BKWBouquetVertices.paint_ok",
            "BKWBouquet.solve_correct",
            "BKWBouquet.mixed",
            "BKWBouquet.bouquet",
            "BKWBouquetCore.components",
            "BKWBouquetCore.lift",
            "BKWBouquetExamples.singleton",
        }:
        raise RuntimeError("Incomplete bkw_bouquet audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_hubs"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWHubsBalance.uniform",
            "BKWHubsLight.light_clear",
            "BKWHubsVertices.good",
            "BKWHubsVertices.paint_ok",
            "BKWHubs.solve_correct",
            "BKWHubs.light_hubs",
            "BKWHubsBoundary.impossible",
            "BKWHubsSharp.sharp",
            "BKWHubsExamples.two_centres",
        }:
        raise RuntimeError("Incomplete bkw_hubs audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_two_bank"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWTwoBankFixed.stable",
            "BKWTwoBankMatching.matching",
            "BKWTwoBankProjection.equation",
            "BKWTwoBankProjection.save",
            "BKWTwoBank.leftover",
            "BKWTwoBank.solve_correct",
            "BKWTwoBankWidth.width_two",
            "BKWTwoBankWidth.lift",
            "BKWTwoBankExamples.parallel",
            "BKWTwoBankExamples.empty",
        }:
        raise RuntimeError("Incomplete bkw_two_bank audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_stable"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdDrop.inherited",
            "BKWThresholdDrop.small",
            "BKWThresholdDrop.slack",
            "BKWThresholdDrop.drop",
            "BKWThresholdDrop.maximum",
            "BKWThresholdStable.bad_kernel",
            "BKWThresholdStable.reduce_bad",
            "BKWThresholdStable.large",
            "BKWThresholdStable.iff_fixed",
            "BKWThresholdHeavy.heavy",
            "BKWThresholdHeavy.empty",
            "BKWThresholdHeavy.light_graph",
            "BKWThresholdObstruction.structure_of",
            "BKWThresholdObstruction.obstruction",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_stable audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_alt"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdCut.room",
            "BKWThresholdBatch.vertices",
            "BKWThresholdBatch.transfer",
            "BKWThresholdMinimal.bad_after",
            "BKWThresholdMinimal.residual",
            "BKWThresholdMinimal.iff_avoid",
            "BKWThresholdAlternating.few",
            "BKWThresholdAlternating.condition",
            "BKWThresholdAlternating.excluded",
            "BKWThresholdAlternating.alternating_two",
            "BKWThresholdAlternating.drop",
            "BKWThresholdAlternatingExamples.stable",
            "BKWThresholdAlternatingExamples.not_avoided",
            "BKWThresholdAlternatingExamples.mixed",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_alt audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_general"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdCross.sum",
            "BKWThresholdCross.before",
            "BKWThresholdCross.room",
            "BKWThresholdInternal.internal",
            "BKWThresholdInternal.extend_rows",
            "BKWThresholdInternal.transfer",
            "BKWThresholdHigh.exact_degree",
            "BKWThresholdHigh.local_cap",
            "BKWThresholdHigh.admissible",
            "BKWThresholdHigh.split",
            "BKWThresholdHigh.high_graph",
            "BKWThresholdHigh.bipartite",
            "BKWThresholdDense.bad_after",
            "BKWThresholdDense.residual",
            "BKWThresholdDense.dense",
            "BKWThresholdDense.iff_dense",
            "BKWThresholdHighExamples.mixed",
            "BKWThresholdHighExamples.triangle",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_general audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_vertex"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdPalette.degree_lists",
            "BKWThresholdPressure.obstruction",
            "BKWThresholdPressure.extend",
            "BKWThresholdPressure.strong",
            "BKWThresholdPressure.necessary",
            "BKWThresholdSparse.contained",
            "BKWThresholdSparse.weighted",
            "BKWThresholdSparse.average",
            "BKWThresholdSparse.criterion",
            "BKWThresholdSparse.lists",
            "BKWThresholdSparse.local_lists",
            "BKWThresholdSparse.subcubic",
            "BKWThresholdSides.sizes",
            "BKWThresholdSides.bound_all",
            "BKWThresholdSides.rectangle",
            "BKWThresholdSides.four",
            "BKWThresholdSidesExamples.squares_strong",
            "BKWThresholdSidesExamples.parallel_strong",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_vertex audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_three_bank"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThreeBankSplit.split",
            "BKWThreeBankVolume.several",
            "BKWThreeBankResidual.complete",
            "BKWThreeBankForce.rigid",
            "BKWThreeBankCommon.triple",
            "BKWThreeBank.cheap",
            "BKWThreeBank.width_three",
            "BKWThreeBankCore.lift",
            "BKWThreeBankExamples.parallel",
            "BKWThreeBankExamples.empty",
        }:
        raise RuntimeError("Incomplete bkw_three_bank audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_ert"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdTwo.pull",
            "BKWThresholdTwo.layout",
            "BKWThresholdFive.obstruction",
            "BKWThresholdFive.extend",
            "BKWThresholdFive.strong",
            "BKWThresholdFive.criterion",
            "BKWThresholdFive.five",
            "BKWThresholdComponents.small",
            "BKWThresholdComponents.glue",
            "BKWThresholdComponents.high_lists",
            "BKWThresholdComponents.five_each",
            "BKWThresholdComponents.extend_five_each",
            "BKWThresholdSharp.blocked",
            "BKWThresholdSharp.repairable",
            "BKWThresholdSharp.sharp",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_ert audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_fixed"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdPad.apart",
            "BKWThresholdPad.cardinal",
            "BKWThresholdPad.extract",
            "BKWThresholdPad.reflect",
            "BKWThresholdFixed.sufficient",
            "BKWThresholdFixed.necessary",
            "BKWThresholdFixed.iff_demand",
            "BKWThresholdFixed.independent",
            "BKWThresholdFixed.iff_universal",
            "BKWThresholdRegular.local_iff",
            "BKWThresholdRegular.core",
            "BKWThresholdRegular.regular",
            "BKWThresholdRegular.fixed",
            "BKWThresholdRegular.mixed",
            "BKWThresholdOrder.no_demand",
            "BKWThresholdOrder.not_two",
            "BKWThresholdOrder.no_budget",
            "BKWThresholdOrder.adversary",
            "BKWThresholdOrder.repair",
            "BKWThresholdSaturated.saturated",
            "BKWThresholdSaturated.replace",
            "BKWThresholdSaturated.demand",
            "BKWThresholdSaturated.iff_two",
            "BKWThresholdSaturated.three_three",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_fixed audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_valent"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdValent.width",
            "BKWThresholdValent.extract",
            "BKWThresholdValent.forced",
            "BKWThresholdValentPeel.lift",
            "BKWThresholdValentPeel.extend",
            "BKWThresholdValentPeel.iff_choose",
            "BKWThresholdValentCases.large",
            "BKWThresholdValentCases.iff_large",
            "BKWThresholdValentCases.subcubic",
            "BKWThresholdValentCases.regular",
            "BKWThresholdValentCases.five_each",
            "BKWThresholdValentSlack.required",
            "BKWThresholdValentSlack.enough",
            "BKWThresholdValentSlack.iff_slack",
            "BKWThresholdValentSlack.quartic",
            "BKWThresholdValentExamples.peel_tree",
            "BKWThresholdValentExamples.mixed_tree",
            "BKWThresholdValentExamples.tight",
            "BKWThresholdValentExamples.still_possible",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_valent audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_slack"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThresholdPiece.cycle",
            "BKWThresholdPiece.piece",
            "BKWThresholdPiece.glue",
            "BKWThresholdFlex.loss",
            "BKWThresholdFlex.fill",
            "BKWThresholdFlex.complete",
            "BKWThresholdFlexLists.extend",
            "BKWThresholdFlexLists.weak_bound",
            "BKWThresholdFlexLists.iff_choose",
            "BKWThresholdFlexLists.quartic",
            "BKWThresholdFlexLeaf.exact",
            "BKWThresholdFlexLeaf.leaf",
            "BKWThresholdFlexLeaf.limit",
            "BKWThresholdFlexLeaf.quartic",
            "BKWThresholdFlexExamples.few",
            "BKWThresholdFlexExamples.singleton",
            "BKWThresholdFlexExamples.strict_gain",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_slack audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_double"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedDeficit.count",
            "BKWMixedDouble.left_count",
            "BKWMixedDouble.right_count",
            "BKWMixedDouble.regular",
            "BKWMixedDouble.bipartite",
            "BKWMixedDoubleSimple.unique",
            "BKWMixedDoubleSimple.simple_double",
            "BKWMixedDoubleSimple.cubic",
            "BKWMixedDoubleLift.link",
            "BKWMixedDoubleLift.hit",
            "BKWMixedDoubleLift.correct",
            "BKWMixedDoubleLift.restrict",
            "BKWMixedDoubleReduction.fixed",
            "BKWMixedDoubleReduction.global_iff",
            "BKWMixedDoubleReduction.cubic",
            "BKWMixedDoubleReduction.simple_cubic",
            "BKWMixedDoubleSize.count",
            "BKWMixedDoubleSize.rows",
            "BKWMixedDoubleSize.thin",
            "BKWMixedDoubleSize.iff_simple",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_double audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_four_bank"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWFourBankMatch.force",
            "BKWFourBankVolume.six",
            "BKWFourBankHall.escape",
            "BKWFourBankLists.separated",
            "BKWFourBankPair.pair",
            "BKWFourBankGap.by_gap",
            "BKWFourBankBarrier.lower",
            "BKWFourBank.profile",
            "BKWFourBank.local_lists",
            "BKWFourBank.mixed",
            "BKWFourBank.unsaturated",
            "BKWFourBankExamples.parallel",
            "BKWFourBankExamples.insufficient",
            "BKWFourBankExamples.still_possible",
        }:
        raise RuntimeError("Incomplete bkw_four_bank audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_chain"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedChainHall.hall",
            "BKWMixedChainChoice.guard",
            "BKWMixedChainChoice.choose",
            "BKWMixedChainChoice.both",
            "BKWMixedChainShape.far",
            "BKWMixedChainShape.row_hits",
            "BKWMixedChainShape.disjoint",
            "BKWMixedChainShape.cross",
            "BKWMixedChainRoom.room",
            "BKWMixedChainPaste.central",
            "BKWMixedChainPaste.extend",
            "BKWMixedChainTransfer.preserved",
            "BKWMixedChainTransfer.transfer",
            "BKWMixedChainTransfer.remaining",
            "BKWMixedChainTransfer.bip_select",
            "BKWMixedChainReduction.bad_three",
            "BKWMixedChainReduction.reduce",
            "BKWMixedChainReduction.equivalent",
            "BKWMixedChainExamples.short",
            "BKWMixedChainExamples.open_end",
            "BKWMixedChainExamples.closed_end",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_chain audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_corner"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedCornerHall.test",
            "BKWMixedCornerHall.criterion",
            "BKWMixedCornerBlock.two",
            "BKWMixedCornerBlock.exact_failure",
            "BKWMixedCornerRoom.room",
            "BKWMixedCornerRoom.choice_count",
            "BKWMixedCornerLocal.local_iff",
            "BKWMixedCornerLocal.obstruction",
            "BKWMixedCornerLocal.extend",
            "BKWMixedCornerTransfer.preserved",
            "BKWMixedCornerTransfer.transfer",
            "BKWMixedCornerTransfer.remaining",
            "BKWMixedCornerShape.pair_bound",
            "BKWMixedCornerShape.separated",
            "BKWMixedCornerShape.clear",
            "BKWMixedCornerReduction.reduce",
            "BKWMixedCornerReduction.equivalent",
            "BKWMixedCornerWitness.locked",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_corner audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_fork"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedForkChoice.strong",
            "BKWMixedForkChoice.weak",
            "BKWMixedForkChoice.sync",
            "BKWMixedForkShape.sep_rows",
            "BKWMixedForkShape.far_center",
            "BKWMixedForkShape.leaf_inner",
            "BKWMixedForkShape.leaf_ne",
            "BKWMixedForkShape.separate",
            "BKWMixedForkShape.saturated",
            "BKWMixedForkRoom.room",
            "BKWMixedForkRoom.hub",
            "BKWMixedForkRoom.spoke",
            "BKWMixedForkCross.no_link",
            "BKWMixedForkCross.apart",
            "BKWMixedForkCross.independent",
            "BKWMixedForkCross.off",
            "BKWMixedForkCross.only_inner",
            "BKWMixedForkPaste.fresh",
            "BKWMixedForkPaste.internal",
            "BKWMixedForkPaste.fill",
            "BKWMixedForkTransfer.extend",
            "BKWMixedForkTransfer.preserved",
            "BKWMixedForkTransfer.transfer",
            "BKWMixedForkTransfer.remaining",
            "BKWMixedForkReduction.refine_core",
            "BKWMixedForkReduction.sufficient",
            "BKWMixedForkReduction.reduce",
            "BKWMixedForkReduction.equivalent",
            "BKWMixedForkExamples.short",
            "BKWMixedForkExamples.example_graph",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_fork audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_four_disjoint"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWFourDisjointPacking.rigid",
            "BKWFourDisjointBlock.blocker",
            "BKWFourDisjointRigid.always",
            "BKWFourDisjointTwo.reduction",
            "BKWFourDisjoint.solve",
            "BKWFourDisjointShared.bound",
            "BKWFourDisjointProfile.shared_bounds",
            "BKWFourDisjointWide.wide",
            "BKWFourDisjointCases.local_lists",
            "BKWFourDisjointCases.mixed",
            "BKWFourDisjointCases.obstruction",
            "BKWFourDisjointExamples.parallel",
            "BKWFourDisjointExamples.apart_lists",
        }:
        raise RuntimeError("Incomplete bkw_four_disjoint audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_four_two"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWFourTwoOverlap.configuration",
            "BKWFourTwoReserve.all_rows",
            "BKWFourTwoTriple.every",
            "BKWFourTwoExact.exact_rows",
            "BKWFourTwoExact.row_fixed",
            "BKWFourTwo.local_lists",
            "BKWFourTwo.mixed",
            "BKWFourTwoExamples.parallel",
            "BKWFourTwoExamples.necessary_rows",
        }:
        raise RuntimeError("Incomplete bkw_four_two audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_four_mixed"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWFourMixedLast.pinned",
            "BKWFourMixedHall.overlap",
            "BKWFourMixedSlack.all_tight",
            "BKWFourMixedCluster.no_common",
            "BKWFourMixed.no_easy",
            "BKWFourMixed.profile",
            "BKWFourMixed.local_lists",
            "BKWFourMixed.mixed",
            "BKWFourMixedExamples.first_case",
            "BKWFourMixedExamples.second_case",
        }:
        raise RuntimeError("Incomplete bkw_four_mixed audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_pack"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedPackPair.outer",
            "BKWMixedPackPair.unique_mate",
            "BKWMixedPackPair.inject_x",
            "BKWMixedPackPair.inject_y",
            "BKWMixedPackPort.first",
            "BKWMixedPackPort.second",
            "BKWMixedPackPort.colors",
            "BKWMixedPackPort.inject_z",
            "BKWMixedPackPort.inject_w",
            "BKWMixedPackPort.disjoint_xw",
            "BKWMixedPackPort.disjoint_yz",
            "BKWMixedPackPort.degrees",
            "BKWMixedPackCount.west_size",
            "BKWMixedPackCount.east_size",
            "BKWMixedPackCount.cover_size",
            "BKWMixedPackCount.order",
            "BKWMixedPackCount.rows",
            "BKWMixedPackCount.equality",
            "BKWMixedPackShore.no_double",
            "BKWMixedPackShore.opposite_width",
            "BKWMixedPackShore.width",
            "BKWMixedPackShore.bounds",
            "BKWMixedPackLight.light",
            "BKWMixedPackSparse.num_low",
            "BKWMixedPackSparse.independent",
            "BKWMixedPackSparse.excluded",
            "BKWMixedPackSparse.inject_f",
            "BKWMixedPackSparse.independent_count",
            "BKWMixedPackSparse.density",
            "BKWMixedPackResult.numeric",
            "BKWMixedPackResult.lower",
            "BKWMixedPackResult.reduce",
            "BKWMixedPackResult.eleven_rows",
            "BKWMixedPackResult.eleven_vertices",
            "BKWMixedPackResult.ten_rows",
            "BKWMixedPackExamples.example_graph",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_pack audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_tight"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedTightChoice.pair",
            "BKWMixedTightChoice.clique",
            "BKWMixedTightBlock.point_in",
            "BKWMixedTightBlock.point_unique",
            "BKWMixedTightBlock.row_points",
            "BKWMixedTightBlock.piece_unique",
            "BKWMixedTightBlock.spoke_or_pair",
            "BKWMixedTightRoom.old",
            "BKWMixedTightRoom.clear",
            "BKWMixedTightRoom.outside_count",
            "BKWMixedTightRoom.room",
            "BKWMixedTightSync.choose_w",
            "BKWMixedTightSync.sync",
            "BKWMixedTightLocal.zw",
            "BKWMixedTightLocal.untouch",
            "BKWMixedTightLocal.values",
            "BKWMixedTightLocal.internal",
            "BKWMixedTightInternal.member",
            "BKWMixedTightInternal.other",
            "BKWMixedTightInternal.proper",
            "BKWMixedTightCross.terminals",
            "BKWMixedTightCross.cross",
            "BKWMixedTightPaste.glue",
            "BKWMixedTightPaste.fill",
            "BKWMixedTightFinish.initial",
            "BKWMixedTightFinish.merge",
            "BKWMixedTightFinish.solve",
            "BKWMixedTightFinish.tight",
            "BKWMixedTightResult.extra",
            "BKWMixedTightResult.improved",
            "BKWMixedTightResult.reduce",
            "BKWMixedTightResult.nine",
            "BKWMixedTightExample.coordinate",
            "BKWMixedTightExample.valid_setting",
            "BKWMixedTightExample.example_graph",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_tight audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_rest"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedRestSet.in_cover",
            "BKWMixedRestSet.count",
            "BKWMixedRestSet.few",
            "BKWMixedRestSet.one_bank",
            "BKWMixedRestChoice.choose",
            "BKWMixedRestChoice.reserve",
            "BKWMixedRestSync.sync",
            "BKWMixedRestSync.touch_rest",
            "BKWMixedRestFill.disjoint",
            "BKWMixedRestFill.join",
            "BKWMixedRestFill.fill",
            "BKWMixedRestFinish.more",
            "BKWMixedRestFinish.merge",
            "BKWMixedRestFinish.solve",
            "BKWMixedRestResult.spare",
            "BKWMixedRestResult.lower_rows",
            "BKWMixedRestResult.case_nine",
            "BKWMixedRestResult.reduce",
            "BKWMixedRestResult.at_most_eleven",
            "BKWMixedRestExample.example_graph",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_rest audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_cube"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedCubePair.leave",
            "BKWMixedCubePair.reserve",
            "BKWMixedCubePair.actual",
            "BKWMixedCubeShape.local_rest",
            "BKWMixedCubeShape.two",
            "BKWMixedCubeShape.thin",
            "BKWMixedCubeShape.three",
            "BKWMixedCubeShape.adjacent",
            "BKWMixedCubeArm.to_z",
            "BKWMixedCubeArm.to_w",
            "BKWMixedCubeArm.gap",
            "BKWMixedCubeArm.fresh",
            "BKWMixedCubeArm.split",
            "BKWMixedCubeReserve.two_rows",
            "BKWMixedCubeReserve.protect",
            "BKWMixedCubeRows.left_active",
            "BKWMixedCubeRows.right_active",
            "BKWMixedCubeRows.separate",
            "BKWMixedCubeRows.in_rest",
            "BKWMixedCubeRows.middle_degree",
            "BKWMixedCubeBatch.low",
            "BKWMixedCubeBatch.room",
            "BKWMixedCubeBatch.initial",
            "BKWMixedCubeBatch.complete",
            "BKWMixedCubePalette.preserved",
            "BKWMixedCubePalette.unchanged",
            "BKWMixedCubePalette.prepare",
            "BKWMixedCubeVertices.paint",
            "BKWMixedCubeVertices.sync",
            "BKWMixedCubeFinish.fill",
            "BKWMixedCubeFinish.merge",
            "BKWMixedCubeFinish.solve",
            "BKWMixedCubeResult.large",
            "BKWMixedCubeResult.rows_lower",
            "BKWMixedCubeResult.boundary",
            "BKWMixedCubeResult.reduce",
            "BKWMixedCubeResult.nine_or_thirteen",
            "BKWMixedCubeExample.example_graph",
            "BKWMixedCubeExample.thirteen",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_cube audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_three_full"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWThreeFullGrid.collision",
            "BKWThreeFullResidual.no_pair",
            "BKWThreeFullLeak.unique",
            "BKWThreeFullLeak.wall",
            "BKWThreeFullShared.exists_leak",
            "BKWThreeFullTwin.at_most_one",
            "BKWThreeFullLoss.final_loss",
            "BKWThreeFull.local_lists",
            "BKWThreeFull.mixed",
            "BKWThreeFullExamples.applied",
        }:
        raise RuntimeError("Incomplete bkw_three_full audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_detach"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWDetachPoints.restore_all",
            "BKWDetachEdges.extend_table",
            "BKWDetachProfile.preserve",
            "BKWDetachProfile.lost",
            "BKWDetach.detach",
            "BKWDetach.local_lists",
            "BKWDetach.mixed",
            "BKWDetachLeaf.leaf",
            "BKWDetachExamples.cycle_case",
            "BKWDetachExamples.bundle_case",
        }:
        raise RuntimeError("Incomplete bkw_detach audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_sparse_tail"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWSparseTailWitness.stuck",
            "BKWSparseTailCharges.quadratic",
            "BKWSparseTailVolume.upper",
            "BKWSparseTailLower.lower",
            "BKWSparseTailSmall.few_twos",
            "BKWSparseTailSmall.four",
            "BKWSparseTail.profile",
            "BKWSparseTail.local_lists",
            "BKWSparseTail.mixed",
            "BKWSparseTailExamples.cubic_case",
            "BKWSparseTailExamples.wide_case",
        }:
        raise RuntimeError("Incomplete bkw_sparse_tail audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_hold"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedHoldArm.out_left",
            "BKWMixedHoldArm.out_right",
            "BKWMixedHoldArm.fixed_rows",
            "BKWMixedHoldArm.crossing",
            "BKWMixedHoldReserve.fixed_color",
            "BKWMixedHoldReserve.left_pick",
            "BKWMixedHoldReserve.protect",
            "BKWMixedHoldCount.single",
            "BKWMixedHoldCount.both",
            "BKWMixedHoldCount.room",
            "BKWMixedHoldBatch.cross_ok",
            "BKWMixedHoldBatch.initial",
            "BKWMixedHoldBatch.complete",
            "BKWMixedHoldPalette.preserved",
            "BKWMixedHoldPalette.prepare",
            "BKWMixedHoldLate.reserve",
            "BKWMixedHoldSync.sync",
            "BKWMixedHoldFinish.fill",
            "BKWMixedHoldFinish.merge",
            "BKWMixedHoldFinish.solve",
            "BKWMixedHoldFour.single",
            "BKWMixedHoldFour.paint",
            "BKWMixedHoldFour.one",
            "BKWMixedHoldTwo.two",
            "BKWMixedHoldResult.savings",
            "BKWMixedHoldResult.boundary",
            "BKWMixedHoldResult.rows_lower",
            "BKWMixedHoldResult.reduce",
            "BKWMixedHoldResult.nine_or_fourteen",
            "BKWMixedHoldExample.example_graph",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_hold audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_hard_contact"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWContactLast.no_extra",
            "BKWContactLast.no_second",
            "BKWContactClean.fixed",
            "BKWContactClean.meet",
            "BKWContact.shared",
            "BKWContact.necessary",
            "BKWContact.local_lists",
            "BKWContact.mixed",
            "BKWContactExamples.applied",
        }:
        raise RuntimeError("Incomplete bkw_hard_contact audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_theta"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedThetaPath.failed",
            "BKWMixedThetaPath.fixed",
            "BKWMixedThetaRigidity.obstruction",
            "BKWMixedThetaRigidity.third",
            "BKWMixedThetaRigidity.swap",
            "BKWMixedThetaRigidity.same",
            "BKWMixedThetaRigidity.rigid",
            "BKWMixedThetaGuard.force",
            "BKWMixedThetaChange.unique",
            "BKWMixedThetaChange.alternate",
            "BKWMixedThetaSolve.forced",
            "BKWMixedThetaSolve.solve",
            "BKWMixedThetaShared.small",
            "BKWMixedThetaShared.wall",
            "BKWMixedThetaDiagonal.full",
            "BKWMixedThetaDiagonal.obstruction",
            "BKWMixedThetaDiagonal.diagonal",
            "BKWMixedThetaSquare.pairs",
            "BKWMixedThetaMissing.fixed_side",
            "BKWMixedThetaMissing.separate",
            "BKWMixedThetaCommon.avoid",
            "BKWMixedThetaCommon.solve",
            "BKWMixedThetaExample.bad",
            "BKWMixedThetaExample.repair",
            "BKWMixedThetaExample.common",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_theta audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_contact_star"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWContactStarWing.both",
            "BKWContactStarIntersect.fixed_size",
            "BKWContactStarTree.row_center",
            "BKWContactStarFault.far",
            "BKWContactStarIntersect.col_center",
            "BKWContactStarMatch.mark",
            "BKWContactStar.nine",
            "BKWContactStar.local_lists",
            "BKWContactStar.mixed",
            "BKWContactStarExamples.split_case",
            "BKWContactStarExamples.triangle_case",
        }:
        raise RuntimeError("Incomplete bkw_contact_star audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_ten"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedTenShape.local_rest",
            "BKWMixedTenShape.width",
            "BKWMixedTenShape.thin",
            "BKWMixedTenShape.three",
            "BKWMixedTenBank.outside",
            "BKWMixedTenBank.divide",
            "BKWMixedTenBank.avoid",
            "BKWMixedTenBank.sub",
            "BKWMixedTenHoles.single",
            "BKWMixedTenHoles.port",
            "BKWMixedTenHoles.hole",
            "BKWMixedTenHoles.distinct",
            "BKWMixedTenSize.outer",
            "BKWMixedTenSize.port_count",
            "BKWMixedTenSize.sizes",
            "BKWMixedTenTriple.adjacent",
            "BKWMixedTenTriple.gap",
            "BKWMixedTenAssign.combine",
            "BKWMixedTenAssign.colors",
            "BKWMixedTenLeg.left",
            "BKWMixedTenLeg.right",
            "BKWMixedTenLeg.crossing",
            "BKWMixedTenLeg.leg_unique",
            "BKWMixedTenLeg.cross_miss",
            "BKWMixedTenLeg.leg_ne",
            "BKWMixedTenMiddle.clear",
            "BKWMixedTenMiddle.leg",
            "BKWMixedTenMiddle.common",
            "BKWMixedTenPlan.initial",
            "BKWMixedTenPlan.change",
            "BKWMixedTenFree.single",
            "BKWMixedTenFree.erase",
            "BKWMixedTenFree.at_port",
            "BKWMixedTenFree.away",
            "BKWMixedTenFree.two",
            "BKWMixedTenFree.room",
            "BKWMixedTenFree.shared",
            "BKWMixedTenPalette.legal",
            "BKWMixedTenRepaint.gap",
            "BKWMixedTenRepaint.common",
            "BKWMixedTenGap.plan",
            "BKWMixedTenCommon.plan",
            "BKWMixedTenPrepare.ready",
            "BKWMixedTenFinish.fill",
            "BKWMixedTenFinish.merge",
            "BKWMixedTenFinish.solve",
            "BKWMixedTenResult.large",
            "BKWMixedTenResult.boundary",
            "BKWMixedTenResult.reduce",
            "BKWMixedTenResult.eleven_or_fourteen",
            "BKWMixedTenExample.gap_list",
            "BKWMixedTenExample.shared_list",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_ten audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_threshold_kernel_fifteen"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWMixedFifteenSmall.small",
            "BKWMixedFifteenCount.degree_bound",
            "BKWMixedFifteenCount.volume",
            "BKWMixedFifteenCount.budget",
            "BKWMixedFifteenPaint.peel",
            "BKWMixedFifteenPaint.few_rows",
            "BKWMixedFifteenPaint.thin",
            "BKWMixedFifteenPaint.paint",
            "BKWMixedFifteenPaint.local_lists",
            "BKWMixedFifteenPaint.uniform",
            "BKWMixedFifteenPaint.solve",
            "BKWMixedFifteenResult.density",
            "BKWMixedFifteenResult.rows_lower",
            "BKWMixedFifteenResult.boundary",
            "BKWMixedFifteenResult.reduce",
            "BKWMixedFifteenResult.eleven_or_fifteen",
            "BKWMixedFifteenExample.fifteen",
            "BKWMixedFifteenExample.three",
        }:
        raise RuntimeError("Incomplete bkw_threshold_kernel_fifteen audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_triple_contact"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWTripleContactCross.crossing",
            "BKWTripleContactColumn.enough",
            "BKWTripleContactTwo.tight_full",
            "BKWTripleContactTwin.twin",
            "BKWTripleContact.three",
            "BKWTripleContact.eleven",
            "BKWTripleContact.local_lists",
            "BKWTripleContact.mixed",
            "BKWTripleContactExamples.applied",
        }:
        raise RuntimeError("Incomplete bkw_triple_contact audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    result = search["bkw_full_contact"]
    if result["status"] != "kernel_checked" or set(result["audited"]) != {
            "BKWFullContactSingle.linked_elsewhere",
            "BKWFullContactSingle.single",
            "BKWFullContactDisjoint.prepare",
            "BKWFullContactReserve.required",
            "BKWFullContactShared.clustered",
            "BKWFullContact.adjacent",
            "BKWFullContact.twelve",
            "BKWFullContact.local_lists",
            "BKWFullContact.mixed",
            "BKWFullContactExamples.applied",
        }:
        raise RuntimeError("Incomplete bkw_full_contact audit")
    for suffix, full_name in result["audited"].items():
        if full_name != "MathPapers.Combinatorics." + suffix:
            raise RuntimeError(f"Incorrect declaration for {suffix}")
        extra_roots.append(full_name)
    for name in extra_roots:
        if name not in reachable or names.get(name) not in ("lemma", "theorem"):
            raise RuntimeError(f"Missing proof or route audit for an unnumbered result: {name}")
    return {entry["number"]: entry["status"] for entry in entries}


def strip_comments_and_strings(text: str) -> str:
    """Remove nested Lean block comments, line comments, and string literals."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append(" ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def run(args: list[str], log_name: str) -> str:
    proc = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    (REPORTS / log_name).write_text(proc.stdout)
    print(proc.stdout, end="", flush=True)
    if proc.returncode:
        raise RuntimeError(f"Command failed ({proc.returncode}); see reports/{log_name}")
    return proc.stdout


def main() -> None:
    REPORTS.mkdir(exist_ok=True)
    report_path = REPORTS / "verification.json"
    report = {"status": "in_progress", "started_at_utc": datetime.now(timezone.utc).isoformat()}
    # An unsuccessful new run must never leave an old success report in place.
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    try:
        sources = [ROOT / "MathPapers.lean", *sorted((ROOT / "MathPapers").rglob("*.lean"))]
        parity_sources = prepare()
        for path in parity_sources:
            code = strip_comments_and_strings(path.read_text())
            if FORBIDDEN_PROOF.search(code):
                raise RuntimeError(f"Forbidden construct in pinned parity dependency {path.name}")
        imports = set(re.findall(r"^import (MathPapers\.[\w.]+)$", sources[0].read_text(), re.M))
        expected_imports = {str(p.relative_to(ROOT).with_suffix("")).replace("/", ".") for p in sources[1:]}
        if imports != expected_imports:
            raise RuntimeError(f"Default project imports differ from audited sources: {imports ^ expected_imports}")
        config_files = [ROOT / s for s in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                          "scripts/verify.py", "scripts/CheckAlonDependencies.lean",
                                          "scripts/check_alon_negative_controls.py", "scripts/CheckAlonGraphDependencies.lean",
                                          "scripts/CheckAlonCliqueDependencies.lean", "scripts/CheckAlonCubeDependencies.lean",
                                          "scripts/CheckAlonTarsiDependencies.lean", "scripts/lake.sh", "scripts/cache.sh")]
        config_files.extend([COVERAGE, FINAL_AUDIT, ROOT / "papers/alon-1999-parity-port.json",
                             ROOT / "scripts/prepare_alon_parity.py"])
        config_files.append(ROOT / "scripts/replay_bkw_four_certificate.py")
        config_files.extend(ROOT / path for path in ['scripts/replay_bkw_six_certificate.py', 'scripts/bkw_six_replay.json', 'scripts/bkw_six_data/chunks.py', 'scripts/bkw_six_data/generate_join_data.py', 'scripts/bkw_six_data/generate_rows.py', 'scripts/bkw_six_data/generate_tree.py', 'scripts/bkw_six_data/independent.py', 'scripts/bkw_six_data/middle-row-counts.json', 'scripts/bkw_six_data/partition_counts.py', 'scripts/bkw_six_data/replay_data.py', 'scripts/bkw_six_data/residual_cycles.py'])
        config_files.extend(ROOT / path for path in matching_audit.INPUTS)
        config_files.extend(ROOT / path for path in ("scripts/bkw_matching_evidence.py", "scripts/BKWTotalSix.lean",
            "scripts/bkw-total-six.sh", "integrations/bkw-matching/serve.sh", "integrations/bkw-matching/build-service.sh"))
        joint_evidence = read_joint_evidence(FOUR_COLOR_RECORD)
        with tempfile.TemporaryDirectory(prefix="alon-joint-source-audit-") as directory:
            port = Path(directory)
            materialize_four_color(port)
            for path in FOUR_COLOR_COMPILED:
                code = strip_comments_and_strings((port / path).read_text())
                if forbidden := FORBIDDEN_PROOF.search(code):
                    raise RuntimeError(f"Forbidden token {forbidden[0]} in the joint source {path}")
        config_files.extend([FOUR_COLOR_RECORD, *(ROOT / path for path in FOUR_COLOR_INPUTS),
                             ROOT / ".github/workflows/alon-fourcolor.yml",
                             ROOT / ".github/actions/fourcolor-environment/action.yml",
                             ROOT / "integrations/fourcolor/partition_build.py"])
        def hashes():
            return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in [*sources, *config_files, *parity_sources]}

        reviewed_hashes = hashes()
        declarations = []
        for path in sources:
            code = strip_comments_and_strings(path.read_text())
            forbidden = FORBIDDEN_PROOF.search(code)
            if forbidden:
                raise RuntimeError(f"Forbidden token {forbidden[0]} in {path.relative_to(ROOT)}")
            namespaces = re.findall(r"^namespace\s+([A-Za-z0-9_.]+)\s*$", code, re.M)
            decls = re.findall(r"^(?:noncomputable\s+)?(theorem|lemma|def|structure)\s+([^\W\d]\w*['?!]*)(?=\s|[:({\[])", code, re.M)
            if decls and (len(namespaces) != 1 or not namespaces[0].startswith("MathPapers.")):
                raise RuntimeError(f"Use one explicit MathPapers namespace per source: {path}")
            for kind, name in decls:
                declarations.append({"name": f"{namespaces[0]}.{name}", "kind": kind,
                                     "source": str(path.relative_to(ROOT))})
        if not declarations:
            raise RuntimeError("No declarations found")
        square_run = run([sys.executable, "scripts/replay_bkw_four_certificate.py"], "bkw-four-numerical.log")
        square_source = "MathPapers/Combinatorics/BKWFourScan.lean"
        if f"K4_NUMERIC_OK {reviewed_hashes[square_source]} " not in square_run:
            raise RuntimeError("Missing balanced K4,4 numerical certificate receipt")
        from replay_bkw_six_certificate import checked_plan
        six_digest, six_modules = checked_plan(ROOT, reviewed_hashes)
        six_marginals = "scripts/bkw_six_data/middle-row-counts.json"
        generator_out = run([sys.executable, "scripts/bkw_six_data/replay_data.py", "MathPapers/Combinatorics"],
                            "bkw-six-generation.log")
        expected_generation = f"40 generated Lean sources match byte-for-byte; certificate SHA-256 {reviewed_hashes[six_marginals]}"
        if generator_out.splitlines().count(expected_generation) != 1:
            raise RuntimeError("Six-square generator receipt did not match the reviewed data")
        six_run = run([sys.executable, "scripts/replay_bkw_six_certificate.py"], "bkw-six-numerical.log")
        six_rows = re.findall(r"^K6_MODULE_OK (BKWLatin\w+) mode=lake wall_seconds=([0-9.]+) sampled_peak_MiB=([0-9.]+)$", six_run, re.M)
        six_total = re.findall(rf"^K6_CERTIFICATES_OK {six_digest} modules={len(six_modules)} mode=lake wall_seconds=([0-9.]+) sampled_peak_MiB=([0-9.]+)$", six_run, re.M)
        if [row[0] for row in six_rows] != six_modules or len(six_total) != 1:
            raise RuntimeError("Missing or mismatched six-square kernel replay receipt")
        six_receipt = {
            "manifest": "scripts/bkw_six_replay.json", "manifest_sha256": six_digest, "mode": "lake",
            "module_count": len(six_modules), "wall_seconds": float(six_total[0][0]),
            "regenerated_source_count": 40, "middle_row_counts_sha256": reviewed_hashes[six_marginals],
            "sampled_peak_rss_mib": float(six_total[0][1]),
            "modules": [{"name": name, "wall_seconds": float(seconds), "sampled_peak_rss_mib": float(peak)}
                        for name, seconds, peak in six_rows],
        }
        run(["bash", "scripts/lake.sh", "build"], "build.log")
        run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
             "scripts/BKWTotalSix.lean"], "bkw-total-six-cli.log")
        audit = REPORTS / "AxiomAudit.lean"
        # Import each source explicitly, so an omitted root import cannot evade the audit.
        modules = [str(p.relative_to(ROOT).with_suffix("")).replace("/", ".") for p in sources]
        audit.write_text("\n".join(f"import {m}" for m in modules) + "\n\n" +
                         "\n".join(f"#print axioms {d['name']}" for d in declarations) + "\n")
        # Keep the complete replay file, but bound Lean's stack use per process.
        # Every shard imports all sources and retains the original declaration order.
        imports, queries = audit.read_text().split("\n\n", 1)
        lines = queries.splitlines(keepends=True)
        if len(lines) != len(declarations):
            raise RuntimeError("Axiom query count mismatch")
        chunks = []
        with tempfile.TemporaryDirectory(prefix="mathpapers-axioms-") as directory:
            shard = Path(directory) / "AuditPart.lean"
            for start in range(0, len(lines), 1000):
                shard.write_text(imports + "\n\n" + "".join(lines[start:start + 1000]))
                proc = subprocess.run(
                    ["bash", "scripts/lake.sh", "env", "lean", "-s65536",
                     "-DwarningAsError=true", str(shard)],
                    cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                chunks.append(proc.stdout)
                (REPORTS / "axioms.log").write_text("".join(chunks))
                print(proc.stdout, end="", flush=True)
                if proc.returncode:
                    raise RuntimeError(f"Axiom audit failed at offset {start} ({proc.returncode})")
        output = "".join(chunks)
        for decl in declarations:
            name = re.escape(decl["name"])
            match = re.search(r"'" + name + r"' depends on axioms:\s*\[([^\]]*)\]", output, re.S)
            if match:
                axioms = [s.strip() for s in match[1].split(",") if s.strip()]
            elif re.search(r"'" + name + r"' does not depend on any axioms", output):
                axioms = []
            else:
                raise RuntimeError(f"Missing axiom output: {decl['name']}")
            if set(axioms) - ALLOWED_AXIOMS:
                raise RuntimeError(f"Unexpected axioms in {decl['name']}: {axioms}")
            decl["axioms"] = axioms
        route_output = run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
                            "scripts/CheckAlonDependencies.lean"], "alon-dependencies.log")
        route_output += run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
                             "scripts/CheckAlonGraphDependencies.lean"], "alon-graph-dependencies.log")
        route_output += run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
                             "scripts/CheckAlonCliqueDependencies.lean"], "alon-clique-dependencies.log")
        route_output += run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
                             "scripts/CheckAlonCubeDependencies.lean"], "alon-cube-dependencies.log")
        route_output += run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
                             "scripts/CheckAlonTarsiDependencies.lean"], "alon-tarsi-dependencies.log")
        route_output += run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
                             str(FINAL_AUDIT)], "alon-final-dependencies.log")
        run(["bash", "scripts/lake.sh", "env", "lean", "-DwarningAsError=true",
             "integrations/fourcolor/CheckReduction.lean"], "alon-7-5-reduction.log")
        final_roots = ["MathPapers.Combinatorics." + name for name in
                       re.findall(r"^    \(`([\w.]+), #\[", FINAL_AUDIT.read_text(), re.M)]
        if not final_roots or len(set(final_roots)) != len(final_roots):
            raise RuntimeError("Empty or duplicated final-section audit root")
        reachable_counts = {}
        for root in ALON_ROOTS + GRAPH_ROOTS + CLIQUE_ROOTS + CUBE_ROOTS + TARSI_ROOTS + final_roots:
            match = re.search(r"ALON_DEPENDENCY_OK " + re.escape(root) + r": (\d+) declarations;", route_output)
            if not match:
                raise RuntimeError(f"Missing Alon proof-route audit: {root}")
            reachable_counts[root] = int(match[1])
        coverage_status = check_coverage(declarations, reachable_counts)
        negative_output = run([sys.executable, "scripts/check_alon_negative_controls.py"],
                              "alon-negative-controls.log")
        if "ALON_NEGATIVE_CONTROLS_OK 2917" not in negative_output:
            raise RuntimeError("Missing Alon negative-control audit")
        final_sources = [ROOT / "MathPapers.lean", *sorted((ROOT / "MathPapers").rglob("*.lean"))]
        if final_sources != sources or hashes() != reviewed_hashes:
            raise RuntimeError("Verification inputs changed during this run; rerun to audit a single snapshot")
        report["joint_kernel_checks"] = {"7.5": {
            "declaration": joint_evidence["declaration"], "toolchain": joint_evidence["toolchain"],
            "axioms": joint_evidence["axioms"], "actions_run": joint_evidence["actions_run"],
            "evidence": str(FOUR_COLOR_RECORD.relative_to(ROOT)),
            "lean_4_19_reduction_audit": "reports/alon-7-5-reduction.log",
            "ported_sources_scanned": len(FOUR_COLOR_COMPILED),
            "local_check": "original and ported source hashes matched the separate joint kernel run",
        }}
        report["joint_kernel_checks"]["section_10_plane_edge_search"] = {
            **joint_evidence["plane_edge_search"], "toolchain": joint_evidence["toolchain"],
            "actions_run": joint_evidence["actions_run"], "evidence": str(FOUR_COLOR_RECORD.relative_to(ROOT)),
        }
        report["bipartite_list_algorithm"] = json.loads(COVERAGE.read_text())["section_10"]["bipartite_list_algorithm"]
        bkw_scope = json.loads(COVERAGE.read_text())["section_10"]
        report["bkw_section_7"] = bkw_scope["bkw_section_7"]
        report["bkw_section_7_conjectures"] = bkw_scope["bkw_section_7_conjectures"]
        report["cgmn_replacement_bounds"] = bkw_scope["cgmn_replacement_bounds"]
        report["cgmn_square_lists"] = bkw_scope["cgmn_square_lists"]
        report["cgmn_augmented_directions"] = bkw_scope["cgmn_augmented_directions"]
        report["bkw_small_bipartite"] = bkw_scope["bkw_small_bipartite"]
        report["bkw_regular_residual"] = bkw_scope["bkw_regular_residual"]
        report["bkw_prime_folded_coefficient"] = bkw_scope["bkw_prime_folded_coefficient"]
        report["bkw_arbitrary_matching_lists"] = bkw_scope["bkw_arbitrary_matching_lists"]
        report["hmt_three_choosability"] = bkw_scope["hmt_three_choosability"]
        report["hmt_recurrence"] = bkw_scope["hmt_recurrence"]
        report["ack_asymmetric_threshold"] = bkw_scope["ack_asymmetric_threshold"]
        report["hmt_fixed_palette"] = bkw_scope["hmt_fixed_palette"]
        report["bkw_eight_vertices"] = bkw_scope["bkw_eight_vertices"]
        report["bkw_integer_folded_coefficient"] = bkw_scope["bkw_integer_folded_coefficient"]
        report["bkw_prime_solver"] = bkw_scope["bkw_prime_solver"]
        report["bkw_named_lists"] = bkw_scope["bkw_named_lists"]
        report["bkw_nine_vertices"] = bkw_scope["bkw_nine_vertices"]
        report["cgmn_short_rectangle_lists"] = bkw_scope["cgmn_short_rectangle_lists"]
        report["bkw_ten_cubic_hosts"] = bkw_scope["bkw_ten_cubic_hosts"]
        report["cgmn_partial_upper"] = bkw_scope["cgmn_partial_upper"]
        report["bkw_component_solver"] = bkw_scope["bkw_component_solver"]
        report["bkw_ten_subcubic"] = bkw_scope["bkw_ten_subcubic"]
        report["bkw_ten_high_degree"] = bkw_scope["bkw_ten_high_degree"]
        report["cgmn_short_density"] = bkw_scope["cgmn_short_density"]
        report["cgmn_connector_budgets"] = bkw_scope["cgmn_connector_budgets"]
        report["bkw_six_core_profile"] = bkw_scope["bkw_six_core_profile"]
        report["bkw_crown_five"] = bkw_scope["bkw_crown_five"]
        report["bkw_prime_crown_excess"] = bkw_scope["bkw_prime_crown_excess"]
        report["bkw_crown_general"] = bkw_scope["bkw_crown_general"]
        report["bkw_four_shore_degree_four"] = bkw_scope["bkw_four_shore_degree_four"]
        report["bkw_crown_exact"] = bkw_scope["bkw_crown_exact"]
        report["bkw_crown_four"] = bkw_scope["bkw_crown_four"]
        report["bkw_crown_boundary"] = bkw_scope["bkw_crown_boundary"]
        report["bkw_ten_five_reduction"] = bkw_scope["bkw_ten_five_reduction"]
        report["bkw_crown_plus"] = bkw_scope["bkw_crown_plus"]
        report["bkw_four_width"] = bkw_scope["bkw_four_width"]
        report["bkw_crown_residue"] = bkw_scope["bkw_crown_residue"]
        report["ack_binary_deficit"] = bkw_scope["ack_binary_deficit"]
        report["bkw_crown_divisor"] = bkw_scope["bkw_crown_divisor"]
        report["bkw_host_four"] = bkw_scope["bkw_host_four"]
        report["bkw_ten_final"] = bkw_scope["bkw_ten_final"]
        report["bkw_crown_host"] = bkw_scope["bkw_crown_host"]
        report["bkw_crown_hall"] = bkw_scope["bkw_crown_hall"]
        report["bkw_crown_core"] = bkw_scope["bkw_crown_core"]
        report["bkw_crown_numbers"] = bkw_scope["bkw_crown_numbers"]
        report["bkw_crown_witness"] = bkw_scope["bkw_crown_witness"]
        report["bkw_crown_split"] = bkw_scope["bkw_crown_split"]
        report["bkw_crown_edge"] = bkw_scope["bkw_crown_edge"]
        report["bkw_eleven_cubic"] = bkw_scope["bkw_eleven_cubic"]
        report["bkw_crown_brooks"] = bkw_scope["bkw_crown_brooks"]
        report["bkw_crown_multi"] = bkw_scope["bkw_crown_multi"]
        report["bkw_crown_bundle"] = bkw_scope["bkw_crown_bundle"]
        report["bkw_eleven_five"] = bkw_scope["bkw_eleven_five"]
        report["bkw_eleven_four"] = bkw_scope["bkw_eleven_four"]
        report["jms_cycle"] = bkw_scope["jms_cycle"]
        report["jms_thick"] = bkw_scope["jms_thick"]
        report["jms_small"] = bkw_scope["jms_small"]
        report["jms_ring"] = bkw_scope["jms_ring"]
        report["jms_pattern"] = bkw_scope["jms_pattern"]
        report["jms_paste"] = bkw_scope["jms_paste"]
        report["jms_bound"] = bkw_scope["jms_bound"]
        report["bkw_eleven_easy"] = bkw_scope["bkw_eleven_easy"]
        report["jms_dp"] = bkw_scope["jms_dp"]
        report["jms_walk"] = bkw_scope["jms_walk"]
        report["jms_local"] = bkw_scope["jms_local"]
        report["jms_run"] = bkw_scope["jms_run"]
        report["jms_half"] = bkw_scope["jms_half"]
        report["jms_time"] = bkw_scope["jms_time"]
        report["bkw_eleven_single"] = bkw_scope["bkw_eleven_single"]
        report["bkw_eleven_high"] = bkw_scope["bkw_eleven_high"]
        report["bkw_eleven_final"] = bkw_scope["bkw_eleven_final"]
        report["jms_codec"] = bkw_scope["jms_codec"]
        report["bkw_threshold_kernel"] = bkw_scope["bkw_threshold_kernel"]
        report["bkw_threshold_kernel_run"] = bkw_scope["bkw_threshold_kernel_run"]
        report["bkw_bouquet"] = bkw_scope["bkw_bouquet"]
        report["bkw_hubs"] = bkw_scope["bkw_hubs"]
        report["bkw_two_bank"] = bkw_scope["bkw_two_bank"]
        report["bkw_threshold_kernel_stable"] = bkw_scope["bkw_threshold_kernel_stable"]
        report["bkw_threshold_kernel_alt"] = bkw_scope["bkw_threshold_kernel_alt"]
        report["bkw_threshold_kernel_general"] = bkw_scope["bkw_threshold_kernel_general"]
        report["bkw_threshold_kernel_vertex"] = bkw_scope["bkw_threshold_kernel_vertex"]
        report["bkw_three_bank"] = bkw_scope["bkw_three_bank"]
        report["bkw_threshold_kernel_ert"] = bkw_scope["bkw_threshold_kernel_ert"]
        report["bkw_threshold_kernel_fixed"] = bkw_scope["bkw_threshold_kernel_fixed"]
        report["bkw_threshold_kernel_valent"] = bkw_scope["bkw_threshold_kernel_valent"]
        report["bkw_threshold_kernel_slack"] = bkw_scope["bkw_threshold_kernel_slack"]
        report["bkw_threshold_kernel_double"] = bkw_scope["bkw_threshold_kernel_double"]
        report["bkw_four_bank"] = bkw_scope["bkw_four_bank"]
        report["bkw_threshold_kernel_chain"] = bkw_scope["bkw_threshold_kernel_chain"]
        report["bkw_threshold_kernel_corner"] = bkw_scope["bkw_threshold_kernel_corner"]
        report["bkw_threshold_kernel_fork"] = bkw_scope["bkw_threshold_kernel_fork"]
        report["bkw_four_disjoint"] = bkw_scope["bkw_four_disjoint"]
        report["bkw_four_two"] = bkw_scope["bkw_four_two"]
        report["bkw_four_mixed"] = bkw_scope["bkw_four_mixed"]
        report["bkw_threshold_kernel_pack"] = bkw_scope["bkw_threshold_kernel_pack"]
        report["bkw_threshold_kernel_tight"] = bkw_scope["bkw_threshold_kernel_tight"]
        report["bkw_threshold_kernel_rest"] = bkw_scope["bkw_threshold_kernel_rest"]
        report["bkw_threshold_kernel_cube"] = bkw_scope["bkw_threshold_kernel_cube"]
        report["bkw_three_full"] = bkw_scope["bkw_three_full"]
        report["bkw_detach"] = bkw_scope["bkw_detach"]
        report["bkw_sparse_tail"] = bkw_scope["bkw_sparse_tail"]
        report["bkw_threshold_kernel_hold"] = bkw_scope["bkw_threshold_kernel_hold"]
        report["bkw_hard_contact"] = bkw_scope["bkw_hard_contact"]
        report["bkw_threshold_kernel_theta"] = bkw_scope["bkw_threshold_kernel_theta"]
        report["bkw_contact_star"] = bkw_scope["bkw_contact_star"]
        report["bkw_threshold_kernel_ten"] = bkw_scope["bkw_threshold_kernel_ten"]
        report["bkw_threshold_kernel_fifteen"] = bkw_scope["bkw_threshold_kernel_fifteen"]
        report["bkw_triple_contact"] = bkw_scope["bkw_triple_contact"]
        report["bkw_full_contact"] = bkw_scope["bkw_full_contact"]
        report["cgmn_exact_gap"] = bkw_scope["cgmn_exact_gap"]
        report["bkw_six_square"] = bkw_scope["bkw_six_square"]
        report["bkw_six_numerical_replay"] = six_receipt
        report["bkw_prime_square"] = bkw_scope["bkw_prime_square"]
        report["bkw_five_five"] = bkw_scope["bkw_five_five"]
        report["bkw_four_four"] = bkw_scope["bkw_four_four"]
        report["ert_theta_core"] = bkw_scope["ert_theta_core"]
        report["bkw_edge_palettes"] = bkw_scope["bkw_edge_palettes"]
        report["bkw_core_lift"] = bkw_scope["bkw_core_lift"]
        report["bkw_support_lists"] = bkw_scope["bkw_support_lists"]
        report["bkw_prescribed_shore"] = bkw_scope["bkw_prescribed_shore"]
        report["bkw_forest_total"] = bkw_scope["bkw_forest_total"]
        report["cgmn_orientation_parity"] = bkw_scope["cgmn_orientation_parity"]
        report["cgmn_nonregular_and_partial"] = bkw_scope["cgmn_nonregular_and_partial"]
        report["bkw_balanced_three"] = bkw_scope["bkw_balanced_three"]
        report["bkw_local_shore"] = bkw_scope["bkw_local_shore"]
        report["bkw_rectangle_components"] = bkw_scope["bkw_rectangle_components"]
        report["cgmn_color_gap"] = bkw_scope["cgmn_color_gap"]
        report["cgmn_bipartite_gap"] = bkw_scope["cgmn_bipartite_gap"]
        report["cgmn_total_gap_questions"] = bkw_scope["cgmn_total_gap_questions"]
        report["bkw_theorem_9"] = json.loads(COVERAGE.read_text())["section_10"]["bkw_theorem_9"]
        report["bkw_theorem_8"] = json.loads(COVERAGE.read_text())["section_10"]["bkw_theorem_8"]
        report["bkw_theorem_7"] = json.loads(COVERAGE.read_text())["section_10"]["bkw_theorem_7"]
        report["bkw_theorem_6"] = json.loads(COVERAGE.read_text())["section_10"]["bkw_theorem_6"]
        report["bkw_theorem_6"]["matching_kernel_check"] = checked_matching()
        report["bkw_theorem_5"] = json.loads(COVERAGE.read_text())["section_10"]["bkw_theorem_5"]
        report["bkw_theorem_4"] = json.loads(COVERAGE.read_text())["section_10"]["bkw_theorem_4"]
        report["bkw_theorem_3"] = json.loads(COVERAGE.read_text())["section_10"]["bkw_theorem_3"]
        report.update(numbered_paper_results=coverage_status, parity_source_hashes={
            p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in parity_sources})
        report.update(status="kernel_checked", declarations=declarations,
                      theorem_count=sum(d["kind"] in {"theorem", "lemma"} for d in declarations),
                      definition_count=sum(d["kind"] == "def" for d in declarations),
                      structure_count=sum(d["kind"] == "structure" for d in declarations),
                      allowed_axioms=sorted(ALLOWED_AXIOMS),
                      alon_proof_route={
                          "status": "passed",
                          "negative_control_count": 2917,
                          "sum_bound_required_dependency": "MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero",
                          "forbidden_import_prefix": "Mathlib.Combinatorics.Additive.",
                          "forbidden_nonlocal_dependency_substrings": [
                              "cauchy_davenport", "restricted_sum", "sumset", "erdos_heilbronn"],
                          "restricted_sum_required_helpers": [
                              "MathPapers.Combinatorics.AlonRestricted.exists_covering_list",
                              "MathPapers.Combinatorics.AlonRestricted.shiftedProduct_top_coeff",
                              "MathPapers.Combinatorics.AlonRestricted.restricted_product_eval_zero"],
                          "restricted_sum_independent_of_cauchy_davenport": True,
                          "distinct_sum_required_helpers": [
                              "MathPapers.Combinatorics.AlonRestricted.theorem_4_1",
                              "MathPapers.Combinatorics.AlonVandermonde.vandermonde_coeff_formula",
                              "MathPapers.Combinatorics.AlonVandermonde.vandermondePolynomial_eval_ne_zero"],
                          "vandermonde_coefficient_required_helpers": [
                              "MathPapers.Combinatorics.AlonVandermonde.scaled_monomial_coeff",
                              "MathPapers.Combinatorics.AlonVandermonde.falling_factorial_det"],
                          "erdos_heilbronn_required_helpers": [
                              "MathPapers.Combinatorics.AlonDistinct.proposition_4_2",
                              "MathPapers.Combinatorics.AlonErdosHeilbronn.two_set_bound",
                              "MathPapers.Combinatorics.AlonErdosHeilbronn.restrictedPairSums_erase_right",
                              "MathPapers.Combinatorics.AlonErdosHeilbronn.exists_saturating_subset",
                              "MathPapers.Combinatorics.AlonErdosHeilbronn.restrictedPairSums_mono",
                              "MathPapers.Combinatorics.AlonErdosHeilbronn.saturated_eq_univ",
                              "MathPapers.Combinatorics.AlonErdosHeilbronn.restrictedPairSums_self_of_card_le_one"],
                          "general_family_required_helpers": [
                              "MathPapers.Combinatorics.AlonDistinct.proposition_4_2",
                              "MathPapers.Combinatorics.AlonGeneral.exists_subfamily_card",
                              "MathPapers.Combinatorics.AlonGeneral.distinctSums_mono"],
                          "general_saturation_required_helpers": [
                              "MathPapers.Combinatorics.AlonGeneral.exists_decrement",
                              "MathPapers.Combinatorics.AlonGeneral.exists_profile_sum",
                              "MathPapers.Combinatorics.AlonGeneral.staircase_sum_le",
                              "MathPapers.Combinatorics.AlonGeneral.bound_of_small_profile"],
                          "greedy_profile_required_helpers": [
                              "MathPapers.Combinatorics.AlonGeneral.greedySizes_succ",
                              "MathPapers.Combinatorics.AlonGeneral.greedySizes_strictAnti",
                              "MathPapers.Combinatorics.AlonGeneral.greedySizes_pos",
                              "MathPapers.Combinatorics.AlonGeneral.greedySizes_le"],
                          "fixed_cardinality_required_helpers": [
                              "MathPapers.Combinatorics.AlonGeneral.theorem_4_5",
                              "MathPapers.Combinatorics.AlonFixed.greedySizes_const",
                              "MathPapers.Combinatorics.AlonFixed.greedySizes_const_last_pos",
                              "MathPapers.Combinatorics.AlonFixed.sum_greedySizes_const",
                              "MathPapers.Combinatorics.AlonFixed.adjacent_choose_sum",
                              "MathPapers.Combinatorics.AlonFixed.greedy_bound_identity",
                              "MathPapers.Combinatorics.AlonFixed.distinctSumsOfCard_zero"],
                          "selection_size_boundary_required_helpers": [
                              "MathPapers.Combinatorics.AlonFixed.distinctSumsOfCard_eq_empty_of_card_lt",
                              "MathPapers.Combinatorics.AlonFixed.mem_distinctSumsOfCard_iff_subset",
                              "MathPapers.Combinatorics.AlonFixed.bound_nonpos_of_card_lt"],
                          "product_restriction_required_helpers": [
                              "MathPapers.Combinatorics.AlonRestricted.theorem_4_1",
                              "MathPapers.Combinatorics.AlonProduct.productRestriction_totalDegree",
                              "MathPapers.Combinatorics.AlonProduct.productRestriction_coeff_ne_zero",
                              "MathPapers.Combinatorics.AlonProduct.binomial_ne_zero"],
                          "product_coefficient_required_helpers": [
                              "MathPapers.Combinatorics.AlonProduct.productRestriction_coeff",
                              "MathPapers.Combinatorics.AlonProduct.linearSum_power_degree_le",
                              "MathPapers.Combinatorics.AlonVandermonde.linearSum_pow_coeff",
                              "MvPolynomial.coeff_mul_X", "MvPolynomial.coeff_eq_zero_of_totalDegree_lt"],
                          "product_saturation_required_helpers": [
                              "MathPapers.Combinatorics.AlonProduct.exists_saturating_right_subset",
                              "MathPapers.Combinatorics.AlonProduct.productRestrictedSums_mono",
                              "MathPapers.Combinatorics.AlonProduct.bound_of_small_cards"],
                          "product_small_side_required_helpers": [
                              "MathPapers.Combinatorics.AlonProduct.bound_of_small_side",
                              "MathPapers.Combinatorics.AlonProduct.right_card_sub_one_le",
                              "MathPapers.Combinatorics.AlonProduct.saturated_eq_univ"],
                          "product_restriction_independent_of_other_local_sumset_bounds": True,
                          "sharpness_required_helpers": [
                              "MathPapers.Combinatorics.AlonGeneral.theorem_4_5",
                              "MathPapers.Combinatorics.AlonSharp.card_initial",
                              "MathPapers.Combinatorics.AlonSharp.initial_upper_bound",
                              "MathPapers.Combinatorics.AlonSharp.sums_subset_interval",
                              "MathPapers.Combinatorics.AlonSharp.lift_sum_bounds",
                              "MathPapers.Combinatorics.AlonSharp.sorted_profile",
                              "MathPapers.Combinatorics.AlonGeneral.le_greedySizes"],
                          "product_attainment_iff": "k,l >= 2 and (k+l != p+2 or p >= 5), for nonempty feasible sizes",
                          "product_attainment_construction_roots": [
                              "MathPapers.Combinatorics.AlonProductSharp.progression_exact",
                              "MathPapers.Combinatorics.AlonProductSharp.critical_pair",
                              "MathPapers.Combinatorics.AlonProduct.saturated_eq_univ"],
                          "theorem_5_1_required_helpers": [
                              "MathPapers.Combinatorics.AlonHopfStiefel.witness_of_lt_beta",
                              "MathPapers.Combinatorics.AlonHopfStiefel.grid_top_coeff_ne_zero",
                              "MathPapers.Combinatorics.Alon.sumPolynomial_eval_zero",
                              "MathPapers.Combinatorics.AlonVector.transport_bound",
                              "MathPapers.Combinatorics.AlonVector.lift_finset",
                              "FiniteDimensional.span_finset", "GaloisField.finrank",
                              "LinearEquiv.ofFinrankEq", "Module.finrank_zero_iff"],
                          "digit_sharpness": {
                              "equality": "initial r + initial s = initial (beta p r s)",
                              "dimension_condition": "r <= p^d and s <= p^d, including zero sizes",
                              "construction_independent_of_polynomial_bound": True,
                              "no_carry": "Lucas congruence with low digit removal and extension",
                              "inclusions": ["split_value_add and condition_of_beta_le",
                                             "witness_of_lt_beta and digits_add_of_no_carry"],
                              "ambient_minimum": "coordinates_for_inputs, embedded_attainment and vector_space_sum_bound",
                          },
                          "theorem_6_1": {
                              "graph": "finite edge labels with two distinct endpoints each",
                              "coefficient": "(-1)^(card E + 1) at the all-ones exponent",
                              "grid": "Combinatorial Nullstellensatz on {0,1}^E",
                              "nonzero_iff": "nonempty selection and every selected degree divisible by p",
                              "conclusion": "degree p on exactly the endpoints of the selected edges",
                              "forbidden_nonlocal_dependencies": "regular-subgraph names and declarations from mathlib graph modules",
                              "audit_roots": GRAPH_ROOTS,
                          },
                          "proposition_6_2": {
                              "cliques": "unordered vertex sets in SimpleGraph.cliqueFinset",
                              "coefficient": "(-1)^(card V) at the all-ones exponent",
                              "count": "signed nonempty-subset expansion with extension multiplicities",
                              "grid": "nonzero iff U is nonempty and p divides its hit count",
                              "dimension": "d*(p-1) < card V",
                              "threshold_counterexample": "p-1 disjoint copies of K_d for every positive d",
                              "audit_roots": CLIQUE_ROOTS,
                          },
                          "theorem_6_3": {
                              "field": "real numbers, arbitrary nonnegative dimension",
                              "reduction": "reflect exactly the unit coordinates of the omitted vertex",
                              "polynomial": "Q(0) * product (1-X_i) - Q; Q is the product of the affine factors",
                              "coefficient_when_m_lt_n": "(-1)^(n+m) * product b_j",
                              "author_manuscript_p12": "with the printed subtraction the exponent is n+m, not n+m+1",
                              "minimum": "n opposite coordinate hyperplanes for every prescribed omitted vertex",
                              "audit_roots": CUBE_ROOTS,
                          },
                          "theorem_7_2": {
                              "graph": "finite edge labels with distinct tail and head, adjacency in the underlying graph",
                              "coefficient": "EE(D)-EO(D) with oriented factors; multiply by (-1)^backward for ordered factors",
                              "parity": "edge subsets with equal indegree and outdegree at every vertex, including the empty set",
                              "grid": "integer lists of size greater than outdegree; paper interface uses equality with outdegree+1",
                              "audit_roots": TARSI_ROOTS,
                          },
                          "reachable_declaration_counts": reachable_counts,
                      },
                      lean_toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                      sha256=reviewed_hashes,
                      scope="Finite scalar variance and Alon's polynomial proofs of Theorems 3.2 and 4.1, Proposition 4.2, Lemma 4.4, Theorem 4.3 (binary Erdos-Heilbronn), both assertions of Theorem 4.5, Theorem 4.6, and Proposition 4.7. Theorem 4.5 uses equation (7)'s greedy cardinalities, positive strictly decreasing profiles, exact-total shrinking to the Proposition 4.2 ceiling, independently selected subsets and sumset monotonicity. Saturation, the staircase lower bound, prime two, single and empty families, empty coordinates and infeasible profiles are covered. The paper-facing integer interface retains the original nonempty and sorted-cardinality assumptions; the underlying bound works for any input order with positive last greedy size. Theorem 4.6 specializes the local integer Theorem 4.5 to a constant family using the proved greedy formula and adjacent-triangular-number identity. Sums of injective tuples are proved equivalent to sums of subsets of cardinality s. Empty selections, s greater than the set cardinality, full-cardinality selections and integer subtraction are treated explicitly; the global natural version uses s*card(A)+1-s^2 with truncated subtraction only after adding one. Proposition 4.7 uses h=X0*X1-1 directly in the local Theorem 4.1, with the proved binomial coefficient, nonvanishing below p, right-subset shrinking to total size p+3, and a separate singleton-side argument removing at most one inverse. Both natural and original integer bounds are checked. The coefficient extraction reuses only the generic local multinomial coefficient lemma; the Proposition 4.7 route is independent of the other local sumset bounds. Theorem 4.5 attains equality for every admissible profile using nested residue intervals, including wraparound and saturation. The upper bound and infeasible case are independent of the polynomial lower bound. Attainment of the original integer bound in Proposition 4.7 is classified for all nonempty feasible sizes. ANR (1995), published Theorem 4, p. 254, gives progressions through total size p+1. A reflected complement handles total p+2 for primes at least five. At that total the fields of orders two and three always give the full field. A singleton side has sharp minimum one less than the opposite size. Section 5 Theorem 5.1 is proved for finite subsets of arbitrary prime-field vector spaces by the finite span, equal-rank finite field in positive dimension, and the grid polynomial whose degree-n coefficient is choose(n,k). Equation (8) uses signed strict endpoints; beta is the least positive admissible degree on nonempty inputs, with zero for empty sizes. Rank zero, singleton grids, and characteristic-dependent coefficients are included. The sharpness assertion after Theorem 5.1 is proved by digit initial segments and two constructive set inclusions, including the exact dimension condition and an attained minimum for arbitrary feasible sizes in the original space. Theorem 6.1 for finite loopless multigraphs is proved from the Boolean-grid polynomial, handshake identity, Fermat degree indicator and endpoint subgraph without an existing regular-subgraph existence theorem. Proposition 6.2 is verified via the weighted inclusion-exclusion polynomial, exact counting on the Boolean grid, Fermat and the squarefree coefficient. Theorem 6.3 is verified by coordinate reflection, the squarefree coefficient of the origin-normalized polynomial, and the Boolean grid. Opposite coordinate faces attain the minimum for every omitted vertex, including dimension zero. Theorem 7.2 is verified via the signed graph-polynomial expansion, balanced edge reversals, and the integer list grid. The vertex-order sign, directed cycle coefficients, and disconnected Eulerian subgraphs are checked. Earlier coefficient and restricted-sum results retain their documented scopes. The Combinatorial Nullstellensatz, multinomial theorem and Vandermonde determinant facts are reused; no existing sumset theorem is imported or reached, and the restricted-sum proofs do not depend on the earlier Cauchy-Davenport proof. Sections 1–3 and 7–10 are mapped in papers/alon-1999-coverage.json. The proof of 7.3 uses a pinned source port of the Petrov parity calculation. Spherical embedding certificates encode planarity in 7.4. The Lean 4.19 build checks the 7.5 reduction. A separate Lean 4.34.0-rc2 run checks the closed 7.5 proof with the full four-color proof, the tetrahedron application and all 633 configuration dependencies. This run matches its archived evidence to the exact original and ported source bytes. Numbered conjectures 7.1 and 8.4 are definitions. The section 10 plane edge search enumerates the list grid. Its success for any three distinct labels per edge follows from the joint 7.5 theorem. The Boolean grid for regular subgraphs has exponential size. BKW Theorem 7 and Corollaries 7.1 and 7.2 use constructive alternator pruning, local Theorem 3 and cellular-map density bounds. Both list algorithms have a verified sequential word-cost polynomial. BKW Conjecture C is proved on every simple K_{2,n} by a certified edge-first solver. CGMN Lemma 8 and the padding and restriction proof cover all simple K_{a,t} with 1 <= a < t. The general bipartite multigraph statement remains registered as a conjecture. CGMN Propositions 3 and 7, Lemma 4 and Corollary 5 are also checked for the replacement construction. The Dirac subdivision and bad lists establish Proposition 6, closing both equalities in Theorem 2. BKW Conjecture C is also verified on K_(3,3) via an exact coefficient of minus one, under a one-shore degree condition and for components fitting a degree-preserving rectangle. The general colour comparison gives an edge-list counterexample from a total gap of three; the bipartite total gap is at most one and is attained by the CGMN family. The nonregular CGMN support subgraphs have exact total parameters; partial replacements have a list lower bound and a conditional ordinary colouring obstruction. Clique orientations with repeated local degrees cancel in opposite-parity pairs; a unique transitive orientation gives list colouring. Forest support, precoloured shores and bipartite support-degree budgets provide sufficient special cases of BKW Conjecture C. The mixed list property reduces to the simple-support 2-core. Bipartite cores satisfying the local degree-plus-neighbour bound have a verified polynomial solver. Common or shore-local edge palettes and the graph-only maximum-degree condition give verified polynomial special cases of BKW Conjecture C. Two-choosability of the simple support gives the BKW endpoint edge budget and a vertex budget of degree plus two. Balanced K4,4 has arbitrary shore and edge budgets 4/6/5 via a checked coefficient of 576 and the mixed 6/5 boundary is sharp. Balanced K5,5 has arbitrary mixed 7/6 lists, even with left vertices at six and matching edges at five, by a cyclic norm and an exact coefficient congruence modulo five; both uniform budgets are sharp. For every prime p, the balanced graph K(p,p) admits arbitrary mixed vertex/edge lists p+2/p+1 via a p-group fixed point count, the signed folded coefficient and the integer Nullstellensatz. For K(6,6), the integer graph coefficient 199065600 yields arbitrary 8/7 total lists. The count of reduced order-seven Latin squares is verified via signed cancellation and a finite exact-cover count. Paper-to-Lean correspondence is manually reviewed.")
    except Exception as exc:
        report.update(status="failed", error=str(exc))
        raise
    finally:
        report["finished_at_utc"] = datetime.now(timezone.utc).isoformat()
        report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(f"Verified {report['theorem_count']} theorems and {report['definition_count']} definitions and {report['structure_count']} structures.")


if __name__ == "__main__":
    main()
