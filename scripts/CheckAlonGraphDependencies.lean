import MathPapers.Combinatorics.RegularSubgraph
import Lean.Util.CollectAxioms

/-! Audit the elaborated terms of Alon 6.1, independently of the sumset modules. -/

open Lean in
run_cmd do
  let env ← getEnv
  let localName := fun n : Name => `MathPapers.Combinatorics.AlonGraph ++ n
  let nullstellensatz := `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
  let handshake := localName `edge_count_of_average
  let coeff := localName `graphPolynomial_coeff
  let grid := localName `boolean_nonzero
  let modular := localName `graphPolynomial_eval_ne_zero_iff
  let selection := localName `exists_divisible_selection
  let endpoints := localName `regular_on_endpoints
  let paper := localName `theorem_6_1
  for (root, reason, helpers) in #[
      (handshake, "average degree and endpoint count", #[localName `sum_degrees, localName `LooplessMultigraph.card_ends]),
      (coeff, "squarefree coefficient", #[localName `originProduct_coeff, localName `edgeExponent_degree,
        localName `vertexProduct_degree_le, localName `incidenceForm_degree_le,
        `MvPolynomial.coeff_X_mul, `MvPolynomial.coeff_eq_zero_of_totalDegree_lt]),
      (grid, "Boolean Nullstellensatz", #[nullstellensatz, localName `graphPolynomial_coeff,
        localName `edgeExponent_univ_apply, localName `originProduct_degree_le]),
      (modular, "modular degree test", #[localName `originProduct_eval, localName `vertexFactor_eval,
        localName `incidenceForm_eval, `ZMod.pow_card_sub_one_eq_one, `ZMod.natCast_zmod_eq_zero_iff_dvd]),
      (selection, "nonempty divisible selection", #[localName `boolean_nonzero, localName `boolean_point_is_edgePoint,
        localName `graphPolynomial_eval_ne_zero_iff]),
      (endpoints, "positive degrees below twice the prime", #[localName `degree, `Finset.mem_biUnion,
        `Nat.eq_of_dvd_of_lt_two_mul]),
      (paper, "regular subgraph on the selected endpoints", #[localName `edge_count_of_average,
        localName `exists_divisible_selection, localName `regular_on_endpoints, nullstellensatz])] do
    let (_, result) := ((CollectAxioms.collect root).run env).run {}
    for dep in result.visited.toList do
      let name := dep.toString
      unless name.startsWith "MathPapers.Combinatorics.AlonGraph." do
        let normalized := name.toLower.replace "_" ""
        if (normalized.splitOn "regularsubgraph").length > 1 then
          throwError "External regular-subgraph dependency in Alon 6.1: {dep}"
        if let some idx := env.getModuleIdxFor? dep then
          let modName := env.header.moduleNames[idx.toNat]!.toString
          if #["Mathlib.Combinatorics.SimpleGraph.", "Mathlib.Combinatorics.Digraph.",
              "Mathlib.Combinatorics.Graph."].any (fun prefixName => modName.startsWith prefixName) then
            throwError "External graph-theory dependency in Alon 6.1: {dep} ({modName})"
    for helper in helpers do
      unless result.visited.contains helper do
        throwError "Alon 6.1 omits {reason}: {helper}"
    if #[handshake, coeff, modular, endpoints].contains root && result.visited.contains nullstellensatz then
      throwError "Elementary step in Alon 6.1 unexpectedly reaches the Nullstellensatz: {root}"
    logInfo m!"ALON_DEPENDENCY_OK {root}: {result.visited.toList.length} declarations; {reason} checked; no external regular-subgraph theorem."
