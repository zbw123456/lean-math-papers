import MathPapers.Combinatorics.CliqueDivisibility
import Lean.Util.CollectAxioms

/-! Check the elaborated terms of Proposition 6.2. Only graph and clique definitions,
their decidability instances, membership and the cardinality projection are needed. -/

open Lean in
run_cmd do
  let env ← getEnv
  let own := fun n : Name => `MathPapers.Combinatorics.AlonClique ++ n
  let cube := fun n : Name => `MathPapers.Combinatorics.AlonGraph ++ n
  let cn := `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
  let signedSum := own `signed_powerset_sum
  let regroup := own `inclusionPolynomial_regroup
  let evaluate := own `inclusionPolynomial_eval
  let degree := own `power_degree_lt
  let coeff := own `cliquePolynomial_coeff
  let grid := own `boolean_nonzero
  let modular := own `cliquePolynomial_eval_ne_zero_iff
  let paper := own `proposition_6_2
  let graphDefinitions := #[`SimpleGraph, `SimpleGraph.mk, `SimpleGraph.Adj,
    `SimpleGraph.loopless._autoParam, `SimpleGraph.symm._autoParam,
    `SimpleGraph.IsClique, `SimpleGraph.isClique_iff, `SimpleGraph.IsNClique,
    `SimpleGraph.IsNClique.mk, `SimpleGraph.IsNClique.isClique, `SimpleGraph.IsNClique.card_eq,
    `SimpleGraph.isNClique_iff, `SimpleGraph.cliqueFinset, `SimpleGraph.mem_cliqueFinset_iff,
    `SimpleGraph.instDecidableIsNCliqueOfDecidableEqOfDecidableRelAdj,
    `SimpleGraph.instDecidableIsCliqueToSetOfDecidableEqOfDecidableRelAdj,
    `SimpleGraph.instDecidableIsCliqueToSetOfDecidableEqOfDecidableRelAdj._proof_1]
  for (root, reason, helpers) in #[
      (signedSum, "signed nonempty subset expansion",
        #[own `signedMonomial_eq_neg_prod, `Finset.prod_one_add, `Finset.sum_erase_add]),
      (regroup, "regrouping by containing cliques", #[own `extensionCount, own `signed_powerset_sum, `Finset.sum_comm]),
      (evaluate, "counting intersected cliques once",
        #[own `inclusionPolynomial_regroup, own `originProduct_eval_on, own `hitCount, `Finset.sum_boole]),
      (degree, "zero extension counts above order d",
        #[own `extensionCount_zero, own `inclusionPolynomial_degree_le, `MvPolynomial.totalDegree_pow]),
      (coeff, "full squarefree coefficient", #[own `power_degree_lt, cube `originProduct_coeff,
        cube `edgeExponent_degree, `MvPolynomial.coeff_eq_zero_of_totalDegree_lt]),
      (grid, "Boolean Nullstellensatz", #[cn, own `cliquePolynomial_coeff, cube `edgeExponent_univ_apply]),
      (modular, "Fermat and the origin", #[own `inclusionPolynomial_eval, cube `originProduct_eval,
        `ZMod.pow_card_sub_one_eq_one, `ZMod.natCast_zmod_eq_zero_iff_dvd]),
      (paper, "nonempty divisible clique count", #[own `boolean_nonzero, cube `boolean_point_is_edgePoint,
        own `cliquePolynomial_eval_ne_zero_iff, `SimpleGraph.mem_cliqueFinset_iff, `SimpleGraph.IsNClique.card_eq])] do
    let (_, result) := ((CollectAxioms.collect root).run env).run {}
    for dep in result.visited.toList do
      if dep == cube `theorem_6_1 then
        throwError "Proposition 6.2 depends on the regular subgraph theorem"
      let name := dep.toString
      let moduleName := (env.getModuleIdxFor? dep).map fun i => env.header.moduleNames[i.toNat]!.toString
      if (`SimpleGraph).isPrefixOf dep ||
          moduleName.any (fun m => m.startsWith "Mathlib.Combinatorics.SimpleGraph.") then
        unless graphDefinitions.contains dep do
          throwError "External graph result outside the clique interface in 6.2: {dep}"
      unless name.startsWith "MathPapers." do
        let normalized := name.toLower.replace "_" ""
        if (normalized.splitOn "clique").length > 1 &&
            #["divisib", "dvd", "zeromod"].any (fun s => (normalized.splitOn s).length > 1) then
          throwError "External clique-divisibility result in 6.2: {dep}"
    for helper in helpers do
      unless result.visited.contains helper do
        throwError "Alon 6.2 omits {reason}: {helper}"
    if root != grid && root != paper && result.visited.contains cn then
      throwError "Elementary step of Alon 6.2 unexpectedly uses the Nullstellensatz: {root}"
    logInfo m!"ALON_DEPENDENCY_OK {root}: {result.visited.toList.length} declarations; {reason} checked; no existing clique-divisibility theorem."
