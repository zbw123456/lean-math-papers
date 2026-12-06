import MathPapers.Combinatorics.AlonTarsi
import Lean.Util.CollectAxioms

/-! Check the proof terms of the Alon–Tarsi coefficient and list-coloring theorem. -/
open Lean in
run_cmd do
  let env ← getEnv
  let own := fun n : Name => `MathPapers.Combinatorics.AlonTarsi ++ n
  let cn := `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
  let expansion := own `orientation_expansion
  let balance := own `flipped_exponent_eq_iff
  let coefficient := own `orientation_coefficient
  let ordered := own `ordered_coefficient
  let evaluation := own `eval_ne_zero_iff
  let lists := own `list_coloring
  let paper := own `theorem_7_2
  let graphDefs := #[`SimpleGraph, `SimpleGraph.mk, `SimpleGraph.Adj,
    `SimpleGraph.symm._autoParam, `SimpleGraph.loopless._autoParam]
  for (root, reason, helpers) in #[
      (expansion, "signed expansion over edge subsets", #[`Fintype.prod_add, own `product_variables,
        `Finset.prod_neg, `MvPolynomial.monomial_mul]),
      (balance, "balanced flipped edges", #[own `eulerianSubsets, own `exponentVector_apply,
        `Finset.sum_add_sum_compl]),
      (coefficient, "Eulerian parity coefficient", #[own `orientation_expansion, own `flipped_exponent_eq_iff,
        own `eulerian_sign_sum, `MvPolynomial.coeff_sum, `MvPolynomial.coeff_monomial]),
      (ordered, "vertex-order sign", #[own `ordered_polynomial_sign, own `orientation_coefficient]),
      (evaluation, "proper coloring from nonzero evaluation", #[own `underlying, `MvPolynomial.eval_prod,
        `Finset.prod_ne_zero_iff]),
      (lists, "list grid and proper coloring", #[cn, own `orientation_coefficient, own `exponentVector_degree,
        own `orientation_degree_le, own `eval_ne_zero_iff]),
      (paper, "prescribed integer lists", #[own `list_coloring, own `evenCount, own `oddCount])] do
    let (_, state) := ((CollectAxioms.collect root).run env).run {}
    for dep in state.visited.toList do
      if (`MathPapers).isPrefixOf dep && !(`MathPapers.Combinatorics.AlonTarsi).isPrefixOf dep then
        throwError "Unexpected local result in Alon 7.2: {dep}"
      let modName := (env.getModuleIdxFor? dep).map fun i => env.header.moduleNames[i.toNat]!.toString
      if (`SimpleGraph).isPrefixOf dep || modName.any (fun m =>
          m.startsWith "Mathlib.Combinatorics." && m != "Mathlib.Combinatorics.Nullstellensatz") then
        unless graphDefs.contains dep do
          throwError "External combinatorial result outside the graph interface in Alon 7.2: {dep}"
      unless (`MathPapers).isPrefixOf dep do
        let name := dep.toString.toLower.replace "_" ""
        if #["alontarsi", "choosable", "listcoloring", "listcolouring"].any (fun s => (name.splitOn s).length > 1) then
          throwError "External list-coloring dependency in Alon 7.2: {dep}"
    for helper in helpers do
      unless state.visited.contains helper do
        throwError "Alon 7.2 omits {reason}: {helper}"
    if root != lists && root != paper && state.visited.contains cn then
      throwError "Elementary step of Alon 7.2 unexpectedly uses the Nullstellensatz: {root}"
    logInfo m!"ALON_DEPENDENCY_OK {root}: {state.visited.toList.length} declarations; {reason} checked."
