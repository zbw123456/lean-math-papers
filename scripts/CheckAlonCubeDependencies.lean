import MathPapers.Combinatorics.HypercubeCover
import Lean.Util.CollectAxioms

/-! Check the transitive proof terms for the lower bound and its attaining family. -/
open Lean in
run_cmd do
  let env ← getEnv
  let own := fun n : Name => `MathPapers.Combinatorics.AlonCube ++ n
  let graph := fun n : Name => `MathPapers.Combinatorics.AlonGraph ++ n
  let cn := `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
  let reduction := own `cover_at_origin
  let atZero := own `coverPolynomial_eval_zero
  let sign := own `normalized_indicator
  let coeff := own `coverPolynomial_coeff
  let grid := own `boolean_nonzero
  let vanish := own `coverPolynomial_vanishes
  let paper := own `theorem_6_3
  let faces := own `oppositeFaces_cover
  let minimum := own `least_cover_size
  let reusable := #[graph `edgeExponent, graph `edgeExponent_degree, graph `edgeExponent_univ_apply,
    graph `originProduct, graph `originProduct_coeff, graph `originProduct_degree_le]
  for (root, reason, helpers) in #[
      (reduction, "coordinate reflection of the cover", #[own `liesOn_pullback, own `flip_vertex,
        own `flip_zero, own `flip_involutive]),
      (atZero, "cancellation at the origin", #[own `factorProduct_at_origin, own `eval_affineFactor,
        graph `originProduct]),
      (sign, "sign in the printed factors", #[own `originScale, graph `originProduct, `Finset.prod_neg]),
      (coeff, "squarefree coefficient", #[own `factorProduct_degree_le, graph `originProduct_coeff,
        graph `edgeExponent_degree, `MvPolynomial.coeff_eq_zero_of_totalDegree_lt]),
      (grid, "Boolean Nullstellensatz", #[cn, own `coverPolynomial_coeff, own `originScale_ne_zero,
        graph `edgeExponent_univ_apply]),
      (vanish, "vanishing at every vertex", #[own `coverPolynomial_eval_zero, own `eval_affineFactor,
        `Finset.prod_eq_zero]),
      (paper, "punctured cube lower bound", #[own `cover_at_origin, own `origin_bound,
        own `boolean_nonzero, own `coverPolynomial_vanishes]),
      (faces, "opposite coordinate faces", #[own `oppositeFace, own `liesOn_oppositeFace]),
      (minimum, "attained minimum", #[own `oppositeFaces_cover, own `theorem_6_3])] do
    let (_, result) := ((CollectAxioms.collect root).run env).run {}
    for dep in result.visited.toList do
      if (`MathPapers).isPrefixOf dep then
        unless (`MathPapers.Combinatorics.AlonCube).isPrefixOf dep ||
            reusable.any (fun r => r.isPrefixOf dep) do
          throwError "Unexpected local result in Alon 6.3: {dep}"
      else
        let modName := (env.getModuleIdxFor? dep).map fun i => env.header.moduleNames[i.toNat]!.toString
        if modName.any (fun m => m.startsWith "Mathlib.Geometry." ||
            m.startsWith "Mathlib.LinearAlgebra.AffineSpace." ||
            (m.startsWith "Mathlib.Combinatorics." && m != "Mathlib.Combinatorics.Nullstellensatz")) then
          throwError "Unexpected geometry or combinatorics module in Alon 6.3: {dep} ({modName})"
        let name := dep.toString.toLower.replace "_" ""
        let has := fun (s : String) => (name.splitOn s).length > 1
        if has "alonfuredi" || (has "cover" && (has "hyperplane" || has "cube")) then
          throwError "External hyperplane covering dependency in Alon 6.3: {dep}"
    for helper in helpers do
      unless result.visited.contains helper do
        throwError "Alon 6.3 omits {reason}: {helper}"
    if !#[grid, paper, minimum].contains root && result.visited.contains cn then
      throwError "Elementary step of Alon 6.3 unexpectedly uses the Nullstellensatz: {root}"
    if root == faces && result.visited.contains (own `theorem_6_3) then
      throwError "Coordinate-face construction uses the lower bound"
    logInfo m!"ALON_DEPENDENCY_OK {root}: {result.visited.toList.length} declarations; {reason} checked."
