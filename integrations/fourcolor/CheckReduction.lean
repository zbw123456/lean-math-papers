import MathPapers.Combinatorics.PlaneFourColorBridge
import Lean.Util.FoldConsts

/-! Check the graph and polynomial proof route in the same kernel used for the joint build. -/
open Lean in
run_cmd do
  let env ← getEnv
  let localName := fun n : Name => `MathPapers.Combinatorics ++ n
  let routes : List (Name × List Name) := [
    (`PlaneFourColorBridge.corollary_7_5_from_universal_4ct,
      [`PlaneFourColorBridge.no_primal_bridge_of_vertex_deletion,
       `PlaneFourColorBridge.distinct_faces_of_no_primal_bridge,
       `PlaneFourColorBridge.corollary_7_5_of_hypermap_four_color]),
    (`PlaneFourColorBridge.corollary_7_5_of_hypermap_four_color,
      [`PlaneFourColorBridge.noBridge_of_distinct_faces, `PlaneFourColorBridge.tait_of_dart_coloring,
       `PlanarColorSigns.corollary_7_5_of_plane_tait]),
    (`PlanarColorSigns.corollary_7_5_of_plane_tait,
      [`PlanarColorSigns.planar_equal_sign, `CubicEdgeColoring.corollary_7_5_of_tait_sign]),
    (`PlanarColorSigns.planar_equal_sign, [`PlanarColorSigns.planar_evaluation]),
    (`CubicEdgeColoring.corollary_7_5_of_tait_sign,
      [`CubicEdgeColoring.signed_grid_coefficient, `AlonTarsi.orientation_coefficient,
       `CycleTriangleColoring.three_minima_of_parity]),
    (`CycleTriangleColoring.three_minima_of_parity, [`AlonTarsi.list_coloring])]
  let roots := routes.map fun (name, deps) => (localName name, deps.map localName)
  for (root, deps) in roots ++ [(localName `AlonTarsi.list_coloring,
      [`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero])] do
    let some (.thmInfo info) := env.find? root | throwError "Missing theorem body: {root}"
    let used := info.value.getUsedConstants
    for dep in deps do
      unless used.contains dep do throwError "Missing proof dependency: {root} -> {dep}"
      logInfo m!"{root} -> {dep}"
