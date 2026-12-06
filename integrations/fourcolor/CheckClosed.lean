import integrations.fourcolor.FromUpstream
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open MathPapers.Combinatorics MathPapers.Combinatorics.PlaneFourColorBridge

-- The client supplies only the embedded cubic graph and its graph hypotheses.
example {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {star : V → Fin 3 → E} (M : PlanarColorSigns.TreeCotree star F)
    (hinj : ∀ v, Function.Injective (star v)) (hsphere : dartGenus (asDartMap M) = 0)
    (hconn : ∀ v, ((primalGraph M hinj).induce {w | w ≠ v}).Connected) :
    let G := AlonTarsi.underlying (CubicEdgeColoring.lineOrientation star hinj)
    IsLeast {k | CycleTriangleColoring.WithPalette G k} 3 ∧
      IsLeast {k | CycleTriangleColoring.FromLists G k} 3 := by
  fail_if_success exact corollary_7_5_from_universal_4ct M hinj hsphere hconn
  exact MathPapers.Integrations.FourColor.corollary_7_5 M hinj hsphere hconn

open Lean in
run_cmd do
  let env ← getEnv
  let endpoint := `MathPapers.Integrations.FourColor.corollary_7_5
  let closed := `MathPapers.Integrations.FourColor.fromUpstream
  let localReduction := `MathPapers.Combinatorics.PlaneFourColorBridge.corollary_7_5_from_universal_4ct
  let required : List (Name × List Name) := [
    (endpoint, [closed, localReduction]),
    (localReduction, [`MathPapers.Combinatorics.PlaneFourColorBridge.no_primal_bridge_of_vertex_deletion,
      `MathPapers.Combinatorics.PlaneFourColorBridge.distinct_faces_of_no_primal_bridge,
      `MathPapers.Combinatorics.PlaneFourColorBridge.corollary_7_5_of_hypermap_four_color]),
    (closed, [`FourColor.Hypermap.fourColorable_of_no_minimalCounterExample,
      `FourColor.Hypermap.not_minimalCounterExample, `FourColor.redpartSound_theRedpart,
      `FourColor.reducibility, `FourColor.exclude5, `FourColor.exclude6, `FourColor.exclude7,
      `FourColor.exclude8, `FourColor.exclude9, `FourColor.exclude10, `FourColor.exclude11]),
    (`FourColor.reducibility, [`FourColor.reducible_all, `FourColor.theConfigs_length])]
  for (root, deps) in required do
    let some (.thmInfo info) := env.find? root | throwError "Missing theorem body: {root}"
    let used := info.value.getUsedConstants
    for dep in deps do
      unless used.contains dep do throwError "Missing proof dependency: {root} -> {dep}"
      logInfo m!"{root} -> {dep}"
  let axioms ← Lean.Elab.Command.liftCoreM <| collectAxioms endpoint
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom: {ax}"
  logInfo m!"{endpoint} depends on {axioms}"
