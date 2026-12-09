import MathPapers.Integrations.FourColor
import MathPapers.Examples.PlaneFourColorDomain
import MathPapers.Examples.PlaneEdgeSearch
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

-- The geometric hypotheses are realised by the tetrahedron. This application uses
-- genus and vertex deletion, without supplying a Tait colouring or a face colouring.
open MathPapers.Examples.PlanarColorSigns MathPapers.Examples.PlaneFourColorDomain in
example : let G := AlonTarsi.underlying (CubicEdgeColoring.lineOrientation tetraStar tetraStar_injective)
    IsLeast {k | CycleTriangleColoring.WithPalette G k} 3 ∧
      IsLeast {k | CycleTriangleColoring.FromLists G k} 3 :=
  MathPapers.Integrations.FourColor.corollary_7_5 tetraMap tetraStar_injective tetra_spherical tetra_vertex_deletion

-- A client can execute the same search with arbitrary decidable colour labels.
open MathPapers.Examples.PlanarColorSigns MathPapers.Examples.PlaneFourColorDomain in
example {C : Type*} [DecidableEq C] (L : Fin 6 → List C)
    (hL : ∀ e, (L e).toFinset.card = 3) :
    ∃ c, AlonGraphSearch.findPlaneEdges tetraStar tetraStar_injective L = some c ∧
      (∀ e, c e ∈ L e) ∧ ∀ e f, (AlonTarsi.underlying
        (CubicEdgeColoring.lineOrientation tetraStar tetraStar_injective)).Adj e f → c e ≠ c f :=
  MathPapers.Integrations.FourColor.find_plane_edge_coloring tetraMap tetraStar_injective
    tetra_spherical tetra_vertex_deletion L hL

example : FourColor.ReducibleInRange 0 633 FourColor.theConfigs := FourColor.reducible_all

open Lean in
run_cmd do
  let env ← getEnv
  let endpoint := `MathPapers.Integrations.FourColor.corollary_7_5
  let search := `MathPapers.Integrations.FourColor.find_plane_edge_coloring
  let closed := `MathPapers.Integrations.FourColor.fromUpstream
  let localReduction := `MathPapers.Combinatorics.PlaneFourColorBridge.corollary_7_5_from_universal_4ct
  let required : List (Name × List Name) := [
    (endpoint, [closed, localReduction]),
    (search, [endpoint, `MathPapers.Combinatorics.AlonGraphSearch.findPlaneEdges_correct]),
    (`MathPapers.Combinatorics.AlonGraphSearch.findPlaneEdges_correct,
      [`MathPapers.Combinatorics.AlonGraphSearch.findColor_correct]),
    (`MathPapers.Combinatorics.AlonGraphSearch.findColor_correct,
      [`MathPapers.Combinatorics.AlonCycleTriangle.arbitrary_lists,
       `MathPapers.Combinatorics.AlonSearch.findWitness_sound, `MathPapers.Combinatorics.AlonSearch.findWitness_complete]),
    (closed, [`MathPapers.Integrations.FourColor.translate, `MathPapers.Integrations.FourColor.finite_of_checks,
      `FourColor.reducibility, `FourColor.exclude5, `FourColor.exclude6, `FourColor.exclude7,
      `FourColor.exclude8, `FourColor.exclude9, `FourColor.exclude10, `FourColor.exclude11]),
    (`MathPapers.Integrations.FourColor.finite_of_checks, [`FourColor.Hypermap.fourColorable_of_no_minimalCounterExample,
      `FourColor.Hypermap.not_minimalCounterExample, `FourColor.redpartSound_theRedpart]),
    (`FourColor.reducibility, [`FourColor.reducible_all, `FourColor.theConfigs_length])]
  for (root, deps) in required do
    let some (.thmInfo info) := env.find? root | throwError "Missing theorem body: {root}"
    let used := info.value.getUsedConstants
    for dep in deps do
      unless used.contains dep do throwError "Missing proof dependency: {root} -> {dep}"
      logInfo m!"{root} -> {dep}"
  let some (.thmInfo allConfigs) := env.find? `FourColor.reducible_all
    | throwError "Missing reducibility range proof"
  let blocks := allConfigs.value.getUsedConstants
  for b in [:16] do
    let block := Name.str `FourColor ("reducible_block_" ++ toString b)
    unless blocks.contains block do throwError "Missing reducibility block: {block}"
    let some (.thmInfo proof) := env.find? block | throwError "Missing proof body: {block}"
    let used := proof.value.getUsedConstants
    for i in [40 * b : min (40 * (b + 1)) 633] do
      let suffix := (if i < 10 then "00" else if i < 100 then "0" else "") ++ toString i
      let names := ["Cfg", "Hyb"].map fun tag =>
        Name.str (Name.str `FourColor.Bulk (tag ++ suffix)) "reducible"
      unless (names.filter used.contains).length == 1 do
        throwError "Expected one checked configuration proof for {i} in {block}"
  logInfo "ALON75_CONFIGURATIONS 633"
  for (root, marker) in [(endpoint, "ALON75_AXIOM"), (search, "ALON10_AXIOM")] do
    let axioms ← Lean.Elab.Command.liftCoreM <| collectAxioms root
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
      logInfo m!"{marker} {ax}"
    logInfo m!"{root} depends on {axioms}"
