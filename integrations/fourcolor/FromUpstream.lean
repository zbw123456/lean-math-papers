import FourColor.Complete
import MathPapers.Combinatorics.PlaneFourColorBridge

/-! Optional cross-toolchain adapter for corun1024/4ct at
3db71e0a786a1f19be04c5266fe3d06fed216885. This module is outside the pinned
project build, as the two pinned Lean toolchains differ. -/

namespace MathPapers.Integrations.FourColor

open MathPapers.Combinatorics.PlaneFourColorBridge

def numbered : FourColor.Color → Fin 4
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2
  | .c3 => 3

theorem numbered_injective : Function.Injective numbered := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

/-- The upstream combinatorial theorem instantiated by the same eight verified inputs
that the upstream project supplies to its final (real plane) theorem. -/
theorem fromUpstream : FiniteHypermapFourColor := by
  intro D _ H hgen hbridge
  let U : FourColor.Hypermap D := ⟨H.edge, H.node, H.face, H.relation⟩
  have hs : U.PlanarBridgeless := ⟨hgen, hbridge⟩
  obtain ⟨c,hc⟩ := FourColor.Hypermap.fourColorable_of_no_minimalCounterExample
    (fun T => FourColor.Hypermap.not_minimalCounterExample (G := T)
      (FourColor.redpartSound_theRedpart FourColor.reducibility)
      FourColor.exclude5 FourColor.exclude6 FourColor.exclude7 FourColor.exclude8
      FourColor.exclude9 FourColor.exclude10 FourColor.exclude11) U hs
  exact ⟨numbered ∘ c, fun d h => hc.edge d (numbered_injective h), fun d => congrArg numbered (hc.face d)⟩

/-- Alon 7.5, composed with the finite hypermap four-color proof in the upstream environment. -/
theorem corollary_7_5 {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {star : V → Fin 3 → E}
    (M : MathPapers.Combinatorics.PlanarColorSigns.TreeCotree star F)
    (hinj : ∀ v, Function.Injective (star v)) (hsphere : dartGenus (asDartMap M) = 0)
    (hconn : ∀ v, ((primalGraph M hinj).induce {w | w ≠ v}).Connected) :
    let G := MathPapers.Combinatorics.AlonTarsi.underlying
      (MathPapers.Combinatorics.CubicEdgeColoring.lineOrientation star hinj)
    IsLeast {k | MathPapers.Combinatorics.CycleTriangleColoring.WithPalette G k} 3 ∧
      IsLeast {k | MathPapers.Combinatorics.CycleTriangleColoring.FromLists G k} 3 :=
  corollary_7_5_from_universal_4ct M hinj hsphere hconn fromUpstream

end MathPapers.Integrations.FourColor
