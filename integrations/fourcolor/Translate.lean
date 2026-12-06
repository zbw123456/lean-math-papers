import FourColor.Coloring
import MathPapers.Combinatorics.PlaneFourColorBridge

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

/-- Translate finite hypermap colourings to the labels and permutations of the Alon reduction. -/
theorem translate (h : ∀ {D : Type} [Finite D] (U : FourColor.Hypermap D),
    U.PlanarBridgeless → U.FourColorable) : FiniteHypermapFourColor := by
  intro D _ H hgen hbridge
  let U : FourColor.Hypermap D := ⟨H.edge, H.node, H.face, H.relation⟩
  have hs : U.PlanarBridgeless := ⟨hgen, hbridge⟩
  obtain ⟨c,hc⟩ := h U hs
  exact ⟨numbered ∘ c, fun d h => hc.edge d (numbered_injective h), fun d => congrArg numbered (hc.face d)⟩

end MathPapers.Integrations.FourColor
