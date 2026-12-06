import FourColor.Complete
import MathPapers.Integrations.FourColor.Translate
import MathPapers.Integrations.FourColor.Assemble

/-! Alon (1999), Corollary 7.5, in the toolchain of the pinned four-colour proof. -/

namespace MathPapers.Integrations.FourColor

open MathPapers.Combinatorics.PlaneFourColorBridge

/-- Close every input to the finite hypermap theorem with upstream kernel proofs. -/
theorem fromUpstream : FiniteHypermapFourColor :=
  translate fun U hs => finite_of_checks FourColor.reducibility
    FourColor.exclude5 FourColor.exclude6 FourColor.exclude7 FourColor.exclude8
    FourColor.exclude9 FourColor.exclude10 FourColor.exclude11 U hs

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
