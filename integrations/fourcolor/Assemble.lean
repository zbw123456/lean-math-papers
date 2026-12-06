import FourColor.Combinatorial
import FourColor.Unavoidability

namespace MathPapers.Integrations.FourColor

/-- Deduce the finite hypermap theorem from reducibility and the seven discharging results. -/
theorem finite_of_checks (hred : FourColor.Reducibility)
    (e5 : FourColor.ExcludedArity (FourColor.RedpartSound FourColor.theRedpart) 5)
    (e6 : FourColor.ExcludedArity (FourColor.RedpartSound FourColor.theRedpart) 6)
    (e7 : FourColor.ExcludedArity (FourColor.RedpartSound FourColor.theRedpart) 7)
    (e8 : FourColor.ExcludedArity (FourColor.RedpartSound FourColor.theRedpart) 8)
    (e9 : FourColor.ExcludedArity (FourColor.RedpartSound FourColor.theRedpart) 9)
    (e10 : FourColor.ExcludedArity (FourColor.RedpartSound FourColor.theRedpart) 10)
    (e11 : FourColor.ExcludedArity (FourColor.RedpartSound FourColor.theRedpart) 11)
    {D : Type} [Finite D] (U : FourColor.Hypermap D)
    (hs : U.PlanarBridgeless) : U.FourColorable :=
  FourColor.Hypermap.fourColorable_of_no_minimalCounterExample
    (fun T => FourColor.Hypermap.not_minimalCounterExample (G := T)
      (FourColor.redpartSound_theRedpart hred)
      e5 e6 e7 e8
      e9 e10 e11) U hs

end MathPapers.Integrations.FourColor
