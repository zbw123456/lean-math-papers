import MathPapers.Combinatorics.CGMNDensityColoring

/-! Boundary instances for short cells and row order. -/
namespace MathPapers.Combinatorics.CGMNDensityExamples
open Finset CGMNShortDensity CGMNColumnSelection CGMNDensityBoundary

def narrow : Fin 2 → Finset (Fin 4) := fun i => if i=0 then {0} else univ

example : shortCount narrow=3 := by decide
example : ¬ (∀ k : Fin 2,k.val+1≤(eligible narrow k).card) := by decide
example : hasProfile narrow := ⟨_,CGMNDensityProfile.total_checks narrow (by decide) (by decide)⟩
example : ¬hasProfile (full_row (t:=4) (0 : Fin 2)) := full_row_fails _
example : hasProfile (fun _ : Fin 0 => (∅ : Finset (Fin 4))) := ⟨Equiv.refl _,fun k => Fin.elim0 k⟩

end MathPapers.Combinatorics.CGMNDensityExamples
