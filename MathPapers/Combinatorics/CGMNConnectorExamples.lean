import MathPapers.Combinatorics.CGMNConnectorAlgorithm

/-! Distinguish zero, one and two losses using actual column lists. -/
namespace MathPapers.Combinatorics.CGMNConnectorExamples
open Finset CGMNConnectorLoss

def tight (i : Fin 2) (_ : Fin 3) : Finset ℕ := if i=0 then {0,1,2,3} else {1,2,3,4}
example : (hits tight 0 0).card=1 ∧ (hits tight 0 1).card=2 ∧ (hits tight 0 8).card=0 := by decide
example : CGMNConnectorMass.mass {0,1,8} (fun c => (hits tight 0 c).card)=3 := by decide
example : 2*4+(2*4)/2+1=13 := by decide

end MathPapers.Combinatorics.CGMNConnectorExamples
