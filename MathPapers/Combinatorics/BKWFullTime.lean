import MathPapers.Combinatorics.BKWQueryBudget
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Composition with the finite-alphabet decision-machine polynomial.
Only the number of input rows and vertices enter the final polynomial. -/
namespace MathPapers.Combinatorics.BKWFullTime
open BKWMatchingInterface BKWFullAlgorithm BKWQueryProgram BKWQueryBudget BKWTreeClock
open BKWCoreClock BKWPieceClock BKWSixClock BKWVertexClock BKWCut
open Polynomial
variable {n m : ℕ}

theorem delta_le_edges (G : Multi n m) : BKWShannon.maxDegree G ≤ m := by
  apply Finset.sup_le
  intro x _
  exact (star G x).card_le_univ.trans_eq (Fintype.card_fin m)

def rectangle (n m : ℕ) := width (2*(n+m))

theorem input_fits (G : Multi n m) : width (n+m+BKWShannon.maxDegree G) ≤ rectangle n m :=
  width_mono (by have := delta_le_edges G; omega)

noncomputable def localPolynomial (p : Polynomial ℕ) : Polynomial ℕ :=
  let q := 16*(32*(2*X+1)^3+1)^2
  let t := p.comp (16*(2*q+2)^2)
  let a := 100000*(q+1)^8
  let fc := 20*a+2*((q+1)*(3*a+2+1))+20
  let tc := (q+1)*(4*a+t+10)
  let core := 10^24*(q+2)^27+tc+100*a+fc+100
  let cut := 10*(q+1)^2*(3*a+12)
  let glue := 10*((q+1)^4+1)*(3*a+12)+4*a+5
  (2*(X+1))*(cut+core+glue+4*a+10)

theorem polynomial_eval (p : Polynomial ℕ) (x : ℕ) :
    (localPolynomial p).eval x = 2*(x+1)*localCap (width (2*x)) (p.eval (16*(2*width (2*x)+2)^2)) := by
  simp [localPolynomial,localCap,coreCap,assembly,cutCap,joinCap,factorCap,growCap,iterCap,
    BKWQueryClock.ticks,phase,width,Polynomial.eval_comp]

noncomputable def execution (d : Decision) (p : Polynomial ℕ) (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :=
  let q := rectangle n m
  BKWTreeClock.runM d _ two q (p.eval (16*(2*q+2)^2)) (n+1) G (input_fits G)

theorem execution_value (d : Decision) (p : Polynomial ℕ) (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :
    (execution d p G two).value = eval d (tree _ two (n+1) G) :=
  (execution d p G two).agrees.trans (eval_tree d _ two _ G).symm

theorem time_bound (d : Decision) (p : Polynomial ℕ) (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :
    (execution d p G two).clock () ≤ (localPolynomial p).eval (n+m) := by
  rw [polynomial_eval]
  apply (execution d p G two).bounded.trans
  apply Nat.mul_le_mul_right
  unfold mass
  split <;> omega

theorem end_to_end (d : Decision) (ok : correct d) (p : Polynomial ℕ) (G : Multi n m)
    (two : 2 ≤ BKWShannon.maxDegree G) :
    (∃ w, (execution d p G two).value = some w ∧ BKWSixRemainder.ordinary G w) ∧
      fits (rectangle n m) (tree _ two (n+1) G) ∧
      (execution d p G two).clock () ≤ (localPolynomial p).eval (n+m) := by
  exact ⟨by rw [execution_value]; exact program_correct d ok G two,
    fits_tree _ two _ G (input_fits G),time_bound d p G two⟩

end MathPapers.Combinatorics.BKWFullTime
