import MathPapers.Combinatorics.BKWFiveFolded

/-! Of the 32 binary choices in a product of five cyclic translates,
two are constant and the other 30 form six orbits of size five. -/
namespace MathPapers.Combinatorics.BKWFiveOrbit

open Finset
open scoped BigOperators

abbrev I := Fin 5
abbrev Word := I → Bool

def move (k : I) (b : Word) (i : I) : Bool := b (i-k)

def reps : Fin 6 → Finset I := ![{0},{0,1},{0,2},{0,1,2},{0,1,3},{0,1,2,3}]

def word (j : Fin 6) (i : I) : Bool := decide (i ∈ reps j)

def index : Bool ⊕ Fin 6 × I → Word
  | .inl b => fun _ => b
  | .inr (j,k) => move k (word j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem index_bijective : Function.Bijective index := by decide

theorem sum_cyclic (H : Word → ZMod 5) (stable : ∀ k b, H (move k b) = H b) :
    (∑ b, H b) = H (fun _ => false) + H (fun _ => true) := by
  let f := Equiv.ofBijective index index_bijective
  rw [←Equiv.sum_comp f H,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [f,index,stable,add_comm,show (5 : ZMod 5) = 0 by decide]

end MathPapers.Combinatorics.BKWFiveOrbit
