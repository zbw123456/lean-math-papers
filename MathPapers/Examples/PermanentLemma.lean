import MathPapers.Combinatorics.PermanentApplications

open MathPapers.Combinatorics.AlonPermanent
open MathPapers.Combinatorics.AlonPermanentApplications

namespace MathPapers.Examples.AlonPermanent

/-- The zero-dimensional matrix has empty product 1 and its list grid contains the empty vector. -/
theorem empty_matrix [Field F] (A : Matrix (Fin 0) (Fin 0) F) (b : Fin 0 → F) (S : Fin 0 → Finset F) :
    A.permanent = 1 ∧ ∃ x : Fin 0 → F, (∀ i, x i ∈ S i) ∧ ∀ i, (∑ j, A i j * x j) ≠ b i := by
  refine ⟨Matrix.permanent_isEmpty, lemma_8_1 A ?_ b S (fun i => i.elim0)⟩
  rw [Matrix.permanent_isEmpty]
  exact one_ne_zero

/-- The two identical rows cannot avoid both residues in characteristic two. -/
theorem binary_ones_obstruction :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ _ => 1
    A.permanent = 0 ∧ ¬ ∃ x : Fin 2 → ZMod 2, ∀ i, (∑ j, A i j * x j) ≠ (i.val : ZMod 2) := by
  dsimp
  constructor
  · simp [Matrix.permanent, Fintype.card_perm, Nat.factorial_succ]
    decide
  · rintro ⟨x, hx⟩
    let s := ∑ i, x i
    have h0 : s ≠ 0 := by simpa [s] using hx 0
    have h1 : s ≠ 1 := by simpa [s] using hx 1
    exact (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) s |>.elim h0 h1

/-- In dimension one with p=3 both labels may carry the same vector; their pair represents 2. -/
theorem repeated_vectors_basis (b : Fin 1 → ZMod 3) :
    ∃ S : Finset ((ZMod 3)ˣ × Fin 1), ∑ _j ∈ S, (fun _ : Fin 1 => (1 : ZMod 3)) = b := by
  apply lemma_8_3 (fun _ _ => 1) _ b
  simp [repeatedMatrix, Matrix.permanent, Fintype.card_perm, block_index_card, Nat.factorial_succ]
  decide

/-- A vertex without any outgoing edge has neighbor sum zero for every assignment. -/
theorem empty_digraph_obstruction :
    ¬ ∃ c : Fin 1 → ℝ, ∀ _u : Fin 1, (∑ v ∈ Finset.univ.filter (fun _ : Fin 1 => False), c v) ≠ 0 := by
  rintro ⟨c, h⟩
  simpa using h 0

end MathPapers.Examples.AlonPermanent
