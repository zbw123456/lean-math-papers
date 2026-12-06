import MathPapers.Combinatorics.PermanentApplications
import MathPapers.Combinatorics.AlonConjectures
import MathPapers.Combinatorics.NullstellensatzFoundations
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Consequences of Alon's permanent lemma in Section 8

Subsets below select labeled column occurrences. Repeated vectors from different
bases may consequently both occur in a sum, as in the paper's sequence convention.
-/

open MathPapers.Combinatorics.AlonPermanent MathPapers.Combinatorics.AlonPermanentApplications
open MathPapers.Combinatorics.AlonQuestions

namespace MathPapers.Combinatorics.AlonPermanentConsequences

variable {I F : Type*} [Fintype I] [DecidableEq I] [Field F]

/-- The Boolean specialization immediately after Lemma 8.1. -/
theorem boolean_column_avoidance (A : Matrix I I F) (hA : A.permanent ≠ 0) (b : I → F) :
    ∃ S : Finset I, ∀ i, (∑ j ∈ S, A i j) ≠ b i := by
  classical
  obtain ⟨x,hx,ha⟩ := lemma_8_1 A hA b (fun _ => ({0,1} : Finset F)) (fun _ => by simp)
  refine ⟨Finset.univ.filter (fun j => x j = 1), fun i => ?_⟩
  rw [← boolean_sum_as_subset (A i) x hx]
  exact ha i

theorem determinant_eq_permanent [CharP F 2] (A : Matrix I I F) : A.det = A.permanent := by
  rw [Matrix.det_apply, Matrix.permanent]
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [h, CharTwo.neg_eq]

/-- The characteristic-two case of Jaeger's assertion following Lemma 8.1.
Extended cardinality includes infinite fields. -/
theorem jaeger_char_two [CharP F 2] (hsize : 3 < (Set.univ : Set F).encard)
    (A : Matrix I I F) (ha : A.det ≠ 0) :
    ∃ x : I → F, (∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ 0 := by
  classical
  obtain ⟨T, _, hT⟩ := AlonFoundations.finite_selection (Set.univ : Set F) 3 hsize
  have hcard := Finset.pred_card_le_card_erase (a := (0 : F)) (s := T)
  obtain ⟨S, hs, hc⟩ := Finset.exists_subset_card_eq (show 2 ≤ (T.erase 0).card by omega)
  obtain ⟨x, hx, hAx⟩ := lemma_8_1 A ((determinant_eq_permanent A) ▸ ha) (fun _ => 0)
    (fun _ => S) (fun _ => hc)
  exact ⟨x, fun i => (Finset.mem_erase.mp (hs (hx i))).1, hAx⟩

/-- A single nonzero-permanent completion makes the concatenated columns an additive basis. -/
theorem additive_basis_of_completion {p n : ℕ} [Fact p.Prime]
    (A : Fin p → Matrix (Fin n) (Fin n) (ZMod p))
    (C : Matrix (Fin n) (Fin p × Fin n) (ZMod p))
    (hC : (augmentedMatrix A C).permanent ≠ 0) (b : Fin n → ZMod p) :
    ∃ S : Finset (Fin p × Fin n), ∑ j ∈ S, (fun i => A j.1 i j.2) = b := by
  obtain ⟨S,hS⟩ := boolean_column_avoidance (augmentedMatrix A C) hC
    (fun r => b r.2 + ((r.1.val + 1 : ℕ) : ZMod p))
  refine ⟨S,?_⟩
  funext i
  rw [Finset.sum_apply]
  by_contra hne
  let d : ZMod p := (∑ j ∈ S, A j.1 i j.2) - b i
  have hd : 0 < d.val := ZMod.val_pos.mpr (sub_ne_zero.mpr hne)
  have hlt := d.val_lt
  let r : Fin p := ⟨d.val-1, by omega⟩
  have hr : r.val + 1 = d.val := by dsimp [r]; omega
  apply hS (r,i)
  simp only [augmentedMatrix, hr, if_neg (Nat.ne_of_lt hlt), ZMod.natCast_zmod_val]
  exact (add_sub_cancel _ _).symm

/-- Under Conjecture 8.4 the indexed union of any p bases is an additive basis. -/
theorem conjecture_8_4_implies_additive_basis (h : conjecture_8_4)
    {p n : ℕ} [hp : Fact p.Prime]
    (B : Fin p → Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (b : Fin n → ZMod p) :
    ∃ S : Finset (Fin p × Fin n), ∑ j ∈ S, B j.1 j.2 = b := by
  let e := Pi.basisFun (ZMod p) (Fin n)
  let A (j : Fin p) := e.toMatrix (B j)
  have hinv (j : Fin p) : (A j).det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det (e.toMatrix_mul_toMatrix_flip (B j))
    rw [Matrix.det_mul, Matrix.det_one] at he
    change (A j).det * _ = 1 at he
    simp [hz] at he
  obtain ⟨C,hC⟩ := h p n hp A hinv
  obtain ⟨S,hS⟩ := additive_basis_of_completion A C hC b
  exact ⟨S,hS⟩

end MathPapers.Combinatorics.AlonPermanentConsequences
