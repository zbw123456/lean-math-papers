import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Finite.Basic
import MathPapers.Combinatorics.PermanentLemma
import MathPapers.Combinatorics.DistinctSums
import Mathlib.Data.Fintype.Perm

/-! # Prime Erdős–Ginzburg–Ziv via Alon's permanent lemma (Proposition 8.2) -/

open Finset

namespace MathPapers.Combinatorics.AlonZeroSum

/-- An equal pair q places apart in the sorted sequence supplies q+1 equal terms. -/
theorem constant_block {q n : ℕ} (hn : n = 2*q+1) (a : Fin n → ZMod (q+1))
    (ha : Monotone (fun j => (a j).val)) (i : Fin q)
    (he : a ⟨i.val, by omega⟩ = a ⟨i.val+q, by omega⟩) :
    ∃ S : Finset (Fin n), S.card = q+1 ∧ ∑ j ∈ S, a j = 0 := by
  let f (k : Fin (q+1)) : Fin n := ⟨i.val+k.val, by omega⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp [f] at this
    omega
  have hconst (k : Fin (q+1)) : a (f k) = a ⟨i.val, by omega⟩ := by
    apply ZMod.val_injective
    apply le_antisymm
    · rw [he]
      apply ha
      change i.val+k.val ≤ i.val+q
      omega
    · apply ha
      change i.val ≤ i.val+k.val
      omega
  refine ⟨univ.image f, by simp [card_image_of_injective _ hf], ?_⟩
  rw [sum_image (fun x _ y _ h => hf h)]
  simp [hconst, nsmul_eq_mul]

/-- Select one occurrence from each of q disjoint pairs and append the last index. -/
theorem pair_selection {q n : ℕ} (hn : n = 2*q+1) (a : Fin n → ZMod (q+1))
    (x : Fin q → ZMod (q+1))
    (hx : ∀ i, x i ∈ ({a ⟨i.val, by omega⟩, a ⟨i.val+q, by omega⟩} : Finset _))
    (hs : ∑ i, x i = -a ⟨2*q, by omega⟩) :
    ∃ S : Finset (Fin n), S.card = q+1 ∧ ∑ j ∈ S, a j = 0 := by
  let f (i : Fin q) : Fin n := if x i = a ⟨i.val, by omega⟩ then ⟨i.val, by omega⟩
    else ⟨i.val+q, by omega⟩
  have hfval (i : Fin q) : (f i).val = i.val ∨ (f i).val = i.val+q := by
    unfold f
    split <;> simp
  have hf : Function.Injective f := by
    intro i j h
    have hv := congrArg Fin.val h
    apply Fin.ext
    rcases hfval i with hi | hi <;> rcases hfval j with hj | hj <;> omega
  have hax (i : Fin q) : a (f i) = x i := by
    unfold f
    split <;> rename_i hside
    · exact hside.symm
    · have h := hx i
      simp_all
  let last : Fin n := ⟨2*q, by omega⟩
  have hlast : last ∉ univ.image f := by
    rintro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have hv := congrArg Fin.val hi
    change (f i).val = 2*q at hv
    rcases hfval i with h | h <;> omega
  refine ⟨insert last (univ.image f), by simp [hlast, card_image_of_injective _ hf], ?_⟩
  rw [sum_insert hlast, sum_image (fun i _ j _ h => hf h)]
  simp [hax, hs, last]

/-- Apply the two-point grid conclusion to the disjoint pairs of the sorted sequence. -/
theorem sorted_zero_sum {q n : ℕ} (hn : n = 2*q+1) (a : Fin n → ZMod (q+1))
    (ha : Monotone (fun j => (a j).val))
    (chooseSum : ∀ (L : Fin q → Finset (ZMod (q+1))), (∀ i, (L i).card = 2) →
      ∀ t : ZMod (q+1), ∃ x : Fin q → ZMod (q+1), (∀ i, x i ∈ L i) ∧ ∑ i, x i = t) :
    ∃ S : Finset (Fin n), S.card = q+1 ∧ ∑ j ∈ S, a j = 0 := by
  by_cases he : ∃ i : Fin q, a ⟨i.val, by omega⟩ = a ⟨i.val+q, by omega⟩
  · obtain ⟨i, hi⟩ := he
    exact constant_block hn a ha i hi
  · push_neg at he
    let L (i : Fin q) : Finset (ZMod (q+1)) := {a ⟨i.val, by omega⟩, a ⟨i.val+q, by omega⟩}
    have hL (i : Fin q) : (L i).card = 2 := by simp [L, he i]
    obtain ⟨x, hx, hs⟩ := chooseSum L hL (-a ⟨2*q, by omega⟩)
    exact pair_selection hn a x hx hs

/-- The all-ones matrix forbids every residue except the desired sum. -/
theorem prescribed_sum {q : ℕ} [Fact (q+1).Prime]
    (L : Fin q → Finset (ZMod (q+1))) (hL : ∀ i, (L i).card = 2) (t : ZMod (q+1)) :
    ∃ x : Fin q → ZMod (q+1), (∀ i, x i ∈ L i) ∧ ∑ i, x i = t := by
  classical
  let A : Matrix (Fin q) (Fin q) (ZMod (q+1)) := fun _ _ => 1
  have hA : A.permanent ≠ 0 := by
    simp only [Matrix.permanent, A, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_one]
    exact MathPapers.Combinatorics.AlonDistinct.factorial_cast_ne_zero Fact.out (Nat.lt_succ_self q)
  let B := (univ : Finset (ZMod (q+1))).erase t
  have hB : B.card = q := by simp [B, Finset.card_erase_of_mem, ZMod.card]
  let e := (Finset.equivFinOfCardEq hB).symm
  obtain ⟨x, hx, havoid⟩ := MathPapers.Combinatorics.AlonPermanent.lemma_8_1 A hA
    (fun i => (e i).val) L hL
  refine ⟨x, hx, ?_⟩
  by_contra hn
  have hmem : ∑ i, x i ∈ B := by simpa [B] using hn
  obtain ⟨j, hj⟩ := e.surjective ⟨_, hmem⟩
  apply havoid j
  simpa [A] using (congrArg Subtype.val hj).symm

/-- Alon (1999), Proposition 8.2. A subsequence is a subset of positions, with repeated
values at distinct positions retained. -/
theorem proposition_8_2 {p : ℕ} [hp : Fact p.Prime] (a : Fin (2*p-1) → ZMod p) :
    ∃ S : Finset (Fin (2*p-1)), S.card = p ∧ ∑ j ∈ S, a j = 0 := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  let e := Tuple.sort (fun i => (a i).val)
  have ha : Monotone (fun j => (a (e j)).val) := Tuple.monotone_sort (fun i => (a i).val)
  obtain ⟨S, hS, hs⟩ := sorted_zero_sum (q := q) (n := 2*(q+1)-1) (by omega)
    (fun i => a (e i)) ha prescribed_sum
  exact ⟨S.map e.toEmbedding, by simpa using hS, by simpa using hs⟩

end MathPapers.Combinatorics.AlonZeroSum
