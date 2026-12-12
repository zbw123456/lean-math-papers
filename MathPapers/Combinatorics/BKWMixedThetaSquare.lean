import MathPapers.Combinatorics.BKWMixedThetaDiagonal

namespace MathPapers.Combinatorics.BKWMixedThetaSquare
open Finset

open BKWMixedThetaPath

variable {A B C D U V : Finset ℕ}

theorem pairs (l : 2 ≤ A.card) (r : 2 ≤ B.card) (c : 2 ≤ C.card) (d : 2 ≤ D.card)
    (S : Finset ℕ) :
    ∃ a ∈ A, ∃ b ∈ B, ¬ C ⊆ {a,b} ∧ ¬ D ⊆ {a,b} ∧ (a = b ∨ S ≠ {a,b}) := by
  by_cases ov : ∃ t ∈ A, t ∈ B
  · obtain ⟨t,p,q⟩ := ov
    refine ⟨t,p,t,q,?_,?_,.inl rfl⟩
    · intro h
      have := card_le_card h
      simp at this
      omega
    intro h
    have := card_le_card h
    simp at this
    omega
  let f (z : ℕ × ℕ) : Finset ℕ := {z.1,z.2}
  have inj : Set.InjOn f ↑(A ×ˢ B : Finset (ℕ × ℕ)) := by
    intro z hz w hw eq
    obtain ⟨p,q⟩ := mem_product.mp hz
    obtain ⟨r,s⟩ := mem_product.mp hw
    have a : z.1 ∈ f w := eq ▸ (by simp [f] : z.1 ∈ f z)
    have b : z.2 ∈ f w := eq ▸ (by simp [f] : z.2 ∈ f z)
    simp [f] at a b
    exact Prod.ext (a.resolve_right (fun k => ov ⟨_,p,k.symm ▸ s⟩))
      (b.resolve_left (fun k => ov ⟨_,r,k ▸ q⟩))
  have size : 4 ≤ ((A ×ˢ B).image f).card := by
    rw [card_image_of_injOn inj,card_product]
    exact Nat.mul_le_mul l r
  have sm : ({C,D,S} : Finset (Finset ℕ)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  obtain ⟨t,p,q⟩ := exists_mem_not_mem_of_card_lt_card (lt_of_le_of_lt sm size)
  obtain ⟨z,h,rfl⟩ := mem_image.mp p
  obtain ⟨a,b⟩ := mem_product.mp h
  simp only [mem_insert,mem_singleton,not_or] at q
  have small : (f z).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact ⟨_,a,_,b,fun h => q.1 (eq_of_subset_of_card_le h (small.trans c)).symm,
    fun h => q.2.1 (eq_of_subset_of_card_le h (small.trans d)).symm,.inr (Ne.symm q.2.2)⟩

theorem spare (u : 3 ≤ U.card) (i j : ℕ) : ∃ t ∈ U, t ≠ i ∧ t ≠ j := by
  obtain ⟨a,p,q⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({i,j} : Finset ℕ).card < U.card from lt_of_le_of_lt (card_insert_le _ _) (by simpa using u))
  exact ⟨a,p,by simpa using q⟩

theorem trapped {i j t : ℕ} (u : 3 ≤ U.card)
    (fix : ∀ a ∈ U, a ≠ i → a ≠ j → a = t) : U = {t,i,j} := by
  apply eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert,mem_singleton]
    by_cases h : a = i
    · exact .inr (.inl h)
    by_cases g : a = j
    · exact .inr (.inr g)
    exact .inl (fix _ ha h g)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _ |>.trans u)

end MathPapers.Combinatorics.BKWMixedThetaSquare
