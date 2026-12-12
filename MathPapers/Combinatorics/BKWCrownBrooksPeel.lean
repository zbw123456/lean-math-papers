import MathPapers.Combinatorics.BKWCrownBrooksCut

/-! A colour at one item missing from a neighbour's list gives strict room
at that neighbour after precolouring. Every residual set can then peel. -/
namespace MathPapers.Combinatorics.BKWCrownBrooksPeel
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWCrownBrooksCut
variable {n m : ℕ}

def trim (G : Multi n m) (L : Item n m → List ℕ) (z : Item n m) (c : ℕ) (a : Item n m) :=
  if conflict G a z then (L a).filter (fun t => decide (t ≠ c)) else L a

theorem mem_trim (G : Multi n m) (L : Item n m → List ℕ) (z : Item n m) (c : ℕ) (a t) :
    t ∈ trim G L z c a ↔ t ∈ L a ∧ (conflict G a z → t ≠ c) := by
  by_cases h : conflict G a z <;> simp [trim,h]

theorem budget (G : Multi n m) (L : Item n m → List ℕ) (z : Item n m) (c : ℕ) (a) :
    (L a).toFinset.card ≤ (trim G L z c a).toFinset.card +
      (if conflict G a z then 1 else 0) := by
  by_cases h : conflict G a z
  · have sub : (L a).toFinset ⊆ insert c (trim G L z c a).toFinset := by
      intro t ht
      by_cases eq : t=c
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (List.mem_toFinset.mpr ((mem_trim ..).mpr ⟨List.mem_toFinset.mp ht,fun _ => eq⟩))
    rw [if_pos h]
    exact (card_le_card sub).trans (card_insert_le ..)
  · simp [trim,h]

theorem room (G : Multi n m) (L : Item n m → List ℕ) (z : Item n m) (c : ℕ)
    (bound : ∀ a, (neighbors G univ a).card ≤ (L a).toFinset.card) (a) :
    (neighbors G (univ.erase z) a).card ≤ (trim G L z c a).toFinset.card := by
  have eq : neighbors G (univ.erase z) a = (neighbors G univ a).erase z := by
    ext t; simp [neighbors,and_assoc]
  rw [eq]
  have b := budget G L z c a
  have le := bound a
  by_cases h : conflict G a z
  · rw [if_pos h] at b
    have := card_erase_add_one (show z ∈ neighbors G univ a from mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  · rw [if_neg h] at b
    exact (card_le_card (erase_subset ..)).trans (le.trans (by simpa using b))

theorem peel (G : Multi n m) (con : connected G univ) (L : Item n m → List ℕ)
    (z y : Item n m) (c : ℕ) (rel : conflict G y z) (miss : c ∉ L y)
    (bound : ∀ a, (neighbors G univ a).card ≤ (L a).toFinset.card)
    (S : Active n m) (sub : S ⊆ univ.erase z) (ne : S.Nonempty) :
    ∃ a ∈ S, (neighbors G S a).card < (trim G L z c a).toFinset.card := by
  by_contra! no
  have full (a) (ha : a ∈ S) : neighbors G S a = neighbors G (univ.erase z) a :=
    eq_of_subset_of_card_le (filter_subset_filter _ sub) ((room G L z c bound a).trans (no a ha))
  have all := closed_all G con z S ne (by
    intro a ha b nz link
    have mem : b ∈ neighbors G (univ.erase z) a := mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,link⟩
    rw [←full a ha] at mem
    exact (mem_filter.mp mem).1)
  have hy : y ∈ S := all y (by rintro rfl; exact BKWSevenPaint.no_self G _ rel)
  have strict : neighbors G S y ⊂ neighbors G univ y := by
    refine ⟨filter_subset_filter _ (subset_univ _),fun h => ?_⟩
    have mem := h (show z ∈ neighbors G univ y from mem_filter.mpr ⟨mem_univ _,rel⟩)
    exact (mem_erase.mp (sub (mem_filter.mp mem).1)).1 rfl
  have same : (trim G L z c y).toFinset = (L y).toFinset := by
    ext t
    simp only [List.mem_toFinset,mem_trim]
    exact ⟨And.left,fun h => ⟨h,fun _ eq => miss (eq ▸ h)⟩⟩
  have cap := no y hy
  rw [same] at cap
  exact not_lt_of_ge ((bound y).trans cap) (card_lt_card strict)

end MathPapers.Combinatorics.BKWCrownBrooksPeel
