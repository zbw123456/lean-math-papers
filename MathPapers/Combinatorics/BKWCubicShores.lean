import MathPapers.Combinatorics.BKWCubicResidual

/-! A shore handshake, including isolated vertices and parallel rows, and its three-by-four consequence. -/
namespace MathPapers.Combinatorics.BKWCubicShores
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
variable {n m : ℕ}

theorem shore_degree_sum (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) (b : Bool) :
    ∑ v ∈ shoreSet s b, (star G v).card = m := by
  simp only [BKWCut.star,card_filter]
  rw [sum_comm]
  have one (e : Fin m) : (∑ v ∈ shoreSet s b, if incident G v e then 1 else 0) = 1 := by
    rw [←card_filter]
    have sep := bp (G.first.get e) (mem_univ _) (G.second.get e) (mem_univ _) ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    by_cases h : s (G.first.get e) = b
    · have h' : s (G.second.get e) ≠ b := fun he => sep (h.trans he.symm)
      have eq : (shoreSet s b).filter (fun v => incident G v e) = {G.first.get e} := by
        ext v
        simp only [shoreSet,mem_filter,mem_univ,true_and,incident,mem_singleton]
        constructor
        · rintro ⟨mem,rfl|rfl⟩
          · rfl
          · contradiction
        · rintro rfl; exact ⟨h,Or.inl rfl⟩
      simp [eq]
    · have h' : s (G.second.get e) = b := by cases b <;> cases a : s (G.first.get e) <;> cases c : s (G.second.get e) <;> simp_all
      have eq : (shoreSet s b).filter (fun v => incident G v e) = {G.second.get e} := by
        ext v
        simp only [shoreSet,mem_filter,mem_univ,true_and,incident,mem_singleton]
        constructor
        · rintro ⟨mem,rfl|rfl⟩
          · contradiction
          · rfl
        · rintro rfl; exact ⟨h',Or.inr rfl⟩
      simp [eq]
  simp [one]

theorem degree_profile (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2 ≤ (star G x).card) (cap : ∀ x, (star G x).card ≤ 3)
    (l : (shoreSet s false).card = 3) (r : (shoreSet s true).card = 4) :
    ∃ p ∈ shoreSet s true, ∀ j ∈ shoreSet s true, j≠p → (star G j).card ≤ 2 := by
  have bound : m ≤ 9 := by
    rw [←shore_degree_sum G s bp false]
    calc
      _ ≤ ∑ _ ∈ shoreSet s false, 3 := sum_le_sum (fun i _ => cap i)
      _ = 9 := by simp [l]
  by_cases large : ∃ p ∈ shoreSet s true, 3 ≤ (star G p).card
  · obtain ⟨p,hp,pdeg⟩ := large
    refine ⟨p,hp,fun j hj jp => ?_⟩
    by_contra! h
    let T := ((shoreSet s true).erase p).erase j
    have mem : j ∈ (shoreSet s true).erase p := mem_erase.mpr ⟨jp,hj⟩
    have count : T.card = 2 := by simp [T,card_erase_of_mem mem,card_erase_of_mem hp,r]
    have rest : 4 ≤ ∑ v ∈ T, (star G v).card :=
      (show 4 = ∑ _ ∈ T, 2 by simp [count]).le.trans (sum_le_sum (fun v _ => low v))
    have full := shore_degree_sum G s bp true
    rw [←add_sum_erase _ (fun v => (star G v).card) hp,
        ←add_sum_erase _ (fun v => (star G v).card) mem] at full
    change _ + (_ + ∑ v ∈ T, (star G v).card) = m at full
    omega
  · obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (shoreSet s true).card)
    refine ⟨p,hp,fun j hj _ => ?_⟩
    have notlarge : ¬3 ≤ (star G j).card := fun h => large ⟨j,hj,h⟩
    omega

end MathPapers.Combinatorics.BKWCubicShores
