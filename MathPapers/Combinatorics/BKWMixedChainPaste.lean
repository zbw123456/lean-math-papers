import MathPapers.Combinatorics.BKWMixedChainRoom

namespace MathPapers.Combinatorics.BKWMixedChainPaste
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedChainRoom

theorem central (G : Multi n m) (cap : maxDegree G ≤ 3) {x y u v e} (c : Bridge G x y u v e)
    (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ) :
    4 ≤ (free G L (area G x y u v e)ᶜ w (.inr e)).toFinset.card := by
  let B := (cluster G y x).erase (.inl x)
  let C := (cluster G v u).erase (.inl u)
  have size {a b d} (k : Corner G a b d e) : ((cluster G b a).erase (.inl a)).card = 3 := by
    have := card_erase_add_one (show Sum.inl a ∈ cluster G b a by simp [cluster])
    rw [cluster_card G (corner_ne G k),k.2.1] at this
    omega
  have dis : Disjoint B C := (BKWMixedChainShape.disjoint G c).mono (erase_subset ..) (erase_subset ..)
  have r := count_free G L (area G x y u v e) (B ∪ C) (.inr e)
    ((union_subset_union (erase_subset ..) (erase_subset ..)).trans (subset_insert ..))
    (fun _ h => (mem_union.mp h).elim (row_hits G c.1) (row_hits G c.2.1)) w
  rw [card_union_of_disjoint dis,size c.1,size c.2.1] at r
  have := outside_bound G c.1.2.2.2.2.1
  have b : d G y ≤ 3 := (star_le G y).trans cap
  have := s.2 e
  omega

theorem extend (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v e} (c : Bridge G x y u v e) (L : Item n m → List ℕ) (s : Supply L)
    (w : Table n m ℕ) (ok : valid G L (area G x y u v e)ᶜ w) :
    ∃ a, valid G L univ a := by
  let D := area G x y u v e
  let B := cluster G y x
  let C := cluster G v u
  let t : Item n m := .inr e
  let P := fun i => (free G L Dᶜ w i).toFinset
  have right := room G cap (BKWMixedChainShape.flip G c) L s w
  have sym : decide (linked G u x) = decide (linked G x u) :=
    decide_eq_decide.mpr ⟨swap G,swap G⟩
  rw [sym,show area G u v x y e = D by simp [D,area,union_comm]] at right
  obtain ⟨z,hz,f,g,a,b,inner,outer⟩ := both B C P _ (room G cap c L s w) right (P t)
    ((by decide : 3 ≤ 4).trans (central G cap c L s w))
  let F := fun i => if i=t then z else if i ∈ B then f i else g i
  have mid : F t = z := by simp [F]
  have left {i} (h : i ∈ B) : F i = f i := by
    have ne : i ≠ t := fun eq => row_out G c.1 (by subst i; exact h)
    simp [F,ne,h]
  have rhs {i} (h : i ∈ C) : F i = g i := by
    have ne : i ≠ t := fun eq => row_out G c.2.1 (by subst i; exact h)
    have miss : i ∉ B := fun h' => disjoint_left.mp (BKWMixedChainShape.disjoint G c) h' h
    simp [F,ne,miss]
  refine BKWCrownBundlePaste.paste G L D w ok F ?_ ?_
  · intro i hi
    change F i ∈ P i
    rcases mem_insert.mp hi with rfl|h
    · rw [mid]; exact hz
    rcases mem_union.mp h with h|h
    · rw [left h]; exact a.2.1 _ h
    · rw [rhs h]; exact b.2.1 _ h
  have avoid {i} (h : i ∈ B ∪ C) (r : conflict G t i) : F i ≠ F t := by
    rw [mid]
    rcases mem_union.mp h with h|h
    · rw [left h]; exact a.2.2 _ h (by rintro rfl; exact far G c.1 r)
    · rw [rhs h]; exact b.2.2 _ h (by rintro rfl; exact far G c.2.1 r)
  have across {i j} (hi : i ∈ B) (hj : j ∈ C) (r : conflict G i j) : F i ≠ F j := by
    rw [left hi,rhs hj]
    rcases cross G bp c hi hj r with ⟨rfl,rfl⟩|⟨rfl,rfl,d⟩
    · exact inner
    · exact outer (decide_eq_true d)
  intro i hi j hj r
  have ne : i ≠ j := by rintro rfl; exact BKWSevenPaint.no_self G _ r
  rcases mem_insert.mp hi with rfl|h <;> rcases mem_insert.mp hj with rfl|k
  · contradiction
  · exact (avoid k r).symm
  · exact avoid h (flip_conflict G r)
  rcases mem_union.mp h with h|h <;> rcases mem_union.mp k with k|k
  · rw [left h,left k]; exact fun eq => ne (a.1 h k eq)
  · exact across h k r
  · exact (across k h (flip_conflict G r)).symm
  · rw [rhs h,rhs k]; exact fun eq => ne (b.1 h k eq)

end MathPapers.Combinatorics.BKWMixedChainPaste
