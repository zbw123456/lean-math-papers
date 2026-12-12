import MathPapers.Combinatorics.BKWMixedCornerRoom

namespace MathPapers.Combinatorics.BKWMixedCornerLocal
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedChainRoom BKWMixedCornerRoom BKWMixedCornerHall BKWMixedCornerBlock

def Local (G : Multi n m) (D : Active n m) (P : Item n m → Finset ℕ) :=
  ∃ F : Item n m → ℕ, (∀ i ∈ D, F i ∈ P i) ∧
    ∀ i ∈ D, ∀ j ∈ D, conflict G i j → F i ≠ F j

theorem local_iff (G : Multi n m) {x y z e} (c : Corner G x y z e)
    (P : Item n m → Finset ℕ) :
    Local G (zone G x y e) P ↔ Fill (cluster G y x) P (.inl x) (P (.inr e)) := by
  let B := cluster G y x
  let t : Item n m := .inr e
  have sub : B ⊆ zone G x y e := subset_insert ..
  have tt : t ∈ zone G x y e := mem_insert_self ..
  have miss : t ∉ B := row_out G c
  constructor
  · rintro ⟨f,mem,sep⟩
    refine ⟨f t,mem t tt,f,?_,?_⟩
    · intro i hi j hj eq
      by_contra ne
      exact sep i (sub hi) j (sub hj) (BKWCrownBundleCounts.clique G c.1 hi hj ne) eq
    · intro i hi
      unfold after
      split
      · exact mem _ (sub hi)
      next h =>
        exact mem_erase.mpr ⟨(sep t tt i (sub hi) (row_hits G c (mem_erase.mpr ⟨h,hi⟩))).symm,
          mem i (sub hi)⟩
  rintro ⟨a,ha,f,inj,mem⟩
  let F (i) := if i=t then a else f i
  have point : F t = a := by simp [F]
  have rest {i} (h : i ∈ B) : F i = f i := by
    have ne : i ≠ t := fun eq => miss (eq ▸ h)
    simp [F,ne]
  refine ⟨F,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · rw [point]; exact ha
    rw [rest h]
    have q := mem i h
    unfold after at q
    split at q
    · exact q
    exact mem_of_mem_erase q
  have avoid {i} (h : i ∈ B) (rel : conflict G t i) : F i ≠ F t := by
    have away : i ≠ .inl x := by rintro rfl; exact far G c rel
    have q := mem i h
    rw [after,if_neg away] at q
    rw [rest h,point]
    exact (mem_erase.mp q).1
  intro i hi j hj rel
  rcases mem_insert.mp hi with rfl|h <;> rcases mem_insert.mp hj with rfl|k
  · exact (BKWSevenPaint.no_self G _ rel).elim
  · exact (avoid k rel).symm
  · exact avoid h (flip_conflict G rel)
  rw [rest h,rest k]
  exact fun eq => BKWSevenPaint.no_self G j ((inj h k eq) ▸ rel)

def palette (G : Multi n m) (D : Active n m) (L : Item n m → List ℕ)
    (w : Table n m ℕ) (i) := (free G L Dᶜ w i).toFinset

theorem obstruction (G : Multi n m) (cap : maxDegree G ≤ 3) {x y z e} (c : Corner G x y z e)
    (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ) :
    let P := palette G (zone G x y e) L w
    ¬ Local G (zone G x y e) P ↔ d G z = 3 ∧ Locked (cluster G y x) P (.inl x) (.inl y) (P (.inr e)) := by
  intro P
  have b : d G z ≤ 3 := (star_le G z).trans cap
  have r : 4 ≤ (P (.inr e)).card + d G z := choice_count G cap c L s w
  rw [local_iff G c,exact_failure _ P (BKWMixedCornerRoom.room G cap c L s w) _ (by omega)]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  obtain ⟨t,eq,_⟩ := h
  rw [eq,card_singleton] at r
  omega

theorem extend (G : Multi n m) (cap : maxDegree G ≤ 3) {x y z e} (c : Corner G x y z e)
    (low : d G z ≤ 2) (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ)
    (ok : valid G L (zone G x y e)ᶜ w) : ∃ v, valid G L univ v := by
  have yes : Local G (zone G x y e) (palette G (zone G x y e) L w) := by
    by_contra no
    have := ((obstruction G cap c L s w).mp no).1
    omega
  obtain ⟨f,a,b⟩ := yes
  exact BKWCrownBundlePaste.paste G L _ w ok f a b

end MathPapers.Combinatorics.BKWMixedCornerLocal
