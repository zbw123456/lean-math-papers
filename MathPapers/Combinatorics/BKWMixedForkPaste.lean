import MathPapers.Combinatorics.BKWMixedForkCross

namespace MathPapers.Combinatorics.BKWMixedForkPaste
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerRoom BKWMixedForkShape BKWMixedForkCross BKWMixedChainRoom
  BKWMixedCornerLocal

def center (z : Fin n) (e f : Fin m) : Active n m := {.inl z,.inr e,.inr f}

theorem fresh (G : Multi n m) {x y u v z e f} (h : Fork G x y u v z e f) :
    Disjoint (cluster G y x) (center z e f) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  simp only [center,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact unused G h.1 hi
  · exact row_out G h.1 hi
  · exact BKWMixedForkShape.outside G h.1 h.2.1.2.2.2.2.2 hi

theorem internal (G : Multi n m) (bp : Bip G) {x y u v z e f} (h : Fork G x y u v z e f)
    (F : Item n m → ℕ) {P a p r}
    (pick : Pick (cluster G y x) P (.inl x) p a) (avoid : a (.inl y) ≠ r)
    (good : ∀ i ∈ cluster G y x, F i = a i) (hub : F (.inl z) = r) (row : F (.inr e) = p)
    {i j} (hi : i ∈ cluster G y x) (hj : j ∈ center z e f) (rel : conflict G i j) :
    F i ≠ F j := by
  rw [good i hi]
  simp only [center,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · rw [hub,only_inner G bp h.1 hi rel]; exact avoid
  · rw [row]; exact pick.2.2 _ hi (by rintro rfl; exact far G h.1 rel)
  · exact (off G bp h hi rel).elim

set_option maxHeartbeats 600000 in
theorem fill (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G) {x y u v z e f}
    (h : Fork G x y u v z e f) (P : Item n m → Finset ℕ)
    (left : Room (cluster G y x) P (.inl x) (.inl y) false)
    (right : Room (cluster G v u) P (.inl u) (.inl v) false)
    (zr : 3 ≤ (P (.inl z)).card) (er : 3 ≤ (P (.inr e)).card) (fr : 3 ≤ (P (.inr f)).card) :
    Local G (block G x y u v z e f) P := by
  obtain ⟨r,hr,p,hp,q,hq,a,b,ap,bp',ay,bv,pr,qr,pq⟩ :=
    BKWMixedForkChoice.sync _ _ P left right _ _ _ zr er fr
  let B := cluster G y x
  let C := cluster G v u
  let T := center z e f
  let F (i) := if i ∈ B then a i else if i ∈ C then b i else
    if i = .inl z then r else if i = .inr e then p else q
  have lb (i) (hi : i ∈ B) : F i = a i := if_pos hi
  have rc (i) (hi : i ∈ C) : F i = b i := by
    have out : i ∉ B := fun m => disjoint_left.mp (apart G cap bp h) m hi
    simp [F,hi,out]
  have flipT : center z f e = T := by ext; simp [center,T,or_comm]
  have vals {i} (hi : i ∈ T) : F i = if i = .inl z then r else if i = .inr e then p else q := by
    have m : i ∉ B := fun k => disjoint_left.mp (fresh G h) k hi
    have k : i ∉ C := fun k => disjoint_left.mp (fresh G (swap_fork G h)) k (flipT.symm ▸ hi)
    simp [F,m,k]
  have hub : F (.inl z) = r := by rw [vals (by simp [T,center])]; simp
  have row : F (.inr e) = p := by rw [vals (by simp [T,center])]; simp
  have col : F (.inr f) = q := by rw [vals (by simp [T,center])]; simp [(sep_rows G h).symm]
  have parts {i} (hi : i ∈ block G x y u v z e f) : i ∈ B ∨ i ∈ C ∨ i ∈ T := by
    simp only [BKWMixedForkShape.block,zone,mem_insert,mem_union] at hi
    simp only [B,C,T,center,mem_insert,mem_singleton]
    rcases hi with q|((q|q)|(q|q))
    · exact .inr (.inr (.inl q))
    · exact .inr (.inr (.inr (.inl q)))
    · exact .inl q
    · exact .inr (.inr (.inr (.inr q)))
    · exact .inr (.inl q)
  refine ⟨F,?_,?_⟩
  · intro i hi
    rcases parts hi with j|j|j
    · rw [lb i j]; exact ap.2.1 i j
    · rw [rc i j]; exact bp'.2.1 i j
    simp only [T,center,mem_insert,mem_singleton] at j
    rcases j with rfl|rfl|rfl
    · rw [hub]; exact hr
    · rw [row]; exact hp
    · rw [col]; exact hq
  have lt {i j} (k : i ∈ B) (l : j ∈ T) := internal G bp h F ap ay lb hub row k l
  have rt {i j} (k : i ∈ C) (l : j ∈ T) :=
    internal G bp (swap_fork G h) F bp' bv rc hub col k (show j ∈ center z f e by rwa [flipT])
  intro i hi j hj rel
  have ne : i ≠ j := by rintro rfl; exact BKWSevenPaint.no_self G _ rel
  rcases parts hi with k|k|k <;> rcases parts hj with l|l|l
  · rw [lb i k,lb j l]; exact fun eq => ne (ap.1 k l eq)
  · exact (independent G cap bp h k l rel).elim
  · exact lt k l rel
  · exact (independent G cap bp h l k (flip_conflict G rel)).elim
  · rw [rc i k,rc j l]; exact fun eq => ne (bp'.1 k l eq)
  · exact rt k l rel
  · exact (lt l k (flip_conflict G rel)).symm
  · exact (rt l k (flip_conflict G rel)).symm
  simp only [T,center,mem_insert,mem_singleton] at k l
  rcases k with rfl|rfl|rfl <;> rcases l with rfl|rfl|rfl <;>
    first | contradiction | simp [hub,row,col,pq,pq.symm,pr,pr.symm,qr,qr.symm]

end MathPapers.Combinatorics.BKWMixedForkPaste
