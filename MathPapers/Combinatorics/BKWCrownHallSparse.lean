import MathPapers.Combinatorics.BKWCrownHallCommon
import MathPapers.Combinatorics.BKWCrownHostExamples

/-! Any oversized rectangle uses at least twice the maximum degree in
edges. A concrete obstruction at equality rules out a stronger host test. -/
namespace MathPapers.Combinatorics.BKWCrownHallSparse

open Finset BKWCut BKWBalancedOrder BKWVertexGraph BKWCrownHostEmbedding
  BKWRectangleSubgraphs BKWSectionSevenQuestions BKWShannon BKWSevenChoice
  BKWCrownHost BKWCrownHall BKWCrownHallCommon
variable {n m d : ℕ}

theorem area (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (X : Finset (Side s false)) (Y : Finset (Side s true)) (rect : Rectangle G X Y) :
    X.card * Y.card ≤ m := by
  let S := X.image Subtype.val
  have sub : S ⊆ shoreSet s false := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.property
  have row (x) (hx : x ∈ S) : Y.card ≤ (star G x).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have le : Y.image Subtype.val ⊆ nbr G univ i.val := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,rect i hi j hj⟩
    rw [←card_image_of_injective Y Subtype.val_injective]
    exact (card_le_card le).trans (BKWTotalColoring.neighbor_degree G univ i.val)
  calc
    X.card * Y.card = ∑ _x ∈ S, Y.card := by
      rw [sum_const,smul_eq_mul,show S.card = X.card from card_image_of_injective X Subtype.val_injective]
    _ ≤ ∑ x ∈ S, (star G x).card := sum_le_sum row
    _ ≤ ∑ x ∈ shoreSet s false, (star G x).card := sum_le_sum_of_subset sub
    _ = _ := BKWCubicShores.shore_degree_sum G s bp false

theorem no_large_sparse (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (left : (shoreSet s false).card = d+1) (right : (shoreSet s true).card = d+1)
    (degree : maxDegree G ≤ d) (sparse : m < 2*d) : NoLarge G s (d+1) := by
  intro X Y rect
  by_contra! large
  have xl := card_le_univ X
  have yl := card_le_univ Y
  rw [Fintype.card_coe,left] at xl
  rw [Fintype.card_coe,right] at yl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<Y.card by omega)
  have xc := degree_bound G degree X y.val fun z hz => BKWVertexGraph.swap G (rect z hz y hy)
  have yc := degree_bound G degree Y x.val (rect x hx)
  have le := area G s bp X Y rect
  have x2 : 2 ≤ X.card := by omega
  have y2 : 2 ≤ Y.card := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le x2
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le y2
  rw [ha,hb] at le large
  rw [Nat.add_mul,Nat.mul_add a] at le
  omega

theorem exact_sparse (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (left : (shoreSet s false).card = d+1)
    (right : (shoreSet s true).card = d+1) (max : maxDegree G = d) (ok : Covered d)
    (sparse : m < 2*d) : IsLeast {k | totalChoosable G k} (budget d) :=
  exact_no_large G hs s bp left right (no_large_sparse G s bp left right max.le sparse) max ok

theorem mixed_sparse (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (left : (shoreSet s false).card = d+1)
    (right : (shoreSet s true).card = d+1) (max : maxDegree G = d) (ok : Covered d)
    (sparse : m < 2*d) : mixedChoosable G (maxDegree G + 2) (maxDegree G + 1) :=
  mixed_no_large G hs s bp left right (no_large_sparse G s bp left right max.le sparse) max ok

def obstruction : Multi 6 4 :=
  ⟨#v[0,0,1,1],#v[3,4,3,4],by decide⟩

theorem obstruction_simple : simple obstruction := by
  change ∀ x y, s(obstruction.first.get x,obstruction.second.get x) =
    s(obstruction.first.get y,obstruction.second.get y) → x=y
  decide

theorem tight : maxDegree obstruction = 2 ∧ twoColor obstruction univ BKWCrownHostExamples.side ∧
    ¬ MissingMatching obstruction BKWCrownHostExamples.side := by
  refine ⟨by decide,by unfold twoColor; decide,?_⟩
  let s := BKWCrownHostExamples.side
  let X : Finset (Side s false) := univ.filter (fun x => x.val ≠ 2)
  let Y : Finset (Side s true) := univ.filter (fun x => x.val ≠ 5)
  intro h
  have rect : Rectangle obstruction X Y := by unfold Rectangle; decide
  have cap := no_large obstruction s (d := 2) (by decide) h X Y rect
  exact (by decide : ¬ X.card+Y.card ≤ 2+1) cap

end MathPapers.Combinatorics.BKWCrownHallSparse
