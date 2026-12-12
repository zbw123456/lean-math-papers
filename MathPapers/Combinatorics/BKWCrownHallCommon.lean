import MathPapers.Combinatorics.BKWCrownHall

/-! A complete rectangle of excessive size needs at least two vertices on
each side. Control its size by the common neighbors of a pair on either side. -/
namespace MathPapers.Combinatorics.BKWCrownHallCommon

open Finset BKWCut BKWBalancedOrder BKWVertexGraph BKWCrownHostEmbedding
  BKWRectangleSubgraphs BKWSectionSevenQuestions BKWShannon BKWSevenChoice
  BKWCrownHost BKWCrownHall
variable {n m d : ℕ}

def CommonBound (G : Multi n m) (s : Fin n → Bool) (k : ℕ) :=
  ∀ (b : Bool) (x y : Side s b), x ≠ y →
    (nbr G univ x.val ∩ nbr G univ y.val).card ≤ k

def NoFour (G : Multi n m) :=
  ∀ x y u v, x ≠ y → u ≠ v → linked G x u → linked G x v →
    linked G y u → linked G y v → False

theorem common_one (G : Multi n m) (s : Fin n → Bool) (no : NoFour G) :
    CommonBound G s 1 := by
  intro b x y ne
  refine card_le_one.mpr ?_
  intro u hu v hv
  obtain ⟨xu,yu⟩ := mem_inter.mp hu
  obtain ⟨xv,yv⟩ := mem_inter.mp hv
  exact Classical.byContradiction fun diff => no x.val y.val u v (fun h => ne (Subtype.ext h)) diff
    (mem_filter.mp xu).2 (mem_filter.mp xv).2 (mem_filter.mp yu).2 (mem_filter.mp yv).2

theorem degree_bound (G : Multi n m) (cap : maxDegree G ≤ d) {s : Fin n → Bool} {b : Bool}
    (Z : Finset (Side s b)) (x : Fin n) (adj : ∀ z ∈ Z, linked G x z.val) : Z.card ≤ d := by
  have sub : Z.image Subtype.val ⊆ nbr G univ x := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,adj z hz⟩
  have le : (star G x).card ≤ maxDegree G :=
    Finset.le_sup (f := fun z => (star G z).card) (mem_univ _)
  rw [←card_image_of_injective Z Subtype.val_injective]
  exact (card_le_card sub).trans ((BKWTotalColoring.neighbor_degree G univ x).trans (le.trans cap))

theorem common_bound (G : Multi n m) {s : Fin n → Bool} {b c : Bool} {k : ℕ}
    (cap : CommonBound G s k) (X : Finset (Side s b)) (Y : Finset (Side s c))
    (rows : 1 < X.card) (adj : ∀ x ∈ X, ∀ y ∈ Y, linked G x.val y.val) : Y.card ≤ k := by
  obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp rows
  rw [←card_image_of_injective Y Subtype.val_injective]
  apply le_trans _ (cap b x z ne)
  apply card_le_card
  intro u hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,adj x hx y hy⟩,
    mem_filter.mpr ⟨mem_univ _,adj z hz y hy⟩⟩

theorem no_large_of_common (G : Multi n m) (s : Fin n → Bool)
    (left : (shoreSet s false).card = d+1) (right : (shoreSet s true).card = d+1)
    (degree : maxDegree G ≤ d) (common : CommonBound G s ((d+1)/2)) :
    NoLarge G s (d+1) := by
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
  have yl' := common_bound G common X Y (by omega) rect
  have xl' := common_bound G common Y X (by omega)
    (fun z hz t ht => BKWVertexGraph.swap G (rect t ht z hz))
  omega

theorem no_large_of_no_four (G : Multi n m) (s : Fin n → Bool)
    (left : (shoreSet s false).card = d+1) (right : (shoreSet s true).card = d+1)
    (degree : maxDegree G ≤ d) (no : NoFour G) : NoLarge G s (d+1) := by
  apply no_large_of_common G s left right degree
  intro b x y ne
  by_cases pos : 0 < d
  · exact (common_one G s no b x y ne).trans (by omega)
  have h : (star G x.val).card ≤ maxDegree G :=
    Finset.le_sup (f := fun z => (star G z).card) (mem_univ _)
  exact (card_le_card inter_subset_left).trans
    ((BKWTotalColoring.neighbor_degree G univ x.val).trans (by omega))

theorem exact_common (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (left : (shoreSet s false).card = d+1)
    (right : (shoreSet s true).card = d+1) (max : maxDegree G = d) (ok : Covered d)
    (common : CommonBound G s ((d+1)/2)) : IsLeast {k | totalChoosable G k} (budget d) :=
  exact_no_large G hs s bp left right (no_large_of_common G s left right max.le common) max ok

theorem exact_no_four (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (left : (shoreSet s false).card = d+1)
    (right : (shoreSet s true).card = d+1) (max : maxDegree G = d) (ok : Covered d)
    (no : NoFour G) : IsLeast {k | totalChoosable G k} (budget d) :=
  exact_no_large G hs s bp left right (no_large_of_no_four G s left right max.le no) max ok

theorem mixed_no_four (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (left : (shoreSet s false).card = d+1)
    (right : (shoreSet s true).card = d+1) (max : maxDegree G = d) (ok : Covered d)
    (no : NoFour G) : mixedChoosable G (maxDegree G + 2) (maxDegree G + 1) :=
  mixed_no_large G hs s bp left right (no_large_of_no_four G s left right max.le no) max ok

end MathPapers.Combinatorics.BKWCrownHallCommon
