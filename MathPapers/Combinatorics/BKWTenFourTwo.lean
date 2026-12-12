import MathPapers.Combinatorics.BKWTenFourPartition

/-! Two exceptional columns cannot obstruct list total colouring.
A failed residual partition forces both columns to have degree four.
If they share a colour, reserve it. Otherwise their two incident
edge lists at any row would be disjoint subsets of a six-element list. -/
namespace MathPapers.Combinatorics.BKWTenFourTwo

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWTwoHighShore MZNCompleteBipartite BKWSectionSevenQuestions BKWDecomposition
open BKWTenFourForce BKWTenFourPairs BKWTenFourPartition BKWRectangleSubgraphs
variable {n m : ℕ}

theorem obstruction (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (cap : ∀ x, (star G x).card ≤ 4)
    (y z : Fin n) (shape : hard G s = {y,z})
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, 6 ≤ (V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t) (w : Vector ℕ m) (hw : coloring G E w) :
    let Z := residual G V w
    Disjoint (Z.get y).toFinset (Z.get z).toFinset ∧ (Z.get y).toFinset.card = 2 ∧
    (Z.get z).toFinset.card = 2 ∧ ∀ x : ↥(shoreSet s false), (Z.get x.val).toFinset.card = 2 := by
  let Z := residual G V w
  have room (x) : 2 ≤ (Z.get x).toFinset.card := by
    have := (hv x).trans (residual_count G V w x)
    have := cap x
    unfold Z
    omega
  apply rigid (fun x : ↥(shoreSet s false) => (Z.get x.val).toFinset) _ _ (by simpa using width)
    (fun x => room _) (room y) (room z)
  rintro ⟨A,left,⟨u,hu,ua⟩,⟨v,hv',va⟩⟩
  apply bad (finish G s bp V E hv w hw ?_)
  rw [shape]
  refine ⟨(univ.biUnion (fun x => (Z.get x).toFinset)) \ A, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,out⟩ := left ⟨x,hx⟩
    exact ⟨a,ha,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,mem_univ _,ha⟩,out⟩⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|eq
    · exact ⟨u,hu,fun h => (mem_sdiff.mp h).2 ua⟩
    · obtain rfl := mem_singleton.mp eq
      exact ⟨v,hv',fun h => (mem_sdiff.mp h).2 va⟩

theorem two (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (cap : ∀ x, (star G x).card ≤ 4)
    (y z : Fin n) (shape : hard G s = {y,z}) : mixedChoosable G 6 5 := by
  intro V E hv he
  by_contra bad
  have obs := obstruction G s bp width cap y z shape V E hv bad
  have sep : Disjoint (V.get y).toFinset (V.get z).toFinset := by
    apply disjoint_left.mpr
    intro c hy hz
    obtain ⟨w,hw,avoid⟩ := avoid_color G ⟨s,bp⟩ cap E he c
    have keep (v) (h : c∈(V.get v).toFinset) : c ∈ ((residual G V w).get v).toFinset := by
      apply List.mem_toFinset.mpr
      refine (residual_mem G V w v c).mpr ⟨List.mem_toFinset.mp h, ?_⟩
      intro usedC
      obtain ⟨i,_,eq⟩ := mem_image.mp usedC
      exact avoid i eq
    exact disjoint_left.mp (obs w hw).1 (keep y hy) (keep z hz)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (shoreSet s false).card)
  have tx := tight G ⟨s,bp⟩ cap V E he x (hv x) (fun w hw => (obs w hw).2.2.2 ⟨x,hx⟩)
  have large (v : Fin n) (h : v∈hard G s)
      (small : ∀ w, coloring G E w → ((residual G V w).get v).toFinset.card = 2) :
      5 ≤ ((V.get x).toFinset ∩ (V.get v).toFinset).card := by
    obtain ⟨w,hw,_⟩ := avoid_color G ⟨s,bp⟩ cap E he 0
    have full : v∈BKWFourShoreFive.fullColumns G s := by
      refine mem_filter.mpr ⟨(mem_filter.mp h).1,?_⟩
      have := (hv v).trans (residual_count G V w v)
      rw [small w hw] at this
      omega
    have nb := BKWFourShoreFive.universal G hs s bp width full
    have rel := (mem_filter.mp (show x ∈ nbr G univ v by rwa [nb])).2
    obtain ⟨i,hix,hiv⟩ : ∃ i, incident G x i ∧ incident G v i := by
      obtain ⟨i,h|h⟩ := rel
      · exact ⟨i,Or.inr h.2.symm,Or.inl h.1.symm⟩
      · exact ⟨i,Or.inl h.1.symm,Or.inr h.2.symm⟩
    have tv := tight G ⟨s,bp⟩ cap V E he v (hv v) small
    exact (he i).trans (card_le_card (subset_inter (tx.2 i hix) (tv.2 i hiv)))
  have a := large y (by simp [shape]) (fun w hw => (obs w hw).2.1)
  have b := large z (by simp [shape]) (fun w hw => (obs w hw).2.2.1)
  have bound := card_le_card (union_subset
    (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get y).toFinset))
    (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get z).toFinset)))
  rw [card_union_of_disjoint (sep.mono (inter_subset_right) (inter_subset_right)),tx.1] at bound
  omega

end MathPapers.Combinatorics.BKWTenFourTwo
