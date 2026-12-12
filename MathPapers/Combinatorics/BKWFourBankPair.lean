import MathPapers.Combinatorics.BKWFourBankLists

namespace MathPapers.Combinatorics.BKWFourBankPair
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWTenFourPartition BKWTenFourPairs

theorem finish (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (w) (hw : coloring G E w) (ok : partitioned s (hard G s) (residual G V w)) :
    ∃ z, totalLegal G V E z := by
  obtain ⟨v,hv'⟩ := vertices G s bp _ _ ok (greedy G s V hv w)
  exact ⟨(v,w),extend_edges G V E v w hw hv'⟩

theorem obstruction (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4)
    (y z : Fin n) (shape : hard G s={y,z})
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (bad : ¬∃ t, totalLegal G V E t) (w : Vector ℕ m) (hw : coloring G E w) :
    let Z := residual G V w
    Disjoint (Z.get y).toFinset (Z.get z).toFinset ∧ (Z.get y).toFinset.card=2 ∧
    (Z.get z).toFinset.card=2 ∧ ∀ x : ↥(shoreSet s false), (Z.get x.val).toFinset.card=2 := by
  let Z := residual G V w
  have room (x) : 2≤(Z.get x).toFinset.card := by
    have := (base G s V hv x).trans (residual_count G V w x)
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

theorem avoid (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (E : Input m ℕ) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card) (c : ℕ) :
    ∃ w, coloring G E w ∧ ∀ i, w.get i≠c := by
  let L := BKWShorePrecolor.edgeLists G s (fun _ => c) E
  have room (i) : endpointMax G i≤(L.get i).toFinset.card := by
    unfold L
    rw [BKWShorePrecolor.edge_palette]
    exact (by have := he i; omega : endpointMax G i≤(E.get i).toFinset.card-1).trans
      pred_card_le_card_erase
  obtain ⟨w,_,hw⟩ := BKWShorePrecolor.local_edges G L ⟨s,bp⟩ room
  have keep (i) := (BKWShorePrecolor.edge_mem G s (fun _ => c) E i _).mp (hw.1 i)
  exact ⟨w,⟨fun i => (keep i).1,hw.2⟩,fun i => (keep i).2⟩

theorem forced (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (x) (small : ∀ w, coloring G E w → ((residual G V w).get x).toFinset.card=2) :
    (V.get x).toFinset.card≤maxDegree G+2 ∧ ∀ i, incident G x i → (E.get i).toFinset⊆(V.get x).toFinset := by
  constructor
  · obtain ⟨w,hw,_⟩ := avoid G s bp E he 0
    have := residual_count G V w x
    have := small w hw
    have := degree_le_max G x
    omega
  · intro i hi c hc
    obtain ⟨w,hw,eq⟩ := BKWThreeBankForce.force G s bp E he i c (List.mem_toFinset.mp hc)
    by_contra out
    have := BKWFourBankHall.extra G V w x i hi (eq.symm ▸ out) (base G s V hv x)
    have := small w hw
    omega

theorem pair (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (y z : Fin n) (shape : hard G s={y,z})
    (x) (hx : x∈shoreSet s false) (hy : linked G y x) (hz : linked G z x)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card) : ∃ t, totalLegal G V E t := by
  by_contra bad
  have obs := obstruction G s bp width y z shape V E hv bad
  have sep : Disjoint (V.get y).toFinset (V.get z).toFinset := by
    apply disjoint_left.mpr
    intro c hy' hz'
    obtain ⟨w,hw,no⟩ := avoid G s bp E he c
    have keep (v) (h : c∈(V.get v).toFinset) : c ∈ ((residual G V w).get v).toFinset := by
      apply List.mem_toFinset.mpr
      refine (residual_mem G V w v c).mpr ⟨List.mem_toFinset.mp h, ?_⟩
      intro usedC
      obtain ⟨i,_,eq⟩ := mem_image.mp usedC
      exact no i eq
    exact disjoint_left.mp (obs w hw).1 (keep y hy') (keep z hz')
  have tx := forced G s bp V E hv he x (fun w hw => (obs w hw).2.2.2 ⟨x,hx⟩)
  have large (v : Fin n) (h : v∈hard G s) (rel : linked G v x)
      (small : ∀ w, coloring G E w → ((residual G V w).get v).toFinset.card=2) :
      maxDegree G+1≤((V.get x).toFinset ∩ (V.get v).toFinset).card := by
    obtain ⟨w,hw,_⟩ := avoid G s bp E he 0
    obtain ⟨i,hix,hiv⟩ : ∃ i, incident G x i ∧ incident G v i := by
      obtain ⟨i,h'|h'⟩ := rel
      · exact ⟨i,Or.inr h'.2.symm,Or.inl h'.1.symm⟩
      · exact ⟨i,Or.inl h'.1.symm,Or.inr h'.2.symm⟩
    have le : (star G v).card≤endpointMax G i := by
      unfold endpointMax
      rcases hiv with a|a
      · rw [a]; exact le_max_left ..
      · rw [a]; exact le_max_right ..
    have := (hv.2 v (mem_filter.mp h).1).trans (residual_count G V w v)
    have := small w hw
    have tv := forced G s bp V E hv he v small
    exact (by omega : maxDegree G+1≤endpointMax G i+1).trans
      ((he i).trans (card_le_card (subset_inter (tx.2 i hix) (tv.2 i hiv))))
  have a := large y (by simp [shape]) hy (fun w hw => (obs w hw).2.1)
  have b := large z (by simp [shape]) hz (fun w hw => (obs w hw).2.2.1)
  have bound := card_le_card (union_subset
    (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get y).toFinset))
    (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get z).toFinset)))
  rw [card_union_of_disjoint (sep.mono (inter_subset_right) (inter_subset_right))] at bound
  have := tx.1
  have := BKWFourBankVolume.load G s bp width y (by simp [shape])
  have := degree_le_max G y
  omega

end MathPapers.Combinatorics.BKWFourBankPair
