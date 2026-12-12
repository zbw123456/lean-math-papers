import MathPapers.Combinatorics.BKWMixedForkPaste

namespace MathPapers.Combinatorics.BKWMixedForkTransfer
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerRoom BKWMixedForkShape BKWMixedForkCross BKWMixedChainRoom
  BKWMixedCornerLocal BKWCrownEdgeRows BKWNineRestriction BKWSectionSevenQuestions
  BKWCoreInduced BKWVariableLists BKWCoreTransfer BKWCoreSets

theorem extend (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G) {x y u v z e f}
    (h : Fork G x y u v z e f) (L : Item n m → List ℕ) (s : Supply L) (w : Table n m ℕ)
    (ok : valid G L (block G x y u v z e f)ᶜ w) : ∃ t, valid G L univ t := by
  have b := BKWMixedForkRoom.room G cap (swap_fork G h) L s w
  have q := BKWMixedForkRoom.spoke G cap (swap_fork G h) L s w
  rw [swap_block G u v x y z f e] at b q
  obtain ⟨F,mem,sep⟩ := BKWMixedForkPaste.fill G cap bp h
    (palette G (block G x y u v z e f) L w) (BKWMixedForkRoom.room G cap h L s w) b
    (BKWMixedForkRoom.hub G cap h L s w) (BKWMixedForkRoom.spoke G cap h L s w) q
  exact BKWCrownBundlePaste.paste G L _ w ok F mem sep

theorem preserved (G : Multi n m) {x y u v z e f} (h : Fork G x y u v z e f) :
    held G (block G x y u v z e f)ᶜ := by
  intro i a b
  have sa : zone G x y e ⊆ block G x y u v z e f := subset_union_left.trans (subset_insert ..)
  have sb : zone G u v f ⊆ block G x y u v z e f := subset_union_right.trans (subset_insert ..)
  have l := BKWMixedCornerTransfer.preserved G h.1 i (compl_subset_compl.mpr sa a)
    (compl_subset_compl.mpr sa b)
  have r := BKWMixedCornerTransfer.preserved G h.2.1 i (compl_subset_compl.mpr sb a)
    (compl_subset_compl.mpr sb b)
  simp [BKWMixedForkShape.block,mem_compl.mp l,mem_compl.mp r]

theorem transfer (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v z e f} (c : Fork G x y u v z e f)
    (sub : mixedChoosable (select G (edges (block G x y u v z e f)ᶜ)) 5 4) :
    mixedChoosable G 5 4 := by
  intro V E hv he
  let A := edges (block G x y u v z e f)ᶜ
  obtain ⟨⟨a,b⟩,ok⟩ := sub V (takeInput A E) hv (fun f => by simpa using he (embed A f))
  have p := back G _ (preserved G c) V E a b ok
  obtain ⟨w,done⟩ := BKWMixedForkTransfer.extend G cap bp c _ ⟨hv,he⟩ _ p
  obtain ⟨v,t,_,_,good⟩ := BKWTheoremSeven.total_result G V E w (by
    simpa [BKWTheoremSeven.start] using done)
  exact ⟨(v,t),good⟩

theorem remaining (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v z e f} (h : Fork G x y u v z e f) :
    size (edges (block G x y u v z e f)ᶜ) + 6 = m := by
  let A := edges (block G x y u v z e f)ᶜ
  have eq (S : Nodes m) : size S = S.card := by
    simpa only [card_map,card_univ,Fintype.card_fin] using congrArg Finset.card (map_all S)
  have count {a b i} (c : Corner G a b z i) : (edges (zone G a b i)).card = 3 := by
    have q := BKWMixedCornerTransfer.remaining G c
    have comp : edges (zone G a b i)ᶜ = (edges (zone G a b i))ᶜ := by ext; simp [edges]
    rw [eq,comp] at q
    have t := card_add_card_compl (edges (zone G a b i))
    rw [Fintype.card_fin] at t
    omega
  have decomp : Aᶜ = edges (zone G x y e) ∪ edges (zone G u v f) := by
    ext; simp [A,BKWMixedForkShape.block,edges]; tauto
  have dis : Disjoint (edges (zone G x y e)) (edges (zone G u v f)) := by
    refine disjoint_left.mpr ?_
    intro i a b
    simp only [edges,mem_filter,mem_univ,true_and,zone,mem_insert,Sum.inr.injEq] at a b
    rcases a with rfl|a <;> rcases b with rfl|b
    · exact sep_rows G h rfl
    · exact BKWMixedForkShape.outside G h.2.1 h.1.2.2.2.2.2 b
    · exact BKWMixedForkShape.outside G h.1 h.2.1.2.2.2.2.2 a
    · exact disjoint_left.mp (apart G cap bp h) a b
  have sz : Aᶜ.card = 6 := by rw [decomp,card_union_of_disjoint dis,count h.1,count h.2.1]
  change size A + 6 = m
  rw [eq,←sz,card_add_card_compl,Fintype.card_fin]

end MathPapers.Combinatorics.BKWMixedForkTransfer
