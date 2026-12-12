import MathPapers.Combinatorics.BKWMixedCornerLocal

namespace MathPapers.Combinatorics.BKWMixedCornerTransfer
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerRoom
open BKWCrownEdgeRows BKWNineRestriction BKWSectionSevenQuestions BKWCoreInduced BKWVariableLists
  BKWCoreTransfer BKWCoreSets

theorem preserved (G : Multi n m) {x y z e} (c : Corner G x y z e) :
    held G (zone G x y e)ᶜ := by
  intro f a b
  have miss {z} (h : Sum.inl z ∈ zone G x y e) (l : incident G z f) : False := by
    rcases l with rfl|rfl
    · exact mem_compl.mp a h
    · exact mem_compl.mp b h
  have hy : Sum.inl y ∈ zone G x y e := by simp [zone,cluster]
  apply mem_compl.mpr
  intro h
  simp only [zone,mem_insert,Sum.inr.injEq,cluster,inr_mem_disjSum,mem_bundle] at h
  rcases h with rfl|l
  · exact miss hy c.2.2.2.2.1
  · exact miss hy l.1

theorem transfer (G : Multi n m) (cap : maxDegree G ≤ 3)
    {x y z e} (c : Corner G x y z e)
    (low : d G z ≤ 2) (sub : mixedChoosable (select G (edges (zone G x y e)ᶜ)) 5 4) :
    mixedChoosable G 5 4 := by
  intro V E hv he
  let A := edges (zone G x y e)ᶜ
  obtain ⟨⟨a,b⟩,ok⟩ := sub V (takeInput A E) hv (fun f => by simpa using he (embed A f))
  have p := back G _ (preserved G c) V E a b ok
  obtain ⟨w,done⟩ := BKWMixedCornerLocal.extend G cap c low _ ⟨hv,he⟩ _ p
  obtain ⟨v,z,_,_,good⟩ := BKWTheoremSeven.total_result G V E w (by
    simpa [BKWTheoremSeven.start] using done)
  exact ⟨(v,z),good⟩

theorem remaining (G : Multi n m) {x y z e} (c : Corner G x y z e) :
    size (edges (zone G x y e)ᶜ) + 3 = m := by
  let A := edges (zone G x y e)ᶜ
  have eq : size A = A.card := by
    simpa only [card_map,card_univ,Fintype.card_fin] using congrArg Finset.card (map_all A)
  have miss : Aᶜ = insert e (bundle G y x) := by
    ext f; simp [A,edges,zone,cluster]; tauto
  have out : e ∉ bundle G y x := by simp [mem_bundle,far G c]
  have sz : Aᶜ.card = 3 := by
    rw [miss,card_insert_of_not_mem out]
    change mult G y x + 1 = 3
    rw [c.2.1]
  change size A + 3 = m
  rw [eq,←sz,card_add_card_compl,Fintype.card_fin]

end MathPapers.Combinatorics.BKWMixedCornerTransfer
