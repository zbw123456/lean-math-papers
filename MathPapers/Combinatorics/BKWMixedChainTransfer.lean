import MathPapers.Combinatorics.JMSBoundRows
import MathPapers.Combinatorics.BKWMixedChainPaste

namespace MathPapers.Combinatorics.BKWMixedChainTransfer
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWCrownEdgeRows BKWNineRestriction BKWSectionSevenQuestions BKWCoreInduced BKWVariableLists
  BKWCoreTransfer BKWCoreSets

theorem preserved (G : Multi n m) {x y u v e} (c : Bridge G x y u v e) :
    held G (area G x y u v e)ᶜ := by
  intro f a b
  have miss {z} (h : Sum.inl z ∈ area G x y u v e) (l : incident G z f) : False := by
    rcases l with rfl|rfl
    · exact mem_compl.mp a h
    · exact mem_compl.mp b h
  have hy : Sum.inl y ∈ area G x y u v e := by simp [area,cluster]
  have hv : Sum.inl v ∈ area G x y u v e := by simp [area,cluster]
  apply mem_compl.mpr
  intro h
  simp only [area,mem_insert,Sum.inr.injEq,mem_union,cluster,inr_mem_disjSum,mem_bundle] at h
  rcases h with rfl|l|l
  · exact miss hy c.1.2.2.2.2.1
  · exact miss hy l.1
  · exact miss hv l.1

theorem transfer (G : Multi n m) (cap : maxDegree G ≤ 3) (bp : Bip G)
    {x y u v e} (c : Bridge G x y u v e)
    (sub : mixedChoosable (select G (edges (area G x y u v e)ᶜ)) 5 4) :
    mixedChoosable G 5 4 := by
  intro V E hv he
  let A := edges (area G x y u v e)ᶜ
  obtain ⟨⟨a,b⟩,ok⟩ := sub V (takeInput A E) hv (fun f => by simpa using he (embed A f))
  have p := back G _ (preserved G c) V E a b ok
  obtain ⟨w,done⟩ := BKWMixedChainPaste.extend G cap bp c _ ⟨hv,he⟩ _ p
  obtain ⟨v,z,_,_,good⟩ := BKWTheoremSeven.total_result G V E w (by
    simpa [BKWTheoremSeven.start] using done)
  exact ⟨(v,z),good⟩

theorem remaining (G : Multi n m) {x y u v e} (c : Bridge G x y u v e) :
    size (edges (area G x y u v e)ᶜ) + 5 = m := by
  let A := edges (area G x y u v e)ᶜ
  have eq : size A = A.card := by
    simpa only [card_map,card_univ,Fintype.card_fin] using congrArg Finset.card (map_all A)
  have miss : Aᶜ = insert e (bundle G y x ∪ bundle G v u) := by
    ext f; simp [A,edges,area,cluster]; tauto
  have dis : Disjoint (bundle G y x) (bundle G v u) := by
    exact disjoint_left.mpr fun i a b => disjoint_left.mp (BKWMixedChainShape.disjoint G c)
      (inr_mem_disjSum.mpr a) (inr_mem_disjSum.mpr b)
  have out : e ∉ bundle G y x ∪ bundle G v u := by simp [mem_bundle,far G c.1,far G c.2.1]
  have sz : Aᶜ.card = 5 := by
    rw [miss,card_insert_of_not_mem out,card_union_of_disjoint dis]
    change mult G y x + mult G v u + 1 = 5
    rw [c.1.2.1,c.2.1.2.1]
  change size A + 5 = m
  rw [eq,←sz,card_add_card_compl,Fintype.card_fin]

theorem bip_select (G : Multi n m) (bp : Bip G) (A : Nodes m) : Bip (select G A) := by
  obtain ⟨b,h⟩ := bp
  refine ⟨b,?_⟩
  rintro x hx y hy ⟨e,he⟩
  exact h x hx y hy ⟨embed A e, by simpa only [left,right] using he⟩

end MathPapers.Combinatorics.BKWMixedChainTransfer
