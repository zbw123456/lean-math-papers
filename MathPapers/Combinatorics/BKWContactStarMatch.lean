import MathPapers.Combinatorics.BKWContactStarIntersect

namespace MathPapers.Combinatorics.BKWContactStarMatch
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjoint
open BKWFourDisjointShared
open BKWFourDisjointOpposite
open BKWFourDisjointProfile
open BKWFourDisjointFourth
open BKWFourDisjointWide
open BKWFourDisjointCases
open BKWFourTwoOverlap
open BKWFourTwoReserve
open BKWFourTwoTriple
open BKWFourTwoExact
open BKWFourTwo
open BKWFourMixedLast
open BKWFourMixedHall
open BKWFourMixedSlack
open BKWFourMixedCluster
open BKWFourMixed
open BKWThreeFullForce BKWThreeFullShared BKWThreeFullResidual
open BKWContactLast
open BKWContactClean
open BKWThreeFullPairs
open BKWContactStarWing
open BKWContactStarSplit
open BKWContactStarTree
open BKWContactStarFault
open BKWContactStarIntersect

def faulty (G : Multi n m) (V : Input n ℕ) (u v : Fin n) :=
  linked G u v ∧ ¬BKWContactStarTree.close V u v

theorem matching (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    ∃ x∈shoreSet s false, ∃ y∈hard G s, ∃ u∈shoreSet s false, ∃ v∈hard G s,
    u≠x ∧ v≠y ∧ faulty G V x y ∧ faulty G V u v := by
  let X := shoreSet s false
  let H := hard G s
  have outside (i : Fin n) : ∃ x∈X.erase i, ∃ y∈H, faulty G V x y := by
    by_contra! h
    exact row_center G s bp V E hv he bad width num i
      (fun x hx y hy link => Classical.byContradiction fun no => h x hx y hy ⟨link,no⟩)
  obtain ⟨i,_⟩ := card_pos.mp (show 0<(shoreSet s false).card by omega)
  obtain ⟨x,hx,y,hy,f⟩ := outside i
  have col : ∃ j∈X, ∃ k∈H.erase y, faulty G V j k := by
    by_contra! h
    exact col_center G s bp V E hv he bad width num y hy
      (fun j hj k hk link => Classical.byContradiction fun no => h j hj k hk ⟨link,no⟩)
  obtain ⟨j,hj,k,hk,g⟩ := col
  by_cases same : j=x
  · subst j
    obtain ⟨u,hu,v,hv',r⟩ := outside x
    by_cases e : v=y
    · exact ⟨x,hj,k,mem_of_mem_erase hk,u,mem_of_mem_erase hu,v,hv',(mem_erase.mp hu).1,
        by rw [e]; exact (mem_erase.mp hk).1.symm,g,r⟩
    exact ⟨x,hj,y,hy,u,mem_of_mem_erase hu,v,hv',(mem_erase.mp hu).1,e,f,r⟩
  exact ⟨x,mem_of_mem_erase hx,y,hy,j,hj,k,mem_of_mem_erase hk,same,(mem_erase.mp hk).1,f,g⟩

theorem mark (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    ∃ w, coloring G E w ∧ ∃ x∈shoreSet s false, 3≤(paletteAt G V w x).card ∧
      ∃ i∈(shoreSet s false).erase x ∪ hard G s, 3≤(paletteAt G V w i).card := by
  obtain ⟨x,hx,y,hy,u,hu,v,hv',ux,vy,⟨a,b⟩,⟨c,d⟩⟩ := matching G s bp V E hv he bad width num
  obtain ⟨e,xe,ye,p,pe,r⟩ := far G V E hv he x y a b
  obtain ⟨f,uf,vf,q,qf,t⟩ := far G V E hv he u v c d
  obtain ⟨w,ok,ep,fq⟩ := duo G s bp E he x u y v
    (mem_filter.mp hx).2 (mem_filter.mp hu).2 (mem_filter.mp (mem_filter.mp hy).1).2
    (mem_filter.mp (mem_filter.mp hv').1).2 ux vy e f xe ye uf vf p q pe qf
  refine ⟨w,ok,?_⟩
  rcases r w ep with i|i <;> rcases t w fq with j|j
  · exact ⟨x,hx,i,u,mem_union_left _ (mem_erase.mpr ⟨ux,hu⟩),j⟩
  · exact ⟨x,hx,i,v,mem_union_right _ hv',j⟩
  · exact ⟨u,hu,j,y,mem_union_right _ hy,i⟩
  · have := no_cols G s bp V E hv bad width num w ok y hy i v (mem_erase.mpr ⟨vy,hv'⟩)
    omega

end MathPapers.Combinatorics.BKWContactStarMatch
