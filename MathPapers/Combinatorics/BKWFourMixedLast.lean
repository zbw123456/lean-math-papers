import MathPapers.Combinatorics.BKWFourTwo

namespace MathPapers.Combinatorics.BKWFourMixedLast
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
theorem pinned (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (w) (ok : coloring G E w) (x) (hx : x∈unsat G s)
    (t) (ht : t∈(shoreSet s false).erase x ∨ t∈hard G s)
    (three : 3≤(paletteAt G V w t).card) :
    (paletteAt G V w x).card=3 ∧ nbr G (hard G s) x=hard G s := by
  classical
  have room := standard G s V hv
  have size : ((shoreSet s false).erase x).card=3 := by
    rw [card_erase_of_mem (mem_sdiff.mp hx).1,width]
  obtain ⟨A,left,right⟩ := BKWThreeBankResidual.hits_of_extra _ _ (residual G V w) size num
    (two G s V room w) t ht three
  let f (y) := if hy : y∈hard G s then (right y hy).choose else 0
  have pick (y) (hy : y∈hard G s) : f y∈paletteAt G V w y ∧ f y∉A := by
    simpa [f,hy,paletteAt] using (right y hy).choose_spec
  obtain ⟨u,hu,block⟩ := blocker G s bp V E room bad w ok f (fun y hy => (pick y hy).1)
  have eq : u=x := by
    by_contra ne
    obtain ⟨c,hc,inside⟩ := left u (mem_erase.mpr ⟨ne,hu⟩)
    obtain ⟨y,hy,e⟩ := mem_image.mp (block hc)
    exact (pick y (mem_filter.mp hy).1).2 (e.symm ▸ inside)
  subst u
  have cap := (card_le_card block).trans card_image_le
  have sub : nbr G (hard G s) x⊆hard G s := filter_subset _ _
  have low := loose G s V hv w x hx
  exact ⟨le_antisymm (cap.trans ((card_le_card sub).trans num.le)) low,
    eq_of_subset_of_card_le sub (num.le.trans (low.trans cap))⟩

theorem anchors (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈unsat G s) (t) (ht : t∈hard G s)
    (big : (star G t).card+3≤(V.get t).toFinset.card) :
    (V.get x).toFinset.card=maxDegree G+2 ∧ nbr G (hard G s) x=hard G s ∧
      ∀ e, incident G x e → (E.get e).toFinset⊆(V.get x).toFinset := by
  have always (w) (ok : coloring G E w) := pinned G s bp V E hv bad width num w ok x hx t (.inr ht)
    (by have := big.trans (residual_count G V w t); unfold paletteAt; omega)
  obtain ⟨w,ok,_⟩ := BKWFourBankPair.avoid G s bp E he 0
  obtain ⟨size,fixed⟩ := row_fixed G s bp V E hv he x hx (fun u hu => (always u hu).1)
  exact ⟨size,(always w ok).2,fixed⟩

end MathPapers.Combinatorics.BKWFourMixedLast
