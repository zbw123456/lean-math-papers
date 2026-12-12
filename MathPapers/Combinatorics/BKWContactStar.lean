import MathPapers.Combinatorics.BKWContactStarMatch

namespace MathPapers.Combinatorics.BKWContactStar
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
open BKWContactStarMatch

theorem full_contact (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (w) (ok : coloring G E w) (x) (hx : x∈shoreSet s false) (low : 3≤(paletteAt G V w x).card)
    (t) (ht : t∈(shoreSet s false).erase x ∨ t∈hard G s)
    (three : 3≤(paletteAt G V w t).card) :
    (paletteAt G V w x).card=3 ∧ nbr G (hard G s) x=hard G s := by
  classical
  have room := standard G s V hv
  have size : ((shoreSet s false).erase x).card=3 := by
    rw [card_erase_of_mem hx,width]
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
  exact ⟨le_antisymm (cap.trans ((card_le_card sub).trans num.le)) low,
    eq_of_subset_of_card_le sub (num.le.trans (low.trans cap))⟩


theorem universal (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    ∃ x∈shoreSet s false, nbr G (hard G s) x=hard G s := by
  obtain ⟨w,ok,x,hx,low,i,hi,h⟩ := BKWContactStarMatch.mark G s bp V E hv he bad width num
  exact ⟨x,hx,(full_contact G s bp V E hv bad width num w ok x hx low i (mem_union.mp hi) h).2⟩

theorem nine (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    9≤∑ x ∈ shoreSet s false, (nbr G (hard G s) x).card := by
  obtain ⟨x,hx,eq⟩ := universal G s bp V E hv he bad width num
  have bound : 6≤∑ u ∈ (shoreSet s false).erase x, (nbr G (hard G s) u).card := calc
    _ = ∑ _ ∈ (shoreSet s false).erase x, 2 := by simp [card_erase_of_mem hx,width]
    _ ≤ _ := sum_le_sum fun u hu => BKWContact.necessary G s bp V E hv he bad width num u
      (mem_of_mem_erase hu)
  rw [←add_sum_erase _ _ hx,eq,num]
  omega

def thin (G : Multi n m) (s : Fin n → Bool) :=
  (∀ x∈shoreSet s false, (nbr G (hard G s) x).card≤2) ∨
    (∑ x ∈ shoreSet s false, (nbr G (hard G s) x).card)≤8

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (h : thin G s) : ∃ t, totalLegal G V E t := by
  by_contra bad
  rcases h with low|low
  · obtain ⟨x,hx,eq⟩ := universal G s bp V E hv he bad width num
    have := low x hx
    rw [eq,num] at this
    omega
  · have := nine G s bp V E hv he bad width num
    omega

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (h : thin G s) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  exact BKWContactStar.local_lists G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num h

end MathPapers.Combinatorics.BKWContactStar
