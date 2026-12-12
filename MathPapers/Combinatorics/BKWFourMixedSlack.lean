import MathPapers.Combinatorics.BKWFourMixedHall

namespace MathPapers.Combinatorics.BKWFourMixedSlack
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
theorem all_tight (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s) :
    hard G s=tight G s V := by
  apply Subset.antisymm _ (filter_subset _ _)
  intro t ht
  apply mem_filter.mpr
  refine ⟨ht,?_⟩
  by_contra! h
  obtain ⟨c,shared⟩ := BKWFourMixedHall.overlap G s bp V E hv he bad width num x hx t ht h
  have b := BKWFourDisjointShared.bound G s bp V E hv he bad t ht c shared
  have u := upper G s bp V E hv he bad width t c
  obtain ⟨eq,_⟩ := three_active G s bp V E hv he bad width num t ht c shared (by omega)
  obtain ⟨mem,no⟩ := mem_sdiff.mp hx
  exact no (eq.symm ▸ mem)

theorem dropped (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈unsat G s)
    (easy : (nbr G (hard G s) x).card≤2 ∨ (star G x).card+4≤(V.get x).toFinset.card)
    (w) (ok : coloring G E w) (t) (ht : t∈(shoreSet s false).erase x ∨ t∈hard G s) :
    (paletteAt G V w t).card=2 := by
  apply le_antisymm _ (two G s V (standard G s V hv) w _)
  by_contra! big
  obtain ⟨size,eq⟩ := pinned G s bp V E hv bad width num w ok x hx t ht big
  have := residual_count G V w x
  unfold paletteAt at size
  have := congrArg Finset.card eq
  omega

theorem unused (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈unsat G s)
    (easy : (nbr G (hard G s) x).card≤2 ∨ (star G x).card+4≤(V.get x).toFinset.card)
    (u) (hu : u∈(shoreSet s false).erase x) : 2≤(nbr G (hard G s) u).card := by
  by_contra! small
  obtain ⟨w,_,ok⟩ := BKWShorePrecolor.local_edges G E ⟨s,bp⟩ (fun e => (Nat.le_succ _).trans (he e))
  · let X := ((shoreSet s false).erase x).erase u
    let H := hard G s
    let L := paletteAt G V w
    have size : X.card=2 := by unfold X; rw [card_erase_of_mem hu,card_erase_of_mem (mem_sdiff.mp hx).1,width]
    have room := standard G s V hv
    have host : shoreChoosable X.card H.card 2 2 := by
      unfold H; rw [size,num]
      exact small_sharp (by decide) (by decide)
    obtain ⟨A,left,right⟩ := host (fun i => L (X.equivFin.symm i).val) (fun j => L (H.equivFin.symm j).val)
      (fun _ => two G s V room w _) (fun _ => two G s V room w _)
    have pick (y) (hy : y∈H) : ∃ c∈L y, c∉A := by simpa using right (H.equivFin ⟨y,hy⟩)
    let f (y) := if hy : y∈H then (pick y hy).choose else 0
    have live (y) (hy : y∈H) : f y∈L y ∧ f y∉A := by simpa [f,hy] using (pick y hy).choose_spec
    obtain ⟨v,hv',block⟩ := blocker G s bp V E room bad w ok f (fun y hy => (live y hy).1)
    have cap := (card_le_card block).trans card_image_le
    have ne : v≠x := by
      intro eq; subst v
      have := loose G s V hv w x hx
      have := residual_count G V w x
      have := (card_le_card (show nbr G (hard G s) x⊆hard G s from filter_subset _ _))
      unfold paletteAt at cap
      have lower := loose G s V hv w x hx
      unfold paletteAt at lower
      omega
    have diff : v≠u := by
      intro eq; subst v
      have := two G s V room w u
      omega
    have mem : v∈X := mem_erase.mpr ⟨diff,mem_erase.mpr ⟨ne,hv'⟩⟩
    obtain ⟨c,hc,inside⟩ := (show ∃ c∈L v, c∈A by simpa using left (X.equivFin ⟨v,mem⟩))
    obtain ⟨y,hy,eq⟩ := mem_image.mp (block hc)
    exact (live y (mem_filter.mp hy).1).2 (eq.symm ▸ inside)

end MathPapers.Combinatorics.BKWFourMixedSlack
