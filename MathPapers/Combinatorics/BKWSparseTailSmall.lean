import MathPapers.Combinatorics.BKWSparseTailLower

namespace MathPapers.Combinatorics.BKWSparseTailSmall
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWSevenPaint BKWSevenState BKWSevenBatch BKWSevenBlock BKWBipartitePart
open BKWNineRestriction BKWCoreTransfer BKWCoreInduced BKWRectangleSubgraphs
open BKWSevenChoice BKWCrownEdgeRows BKWCrownEdgeFill
open BKWThreeBankVolume
open BKWDetachPoints
open BKWDetachEdges
open BKWDetachSelect
open BKWFourDisjointProfile BKWFourTwoOverlap
open BKWDetachProfile BKWFourBankLists BKWFourDisjointShared
open BKWDetach
open BKWFourBankGap BKWFourDisjointCases
open BKWSparseTailWitness
open BKWSparseTailCharges
open BKWSparseTailVolume
open BKWSparseTailLower

theorem subset_charge (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (T) (sub : T⊆tailSet G s) :
    T.card^2+14*T.card≤8*(∑ y ∈ T, (star G y).card)+3 := by
  have law := stuck G s bp V E hv he bad width num
  exact quadratic G (shoreSet s false) T (fun A h => law A (h.trans sub)) width
    (fun y hy => BKWThreeBankVolume.sub G s bp y (mem_filter.mp
      (mem_sdiff.mp (mem_filter.mp (sub hy)).1).1).2)

def doubles (G : Multi n m) (s : Fin n → Bool) :=
  (tailSet G s).filter fun y => (star G y).card=2

theorem few_twos (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    (doubles G s).card≤3 := by
  have cap := subset_charge G s bp V E hv he bad width num (doubles G s) (filter_subset _ _)
  have eq : (∑ y ∈ doubles G s, (star G y).card)=(doubles G s).card*2 := by
    calc
      _ = ∑ _ ∈ doubles G s, 2 := sum_congr rfl fun _ hy => (mem_filter.mp hy).2
      _ = _ := by simp
  rw [eq] at cap
  by_contra! h
  have low : 4≤(doubles G s).card := h
  have := Nat.mul_le_mul_right (doubles G s).card low
  rw [sq] at cap
  omega

theorem number (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    2≤(tailSet G s).card ∧ (tailSet G s).card^2+14*(tailSet G s).card≤8*maxDegree G+11 := by
  have q := subset_charge G s bp V E hv he bad width num (tailSet G s) (Subset.refl _)
  have lim := upper G s bp V E hv he bad width num
  have lo := lower G s bp V E hv he bad width num
  refine ⟨?_,by omega⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(hard G s).card by omega)
  have := (mem_filter.mp hy).2
  have := neighbor_degree G univ y
  have := degree_le_max G y
  have pos : 0<maxDegree G := by omega
  by_contra! h
  by_cases zero : (tailSet G s).card=0
  · rw [card_eq_zero.mp zero,sum_empty] at lo
    omega
  obtain ⟨t,eq⟩ := card_eq_one.mp (show (tailSet G s).card=1 by omega)
  have low := (BKWSparseTailLower.range G s bp V E hv he bad width num t (by simp [eq])).2
  rw [eq,sum_singleton] at lo
  omega

theorem degree (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) : 4≤maxDegree G := by
  by_contra! h
  have big (y) (hy : y∈hard G s) : (star G y).card=maxDegree G := by
    have := (mem_filter.mp hy).2
    have := neighbor_degree G univ y
    have := degree_le_max G y
    omega
  have total' := total G s bp V E hv he bad width num
  have hard_eq : (∑ y ∈ hard G s, (star G y).card)=3*maxDegree G := by
    rw [sum_congr rfl big]
    simp [num]
  have two := (number G s bp V E hv he bad width num).1
  have many : 2*(tailSet G s).card≤∑ y ∈ tailSet G s, (star G y).card := by
    simpa [mul_comm] using sum_le_sum (s:=tailSet G s) (fun y hy =>
      (BKWSparseTailLower.range G s bp V E hv he bad width num y hy).1)
  omega

theorem four (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (d : maxDegree G=4) :
    (tailSet G s).card=2 ∧
    ((∑ y ∈ tailSet G s, (star G y).card)=4 ∨ (∑ y ∈ tailSet G s, (star G y).card)=5) := by
  obtain ⟨lo,cap⟩ := number G s bp V E hv he bad width num
  have bound := upper G s bp V E hv he bad width num
  have min := lower G s bp V E hv he bad width num
  by_cases h : 3≤(tailSet G s).card
  · have := Nat.pow_le_pow_left h 2
    omega
  exact ⟨by omega,by omega⟩

end MathPapers.Combinatorics.BKWSparseTailSmall
