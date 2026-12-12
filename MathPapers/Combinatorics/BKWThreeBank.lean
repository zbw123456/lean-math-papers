import MathPapers.Combinatorics.BKWThreeBankCommon

namespace MathPapers.Combinatorics.BKWThreeBank
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume

theorem cheap (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=3) (high : 3≤maxDegree G)
    (num : (hard G s).card≠3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i≤(E.get i).toFinset.card) : ∃ z, totalLegal G V E z := by
  have first (x) (_ : x∈shoreSet s false) : (star G x).card+2≤(V.get x).toFinset.card :=
    (Nat.add_le_add_right (degree_le_max G x) 2).trans (hv x)
  have last (y) (hy : y∈shoreSet s true) (out : y∉hard G s) :
      (star G y).card+(nbr G univ y).card<(V.get y).toFinset.card := by
    have low : ¬maxDegree G+2≤(star G y).card+(nbr G univ y).card := fun h =>
      out (mem_filter.mpr ⟨hy,h⟩)
    exact lt_of_lt_of_le (lt_of_not_ge low) (hv y)
  by_cases small : (hard G s).card≤2
  · have host : shoreChoosable (shoreSet s false).card (hard G s).card 2 2 := by
      rw [width]
      exact ACKBinaryPositive.positive (a:=0) (by norm_num; omega)
    exact BKWHardShore.local_edges_first G s bp (hard G s) V E host first
      (fun y _ => (Nat.add_le_add_right (degree_le_max G y) 2).trans (hv y)) last he
  obtain ⟨size,drop⟩ := several G s bp width high (by omega)
  have host : shoreChoosable (shoreSet s false).card (hard G s).card 2 3 := by
    rw [width,size]
    exact small_sharp (by decide) (by decide)
  exact BKWHardShore.local_edges_first G s bp (hard G s) V E host first
    (fun y hy => by have := drop y hy; have := hv y; omega) last he

theorem directed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card≤3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card) : ∃ z, totalLegal G V E z := by
  by_cases shape : BKWTwoBank.shape G s
  · obtain ⟨z,_,ok⟩ := BKWTwoBank.solve_correct G s bp shape V E hv he
    exact ⟨z,ok⟩
  unfold BKWTwoBank.shape at shape
  push_neg at shape
  obtain ⟨y,hy,three,hardy⟩ := shape
  have lower := (card_le_card (BKWThreeBankVolume.sub G s bp y hy))
  have w : (shoreSet s false).card=3 := by omega
  by_cases eq : (hard G s).card=3
  · exact BKWThreeBankCommon.triple G s bp V E hv he w eq y
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,by omega⟩) three
  have high := (neighbor_degree G univ y).trans (degree_le_max G y)
  exact cheap G s bp w (by omega) eq V E hv (fun i => (Nat.le_succ _).trans (he i))

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : min (shoreSet s false).card (shoreSet s true).card≤3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card) : ∃ z, totalLegal G V E z := by
  rcases min_le_iff.mp width with h|h
  · exact directed G s bp h V E hv he
  · exact directed G (fun x => !(s x)) (flip G bp) (by simpa [shoreSet] using h) V E hv he

theorem width_three (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : min (shoreSet s false).card (shoreSet s true).card≤3) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  fun V E hv he => local_lists G s bp width V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))

end MathPapers.Combinatorics.BKWThreeBank
