import MathPapers.Combinatorics.BKWWidthLarge
import MathPapers.Combinatorics.BKWTenFourShore
import MathPapers.Combinatorics.BKWCubicTen

/-! No degree restriction remains when one shore has at most four vertices. -/
namespace MathPapers.Combinatorics.BKWWidthFour
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWRectangleSubgraphs BKWShannon BKWCoreSets
open BKWCubicSmallOrder BKWCoreInduced BKWNineRestriction BKWCoreCircuits
variable {n m : ℕ}

theorem core_order (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) :
    2*size (core G)≤5*(shoreSet s false).card := by
  let S := core G
  let t := s ∘ embed S
  let H := induced G S
  have bi : twoColor H univ t := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  have sub : (shoreSet t false).map (embed S) ⊆ shoreSet s false := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have bound := card_le_card sub
  rw [card_map] at bound
  have deg : maxDegree H≤3 := (BKWSmallComponents.induced_cap G S).trans cap
  have count : (shoreSet t true).card*2≤(shoreSet t false).card*3 := by
    calc
      _ = ∑ _ ∈ shoreSet t true, 2 := by simp
      _ ≤ ∑ x ∈ shoreSet t true, (star H x).card := sum_le_sum (fun x _ => core_minimum G x)
      _ = ∑ x ∈ shoreSet t false, (star H x).card :=
        (BKWCubicShores.shore_degree_sum H t bi true).trans (BKWCubicShores.shore_degree_sum H t bi false).symm
      _ ≤ ∑ _ ∈ shoreSet t false, 3 := sum_le_sum (fun x _ => (BKWSectionSeven.degree_le_max H x).trans deg)
      _ = _ := by simp
  have sum := shore_sum t
  change 2*size S≤_
  omega

theorem cubic (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (width : (shoreSet s false).card≤4) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply BKWCoreTransfer.lift_mixed G le_rfl
  let S := core G
  let H := induced G S
  let t := s ∘ embed S
  have bi : twoColor H univ t := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  have ord : size S≤10 := by
    have := core_order G s bp cap
    unfold S
    omega
  have d := BKWSmallComponents.induced_cap G S
  intro V E hv he
  exact BKWCubicTen.mixed H (induced_simple G S hs) t bi (d.trans cap) ord V E
    (fun x => (Nat.add_le_add_right d 2).trans (hv x)) (fun e => (Nat.add_le_add_right d 1).trans (he e))

theorem mixed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (small : min (shoreSet s false).card (shoreSet s true).card≤4 ∨
      2*min (shoreSet s false).card (shoreSet s true).card≤maxDegree G+3) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases cap : maxDegree G≤3
  · rcases min_le_iff.mp (by omega : min (shoreSet s false).card (shoreSet s true).card≤4) with l|r
    · exact cubic G hs s bp cap l
    · apply cubic G hs (fun x => !(s x)) (flip G bp) cap
      simpa [shoreSet] using r
  by_cases d : maxDegree G=4
  · exact BKWTenFourShore.degree_four G hs s bp (by omega) d
  intro V E hv he
  exact BKWWidthLarge.either G hs s bp (by omega) (by omega) V E hv (fun e => (Nat.le_succ _).trans (he e))

theorem four (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : min (shoreSet s false).card (shoreSet s true).card≤4) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  mixed G hs s bp (.inl width)

end MathPapers.Combinatorics.BKWWidthFour
