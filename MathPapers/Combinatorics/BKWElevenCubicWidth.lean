import MathPapers.Combinatorics.BKWElevenCubicThree
import MathPapers.Combinatorics.BKWCubicTen

/-! No order restriction is needed: more than ten core vertices imply
at least six columns and at most three columns of degree three. -/
namespace MathPapers.Combinatorics.BKWElevenCubicWidth
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWCoreSets BKWCoreInduced BKWRectangleSubgraphs
open BKWNineRestriction BKWBalancedOrder BKWTwoHighShore BKWCoreCircuits
variable {n m : ℕ}

theorem count (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2≤(star G x).card) (cap : maxDegree G≤3) :
    2*(shoreSet s true).card+(hard G s).card≤3*(shoreSet s false).card := by
  calc
    _ = (∑ _ ∈ shoreSet s true, 2) +
        ∑ x ∈ shoreSet s true, (if 3≤(star G x).card then 1 else 0) := by
      rw [hard,card_filter]
      simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ shoreSet s true, (star G x).card := by
      rw [←sum_add_distrib]
      exact sum_le_sum (fun x _ => by have := low x; split <;> omega)
    _ = ∑ x ∈ shoreSet s false, (star G x).card :=
      (BKWCubicShores.shore_degree_sum G s bp true).trans (BKWCubicShores.shore_degree_sum G s bp false).symm
    _ ≤ ∑ _ ∈ shoreSet s false, 3 :=
      sum_le_sum (fun x _ => (BKWSectionSeven.degree_le_max G x).trans cap)
    _ = _ := by simp [Nat.mul_comm]

theorem directed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (width : (shoreSet s false).card≤5) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases eq : maxDegree G=3
  · rw [eq]
    apply BKWCoreTransfer.lift_mixed G (D:=3) cap
    let S := core G
    let t := s ∘ embed S
    let H := induced G S
    have bi : twoColor H univ t := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
    have simH := BKWCubicSmallOrder.induced_simple G S hs
    have d : maxDegree H≤3 := (BKWSmallComponents.induced_cap G S).trans cap
    by_cases small : size S≤10
    · exact BKWCubicTenCore.five_four BKWCubicTen.checked H simH t bi d small
    have sub : (shoreSet t false).map (embed S) ⊆ shoreSet s false := by
      intro x h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    have bound := (card_le_card sub).trans width
    rw [card_map] at bound
    have volume := count H t bi (BKWCubicSmallOrder.core_minimum G) d
    have sum := shore_sum t
    exact BKWElevenCubicThree.at_most_three H simH t bi d (by omega) (by omega)
  · intro V E hv he
    exact BKWRectangleComponents.small_degree G ⟨s,bp⟩ (by omega) V E hv
      (fun e => (Nat.le_succ _).trans (he e))

theorem five (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (width : min (shoreSet s false).card (shoreSet s true).card≤5) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  rcases min_le_iff.mp width with l|r
  · exact directed G hs s bp cap l
  · apply directed G hs (fun x => !(s x)) (flip G bp) cap
    simpa [shoreSet] using r

theorem eleven (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : n≤11) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  have sum := shore_sum s
  exact five G hs s bp cap (by omega)

end MathPapers.Combinatorics.BKWElevenCubicWidth
