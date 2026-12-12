import MathPapers.Combinatorics.BKWMixedDouble

/-! No multiple joins are needed when every vertex is at most one below the target. -/
namespace MathPapers.Combinatorics.BKWMixedDoubleSimple
open Finset BKWCut BKWNineRestriction BKWRegularize BKWMixedDeficit BKWMixedDouble
  BKWShannon BKWThresholdDrop BKWVertexGraph BKWCoreSets BKWRectangleSubgraphs
variable {n m : ℕ}

theorem unique (G : Multi n m) {D} (close : ∀ x, D ≤ (star G x).card + 1) :
    Function.Injective (source G D) := by
  intro i j eq
  have a := pos_lt G D i
  have b := pos_lt G D j
  have := close (source G D i)
  rw [←eq] at b
  unfold missing at a b
  exact BKWMixedDeficit.inject G D eq (Fin.ext (by omega))

theorem simple_double (G : Multi n m) {D} (hs : simple G) (close : ∀ x, D ≤ (star G x).card + 1) :
    simple (graph G D) := by
  have old {e f} (h : (G.first.get e = G.first.get f ∧ G.second.get e = G.second.get f) ∨
      (G.first.get e = G.second.get f ∧ G.second.get e = G.first.get f)) : e = f :=
    hs (Sym2.eq_iff.mpr h)
  unfold simple Function.Injective
  intro e
  refine Fin.addCases (fun i => ?_) (fun i => ?_) e
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    all_goals
      intro f
      refine Fin.addCases (fun k => ?_) (fun k => ?_) f
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;>
          simp only [Sym2.eq_iff,graph,row_get,labels,Fin.addCases_left,Fin.addCases_right,same_left,same_right,
            sides_ne,(fun v w => Ne.symm (sides_ne v w)),false_and,false_or,false_implies]
        all_goals intro h; rw [old h]
      · simp only [Sym2.eq_iff,graph,row_get,labels,Fin.addCases_left,Fin.addCases_right,same_left,same_right,
          sides_ne,(fun v w => Ne.symm (sides_ne v w)),false_and,and_false,false_or,false_implies]
  · intro f
    refine Fin.addCases (fun k => ?_) (fun k => ?_) f
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;>
        simp only [Sym2.eq_iff,graph,row_get,labels,Fin.addCases_left,Fin.addCases_right,same_left,same_right,
          sides_ne,(fun v w => Ne.symm (sides_ne v w)),false_and,and_false,false_or,false_implies]
    · simp only [Sym2.eq_iff,graph,row_get,labels,Fin.addCases_left,Fin.addCases_right,same_left,same_right,
        sides_ne,(fun v w => Ne.symm (sides_ne v w)),false_and,and_false,or_false,and_self]
      intro h
      rw [unique G close h]

theorem cubic (G : Multi n m) (hs : simple G) (two : minTwo G univ) : simple (graph G 3) := by
  apply simple_double G hs
  intro x
  have low := two x (mem_univ _)
  have degree : (nbr G univ x).card ≤ (star G x).card := (BKWThresholdSupport.neighbors G univ (mem_univ x)).trans (card_le_card (filter_subset_filter _ (subset_univ _)))
  omega

end MathPapers.Combinatorics.BKWMixedDoubleSimple
