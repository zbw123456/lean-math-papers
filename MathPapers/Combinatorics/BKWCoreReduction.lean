import MathPapers.Combinatorics.BKWCoreCircuits

/-! Reduce BKW's global question to bipartite multigraphs of minimum simple degree two. -/
namespace MathPapers.Combinatorics.BKWCoreReduction
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWCoreTransfer BKWCoreCircuits
open BKWSectionSevenQuestions BKWNineRestriction
variable {n m : ℕ}

theorem max_induced (G : Multi n m) (S : Nodes n) : maxDegree (induced G S) ≤ maxDegree G := by
  apply Finset.sup_le
  intro x _
  exact (induced_degree G S x).trans (le_sup (f := fun z => (star G z).card) (mem_univ _))

theorem core_minimum (G : Multi n m) : minTwo (graph G) univ := by
  intro x _
  exact ((core_greatest G).1 _ (member ..)).trans_eq (neighbors_size G (core G) x).symm

theorem core_bipartite (G : Multi n m) (bp : ∃ b, twoColor G univ b) : ∃ b, twoColor (graph G) univ b := by
  obtain ⟨b,hb⟩ := bp
  exact ⟨_,induced_twoColor G (core G) (b := b) fun x _ y _ => hb x (mem_univ _) y (mem_univ _)⟩

theorem monotone_lists (G : Multi n m) {a b d e} (h : mixedChoosable G a b) (v : a ≤ d) (r : b ≤ e) :
    mixedChoosable G d e := fun V E hv he => h V E (fun x => v.trans (hv x)) (fun f => r.trans (he f))

theorem lift_at_core_degree (G : Multi n m)
    (ok : mixedChoosable (graph G) (maxDegree (graph G)+2) (maxDegree (graph G)+1)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  have sub := max_induced G (core G)
  exact lift_mixed G le_rfl (monotone_lists _ ok (Nat.add_le_add_right sub 2) (Nat.add_le_add_right sub 1))

def onCores : Prop := ∀ {n m : ℕ} (H : Multi n m), (∃ b, twoColor H univ b) → minTwo H univ →
  mixedChoosable H (maxDegree H+2) (maxDegree H+1)

theorem conjecture_iff : conjecture_C ↔ onCores := by
  constructor
  · intro h n m G bp _; exact h G bp
  · intro h n m G bp
    exact lift_at_core_degree G (h (graph G) (core_bipartite G bp) (core_minimum G))

theorem counterexample_core (G : Multi n m) (bp : ∃ b, twoColor G univ b)
    (bad : ¬mixedChoosable G (maxDegree G+2) (maxDegree G+1)) :
    (∃ b, twoColor (graph G) univ b) ∧ minTwo (graph G) univ ∧
      (¬mixedChoosable (graph G) (maxDegree (graph G)+2) (maxDegree (graph G)+1)) ∧
      ∃ x ∈ core G, 3 ≤ (nbr G (core G) x).card := by
  refine ⟨core_bipartite G bp,core_minimum G,fun h => bad (lift_at_core_degree G h),?_⟩
  by_contra! h
  obtain ⟨b,hb⟩ := bp
  exact bad (mixed G ⟨b,fun x _ y _ => hb x (mem_univ _) y (mem_univ _)⟩ (fun x hx => by have := h x hx; omega))

end MathPapers.Combinatorics.BKWCoreReduction
