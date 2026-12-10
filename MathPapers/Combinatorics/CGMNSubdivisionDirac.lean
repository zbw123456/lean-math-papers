import MathPapers.Combinatorics.CGMNSubdivisionLow
import MathPapers.Combinatorics.CGMNSubdivisionHigh

/-! Dirac's minimum-degree criterion for a subdivision of the complete graph
on four vertices, used in CGMN Proposition 6. The induction permits one
vertex of degree below three on a vertex set of size at least two. -/
namespace MathPapers.Combinatorics.CGMNSubdivisionDirac

open Finset CGMNSubdivision CGMNSubdivisionLift CGMNSubdivisionReduction
open CGMNSubdivisionLow CGMNSubdivisionHigh
variable {V : Type*}

theorem subdivision_with_exception [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hs : 2 ≤ S.card) (low : OneLow G S) : Witness G S := by
  generalize size : S.card = n
  induction n using Nat.strong_induction_on generalizing G S with
  | h n ih =>
    have four := enough hs low
    have step : Witness G S ∨ Smaller G S := by
      by_cases good : ∀ v ∈ S, 3 ≤ deg G S v
      · exact high_step four good
      push_neg at good
      obtain ⟨x,hx,dx⟩ := good
      apply Or.inr (low_step four x hx dx ?_)
      intro v hv vx
      by_contra! dv
      exact vx (low v hv x hx dv dx)
    rcases step with win | ⟨H,T,lt,ht,hl,lift⟩
    · exact win
    · exact lift (ih T.card (lt.trans_eq size) H T ht hl rfl)

theorem degree_on_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg G univ v = G.degree v := by
  have eq : near G univ v = G.neighborFinset v := by ext w; simp
  exact (congrArg Finset.card eq).trans (G.card_neighborFinset_eq_degree v)

theorem dirac_subdivision [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (good : ∀ v, 3 ≤ G.degree v) : Nonempty (Model G) := by
  classical
  have allv (v : V) : 3 ≤ deg G univ v := (degree_on_univ G v).symm ▸ good v
  obtain ⟨x⟩ := ‹Nonempty V›
  have size := (allv x).trans (card_le_card (show near G univ x ⊆ univ from subset_univ _))
  obtain ⟨D,_⟩ := subdivision_with_exception G univ (by omega) (one_exception x fun v _ _ => allv v)
  exact ⟨D⟩

theorem min_degree_three_subdivision [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 3 ≤ G.minDegree) : Nonempty (Model G) := by
  cases isEmpty_or_nonempty V
  · simp [G.minDegree_of_isEmpty] at h
  · exact dirac_subdivision G fun v => h.trans (G.minDegree_le_degree v)

example (G : SimpleGraph (Fin 3)) : ¬ Nonempty (Model G) := by
  rintro ⟨D⟩
  have bound := Fintype.card_le_of_injective D.branch D.branch.injective
  simp at bound

example : Nonempty (Model (⊤ : SimpleGraph (Fin 4))) := by
  apply dirac_subdivision
  intro v
  fin_cases v <;> decide

end MathPapers.Combinatorics.CGMNSubdivisionDirac
