import MathPapers.Combinatorics.JMSPasteFill

/-! A cubic graph is five-list-total-colourable if all its proper row restrictions are.
This also rules out degree at most three in the two gap witness searches. -/
namespace MathPapers.Combinatorics.JMSPasteCubic
open Finset JMSRingFrame BKWCut BKWSevenPaint JMSPasteLayout BKWSevenState
  BKWCoreInduced BKWNineRestriction BKWCrownEdgeRows CGMNColorGap BKWCrownEdge
  BKWSevenChoice BKWShannon BKWCrownNumbers BKWCrownNumbersPalette
variable {n m : ℕ} {strict : Bool}

def Smaller (G : Multi n m) :=
  ∀ A, A ≠ univ → totalChoosable (select G A) 5

theorem reduce (G : Multi n m) (small : Smaller G) (D : Active n m)
    (hold : held G Dᶜ) (less : edges Dᶜ ≠ univ)
    (extend : ∀ L : Item n m → List ℕ, (∀ i, 5 ≤ (L i).toFinset.card) →
      ∀ w, valid G L Dᶜ w → ∃ t, valid G L univ t) : totalChoosable G 5 := by
  intro V E hv he
  obtain ⟨⟨v,c⟩,good⟩ := small _ less V (takeInput (edges Dᶜ) E) hv
    (by simpa using fun i => he (embed (edges Dᶜ) i))
  have ok := back G Dᶜ hold V E v c good
  have supply (i : Item n m) : 5 ≤ (lists V E i).toFinset.card := by
    cases i with
    | inl a => exact hv a
    | inr b => exact he b
  obtain ⟨w,done⟩ := extend _ supply _ ok
  obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E w done
  exact ⟨(a,b),legal⟩

theorem cubic (G : Multi n m) (non : 0 < n) (hs : BKWRectangleSubgraphs.simple G)
    (reg : ∀ x, (BKWCut.star G x).card = 3) (small : Smaller G) : totalChoosable G 5 := by
  obtain ⟨k,⟨F⟩⟩ := construct G non hs reg
  exact reduce G small (deleted F) (preserve F) (proper_subset F)
    (fun L supply w ok => JMSPasteFill.extend F L w supply ok)

theorem critical (G : Multi n m) (ok : Critical strict G) : 4 ≤ maxDegree G := by
  by_contra! h
  obtain ⟨hs,reg,ordinary,lists⟩ := BKWCrownBundle.cubic_case G ok (by omega)
  have non : 0 < n := by
    by_contra! nil
    have eq : n = 0 := by omega
    subst n
    have := CGMNBipartiteGap.no_vertices G
    omega
  have small : Smaller G := fun A proper => by
    simpa [ordinary] using BKWCrownBundle.row_subset G ok A proper
  have le : totalListNumber G ≤ 5 := (list_min G).2 (cubic G non hs reg small)
  omega

end MathPapers.Combinatorics.JMSPasteCubic
