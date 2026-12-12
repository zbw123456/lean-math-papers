import MathPapers.Combinatorics.BKWTenFiveTransfer
import MathPapers.Combinatorics.BKWTenFourShore
import MathPapers.Combinatorics.BKWTenHighAlgorithm
import MathPapers.Combinatorics.BKWCubicTen

/-! Any counterexample on at most ten vertices would force a counterexample
on the same nineteen-edge table. No assertion about its failure is used. -/
namespace MathPapers.Combinatorics.BKWTenFiveReduction
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWTenFourMaximal
open BKWTenFourBoardGraph BKWTenFiveHosts BKWTenFiveTransfer
variable {n m : ℕ}

theorem square (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (l : (shoreSet s false).card=5) (r : (shoreSet s true).card=5) (cap : maxDegree G≤4) :
    mixedChoosable G 6 5 ∨ embeds G host4 := by
  have bound (x) : (star G x).card≤4 :=
    (Finset.le_sup (f:=fun i => (star G i).card) (mem_univ x)).trans cap
  obtain ⟨X,sub,mx⟩ := extend (data G s l r) (data_bounded G s l r bound)
  have incl : embeds G (graph X) := inclusion G s bp l r X sub
  rcases maximal_case X mx with ok|inc
  · exact .inl (restrict hs incl ok)
  · exact .inr (compose incl inc)

theorem necessary (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) (bad : ¬mixedChoosable G (maxDegree G+2) (maxDegree G+1)) :
    n=10 ∧ maxDegree G=4 ∧ (shoreSet s false).card=5 ∧ (shoreSet s true).card=5 ∧
    m≤19 ∧ embeds G host4 ∧ ¬mixedChoosable host4 6 5 := by
  have lo : ¬maxDegree G≤3 := fun h => bad (BKWCubicTen.mixed G hs s bp h ord)
  have hi : ¬5≤maxDegree G := fun h => bad (BKWTenHighOrder.high G hs s bp ord h)
  have d : maxDegree G=4 := by omega
  have width : ¬min (shoreSet s false).card (shoreSet s true).card≤4 :=
    fun h => bad (BKWTenFourShore.degree_four G hs s bp h d)
  have total := shore_sum s
  have l : (shoreSet s false).card=5 := by omega
  have r : (shoreSet s true).card=5 := by omega
  rw [d] at bad
  have inc := (square G hs s bp l r d.le).resolve_left bad
  refine ⟨by omega,d,l,r,?_,inc,fun ok => bad (restrict hs inc ok)⟩
  obtain ⟨f,h⟩ := inc
  obtain ⟨g,_⟩ := BKWCubicSubgraph.rows G host4 f hs h
  simpa using Fintype.card_le_of_injective g g.injective

theorem dense (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) (many : 20≤m) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_contra bad
  have bound := (necessary G hs s bp ord bad).2.2.2.2.1
  omega

theorem equivalence :
    (∀ n m, ∀ G : Multi n m, simple G → ∀ s, twoColor G univ s → n≤10 →
      mixedChoosable G (maxDegree G+2) (maxDegree G+1)) ↔ mixedChoosable host4 6 5 := by
  constructor
  · intro h
    have bi : twoColor host4 univ side := by
      have ends : ∀ e, side (host4.first.get e) ≠ side (host4.second.get e) := by decide
      rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ends e
      · exact (ends e).symm
    have d : maxDegree host4=4 := by decide
    simpa only [d] using h _ _ host4 (by unfold simple Function.Injective; decide) side bi le_rfl
  · intro ok n m G hs s bp ord
    by_contra bad
    exact (necessary G hs s bp ord bad).2.2.2.2.2.2 ok

end MathPapers.Combinatorics.BKWTenFiveReduction
