import MathPapers.Combinatorics.BKWElevenFourTables
import MathPapers.Combinatorics.BKWTenFinal

/-! Exact finite reduction for maximum degree four. The representative
list-colouring obligations are kept explicit throughout. -/
namespace MathPapers.Combinatorics.BKWElevenFourReduction
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWTenFourMaximal
open BKWTenFourBoardGraph BKWFourFiveTransfer BKWElevenFourTables
open BKWTenFiveTransfer (embeds compose restrict)
open BKWCoreSets BKWCubicSmallOrder BKWCoreInduced BKWNineRestriction BKWCoreCircuits
variable {n m : ℕ}

theorem rectangle (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (l : (shoreSet s false).card=5) (r : (shoreSet s true).card=6)
    (cap : maxDegree G≤4) (low : ∀ x, 2≤(star G x).card) :
    ∃ h, embeds G (table h) := by
  have bound (x) : (star G x).card≤4 := (BKWSectionSeven.degree_le_max G x).trans cap
  obtain ⟨X,sub,mx⟩ := extend (data G s l r) (data_bounded G s l r bound)
  have incl : embeds G (graph X) := inclusion G s bp l r X sub
  have lower (j) : 2≤(col X j).card := by
    let x := (number s true r j).val
    have d := BKWCubicTenTransfer.degree_count G hs s bp false l x (side_of s true r j)
    rw [BKWCubicTenBoardProof.count_eq] at d
    have a := low x
    rw [← d] at a
    refine a.trans (card_le_card ?_)
    intro i hi
    have link := of_decide_eq_true (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mpr ⟨mem_univ _,BKWVertexGraph.swap G link⟩)⟩
  obtain ⟨h,hh⟩ := cover X mx lower
  exact ⟨h,compose incl hh⟩

theorem obstruction (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤11) (cap : maxDegree G≤4) (low : ∀ x, 2≤(star G x).card)
    (bad : ¬mixedChoosable G 6 5) :
    n=11 ∧ min (shoreSet s false).card (shoreSet s true).card=5 ∧
    ∃ h, embeds G (table h) ∧ ¬mixedChoosable (table h) 6 5 := by
  have left : ¬(shoreSet s false).card≤4 := fun w => bad (BKWTenFourShore.narrow G hs s bp w cap)
  have right : ¬(shoreSet s true).card≤4 := by
    intro w
    exact bad (BKWTenFourShore.narrow G hs (fun x => !(s x)) (BKWBalancedOrder.flip G bp)
      (by simpa [shoreSet] using w) cap)
  have eq := shore_sum s
  have big : ¬n≤10 := by
    intro short
    apply bad
    intro V E hv he
    exact BKWTenFinal.mixed G hs s bp short V E
      (fun x => (Nat.add_le_add_right cap 2).trans (hv x))
      (fun i => (Nat.add_le_add_right cap 1).trans (he i))
  refine ⟨by omega,by omega,?_⟩
  have incl : ∃ h, embeds G (table h) := by
    by_cases w : (shoreSet s false).card=5
    · exact rectangle G hs s bp w (by omega) cap low
    have a : (shoreSet s true).card=5 := by omega
    have b : (shoreSet s false).card=6 := by omega
    exact rectangle G hs (fun x => !(s x)) (BKWBalancedOrder.flip G bp)
      (by simpa [shoreSet] using a) (by simpa [shoreSet] using b) cap low
  obtain ⟨h,i⟩ := incl
  exact ⟨h,i,fun ok => bad (restrict hs i ok)⟩

def obligations := ∀ h, mixedChoosable (table h) 6 5

theorem core_reduction (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : BKWNineRestriction.size (core G)≤11) (cap : maxDegree G≤4)
    (bad : ¬mixedChoosable G 6 5) :
    BKWNineRestriction.size (core G)=11 ∧
    ∃ h, embeds (BKWCoreTransfer.graph G) (table h) ∧ ¬mixedChoosable (table h) 6 5 := by
  let S := core G
  let side := s ∘ embed S
  let H := induced G S
  have bi : twoColor H univ side := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  have simpH : simple H := induced_simple G S hs
  have deg : maxDegree H ≤ 4 := (BKWSmallComponents.induced_cap G S).trans cap
  have fail : ¬mixedChoosable H 6 5 := fun ok => bad (BKWCoreTransfer.lift_mixed G cap ok)
  obtain ⟨eq,_,h⟩ := obstruction H simpH side bi ord deg (core_minimum G) fail
  exact ⟨eq,h⟩

theorem equivalence :
    (∀ n m, ∀ G : Multi n m, simple G → ∀ s, twoColor G univ s → n≤11 →
      maxDegree G=4 → mixedChoosable G 6 5) ↔ obligations := by
  constructor
  · intro all h
    obtain ⟨hs,bp,d⟩ := basic h
    exact all _ _ (table h) hs side bp le_rfl d
  · intro ok n m G hs s bp ord d
    by_contra bad
    obtain ⟨_,h,_,fail⟩ := core_reduction G hs s bp (le_trans (size_le _) ord) d.le bad
    exact fail (ok h)

end MathPapers.Combinatorics.BKWElevenFourReduction
