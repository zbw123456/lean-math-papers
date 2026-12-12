import MathPapers.Combinatorics.BKWElevenFourReduction

/-! The finite list contains only maximal boards. -/
namespace MathPapers.Combinatorics.BKWElevenFourMaximal
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWTenFourMaximal
open BKWTenFourBoardGraph BKWElevenFourData BKWElevenFourTables BKWElevenFourReduction
open BKWCoreSets
set_option Elab.async false
set_option maxHeartbeats 2600000

def board (h : Fin 15) : Board 5 6 := univ.filter (fun p => host h p.1 p.2=false)

theorem certificate (h : Fin 15) :
    (∀ i, 2≤(row (board h) i).card ∧ (row (board h) i).card≤4) ∧
    (∀ j, 2≤(col (board h) j).card ∧ (col (board h) j).card≤4) ∧
    ∀ (i : I) (j : J), (i,j)∉board h →
      (row (board h) i).card=4 ∨ (col (board h) j).card=4 := by
  fin_cases h <;> decide

theorem maximal_board (h : Fin 15) : maximal 4 (board h) := by
  obtain ⟨r,c,b⟩ := certificate h
  refine ⟨⟨fun i => (r i).2,fun j => (c j).2⟩,?_⟩
  intro Y inc bound
  apply Subset.antisymm _ inc
  rintro ⟨i,j⟩ cell
  by_contra miss
  rcases b i j miss with full|full
  · have eq := eq_of_subset_of_card_le (show row (board h) i ⊆ row Y i from
        fun _ u => mem_filter.mpr ⟨mem_univ _,inc (mem_filter.mp u).2⟩)
        ((bound.1 i).trans full.ge)
    have m : j ∈ row Y i := mem_filter.mpr ⟨mem_univ _,cell⟩
    rw [← eq] at m
    exact miss (mem_filter.mp m).2
  · have eq := eq_of_subset_of_card_le (show col (board h) j ⊆ col Y j from
        fun _ u => mem_filter.mpr ⟨mem_univ _,inc (mem_filter.mp u).2⟩)
        ((bound.2 j).trans full.ge)
    have m : i ∈ col Y j := mem_filter.mpr ⟨mem_univ _,cell⟩
    rw [← eq] at m
    exact miss (mem_filter.mp m).2

theorem representative (h : Fin 15) : maximal 4 (board h) ∧ ∀ (i : I) (j : J),
    (i,j)∈board h ↔ linked (table h) (place (.inl i : I ⊕ J)) (place (.inr j : I ⊕ J)) := by
  refine ⟨maximal_board h,fun i j => ?_⟩
  simpa [board] using edges h i j

theorem small_core {n m : ℕ} (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (ord : BKWNineRestriction.size (core G)≤10)
    (cap : maxDegree G≤4) : mixedChoosable G 6 5 := by
  by_contra bad
  have eq := (core_reduction G hs s bp (by omega) cap bad).1
  omega

end MathPapers.Combinatorics.BKWElevenFourMaximal
