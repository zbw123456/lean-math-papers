import MathPapers.Combinatorics.BKWTenFourOne
import MathPapers.Combinatorics.BKWMixedNine

/-! Four rows and six columns. Each degree-four column costs two of the
four incidences available beyond the minimum column degree of two. -/
namespace MathPapers.Combinatorics.BKWTenFourColumns
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWTwoHighShore BKWSectionSevenQuestions BKWFourShoreFive BKWRectangleSubgraphs
open BKWShannon BKWCoreSets BKWCoreInduced BKWNineRestriction BKWCoreCircuits
variable {n m : ℕ}

theorem excess (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x∈shoreSet s true, 2≤(star G x).card) (cap : ∀ x, (star G x).card≤4) :
    2*(shoreSet s true).card + (hard G s).card + (fullColumns G s).card ≤ 4*(shoreSet s false).card := by
  let R := shoreSet s true
  have one (x : Fin n) (hx : x∈R) :
      2 + (if 3 ≤ (star G x).card then 1 else 0) + (if 4 ≤ (star G x).card then 1 else 0) ≤ (star G x).card := by
    have := low x hx
    split_ifs <;> omega
  calc
    _ = (∑ _ ∈ R, 2) + (∑ v ∈ R, (if 3 ≤ (star G v).card then 1 else 0)) +
          ∑ v ∈ R, (if 4 ≤ (star G v).card then 1 else 0) := by
      rw [hard, fullColumns, card_filter, card_filter]
      simp [R,Nat.mul_comm]
    _ ≤ ∑ v ∈ R, (star G v).card := by
      rw [←sum_add_distrib,←sum_add_distrib]
      exact sum_le_sum one
    _ = ∑ v ∈ shoreSet s false, (star G v).card :=
      (BKWCubicShores.shore_degree_sum G s bp true).trans (BKWCubicShores.shore_degree_sum G s bp false).symm
    _ ≤ ∑ _ ∈ shoreSet s false, 4 := sum_le_sum (fun x _ => cap x)
    _ = _ := by simp [Nat.mul_comm]

theorem no_full (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (cap : ∀ x, (star G x).card≤4)
    (short : (hard G s).card < 6) (none : fullColumns G s = ∅) : mixedChoosable G 6 4 := by
  intro V E hv he
  apply BKWHardShore.local_edges_first G s bp (hard G s) V E (p:=2) (q:=3)
  · rw [width]
    exact ACKFourPairThreshold.positive short
  · intro x _
    exact (Nat.add_le_add_right (cap x) 2).trans (hv x)
  · intro y hy
    have small : (star G y).card < 4 := by
      by_contra! h
      have hh : y∈fullColumns G s := mem_filter.mpr ⟨(mem_filter.mp hy).1,h⟩
      simp [none] at hh
    have := hv y
    omega
  · intro y hy out
    have bound : (star G y).card < 3 := by
      by_contra! h
      exact out (mem_filter.mpr ⟨hy,h⟩)
    have := neighbor_degree G univ y
    have := hv y
    omega
  · exact fun i => (max_le (cap _) (cap _)).trans (he i)

theorem minimum (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (height : 6 ≤ (shoreSet s true).card)
    (low : ∀ x∈shoreSet s true, 2≤(star G x).card) (cap : ∀ x, (star G x).card≤4) :
    mixedChoosable G 6 5 := by
  have count := excess G s bp low cap
  have sub : fullColumns G s ⊆ hard G s := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (by decide : 3≤4).trans (mem_filter.mp hx).2⟩
  have bound := card_le_card sub
  by_cases zero : (fullColumns G s).card = 0
  · intro V E hv he
    exact no_full G s bp width cap (by omega) (card_eq_zero.mp zero) V E hv
      (fun i => (by decide : 4≤5).trans (he i))
  by_cases single : (fullColumns G s).card=1
  · obtain ⟨y,hy⟩ := card_eq_one.mp single
    have mem : y ∈ hard G s := sub (by simp [hy])
    apply BKWTenFourOne.one G s bp width cap y (by rw [card_erase_of_mem mem]; omega)
    intro x hx
    by_contra! big
    have memF : x∈fullColumns G s := mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hx).2).1,big⟩
    rw [hy] at memF
    exact (mem_erase.mp hx).1 (mem_singleton.mp memF)
  obtain ⟨y,z,_,shape⟩ := card_eq_two.mp (by omega : (hard G s).card=2)
  exact BKWTenFourTwo.two G hs s bp width cap y z shape

end MathPapers.Combinatorics.BKWTenFourColumns
