import MathPapers.Combinatorics.BKWFourDisjointPacking

namespace MathPapers.Combinatorics.BKWFourDisjointBlock
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
def paletteAt (G : Multi n m) (V : Input n ℕ) (w : Vector ℕ m) (v) := ((residual G V w).get v).toFinset

theorem two (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ) (hv : budget G s V)
    (w : Vector ℕ m) (v) : 2≤(paletteAt G V w v).card := by
  have := (base G s V hv v).trans (residual_count G V w v)
  unfold paletteAt
  omega

theorem sub_list (G : Multi n m) (V : Input n ℕ) (w : Vector ℕ m) (v) :
    paletteAt G V w v ⊆ (V.get v).toFinset := fun _ h => List.mem_toFinset.mpr
      ((residual_mem ..).mp (List.mem_toFinset.mp h)).1

theorem blocker (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (bad : ¬∃ t, totalLegal G V E t) (w : Vector ℕ m) (hw : coloring G E w)
    (right : Fin n → ℕ) (right_ok : ∀ y∈hard G s, right y∈paletteAt G V w y) :
    ∃ x∈shoreSet s false, paletteAt G V w x⊆(nbr G (hard G s) x).image right := by
  classical
  by_contra! h
  let H := hard G s
  let pal := paletteAt G V w
  have pickLeft (x) (hx : s x=false) : ∃ c∈pal x, ∀ y∈nbr G H x, c≠right y := by
    obtain ⟨c,hc,out⟩ := not_subset.mp (h x (mem_filter.mpr ⟨mem_univ _,hx⟩))
    exact ⟨c,hc,fun y hy eq => out (mem_image.mpr ⟨y,hy,eq.symm⟩)⟩
  suffices ∃ v, vertexLegal G (residual G V w) v by
    obtain ⟨v,hv'⟩ := this
    exact bad ⟨(v,w),extend_edges G V E v w hw hv'⟩
  let left (x) := if hx : s x=false then (pickLeft x hx).choose else 0
  have left_ok (x) (hx : s x=false) : left x ∈ pal x ∧ ∀ y∈nbr G H x, left x ≠ right y := by
    simpa [left,hx] using (pickLeft x hx).choose_spec
  have pickLast (x) (hx : s x=true) (out : x∉H) : ∃ c∈pal x, ∀ y∈nbr G univ x, c≠left y :=
    BKWTwoHighShore.unused _ _ left (greedy G s V hv w x (mem_filter.mpr ⟨mem_univ _,hx⟩) out)
  let color (x) := if hx : s x=false then left x else if hh : x∈H then right x else
    (pickLast x (by cases h : s x <;> simp_all) hh).choose
  have onLeft (x) (hx : s x=false) : color x = left x := by simp [color,hx]
  have onHard (x) (hx : x∈H) : color x = right x := by
    have side := (mem_filter.mp (mem_filter.mp hx).1).2
    have v : s x=true := side
    simp [color,v,hx]
  have onLast (x) (hx : s x=true) (hh : x∉H) : color x∈pal x ∧ ∀ y∈nbr G univ x, color x≠left y := by
    simpa [color,hx,hh] using (pickLast x hx hh).choose_spec
  have proper (x y) (hx : s x=false) (hy : s y=true) (edge : linked G x y) : color x≠color y := by
    rw [onLeft x hx]
    by_cases hh : y∈H
    · rw [onHard y hh]
      exact (left_ok x hx).2 y (mem_filter.mpr ⟨hh,edge⟩)
    · exact ((onLast y hy hh).2 x (mem_filter.mpr ⟨mem_univ _,BKWVertexGraph.swap G edge⟩)).symm
  refine ⟨Vector.ofFn color,?_,?_⟩
  · intro x
    simp only [BKWRegularize.row_get]
    apply List.mem_toFinset.mp
    cases hx : s x with
    | false => rw [onLeft x hx]; exact (left_ok x hx).1
    | true =>
      by_cases hh : x∈H
      · rw [onHard x hh]; exact right_ok x hh
      · exact (onLast x hx hh).1
  · intro x y adj
    simp only [BKWRegularize.row_get]
    have diff := bp x (mem_univ _) y (mem_univ _) adj
    change color x ≠ color y
    cases hx : s x <;> cases hy : s y
    · exact False.elim (diff (hx.trans hy.symm))
    · exact proper x y hx hy adj
    · exact Ne.symm (proper y x hy hx (swap G adj))
    · exact False.elim (diff (hx.trans hy.symm))


end MathPapers.Combinatorics.BKWFourDisjointBlock
