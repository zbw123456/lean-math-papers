import MathPapers.Combinatorics.BKWTenFourForce
import MathPapers.Combinatorics.BKWTenFourPairs

/-! A flexible version of the hard-shore reduction, allowing the palette
partition to use the actual residual lists. -/
namespace MathPapers.Combinatorics.BKWTenFourPartition
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWTwoHighShore MZNCompleteBipartite BKWSectionSevenQuestions BKWDecomposition
variable {n m : ℕ}

def partitioned (s : Fin n → Bool) (H : Nodes n) (Z : Input n ℕ) :=
  ∃ A : Finset ℕ, (∀ x∈shoreSet s false, ∃ z∈(Z.get x).toFinset, z∈A) ∧
    ∀ y∈H, ∃ z∈(Z.get y).toFinset, z∉A

theorem vertices (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) (H : Nodes n)
    (Z : Input n ℕ) (good : partitioned s H Z)
    (slack : ∀ y∈shoreSet s true, y∉H → (nbr G univ y).card<(Z.get y).toFinset.card) :
    ∃ v, vertexLegal G Z v := by
  classical
  let S := shoreSet s false
  let lists x := (Z.get x).toFinset
  obtain ⟨A,pick,right⟩ := good
  let l (x) := if hx : x∈S then (pick x hx).choose else 0
  have lm (x) (hx : x∈S) : l x ∈ lists x ∧ l x∈A := by simpa [l,hx,lists] using (pick x hx).choose_spec
  have chooseRight (y) (hy : s y=true) : ∃ z∈lists y, ∀x∈nbr G univ y, x∈S → z≠l x := by
    by_cases inH : y∈H
    · obtain ⟨z,mem,out⟩ := right y inH
      refine ⟨z,mem,fun x _ hx eq => out (eq ▸ (lm x hx).2)⟩
    · obtain ⟨z,hz,avoid⟩ := BKWTwoHighShore.unused (lists y) _ l (slack y (mem_filter.mpr ⟨mem_univ _,hy⟩) inH)
      exact ⟨z,hz,fun x hx _ => avoid x hx⟩
  let f (x) := if hy : s x=true then (chooseRight x hy).choose else l x
  have onLeft (x) (side : s x=false) : f x=l x := by simp [f,side]
  have onRight (x) (side : s x=true) : f x∈lists x ∧ ∀y∈nbr G univ x, y∈S → f x≠l y := by
    simpa [f,side] using (chooseRight x side).choose_spec
  have proper (x y) (hx : s x=false) (hy : s y=true) (xy : linked G x y) : f x≠f y := by
    rw [onLeft x hx]
    exact ((onRight y hy).2 x (mem_filter.mpr ⟨mem_univ _,BKWVertexGraph.swap G xy⟩) (mem_filter.mpr ⟨mem_univ _,hx⟩)).symm
  refine ⟨Vector.ofFn f,?_,?_⟩
  · intro x
    simp only [BKWRegularize.row_get]
    apply List.mem_toFinset.mp
    cases hx : s x with
    | false => rw [onLeft x hx]; exact (lm x (mem_filter.mpr ⟨mem_univ _,hx⟩)).1
    | true => exact (onRight x hx).1
  · intro x y xy
    simp only [BKWRegularize.row_get]
    have diff := bp x (mem_univ _) y (mem_univ _) xy
    cases hx : s x <;> cases hy : s y
    · exact False.elim (diff (hx.trans hy.symm))
    · exact proper x y hx hy xy
    · exact (proper y x hy hx (BKWVertexGraph.swap G xy)).symm
    · exact False.elim (diff (hx.trans hy.symm))

theorem finish (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, 6 ≤ (V.get x).toFinset.card)
    (w : Vector ℕ m) (hw : coloring G E w)
    (good : partitioned s (hard G s) (residual G V w)) : ∃ z, totalLegal G V E z := by
  obtain ⟨v,hv'⟩ := vertices G s bp (hard G s) _ good (by
    intro y hy out
    have d : (star G y).card < 3 := by
      by_contra! h
      exact out (mem_filter.mpr ⟨hy,h⟩)
    have := (hv y).trans (residual_count G V w y)
    have := neighbor_degree G univ y
    omega)
  exact ⟨(v,w),extend_edges G V E v w hw hv'⟩

end MathPapers.Combinatorics.BKWTenFourPartition
