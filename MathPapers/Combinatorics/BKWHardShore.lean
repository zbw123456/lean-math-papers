import MathPapers.Combinatorics.BKWTwoHighShore
import MathPapers.Combinatorics.ACKResidualShore

/-! Use an asymmetric list theorem only on the vertices which cannot
be coloured greedily after the opposite shore. Parallel edges are
allowed throughout this reduction. -/
namespace MathPapers.Combinatorics.BKWHardShore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
variable {n m p q : ℕ}

theorem vertices (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) (H : Nodes n)
    (Z : Input n ℕ) (host : shoreChoosable (shoreSet s false).card H.card p q)
    (hl : ∀ x∈shoreSet s false, p≤(Z.get x).toFinset.card)
    (hh : ∀ y∈H, q≤(Z.get y).toFinset.card)
    (slack : ∀ y∈shoreSet s true, y∉H → (nbr G univ y).card<(Z.get y).toFinset.card) : ∃ v, vertexLegal G Z v := by
  classical
  let S := shoreSet s false
  let lists x := (Z.get x).toFinset
  obtain ⟨A,left,right⟩ := host (fun i => lists (S.equivFin.symm i).val) (fun j => lists (H.equivFin.symm j).val)
    (fun i => hl _ (S.equivFin.symm i).property) (fun j => hh _ (H.equivFin.symm j).property)
  have pick (x) (hx : x∈S) : ∃ z∈lists x, z∈A := by simpa using left (S.equivFin ⟨x,hx⟩)
  let l (x) := if hx : x∈S then (pick x hx).choose else 0
  have lm (x) (hx : x∈S) : l x ∈ lists x ∧ l x∈A := by simpa [l,hx] using (pick x hx).choose_spec
  have chooseRight (y) (hy : s y=true) : ∃ z∈lists y, ∀x∈nbr G univ y, x∈S → z≠l x := by
    by_cases inH : y∈H
    · obtain ⟨z,mem,out⟩ := right (H.equivFin ⟨y,inH⟩)
      refine ⟨z,by simpa using mem,fun x _ hx eq => out (eq ▸ (lm x hx).2)⟩
    · obtain ⟨z,hz,avoid⟩ := BKWTwoHighShore.unused (lists y) _ l (slack y (mem_filter.mpr ⟨mem_univ _,hy⟩) inH)
      exact ⟨z,hz,fun x hx _ => avoid x hx⟩
  let f (x) := if hy : s x=true then (chooseRight x hy).choose else l x
  have onLeft (x) (side : s x=false) : f x=l x := by simp [f,side]
  have onRight (x) (side : s x=true) : f x∈lists x ∧ ∀y∈nbr G univ x, y∈S → f x≠l y := by
    simpa [f,side] using (chooseRight x side).choose_spec
  have proper (x y) (hx : s x=false) (hy : s y=true) (xy : linked G x y) : f x≠f y := by
    rw [onLeft x hx]
    exact ((onRight y hy).2 x (mem_filter.mpr ⟨mem_univ _,swap G xy⟩) (mem_filter.mpr ⟨mem_univ _,hx⟩)).symm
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
    · exact (proper y x hy hx (swap G xy)).symm
    · exact False.elim (diff (hx.trans hy.symm))

theorem local_edges_first (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) (H : Nodes n)
    (V : Input n ℕ) (E : Input m ℕ) (host : shoreChoosable (shoreSet s false).card H.card p q)
    (hl : ∀ x∈shoreSet s false, (star G x).card+p≤(V.get x).toFinset.card)
    (hh : ∀ y∈H, (star G y).card+q≤(V.get y).toFinset.card)
    (hs : ∀ y∈shoreSet s true, y∉H → (star G y).card+(nbr G univ y).card<(V.get y).toFinset.card)
    (he : ∀ e, endpointMax G e≤(E.get e).toFinset.card) : ∃ z, totalLegal G V E z := by
  obtain ⟨w,_,hw⟩ := BKWShorePrecolor.local_edges G E ⟨s,bp⟩ he
  have rem := residual_count G V w
  obtain ⟨v,hv⟩ := vertices G s bp H (residual G V w) host
    (fun x hx => by have := (hl x hx).trans (rem x); omega)
    (fun x hx => by have := (hh x hx).trans (rem x); omega)
    (fun x hx out => by have := (hs x hx out).trans_le (rem x); omega)
  exact ⟨(v,w),extend_edges G V E v w hw hv⟩

end MathPapers.Combinatorics.BKWHardShore
