import MathPapers.Combinatorics.BKWThreeBankVolume

namespace MathPapers.Combinatorics.BKWThreeBankResidual
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume

theorem hits_of_extra (X Y : Nodes n) (Z : Input n ℕ) (a : X.card=3) (b : Y.card=3)
    (two : ∀ i, 2≤(Z.get i).toFinset.card)
    (t) (ht : t∈X ∨ t∈Y) (large : 3≤(Z.get t).toFinset.card) :
    ∃ A : Finset ℕ, (∀ x∈X, ∃ z ∈ (Z.get x).toFinset, z ∈ A) ∧
      ∀ y∈Y, ∃ z ∈ (Z.get y).toFinset, z ∉ A := by
  let u := X.equivFin.trans (finCongr a)
  let v := Y.equivFin.trans (finCongr b)
  let L (i) := (Z.get (u.symm i).val).toFinset
  let R (i) := (Z.get (v.symm i).val).toFinset
  have good : hits L R := by
    rcases ht with h|h
    · exact HMTPartitionLayers.swap R L (BKWThreeBankSplit.split R L (fun _ => two _)
        (fun _ => two _) (u ⟨t,h⟩) (by simpa [L] using large))
    · exact BKWThreeBankSplit.split L R (fun _ => two _) (fun _ => two _) (v ⟨t,h⟩)
        (by simpa [R] using large)
  obtain ⟨A,left,right⟩ := good
  exact ⟨A,fun x hx => by simpa [L] using left (u ⟨x,hx⟩),fun y hy => by simpa [R] using right (v ⟨y,hy⟩)⟩

theorem complete (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (w : Vector ℕ m) (hw : coloring G E w)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (width : (shoreSet s false).card=3) (num : (hard G s).card=3)
    (t) (ht : t∈shoreSet s false ∨ t∈hard G s)
    (large : 3≤((residual G V w).get t).toFinset.card) : ∃ z, totalLegal G V E z := by
  classical
  let S := shoreSet s false
  let Z := residual G V w
  let lists x := (Z.get x).toFinset
  have two (i) : 2≤(lists i).card := by
    have := (hv i).trans (residual_count G V w i)
    have := degree_le_max G i
    unfold lists Z
    omega
  obtain ⟨A,pick,right⟩ := hits_of_extra S (hard G s) Z width num two t ht large
  have slack (y) (hy : s y=true) (out : y∉hard G s) : (nbr G univ y).card<(lists y).card := by
    have h : ¬maxDegree G+2≤(star G y).card+(nbr G univ y).card :=
      fun c => out (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,c⟩)
    have := (hv y).trans (residual_count G V w y)
    unfold lists Z
    omega
  suffices ∃ v, vertexLegal G Z v by
    obtain ⟨v,hv'⟩ := this
    exact ⟨(v,w),extend_edges G V E v w hw hv'⟩
  let l (x) := if hx : x∈S then (pick x hx).choose else 0
  have lm (x) (hx : x∈S) : l x ∈ lists x ∧ l x∈A := by simpa [l,hx,lists] using (pick x hx).choose_spec
  have chooseRight (y) (hy : s y=true) : ∃ z∈lists y, ∀x∈nbr G univ y, x∈S → z≠l x := by
    by_cases inH : y∈hard G s
    · obtain ⟨z,mem,out⟩ := right y inH
      refine ⟨z,mem,fun x _ hx eq => out (eq ▸ (lm x hx).2)⟩
    · obtain ⟨z,hz,avoid⟩ := BKWTwoHighShore.unused (lists y) _ l (slack y hy inH)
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


end MathPapers.Combinatorics.BKWThreeBankResidual
