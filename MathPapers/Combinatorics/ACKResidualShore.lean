import MathPapers.Combinatorics.ACKProductLists
import MathPapers.Combinatorics.BKWBalancedOrder
import MathPapers.Combinatorics.BKWShorePrecolor

/-! Apply an asymmetric vertex-list theorem after BKW's local bipartite
edge algorithm. Shore cardinalities and endpoint edge demands stay local. -/
namespace MathPapers.Combinatorics.ACKResidualShore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
variable {n m p q : ℕ}

theorem vertices (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (R : Input n ℕ) (host : shoreChoosable (shoreSet s false).card (shoreSet s true).card p q)
    (room : ∀ x, (if s x then q else p) ≤ (R.get x).toFinset.card) : ∃ v, vertexLegal G R v := by
  classical
  let L := shoreSet s false
  let T := shoreSet s true
  let u := L.equivFin
  let v := T.equivFin
  obtain ⟨A,left,right⟩ := host (fun i => (R.get (u.symm i).val).toFinset) (fun j => (R.get (v.symm j).val).toFinset)
    (fun i => by have h := (mem_filter.mp (u.symm i).property).2; simpa only [h, Bool.false_eq_true, if_false] using room (u.symm i))
    (fun j => by have h := (mem_filter.mp (v.symm j).property).2; simpa only [h,if_true] using room (v.symm j))
  have choices (x : Fin n) : ∃ z ∈ R.get x, z ∈ A ↔ s x = false := by
    cases hx : s x with
    | false =>
        let y : ↥L := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
        obtain ⟨z,mem,inA⟩ := left (u y)
        exact ⟨z,by simpa [y] using mem,by simp [inA]⟩
    | true =>
        let y : ↥T := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
        obtain ⟨z,mem,out⟩ := right (v y)
        exact ⟨z,by simpa [y] using mem,by simp [out]⟩
  choose color mem inside using choices
  refine ⟨Vector.ofFn color,fun x => by simpa [BKWRegularize.row_get] using mem x,?_⟩
  intro x y adj eq
  have same : color x = color y := by simpa [BKWRegularize.row_get] using eq
  have flags : s x=false ↔ s y=false := (inside x).symm.trans (same ▸ inside y)
  have diff := bp x (mem_univ _) y (mem_univ _) adj
  cases hx : s x <;> cases hy : s y <;> simp_all

theorem edge_first (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (host : shoreChoosable (shoreSet s false).card (shoreSet s true).card p q)
    (hv : ∀ x, (star G x).card + (if s x then q else p) ≤ (V.get x).toFinset.card)
    (he : ∀ e, endpointMax G e ≤ (E.get e).toFinset.card) : ∃ z, totalLegal G V E z := by
  obtain ⟨w,_,hw⟩ := BKWShorePrecolor.local_edges G E ⟨s,bp⟩ he
  obtain ⟨v,hv'⟩ := vertices G s bp (residual G V w) host (fun x => by
    have := (hv x).trans (residual_count G V w x)
    omega)
  exact ⟨(v,w),extend_edges G V E v w hw hv'⟩

theorem mixed (G : Multi n m) (s : Fin n → Bool) (hs : BKWRectangleSubgraphs.simple G)
    (bp : twoColor G univ s) (short : (shoreSet s true).card < 2^(shoreSet s false).card)
    (slack : 2*(shoreSet s false).card ≤ BKWShannon.maxDegree G+2) :
    mixedChoosable G (BKWShannon.maxDegree G+2) (BKWShannon.maxDegree G) := by
  intro V E hv he
  apply edge_first G s bp V E (small_sharp (by decide : 0<2) short)
  · intro x
    cases hx : s x with
    | false =>
        simpa only [Bool.false_eq_true,if_false] using
          (Nat.add_le_add_right (BKWSectionSeven.degree_le_max G x) 2).trans (hv x)
    | true =>
        have d := degree_le_opposite G hs s bp x
        rw [hx] at d
        simp only [Bool.not_true] at d
        simp only [if_true]
        have := hv x
        omega
  · intro e
    exact (max_le (BKWSectionSeven.degree_le_max G _) (BKWSectionSeven.degree_le_max G _)).trans (he e)

end MathPapers.Combinatorics.ACKResidualShore
