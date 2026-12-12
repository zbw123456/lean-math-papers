import MathPapers.Combinatorics.BKWCubicShores

/-! Colour the edges first on the actual endpoint table. The vertices inherit their individual slack. -/
namespace MathPapers.Combinatorics.BKWCubicThreeFour
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon HMTPartitionLayers MZNCompleteBipartite
variable {n m : ℕ}

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2 ≤ (star G x).card) (cap : ∀ x, (star G x).card ≤ 3)
    (l : (shoreSet s false).card = 3) (r : (shoreSet s true).card = 4) :
    mixedChoosable G 5 3 := by
  classical
  intro V E hv he
  obtain ⟨w,_,hw⟩ := BKWShorePrecolor.local_edges G E ⟨s,bp⟩ (fun e => (max_le (cap _) (cap _)).trans (he e))
  let Z := residual G V w
  let L := shoreSet s false
  let R := shoreSet s true
  let a := L.equivFin.trans (finCongr l)
  let b := R.equivFin.trans (finCongr r)
  let S := fun i : Fin 3 => (Z.get (a.symm i).val).toFinset
  let T := fun j : Fin 4 => (Z.get (b.symm j).val).toFinset
  have residualLow (x) : 5 ≤ (Z.get x).toFinset.card + (star G x).card := (hv x).trans (residual_count G V w x)
  have both (x) : 2 ≤ (Z.get x).toFinset.card := by have := cap x; have := residualLow x; omega
  obtain ⟨p,hp,rest⟩ := BKWCubicShores.degree_profile G s bp low cap l r
  let special : ↥R := ⟨p,hp⟩
  have tr (j) (ne : j ≠ b special) : 3 ≤ (T j).card := by
    have neq : (b.symm j).val ≠ p := by
      intro eq
      have same : b.symm j = special := Subtype.ext eq
      exact ne (by rw [←same,b.apply_symm_apply])
    have := rest _ (b.symm j).property neq
    have h := residualLow (b.symm j).val
    dsimp only [T]
    omega
  obtain ⟨A,left,right⟩ := BKWCubicResidual.three_four S T (b special) (fun _ => both _) (both _) tr
  have choices (x : Fin n) : ∃ z ∈ Z.get x, z ∈ A ↔ s x = false := by
    cases hx : s x with
    | false =>
        let y : ↥L := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
        obtain ⟨z,mem,inA⟩ := left (a y)
        exact ⟨z,by simpa [S,y] using mem,by simp [inA]⟩
    | true =>
        let y : ↥R := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
        obtain ⟨z,mem,out⟩ := right (b y)
        exact ⟨z,by simpa [T,y] using mem,by simp [out]⟩
  choose color mem inside using choices
  let v := Vector.ofFn color
  apply Exists.intro (v,w)
  apply extend_edges G V E v w hw
  refine ⟨fun x => by simpa [v,BKWRegularize.row_get] using mem x,fun x y adj eq => ?_⟩
  have same : color x = color y := by simpa [v,BKWRegularize.row_get] using eq
  have flags : s x=false ↔ s y=false := (inside x).symm.trans (same ▸ inside y)
  have diff := bp x (mem_univ _) y (mem_univ _) adj
  cases hx : s x <;> cases hy : s y <;> simp_all

end MathPapers.Combinatorics.BKWCubicThreeFour
