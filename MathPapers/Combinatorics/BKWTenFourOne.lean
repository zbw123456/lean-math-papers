import MathPapers.Combinatorics.BKWTenFourTwo

/-! Reserve the first slot for a full column, padding the other two
slots by arbitrary triples when fewer than two degree-three columns occur. -/
namespace MathPapers.Combinatorics.BKWTenFourOne
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWTwoHighShore MZNCompleteBipartite BKWSectionSevenQuestions BKWDecomposition
open BKWTenFourResidual BKWTenFourPartition
variable {n m : ℕ}

theorem pad (s : Fin n → Bool) (width : (shoreSet s false).card=4)
    (H : Nodes n) (y : Fin n) (few : (H.erase y).card ≤ 2) (Z : Input n ℕ)
    (small : ∀ x, 2 ≤ (Z.get x).toFinset.card)
    (extra : ∀ x ∈ H.erase y, 3 ≤ (Z.get x).toFinset.card) : partitioned s H Z := by
  classical
  let T := H.erase y
  let S := shoreSet s false
  let num := S.equivFin.trans (finCongr width)
  let L (i : Fin 4) := (Z.get (num.symm i).val).toFinset
  let tail (i : Fin 2) := if h : i.val < T.card then (Z.get (T.equivFin.symm ⟨i.val,h⟩).val).toFinset else range 3
  let R : Fin 3 → Finset ℕ := Fin.cons (Z.get y).toFinset tail
  have room (i) : need i ≤ (R i).card := by
    refine Fin.cases (small y) (fun j => ?_) i
    simp only [need, Fin.succ_ne_zero, if_false, R, Fin.cons_succ]
    unfold tail
    split
    · exact extra _ (T.equivFin.symm _).property
    · simp
  obtain ⟨A,left,right⟩ := weighted L R (fun i => small _) room
  refine ⟨A,fun x hx => ?_,fun x hx => ?_⟩
  · simpa only [L, Equiv.symm_apply_apply] using left (num ⟨x,hx⟩)
  · by_cases eq : x=y
    · subst x; exact right 0
    let u : ↥T := ⟨x,mem_erase.mpr ⟨eq,hx⟩⟩
    let q := T.equivFin u
    have read : R (Fin.castLE few q).succ = (Z.get x).toFinset := by
      simp only [R, Fin.cons_succ]
      unfold tail
      rw [dif_pos (show (Fin.castLE few q).val < T.card from q.isLt)]
      change (Z.get (T.equivFin.symm (T.equivFin u)).val).toFinset = _
      rw [Equiv.symm_apply_apply]
    have h := right (Fin.castLE few q).succ
    rw [read] at h
    exact h

theorem one (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (cap : ∀ x, (star G x).card ≤ 4)
    (y : Fin n) (few : ((hard G s).erase y).card ≤ 2)
    (other : ∀ x∈(hard G s).erase y, (star G x).card ≤ 3) : mixedChoosable G 6 5 := by
  intro V E hv he
  obtain ⟨w,_,hw⟩ := BKWShorePrecolor.local_edges G E ⟨s,bp⟩ (fun e =>
    (max_le (cap _) (cap _)).trans ((by decide : 4 ≤ 5).trans (he e)))
  apply finish G s bp V E hv w hw
  apply pad s width _ y few
  · intro x
    have := (hv x).trans (residual_count G V w x)
    have := cap x
    omega
  · intro x hx
    have := (hv x).trans (residual_count G V w x)
    have := other x hx
    omega

end MathPapers.Combinatorics.BKWTenFourOne
