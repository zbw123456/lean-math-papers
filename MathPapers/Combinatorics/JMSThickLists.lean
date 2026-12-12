import MathPapers.Combinatorics.JMSThickGrid
import Mathlib.Algebra.Group.Fin.Basic

/-! Any single prescribed halfedge can be avoided by any chosen collection
of the other halfedges, if those lists still contain two colours. -/
namespace MathPapers.Combinatorics.JMSThickLists
open Finset JMSCycleTerm JMSCycleWalk JMSCyclePolynomial JMSCycleGrid JMSThickGrid
variable {n : ℕ} {C : Type*}

def shift (a : Site n) := Equiv.addRight (a - JMSThickWalk.one n)

theorem shift_one (a : Site n) : shift a (JMSThickWalk.one n) = a := by
  simp [shift,add_comm]

theorem prev (a i : Site n) :
    (shift a).symm ((finRotate (n+2)).symm i) =
      (finRotate (n+2)).symm ((shift a).symm i) := by
  apply (finRotate (n+2)).injective
  simp only [Equiv.apply_symm_apply,finRotate_succ_apply]
  apply (shift a).injective
  rw [Equiv.apply_symm_apply]
  have commute (b : Site n) : shift a (b+1) = shift a b + 1 := by
    simp [shift,add_right_comm]
  rw [commute,Equiv.apply_symm_apply,←finRotate_succ_apply,Equiv.apply_symm_apply]

theorem at_site (V E H : Site n → Finset C) (a : Site n)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card)
    (one : 1 ≤ (H a).card) (other : ∀ i, i ≠ a → 2 ≤ (H i).card) :
    ∃ f, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f := by
  let r := shift a
  have room (i : Site n) : (if i.val = 1 then 1 else 2) ≤ (H (r i)).card := by
    split
    next hi =>
      have eq : i = JMSThickWalk.one n := Fin.ext hi
      simpa only [r,eq,shift_one] using one
    next hi =>
      apply other
      intro eq
      exact hi (congrArg Fin.val (r.injective (eq.trans (shift_one a).symm)))
  obtain ⟨f,mem,ok⟩ := prescribed (V ∘ r) (E ∘ r) (H ∘ r) (fun i => v (r i))
    (fun i => le_trans (by split <;> decide) (e (r i))) room
  refine ⟨fun p => f (r.symm p.1,p.2),fun i => ?_,fun i => ?_⟩
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using mem (r.symm i)
  · simpa only [r,prev] using ok (r.symm i)

theorem preassigned (V E H : Site n → Finset C) (a : Site n) (c : C)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card)
    (has : c ∈ H a) (other : ∀ i, i ≠ a → 2 ≤ (H i).card) :
    ∃ f, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f ∧ f (a,2) = c := by
  let T (i : Site n) := if i=a then ({c} : Finset C) else H i
  obtain ⟨f,mem,ok⟩ := at_site V E T a v e (by simp [T]) (fun i h => by simpa [T,h] using other i h)
  have hc : f (a,2) = c := by simpa [T] using (mem a).2.2
  refine ⟨f,fun i => ⟨(mem i).1,(mem i).2.1,?_⟩,ok,hc⟩
  by_cases h : i=a
  · simpa [h,hc] using has
  simpa [T,h] using (mem i).2.2

theorem lemma_3_3 (V E H : Site n → Finset C) {a b : Site n} (ne : a ≠ b)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card)
    (ha : 3 ≤ (H a).card) (hb : 3 ≤ (H b).card) (h : ∀ i, 2 ≤ (H i).card) :
    ∃ f, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f ∧ f (a,2) ≠ f (b,2) := by
  classical
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (H a).card by omega)
  let T (i : Site n) := if i=b then (H i).erase c else H i
  have room (i) : 2 ≤ (T i).card := by
    by_cases eq : i=b
    · subst i
      simp only [T,if_pos rfl,card_erase_eq_ite]
      split <;> omega
    simpa [T,eq] using h i
  obtain ⟨f,mem,ok,eq⟩ := preassigned V E T a c v e (by simpa [T,ne] using hc) (fun i _ => room i)
  have diff : f (b,2) ≠ c ∧ f (b,2) ∈ H b := by simpa [T] using (mem b).2.2
  refine ⟨f,fun i => ⟨(mem i).1,(mem i).2.1,?_⟩,ok,by rw [eq]; exact diff.1.symm⟩
  by_cases x : i=b
  · exact x.symm ▸ diff.2
  simpa [T,x] using (mem i).2.2

end MathPapers.Combinatorics.JMSThickLists
