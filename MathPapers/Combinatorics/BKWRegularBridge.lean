import MathPapers.Combinatorics.BKWSixCompletion
import MathPapers.Combinatorics.BKWTutteGadget

/-! Regular completion of a connected bridgeless piece. If the two copies
are separated by a one-edge cut then there was exactly one joining row. -/
namespace MathPapers.Combinatorics.BKWRegularBridge
open BKWCut BKWRegularize BKWSixCompletion BKWTutteGadget BKWVertexGraph
variable {n m : ℕ}

theorem constant_side (G : Multi n m) (con : connected G Finset.univ) (b : Fin n → Bool)
    (zero : crossing G b = 0) (x y) : b x = b y := by
  have empty : cutEdges G b = ∅ := Finset.card_eq_zero.mp zero
  have edgeEq (e) : b (G.first.get e) = b (G.second.get e) := by
    by_contra miss
    have mem : e ∈ cutEdges G b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,miss⟩
    simp [empty] at mem
  let K := Finset.univ.filter (fun z => b z = b x)
  have every := connected_subset G (S := Finset.univ) (K := K) con (fun _ h => h)
    ⟨x,Finset.mem_univ _,by simp [K]⟩ (by
      intro a ha z _ adj
      obtain ⟨e,⟨he,hz⟩ | ⟨he,hz⟩⟩ := adj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrArg b hz.symm).trans ((edgeEq e).symm.trans ((congrArg b he).trans (Finset.mem_filter.mp ha).2))⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrArg b he.symm).trans ((edgeEq e).trans ((congrArg b hz).trans (Finset.mem_filter.mp ha).2))⟩)
  exact (Finset.mem_filter.mp (every (Finset.mem_univ y))).2.symm

theorem crossing_complete (G : Multi n m) (d : Fin n → ℕ) (b : Fin (n+n) → Bool) :
    crossing (complete G d) b = crossing G (b ∘ left n) + crossing G (b ∘ right n) +
      weight (fun i => b (left n ((joins d).get i)) ≠ b (right n ((joins d).get i))) := by
  unfold crossing
  rw [weight_split,weight_split (a := m) (b := m)]
  simp only [complete,endsAt,row_get,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]

theorem complete_oneBridge (G : Multi n m) (con : connected G Finset.univ)
    (free : ∀ b, crossing G b ≠ 1) (d : Fin n → ℕ) : oneBridge (complete G d) := by
  let j := (joins d).length
  let extra := Finset.univ.image (Fin.natAdd (m+m) : Fin j → _)
  let B := if j = 1 then extra else ∅
  refine ⟨B,?_,?_⟩
  · have le : extra.card ≤ j := Finset.card_image_le.trans_eq (by simp)
    by_cases h : j = 1
    · simpa only [B,if_pos h] using le.trans h.le
    · simp [B,h]
  · intro b one
    change crossing (complete G d) b = 1 at one
    rw [crossing_complete] at one
    have fl := free (b ∘ left n)
    have fr := free (b ∘ right n)
    have zl : crossing G (b ∘ left n) = 0 := by omega
    have zr : crossing G (b ∘ right n) = 0 := by omega
    have wt : weight (fun i => b (left n ((joins d).get i)) ≠ b (right n ((joins d).get i))) = 1 := by omega
    unfold weight at wt
    have pos : (Finset.univ.filter (fun i => b (left n ((joins d).get i)) ≠ b (right n ((joins d).get i)))).Nonempty := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i => b (left n ((joins d).get i)) ≠ b (right n ((joins d).get i)))).card)
    obtain ⟨i,hi⟩ := pos
    have di := (Finset.mem_filter.mp hi).2
    have all (t : Fin j) : b (left n ((joins d).get t)) ≠ b (right n ((joins d).get t)) := by
      have l := constant_side G con _ zl ((joins d).get i) ((joins d).get t)
      have r := constant_side G con _ zr ((joins d).get i) ((joins d).get t)
      exact fun eq => di (l.trans (eq.trans r.symm))
    have single : j = 1 := by
      rw [Finset.filter_true_of_mem (fun i _ => all i),Finset.card_univ,Fintype.card_fin] at wt
      exact wt
    intro e
    refine Fin.addCases (fun f => ?_) (fun t => ?_) e
    · refine Fin.addCases (fun f => ?_) (fun f => ?_) f <;> intro he
      · have diff := (Finset.mem_filter.mp he).2
        simp only [complete,row_get,endsAt,Fin.addCases_left] at diff
        exact False.elim (diff (constant_side G con _ zl _ _))
      · have diff := (Finset.mem_filter.mp he).2
        simp only [complete,row_get,endsAt,Fin.addCases_left,Fin.addCases_right] at diff
        exact False.elim (diff (constant_side G con _ zr _ _))
    · intro _
      simp [B,single,extra]

theorem two_factor_completion (G : Multi n m) (D : ℕ) (three : 3 ≤ D)
    (bound : ∀ x, (star G x).card ≤ D) (con : connected G Finset.univ) (free : ∀ b, crossing G b ≠ 1) :
    ∃ T, BKWTuttePorts.factor (complete G (deficit G D)) T :=
  regular_factor _ D three (complete_regular G D bound) (complete_oneBridge G con free _)

end MathPapers.Combinatorics.BKWRegularBridge
