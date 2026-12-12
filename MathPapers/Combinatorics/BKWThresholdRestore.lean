import MathPapers.Combinatorics.BKWThresholdRoom

/-! Reuse the two-core reinsertion program with the new local budgets. -/
namespace MathPapers.Combinatorics.BKWThresholdRestore
open Finset BKWCut BKWVertexGraph BKWCoreSets BKWCoreLeaf BKWSevenPaint BKWSevenState
  BKWCoreFill BKWThresholdPeel BKWThresholdKernel BKWThresholdRoom
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def Supplies (L : Item n m → List C) (a b : ℕ) :=
  (∀ x, a ≤ (L (.inl x)).toFinset.card) ∧ (∀ e, b ≤ (L (.inr e)).toFinset.card)

theorem scan_correct (G : Multi n m) (L : Item n m → List C) (S : Nodes n) (x) (w : Table n m C)
    {a b} (supply : Supplies L a b) (safe : Safe G a b S x)
    (ok : valid G L (active G (S.erase x)) w) (k) (bound : k ≤ m) :
    valid G L (stage G S x k) (scan G L S x w k) ∧ preserved (active G (S.erase x)) (scan G L S x w k) w := by
  induction k with
  | zero => exact ⟨start_stage G S x ▸ ok,fun _ _ => rfl⟩
  | succ k ih =>
    have left : k < m := by omega
    let e : Fin m := ⟨k,left⟩
    obtain ⟨good,old⟩ := ih left.le
    have step := step_stage G S x e
    change stage G S x (k+1) = _ at step
    by_cases h : addRow G S x e
    · have h' : addRow G S x ⟨k,left⟩ := h
      simp only [scan,dif_pos left,if_pos h']
      rw [step,if_pos h]
      have fresh : Sum.inr e ∉ stage G S x k := by simp [e,h.2.2]
      constructor
      · apply extend _ _ _ _ _ good fresh
        exact lt_of_le_of_lt (edge G S h) ((safe.2 e h).trans_le (supply.2 e))
      · intro j hj
        have ne : j ≠ Sum.inr e := by
          intro eq; subst j
          obtain ⟨a,b⟩ := (edge_active ..).mp hj
          exact h.2.2.elim (fun h => (mem_erase.mp a).1 h.symm) (fun h => (mem_erase.mp b).1 h.symm)
        simpa [fill,lookup,show j ≠ Sum.inr ⟨k,left⟩ from ne] using old j hj
    · have h' : ¬addRow G S x ⟨k,left⟩ := h
      simp only [scan,dif_pos left,if_neg h']
      rw [step,if_neg h]
      exact ⟨good,old⟩

theorem insert_correct (G : Multi n m) (L : Item n m → List C) (S : Nodes n) {x} (hx : x ∈ S)
    (w : Table n m C) {a b} (supply : Supplies L a b) (safe : Safe G a b S x)
    (ok : valid G L (active G (S.erase x)) w) : valid G L (active G S) (addLeaf G L S x w) ∧
      preserved (active G (S.erase x)) (addLeaf G L S x w) w := by
  obtain ⟨good,old⟩ := scan_correct G L S x w supply safe ok m le_rfl
  constructor
  · rw [←finish_stage G S hx]
    apply extend _ _ _ _ _ good (by simp)
    exact lt_of_le_of_lt (vertex G S x) (safe.1.trans_le (supply.1 x))
  · intro j hj
    have ne : j ≠ Sum.inl x := by intro eq; subst j; simp at hj
    simpa [addLeaf,fill,lookup,ne] using old j hj

def restoreOn (G : Multi n m) (a b : ℕ) (L : Item n m → List C) (w : Table n m C) : ℕ → Nodes n → Table n m C
  | 0,_ => w
  | k+1,S => match pick G a b S with
    | none => w
    | some x => addLeaf G L S x (restoreOn G a b L w k (S.erase x))

theorem restoreOn_correct (G : Multi n m) (L : Item n m → List C) (w : Table n m C) {a b}
    (supply : Supplies L a b) (k) (S : Nodes n) (ok : valid G L (active G (reduce G a b k S)) w) :
    valid G L (active G S) (restoreOn G a b L w k S) ∧ preserved (active G (reduce G a b k S)) (restoreOn G a b L w k S) w := by
  induction k generalizing S with
  | zero => exact ⟨ok,fun _ _ => rfl⟩
  | succ k ih =>
    cases h : pick G a b S with
    | none => simp only [reduce,h,restoreOn] at *; exact ⟨ok,fun _ _ => rfl⟩
    | some x =>
      simp only [reduce,h,restoreOn] at ok ⊢
      obtain ⟨hx,leaf⟩ := picked h
      obtain ⟨good,old⟩ := ih _ ok
      obtain ⟨done,keep⟩ := insert_correct G L S hx _ supply leaf good
      exact ⟨done,fun j hj => (keep j (active_mono G (BKWThresholdKernel.subset G k (a := a) (b := b) _) hj)).trans (old j hj)⟩

end MathPapers.Combinatorics.BKWThresholdRestore
