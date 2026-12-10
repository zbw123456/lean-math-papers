import MathPapers.Combinatorics.BKWCoreLeaf

/-! Lift a given 2-core colouring without modifying any previously coloured row or vertex. -/
namespace MathPapers.Combinatorics.BKWCoreFill
open Finset BKWCut BKWShannon BKWVertexGraph BKWSevenPaint BKWCoreSets BKWCoreLeaf BKWForestRank
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def scan (G : Multi n m) (L : Item n m → List C) (S : Nodes n) (x : Fin n) (w : Table n m C) : ℕ → Table n m C
  | 0 => w
  | k+1 =>
    let t := scan G L S x w k
    if h : k < m then
      let e : Fin m := ⟨k,h⟩
      if addRow G S x e then fill G L (stage G S x k) (.inr e) t else t
    else t

def addLeaf (G : Multi n m) (L : Item n m → List C) (S : Nodes n) (x) (w : Table n m C) :=
  fill G L (stage G S x m) (.inl x) (scan G L S x w m)

def preserved (A : Active n m) (w' w : Table n m C) := ∀ j ∈ A, entry w' j = entry w j

def supplied (L : Item n m → List C) (D : ℕ) :=
  (∀ x, D+2 ≤ (L (.inl x)).toFinset.card) ∧ (∀ e, D+1 ≤ (L (.inr e)).toFinset.card)

theorem scan_correct (G : Multi n m) (L : Item n m → List C) (S : Nodes n) (x) (w : Table n m C)
    {D} (cap : maxDegree G ≤ D) (supply : supplied L D) (leaf : (nbr G S x).card ≤ 1)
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
        have : (neighbors G (stage G S x k) (.inr e)).card ≤ maxDegree G := edge_room G S leaf h
        have := supply.2 e
        omega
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

theorem addLeaf_correct (G : Multi n m) (L : Item n m → List C) (S : Nodes n) {x} (hx : x ∈ S)
    (w : Table n m C) {D} (cap : maxDegree G ≤ D) (supply : supplied L D) (leaf : (nbr G S x).card ≤ 1)
    (ok : valid G L (active G (S.erase x)) w) : valid G L (active G S) (addLeaf G L S x w) ∧
      preserved (active G (S.erase x)) (addLeaf G L S x w) w := by
  obtain ⟨good,old⟩ := scan_correct G L S x w cap supply leaf ok m le_rfl
  constructor
  · rw [←finish_stage G S hx]
    apply extend _ _ _ _ _ good (by simp)
    have := vertex_room G S leaf
    have := supply.1 x
    omega
  · intro j hj
    have ne : j ≠ Sum.inl x := by intro eq; subst j; simp at hj
    simpa [addLeaf,fill,lookup,ne] using old j hj

def restoreOn (G : Multi n m) (L : Item n m → List C) (w : Table n m C) : ℕ → Nodes n → Table n m C
  | 0,_ => w
  | k+1,S => match leaf? G S with
    | none => w
    | some x => addLeaf G L S x (restoreOn G L w k (S.erase x))

theorem restoreOn_correct (G : Multi n m) (L : Item n m → List C) (w : Table n m C) {D}
    (cap : maxDegree G ≤ D) (supply : supplied L D) (k) (S : Nodes n) (ok : valid G L (active G (coreOn G k S)) w) :
    valid G L (active G S) (restoreOn G L w k S) ∧ preserved (active G (coreOn G k S)) (restoreOn G L w k S) w := by
  induction k generalizing S with
  | zero => exact ⟨ok,fun _ _ => rfl⟩
  | succ k ih =>
    cases h : leaf? G S with
    | none => simp only [coreOn,h,restoreOn] at *; exact ⟨ok,fun _ _ => rfl⟩
    | some x =>
      simp only [coreOn,h,restoreOn] at ok ⊢
      obtain ⟨hx,leaf⟩ := picked h
      obtain ⟨good,old⟩ := ih _ ok
      obtain ⟨done,keep⟩ := addLeaf_correct G L S hx _ cap supply leaf good
      exact ⟨done,fun j hj => (keep j (active_mono G (coreOn_subset ..) hj)).trans (old j hj)⟩

end MathPapers.Combinatorics.BKWCoreFill
