import MathPapers.Combinatorics.BKWCoreFill
import MathPapers.Combinatorics.BKWForestBundles

/-! Uniform lists for peeling the simple support. The edge scan and preservation
arguments adapt BKWCoreFill while keeping the original executable definitions. -/
namespace MathPapers.Combinatorics.BKWCrownCoreLeaf
open Finset BKWCut BKWShannon BKWVertexGraph BKWSevenPaint BKWCoreSets BKWCoreLeaf BKWForestRank
open BKWForestBundles BKWCoreFill BKWSevenState
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def Reserve (G : Multi n m) (D : ℕ) := ∀ x y, linked G x y → (bundle G x y).card < D

theorem vertex_bound (G : Multi n m) (S : Nodes n) {x D} (room : Reserve G D)
    (leaf : (nbr G S x).card ≤ 1) : (neighbors G (stage G S x m) (.inl x)).card ≤ D := by
  rcases (nbr G S x).eq_empty_or_nonempty with empty | ⟨y,hy⟩
  · have none (v) (h : v ∈ nbr G S x) : False := by simp [empty] at h
    suffices neighbors G (stage G S x m) (.inl x) = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨hj,rel⟩ := mem_filter.mp hj
    cases j with
    | inl v => exact none v (mem_filter.mpr ⟨((stage_vertex ..).mp hj).2,rel⟩)
    | inr f =>
      obtain ⟨a,b⟩ := ((stage_edge ..).mp hj).1
      exact none _ (other_mem G (e := f) ⟨a,b,rel⟩)
  · have sub : neighbors G (stage G S x m) (.inl x) ⊆ (nbr G S x).disjSum (bundle G x y) := by
      intro j hj
      obtain ⟨hj,rel⟩ := mem_filter.mp hj
      cases j with
      | inl v => exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨((stage_vertex ..).mp hj).2,rel⟩)
      | inr f =>
        obtain ⟨a,b⟩ := ((stage_edge ..).mp hj).1
        have hit : incident G x f := rel
        have eq := card_le_one.mp leaf _ hy _ (other_mem G ⟨a,b,hit⟩)
        refine inr_mem_disjSum.mpr ((mem_bundle G).mpr ⟨hit,?_⟩)
        rw [eq]
        exact (BKWSevenAlternator.reverse_end G hit).1
    have bound := card_le_card sub
    rw [card_disjSum] at bound
    have := room x y (mem_filter.mp hy).2
    omega

theorem scan_edges (G : Multi n m) (L : Item n m → List C) (S : Nodes n) (x) (w : Table n m C)
    {D} (cap : maxDegree G ≤ D) (supply : ∀ e, D+1 ≤ (L (.inr e)).toFinset.card) (leaf : (nbr G S x).card ≤ 1)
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
        have := supply e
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

theorem add_leaf (G : Multi n m) (L : Item n m → List C) (S : Nodes n) {x} (hx : x ∈ S)
    (w : Table n m C) {D} (cap : maxDegree G ≤ D) (room : Reserve G D) (supply : ∀ j, D+1 ≤ (L j).toFinset.card) (leaf : (nbr G S x).card ≤ 1)
    (ok : valid G L (active G (S.erase x)) w) : valid G L (active G S) (addLeaf G L S x w) ∧
      preserved (active G (S.erase x)) (addLeaf G L S x w) w := by
  obtain ⟨good,old⟩ := scan_edges G L S x w cap (fun e => supply (.inr e)) leaf ok m le_rfl
  constructor
  · rw [←finish_stage G S hx]
    apply extend _ _ _ _ _ good (by simp)
    have := vertex_bound G S room leaf
    have := supply (.inl x)
    omega
  · intro j hj
    have ne : j ≠ Sum.inl x := by intro eq; subst j; simp at hj
    simpa [addLeaf,fill,lookup,ne] using old j hj

theorem restore_uniform (G : Multi n m) (L : Item n m → List C) (w : Table n m C) {D}
    (cap : maxDegree G ≤ D) (room : Reserve G D) (supply : ∀ j, D+1 ≤ (L j).toFinset.card) (k) (S : Nodes n) (ok : valid G L (active G (coreOn G k S)) w) :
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
      obtain ⟨done,keep⟩ := add_leaf G L S hx _ cap room supply leaf good
      exact ⟨done,fun j hj => (keep j (active_mono G (coreOn_subset ..) hj)).trans (old j hj)⟩

end MathPapers.Combinatorics.BKWCrownCoreLeaf
