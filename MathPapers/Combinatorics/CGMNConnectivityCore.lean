import MathPapers.Combinatorics.BKWVertexGraph

/-! A cut test for connectivity of a surviving vertex set. A Boolean
labelling that is constant across every surviving edge is constant on
the entire set exactly when that set is connected. -/
namespace MathPapers.Combinatorics.CGMNConnectivityCore

open Finset BKWCut BKWVertexGraph
variable {n m : ℕ}

def IsConstant (S : Nodes n) (c : Fin n → Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, c x = c y

theorem connected_iff (G : Multi n m) (S : Nodes n) : connected G S ↔
    ∀ c : Fin n → Bool, (∀ x ∈ S, ∀ y ∈ S, linked G x y → c x = c y) → IsConstant S c := by
  constructor
  · intro conn c along x hx y hy
    by_contra diff
    let T := S.filter fun z => c z = c x
    have xin : x ∈ T := mem_filter.mpr ⟨hx,rfl⟩
    have yout : y ∉ T := fun h => diff (mem_filter.mp h).2.symm
    obtain ⟨u,hu,v,hv,out,adj⟩ := conn T (filter_subset ..) ⟨x,xin⟩ (fun e => yout (e ▸ hy))
    obtain ⟨us,eq⟩ := mem_filter.mp hu
    exact out (mem_filter.mpr ⟨hv,(along u us v hv adj).symm.trans eq⟩)
  · intro constant T sub ne proper
    by_contra empty
    push_neg at empty
    let c := fun x => decide (x ∈ T)
    have along (x) (hx : x ∈ S) (y) (hy : y ∈ S) (adj : linked G x y) : c x = c y := by
      by_cases xt : x ∈ T <;> by_cases yt : y ∈ T
      · simp [c,xt,yt]
      · exact False.elim (empty x xt y hy yt adj)
      · exact False.elim (empty y yt x hx xt (swap G adj))
      · simp [c,xt,yt]
    obtain ⟨x,hx⟩ := ne
    apply proper (Subset.antisymm sub ?_)
    intro y hy
    have h := constant c along x (sub hx) y hy
    simpa [c,hx] using h

theorem connected_iff_edges (G : Multi n m) (S : Nodes n) : connected G S ↔
    ∀ c : Fin n → Bool, (∀ e, G.first.get e ∈ S → G.second.get e ∈ S →
      c (G.first.get e) = c (G.second.get e)) → IsConstant S c := by
  rw [connected_iff]
  constructor
  · intro all c ends
    apply all c
    rintro x hx y hy ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ends e hx hy
    · exact (ends e hy hx).symm
  · intro all c adj
    exact all c fun e hx hy => adj _ hx _ hy ⟨e,Or.inl ⟨rfl,rfl⟩⟩

example (G : Multi n m) : connected G ∅ :=
  (connected_iff G ∅).2 (by simp [IsConstant])

end MathPapers.Combinatorics.CGMNConnectivityCore
