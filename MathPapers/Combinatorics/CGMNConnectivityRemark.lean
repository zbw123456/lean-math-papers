import MathPapers.Combinatorics.CGMNConnectivityBlocks
import MathPapers.Combinatorics.CGMNConnectivityCore

/-! CGMN, remark following Theorem 2 (p. 3). The standard order
condition is strict: a k-connected graph has at least k+1 vertices.
After deleting fewer than k vertices from the replacement, delete
the touched blocks in the base and apply the surviving-block lemma. -/
namespace MathPapers.Combinatorics.CGMNConnectivityRemark

open Finset BKWCut BKWVertexGraph CGMNReplacement
open CGMNConnectivityCore CGMNConnectivityPorts
variable {b m t : ℕ}

def VertexConnected (G : Multi b m) (k : ℕ) :=
  k < b ∧ ∀ D : Nodes b, D.card < k → connected G (univ \ D)

theorem zero_connected (G : Multi b m) : VertexConnected G 0 ↔ 0 < b := by
  simp [VertexConnected]

theorem one_connected (G : Multi b m) : VertexConnected G 1 ↔ 1 < b ∧ connected G univ := by
  constructor
  · intro h
    exact ⟨h.1,by simpa using h.2 ∅ (by simp)⟩
  · rintro ⟨size,conn⟩
    refine ⟨size,fun D h => ?_⟩
    have eq : D = ∅ := card_eq_zero.mp (by omega)
    simpa [eq] using conn

theorem replacement_connectivity (G : Multi b m) (s : Numbering G t)
    (simple : BKWSevenSurface.simple G) (ht : 2 ≤ t) (k : ℕ) (kt : k ≤ t)
    (base : VertexConnected G k) : VertexConnected (graph G s) k := by
  classical
  constructor
  · rw [CGMNReplacementDegrees.vertex_count]
    exact base.1.trans_le (Nat.le_mul_of_pos_left b (by omega))
  · intro D small
    let ids := Fintype.equivFin (Vertex b t)
    let removed := D.map ids.symm.toEmbedding
    have mem (v : Vertex b t) : v ∈ removed ↔ ids v ∈ D := by
      simp [removed]
    have count : removed.card = D.card := card_map _
    have less : (damaged removed).card < k :=
      (card_image_le.trans_eq count).trans_lt small
    have core := base.2 (damaged removed) less
    apply (connected_iff_edges ..).2
    intro c ends u hu v hv
    have available (w : Vertex b t) (h : w ∉ removed) : ids w ∈ univ \ D :=
      mem_sdiff.mpr ⟨mem_univ _,fun hd => h ((mem w).mpr hd)⟩
    have respects (e : Edge b m t) (h1 : start G s e ∉ removed) (h2 : stop G s e ∉ removed) :
        c (ids (start G s e)) = c (ids (stop G s e)) := by
      have step := ends (Fintype.equivFin _ e)
      rw [first_edge,second_edge] at step
      exact step (available _ h1) (available _ h2)
    have decode {i} (survives : i ∈ univ \ D) : ids.symm i ∉ removed := by
      intro h
      exact (mem_sdiff.mp survives).2 (ids.apply_symm_apply i ▸ (mem _).mp h)
    have eq := CGMNConnectivityBlocks.surviving_constant G s simple ht removed
      (count ▸ small.trans_le kt) core (fun w => c (ids w)) respects (decode hu) (decode hv)
    simpa only [Equiv.apply_symm_apply] using eq

end MathPapers.Combinatorics.CGMNConnectivityRemark
