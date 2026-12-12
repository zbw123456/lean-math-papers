import MathPapers.Combinatorics.BKWThresholdKernel

/-! Neighbour budgets throughout a masked row scan. -/
namespace MathPapers.Combinatorics.BKWThresholdRoom
open Finset BKWCut BKWVertexGraph BKWCoreSets BKWCoreLeaf BKWSevenPaint BKWSevenState
  BKWThresholdPeel
variable {n m : ℕ}

theorem mem_rows (G : Multi n m) (S : Nodes n) (x e) :
    e ∈ atVertex G S x ↔ addRow G S x e := by
  simp [atVertex,incidentRows,rows,addRow,and_assoc]

theorem vertex (G : Multi n m) (S : Nodes n) (x) :
    (neighbors G (stage G S x m) (.inl x)).card ≤ (nbr G S x).card + (atVertex G S x).card := by
  have sub : neighbors G (stage G S x m) (.inl x) ⊆ (nbr G S x).disjSum (atVertex G S x) := by
    rintro (v|e) h
    · obtain ⟨hv,link⟩ := mem_filter.mp h
      exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨((stage_vertex ..).mp hv).2,link⟩)
    · obtain ⟨he,inc⟩ := mem_filter.mp h
      obtain ⟨⟨a,b⟩,_⟩ := (stage_edge ..).mp he
      exact inr_mem_disjSum.mpr ((mem_rows G S x e).mpr ⟨a,b,inc⟩)
  exact (card_le_card sub).trans_eq (card_disjSum ..)

theorem in_pair (G : Multi n m) (S : Nodes n) {x e} (h : addRow G S x e) :
    e ∈ pair G S e :=
  mem_union_left _ ((mem_rows G ..).mpr ⟨h.1,h.2.1,Or.inl rfl⟩)

theorem edge (G : Multi n m) (S : Nodes n) {x e} (h : addRow G S x e) :
    (neighbors G (stage G S x e.val) (.inr e)).card ≤ (pair G S e).card := by
  let y := opposite G x e
  let A := (pair G S e).erase e
  have sub : neighbors G (stage G S x e.val) (.inr e) ⊆ insert (.inl y) (A.image Sum.inr) := by
    rintro (v|f) hj
    · obtain ⟨hv,hit⟩ := mem_filter.mp hj
      have ne := ((stage_vertex ..).mp hv).1
      change incident G v e at hit
      have inc := h.2.2
      have eq : v=y := by unfold y opposite; unfold incident at hit inc; aesop
      exact eq ▸ mem_insert_self _ _
    · obtain ⟨hf,meet⟩ := mem_filter.mp hj
      obtain ⟨ne,touch⟩ := (show e ≠ f ∧ BKWCut.touch G e f from meet)
      obtain ⟨⟨a,b⟩,_⟩ := (stage_edge ..).mp hf
      refine mem_insert_of_mem (mem_image.mpr ⟨f,mem_erase.mpr ⟨ne.symm,?_⟩,rfl⟩)
      rcases touch with hit|hit
      · exact mem_union_left _ ((mem_rows G ..).mpr ⟨a,b,hit⟩)
      · exact mem_union_right _ ((mem_rows G ..).mpr ⟨a,b,hit⟩)
  have size : A.card+1 = (pair G S e).card := card_erase_add_one (in_pair G S h)
  exact (card_le_card sub).trans ((card_insert_le ..).trans ((Nat.succ_le_succ card_image_le).trans_eq size))

end MathPapers.Combinatorics.BKWThresholdRoom
