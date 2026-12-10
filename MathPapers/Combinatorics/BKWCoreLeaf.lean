import MathPapers.Combinatorics.BKWCoreSets
import MathPapers.Combinatorics.BKWSevenAlternator

/-! Reinsert a vertex with at most one surviving neighbour. Process its parallel rows separately. -/
namespace MathPapers.Combinatorics.BKWCoreLeaf
open Finset BKWCut BKWShannon BKWVertexGraph BKWSevenPaint BKWCoreSets BKWSevenState
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def stage (G : Multi n m) (S : Nodes n) (x : Fin n) (k : ℕ) : Active n m :=
  (S.erase x).disjSum ((rows G S).filter fun e => ¬incident G x e ∨ e.val < k)

@[simp]
theorem stage_vertex (G : Multi n m) (S : Nodes n) (x v : Fin n) (k) :
    Sum.inl v ∈ stage G S x k ↔ v ≠ x ∧ v ∈ S := by simp [stage]

@[simp]
theorem stage_edge (G : Multi n m) (S : Nodes n) (x : Fin n) (e : Fin m) (k) :
    Sum.inr e ∈ stage G S x k ↔ (G.first.get e ∈ S ∧ G.second.get e ∈ S) ∧ (¬incident G x e ∨ e.val < k) := by
  simp [stage,rows]

theorem start_stage (G : Multi n m) (S : Nodes n) (x) : stage G S x 0 = active G (S.erase x) := by
  ext (v|e) <;> simp only [stage_vertex,vertex_active,mem_erase,stage_edge,edge_active,incident,Nat.not_lt_zero,or_false]; aesop

theorem finish_stage (G : Multi n m) (S : Nodes n) {x} (hx : x ∈ S) :
    insert (Sum.inl x) (stage G S x m) = active G S := by
  ext (v|e)
  · by_cases h : v=x
    · subst v; simp [hx]
    · simp [h]
  · simp [e.isLt]

def addRow (G : Multi n m) (S : Nodes n) (x) (e : Fin m) :=
  G.first.get e ∈ S ∧ G.second.get e ∈ S ∧ incident G x e

instance (G : Multi n m) (S : Nodes n) (x e) : Decidable (addRow G S x e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem step_stage (G : Multi n m) (S : Nodes n) (x) (e : Fin m) :
    stage G S x (e.val+1) = if addRow G S x e then insert (.inr e) (stage G S x e.val) else stage G S x e.val := by
  split <;> rename_i h
  · ext (v|f)
    · simp
    · simp only [mem_insert,Sum.inr.injEq,stage_edge]
      unfold addRow at h
      by_cases eq : f=e
      · subst f; simp [h.1,h.2.1]
      · have : f.val ≠ e.val := fun hh => eq (Fin.ext hh)
        have same : f.val < e.val+1 ↔ f.val < e.val := by omega
        simp [eq,same]
  · ext (v|f)
    · simp
    · simp only [stage_edge]
      by_cases eq : f=e
      · subst f; unfold addRow at h; aesop
      · have : f.val ≠ e.val := fun hh => eq (Fin.ext hh)
        have same : f.val < e.val+1 ↔ f.val < e.val := by omega
        simp [same]

theorem other_mem (G : Multi n m) {S : Nodes n} {x e} (h : addRow G S x e) : opposite G x e ∈ nbr G S x := by
  apply mem_filter.mpr
  rcases BKWSevenAlternator.ends G h.2.2 with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨b ▸ h.2.1,e,Or.inl ⟨a.symm,b.symm⟩⟩
  · exact ⟨b ▸ h.1,e,Or.inr ⟨b.symm,a.symm⟩⟩

theorem edge_room (G : Multi n m) (S : Nodes n) {x} (leaf : (nbr G S x).card ≤ 1) {e}
    (h : addRow G S x e) : (neighbors G (stage G S x e.val) (.inr e)).card ≤ maxDegree G := by
  let y := opposite G x e
  let A := (star G y).erase e
  have hy : incident G y e := (BKWSevenAlternator.reverse_end G h.2.2).1
  have ends := BKWSevenAlternator.ends G h.2.2
  have sub : neighbors G (stage G S x e.val) (.inr e) ⊆ insert (.inl y) (A.image Sum.inr) := by
    intro j hj
    obtain ⟨hj,rel⟩ := mem_filter.mp hj
    cases j with
    | inl v =>
      have ne := (stage_vertex ..).mp hj |>.1
      change incident G v e at rel
      have eq : v=y := by unfold y; unfold incident at rel; aesop
      exact eq ▸ mem_insert_self _ _
    | inr f =>
      obtain ⟨ne,meet⟩ := rel
      obtain ⟨⟨fs,ss⟩,_⟩ := (stage_edge ..).mp hj
      have hit : incident G x f ∨ incident G y f := by unfold y; unfold touch at meet; aesop
      have inc : incident G y f := by
        rcases hit with hit|hit
        · have eq := card_le_one.mp leaf _ (other_mem G h) _ (other_mem G ⟨fs,ss,hit⟩)
          change incident G (opposite G x e) f
          rw [eq]
          exact (BKWSevenAlternator.reverse_end G hit).1
        · exact hit
      exact mem_insert_of_mem (mem_image.mpr ⟨f,mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨mem_univ _,inc⟩⟩,rfl⟩)
  have he : e ∈ star G y := mem_filter.mpr ⟨mem_univ _,hy⟩
  calc _ ≤ (insert (Sum.inl y) (A.image Sum.inr)).card := card_le_card sub
       _ ≤ (A.image (Sum.inr : Fin m → Item n m)).card+1 := card_insert_le ..
       _ ≤ A.card+1 := Nat.add_le_add_right card_image_le 1
       _ = (star G y).card := card_erase_add_one he
       _ ≤ maxDegree G := le_sup (f := fun z => (star G z).card) (mem_univ y)

theorem vertex_room (G : Multi n m) (S : Nodes n) {x} (leaf : (nbr G S x).card ≤ 1) :
    (neighbors G (stage G S x m) (.inl x)).card ≤ maxDegree G+1 := by
  have sub : neighbors G (stage G S x m) (.inl x) ⊆ (nbr G S x).disjSum (star G x) := by
    intro j hj
    obtain ⟨hj,rel⟩ := mem_filter.mp hj
    cases j with
    | inl v => exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨((stage_vertex ..).mp hj).2,rel⟩)
    | inr f => exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,rel⟩)
  have bound := card_le_card sub
  rw [card_disjSum] at bound
  have : (star G x).card ≤ maxDegree G := le_sup (f := fun z => (star G z).card) (mem_univ x)
  omega

end MathPapers.Combinatorics.BKWCoreLeaf
