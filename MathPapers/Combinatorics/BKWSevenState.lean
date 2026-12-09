import MathPapers.Combinatorics.BKWSevenPaint

/-! Equation (3) on the current rows, including the vertex uncolouring step. -/
namespace MathPapers.Combinatorics.BKWSevenState
open BKWCut BKWSevenPaint
variable {n m : ℕ}

def edges (S : Active n m) := Finset.univ.filter fun e : Fin m => Sum.inr e ∈ S

def incidentRows (G : Multi n m) (A : Finset (Fin m)) (x) := A.filter (incident G x)

def degree (G : Multi n m) (A : Finset (Fin m)) (x) := (incidentRows G A x).card

def support (G : Multi n m) (A : Finset (Fin m)) := Finset.univ.filter (fun x => 0 < degree G A x)

def held (G : Multi n m) (S : Active n m) : Prop :=
  ∀ e, Sum.inl (G.first.get e) ∈ S → Sum.inl (G.second.get e) ∈ S → Sum.inr e ∈ S

instance (G : Multi n m) (S : Active n m) : Decidable (held G S) := by unfold held; infer_instance

def opposite (G : Multi n m) (x : Fin n) (e : Fin m) :=
  if G.first.get e=x then G.second.get e else G.first.get e

theorem mem_rows (G : Multi n m) (S : Active n m) (x e) :
    e ∈ incidentRows G (edges S) x ↔ Sum.inr e ∈ S ∧ incident G x e := by simp [incidentRows,edges]

theorem vertex_neighbors (G : Multi n m) (S : Active n m) (h : held G S) {x} (hx : Sum.inl x ∈ S) :
    (neighbors G S (.inl x)).card ≤ 2*degree G (edges S) x := by
  let A := incidentRows G (edges S) x
  have sub : neighbors G S (.inl x) ⊆ A.image (fun e => Sum.inl (opposite G x e)) ∪ A.image Sum.inr := by
    intro t ht
    obtain ⟨mem,rel⟩ := Finset.mem_filter.mp ht
    cases t with
    | inr e => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,(mem_rows ..).mpr ⟨mem,rel⟩,rfl⟩)
    | inl y =>
      apply Finset.mem_union_left
      obtain ⟨e,⟨a,b⟩|⟨b,a⟩⟩ := rel
      · subst x; subst y
        exact Finset.mem_image.mpr ⟨e,(mem_rows ..).mpr ⟨h e hx mem,Or.inl rfl⟩,by simp [opposite]⟩
      · subst x; subst y
        exact Finset.mem_image.mpr ⟨e,(mem_rows ..).mpr ⟨h e mem hx,Or.inr rfl⟩,by simp [opposite,G.distinct e]⟩
  have lim := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  exact lim.trans (by unfold degree; change _ ≤ 2*A.card; have a := Finset.card_image_le (s := A) (f := fun e => (Sum.inl (opposite G x e) : Item n m)); have b := Finset.card_image_le (s := A) (f := (Sum.inr : Fin m → Item n m)); omega)

def verticesOn (S : Active n m) (x y : Fin n) : Finset (Item n m) := ({Sum.inl x,Sum.inl y} : Active n m) ∩ S

theorem edge_neighbors (G : Multi n m) (S : Active n m) {e} (he : Sum.inr e ∈ S) :
    (neighbors G S (.inr e)).card + 2 ≤ degree G (edges S) (G.first.get e) +
      degree G (edges S) (G.second.get e) + (verticesOn S (G.first.get e) (G.second.get e)).card := by
  let A := incidentRows G (edges S) (G.first.get e)
  let B := incidentRows G (edges S) (G.second.get e)
  let V := verticesOn S (G.first.get e) (G.second.get e)
  have sub : neighbors G S (.inr e) ⊆ ((A.erase e ∪ B.erase e).image Sum.inr) ∪ V := by
    intro t ht
    obtain ⟨mem,rel⟩ := Finset.mem_filter.mp ht
    cases t with
    | inl x =>
      apply Finset.mem_union_right; apply Finset.mem_inter.mpr
      exact ⟨by rcases rel with rfl|rfl <;> simp,mem⟩
    | inr f =>
      apply Finset.mem_union_left; apply Finset.mem_image.mpr
      refine ⟨f,?_,rfl⟩
      rcases rel with ⟨diff,left|right⟩
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨diff.symm,(mem_rows ..).mpr ⟨mem,left⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨diff.symm,(mem_rows ..).mpr ⟨mem,right⟩⟩)
  have a : e ∈ A := (mem_rows ..).mpr ⟨he,Or.inl rfl⟩
  have b : e ∈ B := (mem_rows ..).mpr ⟨he,Or.inr rfl⟩
  have ca := Finset.card_erase_add_one a
  have cb := Finset.card_erase_add_one b
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have both := (Finset.card_image_le (f := (Sum.inr : Fin m → Item n m)) (s := A.erase e ∪ B.erase e)).trans (Finset.card_union_le ..)
  change _ ≤ A.card + B.card + V.card
  omega

theorem held_vertex (G : Multi n m) (S : Active n m) (h : held G S) (v : Fin n) :
    held G (S.erase (.inl v)) := by
  intro e a b
  exact Finset.mem_erase.mpr ⟨by simp,h e (Finset.mem_of_mem_erase a) (Finset.mem_of_mem_erase b)⟩

theorem held_edge (G : Multi n m) (S : Active n m) (h : held G S) {e x} (inc : incident G x e)
    (miss : Sum.inl x ∉ S) : held G (S.erase (.inr e)) := by
  intro f a b
  have a' := Finset.mem_of_mem_erase a
  have b' := Finset.mem_of_mem_erase b
  refine Finset.mem_erase.mpr ⟨?_,h f a' b'⟩
  intro eq
  have same := Sum.inr.inj eq
  subst f
  rcases inc with rfl|rfl <;> contradiction

theorem other_one (S : Active n m) {x y z : Fin n} (inc : z=x ∨ z=y) (miss : Sum.inl z ∉ S) :
    (verticesOn S x y).card ≤ 1 := by
  rcases inc with rfl|rfl
  · apply (Finset.card_le_card (t := {Sum.inl y}) _).trans (by simp)
    intro a ha
    obtain ⟨mem,hs⟩ := Finset.mem_inter.mp ha
    exact (Finset.mem_insert.mp mem).resolve_left (fun eq => miss (eq ▸ hs))
  · apply (Finset.card_le_card (t := {Sum.inl x}) _).trans (by simp)
    intro a ha
    obtain ⟨mem,hs⟩ := Finset.mem_inter.mp ha
    rcases Finset.mem_insert.mp mem with rfl|eq
    · simp
    · rw [Finset.mem_singleton.mp eq] at hs; contradiction

theorem degree_le (G : Multi n m) (A : Finset (Fin m)) (v) : degree G A v ≤ BKWShannon.maxDegree G :=
  (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))).trans (Finset.le_sup (f := fun x => (star G x).card) (Finset.mem_univ v))

/-- Multiplicities count towards degeneracy. Rows with no incident vertex in
the current support are absent. This edge-subgraph condition ignores isolates. -/
def degenerate (G : Multi n m) (k : ℕ) :=
  ∀ A : Finset (Fin m), A.Nonempty → ∃ x, 0 < degree G A x ∧ degree G A x ≤ k

end MathPapers.Combinatorics.BKWSevenState
