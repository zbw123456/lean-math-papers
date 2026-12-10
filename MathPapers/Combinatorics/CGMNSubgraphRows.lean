import MathPapers.Combinatorics.CGMNPartialTrace
import MathPapers.Combinatorics.CGMNTheoremTwo

/-! Vertex and edge subsets of a CGMN replacement, encoded as a new pair
of endpoint vectors. Vertices may be isolated. Lists on the new vectors
are read back at their original vertex and edge names. -/
namespace MathPapers.Combinatorics.CGMNSubgraphRows

open Finset BKWCut CGMNReplacement CGMNBlockTransfer BKWTotalColoring BKWVariableLists
variable {b m t : ℕ} {G : Multi b m} {s : Numbering G t}

structure Part (G : Multi b m) (s : Numbering G t) where
  vertices : Finset (Vertex b t)
  edges : Finset (Edge b m t)
  first : ∀ e ∈ edges, start G s e ∈ vertices
  second : ∀ e ∈ edges, stop G s e ∈ vertices

noncomputable def codes {α : Type*} (A : Finset α) : ↥A ≃ Fin A.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe A)

noncomputable abbrev idOf {α : Type*} (A : Finset α) (v : α) (h : v ∈ A) := codes A ⟨v,h⟩
noncomputable abbrev value {α : Type*} (A : Finset α) (i : Fin A.card) := ((codes A).symm i).val

theorem id_inj {α : Type*} {A : Finset α} {x y : α} {hx : x ∈ A} {hy : y ∈ A}
    (h : idOf A x hx = idOf A y hy) : x = y := congrArg Subtype.val ((codes A).injective h)

noncomputable def rows (S : Part G s) : Multi S.vertices.card S.edges.card where
  first := Vector.ofFn fun e =>
    idOf _ _ (S.first _ ((codes S.edges).symm e).property)
  second := Vector.ofFn fun e =>
    idOf _ _ (S.second _ ((codes S.edges).symm e).property)
  distinct := by
    intro e eq
    simp only [BKWRegularize.row_get] at eq
    have ne := (graph G s).distinct (Fintype.equivFin (Edge b m t) (value _ e))
    rw [first_edge,second_edge] at ne
    exact ne (congrArg _ (id_inj eq))

theorem first_row (S : Part G s) (e) (he : e ∈ S.edges) :
    (rows S).first.get (idOf _ e he) = idOf _ _ (S.first e he) := by
  simp [rows,BKWRegularize.row_get,idOf]

theorem second_row (S : Part G s) (e) (he : e ∈ S.edges) :
    (rows S).second.get (idOf _ e he) = idOf _ _ (S.second e he) := by
  simp [rows,BKWRegularize.row_get,idOf]

noncomputable def lists {α : Type*} (A : Finset α) (L : α → Finset ℕ) : Input A.card ℕ :=
  Vector.ofFn fun i => (L (value A i)).toList

theorem get_list {α : Type*} (A : Finset α) (L : α → Finset ℕ) (x) (hx : x ∈ A) :
    ((lists A L).get (idOf A x hx)).toFinset = L x := by
  simp only [lists,BKWRegularize.row_get,value,idOf,Equiv.symm_apply_apply,toList_toFinset]

theorem list_size {α : Type*} (A : Finset α) (L : α → Finset ℕ) (k) (size : ∀ x ∈ A, (L x).card = k)
    (i : Fin A.card) : ((lists A L).get i).toFinset.card = k := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := (codes A).surjective i
  exact (get_list A L x hx) ▸ size x hx

structure Paint (S : Part G s) (L : Vertex b t → Finset ℕ) (E : Edge b m t → Finset ℕ) where
  v : ∀ x, x ∈ S.vertices → ℕ
  w : ∀ e, e ∈ S.edges → ℕ
  vm : ∀ x hx, v x hx ∈ L x
  wm : ∀ e he, w e he ∈ E e
  adjacent : ∀ e he, v _ (S.first e he) ≠ v _ (S.second e he)
  incident : ∀ x hx e he, atVertex G s x e → w e he ≠ v x hx
  star : ∀ x e he f hf, atVertex G s x e → atVertex G s x f → w e he = w f hf → e = f

theorem read_from (S : Part G s) (L : Vertex b t → Finset ℕ) (E : Edge b m t → Finset ℕ)
    {V : Input S.vertices.card ℕ} {F : Input S.edges.card ℕ}
    (vl : ∀ x hx, (V.get (idOf S.vertices x hx)).toFinset = L x)
    (el : ∀ e he, (F.get (idOf S.edges e he)).toFinset = E e)
    {z} (ok : totalLegal (rows S) V F z) : Nonempty (Paint S L E) := by
  let v := fun x hx => z.1.get (idOf S.vertices x hx)
  let w := fun e he => z.2.get (idOf S.edges e he)
  refine ⟨⟨v,w,fun x hx => ?_,fun e he => ?_,fun e he => ?_,fun x hx e he inc => ?_,
    fun x e he f hf ae af eq => ?_⟩⟩
  · rw [←vl x hx]
    exact List.mem_toFinset.mpr (ok.1.1 _)
  · rw [←el e he]
    exact List.mem_toFinset.mpr (ok.2.1.1 _)
  · exact ok.1.2 _ _ ⟨idOf _ e he,Or.inl ⟨first_row S e he,second_row S e he⟩⟩
  · have ends := ok.2.2 (idOf _ e he)
    rw [first_row,second_row] at ends
    rcases inc with rfl | rfl
    · exact ends.1
    · exact ends.2
  · apply id_inj (ok.2.1.2 _ _ ?_ eq)
    simp only [touch,BKWCut.incident,first_row,second_row,idOf,Equiv.apply_eq_iff_eq,Subtype.mk.injEq]
    rcases ae with a | a <;> rcases af with h | h <;> subst x <;> tauto

theorem read (S : Part G s) (L : Vertex b t → Finset ℕ) (E : Edge b m t → Finset ℕ)
    {z} (ok : totalLegal (rows S) (lists S.vertices L) (lists S.edges E) z) : Nonempty (Paint S L E) :=
  read_from S L E (get_list S.vertices L) (get_list S.edges E) ok

end MathPapers.Combinatorics.CGMNSubgraphRows
