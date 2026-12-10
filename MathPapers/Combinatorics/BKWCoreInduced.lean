import MathPapers.Combinatorics.BKWCoreSets
import MathPapers.Combinatorics.BKWNineRestriction

/-! Induced endpoint tables keep exactly the chosen vertices and all rows internal to them. -/
namespace MathPapers.Combinatorics.BKWCoreInduced
open Finset BKWCut BKWVertexGraph BKWSevenPaint BKWCoreSets BKWNineRestriction BKWVariableLists BKWTotalColoring
variable {n m : ℕ} {C : Type*}

theorem row_ends (G : Multi n m) (S : Nodes n) (e) :
    G.first.get (embed (rows G S) e) ∈ S ∧ G.second.get (embed (rows G S) e) ∈ S :=
  (mem_filter.mp (member (rows G S) e)).2

def induced (G : Multi n m) (S : Nodes n) : Multi (size S) (size (rows G S)) where
  first := Vector.ofFn fun e => index S _ (row_ends G S e).1
  second := Vector.ofFn fun e => index S _ (row_ends G S e).2
  distinct := by
    intro e eq
    have h := congrArg (embed S) eq
    simp [Vector.get] at h
    exact G.distinct _ h

@[simp]
theorem first_end (G : Multi n m) (S : Nodes n) (e) :
    embed S ((induced G S).first.get e) = G.first.get (embed (rows G S) e) := by simp [induced,Vector.get]

@[simp]
theorem second_end (G : Multi n m) (S : Nodes n) (e) :
    embed S ((induced G S).second.get e) = G.second.get (embed (rows G S) e) := by simp [induced,Vector.get]

theorem link_iff (G : Multi n m) (S : Nodes n) (x y) :
    linked (induced G S) x y ↔ linked G (embed S x) (embed S y) := by
  constructor
  · rintro ⟨e,h|h⟩
    · exact ⟨_,Or.inl ⟨(first_end ..).symm.trans (congrArg (embed S) h.1),(second_end ..).symm.trans (congrArg (embed S) h.2)⟩⟩
    · exact ⟨_,Or.inr ⟨(first_end ..).symm.trans (congrArg (embed S) h.1),(second_end ..).symm.trans (congrArg (embed S) h.2)⟩⟩
  · rintro ⟨e,h⟩
    have he : e ∈ rows G S := by rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [rows,a,b,member]
    refine ⟨index _ e he,?_⟩
    apply (or_congr (and_congr (EmbeddingLike.apply_eq_iff_eq (f := embed S)).symm
      (EmbeddingLike.apply_eq_iff_eq (f := embed S)).symm) (and_congr (EmbeddingLike.apply_eq_iff_eq (f := embed S)).symm
      (EmbeddingLike.apply_eq_iff_eq (f := embed S)).symm)).mpr
    simpa only [first_end,second_end,embed_index] using h

theorem incident_equiv (G : Multi n m) (S : Nodes n) (x e) :
    incident (induced G S) x e ↔ incident G (embed S x) (embed (rows G S) e) := by
  simp only [incident,←first_end G S e,←second_end G S e,EmbeddingLike.apply_eq_iff_eq]

theorem touch_equiv (G : Multi n m) (S : Nodes n) (e f) :
    touch (induced G S) e f ↔ touch G (embed (rows G S) e) (embed (rows G S) f) := by
  simp only [touch,incident_equiv,first_end,second_end]

def includeItem (G : Multi n m) (S : Nodes n) : Item (size S) (size (rows G S)) → Item n m :=
  Sum.map (embed S) (embed (rows G S))

theorem conflict_equiv (G : Multi n m) (S : Nodes n) (x y) :
    conflict (induced G S) x y ↔ conflict G (includeItem G S x) (includeItem G S y) := by
  cases x <;> cases y <;> simp [conflict,includeItem,link_iff,incident_equiv,touch_equiv]

def takeInput {k : ℕ} (A : Nodes k) (v : Input k C) : Input (size A) C := Vector.ofFn fun i => v.get (embed A i)

@[simp]
theorem take_get {k : ℕ} (A : Nodes k) (v : Input k C) (i) : (takeInput A v).get i = v.get (embed A i) := by
  simp [takeInput,Vector.get]

def seed (G : Multi n m) (S : Nodes n) (v : Vector C (size S)) (c : Vector C (size (rows G S))) : Table n m C :=
  table (Sum.elim (fun x => if h : x ∈ S then some (v.get (index S x h)) else none)
    (fun e => if h : e ∈ rows G S then some (c.get (index _ e h)) else none))

@[simp]
theorem index_embed (A : Nodes n) (x) : index A (embed A x) (member A x) = x :=
  (embed A).injective (embed_index ..)

theorem seed_get (G : Multi n m) (S : Nodes n) (v : Vector C (size S)) (c : Vector C (size (rows G S))) (i) :
    entry (seed G S v c) (includeItem G S i) = some (Sum.elim v.get c.get i) := by
  cases i <;> simp [seed,includeItem,lookup,member]

theorem index_exists (G : Multi n m) (S : Nodes n) {i} (h : i ∈ active G S) : ∃ j, includeItem G S j = i := by
  cases i with
  | inl v => exact ⟨.inl (index _ _ ((vertex_active ..).mp h)),congrArg Sum.inl (embed_index ..)⟩
  | inr e => exact ⟨.inr (index _ _ (inr_mem_disjSum.mp h)),congrArg Sum.inr (embed_index ..)⟩

theorem legal_on_items (G : Multi n m) (V : Input n C) (E : Input m C) (v : Vector C n) (c : Vector C m)
    (ok : totalLegal G V E (v,c)) : (∀ x, Sum.elim v.get c.get x ∈ lists V E x) ∧
      ∀ x y, conflict G x y → Sum.elim v.get c.get x ≠ Sum.elim v.get c.get y := by
  have inc (e) (x) (h : incident G x e) : c.get e ≠ v.get x := by
    rcases h with rfl|rfl; exact (ok.2.2 _).1; exact (ok.2.2 _).2
  constructor
  · rintro (v|e); exact ok.1.1 _; exact ok.2.1.1 _
  · rintro (x|e) (y|f) rel
    · exact ok.1.2 _ _ rel
    · exact (inc f x rel).symm
    · exact inc e y rel
    · exact fun h => rel.1 (ok.2.1.2 _ _ rel.2 h)

theorem seed_valid (G : Multi n m) (S : Nodes n) (V : Input n C) (E : Input m C) (v c)
    (ok : totalLegal (induced G S) (takeInput S V) (takeInput (rows G S) E) (v,c)) :
    valid G (lists V E) (active G S) (seed G S v c) := by
  obtain ⟨member',proper⟩ := legal_on_items _ _ _ _ _ ok
  constructor
  · intro j hj
    obtain ⟨i,rfl⟩ := index_exists G S hj
    have listed := member' i
    refine ⟨_,?_,seed_get ..⟩
    cases i <;> simpa [lists,includeItem] using listed
  · intro j hj k hk rel
    obtain ⟨i,rfl⟩ := index_exists G S hj
    obtain ⟨l,rfl⟩ := index_exists G S hk
    simp only [seed_get,ne_eq,Option.some.injEq]
    exact proper i l ((conflict_equiv ..).mpr rel)

end MathPapers.Combinatorics.BKWCoreInduced
