import MathPapers.Combinatorics.BKWTheoremEight

/-! Compact the endpoints and rows of the current non-isolated subgraph.
Both injections retain the original input order. -/
namespace MathPapers.Combinatorics.BKWNineRestriction
open Finset BKWCut BKWSevenState BKWSevenSurface BKWEightConfigurations
variable {n m : ℕ}

def ids (A : Finset (Fin n)) := (List.finRange n).filter fun x => decide (x∈A)
def size (A : Finset (Fin n)) := (ids A).length
def embed (A : Finset (Fin n)) : Fin (size A) ↪ Fin n :=
  ⟨(ids A).get, fun _ _ h => ((List.nodup_finRange n).filter _).get_inj_iff.mp h⟩

theorem member (A : Finset (Fin n)) (i) : embed A i∈A := by
  have h : embed A i ∈ ids A := List.get_mem ..
  exact of_decide_eq_true (List.mem_filter.mp h).2

def index (A : Finset (Fin n)) (x) (hx : x∈A) : Fin (size A) :=
  ⟨(ids A).idxOf x,List.idxOf_lt_length (by simpa [ids] using hx)⟩

@[simp]
theorem embed_index (A : Finset (Fin n)) (x) (hx : x∈A) : embed A (index A x hx)=x := List.idxOf_get _

theorem size_le (A : Finset (Fin n)) : size A≤n := (List.length_filter_le ..).trans_eq List.length_finRange

def compact (G : Multi n m) (A : Finset (Fin m)) : Multi (size (support G A)) (size A) where
  first := Vector.ofFn fun e => index _ _ (BKWSevenEuler.ends_support G (member A e) (Or.inl rfl))
  second := Vector.ofFn fun e => index _ _ (BKWSevenEuler.ends_support G (member A e) (Or.inr rfl))
  distinct := by
    intro e eq
    have := congrArg (embed (support G A)) eq
    simp [Vector.get] at this
    exact G.distinct _ this

@[simp]
theorem first (G : Multi n m) (A : Finset (Fin m)) (e) :
    embed (support G A) ((compact G A).first.get e)=G.first.get (embed A e) := by simp [compact,Vector.get]

@[simp]
theorem second (G : Multi n m) (A : Finset (Fin m)) (e) :
    embed (support G A) ((compact G A).second.get e)=G.second.get (embed A e) := by simp [compact,Vector.get]

theorem incident_iff (G : Multi n m) (A : Finset (Fin m)) (x e) :
    incident (compact G A) x e ↔ incident G (embed (support G A) x) (embed A e) := by
  simp only [incident,←first G A e,←second G A e,EmbeddingLike.apply_eq_iff_eq]

theorem mapped_rows (G : Multi n m) (A : Finset (Fin m)) (B : Finset (Fin (size A))) (x) :
    (incidentRows (compact G A) B x).map (embed A)=incidentRows G (B.map (embed A)) (embed (support G A) x) := by
  ext e
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_map.mpr ⟨f,(mem_filter.mp hf).1,rfl⟩,(incident_iff ..).mp (mem_filter.mp hf).2⟩
  · intro h
    obtain ⟨row,inc⟩ := mem_filter.mp h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp row
    exact mem_map.mpr ⟨f,mem_filter.mpr ⟨hf,(incident_iff ..).mpr inc⟩,rfl⟩

theorem mapped_degree (G : Multi n m) (A : Finset (Fin m)) (B : Finset (Fin (size A))) (x) :
    degree G (B.map (embed A)) (embed (support G A) x)=degree (compact G A) B x := by
  simp [degree,←mapped_rows]

theorem map_all (A : Finset (Fin m)) : univ.map (embed A)=A := by
  ext e
  exact ⟨fun h => by obtain ⟨f,_,rfl⟩ := mem_map.mp h; exact member A f,
    fun h => mem_map.mpr ⟨index A e h,mem_univ _,embed_index ..⟩⟩

theorem compact_degree (G : Multi n m) (A : Finset (Fin m)) (x) :
    deg (compact G A) x=degree G A (embed (support G A) x) := by
  change degree (compact G A) univ x=_
  rw [←mapped_degree,map_all]

theorem compact_simple {G : Multi n m} (sg : simple G) (A : Finset (Fin m)) : simple (compact G A) := by
  intro x e he f hf eq
  have lift (i) : embed (support G A) (opposite (compact G A) x i)=opposite G (embed (support G A) x) (embed A i) := by
    simp only [opposite,←first G A i,←second G A i,EmbeddingLike.apply_eq_iff_eq]
    split <;> rfl
  apply (embed A).injective
  apply sg (embed (support G A) x) (mem_filter.mpr ⟨mem_univ _,(incident_iff ..).mp (mem_filter.mp he).2⟩)
    (mem_filter.mpr ⟨mem_univ _,(incident_iff ..).mp (mem_filter.mp hf).2⟩)
  rw [←lift,←lift,eq]

def compact_drawing {G : Multi n m} {χ} (d : Drawing G χ) (A : Finset (Fin m)) : Drawing (compact G A) χ :=
  { vertices := d.vertices, edges := d.edges, regions := d.regions, ambient := d.ambient, cells := d.cells
    v := (embed (support G A)).trans d.v, e := (embed A).trans d.e
    first := fun i => by simpa using d.first (embed A i)
    second := fun i => by simpa using d.second (embed A i) }

end MathPapers.Combinatorics.BKWNineRestriction
