import MathPapers.Combinatorics.BKWMixedDoubleSimple

/-! Extend arbitrary natural-colour lists and read a solution on the first copy. -/
namespace MathPapers.Combinatorics.BKWMixedDoubleLift
open Finset BKWCut BKWNineRestriction BKWRegularize BKWMixedDeficit BKWMixedDouble
  BKWShannon BKWThresholdDrop BKWVertexGraph BKWCoreSets BKWRectangleSubgraphs
  BKWVariableLists BKWTotalColoring BKWSectionSevenQuestions
variable {n m a b : ℕ}

def original (G : Multi n m) (D : ℕ) (e : Fin m) :=
  Fin.castAdd (size (slots G D)) (left m e)

theorem first (G : Multi n m) (D : ℕ) (e) :
    (graph G D).first.get (original G D e) = left n (G.first.get e) := by
  simp only [graph,row_get,original,BKWMixedDouble.labels,left,Fin.addCases_left]

theorem second (G : Multi n m) (D : ℕ) (e) :
    (graph G D).second.get (original G D e) = left n (G.second.get e) := by
  simp only [graph,row_get,original,BKWMixedDouble.labels,left,Fin.addCases_left]

theorem link (G : Multi n m) (D : ℕ) {x y} (h : linked G x y) :
    linked (graph G D) (left n x) (left n y) := by
  obtain ⟨e,he⟩ := h
  refine ⟨original G D e,?_⟩
  rw [first,second]
  simpa only [same_left] using he

theorem hit (G : Multi n m) (D : ℕ) {e f} (h : touch G e f) :
    touch (graph G D) (original G D e) (original G D f) := by
  simpa only [touch,incident,first,second,same_left] using h

def vertices (V : Input n ℕ) : Input (n+n) ℕ :=
  Vector.ofFn (Fin.addCases V.get V.get)

def edges (G : Multi n m) (D b : ℕ) (E : Input m ℕ) :
    Input ((m+m)+size (slots G D)) ℕ :=
  Vector.ofFn (Fin.addCases (Fin.addCases E.get E.get) (fun _ => List.range b))

theorem vertex_room (V : Input n ℕ) (hv : ∀ x, a ≤ (V.get x).toFinset.card) :
    ∀ x, a ≤ ((vertices V).get x).toFinset.card := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) <;>
    simpa only [vertices,row_get,Fin.addCases_left,Fin.addCases_right] using hv x

theorem edge_room (G : Multi n m) (D : ℕ) (E : Input m ℕ) (he : ∀ e, b ≤ (E.get e).toFinset.card) :
    ∀ e, b ≤ ((edges G D b E).get e).toFinset.card := by
  refine Fin.addCases (fun f => ?_) (fun f => ?_)
  · refine Fin.addCases (fun e => ?_) (fun e => ?_) f <;>
      simpa only [edges,row_get,Fin.addCases_left,Fin.addCases_right] using he e
  · simp only [edges,row_get,Fin.addCases_right,List.toFinset_card_of_nodup List.nodup_range,
      List.length_range,le_refl]

def read (G : Multi n m) (D : ℕ)
    (w : Vector ℕ (n+n) × Vector ℕ ((m+m)+size (slots G D))) :=
  (Vector.ofFn fun x => w.1.get (left n x), Vector.ofFn fun e => w.2.get (original G D e))

theorem correct (G : Multi n m) (D b : ℕ) (V : Input n ℕ) (E : Input m ℕ) (w)
    (ok : totalLegal (graph G D) (vertices V) (edges G D b E) w) :
    totalLegal G V E (read G D w) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro x
    simpa only [vertices,read,row_get,left,Fin.addCases_left] using ok.1.1 (left n x)
  · intro x y h
    simpa only [read,row_get] using ok.1.2 _ _ (link G D h)
  · intro e
    simpa only [edges,read,row_get,original,left,Fin.addCases_left] using ok.2.1.1 (original G D e)
  · intro e f h eq
    have same := ok.2.1.2 _ _ (hit G D h) (by simpa only [read,row_get] using eq)
    exact (same_left e f).mp ((Fin.castAdd_injective _ _ ) same)
  · intro e
    simpa only [read,row_get,first,second] using ok.2.2 (original G D e)

theorem restrict (G : Multi n m) (D : ℕ) (ok : mixedChoosable (graph G D) a b) :
    mixedChoosable G a b := by
  intro V E hv he
  obtain ⟨w,good⟩ := ok _ _ (vertex_room V hv) (edge_room G D E he)
  exact ⟨_,correct G D b V E w good⟩

end MathPapers.Combinatorics.BKWMixedDoubleLift
