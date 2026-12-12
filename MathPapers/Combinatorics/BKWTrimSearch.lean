import MathPapers.Combinatorics.BKWTrimRows
import MathPapers.Combinatorics.BKWCubicAlgorithm

/-! Executable total-colouring search on capped rows. Its charged work
splits into one linear scan of the original rows and a search whose width
and depth depend only on the caps and graph sizes. -/
namespace MathPapers.Combinatorics.BKWTrimSearch
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWTrimRows BKWCubicChoiceSearch
variable {n m : ℕ}

def prepare {C : Type*} [DecidableEq C] (k : ℕ) (rows : Input n C) := Vector.ofFn (fun x => trim k (rows.get x))

theorem prepared_colors {C : Type*} [DecidableEq C] (k : ℕ) (rows : Input n C) : (prepare k rows).map Row.colors=table k rows := by
  apply Vector.ext
  intro i hi
  simp [prepare,table,Vector.getElem_map,Vector.getElem_ofFn]

def execute (G : Multi n m) (kv ke : ℕ) (V : Input n ℕ) (E : Input m ℕ) : Result (Vector ℕ n × Vector ℕ m) :=
  let vertices := prepare kv V
  let edges := prepare ke E
  let painted := BKWCubicAlgorithm.paint G (vertices.map Row.colors) (edges.map Row.colors)
  ⟨painted.answer.map BKWCubicAlgorithm.decode,
    (∑ x,(vertices.get x).cost)+(∑ e,(edges.get e).cost)+painted.cost⟩

theorem answer (G : Multi n m) (kv ke : ℕ) (V : Input n ℕ) (E : Input m ℕ) :
    (execute G kv ke V E).answer=BKWCubicAlgorithm.solve G (table kv V) (table ke E) := by
  simp [execute,prepared_colors,BKWCubicAlgorithm.solve]

theorem lift_legal {C : Type*} [DecidableEq C] (G : Multi n m) (kv ke : ℕ) (V : Input n C) (E : Input m C) {z}
    (h : totalLegal G (table kv V) (table ke E) z) : totalLegal G V E z :=
  ⟨⟨fun x => originally kv V x (h.1.1 x),h.1.2⟩,⟨fun e => originally ke E e (h.2.1.1 e),h.2.1.2⟩,h.2.2⟩

theorem complete (G : Multi n m) (kv ke : ℕ) (V : Input n ℕ) (E : Input m ℕ)
    (can : ∃ z,totalLegal G (table kv V) (table ke E) z) : ∃ z,(execute G kv ke V E).answer=some z ∧ totalLegal G V E z := by
  obtain ⟨w,good⟩ := can
  obtain ⟨z,found,ok⟩ := BKWCubicAlgorithm.solve_of_coloring _ _ _ good
  exact ⟨z,(answer ..).trans found,lift_legal _ _ _ _ _ ok⟩

theorem cap_width (kv ke : ℕ) (V : Input n ℕ) (E : Input m ℕ) (i : Fin (n+m)) :
    (BKWCubicAlgorithm.raw (table kv V) (table ke E) i).length ≤ max kv ke := by
  unfold BKWCubicAlgorithm.raw
  cases h : BKWCubicAlgorithm.index.symm i with
  | inl x => exact (width kv V x).trans (le_max_left ..)
  | inr e => exact (width ke E e).trans (le_max_right ..)

def searchBound (slots cap : ℕ) := (BKWCubicSearchTime.scale slots cap)^(slots+1)

theorem time (G : Multi n m) (kv ke : ℕ) (V : Input n ℕ) (E : Input m ℕ) :
    (execute G kv ke V E).cost ≤ n+entries V*(kv+3)+(m+entries E*(ke+3))+searchBound (n+m) (max kv ke) := by
  have work := BKWCubicSearchTime.cost_bound (n+m) (max kv ke) (n+m) _ (BKWCubicAlgorithm.adj G) le_rfl (cap_width kv ke V E)
  have cv := linear kv V
  have ce := linear ke E
  simp only [execute,prepared_colors]
  simpa only [prepare,BKWRegularize.row_get,BKWTrimRows.charge,BKWCubicAlgorithm.paint,searchBound]
    using Nat.add_le_add (Nat.add_le_add cv ce) work

end MathPapers.Combinatorics.BKWTrimSearch
