import MathPapers.Combinatorics.BKWColorLabels
import MathPapers.Combinatorics.BKWPrimeSearch
import MathPapers.Combinatorics.CGMNRectangleSearch

/-! Run the natural-number solvers on arbitrary input colours and recover
the exact vertex and edge labels. All lookup failures are represented by
Option, so this also handles empty ambient types. -/
namespace MathPapers.Combinatorics.BKWPaletteSolver
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWCompleteBipartite
open BKWColorLabels
variable {n m a p t : ℕ} {C : Type*}

def unpack (S : List C) (v : Vector ℕ n) : Option (Vector C n) :=
  BKWVariableLists.decode (v.map (fun k => S[k]?))

def recover (S : List C) (w : Vector ℕ n × Vector ℕ m) : Option (Vector C n × Vector C m) := do
  let v ← unpack S w.1
  let e ← unpack S w.2
  return (v,e)

variable [DecidableEq C]

theorem unpack_encoded (S : List C) (V : Input n C) (sub : support V ⊆ S) (v : Vector ℕ n)
    (ok : ∀ i,v.get i ∈ (encode S V).get i) : unpack S v = some (BKWColorLabels.decode S V sub v ok) := by
  unfold unpack
  rw [←BKWVariableLists.decode_some (BKWColorLabels.decode S V sub v ok)]
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map]
  change S[v.get ⟨i,hi⟩]? = some ((BKWColorLabels.decode S V sub v ok).get ⟨i,hi⟩)
  rw [List.getElem?_eq_getElem (in_range S V sub _ (ok _)),BKWColorLabels.decode,BKWRegularize.row_get]

theorem recover_good (G : Multi n m) (V : Input n C) (E : Input m C) (S : List C)
    (vs : support V ⊆ S) (es : support E ⊆ S) {w} (good : totalLegal G (encode S V) (encode S E) w) :
    ∃ z, recover S w = some z ∧ totalLegal G V E z := by
  refine ⟨_,?_,restore G V E S vs es good⟩
  simp [recover,unpack_encoded S V vs w.1 good.1.1,unpack_encoded S E es w.2 good.2.1.1]

def run (find : Input n ℕ → Input m ℕ → Option (Vector ℕ n × Vector ℕ m)) (V : Input n C) (E : Input m C) :=
  let S := support V ++ support E
  (find (encode S V) (encode S E)).bind (recover S)

theorem succeeds (G : Multi n m) (find : Input n ℕ → Input m ℕ → Option (Vector ℕ n × Vector ℕ m))
    (V : Input n C) (E : Input m C)
    (can : let S := support V ++ support E
           ∃ w,find (encode S V) (encode S E)=some w ∧ totalLegal G (encode S V) (encode S E) w) : ∃ z,run find V E=some z ∧ totalLegal G V E z := by
  obtain ⟨w,answer,good⟩ := can
  obtain ⟨z,ok,hz⟩ := recover_good _ _ _ _ (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) good
  exact ⟨z,by simp [run,answer,ok],hz⟩

def prime (p : ℕ) := @run (p+p) (p*p) C _ (fun V E => (BKWPrimeSearch.findColoring p V E).answer)

theorem prime_correct (hp : p.Prime) (V : Input (p+p) C) (E : Input (p*p) C)
    (hv : ∀ x,p+2 ≤ (V.get x).toFinset.card) (he : ∀ e,p+1 ≤ (E.get e).toFinset.card) :
    ∃ z, prime p V E=some z ∧ totalLegal (graph p p) V E z := by
  apply succeeds
  apply BKWPrimeSearch.uniform_correct hp
  · intro x
    rw [cardinal _ V (fun _ h => List.mem_append_left _ h)]
    exact hv x
  · intro e
    rw [cardinal _ E (fun _ h => List.mem_append_right _ h)]
    exact he e

def shortEdges (p : ℕ) (E : Input (p*p) C) : Finset (Fin p × Fin p) :=
  univ.filter (fun ij => ((E.get (edge ij.1 ij.2)).toFinset.card < p+1))

theorem same_edges (S : List C) (E : Input (p*p) C) (sub : support E ⊆ S) :
    BKWMatchingBudget.deficits (fun i j => ((encode S E).get (edge i j)).toFinset) = shortEdges p E := by
  ext ij
  simp only [BKWMatchingBudget.deficits,shortEdges,mem_filter,mem_univ,true_and,cardinal S E sub]

theorem matching_correct (hp : p.Prime) (V : Input (p+p) C) (E : Input (p*p) C)
    (shores : ((∀ i,p+1≤(V.get (left p i)).toFinset.card) ∧ (∀ j,p+2≤(V.get (right p j)).toFinset.card)) ∨
      ((∀ i,p+2≤(V.get (left p i)).toFinset.card) ∧ (∀ j,p+1≤(V.get (right p j)).toFinset.card)))
    (he : ∀ i j,p≤(E.get (edge i j)).toFinset.card) (hm : BKWMatchingExtension.Matching (shortEdges p E)) :
    ∃ z,prime p V E=some z ∧ totalLegal (graph p p) V E z := by
  apply succeeds
  apply BKWPrimeSearch.matching_correct hp
  · simpa only [cardinal _ V (fun _ h => List.mem_append_left _ h)] using shores
  · simpa only [cardinal _ E (fun _ h => List.mem_append_right _ h)] using he
  · rwa [same_edges _ E (fun _ h => List.mem_append_right _ h)]

def rectangle (a t : ℕ) := @run (a+t) (a*t) C _ (fun V E => (CGMNRectangleSearch.findColoring a t V E).answer)

theorem rectangle_correct (ha : 1≤a) (ht : a<t) (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i,t+2 ≤ (V.get (left t i)).toFinset.card) (hr : ∀ j,t ≤ (V.get (right a j)).toFinset.card)
    (he : ∀ e,t+1 ≤ (E.get e).toFinset.card) : ∃ z, rectangle a t V E=some z ∧ totalLegal (graph a t) V E z := by
  apply succeeds
  apply CGMNRectangleSearch.rectangle ha ht
  · intro i
    rw [cardinal _ V (fun _ h => List.mem_append_left _ h)]
    exact hl i
  · intro j
    rw [cardinal _ V (fun _ h => List.mem_append_left _ h)]
    exact hr j
  · intro e
    rw [cardinal _ E (fun _ h => List.mem_append_right _ h)]
    exact he e

theorem empty (V : Input (0+t) C) (E : Input (0*t) C)
    (hr : ∀ j,1≤(V.get (right 0 j)).toFinset.card) :
    ∃ z,rectangle 0 t V E=some z ∧ totalLegal (graph 0 t) V E z := by
  apply succeeds
  apply CGMNRectangleSearch.empty_shore
  simpa only [cardinal _ V (fun _ h => List.mem_append_left _ h)] using hr

example : (rectangle 0 0 (Vector.ofFn (fun _ => ([] : List Empty))) (Vector.replicate 0 [])).isSome := by decide
example : (rectangle 1 2 (Vector.replicate 3 ["red","teal","black","blue"])
    (Vector.replicate 2 ["teal","blue","black"])).isSome := by decide

end MathPapers.Combinatorics.BKWPaletteSolver
