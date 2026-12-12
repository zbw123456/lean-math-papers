import MathPapers.Combinatorics.JMSLocalParallel
import MathPapers.Combinatorics.JMSLocalCubic
import MathPapers.Combinatorics.JMSLocalLight

/-! Proof-carrying, executable answers. Extract colours only from successful computations. -/
namespace MathPapers.Combinatorics.JMSRunTable
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWSevenState
  BKWCoreInduced BKWVariableLists BKWTotalColoring BKWCrownEdgeRows
variable {n m : ℕ}

def Wide (V : Input n ℕ) := ∀ i, 5 ≤ (V.get i).toFinset.card

abbrev Answer (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) :=
  {w : Vector ℕ n × Vector ℕ m // totalLegal G V E w}

abbrev Recurse (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) :=
  ∀ A : Nodes m, A ≠ univ → Answer (select G A) V (takeInput A E)

def get {α : Type} (P : α → Prop) (s : Option α) (h : ∃ a, s = some a ∧ P a) : {a // P a} :=
  let has : s.isSome := by obtain ⟨a,eq,_⟩ := h; rw [eq]; rfl
  ⟨s.get has,by
    obtain ⟨a,eq,ok⟩ := h
    have same := Option.some.inj ((Option.some_get has).trans eq)
    rw [same]
    exact ok⟩

theorem supply (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E) :
    ∀ i, 5 ≤ (lists V E i).toFinset.card := by
  rintro (x|e)
  · exact hv x
  · exact he e

def restrict (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (recall : Recurse G V E)
    (S : Active n m) (hold : held G S) (less : edges S ≠ univ) :
    {w // valid G (lists V E) S w} :=
  let a := recall (edges S) less
  ⟨partialTable _ a.val.1 a.val.2,back G S hold V E _ _ a.property⟩

def finish (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (w : Table n m ℕ) (ok : valid G (lists V E) univ w) : Answer G V E :=
  get (totalLegal G V E) (do
    let a ← decode w.1
    let b ← decode w.2
    pure (a,b)) (by
      obtain ⟨a,b,da,db,good⟩ := BKWTheoremSeven.total_result G V E w ok
      exact ⟨(a,b),by simp [da,db],good⟩)

end MathPapers.Combinatorics.JMSRunTable
