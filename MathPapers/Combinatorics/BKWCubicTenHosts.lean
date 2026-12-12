import MathPapers.Combinatorics.BKWMixedNine

/-! The cubic bipartite boards missing a ten-cycle and, respectively,
a four-cycle disjoint from a six-cycle. -/
namespace MathPapers.Combinatorics.BKWCubicTenHosts
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs

def left (i : Fin 5) : Fin 10 := i.castLE (by decide)
def right (j : Fin 5) : Fin 10 := ⟨5+j.val,by omega⟩

def row : Fin 15 → Fin 5 := ![0,0,0,1,1,1,2,2,2,3,3,3,4,4,4]

def col : Bool → Fin 15 → Fin 5
  | false => ![2,3,4,0,3,4,0,1,4,0,1,2,1,2,3]
  | true => ![2,3,4,2,3,4,0,1,4,0,1,2,0,1,3]

def graph (h : Bool) : Multi 10 15 :=
  ⟨Vector.ofFn (left ∘ row),Vector.ofFn (right ∘ col h),by cases h <;> decide⟩

theorem endpoints (h : Bool) (x : Fin 5) (e : Fin 15) :
    (incident (graph h) (left x) e ↔ row e=x) ∧ (incident (graph h) (right x) e ↔ col h e=x) :=
  (by decide : ∀ (h : Bool) (x : Fin 5) (e : Fin 15),
    (incident (graph h) (left x) e ↔ row e=x) ∧ (incident (graph h) (right x) e ↔ col h e=x)) h x e

theorem regular (h : Bool) (x : Fin 10) : (star (graph h) x).card=3 :=
  (by decide : ∀ (h : Bool) (x : Fin 10), (star (graph h) x).card=3) h x

theorem no_rectangle : ∀ i j k l : Fin 5, i≠j → k≠l →
    linked (graph false) (left i) (right k) ∨ linked (graph false) (left i) (right l) ∨
    linked (graph false) (left j) (right k) ∨ linked (graph false) (left j) (right l) := by decide

end MathPapers.Combinatorics.BKWCubicTenHosts
