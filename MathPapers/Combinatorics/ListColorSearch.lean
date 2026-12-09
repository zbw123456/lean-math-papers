import MathPapers.Combinatorics.GridSearch
import MathPapers.Combinatorics.FiniteColorLists
import MathPapers.Combinatorics.CubicEdgeColoring

open MathPapers.Combinatorics.AlonSearch MathPapers.Combinatorics.CycleTriangleColoring
open MathPapers.Combinatorics.CubicEdgeColoring MathPapers.Combinatorics.AlonTarsi

namespace MathPapers.Combinatorics.AlonGraphSearch

/-- Users can supply the decidable adjacency of their graph. Only the vertex numbers and
the lists are enumerated. A machine-readable coloring is returned. -/
def findColor {n : ℕ} {C : Type*} [DecidableEq C] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List C) : Option (Fin n → C) :=
  findWitness L (fun c => decide (∀ u v, G.Adj u v → c u ≠ c v))

theorem findColor_correct {n k : ℕ} {C : Type*} [DecidableEq C] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : Fin n → List C) (hL : ∀ v, (L v).toFinset.card = k)
    (hc : FromLists G k) :
    ∃ c, findColor G L = some c ∧ (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  obtain ⟨x,hx,hproper⟩ := AlonCycleTriangle.arbitrary_lists hc (fun v => (L v).toFinset) hL
  let test (c : Fin n → C) := decide (∀ u v, G.Adj u v → c u ≠ c v)
  obtain ⟨c,hc⟩ := findWitness_complete L test (x := x) (fun i => List.mem_toFinset.mp (hx i))
    (decide_eq_true hproper)
  obtain ⟨hm,ht⟩ := findWitness_sound L test hc
  exact ⟨c,hc,hm,of_decide_eq_true ht⟩

/-- The vertex and incidence numbers give a finite decision procedure for line adjacency. -/
local instance {V : Type*} [Fintype V] {m : ℕ} (star : V → Fin 3 → Fin m)
    (hinj : ∀ v, Function.Injective (star v)) : DecidableRel (underlying (lineOrientation star hinj)).Adj :=
  fun e f => inferInstanceAs (Decidable (∃ i : V × Fin 3,
    (star i.1 i.2 = e ∧ star i.1 (i.2 + 1) = f) ∨ (star i.1 i.2 = f ∧ star i.1 (i.2 + 1) = e)))

/-- Enumerate edge colourings using only the incidence table and the edge lists. -/
def findPlaneEdges {V : Type*} [Fintype V] {m : ℕ} (star : V → Fin 3 → Fin m)
    (hinj : ∀ v, Function.Injective (star v)) {C : Type*} [DecidableEq C]
    (L : Fin m → List C) : Option (Fin m → C) :=
  findColor (underlying (lineOrientation star hinj)) L

theorem findPlaneEdges_correct {V : Type*} [Fintype V] {m : ℕ} (star : V → Fin 3 → Fin m)
    (hinj : ∀ v, Function.Injective (star v)) {C : Type*} [DecidableEq C]
    (L : Fin m → List C) (hL : ∀ e, (L e).toFinset.card = 3)
    (hc : FromLists (underlying (lineOrientation star hinj)) 3) :
    ∃ c, findPlaneEdges star hinj L = some c ∧ (∀ e, c e ∈ L e) ∧
      ∀ e f, (underlying (lineOrientation star hinj)).Adj e f → c e ≠ c f :=
  findColor_correct _ L hL hc

end MathPapers.Combinatorics.AlonGraphSearch
