import MathPapers.Combinatorics.BKWThresholdPad

/-! Exact residual-demand criterion for extending a fixed proper edge assignment. -/
namespace MathPapers.Combinatorics.BKWThresholdFixed
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring MZNCompleteBipartite BKWDecomposition BKWThresholdPad
variable {n m : ℕ}

def Demand (G : Multi n m) (q : Fin n → ℕ) :=
  ∀ L : Fin n → Finset ℕ, (∀ x, q x - (star G x).card ≤ (L x).card) →
    ∃ f : Fin n → ℕ, (∀ x, f x ∈ L x) ∧ ∀ x y, linked G x y → f x ≠ f y

def Extends (G : Multi n m) (q : Fin n → ℕ) (E : Input m ℕ) (w : Vector ℕ m) :=
  ∀ V : Input n ℕ, (∀ x, q x ≤ (V.get x).toFinset.card) → ∃ v, totalLegal G V E (v,w)

def Universal (G : Multi n m) (q : Fin n → ℕ) (b : ℕ) :=
  ∀ E : Input m ℕ, (∀ e, b ≤ (E.get e).toFinset.card) →
    ∀ w, coloring G E w → Extends G q E w

theorem sufficient (G : Multi n m) (q : Fin n → ℕ) (E : Input m ℕ) (w : Vector ℕ m)
    (good : coloring G E w) (ok : Demand G q) : Extends G q E w := by
  intro V room
  let L (x) := ((residual G V w).get x).toFinset
  have large (x) : q x - (star G x).card ≤ (L x).card :=
    Nat.sub_le_iff_le_add.mpr ((room x).trans (residual_count G V w x))
  obtain ⟨f,mem,proper⟩ := ok L large
  refine ⟨Vector.ofFn f,extend_edges G V E _ w good ⟨?_,?_⟩⟩
  · intro x; simpa [Vector.get] using List.mem_toFinset.mp (mem x)
  · intro x y rel; simpa [Vector.get] using proper x y rel

theorem necessary (G : Multi n m) (q : Fin n → ℕ) (E : Input m ℕ) (w : Vector ℕ m)
    (good : coloring G E w) (ok : Extends G q E w) : Demand G q := by
  intro L width
  have large (x) : q x ≤ ((padded G w L).get x).toFinset.card := by
    rw [cardinal G E w good]
    exact Nat.sub_le_iff_le_add.mp (width x)
  obtain ⟨v,h⟩ := ok _ large
  exact reflect G E w L v h

theorem iff_demand (G : Multi n m) (q : Fin n → ℕ) (E : Input m ℕ) (w : Vector ℕ m)
    (good : coloring G E w) : Extends G q E w ↔ Demand G q :=
  ⟨necessary G q E w good,sufficient G q E w good⟩

theorem independent (G : Multi n m) (q : Fin n → ℕ) (E F : Input m ℕ) (w z : Vector ℕ m)
    (a : coloring G E w) (b : coloring G F z) : Extends G q E w ↔ Extends G q F z :=
  (iff_demand G q E w a).trans (iff_demand G q F z b).symm

theorem canonical (G : Multi n m) (b : ℕ) :
    ∃ E : Input m ℕ, (∀ e, b ≤ (E.get e).toFinset.card) ∧ ∃ w, coloring G E w := by
  let E : Input m ℕ := Vector.replicate m (List.range (m+b))
  refine ⟨E,?_,Vector.ofFn Fin.val,?_,?_⟩
  · intro e; simp [E,Vector.get,List.toFinset_card_of_nodup List.nodup_range]
  · intro e; simp [E,Vector.get]; omega
  · intro e f _ h; exact Fin.ext (by simpa [Vector.get] using h)

theorem iff_universal (G : Multi n m) (q : Fin n → ℕ) (b : ℕ) :
    Universal G q b ↔ Demand G q := by
  constructor
  · intro h
    obtain ⟨E,wide,w,good⟩ := canonical G b
    exact necessary G q E w good (h E wide w good)
  · exact fun h E _ w good => sufficient G q E w good h

end MathPapers.Combinatorics.BKWThresholdFixed
