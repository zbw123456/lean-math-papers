import MathPapers.Combinatorics.BKWThresholdComponents
import MathPapers.Combinatorics.BKWThreeThree

/-! Six high vertices can block a prescribed edge assignment, even when the lists admit a total colouring. -/
namespace MathPapers.Combinatorics.BKWThresholdSharp
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWThresholdHigh BKWVariableLists
  BKWTotalColoring BKWCompleteBipartite MZNCompleteBipartite BKWDecomposition

def H := graph 3 3

def V : Input 6 ℕ :=
  #v[[0,1,3,4,5],[0,2,3,4,5],[1,2,3,4,5],[0,1,3,4,5],[0,2,3,4,5],[1,2,3,4,5]]

def E : Input 9 ℕ := Vector.replicate 9 [3,4,5,6]

def w : Vector ℕ 9 := Vector.ofFn fun e =>
  let p : Fin 3 × Fin 3 := finProdFinEquiv.symm e
  3 + (p.1.val + p.2.val) % 3

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem size : maxDegree H = 3 ∧ (highSet H 2).card = 6 ∧
    ∀ x ∈ highSet H 2, (component H (highSet H 2) x).card = 6 := by decide

theorem widths : (∀ x, (V.get x).toFinset.card = 5) ∧ (∀ e, (E.get e).toFinset.card = 4) := by decide

theorem legal : coloring H E w := by unfold coloring; decide

def pair (i : Fin 3) : List ℕ := if i = 0 then [0,1] else if i = 1 then [0,2] else [1,2]

theorem reduced : (∀ i, (residual H V w).get (left 3 i) = pair i) ∧
    (∀ i, (residual H V w).get (right 3 i) = pair i) := by decide

theorem impossible (a b : Fin 3 → ℕ) (ha : ∀ i, a i ∈ pair i) (hb : ∀ j, b j ∈ pair j)
    (diff : ∀ i j, a i ≠ b j) : False := by
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  simp [pair] at a0 a1 a2 b0 b1 b2
  have := diff 0 0
  have := diff 0 1
  have := diff 0 2
  have := diff 1 0
  have := diff 1 1
  have := diff 1 2
  have := diff 2 0
  have := diff 2 1
  have := diff 2 2
  omega

theorem blocked : ¬ ∃ v, totalLegal H V E (v,w) := by
  rintro ⟨v,h⟩
  have mem (x) : v.get x ∈ (residual H V w).get x := by
    refine (residual_mem H V w _ _).mpr ⟨h.1.1 _,?_⟩
    intro bad
    obtain ⟨e,he,eq⟩ := mem_image.mp bad
    rcases (mem_filter.mp he).2 with rfl|rfl
    · exact (h.2.2 e).1 eq
    · exact (h.2.2 e).2 eq
  apply impossible (fun i => v.get (left 3 i)) (fun j => v.get (right 3 j))
  · intro i; rw [←reduced.1 i]; exact mem _
  · intro j; rw [←reduced.2 j]; exact mem _
  · exact fun i j => h.1.2 _ _ (cross_linked i j)

theorem repairable : ∃ t, totalLegal H V E t :=
  BKWThreeThree.conjecture_C_three_three V E (fun x => (widths.1 x).ge) (fun e => (widths.2 e).ge)

theorem sharp : BKWThresholdDrop.Bip H ∧ maxDegree H = 3 ∧
    (∀ x ∈ highSet H 2, (component H (highSet H 2) x).card = 6) ∧
    (∀ x, (V.get x).toFinset.card = 5) ∧ (∀ e, (E.get e).toFinset.card = 4) ∧
    coloring H E w ∧ (¬ ∃ v, totalLegal H V E (v,w)) ∧ ∃ t, totalLegal H V E t :=
  ⟨BKWCompleteBipartite.bipartite 3 3,size.1,size.2.2,widths.1,widths.2,legal,blocked,repairable⟩

end MathPapers.Combinatorics.BKWThresholdSharp
