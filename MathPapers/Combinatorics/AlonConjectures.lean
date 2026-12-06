import MathPapers.Combinatorics.RegularSubgraph
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Two statements labeled conjectures in Alon (1999). The definitions allow stating
the questions without assuming them. -/
namespace MathPapers.Combinatorics.AlonQuestions

open AlonGraph

def ProperEdgeColoring {V E C : Type*} (G : LooplessMultigraph V E) (c : E → C) : Prop :=
  ∀ e e', e ≠ e' → (∃ v, v ∈ G.ends e ∧ v ∈ G.ends e') → c e ≠ c e'

/-- Uniform k-edge-colorability implies colorability from every list of size k. The
reverse implication uses constant lists. Lists can be encoded by integer color names. -/
def conjecture_7_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : LooplessMultigraph V E) (k : ℕ),
    (∃ c : E → Fin k, ProperEdgeColoring G c) →
      ∀ L : E → Finset ℤ, (∀ e, (L e).card = k) →
        ∃ c : E → ℤ, (∀ e, c e ∈ L e) ∧ ProperEdgeColoring G c

/-- The last row block is C. All preceding blocks are the concatenation of the p bases. -/
def augmentedMatrix {n p : ℕ} (A : Fin p → Matrix (Fin n) (Fin n) (ZMod p))
    (C : Matrix (Fin n) (Fin p × Fin n) (ZMod p)) :
    Matrix (Fin p × Fin n) (Fin p × Fin n) (ZMod p) :=
  fun i j => if i.1.val + 1 = p then C i.2 j else A j.1 i.2 j.2

def conjecture_8_4 : Prop :=
  ∀ (p n : ℕ) (_ : Fact p.Prime) (A : Fin p → Matrix (Fin n) (Fin n) (ZMod p)),
    (∀ j, (A j).det ≠ 0) →
      ∃ C : Matrix (Fin n) (Fin p × Fin n) (ZMod p), (augmentedMatrix A C).permanent ≠ 0

end MathPapers.Combinatorics.AlonQuestions
