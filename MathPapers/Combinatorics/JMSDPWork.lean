import MathPapers.Combinatorics.JMSDPSolver
import MathPapers.Combinatorics.JMSDPClock

/-! Local list solver with a measured scan bound. The clock counts dynamic-programming
scans given the generated candidate rows. The number of generated rows is separately bounded. -/
namespace MathPapers.Combinatorics.JMSDPWork
open JMSRingShortest JMSPatternCases JMSCyclePolynomial JMSDPCycle JMSDPLocal JMSDPSolver
  JMSDPClock BKWMachine
variable {k n q : ℕ} {C : Type*} [DecidableEq C]

def Width (q : ℕ) (V E H : Circ k → List C) :=
  ∀ i, (V i).length ≤ q ∧ (E i).length ≤ q ∧ (H i).length ≤ q

def width (q : ℕ) := (q+1)^4

omit [DecidableEq C] in
theorem states_le (V E H : Circ k → List C) (le : Width q V E H) (i) :
    (states V E H i).length ≤ width q := by
  simp only [states,List.length_product]
  have h := le i
  have t := le (i+1)
  unfold width
  rw [show (q+1)^4 = (q+1)*((q+1)*((q+1)*(q+1))) by ring]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))

def cap (k q : ℕ) := bound (width q) (k+2)

def ticks (z : Circ k → Fin n) (V E H : Circ k → List C) :=
  solveCost (fun i => states V E H i) (fun i => check z i) (k+2)

theorem time_bound (z : Circ k → Fin n) (V E H : Circ k → List C) (le : Width q V E H) :
    ticks z V E H ≤ cap k q := by
  apply time (w := width q)
  · unfold width
    exact Nat.one_le_pow _ _ (by omega)
  · intro i
    exact states_le V E H le _

def execute (z : Circ k → Fin n) (V E H : Circ k → List C) (le : Width q V E H) :
    Work (cap k q) (Option (Slot (k+1) → C)) :=
  ⟨run z V E H,fun _ => ticks z V E H,time_bound z V E H le⟩

theorem verified (z : Circ k → Fin n) (rule : Possible z) (V E H : Circ k → List C)
    (le : Width q V E H)
    (v : ∀ i, 4 ≤ (V i).toFinset.card) (e : ∀ i, 5 ≤ (E i).toFinset.card)
    (h : JMSPatternBudget.Budget z (fun i => (H i).toFinset)) :
    (execute z V E H le).clock () ≤ cap k q ∧
    ∃ f, (execute z V E H le).value = some f ∧ Good z V E H f :=
  ⟨time_bound z V E H le,total z rule V E H v e h⟩

end MathPapers.Combinatorics.JMSDPWork
