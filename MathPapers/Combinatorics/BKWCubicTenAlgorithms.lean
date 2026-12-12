import MathPapers.Combinatorics.BKWCubicTenBounds
import MathPapers.Combinatorics.BKWCubicAlgorithm

/-! Endpoint-table search on the two cubic hosts, including the cost
of trying the listed colours and filtering each remaining palette. -/
namespace MathPapers.Combinatorics.BKWCubicTenAlgorithms
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWCubicAlgorithm BKWCubicSearchTime BKWCubicTenHosts

theorem correct (h : Bool) (V : Input 10 ℕ) (E : Input 15 ℕ)
    (hv : ∀ i, 5≤(V.get i).toFinset.card) (he : ∀ i, 4≤(E.get i).toFinset.card) :
    ∃ z, solve (graph h) V E=some z ∧ totalLegal (graph h) V E z := by
  obtain ⟨_,ok⟩ := BKWCubicTenBounds.mixed h V E hv he
  exact solve_of_coloring _ _ _ ok

theorem time_for_slots {n m : ℕ} (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (slots : n+m≤25) :
    (paint G V E).cost ≤ (1+inputLength V E*(3+25*(inputLength V E+2)))^26 := by
  have len (i) : (raw V E i).length ≤ inputLength V E :=
    single_le_sum (f:=fun i => (raw V E i).length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have bound := cost_bound 25 (inputLength V E) (n+m) (raw V E) (adj G) slots len
  apply bound.trans
  rw [←show scale 25 (inputLength V E) = 1+inputLength V E*(3+25*(inputLength V E+2)) by unfold scale branchCharge; ring]
  exact Nat.pow_le_pow_right (by simp [scale]) (by omega)

theorem time (h : Bool) (V : Input 10 ℕ) (E : Input 15 ℕ) :
    (paint (graph h) V E).cost ≤ (1+inputLength V E*(3+25*(inputLength V E+2)))^26 :=
  time_for_slots _ _ _ (by decide)

def preferred {n} (k : ℕ) (v : Vector ℕ n) : Input n ℕ := Vector.ofFn fun i =>
  v.get i :: (((List.range k).erase (v.get i)).take (k-1))

def cycleInput := (preferred 5 BKWCubicTenOrdinary.cycleColors.1,preferred 4 BKWCubicTenOrdinary.cycleColors.2)

def splitInput := (preferred 5 BKWCubicTenOrdinary.splitColors.1,preferred 4 BKWCubicTenOrdinary.splitColors.2)

theorem example_sizes :
    (∀ i, (cycleInput.1.get i).toFinset.card=5) ∧ (∀ i, (cycleInput.2.get i).toFinset.card=4) ∧
    (∀ i, (splitInput.1.get i).toFinset.card=5) ∧ (∀ i, (splitInput.2.get i).toFinset.card=4) := by decide

#guard solve (graph false) cycleInput.1 cycleInput.2 == some BKWCubicTenOrdinary.cycleColors
#guard solve (graph true) splitInput.1 splitInput.2 == some BKWCubicTenOrdinary.splitColors

end MathPapers.Combinatorics.BKWCubicTenAlgorithms
