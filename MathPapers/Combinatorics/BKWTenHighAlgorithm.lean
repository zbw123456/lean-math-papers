import MathPapers.Combinatorics.BKWTenHighOrder
import MathPapers.Combinatorics.BKWCubicAlgorithm
import MathPapers.Combinatorics.BKWCubicShores

/-! Return a colouring of the original endpoint table. Every simple
bipartite graph on at most ten vertices has at most twenty-five edges. -/
namespace MathPapers.Combinatorics.BKWTenHighAlgorithm
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWCubicAlgorithm BKWCubicSearchTime
variable {n m : ℕ}

theorem slots (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤10) : n+m≤35 := by
  let a := (shoreSet s false).card
  let b := (shoreSet s true).card
  have sum : a+b=n := shore_sum s
  have bound : m≤a*b := by
    rw [←BKWCubicShores.shore_degree_sum G s bp false]
    calc
      _ ≤ ∑ _ ∈ shoreSet s false, b := sum_le_sum (fun x hx => by
        have side : s x=false := (mem_filter.mp hx).2
        simpa [side,b] using degree_le_opposite G hs s bp x)
      _ = a*b := by simp [a]
  have low : a≤10 := by omega
  have product : a*b≤25 := by interval_cases a <;> omega
  omega

theorem solve_correct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤10) (high : 5≤maxDegree G) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ i, maxDegree G+2≤(V.get i).toFinset.card) (he : ∀ e, maxDegree G+1≤(E.get e).toFinset.card) :
    ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨_,ok⟩ := BKWTenHighOrder.high G hs s bp ord high V E hv he
  exact solve_of_coloring _ _ _ ok

theorem time (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤10)
    (V : Input n ℕ) (E : Input m ℕ) : (paint G V E).cost≤(1+inputLength V E*(3+35*(inputLength V E+2)))^36 := by
  have bound := slots G hs s bp ord
  have len (i) : (raw V E i).length ≤ inputLength V E :=
    single_le_sum (f:=fun i => (raw V E i).length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply (cost_bound 35 (inputLength V E) (n+m) (raw V E) (adj G) bound len).trans
  rw [←show scale 35 (inputLength V E) = 1+inputLength V E*(3+35*(inputLength V E+2)) by unfold scale branchCharge; ring]
  exact Nat.pow_le_pow_right (by simp [scale]) (by omega)

end MathPapers.Combinatorics.BKWTenHighAlgorithm
