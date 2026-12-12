import MathPapers.Combinatorics.BKWMixedNine
import MathPapers.Combinatorics.BKWCubicAlgorithm

/-! Reuse the list search on the original endpoint table. A simple
bipartite graph on nine vertices has at most twenty edges. -/
namespace MathPapers.Combinatorics.BKWMixedNineAlgorithm
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWCubicAlgorithm BKWCubicSearchTime
variable {n m : ℕ}

theorem objects_le {n m} (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤9) :
    n+m ≤ 29 := by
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
  have low : a≤9 := by omega
  have product : a*b ≤ 20 := by interval_cases a <;> omega
  omega

theorem solve_correct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤9)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ e, maxDegree G+1≤(E.get e).toFinset.card) : ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨w,ok⟩ := BKWMixedNine.nine G hs s bp ord V E hv he
  exact solve_of_coloring G V E ok

theorem time (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤9)
    (V : Input n ℕ) (E : Input m ℕ) :
    (paint G V E).cost ≤ (1+inputLength V E*(3+29*(inputLength V E+2)))^30 := by
  have slots := objects_le G hs s bp ord
  have len (i) : (raw V E i).length ≤ inputLength V E := single_le_sum (f:=fun i => (raw V E i).length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have bound := cost_bound 29 (inputLength V E) (n+m) (raw V E) (adj G) slots len
  apply bound.trans
  rw [←show scale 29 (inputLength V E) = 1+inputLength V E*(3+29*(inputLength V E+2)) by unfold scale branchCharge; ring]
  exact Nat.pow_le_pow_right (by simp [scale]) (by omega)

end MathPapers.Combinatorics.BKWMixedNineAlgorithm
