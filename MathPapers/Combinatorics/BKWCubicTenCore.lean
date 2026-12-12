import MathPapers.Combinatorics.BKWCubicTenTransfer
import MathPapers.Combinatorics.BKWCubicTenAlgorithms

/-! Lift the five-by-five board result to the original graph and to
arbitrarily many small components of the two-core. -/
namespace MathPapers.Combinatorics.BKWCubicTenCore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets BKWCubicSmallOrder BKWCubicTenBoardCover
variable {n m : ℕ}

theorem five_four (check : Checked) (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (cap : maxDegree G≤3) (ord : n≤10) : mixedChoosable G 5 4 :=
  BKWCubicTenShores.reduce_balanced (fun H hs b bi => BKWCubicTenTransfer.balanced check H hs b bi)
    G hs s bp cap ord

theorem mixed (check : Checked) (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (cap : maxDegree G≤3) (ord : n≤10) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases eq : maxDegree G=3
  · simpa only [eq] using five_four check G hs s bp cap ord
  intro V E hv he
  exact small_degree G ⟨s,bp⟩ (by omega) V E hv (fun e => (Nat.le_succ _).trans (he e))

def small (G : Multi n m) (x : Fin n) :=
  let C := component G univ x
  size C≤9 ∨ size C≤10 ∧ maxDegree (induced G C)≤3

theorem core_components (check : Checked) (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (each : ∀ x, small (BKWCoreTransfer.graph G) x) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  let S := core G
  let K := induced G S
  let q := s ∘ embed S
  have simpleK : simple K := induced_simple G S hs
  have biK : twoColor K univ q := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  apply BKWCoreTransfer.lift_mixed G le_rfl
  apply BKWComponentAssembly.mixed
  intro x
  let C := component K univ x
  let H := induced K C
  let r := q ∘ embed C
  have simpleH : simple H := induced_simple K C simpleK
  have biH : twoColor H univ r := induced_twoColor K C (fun x _ y _ => biK x (mem_univ _) y (mem_univ _))
  have cap := (BKWSmallComponents.induced_cap K C).trans (BKWSmallComponents.induced_cap G S)
  have localH : mixedChoosable H (maxDegree H+2) (maxDegree H+1) := by
    rcases each x with nine|⟨ten,deg⟩
    · exact BKWMixedNine.nine H simpleH r biH nine
    · exact mixed check H simpleH r biH deg ten
  intro V E hv he
  exact localH V E (fun v => (Nat.add_le_add_right cap 2).trans (hv v))
    (fun e => (Nat.add_le_add_right cap 1).trans (he e))

theorem necessary (check : Checked) (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (bad : ¬mixedChoosable G (maxDegree G+2) (maxDegree G+1)) :
    ∃ x, let K := BKWCoreTransfer.graph G
         let C := component K univ x
         9<size C ∧ (10<size C ∨ 3<maxDegree (induced K C)) := by
  have some_bad : ¬∀ x, small (BKWCoreTransfer.graph G) x := fun all => bad (core_components check G hs s bp all)
  obtain ⟨x,h⟩ := Classical.not_forall.mp some_bad
  refine ⟨x,?_⟩
  simpa only [small,not_or,not_and_or,not_le] using h

theorem slot_bound (G : Multi n m) (cap : maxDegree G≤3) (ord : n≤10) : n+m≤25 := by
  have sum : 2*m≤3*n := by
    rw [←BKWEightEuler.all_degrees]
    calc
      _ ≤ ∑ _x : Fin n, 3 := sum_le_sum (fun x _ => (BKWSectionSeven.degree_le_max G x).trans cap)
      _ = _ := by simp [Nat.mul_comm]
  omega

end MathPapers.Combinatorics.BKWCubicTenCore
