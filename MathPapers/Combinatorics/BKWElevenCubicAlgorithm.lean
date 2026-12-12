import MathPapers.Combinatorics.BKWElevenCubicWidth

/-! The search takes place on the input table, including its easy columns.
On at most eleven vertices it has at most twenty-six objects. -/
namespace MathPapers.Combinatorics.BKWElevenCubicAlgorithm
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWBalancedOrder
open BKWCubicAlgorithm BKWCubicSearchTime
variable {n m : ℕ}

theorem slots (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : n≤11) : n+m≤26 := by
  have bound (b) : m≤(shoreSet s b).card*3 := by
    rw [←BKWCubicShores.shore_degree_sum G s bp b]
    calc
      _ ≤ ∑ _ ∈ shoreSet s b, 3 := sum_le_sum (fun x _ => (BKWSectionSeven.degree_le_max G x).trans cap)
      _ = _ := by simp
  have := shore_sum s
  have := bound false
  have := bound true
  omega

theorem solve_correct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : n≤11) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ i, maxDegree G+2≤(V.get i).toFinset.card) (he : ∀ e, maxDegree G+1≤(E.get e).toFinset.card) :
    ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨_,ok⟩ := BKWElevenCubicWidth.eleven G hs s bp cap ord V E hv he
  exact solve_of_coloring _ _ _ ok

theorem time (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ord : n≤11) (V : Input n ℕ) (E : Input m ℕ) :
    (paint G V E).cost≤(1+inputLength V E*(3+26*(inputLength V E+2)))^27 := by
  have bound := slots G s bp cap ord
  have len (i) : (raw V E i).length ≤ inputLength V E :=
    single_le_sum (f:=fun i => (raw V E i).length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply (cost_bound 26 (inputLength V E) (n+m) (raw V E) (adj G) bound len).trans
  rw [←show scale 26 (inputLength V E) = 1+inputLength V E*(3+26*(inputLength V E+2)) by unfold scale branchCharge; ring]
  exact Nat.pow_le_pow_right (by simp [scale]) (by omega)

def test : Multi 11 15 :=
  ⟨#v[0,6,0,5,1,5,2,6,4,8,3,9,4,10,4],#v[5,0,7,1,6,2,7,3,7,1,8,2,9,3,10],by decide⟩

def side (x : Fin 11) := decide (5≤x.val)

theorem tight : maxDegree test=3 ∧ (BKWTwoHighShore.hard test side).card=3 ∧
    (∀ x, 2≤(star test x).card) ∧ 11+15=26 := by decide

theorem test_lists : mixedChoosable test 5 4 := by
  have bi : twoColor test univ side := by
    have ends : ∀ e, side (test.first.get e)≠side (test.second.get e) := by decide
    rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ends e
    · exact (ends e).symm
  have result := BKWElevenCubicWidth.eleven test (by unfold simple Function.Injective; decide) side bi tight.1.le le_rfl
  rwa [tight.1] at result

end MathPapers.Combinatorics.BKWElevenCubicAlgorithm
