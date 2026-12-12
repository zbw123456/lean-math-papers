import MathPapers.Combinatorics.BKWThresholdFixed

/-! Regular graphs and local degree-plus-two vertex budgets. -/
namespace MathPapers.Combinatorics.BKWThresholdRegular
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring MZNCompleteBipartite BKWDecomposition BKWThresholdFixed
  ERTCoreLists BKWThresholdDrop BKWSectionSevenQuestions
variable {n m D : ℕ}

def localBudget (G : Multi n m) (x) := (star G x).card + 2

theorem degree_two (G : Multi n m) : Demand G (localBudget G) ↔ twoOn G univ := by
  constructor
  · intro h L width
    obtain ⟨f,mem,proper⟩ := h L (fun x => by simpa [localBudget] using width x (mem_univ _))
    exact ⟨f,fun x _ => mem x,fun x _ y _ => proper x y⟩
  · intro h L width
    obtain ⟨f,mem,proper⟩ := h L (fun x _ => by simpa [localBudget] using width x)
    exact ⟨f,fun x => mem x (mem_univ _),fun x y => proper x (mem_univ _) y (mem_univ _)⟩

theorem local_iff (G : Multi n m) (b : ℕ) :
    Universal G (localBudget G) b ↔ twoOn G univ :=
  (iff_universal G _ b).trans (degree_two G)

theorem core (G : Multi n m) (b : ℕ) :
    Universal G (localBudget G) b ↔ twoOn G (BKWCoreSets.core G) :=
  (local_iff G b).trans (core_iff G).symm

theorem regular (G : Multi n m) (regularity : ∀ x, (star G x).card = D) (b : ℕ) :
    Universal G (fun _ => D+2) b ↔ twoOn G univ := by
  have eq : localBudget G = fun _ => D+2 := funext fun x => congrArg (· + 2) (regularity x)
  rw [←eq]
  exact local_iff G b

theorem fixed (G : Multi n m) (regularity : ∀ x, (star G x).card = D) (E : Input m ℕ)
    (w : Vector ℕ m) (good : coloring G E w) :
    Extends G (fun _ => D+2) E w ↔ twoOn G univ :=
  (iff_demand G _ E w good).trans ((iff_universal G _ 0).symm.trans (regular G regularity 0))

theorem mixed (G : Multi n m) (bp : Bip G) (q : ℕ) (ok : Demand G (fun _ => q)) :
    mixedChoosable G q (maxDegree G) := by
  intro V E hv he
  obtain ⟨w,_,good⟩ := edgeStage_correct G E bp he
  obtain ⟨v,h⟩ := sufficient G _ E w good ok V hv
  exact ⟨(v,w),h⟩

end MathPapers.Combinatorics.BKWThresholdRegular
