import MathPapers.Combinatorics.BKWTwoBankWidth

/-! The two rows and one column are saturated, and the graph is not
simple. An empty table checks the zero-degree endpoint. -/
namespace MathPapers.Combinatorics.BKWTwoBankExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWSectionSevenQuestions BKWBalancedOrder BKWTwoBankWidth

def sample : Multi 5 10 :=
  ⟨#v[0,2,1,1,2,0,3,1,0,4],#v[2,0,2,2,1,3,0,3,4,1],by decide⟩

def side (x : Fin 5) := decide (2≤x.val)

theorem bipartite : twoColor sample univ side := by
  have sep : ∀ i, side (sample.first.get i)≠side (sample.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact sep e
  · exact (sep e).symm

theorem profile : maxDegree sample=5 ∧ (star sample 2).card=5 ∧
    (nbr sample univ 2).card=2 ∧ (∀ x∈shoreSet side false, (nbr sample univ x).card=3) ∧
    (shoreSet side false).card=2 := by decide

theorem parallel : mixedChoosable sample 7 6 := by
  have h := narrow sample side bipartite profile.2.2.2.2.le
  rwa [profile.1] at h

def emptyGraph : Multi 0 0 := ⟨#v[],#v[],by decide⟩

theorem empty : mixedChoosable emptyGraph 2 1 := by
  have bp : twoColor emptyGraph univ (fun _ => false) := by intro x; exact Fin.elim0 x
  have h := narrow emptyGraph _ bp (by decide)
  rwa [show maxDegree emptyGraph=0 by decide] at h

end MathPapers.Combinatorics.BKWTwoBankExamples
