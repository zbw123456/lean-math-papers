import MathPapers.Combinatorics.BKWCoreSparse

namespace MathPapers.Combinatorics.BKWCoreExamples
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWCoreSets BKWCoreInduced BKWCoreTransfer

-- The last three rows attach a double bundle and a single edge to a square.
def squareWithTail : Multi 6 7 := ⟨#v[0,1,2,3,0,4,4],#v[1,2,3,0,4,0,5],by decide⟩

example : core squareWithTail = ({0,1,2,3} : Nodes 6) := by decide

example : BKWShannon.maxDegree squareWithTail = 4 := by decide

example : (nbr squareWithTail univ 0).card = 3 := by decide

theorem square_tail_mixed : BKWSectionSevenQuestions.mixedChoosable squareWithTail 6 5 :=
  BKWCoreCircuits.mixed squareWithTail ⟨fun i => i.val % 2 == 1,by unfold twoColor; decide⟩ (by decide)

example : BKWCoreTransfer.solve squareWithTail (Vector.replicate 6 (List.range 6))
    (Vector.replicate 7 (List.range 5)) #v[0,1,0,1] #v[2,3,2,3] =
    some (#v[0,1,0,1,2,1],#v[2,3,2,3,1,4,0]) := by decide

def isolated (n : ℕ) : Multi n 0 := ⟨#v[],#v[],fun e => Fin.elim0 e⟩

example : core (isolated 0) = ∅ := by decide

example : BKWCoreTransfer.solve (isolated 2) #v[[8,7],[8,9]] (#v[] : Input 0 ℕ) #v[] #v[] =
    some (#v[8,8],#v[]) := by decide

-- This core has two branch vertices with three distinct neighbours.
def thetaWithLeaf : Multi 6 7 := ⟨#v[0,0,0,1,1,1,0],#v[2,3,4,2,3,4,5],by decide⟩

example : core thetaWithLeaf = ({0,1,2,3,4} : Nodes 6) := by decide

example : (nbr thetaWithLeaf (core thetaWithLeaf) 0).card = 3 := by decide

theorem theta_leaf_mixed : BKWSectionSevenQuestions.mixedChoosable thetaWithLeaf 6 5 :=
  BKWCoreSparse.mixed thetaWithLeaf (D := 4) (by decide) ⟨fun i => 2 ≤ i.val,by unfold twoColor; decide⟩
    (by unfold BKWCoreSparse.localBound; decide)

end MathPapers.Combinatorics.BKWCoreExamples
