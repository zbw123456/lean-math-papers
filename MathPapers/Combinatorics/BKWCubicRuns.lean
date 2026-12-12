import MathPapers.Combinatorics.BKWCubicAlgorithm

/-! Run the search on both eight-vertex hosts and check the returned assignments independently. -/
namespace MathPapers.Combinatorics.BKWCubicRuns
open BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice BKWSectionSevenQuestions BKWCubicAlgorithm

def cubeColors : Vector ℕ 8 × Vector ℕ 12 := (#v[0,1,2,3,0,1,2,3],#v[2,3,1,3,0,2,1,3,0,2,0,1])

def splitColors : Vector ℕ 8 × Vector ℕ 11 := (#v[0,0,0,0,4,4,4,1],#v[1,2,3,2,3,1,3,1,2,3,2])

theorem cube_legal : totalLegal BKWCubicCube.graph (palette 8 4) (palette 12 4) cubeColors := by
  constructor
  · constructor <;> decide
  · constructor
    · constructor <;> decide
    · decide

theorem split_legal : totalLegal BKWCubicSplit.graph (palette 8 5) (palette 11 4) splitColors := by
  constructor
  · constructor <;> decide
  · constructor
    · constructor <;> decide
    · decide

#guard solve BKWCubicCube.graph (palette 8 4) (palette 12 4) == some cubeColors
#guard solve BKWCubicSplit.graph (palette 8 5) (palette 11 4) == some splitColors
#guard (paint BKWCubicCube.graph (palette 8 4) (palette 12 4)).cost == 222481
#guard (paint BKWCubicSplit.graph (palette 8 5) (palette 11 4)).cost == 149578

def isolates (n : ℕ) : Multi n 0 := ⟨#v[],#v[],fun e => Fin.elim0 e⟩

example : solve (isolates 0) #v[] #v[] = some (#v[],#v[]) := by decide
example : solve (isolates 1) #v[[]] #v[] = none := by decide
example : solve (isolates 2) #v[[5,5],[5,7]] #v[] = some (#v[5,5],#v[]) := by decide

end MathPapers.Combinatorics.BKWCubicRuns
