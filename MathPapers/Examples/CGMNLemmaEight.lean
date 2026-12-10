import MathPapers.Combinatorics.CGMNLemmaEight

namespace MathPapers.Examples.CGMNLemmaEight

open MathPapers.Combinatorics CGMNLemmaEight BKWCompleteBipartite BKWTotalColoring

-- With zero-based indices, the high-degree positions in the last row of
-- K₃,₄ consist only of the second column.
#guard (List.finRange 4).map (JanssenRectangle.high (2 : Fin 3)) == [0,1,0,0]
#guard (List.finRange 4).map (JanssenRectangle.rowRank (2 : Fin 3)) == [2,3,0,1]
#guard (List.finRange 4).map (JanssenRectangle.colRank (2 : Fin 3)) == [1,1,3,2]

-- The minimum paper value t=3. The right shore really has just three
-- distinct colours per list, including one row with a repeated label.
example :
    let V := #v[[0,1,2,3,4],[1,2,3,4,5],[0,2,4,0],[0,1,2],[1,2,3]]
    let E := #v[[0,1,2,3],[0,2,3,4],[1,2,3,4],[0,1,2,3],[1,2,3,4],[0,1,2,4]]
    ∃ z, totalLegal (graph 2 3) V E z := by
  apply lemma_8_total 3 (by decide) <;> decide

-- These are universal list assignments, including the boundary below t=3
-- and a board that needs genuinely new rows before restriction.
example : BKWSectionSevenQuestions.mixedChoosable (graph 1 2) 4 3 := by
  simpa only [maximum (a := 1) (t := 2) (by decide) (by decide)] using
    conjecture_C_rectangular (a := 1) (t := 2) (by decide) (by decide)

example : BKWSectionSevenQuestions.mixedChoosable (graph 3 6) 8 7 := by
  simpa only [maximum (a := 3) (t := 6) (by decide) (by decide)] using
    conjecture_C_rectangular (a := 3) (t := 6) (by decide) (by decide)

end MathPapers.Examples.CGMNLemmaEight
