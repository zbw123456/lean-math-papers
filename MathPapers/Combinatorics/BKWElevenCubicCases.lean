import MathPapers.Combinatorics.BKWElevenCubicCase0
import MathPapers.Combinatorics.BKWElevenCubicCase1
import MathPapers.Combinatorics.BKWElevenCubicCase2
import MathPapers.Combinatorics.BKWElevenCubicCase3
import MathPapers.Combinatorics.BKWElevenCubicCase4
import MathPapers.Combinatorics.BKWElevenCubicCase5
import MathPapers.Combinatorics.BKWElevenCubicCase6

/-! The seven signed coefficients give all required table colourings. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCases
open BKWElevenCubicTables

theorem lists (h : Fin 7) : admits (graph h) := by
  fin_cases h
  · exact BKWElevenCubicCase0.lists
  · exact BKWElevenCubicCase1.lists
  · exact BKWElevenCubicCase2.lists
  · exact BKWElevenCubicCase3.lists
  · exact BKWElevenCubicCase4.lists
  · exact BKWElevenCubicCase5.lists
  · exact BKWElevenCubicCase6.lists

end MathPapers.Combinatorics.BKWElevenCubicCases
