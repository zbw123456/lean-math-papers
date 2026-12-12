import MathPapers.Combinatorics.BKWLatinRowCert4

/-! Kernel checks for four blocks of thirty candidate rows. -/
namespace MathPapers.Combinatorics.BKWLatinRowCert5

open BKWLatinRowBlocks

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem block_20 : Good 20 := by decide

theorem block_21 : Good 21 := by decide

theorem block_22 : Good 22 := by decide

theorem block_23 : Good 23 := by decide

end MathPapers.Combinatorics.BKWLatinRowCert5
