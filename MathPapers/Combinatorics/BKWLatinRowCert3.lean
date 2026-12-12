import MathPapers.Combinatorics.BKWLatinRowCert2

/-! Kernel checks for four blocks of thirty candidate rows. -/
namespace MathPapers.Combinatorics.BKWLatinRowCert3

open BKWLatinRowBlocks

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem block_12 : Good 12 := by decide

theorem block_13 : Good 13 := by decide

theorem block_14 : Good 14 := by decide

theorem block_15 : Good 15 := by decide

end MathPapers.Combinatorics.BKWLatinRowCert3
