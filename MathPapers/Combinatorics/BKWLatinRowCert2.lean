import MathPapers.Combinatorics.BKWLatinRowCert1

/-! Kernel checks for four blocks of thirty candidate rows. -/
namespace MathPapers.Combinatorics.BKWLatinRowCert2

open BKWLatinRowBlocks

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem block_8 : Good 8 := by decide

theorem block_9 : Good 9 := by decide

theorem block_10 : Good 10 := by decide

theorem block_11 : Good 11 := by decide

end MathPapers.Combinatorics.BKWLatinRowCert2
