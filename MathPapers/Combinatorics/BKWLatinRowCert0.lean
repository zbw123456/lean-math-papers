import MathPapers.Combinatorics.BKWLatinRowBlocks

/-! Kernel checks for four blocks of thirty candidate rows. -/
namespace MathPapers.Combinatorics.BKWLatinRowCert0

open BKWLatinRowBlocks

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem block_0 : Good 0 := by decide

theorem block_1 : Good 1 := by decide

theorem block_2 : Good 2 := by decide

theorem block_3 : Good 3 := by decide

end MathPapers.Combinatorics.BKWLatinRowCert0
