import MathPapers.Combinatorics.BKWLatinRowCert0

/-! Kernel checks for four blocks of thirty candidate rows. -/
namespace MathPapers.Combinatorics.BKWLatinRowCert1

open BKWLatinRowBlocks

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem block_4 : Good 4 := by decide

theorem block_5 : Good 5 := by decide

theorem block_6 : Good 6 := by decide

theorem block_7 : Good 7 := by decide

end MathPapers.Combinatorics.BKWLatinRowCert1
