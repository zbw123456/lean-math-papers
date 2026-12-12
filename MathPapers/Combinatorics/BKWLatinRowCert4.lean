import MathPapers.Combinatorics.BKWLatinRowCert3

/-! Kernel checks for four blocks of thirty candidate rows. -/
namespace MathPapers.Combinatorics.BKWLatinRowCert4

open BKWLatinRowBlocks

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem block_16 : Good 16 := by decide

theorem block_17 : Good 17 := by decide

theorem block_18 : Good 18 := by decide

theorem block_19 : Good 19 := by decide

end MathPapers.Combinatorics.BKWLatinRowCert4
