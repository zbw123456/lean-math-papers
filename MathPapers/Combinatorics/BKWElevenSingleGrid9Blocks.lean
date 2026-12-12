import MathPapers.Combinatorics.BKWElevenSingleGrid9Blocks2

namespace MathPapers.Combinatorics.BKWElevenSingleGrid9Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data180 : List (Entry (tail 5)) :=
  [⟨-24,[0,3,2,1,0],17970749964597539635200000,join93⟩,
   ⟨24,[3,3,2,1,0],5990249988199179878400000,join179⟩]

theorem join180 : scan (tail 0) [] = -287531999433560634163200000 :=
  (assemble ((tail 0).take 5) (tail 5) _ data180 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = -287531999433560634163200000 := join180

end MathPapers.Combinatorics.BKWElevenSingleGrid9Blocks
