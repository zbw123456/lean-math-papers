import MathPapers.Combinatorics.BKWHostSixLight

/-! Bounded signed-grid joins for a three-column board. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCase5Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(1,[]),(1,[0]),(2,[1,0]),(1,[2]),(3,[1,0,3]),(3,[2,4,3]),(2,[3,4]),(1,[]),(2,[0]),(3,[3,0,1]),(3,[0,4,6]),(2,[0,2,7]),(4,[7,1,0,8]),(4,[0,10,2,3,7]),(4,[0,4,5,6]),(3,[2,0,3,6]),(2,[1,8])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 10)) :=
  [⟨144,[2,1,0,0,3,3,1,2,1,0],13934592,by decide⟩,
   ⟨-144,[1,2,0,0,3,3,1,2,1,0],-27869184,by decide⟩,
   ⟨-72,[2,0,1,0,3,3,1,2,1,0],23887872,by decide⟩,
   ⟨72,[0,2,1,0,3,3,1,2,1,0],-23887872,by decide⟩]

private theorem join0 : scan (tail 5) [3,1,2,1,0] = 2579890176 :=
  (assemble ((tail 5).take 5) (tail 10) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 10)) :=
  [⟨144,[2,1,0,1,3,3,0,2,0,1],31850496,by decide⟩,
   ⟨-144,[1,2,0,1,3,3,0,2,0,1],-31850496,by decide⟩,
   ⟨-72,[2,0,1,1,3,3,0,2,0,1],55738368,by decide⟩,
   ⟨72,[0,2,1,1,3,3,0,2,0,1],-27869184,by decide⟩]

private theorem join1 : scan (tail 5) [3,0,2,0,1] = 3153199104 :=
  (assemble ((tail 5).take 5) (tail 10) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 5)) :=
  [⟨-12,[3,1,2,1,0],2579890176,join0⟩,
   ⟨12,[3,0,2,0,1],3153199104,join1⟩]

private theorem join2 : scan (tail 0) [] = 6879707136 :=
  (assemble ((tail 0).take 5) (tail 5) _ data2 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = 6879707136 := join2

end MathPapers.Combinatorics.BKWElevenCubicCase5Blocks
