import MathPapers.Combinatorics.BKWHostSixLight

/-! Bounded signed-grid joins for a three-column board. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCase6Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(1,[]),(1,[0]),(2,[1,0]),(1,[]),(2,[1,0]),(2,[0,1]),(2,[4]),(2,[6,0]),(2,[0,1,2]),(3,[1,2,0]),(3,[0,1,4]),(3,[1,3,10]),(3,[2,5,10]),(4,[1,0,12,11,10]),(4,[3,8,9,10]),(3,[1,0,12,10]),(2,[1,12])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 10)) :=
  [⟨96,[3,1,2,0,2,1,0,2,1,0],-50761728,by decide⟩,
   ⟨-96,[3,0,1,2,2,1,0,2,1,0],-56733696,by decide⟩]

private theorem join0 : scan (tail 5) [1,0,2,1,0] = 573308928 :=
  (assemble ((tail 5).take 5) (tail 10) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 10)) :=
  [⟨96,[3,1,2,0,2,0,1,2,1,0],-44789760,by decide⟩,
   ⟨-96,[3,0,1,2,2,0,1,2,1,0],-49268736,by decide⟩]

private theorem join1 : scan (tail 5) [0,1,2,1,0] = 429981696 :=
  (assemble ((tail 5).take 5) (tail 10) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 10)) :=
  [⟨96,[3,0,2,1,2,1,0,2,0,1],-56733696,by decide⟩,
   ⟨-96,[3,1,0,2,2,1,0,2,0,1],-50761728,by decide⟩]

private theorem join2 : scan (tail 5) [1,0,2,0,1] = -573308928 :=
  (assemble ((tail 5).take 5) (tail 10) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 10)) :=
  [⟨96,[3,0,2,1,2,0,1,2,0,1],-49268736,by decide⟩,
   ⟨-96,[3,1,0,2,2,0,1,2,0,1],-44789760,by decide⟩]

private theorem join3 : scan (tail 5) [0,1,2,0,1] = -429981696 :=
  (assemble ((tail 5).take 5) (tail 10) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 5)) :=
  [⟨4,[1,0,2,1,0],573308928,join0⟩,
   ⟨-4,[0,1,2,1,0],429981696,join1⟩,
   ⟨-4,[1,0,2,0,1],-573308928,join2⟩,
   ⟨4,[0,1,2,0,1],-429981696,join3⟩]

private theorem join4 : scan (tail 0) [] = 1146617856 :=
  (assemble ((tail 0).take 5) (tail 5) _ data4 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = 1146617856 := join4

end MathPapers.Combinatorics.BKWElevenCubicCase6Blocks
