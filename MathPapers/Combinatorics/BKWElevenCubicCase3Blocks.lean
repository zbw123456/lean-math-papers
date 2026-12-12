import MathPapers.Combinatorics.BKWHostSixLight

/-! Bounded signed-grid joins for a three-column board. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCase3Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(0,[]),(1,[]),(2,[0]),(2,[0,1]),(2,[0,1]),(3,[1,2,3]),(2,[1,3]),(2,[0]),(3,[2,1,0]),(4,[4,0,2,1]),(4,[6,0,4,1]),(3,[0,5,2]),(2,[0,4]),(2,[1,11,0]),(3,[10,12,0]),(4,[4,0,3,1,2]),(3,[6,0,8,3])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 10)) :=
  [⟨10368,[3,1,0,2,3,0,2,1,0,0],497664,by decide⟩,
   ⟨-13824,[4,1,0,2,3,0,2,1,0,0],0,by decide⟩,
   ⟨-10368,[3,0,1,2,3,0,2,1,0,0],-2488320,by decide⟩,
   ⟨13824,[4,0,1,2,3,0,2,1,0,0],-4478976,by decide⟩]

private theorem join0 : scan (tail 5) [0,2,1,0,0] = -30958682112 :=
  (assemble ((tail 5).take 5) (tail 10) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 10)) :=
  [⟨5184,[3,2,0,1,3,0,1,2,0,0],1990656,by decide⟩,
   ⟨-6912,[4,2,0,1,3,0,1,2,0,0],0,by decide⟩,
   ⟨-5184,[3,0,2,1,3,0,1,2,0,0],-4976640,by decide⟩,
   ⟨6912,[4,0,2,1,3,0,1,2,0,0],-7962624,by decide⟩]

private theorem join1 : scan (tail 5) [0,1,2,0,0] = -18919194624 :=
  (assemble ((tail 5).take 5) (tail 10) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 10)) :=
  [⟨6912,[3,1,0,2,3,1,2,0,1,0],3483648,by decide⟩,
   ⟨-10368,[4,1,0,2,3,1,2,0,1,0],5971968,by decide⟩,
   ⟨-6912,[3,0,1,2,3,1,2,0,1,0],-497664,by decide⟩,
   ⟨10368,[4,0,1,2,3,1,2,0,1,0],0,by decide⟩]

private theorem join2 : scan (tail 5) [1,2,0,1,0] = -34398535680 :=
  (assemble ((tail 5).take 5) (tail 10) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 10)) :=
  [⟨6912,[3,2,1,0,3,1,0,2,1,0],1492992,by decide⟩,
   ⟨-10368,[4,2,1,0,3,1,0,2,1,0],0,by decide⟩,
   ⟨-6912,[3,1,2,0,3,1,0,2,1,0],-3483648,by decide⟩,
   ⟨10368,[4,1,2,0,3,1,0,2,1,0],-4976640,by decide⟩]

private theorem join3 : scan (tail 5) [1,0,2,1,0] = -17199267840 :=
  (assemble ((tail 5).take 5) (tail 10) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 5)) :=
  [⟨8,[0,2,1,0,0],-30958682112,join0⟩,
   ⟨-8,[0,1,2,0,0],-18919194624,join1⟩,
   ⟨-4,[1,2,0,1,0],-34398535680,join2⟩,
   ⟨4,[1,0,2,1,0],-17199267840,join3⟩]

private theorem join4 : scan (tail 0) [] = -27518828544 :=
  (assemble ((tail 0).take 5) (tail 5) _ data4 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = -27518828544 := join4

end MathPapers.Combinatorics.BKWElevenCubicCase3Blocks
