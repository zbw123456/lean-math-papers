import MathPapers.Combinatorics.BKWHostSixLight

/-! Bounded signed-grid joins for a three-column board. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCase2Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(0,[]),(1,[0]),(2,[0,1]),(3,[0,1,2]),(2,[1,2]),(2,[2,4]),(1,[]),(2,[0]),(2,[0]),(3,[5,0,1]),(2,[1,3]),(3,[1,7,0,4]),(4,[9,2,0,8]),(4,[0,3,4,5]),(4,[1,2,3,7]),(3,[1,0,6,4]),(3,[2,1,8,9])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 14)) :=
  [⟨124416,[3,0,1,2,2,0,1,0,1,0,3,2,1,0],15552,by decide⟩,
   ⟨-165888,[4,0,1,2,2,0,1,0,1,0,3,2,1,0],25920,by decide⟩,
   ⟨-41472,[3,4,1,2,2,0,1,0,1,0,3,2,1,0],1728,by decide⟩]

private theorem join0 : scan (tail 9) [0,1,0,1,0,3,2,1,0] = -2436562944 :=
  (assemble ((tail 9).take 5) (tail 14) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 14)) :=
  [⟨62208,[3,0,2,1,1,0,2,0,1,0,3,2,1,0],15552,by decide⟩,
   ⟨-82944,[4,0,2,1,1,0,2,0,1,0,3,2,1,0],25920,by decide⟩,
   ⟨-20736,[3,4,2,1,1,0,2,0,1,0,3,2,1,0],1728,by decide⟩]

private theorem join1 : scan (tail 9) [0,2,0,1,0,3,2,1,0] = -1218281472 :=
  (assemble ((tail 9).take 5) (tail 14) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 14)) :=
  [⟨27648,[3,1,0,2,2,1,0,1,1,0,3,2,1,0],15552,by decide⟩,
   ⟨-41472,[4,1,0,2,2,1,0,1,1,0,3,2,1,0],25056,by decide⟩,
   ⟨-27648,[3,4,0,2,2,1,0,1,1,0,3,2,1,0],2592,by decide⟩]

private theorem join2 : scan (tail 9) [1,0,1,1,0,3,2,1,0] = -680804352 :=
  (assemble ((tail 9).take 5) (tail 14) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 14)) :=
  [⟨-27648,[3,1,2,0,0,1,2,1,1,0,3,2,1,0],15552,by decide⟩,
   ⟨41472,[4,1,2,0,0,1,2,1,1,0,3,2,1,0],25056,by decide⟩,
   ⟨27648,[3,4,2,0,0,1,2,1,1,0,3,2,1,0],2592,by decide⟩]

private theorem join3 : scan (tail 9) [1,2,1,1,0,3,2,1,0] = 680804352 :=
  (assemble ((tail 9).take 5) (tail 14) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 9)) :=
  [⟨-4,[0,1,0,1,0,3,2,1,0],-2436562944,join0⟩,
   ⟨4,[2,1,0,1,0,3,2,1,0],1361608704,by decide⟩,
   ⟨8,[0,2,0,1,0,3,2,1,0],-1218281472,join1⟩,
   ⟨-8,[1,2,0,1,0,3,2,1,0],214990848,by decide⟩,
   ⟨4,[1,0,1,1,0,3,2,1,0],-680804352,join2⟩,
   ⟨-4,[2,0,1,1,0,3,2,1,0],1218281472,by decide⟩,
   ⟨-4,[0,2,1,1,0,3,2,1,0],-214990848,by decide⟩,
   ⟨4,[1,2,1,1,0,3,2,1,0],680804352,join3⟩]

private theorem join4 : scan (tail 5) [0,3,2,1,0] = -286654464 :=
  (assemble ((tail 5).take 4) (tail 9) _ data4 (by decide)).trans (by decide)

private def data5 : List (Entry (tail 5)) :=
  [⟨24,[0,3,2,1,0],-286654464,join4⟩]

private theorem join5 : scan (tail 0) [] = -6879707136 :=
  (assemble ((tail 0).take 5) (tail 5) _ data5 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = -6879707136 := join5

end MathPapers.Combinatorics.BKWElevenCubicCase2Blocks
