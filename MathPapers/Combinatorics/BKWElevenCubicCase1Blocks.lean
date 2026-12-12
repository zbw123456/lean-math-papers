import MathPapers.Combinatorics.BKWHostSixLight

/-! Bounded signed-grid joins for a three-column board. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCase1Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(0,[]),(1,[]),(1,[0]),(2,[]),(2,[0]),(2,[0,1]),(2,[1,0]),(3,[3,1]),(3,[4,0,2]),(3,[5,0]),(3,[0,1,8]),(3,[1,2,0,4]),(4,[2,7,0,5]),(3,[0,1,5,6]),(3,[3,0,6,12]),(4,[5,12,4,0,13]),(4,[3,12,0,2,8,1])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 9)) :=
  [⟨144,[3,1,0,2,1,0,1,0,0],0,by decide⟩,
   ⟨-144,[1,3,0,2,1,0,1,0,0],0,by decide⟩,
   ⟨-288,[3,2,0,1,2,0,1,0,0],0,by decide⟩,
   ⟨288,[2,3,0,1,2,0,1,0,0],0,by decide⟩]

private theorem join0 : scan (tail 4) [0,1,0,0] = 0 :=
  (assemble ((tail 4).take 5) (tail 9) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 9)) :=
  [⟨48,[3,0,1,2,0,1,1,0,0],0,by decide⟩,
   ⟨-48,[0,3,1,2,0,1,1,0,0],0,by decide⟩,
   ⟨-144,[3,2,1,0,2,1,1,0,0],-644972544,by decide⟩,
   ⟨144,[2,3,1,0,2,1,1,0,0],0,by decide⟩]

private theorem join1 : scan (tail 4) [1,1,0,0] = 92876046336 :=
  (assemble ((tail 4).take 5) (tail 9) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 9)) :=
  [⟨96,[3,0,2,1,0,2,1,0,0],0,by decide⟩,
   ⟨-96,[0,3,2,1,0,2,1,0,0],0,by decide⟩,
   ⟨-144,[3,1,2,0,1,2,1,0,0],0,by decide⟩,
   ⟨144,[1,3,2,0,1,2,1,0,0],0,by decide⟩]

private theorem join2 : scan (tail 4) [2,1,0,0] = 0 :=
  (assemble ((tail 4).take 5) (tail 9) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 9)) :=
  [⟨144,[3,1,0,2,1,0,0,1,0],0,by decide⟩,
   ⟨-144,[1,3,0,2,1,0,0,1,0],0,by decide⟩,
   ⟨-288,[3,2,0,1,2,0,0,1,0],429981696,by decide⟩,
   ⟨288,[2,3,0,1,2,0,0,1,0],0,by decide⟩]

private theorem join3 : scan (tail 4) [0,0,1,0] = -123834728448 :=
  (assemble ((tail 4).take 5) (tail 9) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 9)) :=
  [⟨48,[3,0,1,2,0,1,0,1,0],0,by decide⟩,
   ⟨-48,[0,3,1,2,0,1,0,1,0],0,by decide⟩,
   ⟨-144,[3,2,1,0,2,1,0,1,0],0,by decide⟩,
   ⟨144,[2,3,1,0,2,1,0,1,0],0,by decide⟩]

private theorem join4 : scan (tail 4) [1,0,1,0] = 0 :=
  (assemble ((tail 4).take 5) (tail 9) _ data4 (by decide)).trans (by decide)

private def data5 : List (Entry (tail 9)) :=
  [⟨96,[3,0,2,1,0,2,0,1,0],0,by decide⟩,
   ⟨-96,[0,3,2,1,0,2,0,1,0],0,by decide⟩,
   ⟨-144,[3,1,2,0,1,2,0,1,0],0,by decide⟩,
   ⟨144,[1,3,2,0,1,2,0,1,0],0,by decide⟩]

private theorem join5 : scan (tail 4) [2,0,1,0] = 0 :=
  (assemble ((tail 4).take 5) (tail 9) _ data5 (by decide)).trans (by decide)

private def data6 : List (Entry (tail 4)) :=
  [⟨-1,[0,1,0,0],0,join0⟩,
   ⟨2,[1,1,0,0],92876046336,join1⟩,
   ⟨-1,[2,1,0,0],0,join2⟩,
   ⟨1,[0,0,1,0],-123834728448,join3⟩,
   ⟨-2,[1,0,1,0],0,join4⟩,
   ⟨1,[2,0,1,0],0,join5⟩]

private theorem join6 : scan (tail 0) [] = 61917364224 :=
  (assemble ((tail 0).take 4) (tail 4) _ data6 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = 61917364224 := join6

end MathPapers.Combinatorics.BKWElevenCubicCase1Blocks
