import MathPapers.Combinatorics.BKWHostSixLight

/-! Bounded signed-grid joins for a three-column board. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCase4Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(1,[]),(1,[]),(1,[0]),(2,[0,1]),(2,[1,2]),(3,[2,0,3]),(3,[1,5]),(2,[2,0]),(1,[0]),(3,[3,2,8]),(3,[4,0,2,1]),(4,[8,5,0,1]),(4,[0,1,4,3]),(4,[10,0,8,5,6]),(4,[2,0,4,7,13]),(2,[0,14]),(2,[3,7])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 15)) :=
  [⟨-2239488,[2,0,3,0,2,1,0,1,3,3,2,2,1,0,0],4,by decide⟩,
   ⟨8957952,[4,0,3,0,2,1,0,1,3,3,2,2,1,0,0],4,by decide⟩,
   ⟨-2239488,[2,4,3,0,2,1,0,1,3,3,2,2,1,0,0],4,by decide⟩,
   ⟨3981312,[2,0,4,0,2,1,0,1,3,3,2,2,1,0,0],4,by decide⟩,
   ⟨-15925248,[4,0,4,0,2,1,0,1,3,3,2,2,1,0,0],4,by decide⟩,
   ⟨-2239488,[2,0,3,4,2,1,0,1,3,3,2,2,1,0,0],4,by decide⟩,
   ⟨-2239488,[2,4,3,4,2,1,0,1,3,3,2,2,1,0,0],4,by decide⟩]

private theorem join0 : scan (tail 10) [1,0,1,3,3,2,2,1,0,0] = -47775744 :=
  (assemble ((tail 10).take 5) (tail 15) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 10)) :=
  [⟨-216,[2,1,0,1,3,2,2,1,0,0],0,by decide⟩,
   ⟨1296,[1,1,0,3,3,2,2,1,0,0],-23887872,by decide⟩,
   ⟨-648,[2,1,0,3,3,2,2,1,0,0],0,by decide⟩,
   ⟨-864,[1,0,1,3,3,2,2,1,0,0],-47775744,join0⟩,
   ⟨432,[2,0,1,3,3,2,2,1,0,0],0,by decide⟩]

private theorem join1 : scan (tail 5) [2,2,1,0,0] = 10319560704 :=
  (assemble ((tail 5).take 5) (tail 10) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 10)) :=
  [⟨-216,[2,1,0,1,3,2,2,0,1,0],0,by decide⟩,
   ⟨1296,[1,1,0,3,3,2,2,0,1,0],-15925248,by decide⟩,
   ⟨-648,[2,1,0,3,3,2,2,0,1,0],0,by decide⟩,
   ⟨-864,[1,0,1,3,3,2,2,0,1,0],-15925248,by decide⟩,
   ⟨432,[2,0,1,3,3,2,2,0,1,0],0,by decide⟩]

private theorem join2 : scan (tail 5) [2,2,0,1,0] = -6879707136 :=
  (assemble ((tail 5).take 5) (tail 10) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 10)) :=
  [⟨-144,[2,0,1,0,3,2,2,1,0,1],0,by decide⟩,
   ⟨648,[0,1,0,3,3,2,2,1,0,1],-31850496,by decide⟩,
   ⟨-216,[2,1,0,3,3,2,2,1,0,1],0,by decide⟩,
   ⟨-432,[0,0,1,3,3,2,2,1,0,1],-47775744,by decide⟩,
   ⟨144,[2,0,1,3,3,2,2,1,0,1],0,by decide⟩]

private theorem join3 : scan (tail 5) [2,2,1,0,1] = 0 :=
  (assemble ((tail 5).take 5) (tail 10) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 15)) :=
  [⟨-884736,[2,1,3,1,2,0,1,0,3,3,2,2,0,1,1],4,by decide⟩,
   ⟨7962624,[4,1,3,1,2,0,1,0,3,3,2,2,0,1,1],4,by decide⟩,
   ⟨3538944,[2,4,3,1,2,0,1,0,3,3,2,2,0,1,1],4,by decide⟩,
   ⟨1990656,[2,1,4,1,2,0,1,0,3,3,2,2,0,1,1],4,by decide⟩,
   ⟨-17915904,[4,1,4,1,2,0,1,0,3,3,2,2,0,1,1],4,by decide⟩,
   ⟨3538944,[2,1,3,4,2,0,1,0,3,3,2,2,0,1,1],4,by decide⟩,
   ⟨-14155776,[2,4,3,4,2,0,1,0,3,3,2,2,0,1,1],4,by decide⟩]

private theorem join4 : scan (tail 10) [0,1,0,3,3,2,2,0,1,1] = -63700992 :=
  (assemble ((tail 10).take 5) (tail 15) _ data4 (by decide)).trans (by decide)

private def data5 : List (Entry (tail 10)) :=
  [⟨-144,[2,0,1,0,3,2,2,0,1,1],0,by decide⟩,
   ⟨648,[0,1,0,3,3,2,2,0,1,1],-63700992,join4⟩,
   ⟨-216,[2,1,0,3,3,2,2,0,1,1],0,by decide⟩,
   ⟨-432,[0,0,1,3,3,2,2,0,1,1],-31850496,by decide⟩,
   ⟨144,[2,0,1,3,3,2,2,0,1,1],0,by decide⟩]

private theorem join5 : scan (tail 5) [2,2,0,1,1] = -27518828544 :=
  (assemble ((tail 5).take 5) (tail 10) _ data5 (by decide)).trans (by decide)

private def data6 : List (Entry (tail 5)) :=
  [⟨4,[2,2,1,0,0],10319560704,join1⟩,
   ⟨-4,[2,2,0,1,0],-6879707136,join2⟩,
   ⟨-4,[2,2,1,0,1],0,join3⟩,
   ⟨4,[2,2,0,1,1],-27518828544,join5⟩]

private theorem join6 : scan (tail 0) [] = -41278242816 :=
  (assemble ((tail 0).take 5) (tail 5) _ data6 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = -41278242816 := join6

end MathPapers.Combinatorics.BKWElevenCubicCase4Blocks
