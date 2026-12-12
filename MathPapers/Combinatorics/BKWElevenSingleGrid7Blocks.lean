import MathPapers.Combinatorics.BKWHostSixLight

/-! Bounded signed-grid joins for the four-row remainder. -/
namespace MathPapers.Combinatorics.BKWElevenSingleGrid7Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(0,[]),(1,[0]),(2,[1,0]),(2,[2,1]),(3,[0,2]),(3,[1,3,0]),(4,[2,4,1,0]),(3,[4,1]),(3,[4,0,2]),(3,[0,1,3]),(3,[5,0]),(3,[7,6,0]),(3,[0,7,1]),(4,[6,2,3]),(4,[11,6,7,0]),(4,[2,0,8,1]),(5,[12,0,1,9,2]),(5,[16,8,0,14,9,2]),(5,[6,9,1,7,8,4]),(4,[1,16,11,4]),(4,[1,0,9,10,6]),(4,[8,5,1,0]),(5,[4,3,0,2,1]),(5,[0,11,6,1,10,7])]

def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 20)) :=
  [⟨4478976000,[4,0,3,5,0,1,3,2,3,1,2,1,0,4,3,0,2,2,1,0],0,by decide⟩,
   ⟨-4478976000,[4,4,3,5,0,1,3,2,3,1,2,1,0,4,3,0,2,2,1,0],-33177600,by decide⟩,
   ⟨-8957952000,[3,0,4,5,0,1,3,2,3,1,2,1,0,4,3,0,2,2,1,0],8294400,by decide⟩,
   ⟨8957952000,[3,4,4,5,0,1,3,2,3,1,2,1,0,4,3,0,2,2,1,0],-24883200,by decide⟩]

theorem join0 : scan (tail 15) [1,3,2,3,1,2,1,0,4,3,0,2,2,1,0] = -148601674137600000 :=
  (assemble ((tail 15).take 5) (tail 20) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 15)) :=
  [⟨-10368,[1,0,2,3,1,2,1,0,4,3,0,2,2,1,0],148601674137600000,by decide⟩,
   ⟨31104,[3,0,2,3,1,2,1,0,4,3,0,2,2,1,0],198135565516800000,by decide⟩,
   ⟨-20736,[1,3,2,3,1,2,1,0,4,3,0,2,2,1,0],-148601674137600000,join0⟩,
   ⟨31104,[1,0,2,1,3,2,1,0,4,3,0,2,2,1,0],-148601674137600000,by decide⟩,
   ⟨-93312,[3,0,2,1,3,2,1,0,4,3,0,2,2,1,0],0,by decide⟩,
   ⟨62208,[3,1,2,1,3,2,1,0,4,3,0,2,2,1,0],-99067782758400000,by decide⟩]

theorem join1 : scan (tail 10) [2,1,0,4,3,0,2,2,1,0] = -3081404314917273600000 :=
  (assemble ((tail 10).take 5) (tail 15) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 20)) :=
  [⟨-26873856000,[4,4,3,5,3,0,1,2,1,3,2,0,1,4,3,0,2,2,1,0],0,by decide⟩,
   ⟨47775744000,[3,4,4,5,3,0,1,2,1,3,2,0,1,4,3,0,2,2,1,0],0,by decide⟩]

theorem join2 : scan (tail 15) [0,1,2,1,3,2,0,1,4,3,0,2,2,1,0] = 0 :=
  (assemble ((tail 15).take 5) (tail 20) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 15)) :=
  [⟨20736,[3,0,2,3,1,2,0,1,4,3,0,2,2,1,0],0,by decide⟩,
   ⟨-20736,[0,3,2,3,1,2,0,1,4,3,0,2,2,1,0],0,by decide⟩,
   ⟨-62208,[3,0,2,1,3,2,0,1,4,3,0,2,2,1,0],0,by decide⟩,
   ⟨20736,[0,1,2,1,3,2,0,1,4,3,0,2,2,1,0],0,join2⟩,
   ⟨41472,[3,1,2,1,3,2,0,1,4,3,0,2,2,1,0],0,by decide⟩]

theorem join3 : scan (tail 10) [2,0,1,4,3,0,2,2,1,0] = 0 :=
  (assemble ((tail 10).take 5) (tail 15) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 10)) :=
  [⟨-31104,[2,1,0,4,3,0,2,2,1,0],-3081404314917273600000,join1⟩,
   ⟨31104,[2,0,1,4,3,0,2,2,1,0],0,join3⟩]

theorem join4 : scan (tail 5) [0,2,2,1,0] = 95843999811186878054400000 :=
  (assemble ((tail 5).take 5) (tail 10) _ data4 (by decide)).trans (by decide)

private def data5 : List (Entry (tail 15)) :=
  [⟨20736,[0,1,2,1,0,2,3,1,4,0,3,2,2,1,0],0,by decide⟩,
   ⟨41472,[3,1,2,1,0,2,3,1,4,0,3,2,2,1,0],222902511206400000,by decide⟩,
   ⟨-62208,[0,3,2,1,0,2,3,1,4,0,3,2,2,1,0],-198135565516800000,by decide⟩,
   ⟨-41472,[3,0,2,0,1,2,3,1,4,0,3,2,2,1,0],297203348275200000,by decide⟩,
   ⟨41472,[0,3,2,0,1,2,3,1,4,0,3,2,2,1,0],-297203348275200000,by decide⟩]

theorem join5 : scan (tail 10) [2,3,1,4,0,3,2,2,1,0] = -3081404314917273600000 :=
  (assemble ((tail 10).take 5) (tail 15) _ data5 (by decide)).trans (by decide)

private def data6 : List (Entry (tail 15)) :=
  [⟨62208,[0,1,2,1,0,2,1,3,4,0,3,2,2,1,0],198135565516800000,by decide⟩,
   ⟨-186624,[0,3,2,1,0,2,1,3,4,0,3,2,2,1,0],0,by decide⟩,
   ⟨124416,[1,3,2,1,0,2,1,3,4,0,3,2,2,1,0],74300837068800000,by decide⟩,
   ⟨-41472,[1,0,2,0,1,2,1,3,4,0,3,2,2,1,0],297203348275200000,by decide⟩,
   ⟨124416,[0,3,2,0,1,2,1,3,4,0,3,2,2,1,0],-99067782758400000,by decide⟩,
   ⟨-82944,[1,3,2,0,1,2,1,3,4,0,3,2,2,1,0],0,by decide⟩]

theorem join6 : scan (tail 10) [2,1,3,4,0,3,2,2,1,0] = -3081404314917273600000 :=
  (assemble ((tail 10).take 5) (tail 15) _ data6 (by decide)).trans (by decide)

private def data7 : List (Entry (tail 10)) :=
  [⟨-15552,[2,3,1,4,0,3,2,2,1,0],-3081404314917273600000,join5⟩,
   ⟨15552,[2,1,3,4,0,3,2,2,1,0],-3081404314917273600000,join6⟩]

theorem join7 : scan (tail 5) [3,2,2,1,0] = 0 :=
  (assemble ((tail 5).take 5) (tail 10) _ data7 (by decide)).trans (by decide)

private def data8 : List (Entry (tail 5)) :=
  [⟨-8,[0,2,2,1,0],95843999811186878054400000,join4⟩,
   ⟨8,[3,2,2,1,0],0,join7⟩]

theorem join8 : scan (tail 0) [] = -766751998489495024435200000 :=
  (assemble ((tail 0).take 5) (tail 5) _ data8 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = -766751998489495024435200000 := join8

end MathPapers.Combinatorics.BKWElevenSingleGrid7Blocks
