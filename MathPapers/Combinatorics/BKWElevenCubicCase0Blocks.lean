import MathPapers.Combinatorics.BKWHostSixLight

/-! Bounded signed-grid joins for a three-column board. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCase0Blocks
open BKWHostSixLight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(0,[]),(0,[]),(1,[]),(2,[0]),(3,[1,0]),(4,[2,0,1]),(2,[1]),(2,[0,3]),(3,[5,1,0]),(3,[3,6,0]),(3,[0,7,1]),(3,[0,6,4]),(3,[1,0,8,4]),(4,[7,9,0,5]),(4,[4,0,3,2,1]),(4,[9,0,10,3,8]),(4,[6,0,2,7,9,8])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 13)) :=
  [⟨3888,[0,1,3,2,1,2,0,3,2,1,0,0,0],0,by decide⟩,
   ⟨-7776,[0,1,2,1,3,2,0,3,2,1,0,0,0],0,by decide⟩,
   ⟨7776,[3,1,2,1,3,2,0,3,2,1,0,0,0],0,by decide⟩,
   ⟨-23328,[0,3,2,1,3,2,0,3,2,1,0,0,0],0,by decide⟩,
   ⟨11664,[0,3,1,2,3,2,0,3,2,1,0,0,0],0,by decide⟩]

private theorem join0 : scan (tail 8) [2,0,3,2,1,0,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 13)) :=
  [⟨-31104,[2,0,3,1,2,0,1,3,2,1,0,0,0],0,by decide⟩,
   ⟨93312,[3,0,2,1,3,0,1,3,2,1,0,0,0],0,by decide⟩,
   ⟨15552,[2,0,1,2,3,0,1,3,2,1,0,0,0],0,by decide⟩,
   ⟨-46656,[3,0,1,2,3,0,1,3,2,1,0,0,0],0,by decide⟩,
   ⟨-15552,[2,3,1,2,3,0,1,3,2,1,0,0,0],0,by decide⟩]

private theorem join1 : scan (tail 8) [0,1,3,2,1,0,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 12)) :=
  [⟨-1296,[1,3,2,1,2,0,4,2,1,0,0,0],3981312,by decide⟩,
   ⟨324,[1,2,3,1,2,0,4,2,1,0,0,0],-3981312,by decide⟩,
   ⟨324,[3,2,3,1,2,0,4,2,1,0,0,0],11943936,by decide⟩,
   ⟨2916,[1,2,1,3,2,0,4,2,1,0,0,0],-11943936,by decide⟩,
   ⟨2916,[3,2,1,3,2,0,4,2,1,0,0,0],35831808,by decide⟩,
   ⟨-3888,[3,1,2,3,2,0,4,2,1,0,0,0],11943936,by decide⟩]

private theorem join2 : scan (tail 8) [2,0,4,2,1,0,0,0] = 20639121408 :=
  (assemble ((tail 8).take 4) (tail 12) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 12)) :=
  [⟨-3888,[0,3,1,2,0,1,4,2,1,0,0,0],-11943936,by decide⟩,
   ⟨432,[0,1,3,2,0,1,4,2,1,0,0,0],-19906560,by decide⟩,
   ⟨864,[3,1,3,2,0,1,4,2,1,0,0,0],-7962624,by decide⟩,
   ⟨7776,[0,2,1,3,0,1,4,2,1,0,0,0],-35831808,by decide⟩,
   ⟨3888,[3,2,1,3,0,1,4,2,1,0,0,0],0,by decide⟩,
   ⟨-2592,[0,1,2,3,0,1,4,2,1,0,0,0],-39813120,by decide⟩,
   ⟨-5184,[3,1,2,3,0,1,4,2,1,0,0,0],-15925248,by decide⟩]

private theorem join3 : scan (tail 8) [0,1,4,2,1,0,0,0] = -61917364224 :=
  (assemble ((tail 8).take 4) (tail 12) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 13)) :=
  [⟨15552,[3,0,2,1,3,2,1,4,2,1,0,0,0],-3981312,by decide⟩,
   ⟨-15552,[0,3,2,1,3,2,1,4,2,1,0,0,0],-3981312,by decide⟩,
   ⟨-10368,[3,0,1,2,3,2,1,4,2,1,0,0,0],-2654208,by decide⟩,
   ⟨10368,[0,3,1,2,3,2,1,4,2,1,0,0,0],-2654208,by decide⟩]

private theorem join4 : scan (tail 8) [2,1,4,2,1,0,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data4 (by decide)).trans (by decide)

private def data5 : List (Entry (tail 8)) :=
  [⟨96,[2,0,3,2,1,0,0,0],0,join0⟩,
   ⟨-48,[0,1,3,2,1,0,0,0],0,join1⟩,
   ⟨-48,[2,1,3,2,1,0,0,0],0,by decide⟩,
   ⟨-96,[2,0,4,2,1,0,0,0],20639121408,join2⟩,
   ⟨48,[0,1,4,2,1,0,0,0],-61917364224,join3⟩,
   ⟨48,[2,1,4,2,1,0,0,0],0,join4⟩]

private theorem join5 : scan (tail 5) [2,1,0,0,0] = -4953389137920 :=
  (assemble ((tail 5).take 3) (tail 8) _ data5 (by decide)).trans (by decide)

private def data6 : List (Entry (tail 12)) :=
  [⟨-1296,[1,2,3,1,2,0,2,3,1,0,0,0],0,by decide⟩,
   ⟨3888,[1,2,1,3,2,0,2,3,1,0,0,0],0,by decide⟩]

private theorem join6 : scan (tail 7) [0,2,3,1,0,0,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data6 (by decide)).trans (by decide)

private def data7 : List (Entry (tail 12)) :=
  [⟨-1944,[0,3,1,2,0,1,2,3,1,0,0,0],0,by decide⟩,
   ⟨648,[2,3,1,2,0,1,2,3,1,0,0,0],0,by decide⟩,
   ⟨-648,[0,1,3,2,0,1,2,3,1,0,0,0],0,by decide⟩,
   ⟨-648,[2,1,3,2,0,1,2,3,1,0,0,0],0,by decide⟩,
   ⟨3888,[0,2,1,3,0,1,2,3,1,0,0,0],0,by decide⟩,
   ⟨1296,[0,2,1,3,2,1,2,3,1,0,0,0],0,by decide⟩]

private theorem join7 : scan (tail 7) [1,2,3,1,0,0,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data7 (by decide)).trans (by decide)

private def data8 : List (Entry (tail 12)) :=
  [⟨-5184,[1,3,2,1,2,0,4,3,1,0,0,0],15925248,by decide⟩,
   ⟨2592,[2,3,2,1,2,0,4,3,1,0,0,0],47775744,by decide⟩,
   ⟨1296,[1,2,3,1,2,0,4,3,1,0,0,0],-15925248,by decide⟩,
   ⟨11664,[1,2,1,3,2,0,4,3,1,0,0,0],-47775744,by decide⟩,
   ⟨-7776,[2,1,2,3,2,0,4,3,1,0,0,0],-47775744,by decide⟩]

private theorem join8 : scan (tail 7) [0,4,3,1,0,0,0] = -165112971264 :=
  (assemble ((tail 7).take 5) (tail 12) _ data8 (by decide)).trans (by decide)

private def data9 : List (Entry (tail 10)) :=
  [⟨-108,[1,2,0,1,4,3,1,0,0,0],-2579890176,by decide⟩,
   ⟨36,[3,2,0,1,4,3,1,0,0,0],-2579890176,by decide⟩,
   ⟨324,[1,3,0,1,4,3,1,0,0,0],-5159780352,by decide⟩,
   ⟨-216,[2,3,0,1,4,3,1,0,0,0],-5159780352,by decide⟩,
   ⟨108,[1,3,2,1,4,3,1,0,0,0],-3439853568,by decide⟩,
   ⟨-72,[2,3,2,1,4,3,1,0,0,0],-3439853568,by decide⟩]

private theorem join9 : scan (tail 7) [1,4,3,1,0,0,0] = -495338913792 :=
  (assemble ((tail 7).take 3) (tail 10) _ data9 (by decide)).trans (by decide)

private def data10 : List (Entry (tail 12)) :=
  [⟨-7776,[0,3,2,1,0,2,4,3,1,0,0,0],-47775744,by decide⟩,
   ⟨5184,[1,3,2,1,0,2,4,3,1,0,0,0],-31850496,by decide⟩,
   ⟨2592,[0,2,3,1,0,2,4,3,1,0,0,0],-71663616,by decide⟩,
   ⟨-1296,[1,2,3,1,0,2,4,3,1,0,0,0],-63700992,by decide⟩,
   ⟨23328,[0,2,1,3,0,2,4,3,1,0,0,0],-214990848,by decide⟩,
   ⟨-11664,[1,2,1,3,0,2,4,3,1,0,0,0],-191102976,by decide⟩,
   ⟨-7776,[0,1,2,3,0,2,4,3,1,0,0,0],-238878720,by decide⟩]

private theorem join10 : scan (tail 7) [2,4,3,1,0,0,0] = -825564856320 :=
  (assemble ((tail 7).take 5) (tail 12) _ data10 (by decide)).trans (by decide)

private def data11 : List (Entry (tail 7)) :=
  [⟨36,[0,2,3,1,0,0,0],0,join6⟩,
   ⟨-48,[1,2,3,1,0,0,0],0,join7⟩,
   ⟨12,[2,2,3,1,0,0,0],0,by decide⟩,
   ⟨-36,[0,4,3,1,0,0,0],-165112971264,join8⟩,
   ⟨48,[1,4,3,1,0,0,0],-495338913792,join9⟩,
   ⟨-12,[2,4,3,1,0,0,0],-825564856320,join10⟩]

private theorem join11 : scan (tail 5) [3,1,0,0,0] = -7925422620672 :=
  (assemble ((tail 5).take 2) (tail 7) _ data11 (by decide)).trans (by decide)

private def data12 : List (Entry (tail 13)) :=
  [⟨31104,[0,2,3,1,2,1,0,3,1,2,0,0,0],0,by decide⟩,
   ⟨-93312,[0,3,2,1,3,1,0,3,1,2,0,0,0],0,by decide⟩,
   ⟨-15552,[0,2,1,2,3,1,0,3,1,2,0,0,0],0,by decide⟩,
   ⟨15552,[3,2,1,2,3,1,0,3,1,2,0,0,0],0,by decide⟩,
   ⟨46656,[0,3,1,2,3,1,0,3,1,2,0,0,0],0,by decide⟩]

private theorem join12 : scan (tail 8) [1,0,3,1,2,0,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data12 (by decide)).trans (by decide)

private def data13 : List (Entry (tail 13)) :=
  [⟨-3888,[1,0,3,2,1,0,2,3,1,2,0,0,0],0,by decide⟩,
   ⟨7776,[1,0,2,1,3,0,2,3,1,2,0,0,0],0,by decide⟩,
   ⟨23328,[3,0,2,1,3,0,2,3,1,2,0,0,0],0,by decide⟩,
   ⟨-7776,[1,3,2,1,3,0,2,3,1,2,0,0,0],0,by decide⟩,
   ⟨-11664,[3,0,1,2,3,0,2,3,1,2,0,0,0],0,by decide⟩]

private theorem join13 : scan (tail 8) [0,2,3,1,2,0,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data13 (by decide)).trans (by decide)

private def data14 : List (Entry (tail 12)) :=
  [⟨-3888,[2,3,1,2,1,0,4,1,2,0,0,0],11943936,by decide⟩,
   ⟨-1296,[2,1,3,2,1,0,4,1,2,0,0,0],-3981312,by decide⟩,
   ⟨2592,[3,1,3,2,1,0,4,1,2,0,0,0],3981312,by decide⟩,
   ⟨11664,[3,2,1,3,1,0,4,1,2,0,0,0],23887872,by decide⟩,
   ⟨7776,[2,1,2,3,1,0,4,1,2,0,0,0],-7962624,by decide⟩,
   ⟨-15552,[3,1,2,3,1,0,4,1,2,0,0,0],7962624,by decide⟩]

private theorem join14 : scan (tail 8) [1,0,4,1,2,0,0,0] = 61917364224 :=
  (assemble ((tail 8).take 4) (tail 12) _ data14 (by decide)).trans (by decide)

private def data15 : List (Entry (tail 12)) :=
  [⟨-1296,[0,3,2,1,0,2,4,1,2,0,0,0],-3981312,by decide⟩,
   ⟨432,[0,2,3,1,0,2,4,1,2,0,0,0],-9953280,by decide⟩,
   ⟨216,[3,2,3,1,0,2,4,1,2,0,0,0],7962624,by decide⟩,
   ⟨3888,[0,2,1,3,0,2,4,1,2,0,0,0],-29859840,by decide⟩,
   ⟨1944,[3,2,1,3,0,2,4,1,2,0,0,0],23887872,by decide⟩,
   ⟨-1296,[0,1,2,3,0,2,4,1,2,0,0,0],-35831808,by decide⟩,
   ⟨-2592,[3,1,2,3,0,2,4,1,2,0,0,0],0,by decide⟩]

private theorem join15 : scan (tail 8) [0,2,4,1,2,0,0,0] = -20639121408 :=
  (assemble ((tail 8).take 4) (tail 12) _ data15 (by decide)).trans (by decide)

private def data16 : List (Entry (tail 13)) :=
  [⟨15552,[3,0,2,1,3,1,2,4,1,2,0,0,0],-3981312,by decide⟩,
   ⟨-15552,[0,3,2,1,3,1,2,4,1,2,0,0,0],-3981312,by decide⟩,
   ⟨-10368,[3,0,1,2,3,1,2,4,1,2,0,0,0],-2654208,by decide⟩,
   ⟨10368,[0,3,1,2,3,1,2,4,1,2,0,0,0],-2654208,by decide⟩]

private theorem join16 : scan (tail 8) [1,2,4,1,2,0,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data16 (by decide)).trans (by decide)

private def data17 : List (Entry (tail 8)) :=
  [⟨48,[1,0,3,1,2,0,0,0],0,join12⟩,
   ⟨-96,[0,2,3,1,2,0,0,0],0,join13⟩,
   ⟨48,[1,2,3,1,2,0,0,0],0,by decide⟩,
   ⟨-48,[1,0,4,1,2,0,0,0],61917364224,join14⟩,
   ⟨96,[0,2,4,1,2,0,0,0],-20639121408,join15⟩,
   ⟨-48,[1,2,4,1,2,0,0,0],0,join16⟩]

private theorem join17 : scan (tail 5) [1,2,0,0,0] = -4953389137920 :=
  (assemble ((tail 5).take 3) (tail 8) _ data17 (by decide)).trans (by decide)

private def data18 : List (Entry (tail 12)) :=
  [⟨-5184,[2,1,3,2,1,0,1,3,2,0,0,0],0,by decide⟩,
   ⟨7776,[2,1,2,3,1,0,1,3,2,0,0,0],0,by decide⟩]

private theorem join18 : scan (tail 7) [0,1,3,2,0,0,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data18 (by decide)).trans (by decide)

private def data19 : List (Entry (tail 12)) :=
  [⟨7776,[0,3,2,1,0,2,1,3,2,0,0,0],0,by decide⟩,
   ⟨-5184,[1,3,2,1,0,2,1,3,2,0,0,0],0,by decide⟩,
   ⟨-10368,[0,2,3,1,0,2,1,3,2,0,0,0],0,by decide⟩,
   ⟨5184,[1,2,3,1,0,2,1,3,2,0,0,0],0,by decide⟩,
   ⟨7776,[0,1,2,3,0,2,1,3,2,0,0,0],0,by decide⟩,
   ⟨-2592,[0,1,2,3,1,2,1,3,2,0,0,0],0,by decide⟩]

private theorem join19 : scan (tail 7) [2,1,3,2,0,0,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data19 (by decide)).trans (by decide)

private def data20 : List (Entry (tail 12)) :=
  [⟨-15552,[1,3,1,2,1,0,4,3,2,0,0,0],35831808,by decide⟩,
   ⟨7776,[2,3,1,2,1,0,4,3,2,0,0,0],107495424,by decide⟩,
   ⟨2592,[2,1,3,2,1,0,4,3,2,0,0,0],-35831808,by decide⟩,
   ⟨23328,[1,2,1,3,1,0,4,3,2,0,0,0],-71663616,by decide⟩,
   ⟨-15552,[2,1,2,3,1,0,4,3,2,0,0,0],-71663616,by decide⟩]

private theorem join20 : scan (tail 7) [0,4,3,2,0,0,0] = -371504185344 :=
  (assemble ((tail 7).take 5) (tail 12) _ data20 (by decide)).trans (by decide)

private def data21 : List (Entry (tail 12)) :=
  [⟨-11664,[0,3,1,2,0,1,4,3,2,0,0,0],-35831808,by decide⟩,
   ⟨3888,[2,3,1,2,0,1,4,3,2,0,0,0],71663616,by decide⟩,
   ⟨1296,[0,1,3,2,0,1,4,3,2,0,0,0],-107495424,by decide⟩,
   ⟨1296,[2,1,3,2,0,1,4,3,2,0,0,0],-71663616,by decide⟩,
   ⟨23328,[0,2,1,3,0,1,4,3,2,0,0,0],-179159040,by decide⟩,
   ⟨-7776,[0,1,2,3,0,1,4,3,2,0,0,0],-214990848,by decide⟩,
   ⟨-7776,[2,1,2,3,0,1,4,3,2,0,0,0],-143327232,by decide⟩]

private theorem join21 : scan (tail 7) [1,4,3,2,0,0,0] = -928760463360 :=
  (assemble ((tail 7).take 5) (tail 12) _ data21 (by decide)).trans (by decide)

private def data22 : List (Entry (tail 10)) :=
  [⟨-144,[2,1,0,2,4,3,2,0,0,0],-3869835264,by decide⟩,
   ⟨72,[3,1,0,2,4,3,2,0,0,0],-3869835264,by decide⟩,
   ⟨648,[1,3,0,2,4,3,2,0,0,0],-11609505792,by decide⟩,
   ⟨-432,[2,3,0,2,4,3,2,0,0,0],-11609505792,by decide⟩,
   ⟨-216,[1,3,1,2,4,3,2,0,0,0],-10319560704,by decide⟩,
   ⟨144,[2,3,1,2,4,3,2,0,0,0],-10319560704,by decide⟩]

private theorem join22 : scan (tail 7) [2,4,3,2,0,0,0] = -1486016741376 :=
  (assemble ((tail 7).take 3) (tail 10) _ data22 (by decide)).trans (by decide)

private def data23 : List (Entry (tail 7)) :=
  [⟨24,[0,1,3,2,0,0,0],0,join18⟩,
   ⟨-32,[1,1,3,2,0,0,0],0,by decide⟩,
   ⟨8,[2,1,3,2,0,0,0],0,join19⟩,
   ⟨-24,[0,4,3,2,0,0,0],-371504185344,join20⟩,
   ⟨32,[1,4,3,2,0,0,0],-928760463360,join21⟩,
   ⟨-8,[2,4,3,2,0,0,0],-1486016741376,join22⟩]

private theorem join23 : scan (tail 5) [3,2,0,0,0] = -8916100448256 :=
  (assemble ((tail 5).take 2) (tail 7) _ data23 (by decide)).trans (by decide)

private def data24 : List (Entry (tail 13)) :=
  [⟨-7776,[2,1,3,0,2,1,0,3,2,0,1,0,0],0,by decide⟩,
   ⟨23328,[3,1,2,0,3,1,0,3,2,0,1,0,0],0,by decide⟩,
   ⟨-7776,[2,1,0,2,3,1,0,3,2,0,1,0,0],0,by decide⟩,
   ⟨23328,[3,1,0,2,3,1,0,3,2,0,1,0,0],0,by decide⟩,
   ⟨-23328,[2,3,0,2,3,1,0,3,2,0,1,0,0],0,by decide⟩]

private theorem join24 : scan (tail 8) [1,0,3,2,0,1,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data24 (by decide)).trans (by decide)

private def data25 : List (Entry (tail 13)) :=
  [⟨2592,[1,0,3,2,0,2,1,3,2,0,1,0,0],0,by decide⟩,
   ⟨2592,[1,0,2,0,3,2,1,3,2,0,1,0,0],0,by decide⟩,
   ⟨7776,[3,0,2,0,3,2,1,3,2,0,1,0,0],0,by decide⟩,
   ⟨-2592,[1,3,2,0,3,2,1,3,2,0,1,0,0],0,by decide⟩,
   ⟨-2592,[1,3,0,2,3,2,1,3,2,0,1,0,0],0,by decide⟩]

private theorem join25 : scan (tail 8) [2,1,3,2,0,1,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data25 (by decide)).trans (by decide)

private def data26 : List (Entry (tail 12)) :=
  [⟨-1728,[1,3,0,2,1,0,4,2,0,1,0,0],-7962624,by decide⟩,
   ⟨-216,[1,0,3,2,1,0,4,2,0,1,0,0],-19906560,by decide⟩,
   ⟨648,[3,0,3,2,1,0,4,2,0,1,0,0],-11943936,by decide⟩,
   ⟨2592,[1,2,0,3,1,0,4,2,0,1,0,0],-31850496,by decide⟩,
   ⟨2592,[3,2,0,3,1,0,4,2,0,1,0,0],0,by decide⟩,
   ⟨1296,[1,0,2,3,1,0,4,2,0,1,0,0],-39813120,by decide⟩,
   ⟨-3888,[3,0,2,3,1,0,4,2,0,1,0,0],-23887872,by decide⟩]

private theorem join26 : scan (tail 8) [1,0,4,2,0,1,0,0] = -30958682112 :=
  (assemble ((tail 8).take 4) (tail 12) _ data26 (by decide)).trans (by decide)

private def data27 : List (Entry (tail 13)) :=
  [⟨7776,[3,1,2,0,3,2,0,4,2,0,1,0,0],-3981312,by decide⟩,
   ⟨-7776,[1,3,2,0,3,2,0,4,2,0,1,0,0],-3981312,by decide⟩,
   ⟨11664,[3,1,0,2,3,2,0,4,2,0,1,0,0],-1990656,by decide⟩,
   ⟨-11664,[1,3,0,2,3,2,0,4,2,0,1,0,0],-1990656,by decide⟩]

private theorem join27 : scan (tail 8) [2,0,4,2,0,1,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data27 (by decide)).trans (by decide)

private def data28 : List (Entry (tail 12)) :=
  [⟨864,[0,3,2,0,2,1,4,2,0,1,0,0],-3981312,by decide⟩,
   ⟨-288,[0,2,3,0,2,1,4,2,0,1,0,0],-9953280,by decide⟩,
   ⟨-144,[3,2,3,0,2,1,4,2,0,1,0,0],7962624,by decide⟩,
   ⟨1152,[0,2,0,3,2,1,4,2,0,1,0,0],-39813120,by decide⟩,
   ⟨576,[3,2,0,3,2,1,4,2,0,1,0,0],31850496,by decide⟩,
   ⟨-864,[3,0,2,3,2,1,4,2,0,1,0,0],-15925248,by decide⟩]

private theorem join28 : scan (tail 8) [2,1,4,2,0,1,0,0] = -15479341056 :=
  (assemble ((tail 8).take 4) (tail 12) _ data28 (by decide)).trans (by decide)

private def data29 : List (Entry (tail 8)) :=
  [⟨-96,[1,0,3,2,0,1,0,0],0,join24⟩,
   ⟨192,[2,0,3,2,0,1,0,0],0,by decide⟩,
   ⟨-96,[2,1,3,2,0,1,0,0],0,join25⟩,
   ⟨96,[1,0,4,2,0,1,0,0],-30958682112,join26⟩,
   ⟨-192,[2,0,4,2,0,1,0,0],0,join27⟩,
   ⟨96,[2,1,4,2,0,1,0,0],-15479341056,join28⟩]

private theorem join29 : scan (tail 5) [2,0,1,0,0] = -4458050224128 :=
  (assemble ((tail 5).take 3) (tail 8) _ data29 (by decide)).trans (by decide)

private def data30 : List (Entry (tail 12)) :=
  [⟨3456,[1,3,0,2,1,0,2,3,0,1,0,0],0,by decide⟩,
   ⟨-1728,[2,3,0,2,1,0,2,3,0,1,0,0],0,by decide⟩,
   ⟨-864,[1,0,3,2,1,0,2,3,0,1,0,0],0,by decide⟩,
   ⟨1728,[2,0,3,2,1,0,2,3,0,1,0,0],0,by decide⟩,
   ⟨-5184,[1,2,0,3,1,0,2,3,0,1,0,0],0,by decide⟩,
   ⟨5184,[1,2,0,3,2,0,2,3,0,1,0,0],0,by decide⟩]

private theorem join30 : scan (tail 7) [0,2,3,0,1,0,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data30 (by decide)).trans (by decide)

private def data31 : List (Entry (tail 12)) :=
  [⟨864,[0,2,3,0,2,1,2,3,0,1,0,0],0,by decide⟩,
   ⟨1728,[0,2,0,3,2,1,2,3,0,1,0,0],0,by decide⟩]

private theorem join31 : scan (tail 7) [1,2,3,0,1,0,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data31 (by decide)).trans (by decide)

private def data32 : List (Entry (tail 10)) :=
  [⟨96,[0,2,1,0,4,3,0,1,0,0],-2293235712,by decide⟩,
   ⟨-24,[3,2,1,0,4,3,0,1,0,0],-2293235712,by decide⟩,
   ⟨-288,[0,3,1,0,4,3,0,1,0,0],-4586471424,by decide⟩,
   ⟨144,[2,3,1,0,4,3,0,1,0,0],-4586471424,by decide⟩,
   ⟨288,[0,3,2,0,4,3,0,1,0,0],-3439853568,by decide⟩,
   ⟨-144,[2,3,2,0,4,3,0,1,0,0],-3439853568,by decide⟩]

private theorem join32 : scan (tail 7) [0,4,3,0,1,0,0] = 0 :=
  (assemble ((tail 7).take 3) (tail 10) _ data32 (by decide)).trans (by decide)

private def data33 : List (Entry (tail 12)) :=
  [⟨2592,[0,3,2,0,2,1,4,3,0,1,0,0],-15925248,by decide⟩,
   ⟨-864,[2,3,2,0,2,1,4,3,0,1,0,0],31850496,by decide⟩,
   ⟨-864,[0,2,3,0,2,1,4,3,0,1,0,0],-39813120,by decide⟩,
   ⟨3456,[0,2,0,3,2,1,4,3,0,1,0,0],-159252480,by decide⟩,
   ⟨-1728,[2,0,2,3,2,1,4,3,0,1,0,0],-159252480,by decide⟩]

private theorem join33 : scan (tail 7) [1,4,3,0,1,0,0] = -309586821120 :=
  (assemble ((tail 7).take 5) (tail 12) _ data33 (by decide)).trans (by decide)

private def data34 : List (Entry (tail 12)) :=
  [⟨5184,[0,3,2,0,1,2,4,3,0,1,0,0],-47775744,by decide⟩,
   ⟨-3456,[1,3,2,0,1,2,4,3,0,1,0,0],-31850496,by decide⟩,
   ⟨-1728,[0,2,3,0,1,2,4,3,0,1,0,0],-71663616,by decide⟩,
   ⟨864,[1,2,3,0,1,2,4,3,0,1,0,0],-63700992,by decide⟩,
   ⟨6912,[0,2,0,3,1,2,4,3,0,1,0,0],-286654464,by decide⟩,
   ⟨-3456,[1,2,0,3,1,2,4,3,0,1,0,0],-254803968,by decide⟩,
   ⟨-1728,[1,0,2,3,1,2,4,3,0,1,0,0],-318504960,by decide⟩]

private theorem join34 : scan (tail 7) [2,4,3,0,1,0,0] = -619173642240 :=
  (assemble ((tail 7).take 5) (tail 12) _ data34 (by decide)).trans (by decide)

private def data35 : List (Entry (tail 7)) :=
  [⟨36,[0,2,3,0,1,0,0],0,join30⟩,
   ⟨-48,[1,2,3,0,1,0,0],0,join31⟩,
   ⟨12,[2,2,3,0,1,0,0],0,by decide⟩,
   ⟨-36,[0,4,3,0,1,0,0],0,join32⟩,
   ⟨48,[1,4,3,0,1,0,0],-309586821120,join33⟩,
   ⟨-12,[2,4,3,0,1,0,0],-619173642240,join34⟩]

private theorem join35 : scan (tail 5) [3,0,1,0,0] = -7430083706880 :=
  (assemble ((tail 5).take 2) (tail 7) _ data35 (by decide)).trans (by decide)

private def data36 : List (Entry (tail 13)) :=
  [⟨7776,[1,2,3,0,2,0,1,3,0,2,1,0,0],0,by decide⟩,
   ⟨-23328,[1,3,2,0,3,0,1,3,0,2,1,0,0],0,by decide⟩,
   ⟨7776,[1,2,0,2,3,0,1,3,0,2,1,0,0],0,by decide⟩,
   ⟨23328,[3,2,0,2,3,0,1,3,0,2,1,0,0],0,by decide⟩,
   ⟨-23328,[1,3,0,2,3,0,1,3,0,2,1,0,0],0,by decide⟩]

private theorem join36 : scan (tail 8) [0,1,3,0,2,1,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data36 (by decide)).trans (by decide)

private def data37 : List (Entry (tail 13)) :=
  [⟨-2592,[0,1,3,2,0,1,2,3,0,2,1,0,0],0,by decide⟩,
   ⟨-2592,[0,1,2,0,3,1,2,3,0,2,1,0,0],0,by decide⟩,
   ⟨2592,[3,1,2,0,3,1,2,3,0,2,1,0,0],0,by decide⟩,
   ⟨-7776,[0,3,2,0,3,1,2,3,0,2,1,0,0],0,by decide⟩,
   ⟨2592,[3,1,0,2,3,1,2,3,0,2,1,0,0],0,by decide⟩]

private theorem join37 : scan (tail 8) [1,2,3,0,2,1,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data37 (by decide)).trans (by decide)

private def data38 : List (Entry (tail 12)) :=
  [⟨-1728,[2,3,0,2,0,1,4,0,2,1,0,0],7962624,by decide⟩,
   ⟨-864,[2,0,3,2,0,1,4,0,2,1,0,0],-9953280,by decide⟩,
   ⟨1296,[3,0,3,2,0,1,4,0,2,1,0,0],-3981312,by decide⟩,
   ⟨5184,[3,2,0,3,0,1,4,0,2,1,0,0],15925248,by decide⟩,
   ⟨5184,[2,0,2,3,0,1,4,0,2,1,0,0],-19906560,by decide⟩,
   ⟨-7776,[3,0,2,3,0,1,4,0,2,1,0,0],-7962624,by decide⟩]

private theorem join38 : scan (tail 8) [0,1,4,0,2,1,0,0] = 30958682112 :=
  (assemble ((tail 8).take 4) (tail 12) _ data38 (by decide)).trans (by decide)

private def data39 : List (Entry (tail 13)) :=
  [⟨7776,[3,1,2,0,3,0,2,4,0,2,1,0,0],-3981312,by decide⟩,
   ⟨-7776,[1,3,2,0,3,0,2,4,0,2,1,0,0],-3981312,by decide⟩,
   ⟨11664,[3,1,0,2,3,0,2,4,0,2,1,0,0],-1990656,by decide⟩,
   ⟨-11664,[1,3,0,2,3,0,2,4,0,2,1,0,0],-1990656,by decide⟩]

private theorem join39 : scan (tail 8) [0,2,4,0,2,1,0,0] = 0 :=
  (assemble ((tail 8).take 5) (tail 13) _ data39 (by decide)).trans (by decide)

private def data40 : List (Entry (tail 12)) :=
  [⟨864,[1,3,2,0,1,2,4,0,2,1,0,0],3981312,by decide⟩,
   ⟨-216,[1,2,3,0,1,2,4,0,2,1,0,0],-3981312,by decide⟩,
   ⟨-216,[3,2,3,0,1,2,4,0,2,1,0,0],11943936,by decide⟩,
   ⟨864,[1,2,0,3,1,2,4,0,2,1,0,0],-15925248,by decide⟩,
   ⟨864,[3,2,0,3,1,2,4,0,2,1,0,0],47775744,by decide⟩,
   ⟨432,[1,0,2,3,1,2,4,0,2,1,0,0],-31850496,by decide⟩,
   ⟨-1296,[3,0,2,3,1,2,4,0,2,1,0,0],0,by decide⟩]

private theorem join40 : scan (tail 8) [1,2,4,0,2,1,0,0] = 15479341056 :=
  (assemble ((tail 8).take 4) (tail 12) _ data40 (by decide)).trans (by decide)

private def data41 : List (Entry (tail 8)) :=
  [⟨96,[0,1,3,0,2,1,0,0],0,join36⟩,
   ⟨-192,[0,2,3,0,2,1,0,0],0,by decide⟩,
   ⟨96,[1,2,3,0,2,1,0,0],0,join37⟩,
   ⟨-96,[0,1,4,0,2,1,0,0],30958682112,join38⟩,
   ⟨192,[0,2,4,0,2,1,0,0],0,join39⟩,
   ⟨-96,[1,2,4,0,2,1,0,0],15479341056,join40⟩]

private theorem join41 : scan (tail 5) [0,2,1,0,0] = -4458050224128 :=
  (assemble ((tail 5).take 3) (tail 8) _ data41 (by decide)).trans (by decide)

private def data42 : List (Entry (tail 12)) :=
  [⟨-2592,[2,0,3,2,0,1,0,3,2,1,0,0],0,by decide⟩,
   ⟨5184,[2,0,2,3,0,1,0,3,2,1,0,0],0,by decide⟩]

private theorem join42 : scan (tail 7) [1,0,3,2,1,0,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data42 (by decide)).trans (by decide)

private def data43 : List (Entry (tail 12)) :=
  [⟨5184,[1,0,2,3,0,2,0,3,2,1,0,0],0,by decide⟩,
   ⟨5184,[0,3,2,0,1,2,0,3,2,1,0,0],0,by decide⟩,
   ⟨-3456,[1,3,2,0,1,2,0,3,2,1,0,0],0,by decide⟩,
   ⟨-5184,[0,2,3,0,1,2,0,3,2,1,0,0],0,by decide⟩,
   ⟨2592,[1,2,3,0,1,2,0,3,2,1,0,0],0,by decide⟩,
   ⟨-1728,[1,0,2,3,1,2,0,3,2,1,0,0],0,by decide⟩]

private theorem join43 : scan (tail 7) [2,0,3,2,1,0,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data43 (by decide)).trans (by decide)

private def data44 : List (Entry (tail 12)) :=
  [⟨-6912,[1,3,0,2,1,0,4,3,2,1,0,0],63700992,by decide⟩,
   ⟨3456,[2,3,0,2,1,0,4,3,2,1,0,0],191102976,by decide⟩,
   ⟨-864,[1,0,3,2,1,0,4,3,2,1,0,0],-127401984,by decide⟩,
   ⟨1728,[2,0,3,2,1,0,4,3,2,1,0,0],-95551488,by decide⟩,
   ⟨10368,[1,2,0,3,1,0,4,3,2,1,0,0],-127401984,by decide⟩,
   ⟨5184,[1,0,2,3,1,0,4,3,2,1,0,0],-254803968,by decide⟩,
   ⟨-10368,[2,0,2,3,1,0,4,3,2,1,0,0],-191102976,by decide⟩]

private theorem join44 : scan (tail 7) [0,4,3,2,1,0,0] = -495338913792 :=
  (assemble ((tail 7).take 5) (tail 12) _ data44 (by decide)).trans (by decide)

private def data45 : List (Entry (tail 12)) :=
  [⟨-5184,[0,3,0,2,0,1,4,3,2,1,0,0],-63700992,by decide⟩,
   ⟨1728,[2,3,0,2,0,1,4,3,2,1,0,0],127401984,by decide⟩,
   ⟨864,[2,0,3,2,0,1,4,3,2,1,0,0],-159252480,by decide⟩,
   ⟨10368,[0,2,0,3,0,1,4,3,2,1,0,0],-318504960,by decide⟩,
   ⟨-5184,[2,0,2,3,0,1,4,3,2,1,0,0],-318504960,by decide⟩]

private theorem join45 : scan (tail 7) [1,4,3,2,1,0,0] = -1238347284480 :=
  (assemble ((tail 7).take 5) (tail 12) _ data45 (by decide)).trans (by decide)

private def data46 : List (Entry (tail 10)) :=
  [⟨288,[0,3,0,2,4,3,2,1,0,0],-20639121408,by decide⟩,
   ⟨-144,[2,3,0,2,4,3,2,1,0,0],-20639121408,by decide⟩,
   ⟨-48,[2,0,1,2,4,3,2,1,0,0],-4586471424,by decide⟩,
   ⟨24,[3,0,1,2,4,3,2,1,0,0],-4586471424,by decide⟩,
   ⟨-96,[0,3,1,2,4,3,2,1,0,0],-18345885696,by decide⟩,
   ⟨48,[2,3,1,2,4,3,2,1,0,0],-18345885696,by decide⟩]

private theorem join46 : scan (tail 7) [2,4,3,2,1,0,0] = -1981355655168 :=
  (assemble ((tail 7).take 3) (tail 10) _ data46 (by decide)).trans (by decide)

private def data47 : List (Entry (tail 7)) :=
  [⟨18,[0,0,3,2,1,0,0],0,by decide⟩,
   ⟨-24,[1,0,3,2,1,0,0],0,join42⟩,
   ⟨6,[2,0,3,2,1,0,0],0,join43⟩,
   ⟨-18,[0,4,3,2,1,0,0],-495338913792,join44⟩,
   ⟨24,[1,4,3,2,1,0,0],-1238347284480,join45⟩,
   ⟨-6,[2,4,3,2,1,0,0],-1981355655168,join46⟩]

private theorem join47 : scan (tail 5) [3,2,1,0,0] = -8916100448256 :=
  (assemble ((tail 5).take 2) (tail 7) _ data47 (by decide)).trans (by decide)

private def data48 : List (Entry (tail 5)) :=
  [⟨-12,[2,1,0,0,0],-4953389137920,join5⟩,
   ⟨12,[3,1,0,0,0],-7925422620672,join11⟩,
   ⟨6,[1,2,0,0,0],-4953389137920,join17⟩,
   ⟨-6,[3,2,0,0,0],-8916100448256,join23⟩,
   ⟨6,[2,0,1,0,0],-4458050224128,join29⟩,
   ⟨-6,[3,0,1,0,0],-7430083706880,join35⟩,
   ⟨-2,[0,2,1,0,0],-4458050224128,join41⟩,
   ⟨2,[3,2,1,0,0],-8916100448256,join47⟩]

private theorem join48 : scan (tail 0) [] = -2972033482752 :=
  (assemble ((tail 0).take 5) (tail 5) _ data48 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = -2972033482752 := join48

end MathPapers.Combinatorics.BKWElevenCubicCase0Blocks
