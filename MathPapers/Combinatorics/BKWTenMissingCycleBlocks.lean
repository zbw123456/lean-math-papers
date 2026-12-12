import MathPapers.Combinatorics.BKWLightGrid

/-! Bounded signed-grid joins for a cubic five-by-five board. -/
namespace MathPapers.Combinatorics.BKWTenMissingCycleBlocks
open BKWLightGrid
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(2,[]),(2,[0]),(3,[0,1]),(3,[2,0]),(2,[3,0]),(3,[4,2,1]),(2,[5,0]),(2,[0,1]),(3,[3,4,0]),(3,[4,5,0]),(3,[8,7,0]),(3,[9,6,0,1]),(4,[7,5,3,4]),(3,[1,2,3]),(3,[12,11,3]),(3,[2,6,7]),(3,[9,10,8]),(3,[2,1]),(3,[4,3,0]),(3,[0,5,2]),(3,[0,3,4,2]),(4,[14,1,4,0]),(4,[9,0,6,1,4]),(4,[1,11,3,4,9]),(4,[0,22,1,5,9,6])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 21)) :=
  [⟨-1296,[2,0,2,1,3,3,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0],-11943936,by decide⟩,
   ⟨3888,[2,0,3,1,3,3,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0],-663552,by decide⟩,
   ⟨-3888,[0,2,3,1,3,3,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0],9953280,by decide⟩,
   ⟨-3888,[1,0,3,2,3,3,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0],0,by decide⟩,
   ⟨3888,[0,2,3,2,3,3,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0],15925248,by decide⟩,
   ⟨-1296,[1,2,3,2,3,3,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0],21233664,by decide⟩]

private theorem join0 : scan (tail 17) [3,3,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0] = 8599633920 :=
  (assemble ((tail 17).take 4) (tail 21) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 17)) :=
  [⟨-31104,[3,1,0,1,3,2,3,0,2,0,2,1,1,3,2,1,0],2579890176,by decide⟩,
   ⟨93312,[3,1,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0],1719926784,by decide⟩,
   ⟨-31104,[3,3,0,1,4,2,3,0,2,0,2,1,1,3,2,1,0],8599633920,join0⟩]

private theorem join1 : scan (tail 12) [2,3,0,2,0,2,1,1,3,2,1,0] = -187238109413376 :=
  (assemble ((tail 12).take 5) (tail 17) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 12)) :=
  [⟨2592,[2,3,0,2,0,2,1,1,3,2,1,0],-187238109413376,join1⟩]

private theorem join2 : scan (tail 7) [2,1,1,3,2,1,0] = -485321179599470592 :=
  (assemble ((tail 7).take 5) (tail 12) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 17)) :=
  [⟨93312,[3,1,0,1,4,3,2,0,3,0,1,2,2,1,3,1,0],-5159780352,by decide⟩,
   ⟨-62208,[3,2,0,1,4,3,2,0,3,0,1,2,2,1,3,1,0],-9029615616,by decide⟩]

private theorem join3 : scan (tail 12) [3,2,0,3,0,1,2,2,1,3,1,0] = 80244904034304 :=
  (assemble ((tail 12).take 5) (tail 17) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 12)) :=
  [⟨2592,[3,2,0,3,0,1,2,2,1,3,1,0],80244904034304,join3⟩]

private theorem join4 : scan (tail 7) [1,2,2,1,3,1,0] = 207994791256915968 :=
  (assemble ((tail 7).take 5) (tail 12) _ data4 (by decide)).trans (by decide)

private def data5 : List (Entry (tail 17)) :=
  [⟨93312,[3,1,0,1,4,3,2,0,3,0,2,1,1,2,3,1,0],-2579890176,by decide⟩,
   ⟨-62208,[3,2,0,1,4,3,2,0,3,0,2,1,1,2,3,1,0],-4299816960,by decide⟩]

private theorem join5 : scan (tail 12) [3,2,0,3,0,2,1,1,2,3,1,0] = 26748301344768 :=
  (assemble ((tail 12).take 5) (tail 17) _ data5 (by decide)).trans (by decide)

private def data6 : List (Entry (tail 12)) :=
  [⟨5184,[3,2,0,3,0,2,1,1,2,3,1,0],26748301344768,join5⟩]

private theorem join6 : scan (tail 7) [2,1,1,2,3,1,0] = 138663194171277312 :=
  (assemble ((tail 7).take 5) (tail 12) _ data6 (by decide)).trans (by decide)

private def data7 : List (Entry (tail 7)) :=
  [⟨864,[1,3,2,1,2,1,0],0,by decide⟩,
   ⟨-432,[2,3,2,1,2,1,0],0,by decide⟩,
   ⟨-864,[2,1,1,3,2,1,0],-485321179599470592,join2⟩,
   ⟨432,[2,1,2,3,2,1,0],0,by decide⟩,
   ⟨-864,[1,2,2,1,3,1,0],207994791256915968,join4⟩,
   ⟨864,[2,1,1,2,3,1,0],138663194171277312,join6⟩]

private theorem join7 : scan (tail 2) [1,0] = 359414999291950792704 :=
  (assemble ((tail 2).take 5) (tail 7) _ data7 (by decide)).trans (by decide)

private def data8 : List (Entry (tail 21)) :=
  [⟨3888,[2,0,3,1,3,3,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0],0,by decide⟩,
   ⟨-3888,[0,1,3,1,3,3,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0],7962624,by decide⟩,
   ⟨-1296,[2,1,3,1,3,3,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0],15925248,by decide⟩,
   ⟨-1296,[1,0,1,2,3,3,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0],-31186944,by decide⟩,
   ⟨-3888,[1,0,3,2,3,3,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0],-663552,by decide⟩,
   ⟨3888,[0,1,3,2,3,3,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0],11280384,by decide⟩]

private theorem join8 : scan (tail 17) [3,3,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0] = 35258499072 :=
  (assemble ((tail 17).take 4) (tail 21) _ data8 (by decide)).trans (by decide)

private def data9 : List (Entry (tail 17)) :=
  [⟨-62208,[3,2,0,2,3,1,3,0,1,0,1,2,2,3,1,2,0],18059231232,by decide⟩,
   ⟨186624,[3,2,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0],21069103104,by decide⟩,
   ⟨-93312,[3,3,0,2,4,1,3,0,1,0,1,2,2,3,1,2,0],35258499072,join8⟩]

private theorem join9 : scan (tail 12) [1,3,0,1,0,1,2,2,3,1,2,0] = -481469424205824 :=
  (assemble ((tail 12).take 5) (tail 17) _ data9 (by decide)).trans (by decide)

private def data10 : List (Entry (tail 12)) :=
  [⟨-2592,[1,3,0,1,0,1,2,2,3,1,2,0],-481469424205824,join9⟩]

private theorem join10 : scan (tail 7) [1,2,2,3,1,2,0] = 1247968747541495808 :=
  (assemble ((tail 7).take 5) (tail 12) _ data10 (by decide)).trans (by decide)

private def data11 : List (Entry (tail 17)) :=
  [⟨93312,[3,1,0,2,4,3,1,0,3,0,1,2,2,1,3,2,0],-4299816960,by decide⟩,
   ⟨-62208,[3,2,0,2,4,3,1,0,3,0,1,2,2,1,3,2,0],-9029615616,by decide⟩]

private theorem join11 : scan (tail 12) [3,1,0,3,0,1,2,2,1,3,2,0] = 160489808068608 :=
  (assemble ((tail 12).take 5) (tail 17) _ data11 (by decide)).trans (by decide)

private def data12 : List (Entry (tail 12)) :=
  [⟨2592,[3,1,0,3,0,1,2,2,1,3,2,0],160489808068608,join11⟩]

private theorem join12 : scan (tail 7) [1,2,2,1,3,2,0] = 415989582513831936 :=
  (assemble ((tail 7).take 5) (tail 12) _ data12 (by decide)).trans (by decide)

private def data13 : List (Entry (tail 17)) :=
  [⟨93312,[3,1,0,2,4,3,1,0,3,0,2,1,1,2,3,2,0],-2579890176,by decide⟩,
   ⟨-62208,[3,2,0,2,4,3,1,0,3,0,2,1,1,2,3,2,0],-5159780352,by decide⟩]

private theorem join13 : scan (tail 12) [3,1,0,3,0,2,1,1,2,3,2,0] = 80244904034304 :=
  (assemble ((tail 12).take 5) (tail 17) _ data13 (by decide)).trans (by decide)

private def data14 : List (Entry (tail 12)) :=
  [⟨5184,[3,1,0,3,0,2,1,1,2,3,2,0],80244904034304,join13⟩]

private theorem join14 : scan (tail 7) [2,1,1,2,3,2,0] = 415989582513831936 :=
  (assemble ((tail 7).take 5) (tail 12) _ data14 (by decide)).trans (by decide)

private def data15 : List (Entry (tail 7)) :=
  [⟨864,[1,3,1,2,1,2,0],0,by decide⟩,
   ⟨-432,[2,3,1,2,1,2,0],0,by decide⟩,
   ⟨-864,[1,2,1,3,1,2,0],0,by decide⟩,
   ⟨432,[1,2,2,3,1,2,0],1247968747541495808,join10⟩,
   ⟨-432,[1,2,2,1,3,2,0],415989582513831936,join12⟩,
   ⟨432,[2,1,1,2,3,2,0],415989582513831936,join14⟩]

private theorem join15 : scan (tail 2) [2,0] = 539122498937926189056 :=
  (assemble ((tail 2).take 5) (tail 7) _ data15 (by decide)).trans (by decide)

private def data16 : List (Entry (tail 21)) :=
  [⟨-1296,[2,1,2,0,3,3,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1],-3981312,by decide⟩,
   ⟨3888,[2,1,3,0,3,3,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1],1327104,by decide⟩,
   ⟨-3888,[1,2,3,0,3,3,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1],5308416,by decide⟩,
   ⟨-3888,[0,1,3,2,3,3,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1],0,by decide⟩,
   ⟨3888,[0,2,3,2,3,3,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1],5971968,by decide⟩,
   ⟨-1296,[1,2,3,2,3,3,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1],7962624,by decide⟩]

private theorem join16 : scan (tail 17) [3,3,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1] = 2579890176 :=
  (assemble ((tail 17).take 4) (tail 21) _ data16 (by decide)).trans (by decide)

private def data17 : List (Entry (tail 17)) :=
  [⟨-31104,[3,0,1,0,3,2,3,1,2,1,2,0,0,3,2,0,1],2579890176,by decide⟩,
   ⟨82944,[3,0,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1],2579890176,by decide⟩,
   ⟨-20736,[3,3,1,0,4,2,3,1,2,1,2,0,0,3,2,0,1],2579890176,join16⟩]

private theorem join17 : scan (tail 12) [2,3,1,2,1,2,0,0,3,2,0,1] = 80244904034304 :=
  (assemble ((tail 12).take 5) (tail 17) _ data17 (by decide)).trans (by decide)

private def data18 : List (Entry (tail 12)) :=
  [⟨5184,[2,3,1,2,1,2,0,0,3,2,0,1],80244904034304,join17⟩]

private theorem join18 : scan (tail 7) [2,0,0,3,2,0,1] = 415989582513831936 :=
  (assemble ((tail 7).take 5) (tail 12) _ data18 (by decide)).trans (by decide)

private def data19 : List (Entry (tail 17)) :=
  [⟨62208,[3,0,1,0,4,3,2,1,3,1,0,2,2,0,3,0,1],-2579890176,by decide⟩,
   ⟨-31104,[3,2,1,0,4,3,2,1,3,1,0,2,2,0,3,0,1],-6019743744,by decide⟩]

private theorem join19 : scan (tail 12) [3,2,1,3,1,0,2,2,0,3,0,1] = 26748301344768 :=
  (assemble ((tail 12).take 5) (tail 17) _ data19 (by decide)).trans (by decide)

private def data20 : List (Entry (tail 12)) :=
  [⟨2592,[3,2,1,3,1,0,2,2,0,3,0,1],26748301344768,join19⟩]

private theorem join20 : scan (tail 7) [0,2,2,0,3,0,1] = 69331597085638656 :=
  (assemble ((tail 7).take 5) (tail 12) _ data20 (by decide)).trans (by decide)

private def data21 : List (Entry (tail 17)) :=
  [⟨62208,[3,0,1,0,4,3,2,1,3,1,2,0,0,2,3,0,1],-2579890176,by decide⟩,
   ⟨-31104,[3,2,1,0,4,3,2,1,3,1,2,0,0,2,3,0,1],-4299816960,by decide⟩]

private theorem join21 : scan (tail 12) [3,2,1,3,1,2,0,0,2,3,0,1] = -26748301344768 :=
  (assemble ((tail 12).take 5) (tail 17) _ data21 (by decide)).trans (by decide)

private def data22 : List (Entry (tail 12)) :=
  [⟨7776,[3,2,1,3,1,2,0,0,2,3,0,1],-26748301344768,join21⟩]

private theorem join22 : scan (tail 7) [2,0,0,2,3,0,1] = -207994791256915968 :=
  (assemble ((tail 7).take 5) (tail 12) _ data22 (by decide)).trans (by decide)

private def data23 : List (Entry (tail 7)) :=
  [⟨432,[0,3,2,0,2,0,1],0,by decide⟩,
   ⟨-144,[2,3,2,0,2,0,1],0,by decide⟩,
   ⟨-432,[2,0,0,3,2,0,1],415989582513831936,join18⟩,
   ⟨144,[2,0,2,3,2,0,1],0,by decide⟩,
   ⟨-432,[0,2,2,0,3,0,1],69331597085638656,join20⟩,
   ⟨432,[2,0,0,2,3,0,1],-207994791256915968,join22⟩]

private theorem join23 : scan (tail 2) [0,1] = -299512499409958993920 :=
  (assemble ((tail 2).take 5) (tail 7) _ data23 (by decide)).trans (by decide)

private def data24 : List (Entry (tail 21)) :=
  [⟨-3888,[1,0,3,0,3,3,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1],-7962624,by decide⟩,
   ⟨3888,[2,0,3,0,3,3,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1],-11943936,by decide⟩,
   ⟨-1296,[2,1,3,0,3,3,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1],0,by decide⟩,
   ⟨-1296,[0,1,0,2,3,3,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1],-36495360,by decide⟩,
   ⟨-1296,[1,0,3,2,3,3,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1],-14598144,by decide⟩,
   ⟨1296,[0,1,3,2,3,3,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1],1327104,by decide⟩]

private theorem join24 : scan (tail 17) [3,3,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1] = 52457766912 :=
  (assemble ((tail 17).take 4) (tail 21) _ data24 (by decide)).trans (by decide)

private def data25 : List (Entry (tail 17)) :=
  [⟨-93312,[3,2,1,2,3,0,3,1,0,1,0,2,2,3,0,2,1],18059231232,by decide⟩,
   ⟨248832,[3,2,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1],30098718720,by decide⟩,
   ⟨-124416,[3,3,1,2,4,0,3,1,0,1,0,2,2,3,0,2,1],52457766912,join24⟩]

private theorem join25 : scan (tail 12) [0,3,1,0,1,0,2,2,3,0,2,1] = -722204136308736 :=
  (assemble ((tail 12).take 5) (tail 17) _ data25 (by decide)).trans (by decide)

private def data26 : List (Entry (tail 12)) :=
  [⟨-5184,[0,3,1,0,1,0,2,2,3,0,2,1],-722204136308736,join25⟩]

private theorem join26 : scan (tail 7) [0,2,2,3,0,2,1] = 3743906242624487424 :=
  (assemble ((tail 7).take 5) (tail 12) _ data26 (by decide)).trans (by decide)

private def data27 : List (Entry (tail 17)) :=
  [⟨62208,[3,0,1,2,4,3,0,1,3,1,0,2,2,0,3,2,1],-4299816960,by decide⟩,
   ⟨-31104,[3,2,1,2,4,3,0,1,3,1,0,2,2,0,3,2,1],-6019743744,by decide⟩]

private theorem join27 : scan (tail 12) [3,0,1,3,1,0,2,2,0,3,2,1] = -80244904034304 :=
  (assemble ((tail 12).take 5) (tail 17) _ data27 (by decide)).trans (by decide)

private def data28 : List (Entry (tail 12)) :=
  [⟨2592,[3,0,1,3,1,0,2,2,0,3,2,1],-80244904034304,join27⟩]

private theorem join28 : scan (tail 7) [0,2,2,0,3,2,1] = -207994791256915968 :=
  (assemble ((tail 7).take 5) (tail 12) _ data28 (by decide)).trans (by decide)

private def data29 : List (Entry (tail 17)) :=
  [⟨62208,[3,0,1,2,4,3,0,1,3,1,2,0,0,2,3,2,1],-2579890176,by decide⟩,
   ⟨-31104,[3,2,1,2,4,3,0,1,3,1,2,0,0,2,3,2,1],-2579890176,by decide⟩]

private theorem join29 : scan (tail 12) [3,0,1,3,1,2,0,0,2,3,2,1] = -80244904034304 :=
  (assemble ((tail 12).take 5) (tail 17) _ data29 (by decide)).trans (by decide)

private def data30 : List (Entry (tail 12)) :=
  [⟨7776,[3,0,1,3,1,2,0,0,2,3,2,1],-80244904034304,join29⟩]

private theorem join30 : scan (tail 7) [2,0,0,2,3,2,1] = -623984373770747904 :=
  (assemble ((tail 7).take 5) (tail 12) _ data30 (by decide)).trans (by decide)

private def data31 : List (Entry (tail 7)) :=
  [⟨432,[0,3,0,2,0,2,1],0,by decide⟩,
   ⟨-144,[2,3,0,2,0,2,1],0,by decide⟩,
   ⟨-432,[0,2,0,3,0,2,1],0,by decide⟩,
   ⟨144,[0,2,2,3,0,2,1],3743906242624487424,join26⟩,
   ⟨-144,[0,2,2,0,3,2,1],-207994791256915968,join28⟩,
   ⟨144,[2,0,0,2,3,2,1],-623984373770747904,join30⟩]

private theorem join31 : scan (tail 2) [2,1] = 479219999055934390272 :=
  (assemble ((tail 2).take 5) (tail 7) _ data31 (by decide)).trans (by decide)

private def data32 : List (Entry (tail 21)) :=
  [⟨-1296,[1,2,1,0,3,3,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2],-9953280,by decide⟩,
   ⟨3888,[2,1,3,0,3,3,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2],-6635520,by decide⟩,
   ⟨-3888,[1,2,3,0,3,3,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2],-663552,by decide⟩,
   ⟨-3888,[0,1,3,1,3,3,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2],-3981312,by decide⟩,
   ⟨-1296,[2,1,3,1,3,3,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2],-7962624,by decide⟩,
   ⟨3888,[0,2,3,1,3,3,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2],0,by decide⟩]

private theorem join32 : scan (tail 17) [3,3,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2] = 15479341056 :=
  (assemble ((tail 17).take 4) (tail 21) _ data32 (by decide)).trans (by decide)

private def data33 : List (Entry (tail 17)) :=
  [⟨-62208,[3,0,2,0,3,1,3,2,1,2,1,0,0,3,1,0,2],2579890176,by decide⟩,
   ⟨124416,[3,0,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2],6449725440,by decide⟩,
   ⟨-31104,[3,3,2,0,4,1,3,2,1,2,1,0,0,3,1,0,2],15479341056,join32⟩]

private theorem join33 : scan (tail 12) [1,3,2,1,2,1,0,0,3,1,0,2] = 160489808068608 :=
  (assemble ((tail 12).take 5) (tail 17) _ data33 (by decide)).trans (by decide)

private def data34 : List (Entry (tail 12)) :=
  [⟨2592,[1,3,2,1,2,1,0,0,3,1,0,2],160489808068608,join33⟩]

private theorem join34 : scan (tail 7) [1,0,0,3,1,0,2] = 415989582513831936 :=
  (assemble ((tail 7).take 5) (tail 12) _ data34 (by decide)).trans (by decide)

private def data35 : List (Entry (tail 17)) :=
  [⟨124416,[3,0,2,0,4,3,1,2,3,2,0,1,1,0,3,0,2],-859963392,by decide⟩,
   ⟨-93312,[3,1,2,0,4,3,1,2,3,2,0,1,1,0,3,0,2],-859963392,by decide⟩]

private theorem join35 : scan (tail 12) [3,1,2,3,2,0,1,1,0,3,0,2] = -26748301344768 :=
  (assemble ((tail 12).take 5) (tail 17) _ data35 (by decide)).trans (by decide)

private def data36 : List (Entry (tail 12)) :=
  [⟨5184,[3,1,2,3,2,0,1,1,0,3,0,2],-26748301344768,join35⟩]

private theorem join36 : scan (tail 7) [0,1,1,0,3,0,2] = -138663194171277312 :=
  (assemble ((tail 7).take 5) (tail 12) _ data36 (by decide)).trans (by decide)

private def data37 : List (Entry (tail 17)) :=
  [⟨124416,[3,0,2,0,4,3,1,2,3,2,1,0,0,1,3,0,2],-1289945088,by decide⟩,
   ⟨-93312,[3,1,2,0,4,3,1,2,3,2,1,0,0,1,3,0,2],0,by decide⟩]

private theorem join37 : scan (tail 12) [3,1,2,3,2,1,0,0,1,3,0,2] = -160489808068608 :=
  (assemble ((tail 12).take 5) (tail 17) _ data37 (by decide)).trans (by decide)

private def data38 : List (Entry (tail 12)) :=
  [⟨7776,[3,1,2,3,2,1,0,0,1,3,0,2],-160489808068608,join37⟩]

private theorem join38 : scan (tail 7) [1,0,0,1,3,0,2] = -1247968747541495808 :=
  (assemble ((tail 7).take 5) (tail 12) _ data38 (by decide)).trans (by decide)

private def data39 : List (Entry (tail 7)) :=
  [⟨432,[0,3,1,0,1,0,2],0,by decide⟩,
   ⟨-288,[1,3,1,0,1,0,2],0,by decide⟩,
   ⟨-432,[1,0,0,3,1,0,2],415989582513831936,join34⟩,
   ⟨288,[1,0,1,3,1,0,2],0,by decide⟩,
   ⟨-432,[0,1,1,0,3,0,2],-138663194171277312,join36⟩,
   ⟨432,[1,0,0,1,3,0,2],-1247968747541495808,join38⟩]

private theorem join39 : scan (tail 2) [0,2] = -658927498701909786624 :=
  (assemble ((tail 2).take 5) (tail 7) _ data39 (by decide)).trans (by decide)

private def data40 : List (Entry (tail 21)) :=
  [⟨-3888,[1,0,3,0,3,3,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2],-10616832,by decide⟩,
   ⟨3888,[2,0,3,0,3,3,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2],-15925248,by decide⟩,
   ⟨-1296,[1,2,3,0,3,3,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2],0,by decide⟩,
   ⟨-1296,[0,2,0,1,3,3,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2],-14598144,by decide⟩,
   ⟨-1296,[2,0,3,1,3,3,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2],-21897216,by decide⟩,
   ⟨1296,[0,2,3,1,3,3,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2],-663552,by decide⟩]

private theorem join40 : scan (tail 17) [3,3,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2] = 25798901760 :=
  (assemble ((tail 17).take 4) (tail 21) _ data40 (by decide)).trans (by decide)

private def data41 : List (Entry (tail 17)) :=
  [⟨-93312,[3,1,2,1,3,0,3,2,0,2,0,1,1,3,0,1,2],2579890176,by decide⟩,
   ⟨186624,[3,1,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2],6879707136,by decide⟩,
   ⟨-62208,[3,3,2,1,4,0,3,2,0,2,0,1,1,3,0,1,2],25798901760,join40⟩]

private theorem join41 : scan (tail 12) [0,3,2,0,2,0,1,1,3,0,1,2] = -561714328240128 :=
  (assemble ((tail 12).take 5) (tail 17) _ data41 (by decide)).trans (by decide)

private def data42 : List (Entry (tail 12)) :=
  [⟨-2592,[0,3,2,0,2,0,1,1,3,0,1,2],-561714328240128,join41⟩]

private theorem join42 : scan (tail 7) [0,1,1,3,0,1,2] = 1455963538798411776 :=
  (assemble ((tail 7).take 5) (tail 12) _ data42 (by decide)).trans (by decide)

private def data43 : List (Entry (tail 17)) :=
  [⟨124416,[3,0,2,1,4,3,0,2,3,2,0,1,1,0,3,1,2],0,by decide⟩,
   ⟨-93312,[3,1,2,1,4,3,0,2,3,2,0,1,1,0,3,1,2],-859963392,by decide⟩]

private theorem join43 : scan (tail 12) [3,0,2,3,2,0,1,1,0,3,1,2] = 80244904034304 :=
  (assemble ((tail 12).take 5) (tail 17) _ data43 (by decide)).trans (by decide)

private def data44 : List (Entry (tail 12)) :=
  [⟨5184,[3,0,2,3,2,0,1,1,0,3,1,2],80244904034304,join43⟩]

private theorem join44 : scan (tail 7) [0,1,1,0,3,1,2] = 415989582513831936 :=
  (assemble ((tail 7).take 5) (tail 12) _ data44 (by decide)).trans (by decide)

private def data45 : List (Entry (tail 17)) :=
  [⟨124416,[3,0,2,1,4,3,0,2,3,2,1,0,0,1,3,1,2],-1289945088,by decide⟩,
   ⟨-93312,[3,1,2,1,4,3,0,2,3,2,1,0,0,1,3,1,2],-859963392,by decide⟩]

private theorem join45 : scan (tail 12) [3,0,2,3,2,1,0,0,1,3,1,2] = -80244904034304 :=
  (assemble ((tail 12).take 5) (tail 17) _ data45 (by decide)).trans (by decide)

private def data46 : List (Entry (tail 12)) :=
  [⟨7776,[3,0,2,3,2,1,0,0,1,3,1,2],-80244904034304,join45⟩]

private theorem join46 : scan (tail 7) [1,0,0,1,3,1,2] = -623984373770747904 :=
  (assemble ((tail 7).take 5) (tail 12) _ data46 (by decide)).trans (by decide)

private def data47 : List (Entry (tail 7)) :=
  [⟨432,[0,3,0,1,0,1,2],0,by decide⟩,
   ⟨-288,[1,3,0,1,0,1,2],0,by decide⟩,
   ⟨-432,[0,1,0,3,0,1,2],0,by decide⟩,
   ⟨288,[0,1,1,3,0,1,2],1455963538798411776,join42⟩,
   ⟨-288,[0,1,1,0,3,1,2],415989582513831936,join44⟩,
   ⟨288,[1,0,0,1,3,1,2],-623984373770747904,join46⟩]

private theorem join47 : scan (tail 2) [1,2] = 119804999763983597568 :=
  (assemble ((tail 2).take 5) (tail 7) _ data47 (by decide)).trans (by decide)

private def data48 : List (Entry (tail 2)) :=
  [⟨-2,[1,0],359414999291950792704,join7⟩,
   ⟨2,[2,0],539122498937926189056,join15⟩,
   ⟨2,[0,1],-299512499409958993920,join23⟩,
   ⟨-2,[2,1],479219999055934390272,join31⟩,
   ⟨-2,[0,2],-658927498701909786624,join39⟩,
   ⟨2,[1,2],119804999763983597568,join47⟩]

private theorem join48 : scan (tail 0) [] = 359414999291950792704 :=
  (assemble ((tail 0).take 2) (tail 2) _ data48 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = 359414999291950792704 := join48

end MathPapers.Combinatorics.BKWTenMissingCycleBlocks
