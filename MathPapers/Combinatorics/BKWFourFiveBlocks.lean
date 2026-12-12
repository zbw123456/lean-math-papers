import MathPapers.Combinatorics.BKWLightGrid

/-! Bounded pieces of the difference-grid certificate for the missing-column
pattern 2,1,1. Every frontier is exhaustively checked; terminal summations
retain all zero and nonzero continuations. -/
namespace MathPapers.Combinatorics.BKWFourFiveBlocks
open BKWLightGrid
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def schedule : List Row := [(3,[]),(3,[0]),(3,[0,1]),(3,[0,1,2]),(4,[1,2,0,3]),(3,[1]),(3,[0,2]),(3,[1,3,0]),(4,[5,0,2,4,1]),(3,[7,2]),(3,[8,0,2]),(4,[8,0,9,1]),(4,[0,1,10,2,6]),(4,[1,4,3,6]),(4,[0,4,7,13]),(4,[1,5,8,0,10]),(4,[13,2,11,0]),(4,[0,6,9,12,1]),(4,[6,9,1,7,10,0]),(4,[16,5,18,4]),(4,[0,7,14,19,5]),(4,[9,12,1,8,15,0]),(4,[2,1,21,7]),(4,[6,0,5,18,7]),(4,[4,7,1,0])]

private def tail (depth : Nat) := schedule.drop depth

private def data0 : List (Entry (tail 12)) :=
  [⟨-41472,[4,3,0,4,2,1,0,4,3,2,1,0],0,by decide⟩,
   ⟨82944,[3,0,2,4,2,1,0,4,3,2,1,0],0,by decide⟩,
   ⟨-165888,[4,0,2,4,2,1,0,4,3,2,1,0],0,by decide⟩,
   ⟨-20736,[0,3,2,4,2,1,0,4,3,2,1,0],0,by decide⟩,
   ⟨-20736,[4,3,2,4,2,1,0,4,3,2,1,0],0,by decide⟩,
   ⟨165888,[4,0,3,4,2,1,0,4,3,2,1,0],0,by decide⟩]

private theorem join0 : scan (tail 7) [1,0,4,3,2,1,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data0 (by decide)).trans (by decide)

private def data1 : List (Entry (tail 12)) :=
  [⟨-82944,[3,2,0,4,1,2,0,4,3,2,1,0],0,by decide⟩,
   ⟨165888,[4,2,0,4,1,2,0,4,3,2,1,0],0,by decide⟩,
   ⟨-165888,[4,3,0,4,1,2,0,4,3,2,1,0],0,by decide⟩,
   ⟨41472,[4,0,3,4,1,2,0,4,3,2,1,0],0,by decide⟩,
   ⟨20736,[0,2,3,4,1,2,0,4,3,2,1,0],0,by decide⟩,
   ⟨20736,[4,2,3,4,1,2,0,4,3,2,1,0],0,by decide⟩]

private theorem join1 : scan (tail 7) [2,0,4,3,2,1,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data1 (by decide)).trans (by decide)

private def data2 : List (Entry (tail 12)) :=
  [⟨165888,[3,0,2,4,2,0,1,4,3,2,1,0],0,by decide⟩,
   ⟨-331776,[4,0,2,4,2,0,1,4,3,2,1,0],-252428641478023053312,by decide⟩,
   ⟨-41472,[0,3,2,4,2,0,1,4,3,2,1,0],0,by decide⟩,
   ⟨-41472,[4,3,2,4,2,0,1,4,3,2,1,0],0,by decide⟩,
   ⟨248832,[4,0,3,4,2,0,1,4,3,2,1,0],0,by decide⟩]

private theorem join2 : scan (tail 7) [0,1,4,3,2,1,0] = 83749764955012576535642112 :=
  (assemble ((tail 7).take 5) (tail 12) _ data2 (by decide)).trans (by decide)

private def data3 : List (Entry (tail 12)) :=
  [⟨-165888,[3,2,0,4,0,2,1,4,3,2,1,0],0,by decide⟩,
   ⟨331776,[4,2,0,4,0,2,1,4,3,2,1,0],-252428641478023053312,by decide⟩,
   ⟨-248832,[4,3,0,4,0,2,1,4,3,2,1,0],-84142880492674351104,by decide⟩,
   ⟨41472,[0,2,3,4,0,2,1,4,3,2,1,0],0,by decide⟩,
   ⟨41472,[4,2,3,4,0,2,1,4,3,2,1,0],0,by decide⟩]

private theorem join3 : scan (tail 7) [2,1,4,3,2,1,0] = -62812323716259432401731584 :=
  (assemble ((tail 7).take 5) (tail 12) _ data3 (by decide)).trans (by decide)

private def data4 : List (Entry (tail 12)) :=
  [⟨82944,[3,0,2,4,1,0,2,4,3,2,1,0],0,by decide⟩,
   ⟨-165888,[4,0,2,4,1,0,2,4,3,2,1,0],757285924434069159936,by decide⟩,
   ⟨-82944,[0,3,2,4,1,0,2,4,3,2,1,0],0,by decide⟩,
   ⟨-82944,[4,3,2,4,1,0,2,4,3,2,1,0],0,by decide⟩,
   ⟨124416,[4,0,3,4,1,0,2,4,3,2,1,0],0,by decide⟩,
   ⟨62208,[0,2,3,4,1,0,2,4,3,2,1,0],0,by decide⟩,
   ⟨62208,[4,2,3,4,1,0,2,4,3,2,1,0],0,by decide⟩]

private theorem join4 : scan (tail 7) [0,2,4,3,2,1,0] = -125624647432518864803463168 :=
  (assemble ((tail 7).take 5) (tail 12) _ data4 (by decide)).trans (by decide)

private def data5 : List (Entry (tail 12)) :=
  [⟨-82944,[3,2,0,4,0,1,2,4,3,2,1,0],0,by decide⟩,
   ⟨165888,[4,2,0,4,0,1,2,4,3,2,1,0],0,by decide⟩,
   ⟨-124416,[4,3,0,4,0,1,2,4,3,2,1,0],0,by decide⟩,
   ⟨-62208,[0,3,2,4,0,1,2,4,3,2,1,0],0,by decide⟩,
   ⟨-62208,[4,3,2,4,0,1,2,4,3,2,1,0],0,by decide⟩,
   ⟨82944,[0,2,3,4,0,1,2,4,3,2,1,0],0,by decide⟩,
   ⟨82944,[4,2,3,4,0,1,2,4,3,2,1,0],0,by decide⟩]

private theorem join5 : scan (tail 7) [1,2,4,3,2,1,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data5 (by decide)).trans (by decide)

private def data6 : List (Entry (tail 12)) :=
  [⟨-20736,[4,2,0,4,3,1,0,4,2,3,1,0],0,by decide⟩,
   ⟨-62208,[4,0,2,4,3,1,0,4,2,3,1,0],0,by decide⟩,
   ⟨62208,[2,0,3,4,3,1,0,4,2,3,1,0],0,by decide⟩,
   ⟨62208,[4,0,3,4,3,1,0,4,2,3,1,0],0,by decide⟩,
   ⟨-31104,[0,2,3,4,3,1,0,4,2,3,1,0],0,by decide⟩,
   ⟨-10368,[4,2,3,4,3,1,0,4,2,3,1,0],0,by decide⟩]

private theorem join6 : scan (tail 7) [1,0,4,2,3,1,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data6 (by decide)).trans (by decide)

private def data7 : List (Entry (tail 12)) :=
  [⟨62208,[4,2,0,4,1,3,0,4,2,3,1,0],0,by decide⟩,
   ⟨-62208,[2,3,0,4,1,3,0,4,2,3,1,0],0,by decide⟩,
   ⟨-62208,[4,3,0,4,1,3,0,4,2,3,1,0],0,by decide⟩,
   ⟨20736,[4,0,2,4,1,3,0,4,2,3,1,0],0,by decide⟩,
   ⟨31104,[0,3,2,4,1,3,0,4,2,3,1,0],0,by decide⟩,
   ⟨10368,[4,3,2,4,1,3,0,4,2,3,1,0],0,by decide⟩]

private theorem join7 : scan (tail 7) [3,0,4,2,3,1,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data7 (by decide)).trans (by decide)

private def data8 : List (Entry (tail 12)) :=
  [⟨-124416,[4,0,2,4,3,0,1,4,2,3,1,0],0,by decide⟩,
   ⟨93312,[2,0,3,4,3,0,1,4,2,3,1,0],0,by decide⟩,
   ⟨93312,[4,0,3,4,3,0,1,4,2,3,1,0],336571521970697404416,by decide⟩,
   ⟨-46656,[0,2,3,4,3,0,1,4,2,3,1,0],0,by decide⟩,
   ⟨-15552,[4,2,3,4,3,0,1,4,2,3,1,0],0,by decide⟩]

private theorem join8 : scan (tail 7) [0,1,4,2,3,1,0] = 31406161858129716200865792 :=
  (assemble ((tail 7).take 5) (tail 12) _ data8 (by decide)).trans (by decide)

private def data9 : List (Entry (tail 12)) :=
  [⟨124416,[4,2,0,4,0,3,1,4,2,3,1,0],504857282956046106624,by decide⟩,
   ⟨-93312,[2,3,0,4,0,3,1,4,2,3,1,0],0,by decide⟩,
   ⟨-93312,[4,3,0,4,0,3,1,4,2,3,1,0],336571521970697404416,by decide⟩,
   ⟨46656,[0,3,2,4,0,3,1,4,2,3,1,0],0,by decide⟩,
   ⟨15552,[4,3,2,4,0,3,1,4,2,3,1,0],0,by decide⟩]

private theorem join9 : scan (tail 7) [3,1,4,2,3,1,0] = 31406161858129716200865792 :=
  (assemble ((tail 7).take 5) (tail 12) _ data9 (by decide)).trans (by decide)

private def data10 : List (Entry (tail 12)) :=
  [⟨-41472,[4,0,2,4,1,0,3,4,2,3,1,0],0,by decide⟩,
   ⟨-62208,[0,3,2,4,1,0,3,4,2,3,1,0],0,by decide⟩,
   ⟨-20736,[4,3,2,4,1,0,3,4,2,3,1,0],0,by decide⟩,
   ⟨31104,[2,0,3,4,1,0,3,4,2,3,1,0],0,by decide⟩,
   ⟨31104,[4,0,3,4,1,0,3,4,2,3,1,0],-2019429131824184426496,by decide⟩,
   ⟨46656,[0,2,3,4,1,0,3,4,2,3,1,0],0,by decide⟩,
   ⟨15552,[4,2,3,4,1,0,3,4,2,3,1,0],0,by decide⟩]

private theorem join10 : scan (tail 7) [0,3,4,2,3,1,0] = -62812323716259432401731584 :=
  (assemble ((tail 7).take 5) (tail 12) _ data10 (by decide)).trans (by decide)

private def data11 : List (Entry (tail 12)) :=
  [⟨41472,[4,2,0,4,0,1,3,4,2,3,1,0],0,by decide⟩,
   ⟨-31104,[2,3,0,4,0,1,3,4,2,3,1,0],0,by decide⟩,
   ⟨-31104,[4,3,0,4,0,1,3,4,2,3,1,0],0,by decide⟩,
   ⟨-46656,[0,3,2,4,0,1,3,4,2,3,1,0],0,by decide⟩,
   ⟨-15552,[4,3,2,4,0,1,3,4,2,3,1,0],0,by decide⟩,
   ⟨62208,[0,2,3,4,0,1,3,4,2,3,1,0],0,by decide⟩,
   ⟨20736,[4,2,3,4,0,1,3,4,2,3,1,0],0,by decide⟩]

private theorem join11 : scan (tail 7) [1,3,4,2,3,1,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data11 (by decide)).trans (by decide)

private def data12 : List (Entry (tail 7)) :=
  [⟨15552,[1,0,4,3,2,1,0],0,join0⟩,
   ⟨-15552,[2,0,4,3,2,1,0],0,join1⟩,
   ⟨-15552,[0,1,4,3,2,1,0],83749764955012576535642112,join2⟩,
   ⟨15552,[2,1,4,3,2,1,0],-62812323716259432401731584,join3⟩,
   ⟨15552,[0,2,4,3,2,1,0],-125624647432518864803463168,join4⟩,
   ⟨-15552,[1,2,4,3,2,1,0],0,join5⟩,
   ⟨-5184,[1,0,4,2,3,1,0],0,join6⟩,
   ⟨5184,[3,0,4,2,3,1,0],0,join7⟩,
   ⟨5184,[0,1,4,2,3,1,0],31406161858129716200865792,join8⟩,
   ⟨-5184,[3,1,4,2,3,1,0],31406161858129716200865792,join9⟩,
   ⟨-5184,[0,3,4,2,3,1,0],-62812323716259432401731584,join10⟩,
   ⟨5184,[1,3,4,2,3,1,0],0,join11⟩]

private theorem join12 : scan (tail 2) [1,0] = -3907429033741066770846918377472 :=
  (assemble ((tail 2).take 5) (tail 7) _ data12 (by decide)).trans (by decide)

private def data13 : List (Entry (tail 12)) :=
  [⟨124416,[3,1,0,4,2,1,0,4,3,1,2,0],0,by decide⟩,
   ⟨-186624,[4,1,0,4,2,1,0,4,3,1,2,0],0,by decide⟩,
   ⟨-62208,[4,3,0,4,2,1,0,4,3,1,2,0],0,by decide⟩,
   ⟨248832,[4,0,3,4,2,1,0,4,3,1,2,0],0,by decide⟩,
   ⟨-31104,[0,1,3,4,2,1,0,4,3,1,2,0],0,by decide⟩,
   ⟨-93312,[4,1,3,4,2,1,0,4,3,1,2,0],0,by decide⟩]

private theorem join13 : scan (tail 7) [1,0,4,3,1,2,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data13 (by decide)).trans (by decide)

private def data14 : List (Entry (tail 12)) :=
  [⟨-248832,[4,3,0,4,1,2,0,4,3,1,2,0],0,by decide⟩,
   ⟨-124416,[3,0,1,4,1,2,0,4,3,1,2,0],0,by decide⟩,
   ⟨186624,[4,0,1,4,1,2,0,4,3,1,2,0],0,by decide⟩,
   ⟨31104,[0,3,1,4,1,2,0,4,3,1,2,0],0,by decide⟩,
   ⟨93312,[4,3,1,4,1,2,0,4,3,1,2,0],0,by decide⟩,
   ⟨62208,[4,0,3,4,1,2,0,4,3,1,2,0],0,by decide⟩]

private theorem join14 : scan (tail 7) [2,0,4,3,1,2,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data14 (by decide)).trans (by decide)

private def data15 : List (Entry (tail 12)) :=
  [⟨248832,[3,0,1,4,2,0,1,4,3,1,2,0],0,by decide⟩,
   ⟨-373248,[4,0,1,4,2,0,1,4,3,1,2,0],-504857282956046106624,by decide⟩,
   ⟨-15552,[0,3,1,4,2,0,1,4,3,1,2,0],0,by decide⟩,
   ⟨-46656,[4,3,1,4,2,0,1,4,3,1,2,0],0,by decide⟩,
   ⟨373248,[4,0,3,4,2,0,1,4,3,1,2,0],0,by decide⟩,
   ⟨-46656,[0,1,3,4,2,0,1,4,3,1,2,0],0,by decide⟩,
   ⟨-139968,[4,1,3,4,2,0,1,4,3,1,2,0],0,by decide⟩]

private theorem join15 : scan (tail 7) [0,1,4,3,1,2,0] = 188436971148778297205194752 :=
  (assemble ((tail 7).take 5) (tail 12) _ data15 (by decide)).trans (by decide)

private def data16 : List (Entry (tail 12)) :=
  [⟨-248832,[3,1,0,4,0,2,1,4,3,1,2,0],0,by decide⟩,
   ⟨373248,[4,1,0,4,0,2,1,4,3,1,2,0],0,by decide⟩,
   ⟨-373248,[4,3,0,4,0,2,1,4,3,1,2,0],0,by decide⟩,
   ⟨46656,[0,3,1,4,0,2,1,4,3,1,2,0],0,by decide⟩,
   ⟨139968,[4,3,1,4,0,2,1,4,3,1,2,0],0,by decide⟩,
   ⟨15552,[0,1,3,4,0,2,1,4,3,1,2,0],0,by decide⟩,
   ⟨46656,[4,1,3,4,0,2,1,4,3,1,2,0],0,by decide⟩]

private theorem join16 : scan (tail 7) [2,1,4,3,1,2,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data16 (by decide)).trans (by decide)

private def data17 : List (Entry (tail 12)) :=
  [⟨124416,[3,0,1,4,1,0,2,4,3,1,2,0],0,by decide⟩,
   ⟨-186624,[4,0,1,4,1,0,2,4,3,1,2,0],336571521970697404416,by decide⟩,
   ⟨-31104,[0,3,1,4,1,0,2,4,3,1,2,0],0,by decide⟩,
   ⟨-93312,[4,3,1,4,1,0,2,4,3,1,2,0],0,by decide⟩,
   ⟨186624,[4,0,3,4,1,0,2,4,3,1,2,0],0,by decide⟩]

private theorem join17 : scan (tail 7) [0,2,4,3,1,2,0] = -62812323716259432401731584 :=
  (assemble ((tail 7).take 5) (tail 12) _ data17 (by decide)).trans (by decide)

private def data18 : List (Entry (tail 12)) :=
  [⟨-124416,[3,1,0,4,0,1,2,4,3,1,2,0],0,by decide⟩,
   ⟨186624,[4,1,0,4,0,1,2,4,3,1,2,0],336571521970697404416,by decide⟩,
   ⟨-186624,[4,3,0,4,0,1,2,4,3,1,2,0],224381014647131602944,by decide⟩,
   ⟨31104,[0,1,3,4,0,1,2,4,3,1,2,0],0,by decide⟩,
   ⟨93312,[4,1,3,4,0,1,2,4,3,1,2,0],0,by decide⟩]

private theorem join18 : scan (tail 7) [1,2,4,3,1,2,0] = 20937441238753144133910528 :=
  (assemble ((tail 7).take 5) (tail 12) _ data18 (by decide)).trans (by decide)

private def data19 : List (Entry (tail 12)) :=
  [⟨-82944,[4,1,0,4,3,2,0,4,1,3,2,0],0,by decide⟩,
   ⟨62208,[4,0,1,4,3,2,0,4,1,3,2,0],0,by decide⟩,
   ⟨41472,[1,0,3,4,3,2,0,4,1,3,2,0],0,by decide⟩,
   ⟨20736,[4,0,3,4,3,2,0,4,1,3,2,0],0,by decide⟩,
   ⟨-31104,[0,1,3,4,3,2,0,4,1,3,2,0],0,by decide⟩,
   ⟨-10368,[4,1,3,4,3,2,0,4,1,3,2,0],0,by decide⟩]

private theorem join19 : scan (tail 7) [2,0,4,1,3,2,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data19 (by decide)).trans (by decide)

private def data20 : List (Entry (tail 12)) :=
  [⟨-62208,[4,1,0,4,2,3,0,4,1,3,2,0],0,by decide⟩,
   ⟨-41472,[1,3,0,4,2,3,0,4,1,3,2,0],0,by decide⟩,
   ⟨-20736,[4,3,0,4,2,3,0,4,1,3,2,0],0,by decide⟩,
   ⟨82944,[4,0,1,4,2,3,0,4,1,3,2,0],0,by decide⟩,
   ⟨31104,[0,3,1,4,2,3,0,4,1,3,2,0],0,by decide⟩,
   ⟨10368,[4,3,1,4,2,3,0,4,1,3,2,0],0,by decide⟩]

private theorem join20 : scan (tail 7) [3,0,4,1,3,2,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data20 (by decide)).trans (by decide)

private def data21 : List (Entry (tail 12)) :=
  [⟨-62208,[4,0,1,4,3,0,2,4,1,3,2,0],0,by decide⟩,
   ⟨124416,[1,0,3,4,3,0,2,4,1,3,2,0],0,by decide⟩,
   ⟨62208,[4,0,3,4,3,0,2,4,1,3,2,0],-336571521970697404416,by decide⟩,
   ⟨-93312,[0,1,3,4,3,0,2,4,1,3,2,0],0,by decide⟩,
   ⟨-31104,[4,1,3,4,3,0,2,4,1,3,2,0],0,by decide⟩]

private theorem join21 : scan (tail 7) [0,2,4,1,3,2,0] = -20937441238753144133910528 :=
  (assemble ((tail 7).take 5) (tail 12) _ data21 (by decide)).trans (by decide)

private def data22 : List (Entry (tail 12)) :=
  [⟨62208,[4,1,0,4,0,3,2,4,1,3,2,0],2019429131824184426496,by decide⟩,
   ⟨-124416,[1,3,0,4,0,3,2,4,1,3,2,0],0,by decide⟩,
   ⟨-62208,[4,3,0,4,0,3,2,4,1,3,2,0],-336571521970697404416,by decide⟩,
   ⟨93312,[0,3,1,4,0,3,2,4,1,3,2,0],0,by decide⟩,
   ⟨31104,[4,3,1,4,0,3,2,4,1,3,2,0],0,by decide⟩]

private theorem join22 : scan (tail 7) [3,2,4,1,3,2,0] = 146562088671272008937373696 :=
  (assemble ((tail 7).take 5) (tail 12) _ data22 (by decide)).trans (by decide)

private def data23 : List (Entry (tail 12)) :=
  [⟨-41472,[4,0,1,4,2,0,3,4,1,3,2,0],0,by decide⟩,
   ⟨-15552,[0,3,1,4,2,0,3,4,1,3,2,0],0,by decide⟩,
   ⟨-5184,[4,3,1,4,2,0,3,4,1,3,2,0],0,by decide⟩,
   ⟨82944,[1,0,3,4,2,0,3,4,1,3,2,0],0,by decide⟩,
   ⟨41472,[4,0,3,4,2,0,3,4,1,3,2,0],-504857282956046106624,by decide⟩,
   ⟨-46656,[0,1,3,4,2,0,3,4,1,3,2,0],0,by decide⟩,
   ⟨-15552,[4,1,3,4,2,0,3,4,1,3,2,0],0,by decide⟩]

private theorem join23 : scan (tail 7) [0,3,4,1,3,2,0] = -20937441238753144133910528 :=
  (assemble ((tail 7).take 5) (tail 12) _ data23 (by decide)).trans (by decide)

private def data24 : List (Entry (tail 12)) :=
  [⟨41472,[4,1,0,4,0,2,3,4,1,3,2,0],0,by decide⟩,
   ⟨-82944,[1,3,0,4,0,2,3,4,1,3,2,0],0,by decide⟩,
   ⟨-41472,[4,3,0,4,0,2,3,4,1,3,2,0],0,by decide⟩,
   ⟨46656,[0,3,1,4,0,2,3,4,1,3,2,0],0,by decide⟩,
   ⟨15552,[4,3,1,4,0,2,3,4,1,3,2,0],0,by decide⟩,
   ⟨15552,[0,1,3,4,0,2,3,4,1,3,2,0],0,by decide⟩,
   ⟨5184,[4,1,3,4,0,2,3,4,1,3,2,0],0,by decide⟩]

private theorem join24 : scan (tail 7) [2,3,4,1,3,2,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data24 (by decide)).trans (by decide)

private def data25 : List (Entry (tail 7)) :=
  [⟨7776,[1,0,4,3,1,2,0],0,join13⟩,
   ⟨-7776,[2,0,4,3,1,2,0],0,join14⟩,
   ⟨-7776,[0,1,4,3,1,2,0],188436971148778297205194752,join15⟩,
   ⟨7776,[2,1,4,3,1,2,0],0,join16⟩,
   ⟨7776,[0,2,4,3,1,2,0],-62812323716259432401731584,join17⟩,
   ⟨-7776,[1,2,4,3,1,2,0],20937441238753144133910528,join18⟩,
   ⟨-2592,[2,0,4,1,3,2,0],0,join19⟩,
   ⟨2592,[3,0,4,1,3,2,0],0,join20⟩,
   ⟨2592,[0,2,4,1,3,2,0],-20937441238753144133910528,join21⟩,
   ⟨-2592,[3,2,4,1,3,2,0],146562088671272008937373696,join22⟩,
   ⟨-2592,[0,3,4,1,3,2,0],-20937441238753144133910528,join23⟩,
   ⟨2592,[2,3,4,1,3,2,0],0,join24⟩]

private theorem join25 : scan (tail 2) [2,0] = -2496412993779014881374420074496 :=
  (assemble ((tail 2).take 5) (tail 7) _ data25 (by decide)).trans (by decide)

private def data26 : List (Entry (tail 12)) :=
  [⟨186624,[2,1,0,4,3,1,0,4,2,1,3,0],0,by decide⟩,
   ⟨-559872,[4,1,0,4,3,1,0,4,2,1,3,0],0,by decide⟩,
   ⟨186624,[4,2,0,4,3,1,0,4,2,1,3,0],0,by decide⟩,
   ⟨559872,[4,0,2,4,3,1,0,4,2,1,3,0],0,by decide⟩,
   ⟨-93312,[0,1,2,4,3,1,0,4,2,1,3,0],0,by decide⟩,
   ⟨-279936,[4,1,2,4,3,1,0,4,2,1,3,0],0,by decide⟩]

private theorem join26 : scan (tail 7) [1,0,4,2,1,3,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data26 (by decide)).trans (by decide)

private def data27 : List (Entry (tail 12)) :=
  [⟨-559872,[4,2,0,4,1,3,0,4,2,1,3,0],0,by decide⟩,
   ⟨-186624,[2,0,1,4,1,3,0,4,2,1,3,0],0,by decide⟩,
   ⟨559872,[4,0,1,4,1,3,0,4,2,1,3,0],0,by decide⟩,
   ⟨93312,[0,2,1,4,1,3,0,4,2,1,3,0],0,by decide⟩,
   ⟨279936,[4,2,1,4,1,3,0,4,2,1,3,0],0,by decide⟩,
   ⟨-186624,[4,0,2,4,1,3,0,4,2,1,3,0],0,by decide⟩]

private theorem join27 : scan (tail 7) [3,0,4,2,1,3,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data27 (by decide)).trans (by decide)

private def data28 : List (Entry (tail 12)) :=
  [⟨279936,[2,0,1,4,3,0,1,4,2,1,3,0],0,by decide⟩,
   ⟨-839808,[4,0,1,4,3,0,1,4,2,1,3,0],-224381014647131602944,by decide⟩,
   ⟨46656,[0,2,1,4,3,0,1,4,2,1,3,0],0,by decide⟩,
   ⟨139968,[4,2,1,4,3,0,1,4,2,1,3,0],0,by decide⟩,
   ⟨1119744,[4,0,2,4,3,0,1,4,2,1,3,0],0,by decide⟩,
   ⟨-186624,[0,1,2,4,3,0,1,4,2,1,3,0],0,by decide⟩,
   ⟨-559872,[4,1,2,4,3,0,1,4,2,1,3,0],0,by decide⟩]

private theorem join28 : scan (tail 7) [0,1,4,2,1,3,0] = 188436971148778297205194752 :=
  (assemble ((tail 7).take 5) (tail 12) _ data28 (by decide)).trans (by decide)

private def data29 : List (Entry (tail 12)) :=
  [⟨-279936,[2,1,0,4,0,3,1,4,2,1,3,0],0,by decide⟩,
   ⟨839808,[4,1,0,4,0,3,1,4,2,1,3,0],0,by decide⟩,
   ⟨-1119744,[4,2,0,4,0,3,1,4,2,1,3,0],0,by decide⟩,
   ⟨186624,[0,2,1,4,0,3,1,4,2,1,3,0],0,by decide⟩,
   ⟨559872,[4,2,1,4,0,3,1,4,2,1,3,0],0,by decide⟩,
   ⟨-46656,[0,1,2,4,0,3,1,4,2,1,3,0],0,by decide⟩,
   ⟨-139968,[4,1,2,4,0,3,1,4,2,1,3,0],0,by decide⟩]

private theorem join29 : scan (tail 7) [3,1,4,2,1,3,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data29 (by decide)).trans (by decide)

private def data30 : List (Entry (tail 12)) :=
  [⟨93312,[2,0,1,4,1,0,3,4,2,1,3,0],0,by decide⟩,
   ⟨-279936,[4,0,1,4,1,0,3,4,2,1,3,0],-336571521970697404416,by decide⟩,
   ⟨-46656,[0,2,1,4,1,0,3,4,2,1,3,0],0,by decide⟩,
   ⟨-139968,[4,2,1,4,1,0,3,4,2,1,3,0],0,by decide⟩,
   ⟨373248,[4,0,2,4,1,0,3,4,2,1,3,0],0,by decide⟩]

private theorem join30 : scan (tail 7) [0,3,4,2,1,3,0] = 94218485574389148602597376 :=
  (assemble ((tail 7).take 5) (tail 12) _ data30 (by decide)).trans (by decide)

private def data31 : List (Entry (tail 12)) :=
  [⟨-93312,[2,1,0,4,0,1,3,4,2,1,3,0],0,by decide⟩,
   ⟨279936,[4,1,0,4,0,1,3,4,2,1,3,0],-336571521970697404416,by decide⟩,
   ⟨-373248,[4,2,0,4,0,1,3,4,2,1,3,0],504857282956046106624,by decide⟩,
   ⟨46656,[0,1,2,4,0,1,3,4,2,1,3,0],0,by decide⟩,
   ⟨139968,[4,1,2,4,0,1,3,4,2,1,3,0],0,by decide⟩]

private theorem join31 : scan (tail 7) [1,3,4,2,1,3,0] = -282655456723167445807792128 :=
  (assemble ((tail 7).take 5) (tail 12) _ data31 (by decide)).trans (by decide)

private def data32 : List (Entry (tail 12)) :=
  [⟨-497664,[4,1,0,4,3,2,0,4,1,2,3,0],0,by decide⟩,
   ⟨82944,[1,2,0,4,3,2,0,4,1,2,3,0],0,by decide⟩,
   ⟨165888,[4,2,0,4,3,2,0,4,1,2,3,0],0,by decide⟩,
   ⟨373248,[4,0,1,4,3,2,0,4,1,2,3,0],0,by decide⟩,
   ⟨-62208,[0,2,1,4,3,2,0,4,1,2,3,0],0,by decide⟩,
   ⟨-62208,[4,2,1,4,3,2,0,4,1,2,3,0],0,by decide⟩]

private theorem join32 : scan (tail 7) [2,0,4,1,2,3,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data32 (by decide)).trans (by decide)

private def data33 : List (Entry (tail 12)) :=
  [⟨-373248,[4,1,0,4,2,3,0,4,1,2,3,0],0,by decide⟩,
   ⟨497664,[4,0,1,4,2,3,0,4,1,2,3,0],0,by decide⟩,
   ⟨-82944,[1,0,2,4,2,3,0,4,1,2,3,0],0,by decide⟩,
   ⟨-165888,[4,0,2,4,2,3,0,4,1,2,3,0],0,by decide⟩,
   ⟨62208,[0,1,2,4,2,3,0,4,1,2,3,0],0,by decide⟩,
   ⟨62208,[4,1,2,4,2,3,0,4,1,2,3,0],0,by decide⟩]

private theorem join33 : scan (tail 7) [3,0,4,1,2,3,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data33 (by decide)).trans (by decide)

private def data34 : List (Entry (tail 12)) :=
  [⟨-373248,[4,0,1,4,3,0,2,4,1,2,3,0],0,by decide⟩,
   ⟨62208,[0,2,1,4,3,0,2,4,1,2,3,0],0,by decide⟩,
   ⟨62208,[4,2,1,4,3,0,2,4,1,2,3,0],0,by decide⟩,
   ⟨248832,[1,0,2,4,3,0,2,4,1,2,3,0],0,by decide⟩,
   ⟨497664,[4,0,2,4,3,0,2,4,1,2,3,0],84142880492674351104,by decide⟩,
   ⟨-248832,[0,1,2,4,3,0,2,4,1,2,3,0],0,by decide⟩,
   ⟨-248832,[4,1,2,4,3,0,2,4,1,2,3,0],0,by decide⟩]

private theorem join34 : scan (tail 7) [0,2,4,1,2,3,0] = 41874882477506288267821056 :=
  (assemble ((tail 7).take 5) (tail 12) _ data34 (by decide)).trans (by decide)

private def data35 : List (Entry (tail 12)) :=
  [⟨373248,[4,1,0,4,0,3,2,4,1,2,3,0],0,by decide⟩,
   ⟨-248832,[1,2,0,4,0,3,2,4,1,2,3,0],0,by decide⟩,
   ⟨-497664,[4,2,0,4,0,3,2,4,1,2,3,0],0,by decide⟩,
   ⟨248832,[0,2,1,4,0,3,2,4,1,2,3,0],0,by decide⟩,
   ⟨248832,[4,2,1,4,0,3,2,4,1,2,3,0],0,by decide⟩,
   ⟨-62208,[0,1,2,4,0,3,2,4,1,2,3,0],0,by decide⟩,
   ⟨-62208,[4,1,2,4,0,3,2,4,1,2,3,0],0,by decide⟩]

private theorem join35 : scan (tail 7) [3,2,4,1,2,3,0] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data35 (by decide)).trans (by decide)

private def data36 : List (Entry (tail 12)) :=
  [⟨-248832,[4,0,1,4,2,0,3,4,1,2,3,0],0,by decide⟩,
   ⟨165888,[1,0,2,4,2,0,3,4,1,2,3,0],0,by decide⟩,
   ⟨331776,[4,0,2,4,2,0,3,4,1,2,3,0],252428641478023053312,by decide⟩,
   ⟨-124416,[0,1,2,4,2,0,3,4,1,2,3,0],0,by decide⟩,
   ⟨-124416,[4,1,2,4,2,0,3,4,1,2,3,0],0,by decide⟩]

private theorem join36 : scan (tail 7) [0,3,4,1,2,3,0] = 83749764955012576535642112 :=
  (assemble ((tail 7).take 5) (tail 12) _ data36 (by decide)).trans (by decide)

private def data37 : List (Entry (tail 12)) :=
  [⟨248832,[4,1,0,4,0,2,3,4,1,2,3,0],-757285924434069159936,by decide⟩,
   ⟨-165888,[1,2,0,4,0,2,3,4,1,2,3,0],0,by decide⟩,
   ⟨-331776,[4,2,0,4,0,2,3,4,1,2,3,0],252428641478023053312,by decide⟩,
   ⟨124416,[0,2,1,4,0,2,3,4,1,2,3,0],0,by decide⟩,
   ⟨124416,[4,2,1,4,0,2,3,4,1,2,3,0],0,by decide⟩]

private theorem join37 : scan (tail 7) [2,3,4,1,2,3,0] = -272186736103790873740836864 :=
  (assemble ((tail 7).take 5) (tail 12) _ data37 (by decide)).trans (by decide)

private def data38 : List (Entry (tail 7)) :=
  [⟨5184,[1,0,4,2,1,3,0],0,join26⟩,
   ⟨-5184,[3,0,4,2,1,3,0],0,join27⟩,
   ⟨-5184,[0,1,4,2,1,3,0],188436971148778297205194752,join28⟩,
   ⟨5184,[3,1,4,2,1,3,0],0,join29⟩,
   ⟨5184,[0,3,4,2,1,3,0],94218485574389148602597376,join30⟩,
   ⟨-5184,[1,3,4,2,1,3,0],-282655456723167445807792128,join31⟩,
   ⟨-5184,[2,0,4,1,2,3,0],0,join32⟩,
   ⟨5184,[3,0,4,1,2,3,0],0,join33⟩,
   ⟨5184,[0,2,4,1,2,3,0],41874882477506288267821056,join34⟩,
   ⟨-5184,[3,2,4,1,2,3,0],0,join35⟩,
   ⟨-5184,[0,3,4,1,2,3,0],83749764955012576535642112,join36⟩,
   ⟨5184,[2,3,4,1,2,3,0],-272186736103790873740836864,join37⟩]

private theorem join38 : scan (tail 2) [3,0] = -651238172290177795141153062912 :=
  (assemble ((tail 2).take 5) (tail 7) _ data38 (by decide)).trans (by decide)

private def data39 : List (Entry (tail 12)) :=
  [⟨124416,[3,1,2,4,2,1,0,4,3,2,0,1],0,by decide⟩,
   ⟨-248832,[4,1,2,4,2,1,0,4,3,2,0,1],378642962217034579968,by decide⟩,
   ⟨-41472,[1,3,2,4,2,1,0,4,3,2,0,1],0,by decide⟩,
   ⟨-82944,[4,3,2,4,2,1,0,4,3,2,0,1],0,by decide⟩,
   ⟨248832,[4,1,3,4,2,1,0,4,3,2,0,1],0,by decide⟩]

private theorem join39 : scan (tail 7) [1,0,4,3,2,0,1] = -94218485574389148602597376 :=
  (assemble ((tail 7).take 5) (tail 12) _ data39 (by decide)).trans (by decide)

private def data40 : List (Entry (tail 12)) :=
  [⟨-124416,[3,2,1,4,1,2,0,4,3,2,0,1],0,by decide⟩,
   ⟨248832,[4,2,1,4,1,2,0,4,3,2,0,1],378642962217034579968,by decide⟩,
   ⟨-248832,[4,3,1,4,1,2,0,4,3,2,0,1],-63107160369505763328,by decide⟩,
   ⟨41472,[1,2,3,4,1,2,0,4,3,2,0,1],0,by decide⟩,
   ⟨82944,[4,2,3,4,1,2,0,4,3,2,0,1],0,by decide⟩]

private theorem join40 : scan (tail 7) [2,0,4,3,2,0,1] = 109921566503454006703030272 :=
  (assemble ((tail 7).take 5) (tail 12) _ data40 (by decide)).trans (by decide)

private def data41 : List (Entry (tail 12)) :=
  [⟨124416,[4,3,1,4,2,0,1,4,3,2,0,1],0,by decide⟩,
   ⟨248832,[3,1,2,4,2,0,1,4,3,2,0,1],0,by decide⟩,
   ⟨-497664,[4,1,2,4,2,0,1,4,3,2,0,1],0,by decide⟩,
   ⟨-82944,[1,3,2,4,2,0,1,4,3,2,0,1],0,by decide⟩,
   ⟨-165888,[4,3,2,4,2,0,1,4,3,2,0,1],0,by decide⟩,
   ⟨373248,[4,1,3,4,2,0,1,4,3,2,0,1],0,by decide⟩]

private theorem join41 : scan (tail 7) [0,1,4,3,2,0,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data41 (by decide)).trans (by decide)

private def data42 : List (Entry (tail 12)) :=
  [⟨-248832,[3,2,1,4,0,2,1,4,3,2,0,1],0,by decide⟩,
   ⟨497664,[4,2,1,4,0,2,1,4,3,2,0,1],0,by decide⟩,
   ⟨-373248,[4,3,1,4,0,2,1,4,3,2,0,1],0,by decide⟩,
   ⟨-124416,[4,1,3,4,0,2,1,4,3,2,0,1],0,by decide⟩,
   ⟨82944,[1,2,3,4,0,2,1,4,3,2,0,1],0,by decide⟩,
   ⟨165888,[4,2,3,4,0,2,1,4,3,2,0,1],0,by decide⟩]

private theorem join42 : scan (tail 7) [2,1,4,3,2,0,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data42 (by decide)).trans (by decide)

private def data43 : List (Entry (tail 12)) :=
  [⟨124416,[3,2,1,4,1,0,2,4,3,2,0,1],0,by decide⟩,
   ⟨-248832,[4,2,1,4,1,0,2,4,3,2,0,1],0,by decide⟩,
   ⟨248832,[4,3,1,4,1,0,2,4,3,2,0,1],0,by decide⟩,
   ⟨-165888,[1,3,2,4,1,0,2,4,3,2,0,1],0,by decide⟩,
   ⟨-331776,[4,3,2,4,1,0,2,4,3,2,0,1],0,by decide⟩,
   ⟨124416,[1,2,3,4,1,0,2,4,3,2,0,1],0,by decide⟩,
   ⟨248832,[4,2,3,4,1,0,2,4,3,2,0,1],0,by decide⟩]

private theorem join43 : scan (tail 7) [0,2,4,3,2,0,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data43 (by decide)).trans (by decide)

private def data44 : List (Entry (tail 12)) :=
  [⟨-124416,[3,1,2,4,0,1,2,4,3,2,0,1],0,by decide⟩,
   ⟨248832,[4,1,2,4,0,1,2,4,3,2,0,1],252428641478023053312,by decide⟩,
   ⟨-124416,[1,3,2,4,0,1,2,4,3,2,0,1],0,by decide⟩,
   ⟨-248832,[4,3,2,4,0,1,2,4,3,2,0,1],0,by decide⟩,
   ⟨-248832,[4,1,3,4,0,1,2,4,3,2,0,1],0,by decide⟩,
   ⟨165888,[1,2,3,4,0,1,2,4,3,2,0,1],0,by decide⟩,
   ⟨331776,[4,2,3,4,0,1,2,4,3,2,0,1],0,by decide⟩]

private theorem join44 : scan (tail 7) [1,2,4,3,2,0,1] = 62812323716259432401731584 :=
  (assemble ((tail 7).take 5) (tail 12) _ data44 (by decide)).trans (by decide)

private def data45 : List (Entry (tail 12)) :=
  [⟨-124416,[4,1,2,4,3,1,0,4,2,3,0,1],0,by decide⟩,
   ⟨124416,[2,1,3,4,3,1,0,4,2,3,0,1],0,by decide⟩,
   ⟨124416,[4,1,3,4,3,1,0,4,2,3,0,1],-378642962217034579968,by decide⟩,
   ⟨-82944,[1,2,3,4,3,1,0,4,2,3,0,1],0,by decide⟩,
   ⟨-41472,[4,2,3,4,3,1,0,4,2,3,0,1],0,by decide⟩]

private theorem join45 : scan (tail 7) [1,0,4,2,3,0,1] = -47109242787194574301298688 :=
  (assemble ((tail 7).take 5) (tail 12) _ data45 (by decide)).trans (by decide)

private def data46 : List (Entry (tail 12)) :=
  [⟨124416,[4,2,1,4,1,3,0,4,2,3,0,1],378642962217034579968,by decide⟩,
   ⟨-124416,[2,3,1,4,1,3,0,4,2,3,0,1],0,by decide⟩,
   ⟨-124416,[4,3,1,4,1,3,0,4,2,3,0,1],-378642962217034579968,by decide⟩,
   ⟨82944,[1,3,2,4,1,3,0,4,2,3,0,1],0,by decide⟩,
   ⟨41472,[4,3,2,4,1,3,0,4,2,3,0,1],0,by decide⟩]

private theorem join46 : scan (tail 7) [3,0,4,2,3,0,1] = 94218485574389148602597376 :=
  (assemble ((tail 7).take 5) (tail 12) _ data46 (by decide)).trans (by decide)

private def data47 : List (Entry (tail 12)) :=
  [⟨62208,[4,2,1,4,3,0,1,4,2,3,0,1],0,by decide⟩,
   ⟨-248832,[4,1,2,4,3,0,1,4,2,3,0,1],0,by decide⟩,
   ⟨186624,[2,1,3,4,3,0,1,4,2,3,0,1],0,by decide⟩,
   ⟨186624,[4,1,3,4,3,0,1,4,2,3,0,1],0,by decide⟩,
   ⟨-124416,[1,2,3,4,3,0,1,4,2,3,0,1],0,by decide⟩,
   ⟨-62208,[4,2,3,4,3,0,1,4,2,3,0,1],0,by decide⟩]

private theorem join47 : scan (tail 7) [0,1,4,2,3,0,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data47 (by decide)).trans (by decide)

private def data48 : List (Entry (tail 12)) :=
  [⟨248832,[4,2,1,4,0,3,1,4,2,3,0,1],0,by decide⟩,
   ⟨-186624,[2,3,1,4,0,3,1,4,2,3,0,1],0,by decide⟩,
   ⟨-186624,[4,3,1,4,0,3,1,4,2,3,0,1],0,by decide⟩,
   ⟨-62208,[4,1,2,4,0,3,1,4,2,3,0,1],0,by decide⟩,
   ⟨124416,[1,3,2,4,0,3,1,4,2,3,0,1],0,by decide⟩,
   ⟨62208,[4,3,2,4,0,3,1,4,2,3,0,1],0,by decide⟩]

private theorem join48 : scan (tail 7) [3,1,4,2,3,0,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data48 (by decide)).trans (by decide)

private def data49 : List (Entry (tail 12)) :=
  [⟨-62208,[4,2,1,4,1,0,3,4,2,3,0,1],0,by decide⟩,
   ⟨62208,[2,3,1,4,1,0,3,4,2,3,0,1],0,by decide⟩,
   ⟨62208,[4,3,1,4,1,0,3,4,2,3,0,1],0,by decide⟩,
   ⟨-165888,[1,3,2,4,1,0,3,4,2,3,0,1],0,by decide⟩,
   ⟨-82944,[4,3,2,4,1,0,3,4,2,3,0,1],0,by decide⟩,
   ⟨124416,[1,2,3,4,1,0,3,4,2,3,0,1],0,by decide⟩,
   ⟨62208,[4,2,3,4,1,0,3,4,2,3,0,1],0,by decide⟩]

private theorem join49 : scan (tail 7) [0,3,4,2,3,0,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data49 (by decide)).trans (by decide)

private def data50 : List (Entry (tail 12)) :=
  [⟨62208,[4,1,2,4,0,1,3,4,2,3,0,1],0,by decide⟩,
   ⟨-124416,[1,3,2,4,0,1,3,4,2,3,0,1],0,by decide⟩,
   ⟨-62208,[4,3,2,4,0,1,3,4,2,3,0,1],0,by decide⟩,
   ⟨-62208,[2,1,3,4,0,1,3,4,2,3,0,1],0,by decide⟩,
   ⟨-62208,[4,1,3,4,0,1,3,4,2,3,0,1],-378642962217034579968,by decide⟩,
   ⟨165888,[1,2,3,4,0,1,3,4,2,3,0,1],0,by decide⟩,
   ⟨82944,[4,2,3,4,0,1,3,4,2,3,0,1],0,by decide⟩]

private theorem join50 : scan (tail 7) [1,3,4,2,3,0,1] = 23554621393597287150649344 :=
  (assemble ((tail 7).take 5) (tail 12) _ data50 (by decide)).trans (by decide)

private def data51 : List (Entry (tail 7)) :=
  [⟨15552,[1,0,4,3,2,0,1],-94218485574389148602597376,join39⟩,
   ⟨-15552,[2,0,4,3,2,0,1],109921566503454006703030272,join40⟩,
   ⟨-15552,[0,1,4,3,2,0,1],0,join41⟩,
   ⟨15552,[2,1,4,3,2,0,1],0,join42⟩,
   ⟨15552,[0,2,4,3,2,0,1],0,join43⟩,
   ⟨-15552,[1,2,4,3,2,0,1],62812323716259432401731584,join44⟩,
   ⟨-5184,[1,0,4,2,3,0,1],-47109242787194574301298688,join45⟩,
   ⟨5184,[3,0,4,2,3,0,1],94218485574389148602597376,join46⟩,
   ⟨5184,[0,1,4,2,3,0,1],0,join47⟩,
   ⟨-5184,[3,1,4,2,3,0,1],0,join48⟩,
   ⟨-5184,[0,3,4,2,3,0,1],0,join49⟩,
   ⟨5184,[1,3,4,2,3,0,1],23554621393597287150649344,join50⟩]

private theorem join51 : scan (tail 2) [0,1] = -3296893247219025087902087380992 :=
  (assemble ((tail 2).take 5) (tail 7) _ data51 (by decide)).trans (by decide)

private def data52 : List (Entry (tail 12)) :=
  [⟨248832,[3,1,0,4,2,1,0,4,3,0,2,1],0,by decide⟩,
   ⟨-331776,[4,1,0,4,2,1,0,4,3,0,2,1],378642962217034579968,by decide⟩,
   ⟨27648,[1,3,0,4,2,1,0,4,3,0,2,1],0,by decide⟩,
   ⟨-110592,[4,3,0,4,2,1,0,4,3,0,2,1],0,by decide⟩,
   ⟨-110592,[1,0,3,4,2,1,0,4,3,0,2,1],0,by decide⟩,
   ⟨442368,[4,0,3,4,2,1,0,4,3,0,2,1],0,by decide⟩,
   ⟨-165888,[4,1,3,4,2,1,0,4,3,0,2,1],0,by decide⟩]

private theorem join52 : scan (tail 7) [1,0,4,3,0,2,1] = -125624647432518864803463168 :=
  (assemble ((tail 7).take 5) (tail 12) _ data52 (by decide)).trans (by decide)

private def data53 : List (Entry (tail 12)) :=
  [⟨110592,[1,3,0,4,1,2,0,4,3,0,2,1],0,by decide⟩,
   ⟨-442368,[4,3,0,4,1,2,0,4,3,0,2,1],0,by decide⟩,
   ⟨-248832,[3,0,1,4,1,2,0,4,3,0,2,1],0,by decide⟩,
   ⟨331776,[4,0,1,4,1,2,0,4,3,0,2,1],0,by decide⟩,
   ⟨165888,[4,3,1,4,1,2,0,4,3,0,2,1],0,by decide⟩,
   ⟨-27648,[1,0,3,4,1,2,0,4,3,0,2,1],0,by decide⟩,
   ⟨110592,[4,0,3,4,1,2,0,4,3,0,2,1],0,by decide⟩]

private theorem join53 : scan (tail 7) [2,0,4,3,0,2,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data53 (by decide)).trans (by decide)

private def data54 : List (Entry (tail 12)) :=
  [⟨497664,[3,0,1,4,2,0,1,4,3,0,2,1],0,by decide⟩,
   ⟨-663552,[4,0,1,4,2,0,1,4,3,0,2,1],0,by decide⟩,
   ⟨-82944,[4,3,1,4,2,0,1,4,3,0,2,1],0,by decide⟩,
   ⟨-165888,[1,0,3,4,2,0,1,4,3,0,2,1],0,by decide⟩,
   ⟨663552,[4,0,3,4,2,0,1,4,3,0,2,1],0,by decide⟩,
   ⟨-248832,[4,1,3,4,2,0,1,4,3,0,2,1],0,by decide⟩]

private theorem join54 : scan (tail 7) [0,1,4,3,0,2,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data54 (by decide)).trans (by decide)

private def data55 : List (Entry (tail 12)) :=
  [⟨-497664,[3,1,0,4,0,2,1,4,3,0,2,1],0,by decide⟩,
   ⟨663552,[4,1,0,4,0,2,1,4,3,0,2,1],0,by decide⟩,
   ⟨165888,[1,3,0,4,0,2,1,4,3,0,2,1],0,by decide⟩,
   ⟨-663552,[4,3,0,4,0,2,1,4,3,0,2,1],0,by decide⟩,
   ⟨248832,[4,3,1,4,0,2,1,4,3,0,2,1],0,by decide⟩,
   ⟨82944,[4,1,3,4,0,2,1,4,3,0,2,1],0,by decide⟩]

private theorem join55 : scan (tail 7) [2,1,4,3,0,2,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data55 (by decide)).trans (by decide)

private def data56 : List (Entry (tail 12)) :=
  [⟨248832,[3,0,1,4,1,0,2,4,3,0,2,1],0,by decide⟩,
   ⟨-331776,[4,0,1,4,1,0,2,4,3,0,2,1],189321481108517289984,by decide⟩,
   ⟨-165888,[4,3,1,4,1,0,2,4,3,0,2,1],-94660740554258644992,by decide⟩,
   ⟨-82944,[1,0,3,4,1,0,2,4,3,0,2,1],0,by decide⟩,
   ⟨331776,[4,0,3,4,1,0,2,4,3,0,2,1],0,by decide⟩]

private theorem join56 : scan (tail 7) [0,2,4,3,0,2,1] = -47109242787194574301298688 :=
  (assemble ((tail 7).take 5) (tail 12) _ data56 (by decide)).trans (by decide)

private def data57 : List (Entry (tail 12)) :=
  [⟨-248832,[3,1,0,4,0,1,2,4,3,0,2,1],0,by decide⟩,
   ⟨331776,[4,1,0,4,0,1,2,4,3,0,2,1],189321481108517289984,by decide⟩,
   ⟨82944,[1,3,0,4,0,1,2,4,3,0,2,1],0,by decide⟩,
   ⟨-331776,[4,3,0,4,0,1,2,4,3,0,2,1],0,by decide⟩,
   ⟨165888,[4,1,3,4,0,1,2,4,3,0,2,1],0,by decide⟩]

private theorem join57 : scan (tail 7) [1,2,4,3,0,2,1] = 62812323716259432401731584 :=
  (assemble ((tail 7).take 5) (tail 12) _ data57 (by decide)).trans (by decide)

private def data58 : List (Entry (tail 12)) :=
  [⟨-82944,[4,1,0,4,3,2,1,4,0,3,2,1],0,by decide⟩,
   ⟨62208,[4,0,1,4,3,2,1,4,0,3,2,1],0,by decide⟩,
   ⟨41472,[1,0,3,4,3,2,1,4,0,3,2,1],0,by decide⟩,
   ⟨20736,[4,0,3,4,3,2,1,4,0,3,2,1],0,by decide⟩,
   ⟨-31104,[0,1,3,4,3,2,1,4,0,3,2,1],0,by decide⟩,
   ⟨-10368,[4,1,3,4,3,2,1,4,0,3,2,1],0,by decide⟩]

private theorem join58 : scan (tail 7) [2,1,4,0,3,2,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data58 (by decide)).trans (by decide)

private def data59 : List (Entry (tail 12)) :=
  [⟨-62208,[4,1,0,4,2,3,1,4,0,3,2,1],0,by decide⟩,
   ⟨-41472,[1,3,0,4,2,3,1,4,0,3,2,1],0,by decide⟩,
   ⟨-20736,[4,3,0,4,2,3,1,4,0,3,2,1],0,by decide⟩,
   ⟨82944,[4,0,1,4,2,3,1,4,0,3,2,1],0,by decide⟩,
   ⟨31104,[0,3,1,4,2,3,1,4,0,3,2,1],0,by decide⟩,
   ⟨10368,[4,3,1,4,2,3,1,4,0,3,2,1],0,by decide⟩]

private theorem join59 : scan (tail 7) [3,1,4,0,3,2,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data59 (by decide)).trans (by decide)

private def data60 : List (Entry (tail 12)) :=
  [⟨-41472,[4,1,0,4,3,1,2,4,0,3,2,1],0,by decide⟩,
   ⟨82944,[1,0,3,4,3,1,2,4,0,3,2,1],0,by decide⟩,
   ⟨41472,[4,0,3,4,3,1,2,4,0,3,2,1],0,by decide⟩,
   ⟨-62208,[0,1,3,4,3,1,2,4,0,3,2,1],0,by decide⟩,
   ⟨-20736,[4,1,3,4,3,1,2,4,0,3,2,1],378642962217034579968,by decide⟩]

private theorem join60 : scan (tail 7) [1,2,4,0,3,2,1] = -7851540464532429050216448 :=
  (assemble ((tail 7).take 5) (tail 12) _ data60 (by decide)).trans (by decide)

private def data61 : List (Entry (tail 12)) :=
  [⟨-82944,[1,3,0,4,1,3,2,4,0,3,2,1],0,by decide⟩,
   ⟨-41472,[4,3,0,4,1,3,2,4,0,3,2,1],0,by decide⟩,
   ⟨41472,[4,0,1,4,1,3,2,4,0,3,2,1],378642962217034579968,by decide⟩,
   ⟨62208,[0,3,1,4,1,3,2,4,0,3,2,1],0,by decide⟩,
   ⟨20736,[4,3,1,4,1,3,2,4,0,3,2,1],378642962217034579968,by decide⟩]

private theorem join61 : scan (tail 7) [3,2,4,0,3,2,1] = 23554621393597287150649344 :=
  (assemble ((tail 7).take 5) (tail 12) _ data61 (by decide)).trans (by decide)

private def data62 : List (Entry (tail 12)) :=
  [⟨-20736,[4,1,0,4,2,1,3,4,0,3,2,1],0,by decide⟩,
   ⟨-13824,[1,3,0,4,2,1,3,4,0,3,2,1],0,by decide⟩,
   ⟨-6912,[4,3,0,4,2,1,3,4,0,3,2,1],0,by decide⟩,
   ⟨55296,[1,0,3,4,2,1,3,4,0,3,2,1],0,by decide⟩,
   ⟨27648,[4,0,3,4,2,1,3,4,0,3,2,1],0,by decide⟩,
   ⟨-31104,[0,1,3,4,2,1,3,4,0,3,2,1],0,by decide⟩,
   ⟨-10368,[4,1,3,4,2,1,3,4,0,3,2,1],-378642962217034579968,by decide⟩]

private theorem join62 : scan (tail 7) [1,3,4,0,3,2,1] = 3925770232266214525108224 :=
  (assemble ((tail 7).take 5) (tail 12) _ data62 (by decide)).trans (by decide)

private def data63 : List (Entry (tail 12)) :=
  [⟨-55296,[1,3,0,4,1,2,3,4,0,3,2,1],0,by decide⟩,
   ⟨-27648,[4,3,0,4,1,2,3,4,0,3,2,1],0,by decide⟩,
   ⟨20736,[4,0,1,4,1,2,3,4,0,3,2,1],0,by decide⟩,
   ⟨31104,[0,3,1,4,1,2,3,4,0,3,2,1],0,by decide⟩,
   ⟨10368,[4,3,1,4,1,2,3,4,0,3,2,1],0,by decide⟩,
   ⟨13824,[1,0,3,4,1,2,3,4,0,3,2,1],0,by decide⟩,
   ⟨6912,[4,0,3,4,1,2,3,4,0,3,2,1],0,by decide⟩]

private theorem join63 : scan (tail 7) [2,3,4,0,3,2,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data63 (by decide)).trans (by decide)

private def data64 : List (Entry (tail 7)) :=
  [⟨5184,[1,0,4,3,0,2,1],-125624647432518864803463168,join52⟩,
   ⟨-5184,[2,0,4,3,0,2,1],0,join53⟩,
   ⟨-5184,[0,1,4,3,0,2,1],0,join54⟩,
   ⟨5184,[2,1,4,3,0,2,1],0,join55⟩,
   ⟨5184,[0,2,4,3,0,2,1],-47109242787194574301298688,join56⟩,
   ⟨-5184,[1,2,4,3,0,2,1],62812323716259432401731584,join57⟩,
   ⟨-5184,[2,1,4,0,3,2,1],0,join58⟩,
   ⟨5184,[3,1,4,0,3,2,1],0,join59⟩,
   ⟨5184,[1,2,4,0,3,2,1],-7851540464532429050216448,join60⟩,
   ⟨-5184,[3,2,4,0,3,2,1],23554621393597287150649344,join61⟩,
   ⟨-5184,[1,3,4,0,3,2,1],3925770232266214525108224,join62⟩,
   ⟨5184,[2,3,4,0,3,2,1],0,join63⟩]

private theorem join64 : scan (tail 2) [2,1] = -1404232309000695870773111291904 :=
  (assemble ((tail 2).take 5) (tail 7) _ data64 (by decide)).trans (by decide)

private def data65 : List (Entry (tail 12)) :=
  [⟨497664,[2,1,0,4,3,1,0,4,2,0,3,1],0,by decide⟩,
   ⟨-995328,[4,1,0,4,3,1,0,4,2,0,3,1],94660740554258644992,by decide⟩,
   ⟨-82944,[1,2,0,4,3,1,0,4,2,0,3,1],0,by decide⟩,
   ⟨331776,[4,2,0,4,3,1,0,4,2,0,3,1],0,by decide⟩,
   ⟨-248832,[1,0,2,4,3,1,0,4,2,0,3,1],0,by decide⟩,
   ⟨995328,[4,0,2,4,3,1,0,4,2,0,3,1],0,by decide⟩,
   ⟨-497664,[4,1,2,4,3,1,0,4,2,0,3,1],0,by decide⟩]

private theorem join65 : scan (tail 7) [1,0,4,2,0,3,1] = -94218485574389148602597376 :=
  (assemble ((tail 7).take 5) (tail 12) _ data65 (by decide)).trans (by decide)

private def data66 : List (Entry (tail 12)) :=
  [⟨248832,[1,2,0,4,1,3,0,4,2,0,3,1],0,by decide⟩,
   ⟨-995328,[4,2,0,4,1,3,0,4,2,0,3,1],0,by decide⟩,
   ⟨-497664,[2,0,1,4,1,3,0,4,2,0,3,1],0,by decide⟩,
   ⟨995328,[4,0,1,4,1,3,0,4,2,0,3,1],0,by decide⟩,
   ⟨497664,[4,2,1,4,1,3,0,4,2,0,3,1],0,by decide⟩,
   ⟨82944,[1,0,2,4,1,3,0,4,2,0,3,1],0,by decide⟩,
   ⟨-331776,[4,0,2,4,1,3,0,4,2,0,3,1],0,by decide⟩]

private theorem join66 : scan (tail 7) [3,0,4,2,0,3,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data66 (by decide)).trans (by decide)

private def data67 : List (Entry (tail 12)) :=
  [⟨746496,[2,0,1,4,3,0,1,4,2,0,3,1],0,by decide⟩,
   ⟨-1492992,[4,0,1,4,3,0,1,4,2,0,3,1],0,by decide⟩,
   ⟨248832,[4,2,1,4,3,0,1,4,2,0,3,1],0,by decide⟩,
   ⟨-497664,[1,0,2,4,3,0,1,4,2,0,3,1],0,by decide⟩,
   ⟨1990656,[4,0,2,4,3,0,1,4,2,0,3,1],0,by decide⟩,
   ⟨-995328,[4,1,2,4,3,0,1,4,2,0,3,1],0,by decide⟩]

private theorem join67 : scan (tail 7) [0,1,4,2,0,3,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data67 (by decide)).trans (by decide)

private def data68 : List (Entry (tail 12)) :=
  [⟨-746496,[2,1,0,4,0,3,1,4,2,0,3,1],0,by decide⟩,
   ⟨1492992,[4,1,0,4,0,3,1,4,2,0,3,1],0,by decide⟩,
   ⟨497664,[1,2,0,4,0,3,1,4,2,0,3,1],0,by decide⟩,
   ⟨-1990656,[4,2,0,4,0,3,1,4,2,0,3,1],0,by decide⟩,
   ⟨995328,[4,2,1,4,0,3,1,4,2,0,3,1],0,by decide⟩,
   ⟨-248832,[4,1,2,4,0,3,1,4,2,0,3,1],0,by decide⟩]

private theorem join68 : scan (tail 7) [3,1,4,2,0,3,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data68 (by decide)).trans (by decide)

private def data69 : List (Entry (tail 12)) :=
  [⟨248832,[2,0,1,4,1,0,3,4,2,0,3,1],0,by decide⟩,
   ⟨-497664,[4,0,1,4,1,0,3,4,2,0,3,1],-189321481108517289984,by decide⟩,
   ⟨-248832,[4,2,1,4,1,0,3,4,2,0,3,1],-378642962217034579968,by decide⟩,
   ⟨-165888,[1,0,2,4,1,0,3,4,2,0,3,1],0,by decide⟩,
   ⟨663552,[4,0,2,4,1,0,3,4,2,0,3,1],0,by decide⟩]

private theorem join69 : scan (tail 7) [0,3,4,2,0,3,1] = 188436971148778297205194752 :=
  (assemble ((tail 7).take 5) (tail 12) _ data69 (by decide)).trans (by decide)

private def data70 : List (Entry (tail 12)) :=
  [⟨-248832,[2,1,0,4,0,1,3,4,2,0,3,1],0,by decide⟩,
   ⟨497664,[4,1,0,4,0,1,3,4,2,0,3,1],-189321481108517289984,by decide⟩,
   ⟨165888,[1,2,0,4,0,1,3,4,2,0,3,1],0,by decide⟩,
   ⟨-663552,[4,2,0,4,0,1,3,4,2,0,3,1],0,by decide⟩,
   ⟨248832,[4,1,2,4,0,1,3,4,2,0,3,1],0,by decide⟩]

private theorem join70 : scan (tail 7) [1,3,4,2,0,3,1] = -94218485574389148602597376 :=
  (assemble ((tail 7).take 5) (tail 12) _ data70 (by decide)).trans (by decide)

private def data71 : List (Entry (tail 12)) :=
  [⟨-497664,[4,1,0,4,3,2,1,4,0,2,3,1],0,by decide⟩,
   ⟨82944,[1,2,0,4,3,2,1,4,0,2,3,1],0,by decide⟩,
   ⟨165888,[4,2,0,4,3,2,1,4,0,2,3,1],0,by decide⟩,
   ⟨373248,[4,0,1,4,3,2,1,4,0,2,3,1],0,by decide⟩,
   ⟨-62208,[0,2,1,4,3,2,1,4,0,2,3,1],0,by decide⟩,
   ⟨-62208,[4,2,1,4,3,2,1,4,0,2,3,1],0,by decide⟩]

private theorem join71 : scan (tail 7) [2,1,4,0,2,3,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data71 (by decide)).trans (by decide)

private def data72 : List (Entry (tail 12)) :=
  [⟨-373248,[4,1,0,4,2,3,1,4,0,2,3,1],0,by decide⟩,
   ⟨497664,[4,0,1,4,2,3,1,4,0,2,3,1],0,by decide⟩,
   ⟨-82944,[1,0,2,4,2,3,1,4,0,2,3,1],0,by decide⟩,
   ⟨-165888,[4,0,2,4,2,3,1,4,0,2,3,1],0,by decide⟩,
   ⟨62208,[0,1,2,4,2,3,1,4,0,2,3,1],0,by decide⟩,
   ⟨62208,[4,1,2,4,2,3,1,4,0,2,3,1],0,by decide⟩]

private theorem join72 : scan (tail 7) [3,1,4,0,2,3,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data72 (by decide)).trans (by decide)

private def data73 : List (Entry (tail 12)) :=
  [⟨-248832,[4,1,0,4,3,1,2,4,0,2,3,1],0,by decide⟩,
   ⟨41472,[1,2,0,4,3,1,2,4,0,2,3,1],0,by decide⟩,
   ⟨82944,[4,2,0,4,3,1,2,4,0,2,3,1],0,by decide⟩,
   ⟨124416,[1,0,2,4,3,1,2,4,0,2,3,1],0,by decide⟩,
   ⟨248832,[4,0,2,4,3,1,2,4,0,2,3,1],0,by decide⟩,
   ⟨-124416,[0,1,2,4,3,1,2,4,0,2,3,1],0,by decide⟩,
   ⟨-124416,[4,1,2,4,3,1,2,4,0,2,3,1],63107160369505763328,by decide⟩]

private theorem join73 : scan (tail 7) [1,2,4,0,2,3,1] = -7851540464532429050216448 :=
  (assemble ((tail 7).take 5) (tail 12) _ data73 (by decide)).trans (by decide)

private def data74 : List (Entry (tail 12)) :=
  [⟨-124416,[1,2,0,4,1,3,2,4,0,2,3,1],0,by decide⟩,
   ⟨-248832,[4,2,0,4,1,3,2,4,0,2,3,1],0,by decide⟩,
   ⟨248832,[4,0,1,4,1,3,2,4,0,2,3,1],0,by decide⟩,
   ⟨124416,[0,2,1,4,1,3,2,4,0,2,3,1],0,by decide⟩,
   ⟨124416,[4,2,1,4,1,3,2,4,0,2,3,1],0,by decide⟩,
   ⟨-41472,[1,0,2,4,1,3,2,4,0,2,3,1],0,by decide⟩,
   ⟨-82944,[4,0,2,4,1,3,2,4,0,2,3,1],0,by decide⟩]

private theorem join74 : scan (tail 7) [3,2,4,0,2,3,1] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data74 (by decide)).trans (by decide)

private def data75 : List (Entry (tail 12)) :=
  [⟨-124416,[4,1,0,4,2,1,3,4,0,2,3,1],0,by decide⟩,
   ⟨82944,[1,0,2,4,2,1,3,4,0,2,3,1],0,by decide⟩,
   ⟨165888,[4,0,2,4,2,1,3,4,0,2,3,1],0,by decide⟩,
   ⟨-62208,[0,1,2,4,2,1,3,4,0,2,3,1],0,by decide⟩,
   ⟨-62208,[4,1,2,4,2,1,3,4,0,2,3,1],-378642962217034579968,by decide⟩]

private theorem join75 : scan (tail 7) [1,3,4,0,2,3,1] = 23554621393597287150649344 :=
  (assemble ((tail 7).take 5) (tail 12) _ data75 (by decide)).trans (by decide)

private def data76 : List (Entry (tail 12)) :=
  [⟨-82944,[1,2,0,4,1,2,3,4,0,2,3,1],0,by decide⟩,
   ⟨-165888,[4,2,0,4,1,2,3,4,0,2,3,1],0,by decide⟩,
   ⟨124416,[4,0,1,4,1,2,3,4,0,2,3,1],-252428641478023053312,by decide⟩,
   ⟨62208,[0,2,1,4,1,2,3,4,0,2,3,1],0,by decide⟩,
   ⟨62208,[4,2,1,4,1,2,3,4,0,2,3,1],-378642962217034579968,by decide⟩]

private theorem join76 : scan (tail 7) [2,3,4,0,2,3,1] = -54960783251727003351515136 :=
  (assemble ((tail 7).take 5) (tail 12) _ data76 (by decide)).trans (by decide)

private def data77 : List (Entry (tail 7)) :=
  [⟨2592,[1,0,4,2,0,3,1],-94218485574389148602597376,join65⟩,
   ⟨-2592,[3,0,4,2,0,3,1],0,join66⟩,
   ⟨-2592,[0,1,4,2,0,3,1],0,join67⟩,
   ⟨2592,[3,1,4,2,0,3,1],0,join68⟩,
   ⟨2592,[0,3,4,2,0,3,1],188436971148778297205194752,join69⟩,
   ⟨-2592,[1,3,4,2,0,3,1],-94218485574389148602597376,join70⟩,
   ⟨-7776,[2,1,4,0,2,3,1],0,join71⟩,
   ⟨7776,[3,1,4,0,2,3,1],0,join72⟩,
   ⟨7776,[1,2,4,0,2,3,1],-7851540464532429050216448,join73⟩,
   ⟨-7776,[3,2,4,0,2,3,1],0,join74⟩,
   ⟨-7776,[1,3,4,0,2,3,1],23554621393597287150649344,join75⟩,
   ⟨7776,[2,3,4,0,2,3,1],-54960783251727003351515136,join76⟩]

private theorem join77 : scan (tail 2) [3,1] = -183160735956612504883449298944 :=
  (assemble ((tail 2).take 5) (tail 7) _ data77 (by decide)).trans (by decide)

private def data78 : List (Entry (tail 12)) :=
  [⟨373248,[3,1,2,4,2,1,0,4,3,1,0,2],0,by decide⟩,
   ⟨-559872,[4,1,2,4,2,1,0,4,3,1,0,2],168285760985348702208,by decide⟩,
   ⟨-186624,[4,3,2,4,2,1,0,4,3,1,0,2],112190507323565801472,by decide⟩,
   ⟨-186624,[2,1,3,4,2,1,0,4,3,1,0,2],0,by decide⟩,
   ⟨559872,[4,1,3,4,2,1,0,4,3,1,0,2],0,by decide⟩]

private theorem join78 : scan (tail 7) [1,0,4,3,1,0,2] = -115155926813142292736507904 :=
  (assemble ((tail 7).take 5) (tail 12) _ data78 (by decide)).trans (by decide)

private def data79 : List (Entry (tail 12)) :=
  [⟨-373248,[3,2,1,4,1,2,0,4,3,1,0,2],0,by decide⟩,
   ⟨559872,[4,2,1,4,1,2,0,4,3,1,0,2],168285760985348702208,by decide⟩,
   ⟨186624,[2,3,1,4,1,2,0,4,3,1,0,2],0,by decide⟩,
   ⟨-559872,[4,3,1,4,1,2,0,4,3,1,0,2],0,by decide⟩,
   ⟨186624,[4,2,3,4,1,2,0,4,3,1,0,2],0,by decide⟩]

private theorem join79 : scan (tail 7) [2,0,4,3,1,0,2] = 94218485574389148602597376 :=
  (assemble ((tail 7).take 5) (tail 12) _ data79 (by decide)).trans (by decide)

private def data80 : List (Entry (tail 12)) :=
  [⟨-93312,[2,3,1,4,2,0,1,4,3,1,0,2],0,by decide⟩,
   ⟨279936,[4,3,1,4,2,0,1,4,3,1,0,2],0,by decide⟩,
   ⟨746496,[3,1,2,4,2,0,1,4,3,1,0,2],0,by decide⟩,
   ⟨-1119744,[4,1,2,4,2,0,1,4,3,1,0,2],0,by decide⟩,
   ⟨-373248,[4,3,2,4,2,0,1,4,3,1,0,2],0,by decide⟩,
   ⟨-279936,[2,1,3,4,2,0,1,4,3,1,0,2],0,by decide⟩,
   ⟨839808,[4,1,3,4,2,0,1,4,3,1,0,2],0,by decide⟩]

private theorem join80 : scan (tail 7) [0,1,4,3,1,0,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data80 (by decide)).trans (by decide)

private def data81 : List (Entry (tail 12)) :=
  [⟨-746496,[3,2,1,4,0,2,1,4,3,1,0,2],0,by decide⟩,
   ⟨1119744,[4,2,1,4,0,2,1,4,3,1,0,2],-28047626830891450368,by decide⟩,
   ⟨279936,[2,3,1,4,0,2,1,4,3,1,0,2],0,by decide⟩,
   ⟨-839808,[4,3,1,4,0,2,1,4,3,1,0,2],0,by decide⟩,
   ⟨93312,[2,1,3,4,0,2,1,4,3,1,0,2],0,by decide⟩,
   ⟨-279936,[4,1,3,4,0,2,1,4,3,1,0,2],0,by decide⟩,
   ⟨373248,[4,2,3,4,0,2,1,4,3,1,0,2],0,by decide⟩]

private theorem join81 : scan (tail 7) [2,1,4,3,1,0,2] = -31406161858129716200865792 :=
  (assemble ((tail 7).take 5) (tail 12) _ data81 (by decide)).trans (by decide)

private def data82 : List (Entry (tail 12)) :=
  [⟨373248,[3,2,1,4,1,0,2,4,3,1,0,2],0,by decide⟩,
   ⟨-559872,[4,2,1,4,1,0,2,4,3,1,0,2],0,by decide⟩,
   ⟨-186624,[2,3,1,4,1,0,2,4,3,1,0,2],0,by decide⟩,
   ⟨559872,[4,3,1,4,1,0,2,4,3,1,0,2],0,by decide⟩,
   ⟨-746496,[4,3,2,4,1,0,2,4,3,1,0,2],0,by decide⟩,
   ⟨559872,[4,2,3,4,1,0,2,4,3,1,0,2],0,by decide⟩]

private theorem join82 : scan (tail 7) [0,2,4,3,1,0,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data82 (by decide)).trans (by decide)

private def data83 : List (Entry (tail 12)) :=
  [⟨-373248,[3,1,2,4,0,1,2,4,3,1,0,2],0,by decide⟩,
   ⟨559872,[4,1,2,4,0,1,2,4,3,1,0,2],0,by decide⟩,
   ⟨-559872,[4,3,2,4,0,1,2,4,3,1,0,2],0,by decide⟩,
   ⟨186624,[2,1,3,4,0,1,2,4,3,1,0,2],0,by decide⟩,
   ⟨-559872,[4,1,3,4,0,1,2,4,3,1,0,2],0,by decide⟩,
   ⟨746496,[4,2,3,4,0,1,2,4,3,1,0,2],0,by decide⟩]

private theorem join83 : scan (tail 7) [1,2,4,3,1,0,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data83 (by decide)).trans (by decide)

private def data84 : List (Entry (tail 12)) :=
  [⟨-62208,[4,2,1,4,3,2,0,4,1,3,0,2],0,by decide⟩,
   ⟨62208,[2,1,3,4,3,2,0,4,1,3,0,2],0,by decide⟩,
   ⟨62208,[4,1,3,4,3,2,0,4,1,3,0,2],0,by decide⟩,
   ⟨-41472,[1,2,3,4,3,2,0,4,1,3,0,2],0,by decide⟩,
   ⟨-20736,[4,2,3,4,3,2,0,4,1,3,0,2],504857282956046106624,by decide⟩]

private theorem join84 : scan (tail 7) [2,0,4,1,3,0,2] = -10468720619376572066955264 :=
  (assemble ((tail 7).take 5) (tail 12) _ data84 (by decide)).trans (by decide)

private def data85 : List (Entry (tail 12)) :=
  [⟨-62208,[2,3,1,4,2,3,0,4,1,3,0,2],0,by decide⟩,
   ⟨-62208,[4,3,1,4,2,3,0,4,1,3,0,2],0,by decide⟩,
   ⟨62208,[4,1,2,4,2,3,0,4,1,3,0,2],1009714565912092213248,by decide⟩,
   ⟨41472,[1,3,2,4,2,3,0,4,1,3,0,2],0,by decide⟩,
   ⟨20736,[4,3,2,4,2,3,0,4,1,3,0,2],504857282956046106624,by decide⟩]

private theorem join85 : scan (tail 7) [3,0,4,1,3,0,2] = 73281044335636004468686848 :=
  (assemble ((tail 7).take 5) (tail 12) _ data85 (by decide)).trans (by decide)

private def data86 : List (Entry (tail 12)) :=
  [⟨62208,[4,2,1,4,3,0,2,4,1,3,0,2],0,by decide⟩,
   ⟨-248832,[4,1,2,4,3,0,2,4,1,3,0,2],0,by decide⟩,
   ⟨186624,[2,1,3,4,3,0,2,4,1,3,0,2],0,by decide⟩,
   ⟨186624,[4,1,3,4,3,0,2,4,1,3,0,2],0,by decide⟩,
   ⟨-124416,[1,2,3,4,3,0,2,4,1,3,0,2],0,by decide⟩,
   ⟨-62208,[4,2,3,4,3,0,2,4,1,3,0,2],0,by decide⟩]

private theorem join86 : scan (tail 7) [0,2,4,1,3,0,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data86 (by decide)).trans (by decide)

private def data87 : List (Entry (tail 12)) :=
  [⟨248832,[4,2,1,4,0,3,2,4,1,3,0,2],0,by decide⟩,
   ⟨-186624,[2,3,1,4,0,3,2,4,1,3,0,2],0,by decide⟩,
   ⟨-186624,[4,3,1,4,0,3,2,4,1,3,0,2],0,by decide⟩,
   ⟨-62208,[4,1,2,4,0,3,2,4,1,3,0,2],0,by decide⟩,
   ⟨124416,[1,3,2,4,0,3,2,4,1,3,0,2],0,by decide⟩,
   ⟨62208,[4,3,2,4,0,3,2,4,1,3,0,2],0,by decide⟩]

private theorem join87 : scan (tail 7) [3,2,4,1,3,0,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data87 (by decide)).trans (by decide)

private def data88 : List (Entry (tail 12)) :=
  [⟨31104,[2,3,1,4,2,0,3,4,1,3,0,2],0,by decide⟩,
   ⟨31104,[4,3,1,4,2,0,3,4,1,3,0,2],0,by decide⟩,
   ⟨-124416,[4,1,2,4,2,0,3,4,1,3,0,2],0,by decide⟩,
   ⟨-82944,[1,3,2,4,2,0,3,4,1,3,0,2],0,by decide⟩,
   ⟨-41472,[4,3,2,4,2,0,3,4,1,3,0,2],0,by decide⟩,
   ⟨93312,[2,1,3,4,2,0,3,4,1,3,0,2],0,by decide⟩,
   ⟨93312,[4,1,3,4,2,0,3,4,1,3,0,2],0,by decide⟩]

private theorem join88 : scan (tail 7) [0,3,4,1,3,0,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data88 (by decide)).trans (by decide)

private def data89 : List (Entry (tail 12)) :=
  [⟨124416,[4,2,1,4,0,2,3,4,1,3,0,2],0,by decide⟩,
   ⟨-93312,[2,3,1,4,0,2,3,4,1,3,0,2],0,by decide⟩,
   ⟨-93312,[4,3,1,4,0,2,3,4,1,3,0,2],0,by decide⟩,
   ⟨-31104,[2,1,3,4,0,2,3,4,1,3,0,2],0,by decide⟩,
   ⟨-31104,[4,1,3,4,0,2,3,4,1,3,0,2],0,by decide⟩,
   ⟨82944,[1,2,3,4,0,2,3,4,1,3,0,2],0,by decide⟩,
   ⟨41472,[4,2,3,4,0,2,3,4,1,3,0,2],-252428641478023053312,by decide⟩]

private theorem join89 : scan (tail 7) [2,3,4,1,3,0,2] = -10468720619376572066955264 :=
  (assemble ((tail 7).take 5) (tail 12) _ data89 (by decide)).trans (by decide)

private def data90 : List (Entry (tail 7)) :=
  [⟨7776,[1,0,4,3,1,0,2],-115155926813142292736507904,join78⟩,
   ⟨-7776,[2,0,4,3,1,0,2],94218485574389148602597376,join79⟩,
   ⟨-7776,[0,1,4,3,1,0,2],0,join80⟩,
   ⟨7776,[2,1,4,3,1,0,2],-31406161858129716200865792,join81⟩,
   ⟨7776,[0,2,4,3,1,0,2],0,join82⟩,
   ⟨-7776,[1,2,4,3,1,0,2],0,join83⟩,
   ⟨-2592,[2,0,4,1,3,0,2],-10468720619376572066955264,join84⟩,
   ⟨2592,[3,0,4,1,3,0,2],73281044335636004468686848,join85⟩,
   ⟨2592,[0,2,4,1,3,0,2],0,join86⟩,
   ⟨-2592,[3,2,4,1,3,0,2],0,join87⟩,
   ⟨-2592,[0,3,4,1,3,0,2],0,join88⟩,
   ⟨2592,[2,3,4,1,3,0,2],-10468720619376572066955264,join89⟩]

private theorem join90 : scan (tail 2) [0,2] = -1682365278416292637447978745856 :=
  (assemble ((tail 2).take 5) (tail 7) _ data90 (by decide)).trans (by decide)

private def data91 : List (Entry (tail 12)) :=
  [⟨82944,[2,3,0,4,2,1,0,4,3,0,1,2],0,by decide⟩,
   ⟨-165888,[4,3,0,4,2,1,0,4,3,0,1,2],0,by decide⟩,
   ⟨497664,[3,0,2,4,2,1,0,4,3,0,1,2],0,by decide⟩,
   ⟨-663552,[4,0,2,4,2,1,0,4,3,0,1,2],0,by decide⟩,
   ⟨-82944,[4,3,2,4,2,1,0,4,3,0,1,2],0,by decide⟩,
   ⟨-331776,[2,0,3,4,2,1,0,4,3,0,1,2],0,by decide⟩,
   ⟨663552,[4,0,3,4,2,1,0,4,3,0,1,2],0,by decide⟩]

private theorem join91 : scan (tail 7) [1,0,4,3,0,1,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data91 (by decide)).trans (by decide)

private def data92 : List (Entry (tail 12)) :=
  [⟨-497664,[3,2,0,4,1,2,0,4,3,0,1,2],0,by decide⟩,
   ⟨663552,[4,2,0,4,1,2,0,4,3,0,1,2],63107160369505763328,by decide⟩,
   ⟨331776,[2,3,0,4,1,2,0,4,3,0,1,2],0,by decide⟩,
   ⟨-663552,[4,3,0,4,1,2,0,4,3,0,1,2],0,by decide⟩,
   ⟨-82944,[2,0,3,4,1,2,0,4,3,0,1,2],0,by decide⟩,
   ⟨165888,[4,0,3,4,1,2,0,4,3,0,1,2],0,by decide⟩,
   ⟨82944,[4,2,3,4,1,2,0,4,3,0,1,2],0,by decide⟩]

private theorem join92 : scan (tail 7) [2,0,4,3,0,1,2] = 41874882477506288267821056 :=
  (assemble ((tail 7).take 5) (tail 12) _ data92 (by decide)).trans (by decide)

private def data93 : List (Entry (tail 12)) :=
  [⟨995328,[3,0,2,4,2,0,1,4,3,0,1,2],0,by decide⟩,
   ⟨-1327104,[4,0,2,4,2,0,1,4,3,0,1,2],-63107160369505763328,by decide⟩,
   ⟨-165888,[4,3,2,4,2,0,1,4,3,0,1,2],-63107160369505763328,by decide⟩,
   ⟨-497664,[2,0,3,4,2,0,1,4,3,0,1,2],0,by decide⟩,
   ⟨995328,[4,0,3,4,2,0,1,4,3,0,1,2],0,by decide⟩]

private theorem join93 : scan (tail 7) [0,1,4,3,0,1,2] = 94218485574389148602597376 :=
  (assemble ((tail 7).take 5) (tail 12) _ data93 (by decide)).trans (by decide)

private def data94 : List (Entry (tail 12)) :=
  [⟨-995328,[3,2,0,4,0,2,1,4,3,0,1,2],0,by decide⟩,
   ⟨1327104,[4,2,0,4,0,2,1,4,3,0,1,2],-63107160369505763328,by decide⟩,
   ⟨497664,[2,3,0,4,0,2,1,4,3,0,1,2],0,by decide⟩,
   ⟨-995328,[4,3,0,4,0,2,1,4,3,0,1,2],0,by decide⟩,
   ⟨165888,[4,2,3,4,0,2,1,4,3,0,1,2],0,by decide⟩]

private theorem join94 : scan (tail 7) [2,1,4,3,0,1,2] = -83749764955012576535642112 :=
  (assemble ((tail 7).take 5) (tail 12) _ data94 (by decide)).trans (by decide)

private def data95 : List (Entry (tail 12)) :=
  [⟨497664,[3,0,2,4,1,0,2,4,3,0,1,2],0,by decide⟩,
   ⟨-663552,[4,0,2,4,1,0,2,4,3,0,1,2],0,by decide⟩,
   ⟨-331776,[4,3,2,4,1,0,2,4,3,0,1,2],0,by decide⟩,
   ⟨-248832,[2,0,3,4,1,0,2,4,3,0,1,2],0,by decide⟩,
   ⟨497664,[4,0,3,4,1,0,2,4,3,0,1,2],0,by decide⟩,
   ⟨248832,[4,2,3,4,1,0,2,4,3,0,1,2],0,by decide⟩]

private theorem join95 : scan (tail 7) [0,2,4,3,0,1,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data95 (by decide)).trans (by decide)

private def data96 : List (Entry (tail 12)) :=
  [⟨-497664,[3,2,0,4,0,1,2,4,3,0,1,2],0,by decide⟩,
   ⟨663552,[4,2,0,4,0,1,2,4,3,0,1,2],0,by decide⟩,
   ⟨248832,[2,3,0,4,0,1,2,4,3,0,1,2],0,by decide⟩,
   ⟨-497664,[4,3,0,4,0,1,2,4,3,0,1,2],0,by decide⟩,
   ⟨-248832,[4,3,2,4,0,1,2,4,3,0,1,2],0,by decide⟩,
   ⟨331776,[4,2,3,4,0,1,2,4,3,0,1,2],0,by decide⟩]

private theorem join96 : scan (tail 7) [1,2,4,3,0,1,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data96 (by decide)).trans (by decide)

private def data97 : List (Entry (tail 12)) :=
  [⟨-41472,[4,2,0,4,3,2,1,4,0,3,1,2],0,by decide⟩,
   ⟨31104,[2,0,3,4,3,2,1,4,0,3,1,2],0,by decide⟩,
   ⟨31104,[4,0,3,4,3,2,1,4,0,3,1,2],0,by decide⟩,
   ⟨-15552,[0,2,3,4,3,2,1,4,0,3,1,2],0,by decide⟩,
   ⟨-5184,[4,2,3,4,3,2,1,4,0,3,1,2],-504857282956046106624,by decide⟩]

private theorem join97 : scan (tail 7) [2,1,4,0,3,1,2] = 2617180154844143016738816 :=
  (assemble ((tail 7).take 5) (tail 12) _ data97 (by decide)).trans (by decide)

private def data98 : List (Entry (tail 12)) :=
  [⟨-31104,[2,3,0,4,2,3,1,4,0,3,1,2],0,by decide⟩,
   ⟨-31104,[4,3,0,4,2,3,1,4,0,3,1,2],0,by decide⟩,
   ⟨41472,[4,0,2,4,2,3,1,4,0,3,1,2],252428641478023053312,by decide⟩,
   ⟨15552,[0,3,2,4,2,3,1,4,0,3,1,2],0,by decide⟩,
   ⟨5184,[4,3,2,4,2,3,1,4,0,3,1,2],-504857282956046106624,by decide⟩]

private theorem join98 : scan (tail 7) [3,1,4,0,3,1,2] = 7851540464532429050216448 :=
  (assemble ((tail 7).take 5) (tail 12) _ data98 (by decide)).trans (by decide)

private def data99 : List (Entry (tail 12)) :=
  [⟨-20736,[4,2,0,4,3,1,2,4,0,3,1,2],0,by decide⟩,
   ⟨-62208,[4,0,2,4,3,1,2,4,0,3,1,2],0,by decide⟩,
   ⟨62208,[2,0,3,4,3,1,2,4,0,3,1,2],0,by decide⟩,
   ⟨62208,[4,0,3,4,3,1,2,4,0,3,1,2],0,by decide⟩,
   ⟨-31104,[0,2,3,4,3,1,2,4,0,3,1,2],0,by decide⟩,
   ⟨-10368,[4,2,3,4,3,1,2,4,0,3,1,2],0,by decide⟩]

private theorem join99 : scan (tail 7) [1,2,4,0,3,1,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data99 (by decide)).trans (by decide)

private def data100 : List (Entry (tail 12)) :=
  [⟨62208,[4,2,0,4,1,3,2,4,0,3,1,2],0,by decide⟩,
   ⟨-62208,[2,3,0,4,1,3,2,4,0,3,1,2],0,by decide⟩,
   ⟨-62208,[4,3,0,4,1,3,2,4,0,3,1,2],0,by decide⟩,
   ⟨20736,[4,0,2,4,1,3,2,4,0,3,1,2],0,by decide⟩,
   ⟨31104,[0,3,2,4,1,3,2,4,0,3,1,2],0,by decide⟩,
   ⟨10368,[4,3,2,4,1,3,2,4,0,3,1,2],0,by decide⟩]

private theorem join100 : scan (tail 7) [3,2,4,0,3,1,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data100 (by decide)).trans (by decide)

private def data101 : List (Entry (tail 12)) :=
  [⟨-10368,[2,3,0,4,2,1,3,4,0,3,1,2],0,by decide⟩,
   ⟨-10368,[4,3,0,4,2,1,3,4,0,3,1,2],0,by decide⟩,
   ⟨-41472,[4,0,2,4,2,1,3,4,0,3,1,2],0,by decide⟩,
   ⟨-15552,[0,3,2,4,2,1,3,4,0,3,1,2],0,by decide⟩,
   ⟨-5184,[4,3,2,4,2,1,3,4,0,3,1,2],0,by decide⟩,
   ⟨41472,[2,0,3,4,2,1,3,4,0,3,1,2],0,by decide⟩,
   ⟨41472,[4,0,3,4,2,1,3,4,0,3,1,2],0,by decide⟩]

private theorem join101 : scan (tail 7) [1,3,4,0,3,1,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data101 (by decide)).trans (by decide)

private def data102 : List (Entry (tail 12)) :=
  [⟨41472,[4,2,0,4,1,2,3,4,0,3,1,2],0,by decide⟩,
   ⟨-41472,[2,3,0,4,1,2,3,4,0,3,1,2],0,by decide⟩,
   ⟨-41472,[4,3,0,4,1,2,3,4,0,3,1,2],0,by decide⟩,
   ⟨10368,[2,0,3,4,1,2,3,4,0,3,1,2],0,by decide⟩,
   ⟨10368,[4,0,3,4,1,2,3,4,0,3,1,2],0,by decide⟩,
   ⟨15552,[0,2,3,4,1,2,3,4,0,3,1,2],0,by decide⟩,
   ⟨5184,[4,2,3,4,1,2,3,4,0,3,1,2],-1009714565912092213248,by decide⟩]

private theorem join102 : scan (tail 7) [2,3,4,0,3,1,2] = -5234360309688286033477632 :=
  (assemble ((tail 7).take 5) (tail 12) _ data102 (by decide)).trans (by decide)

private def data103 : List (Entry (tail 7)) :=
  [⟨5184,[1,0,4,3,0,1,2],0,join91⟩,
   ⟨-5184,[2,0,4,3,0,1,2],41874882477506288267821056,join92⟩,
   ⟨-5184,[0,1,4,3,0,1,2],94218485574389148602597376,join93⟩,
   ⟨5184,[2,1,4,3,0,1,2],-83749764955012576535642112,join94⟩,
   ⟨5184,[0,2,4,3,0,1,2],0,join95⟩,
   ⟨-5184,[1,2,4,3,0,1,2],0,join96⟩,
   ⟨-5184,[2,1,4,0,3,1,2],2617180154844143016738816,join97⟩,
   ⟨5184,[3,1,4,0,3,1,2],7851540464532429050216448,join98⟩,
   ⟨5184,[1,2,4,0,3,1,2],0,join99⟩,
   ⟨-5184,[3,2,4,0,3,1,2],0,join100⟩,
   ⟨-5184,[1,3,4,0,3,1,2],0,join101⟩,
   ⟨5184,[2,3,4,0,3,1,2],-5234360309688286033477632,join102⟩]

private theorem join103 : scan (tail 2) [1,2] = -1139666801507811141497017860096 :=
  (assemble ((tail 2).take 5) (tail 7) _ data103 (by decide)).trans (by decide)

private def data104 : List (Entry (tail 12)) :=
  [⟨995328,[2,1,0,4,3,2,0,4,1,0,3,2],0,by decide⟩,
   ⟨-1990656,[4,1,0,4,3,2,0,4,1,0,3,2],0,by decide⟩,
   ⟨-165888,[1,2,0,4,3,2,0,4,1,0,3,2],0,by decide⟩,
   ⟨663552,[4,2,0,4,3,2,0,4,1,0,3,2],63107160369505763328,by decide⟩,
   ⟨-746496,[2,0,1,4,3,2,0,4,1,0,3,2],0,by decide⟩,
   ⟨1492992,[4,0,1,4,3,2,0,4,1,0,3,2],0,by decide⟩,
   ⟨-248832,[4,2,1,4,3,2,0,4,1,0,3,2],0,by decide⟩]

private theorem join104 : scan (tail 7) [2,0,4,1,0,3,2] = 41874882477506288267821056 :=
  (assemble ((tail 7).take 5) (tail 12) _ data104 (by decide)).trans (by decide)

private def data105 : List (Entry (tail 12)) :=
  [⟨746496,[2,1,0,4,2,3,0,4,1,0,3,2],0,by decide⟩,
   ⟨-1492992,[4,1,0,4,2,3,0,4,1,0,3,2],0,by decide⟩,
   ⟨-995328,[2,0,1,4,2,3,0,4,1,0,3,2],0,by decide⟩,
   ⟨1990656,[4,0,1,4,2,3,0,4,1,0,3,2],0,by decide⟩,
   ⟨165888,[1,0,2,4,2,3,0,4,1,0,3,2],0,by decide⟩,
   ⟨-663552,[4,0,2,4,2,3,0,4,1,0,3,2],0,by decide⟩,
   ⟨248832,[4,1,2,4,2,3,0,4,1,0,3,2],0,by decide⟩]

private theorem join105 : scan (tail 7) [3,0,4,1,0,3,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data105 (by decide)).trans (by decide)

private def data106 : List (Entry (tail 12)) :=
  [⟨746496,[2,0,1,4,3,0,2,4,1,0,3,2],0,by decide⟩,
   ⟨-1492992,[4,0,1,4,3,0,2,4,1,0,3,2],0,by decide⟩,
   ⟨248832,[4,2,1,4,3,0,2,4,1,0,3,2],0,by decide⟩,
   ⟨-497664,[1,0,2,4,3,0,2,4,1,0,3,2],0,by decide⟩,
   ⟨1990656,[4,0,2,4,3,0,2,4,1,0,3,2],0,by decide⟩,
   ⟨-995328,[4,1,2,4,3,0,2,4,1,0,3,2],0,by decide⟩]

private theorem join106 : scan (tail 7) [0,2,4,1,0,3,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data106 (by decide)).trans (by decide)

private def data107 : List (Entry (tail 12)) :=
  [⟨-746496,[2,1,0,4,0,3,2,4,1,0,3,2],0,by decide⟩,
   ⟨1492992,[4,1,0,4,0,3,2,4,1,0,3,2],0,by decide⟩,
   ⟨497664,[1,2,0,4,0,3,2,4,1,0,3,2],0,by decide⟩,
   ⟨-1990656,[4,2,0,4,0,3,2,4,1,0,3,2],0,by decide⟩,
   ⟨995328,[4,2,1,4,0,3,2,4,1,0,3,2],0,by decide⟩,
   ⟨-248832,[4,1,2,4,0,3,2,4,1,0,3,2],0,by decide⟩]

private theorem join107 : scan (tail 7) [3,2,4,1,0,3,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data107 (by decide)).trans (by decide)

private def data108 : List (Entry (tail 12)) :=
  [⟨497664,[2,0,1,4,2,0,3,4,1,0,3,2],0,by decide⟩,
   ⟨-995328,[4,0,1,4,2,0,3,4,1,0,3,2],0,by decide⟩,
   ⟨-331776,[1,0,2,4,2,0,3,4,1,0,3,2],0,by decide⟩,
   ⟨1327104,[4,0,2,4,2,0,3,4,1,0,3,2],63107160369505763328,by decide⟩,
   ⟨-497664,[4,1,2,4,2,0,3,4,1,0,3,2],-63107160369505763328,by decide⟩]

private theorem join108 : scan (tail 7) [0,3,4,1,0,3,2] = 115155926813142292736507904 :=
  (assemble ((tail 7).take 5) (tail 12) _ data108 (by decide)).trans (by decide)

private def data109 : List (Entry (tail 12)) :=
  [⟨-497664,[2,1,0,4,0,2,3,4,1,0,3,2],0,by decide⟩,
   ⟨995328,[4,1,0,4,0,2,3,4,1,0,3,2],0,by decide⟩,
   ⟨331776,[1,2,0,4,0,2,3,4,1,0,3,2],0,by decide⟩,
   ⟨-1327104,[4,2,0,4,0,2,3,4,1,0,3,2],63107160369505763328,by decide⟩,
   ⟨497664,[4,2,1,4,0,2,3,4,1,0,3,2],0,by decide⟩]

private theorem join109 : scan (tail 7) [2,3,4,1,0,3,2] = -83749764955012576535642112 :=
  (assemble ((tail 7).take 5) (tail 12) _ data109 (by decide)).trans (by decide)

private def data110 : List (Entry (tail 12)) :=
  [⟨373248,[2,1,0,4,3,2,1,4,0,1,3,2],0,by decide⟩,
   ⟨-1119744,[4,1,0,4,3,2,1,4,0,1,3,2],0,by decide⟩,
   ⟨373248,[4,2,0,4,3,2,1,4,0,1,3,2],0,by decide⟩,
   ⟨-279936,[2,0,1,4,3,2,1,4,0,1,3,2],0,by decide⟩,
   ⟨839808,[4,0,1,4,3,2,1,4,0,1,3,2],0,by decide⟩,
   ⟨-46656,[0,2,1,4,3,2,1,4,0,1,3,2],0,by decide⟩,
   ⟨-139968,[4,2,1,4,3,2,1,4,0,1,3,2],-112190507323565801472,by decide⟩]

private theorem join110 : scan (tail 7) [2,1,4,0,1,3,2] = 15703080929064858100432896 :=
  (assemble ((tail 7).take 5) (tail 12) _ data110 (by decide)).trans (by decide)

private def data111 : List (Entry (tail 12)) :=
  [⟨279936,[2,1,0,4,2,3,1,4,0,1,3,2],0,by decide⟩,
   ⟨-839808,[4,1,0,4,2,3,1,4,0,1,3,2],0,by decide⟩,
   ⟨-373248,[2,0,1,4,2,3,1,4,0,1,3,2],0,by decide⟩,
   ⟨1119744,[4,0,1,4,2,3,1,4,0,1,3,2],0,by decide⟩,
   ⟨-373248,[4,0,2,4,2,3,1,4,0,1,3,2],0,by decide⟩,
   ⟨46656,[0,1,2,4,2,3,1,4,0,1,3,2],0,by decide⟩,
   ⟨139968,[4,1,2,4,2,3,1,4,0,1,3,2],0,by decide⟩]

private theorem join111 : scan (tail 7) [3,1,4,0,1,3,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data111 (by decide)).trans (by decide)

private def data112 : List (Entry (tail 12)) :=
  [⟨186624,[2,1,0,4,3,1,2,4,0,1,3,2],0,by decide⟩,
   ⟨-559872,[4,1,0,4,3,1,2,4,0,1,3,2],0,by decide⟩,
   ⟨186624,[4,2,0,4,3,1,2,4,0,1,3,2],0,by decide⟩,
   ⟨559872,[4,0,2,4,3,1,2,4,0,1,3,2],0,by decide⟩,
   ⟨-93312,[0,1,2,4,3,1,2,4,0,1,3,2],0,by decide⟩,
   ⟨-279936,[4,1,2,4,3,1,2,4,0,1,3,2],0,by decide⟩]

private theorem join112 : scan (tail 7) [1,2,4,0,1,3,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data112 (by decide)).trans (by decide)

private def data113 : List (Entry (tail 12)) :=
  [⟨-559872,[4,2,0,4,1,3,2,4,0,1,3,2],0,by decide⟩,
   ⟨-186624,[2,0,1,4,1,3,2,4,0,1,3,2],0,by decide⟩,
   ⟨559872,[4,0,1,4,1,3,2,4,0,1,3,2],0,by decide⟩,
   ⟨93312,[0,2,1,4,1,3,2,4,0,1,3,2],0,by decide⟩,
   ⟨279936,[4,2,1,4,1,3,2,4,0,1,3,2],0,by decide⟩,
   ⟨-186624,[4,0,2,4,1,3,2,4,0,1,3,2],0,by decide⟩]

private theorem join113 : scan (tail 7) [3,2,4,0,1,3,2] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data113 (by decide)).trans (by decide)

private def data114 : List (Entry (tail 12)) :=
  [⟨93312,[2,1,0,4,2,1,3,4,0,1,3,2],0,by decide⟩,
   ⟨-279936,[4,1,0,4,2,1,3,4,0,1,3,2],0,by decide⟩,
   ⟨373248,[4,0,2,4,2,1,3,4,0,1,3,2],28047626830891450368,by decide⟩,
   ⟨-46656,[0,1,2,4,2,1,3,4,0,1,3,2],0,by decide⟩,
   ⟨-139968,[4,1,2,4,2,1,3,4,0,1,3,2],-168285760985348702208,by decide⟩]

private theorem join114 : scan (tail 7) [1,3,4,0,1,3,2] = 34023342012973859217604608 :=
  (assemble ((tail 7).take 5) (tail 12) _ data114 (by decide)).trans (by decide)

private def data115 : List (Entry (tail 12)) :=
  [⟨-373248,[4,2,0,4,1,2,3,4,0,1,3,2],0,by decide⟩,
   ⟨-93312,[2,0,1,4,1,2,3,4,0,1,3,2],0,by decide⟩,
   ⟨279936,[4,0,1,4,1,2,3,4,0,1,3,2],0,by decide⟩,
   ⟨46656,[0,2,1,4,1,2,3,4,0,1,3,2],0,by decide⟩,
   ⟨139968,[4,2,1,4,1,2,3,4,0,1,3,2],-168285760985348702208,by decide⟩]

private theorem join115 : scan (tail 7) [2,3,4,0,1,3,2] = -23554621393597287150649344 :=
  (assemble ((tail 7).take 5) (tail 12) _ data115 (by decide)).trans (by decide)

private def data116 : List (Entry (tail 7)) :=
  [⟨5184,[2,0,4,1,0,3,2],41874882477506288267821056,join104⟩,
   ⟨-5184,[3,0,4,1,0,3,2],0,join105⟩,
   ⟨-5184,[0,2,4,1,0,3,2],0,join106⟩,
   ⟨5184,[3,2,4,1,0,3,2],0,join107⟩,
   ⟨5184,[0,3,4,1,0,3,2],115155926813142292736507904,join108⟩,
   ⟨-5184,[2,3,4,1,0,3,2],-83749764955012576535642112,join109⟩,
   ⟨-15552,[2,1,4,0,1,3,2],15703080929064858100432896,join110⟩,
   ⟨15552,[3,1,4,0,1,3,2],0,join111⟩,
   ⟨15552,[1,2,4,0,1,3,2],0,join112⟩,
   ⟨-15552,[3,2,4,0,1,3,2],0,join113⟩,
   ⟨-15552,[1,3,4,0,1,3,2],34023342012973859217604608,join114⟩,
   ⟨15552,[2,3,4,0,1,3,2],-23554621393597287150649344,join115⟩]

private theorem join116 : scan (tail 2) [3,2] = 108539695381696299190192177152 :=
  (assemble ((tail 2).take 5) (tail 7) _ data116 (by decide)).trans (by decide)

private def data117 : List (Entry (tail 12)) :=
  [⟨746496,[3,1,2,4,3,1,0,4,2,1,0,3],0,by decide⟩,
   ⟨-1119744,[4,1,2,4,3,1,0,4,2,1,0,3],0,by decide⟩,
   ⟨-373248,[2,1,3,4,3,1,0,4,2,1,0,3],0,by decide⟩,
   ⟨1119744,[4,1,3,4,3,1,0,4,2,1,0,3],-42071440246337175552,by decide⟩,
   ⟨-373248,[4,2,3,4,3,1,0,4,2,1,0,3],126214320739011526656,by decide⟩]

private theorem join117 : scan (tail 7) [1,0,4,2,1,0,3] = -94218485574389148602597376 :=
  (assemble ((tail 7).take 5) (tail 12) _ data117 (by decide)).trans (by decide)

private def data118 : List (Entry (tail 12)) :=
  [⟨-746496,[3,2,1,4,1,3,0,4,2,1,0,3],0,by decide⟩,
   ⟨1119744,[4,2,1,4,1,3,0,4,2,1,0,3],0,by decide⟩,
   ⟨373248,[2,3,1,4,1,3,0,4,2,1,0,3],0,by decide⟩,
   ⟨-1119744,[4,3,1,4,1,3,0,4,2,1,0,3],-42071440246337175552,by decide⟩,
   ⟨373248,[4,3,2,4,1,3,0,4,2,1,0,3],0,by decide⟩]

private theorem join118 : scan (tail 7) [3,0,4,2,1,0,3] = 47109242787194574301298688 :=
  (assemble ((tail 7).take 5) (tail 12) _ data118 (by decide)).trans (by decide)

private def data119 : List (Entry (tail 12)) :=
  [⟨-373248,[3,2,1,4,3,0,1,4,2,1,0,3],0,by decide⟩,
   ⟨559872,[4,2,1,4,3,0,1,4,2,1,0,3],0,by decide⟩,
   ⟨1492992,[3,1,2,4,3,0,1,4,2,1,0,3],0,by decide⟩,
   ⟨-2239488,[4,1,2,4,3,0,1,4,2,1,0,3],0,by decide⟩,
   ⟨-559872,[2,1,3,4,3,0,1,4,2,1,0,3],0,by decide⟩,
   ⟨1679616,[4,1,3,4,3,0,1,4,2,1,0,3],0,by decide⟩,
   ⟨-559872,[4,2,3,4,3,0,1,4,2,1,0,3],0,by decide⟩]

private theorem join119 : scan (tail 7) [0,1,4,2,1,0,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data119 (by decide)).trans (by decide)

private def data120 : List (Entry (tail 12)) :=
  [⟨-1492992,[3,2,1,4,0,3,1,4,2,1,0,3],0,by decide⟩,
   ⟨2239488,[4,2,1,4,0,3,1,4,2,1,0,3],0,by decide⟩,
   ⟨559872,[2,3,1,4,0,3,1,4,2,1,0,3],0,by decide⟩,
   ⟨-1679616,[4,3,1,4,0,3,1,4,2,1,0,3],-14023813415445725184,by decide⟩,
   ⟨373248,[3,1,2,4,0,3,1,4,2,1,0,3],0,by decide⟩,
   ⟨-559872,[4,1,2,4,0,3,1,4,2,1,0,3],0,by decide⟩,
   ⟨559872,[4,3,2,4,0,3,1,4,2,1,0,3],0,by decide⟩]

private theorem join120 : scan (tail 7) [3,1,4,2,1,0,3] = 23554621393597287150649344 :=
  (assemble ((tail 7).take 5) (tail 12) _ data120 (by decide)).trans (by decide)

private def data121 : List (Entry (tail 12)) :=
  [⟨373248,[3,2,1,4,1,0,3,4,2,1,0,3],0,by decide⟩,
   ⟨-559872,[4,2,1,4,1,0,3,4,2,1,0,3],0,by decide⟩,
   ⟨-186624,[2,3,1,4,1,0,3,4,2,1,0,3],0,by decide⟩,
   ⟨559872,[4,3,1,4,1,0,3,4,2,1,0,3],0,by decide⟩,
   ⟨-746496,[4,3,2,4,1,0,3,4,2,1,0,3],0,by decide⟩,
   ⟨559872,[4,2,3,4,1,0,3,4,2,1,0,3],0,by decide⟩]

private theorem join121 : scan (tail 7) [0,3,4,2,1,0,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data121 (by decide)).trans (by decide)

private def data122 : List (Entry (tail 12)) :=
  [⟨-373248,[3,1,2,4,0,1,3,4,2,1,0,3],0,by decide⟩,
   ⟨559872,[4,1,2,4,0,1,3,4,2,1,0,3],0,by decide⟩,
   ⟨-559872,[4,3,2,4,0,1,3,4,2,1,0,3],0,by decide⟩,
   ⟨186624,[2,1,3,4,0,1,3,4,2,1,0,3],0,by decide⟩,
   ⟨-559872,[4,1,3,4,0,1,3,4,2,1,0,3],0,by decide⟩,
   ⟨746496,[4,2,3,4,0,1,3,4,2,1,0,3],0,by decide⟩]

private theorem join122 : scan (tail 7) [1,3,4,2,1,0,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data122 (by decide)).trans (by decide)

private def data123 : List (Entry (tail 12)) :=
  [⟨124416,[3,2,1,4,3,2,0,4,1,2,0,3],0,by decide⟩,
   ⟨-248832,[4,2,1,4,3,2,0,4,1,2,0,3],0,by decide⟩,
   ⟨248832,[4,1,3,4,3,2,0,4,1,2,0,3],-189321481108517289984,by decide⟩,
   ⟨-41472,[1,2,3,4,3,2,0,4,1,2,0,3],0,by decide⟩,
   ⟨-82944,[4,2,3,4,3,2,0,4,1,2,0,3],126214320739011526656,by decide⟩]

private theorem join123 : scan (tail 7) [2,0,4,1,2,0,3] = -57577963406571146368253952 :=
  (assemble ((tail 7).take 5) (tail 12) _ data123 (by decide)).trans (by decide)

private def data124 : List (Entry (tail 12)) :=
  [⟨-248832,[4,3,1,4,2,3,0,4,1,2,0,3],0,by decide⟩,
   ⟨-124416,[3,1,2,4,2,3,0,4,1,2,0,3],0,by decide⟩,
   ⟨248832,[4,1,2,4,2,3,0,4,1,2,0,3],0,by decide⟩,
   ⟨41472,[1,3,2,4,2,3,0,4,1,2,0,3],0,by decide⟩,
   ⟨82944,[4,3,2,4,2,3,0,4,1,2,0,3],126214320739011526656,by decide⟩]

private theorem join124 : scan (tail 7) [3,0,4,1,2,0,3] = 10468720619376572066955264 :=
  (assemble ((tail 7).take 5) (tail 12) _ data124 (by decide)).trans (by decide)

private def data125 : List (Entry (tail 12)) :=
  [⟨-124416,[3,2,1,4,3,0,2,4,1,2,0,3],0,by decide⟩,
   ⟨248832,[4,2,1,4,3,0,2,4,1,2,0,3],0,by decide⟩,
   ⟨497664,[3,1,2,4,3,0,2,4,1,2,0,3],0,by decide⟩,
   ⟨-995328,[4,1,2,4,3,0,2,4,1,2,0,3],0,by decide⟩,
   ⟨746496,[4,1,3,4,3,0,2,4,1,2,0,3],0,by decide⟩,
   ⟨-124416,[1,2,3,4,3,0,2,4,1,2,0,3],0,by decide⟩,
   ⟨-248832,[4,2,3,4,3,0,2,4,1,2,0,3],0,by decide⟩]

private theorem join125 : scan (tail 7) [0,2,4,1,2,0,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data125 (by decide)).trans (by decide)

private def data126 : List (Entry (tail 12)) :=
  [⟨-497664,[3,2,1,4,0,3,2,4,1,2,0,3],0,by decide⟩,
   ⟨995328,[4,2,1,4,0,3,2,4,1,2,0,3],0,by decide⟩,
   ⟨-746496,[4,3,1,4,0,3,2,4,1,2,0,3],0,by decide⟩,
   ⟨124416,[3,1,2,4,0,3,2,4,1,2,0,3],0,by decide⟩,
   ⟨-248832,[4,1,2,4,0,3,2,4,1,2,0,3],0,by decide⟩,
   ⟨124416,[1,3,2,4,0,3,2,4,1,2,0,3],0,by decide⟩,
   ⟨248832,[4,3,2,4,0,3,2,4,1,2,0,3],84142880492674351104,by decide⟩]

private theorem join126 : scan (tail 7) [3,2,4,1,2,0,3] = 20937441238753144133910528 :=
  (assemble ((tail 7).take 5) (tail 12) _ data126 (by decide)).trans (by decide)

private def data127 : List (Entry (tail 12)) :=
  [⟨124416,[4,3,1,4,2,0,3,4,1,2,0,3],0,by decide⟩,
   ⟨248832,[3,1,2,4,2,0,3,4,1,2,0,3],0,by decide⟩,
   ⟨-497664,[4,1,2,4,2,0,3,4,1,2,0,3],0,by decide⟩,
   ⟨-82944,[1,3,2,4,2,0,3,4,1,2,0,3],0,by decide⟩,
   ⟨-165888,[4,3,2,4,2,0,3,4,1,2,0,3],0,by decide⟩,
   ⟨373248,[4,1,3,4,2,0,3,4,1,2,0,3],0,by decide⟩]

private theorem join127 : scan (tail 7) [0,3,4,1,2,0,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data127 (by decide)).trans (by decide)

private def data128 : List (Entry (tail 12)) :=
  [⟨-248832,[3,2,1,4,0,2,3,4,1,2,0,3],0,by decide⟩,
   ⟨497664,[4,2,1,4,0,2,3,4,1,2,0,3],0,by decide⟩,
   ⟨-373248,[4,3,1,4,0,2,3,4,1,2,0,3],0,by decide⟩,
   ⟨-124416,[4,1,3,4,0,2,3,4,1,2,0,3],0,by decide⟩,
   ⟨82944,[1,2,3,4,0,2,3,4,1,2,0,3],0,by decide⟩,
   ⟨165888,[4,2,3,4,0,2,3,4,1,2,0,3],0,by decide⟩]

private theorem join128 : scan (tail 7) [2,3,4,1,2,0,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data128 (by decide)).trans (by decide)

private def data129 : List (Entry (tail 7)) :=
  [⟨5184,[1,0,4,2,1,0,3],-94218485574389148602597376,join117⟩,
   ⟨-5184,[3,0,4,2,1,0,3],47109242787194574301298688,join118⟩,
   ⟨-5184,[0,1,4,2,1,0,3],0,join119⟩,
   ⟨5184,[3,1,4,2,1,0,3],23554621393597287150649344,join120⟩,
   ⟨5184,[0,3,4,2,1,0,3],0,join121⟩,
   ⟨-5184,[1,3,4,2,1,0,3],0,join122⟩,
   ⟨-5184,[2,0,4,1,2,0,3],-57577963406571146368253952,join123⟩,
   ⟨5184,[3,0,4,1,2,0,3],10468720619376572066955264,join124⟩,
   ⟨5184,[0,2,4,1,2,0,3],0,join125⟩,
   ⟨-5184,[3,2,4,1,2,0,3],20937441238753144133910528,join126⟩,
   ⟨-5184,[0,3,4,1,2,0,3],0,join127⟩,
   ⟨5184,[2,3,4,1,2,0,3],0,join128⟩]

private theorem join129 : scan (tail 2) [0,3] = -366321471913225009766898597888 :=
  (assemble ((tail 2).take 5) (tail 7) _ data129 (by decide)).trans (by decide)

private def data130 : List (Entry (tail 12)) :=
  [⟨248832,[3,2,0,4,3,1,0,4,2,0,1,3],0,by decide⟩,
   ⟨-331776,[4,2,0,4,3,1,0,4,2,0,1,3],0,by decide⟩,
   ⟨746496,[3,0,2,4,3,1,0,4,2,0,1,3],0,by decide⟩,
   ⟨-995328,[4,0,2,4,3,1,0,4,2,0,1,3],0,by decide⟩,
   ⟨-497664,[2,0,3,4,3,1,0,4,2,0,1,3],0,by decide⟩,
   ⟨995328,[4,0,3,4,3,1,0,4,2,0,1,3],0,by decide⟩,
   ⟨-165888,[4,2,3,4,3,1,0,4,2,0,1,3],0,by decide⟩]

private theorem join130 : scan (tail 7) [1,0,4,2,0,1,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data130 (by decide)).trans (by decide)

private def data131 : List (Entry (tail 12)) :=
  [⟨-746496,[3,2,0,4,1,3,0,4,2,0,1,3],0,by decide⟩,
   ⟨995328,[4,2,0,4,1,3,0,4,2,0,1,3],0,by decide⟩,
   ⟨497664,[2,3,0,4,1,3,0,4,2,0,1,3],0,by decide⟩,
   ⟨-995328,[4,3,0,4,1,3,0,4,2,0,1,3],31553580184752881664,by decide⟩,
   ⟨-248832,[3,0,2,4,1,3,0,4,2,0,1,3],0,by decide⟩,
   ⟨331776,[4,0,2,4,1,3,0,4,2,0,1,3],0,by decide⟩,
   ⟨165888,[4,3,2,4,1,3,0,4,2,0,1,3],0,by decide⟩]

private theorem join131 : scan (tail 7) [3,0,4,2,0,1,3] = -31406161858129716200865792 :=
  (assemble ((tail 7).take 5) (tail 12) _ data131 (by decide)).trans (by decide)

private def data132 : List (Entry (tail 12)) :=
  [⟨1492992,[3,0,2,4,3,0,1,4,2,0,1,3],0,by decide⟩,
   ⟨-1990656,[4,0,2,4,3,0,1,4,2,0,1,3],0,by decide⟩,
   ⟨-746496,[2,0,3,4,3,0,1,4,2,0,1,3],0,by decide⟩,
   ⟨1492992,[4,0,3,4,3,0,1,4,2,0,1,3],21035720123168587776,by decide⟩,
   ⟨-248832,[4,2,3,4,3,0,1,4,2,0,1,3],-126214320739011526656,by decide⟩]

private theorem join132 : scan (tail 7) [0,1,4,2,0,1,3] = 62812323716259432401731584 :=
  (assemble ((tail 7).take 5) (tail 12) _ data132 (by decide)).trans (by decide)

private def data133 : List (Entry (tail 12)) :=
  [⟨-1492992,[3,2,0,4,0,3,1,4,2,0,1,3],0,by decide⟩,
   ⟨1990656,[4,2,0,4,0,3,1,4,2,0,1,3],0,by decide⟩,
   ⟨746496,[2,3,0,4,0,3,1,4,2,0,1,3],0,by decide⟩,
   ⟨-1492992,[4,3,0,4,0,3,1,4,2,0,1,3],21035720123168587776,by decide⟩,
   ⟨248832,[4,3,2,4,0,3,1,4,2,0,1,3],0,by decide⟩]

private theorem join133 : scan (tail 7) [3,1,4,2,0,1,3] = -31406161858129716200865792 :=
  (assemble ((tail 7).take 5) (tail 12) _ data133 (by decide)).trans (by decide)

private def data134 : List (Entry (tail 12)) :=
  [⟨497664,[3,0,2,4,1,0,3,4,2,0,1,3],0,by decide⟩,
   ⟨-663552,[4,0,2,4,1,0,3,4,2,0,1,3],0,by decide⟩,
   ⟨-331776,[4,3,2,4,1,0,3,4,2,0,1,3],0,by decide⟩,
   ⟨-248832,[2,0,3,4,1,0,3,4,2,0,1,3],0,by decide⟩,
   ⟨497664,[4,0,3,4,1,0,3,4,2,0,1,3],0,by decide⟩,
   ⟨248832,[4,2,3,4,1,0,3,4,2,0,1,3],0,by decide⟩]

private theorem join134 : scan (tail 7) [0,3,4,2,0,1,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data134 (by decide)).trans (by decide)

private def data135 : List (Entry (tail 12)) :=
  [⟨-497664,[3,2,0,4,0,1,3,4,2,0,1,3],0,by decide⟩,
   ⟨663552,[4,2,0,4,0,1,3,4,2,0,1,3],0,by decide⟩,
   ⟨248832,[2,3,0,4,0,1,3,4,2,0,1,3],0,by decide⟩,
   ⟨-497664,[4,3,0,4,0,1,3,4,2,0,1,3],0,by decide⟩,
   ⟨-248832,[4,3,2,4,0,1,3,4,2,0,1,3],0,by decide⟩,
   ⟨331776,[4,2,3,4,0,1,3,4,2,0,1,3],0,by decide⟩]

private theorem join135 : scan (tail 7) [1,3,4,2,0,1,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data135 (by decide)).trans (by decide)

private def data136 : List (Entry (tail 12)) :=
  [⟨82944,[3,2,0,4,3,2,1,4,0,2,1,3],0,by decide⟩,
   ⟨-165888,[4,2,0,4,3,2,1,4,0,2,1,3],0,by decide⟩,
   ⟨124416,[4,0,3,4,3,2,1,4,0,2,1,3],-84142880492674351104,by decide⟩,
   ⟨-20736,[0,2,3,4,3,2,1,4,0,2,1,3],0,by decide⟩,
   ⟨-20736,[4,2,3,4,3,2,1,4,0,2,1,3],-126214320739011526656,by decide⟩]

private theorem join136 : scan (tail 7) [2,1,4,0,2,1,3] = -7851540464532429050216448 :=
  (assemble ((tail 7).take 5) (tail 12) _ data136 (by decide)).trans (by decide)

private def data137 : List (Entry (tail 12)) :=
  [⟨-124416,[4,3,0,4,2,3,1,4,0,2,1,3],0,by decide⟩,
   ⟨-82944,[3,0,2,4,2,3,1,4,0,2,1,3],0,by decide⟩,
   ⟨165888,[4,0,2,4,2,3,1,4,0,2,1,3],0,by decide⟩,
   ⟨20736,[0,3,2,4,2,3,1,4,0,2,1,3],0,by decide⟩,
   ⟨20736,[4,3,2,4,2,3,1,4,0,2,1,3],-126214320739011526656,by decide⟩]

private theorem join137 : scan (tail 7) [3,1,4,0,2,1,3] = -2617180154844143016738816 :=
  (assemble ((tail 7).take 5) (tail 12) _ data137 (by decide)).trans (by decide)

private def data138 : List (Entry (tail 12)) :=
  [⟨41472,[3,2,0,4,3,1,2,4,0,2,1,3],0,by decide⟩,
   ⟨-82944,[4,2,0,4,3,1,2,4,0,2,1,3],0,by decide⟩,
   ⟨124416,[3,0,2,4,3,1,2,4,0,2,1,3],0,by decide⟩,
   ⟨-248832,[4,0,2,4,3,1,2,4,0,2,1,3],0,by decide⟩,
   ⟨248832,[4,0,3,4,3,1,2,4,0,2,1,3],0,by decide⟩,
   ⟨-41472,[0,2,3,4,3,1,2,4,0,2,1,3],0,by decide⟩,
   ⟨-41472,[4,2,3,4,3,1,2,4,0,2,1,3],0,by decide⟩]

private theorem join138 : scan (tail 7) [1,2,4,0,2,1,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data138 (by decide)).trans (by decide)

private def data139 : List (Entry (tail 12)) :=
  [⟨-124416,[3,2,0,4,1,3,2,4,0,2,1,3],0,by decide⟩,
   ⟨248832,[4,2,0,4,1,3,2,4,0,2,1,3],0,by decide⟩,
   ⟨-248832,[4,3,0,4,1,3,2,4,0,2,1,3],0,by decide⟩,
   ⟨-41472,[3,0,2,4,1,3,2,4,0,2,1,3],0,by decide⟩,
   ⟨82944,[4,0,2,4,1,3,2,4,0,2,1,3],0,by decide⟩,
   ⟨41472,[0,3,2,4,1,3,2,4,0,2,1,3],0,by decide⟩,
   ⟨41472,[4,3,2,4,1,3,2,4,0,2,1,3],189321481108517289984,by decide⟩]

private theorem join139 : scan (tail 7) [3,2,4,0,2,1,3] = 7851540464532429050216448 :=
  (assemble ((tail 7).take 5) (tail 12) _ data139 (by decide)).trans (by decide)

private def data140 : List (Entry (tail 12)) :=
  [⟨-41472,[4,3,0,4,2,1,3,4,0,2,1,3],0,by decide⟩,
   ⟨82944,[3,0,2,4,2,1,3,4,0,2,1,3],0,by decide⟩,
   ⟨-165888,[4,0,2,4,2,1,3,4,0,2,1,3],0,by decide⟩,
   ⟨-20736,[0,3,2,4,2,1,3,4,0,2,1,3],0,by decide⟩,
   ⟨-20736,[4,3,2,4,2,1,3,4,0,2,1,3],0,by decide⟩,
   ⟨165888,[4,0,3,4,2,1,3,4,0,2,1,3],0,by decide⟩]

private theorem join140 : scan (tail 7) [1,3,4,0,2,1,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data140 (by decide)).trans (by decide)

private def data141 : List (Entry (tail 12)) :=
  [⟨-82944,[3,2,0,4,1,2,3,4,0,2,1,3],0,by decide⟩,
   ⟨165888,[4,2,0,4,1,2,3,4,0,2,1,3],0,by decide⟩,
   ⟨-165888,[4,3,0,4,1,2,3,4,0,2,1,3],0,by decide⟩,
   ⟨41472,[4,0,3,4,1,2,3,4,0,2,1,3],0,by decide⟩,
   ⟨20736,[0,2,3,4,1,2,3,4,0,2,1,3],0,by decide⟩,
   ⟨20736,[4,2,3,4,1,2,3,4,0,2,1,3],0,by decide⟩]

private theorem join141 : scan (tail 7) [2,3,4,0,2,1,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data141 (by decide)).trans (by decide)

private def data142 : List (Entry (tail 7)) :=
  [⟨2592,[1,0,4,2,0,1,3],0,join130⟩,
   ⟨-2592,[3,0,4,2,0,1,3],-31406161858129716200865792,join131⟩,
   ⟨-2592,[0,1,4,2,0,1,3],62812323716259432401731584,join132⟩,
   ⟨2592,[3,1,4,2,0,1,3],-31406161858129716200865792,join133⟩,
   ⟨2592,[0,3,4,2,0,1,3],0,join134⟩,
   ⟨-2592,[1,3,4,2,0,1,3],0,join135⟩,
   ⟨-7776,[2,1,4,0,2,1,3],-7851540464532429050216448,join136⟩,
   ⟨7776,[3,1,4,0,2,1,3],-2617180154844143016738816,join137⟩,
   ⟨7776,[1,2,4,0,2,1,3],0,join138⟩,
   ⟨-7776,[3,2,4,0,2,1,3],7851540464532429050216448,join139⟩,
   ⟨-7776,[1,3,4,0,2,1,3],0,join140⟩,
   ⟨7776,[2,3,4,0,2,1,3],0,join141⟩]

private theorem join142 : scan (tail 2) [1,3] = -183160735956612504883449298944 :=
  (assemble ((tail 2).take 5) (tail 7) _ data142 (by decide)).trans (by decide)

private def data143 : List (Entry (tail 12)) :=
  [⟨995328,[3,1,0,4,3,2,0,4,1,0,2,3],0,by decide⟩,
   ⟨-1327104,[4,1,0,4,3,2,0,4,1,0,2,3],0,by decide⟩,
   ⟨-746496,[3,0,1,4,3,2,0,4,1,0,2,3],0,by decide⟩,
   ⟨995328,[4,0,1,4,3,2,0,4,1,0,2,3],0,by decide⟩,
   ⟨-82944,[1,0,3,4,3,2,0,4,1,0,2,3],0,by decide⟩,
   ⟨331776,[4,0,3,4,3,2,0,4,1,0,2,3],0,by decide⟩,
   ⟨-165888,[4,1,3,4,3,2,0,4,1,0,2,3],0,by decide⟩]

private theorem join143 : scan (tail 7) [2,0,4,1,0,2,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data143 (by decide)).trans (by decide)

private def data144 : List (Entry (tail 12)) :=
  [⟨746496,[3,1,0,4,2,3,0,4,1,0,2,3],0,by decide⟩,
   ⟨-995328,[4,1,0,4,2,3,0,4,1,0,2,3],0,by decide⟩,
   ⟨82944,[1,3,0,4,2,3,0,4,1,0,2,3],0,by decide⟩,
   ⟨-331776,[4,3,0,4,2,3,0,4,1,0,2,3],126214320739011526656,by decide⟩,
   ⟨-995328,[3,0,1,4,2,3,0,4,1,0,2,3],0,by decide⟩,
   ⟨1327104,[4,0,1,4,2,3,0,4,1,0,2,3],0,by decide⟩,
   ⟨165888,[4,3,1,4,2,3,0,4,1,0,2,3],0,by decide⟩]

private theorem join144 : scan (tail 7) [3,0,4,1,0,2,3] = -41874882477506288267821056 :=
  (assemble ((tail 7).take 5) (tail 12) _ data144 (by decide)).trans (by decide)

private def data145 : List (Entry (tail 12)) :=
  [⟨746496,[3,0,1,4,3,0,2,4,1,0,2,3],0,by decide⟩,
   ⟨-995328,[4,0,1,4,3,0,2,4,1,0,2,3],0,by decide⟩,
   ⟨-248832,[1,0,3,4,3,0,2,4,1,0,2,3],0,by decide⟩,
   ⟨995328,[4,0,3,4,3,0,2,4,1,0,2,3],-21035720123168587776,by decide⟩,
   ⟨-497664,[4,1,3,4,3,0,2,4,1,0,2,3],-31553580184752881664,by decide⟩]

private theorem join145 : scan (tail 7) [0,2,4,1,0,2,3] = -5234360309688286033477632 :=
  (assemble ((tail 7).take 5) (tail 12) _ data145 (by decide)).trans (by decide)

private def data146 : List (Entry (tail 12)) :=
  [⟨-746496,[3,1,0,4,0,3,2,4,1,0,2,3],0,by decide⟩,
   ⟨995328,[4,1,0,4,0,3,2,4,1,0,2,3],0,by decide⟩,
   ⟨248832,[1,3,0,4,0,3,2,4,1,0,2,3],0,by decide⟩,
   ⟨-995328,[4,3,0,4,0,3,2,4,1,0,2,3],-21035720123168587776,by decide⟩,
   ⟨497664,[4,3,1,4,0,3,2,4,1,0,2,3],0,by decide⟩]

private theorem join146 : scan (tail 7) [3,2,4,1,0,2,3] = 20937441238753144133910528 :=
  (assemble ((tail 7).take 5) (tail 12) _ data146 (by decide)).trans (by decide)

private def data147 : List (Entry (tail 12)) :=
  [⟨497664,[3,0,1,4,2,0,3,4,1,0,2,3],0,by decide⟩,
   ⟨-663552,[4,0,1,4,2,0,3,4,1,0,2,3],0,by decide⟩,
   ⟨-82944,[4,3,1,4,2,0,3,4,1,0,2,3],0,by decide⟩,
   ⟨-165888,[1,0,3,4,2,0,3,4,1,0,2,3],0,by decide⟩,
   ⟨663552,[4,0,3,4,2,0,3,4,1,0,2,3],0,by decide⟩,
   ⟨-248832,[4,1,3,4,2,0,3,4,1,0,2,3],0,by decide⟩]

private theorem join147 : scan (tail 7) [0,3,4,1,0,2,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data147 (by decide)).trans (by decide)

private def data148 : List (Entry (tail 12)) :=
  [⟨-497664,[3,1,0,4,0,2,3,4,1,0,2,3],0,by decide⟩,
   ⟨663552,[4,1,0,4,0,2,3,4,1,0,2,3],0,by decide⟩,
   ⟨165888,[1,3,0,4,0,2,3,4,1,0,2,3],0,by decide⟩,
   ⟨-663552,[4,3,0,4,0,2,3,4,1,0,2,3],0,by decide⟩,
   ⟨248832,[4,3,1,4,0,2,3,4,1,0,2,3],0,by decide⟩,
   ⟨82944,[4,1,3,4,0,2,3,4,1,0,2,3],0,by decide⟩]

private theorem join148 : scan (tail 7) [2,3,4,1,0,2,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data148 (by decide)).trans (by decide)

private def data149 : List (Entry (tail 12)) :=
  [⟨497664,[3,1,0,4,3,2,1,4,0,1,2,3],0,by decide⟩,
   ⟨-746496,[4,1,0,4,3,2,1,4,0,1,2,3],0,by decide⟩,
   ⟨-373248,[3,0,1,4,3,2,1,4,0,1,2,3],0,by decide⟩,
   ⟨559872,[4,0,1,4,3,2,1,4,0,1,2,3],0,by decide⟩,
   ⟨186624,[4,0,3,4,3,2,1,4,0,1,2,3],0,by decide⟩,
   ⟨-31104,[0,1,3,4,3,2,1,4,0,1,2,3],0,by decide⟩,
   ⟨-93312,[4,1,3,4,3,2,1,4,0,1,2,3],0,by decide⟩]

private theorem join149 : scan (tail 7) [2,1,4,0,1,2,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data149 (by decide)).trans (by decide)

private def data150 : List (Entry (tail 12)) :=
  [⟨373248,[3,1,0,4,2,3,1,4,0,1,2,3],0,by decide⟩,
   ⟨-559872,[4,1,0,4,2,3,1,4,0,1,2,3],0,by decide⟩,
   ⟨-186624,[4,3,0,4,2,3,1,4,0,1,2,3],0,by decide⟩,
   ⟨-497664,[3,0,1,4,2,3,1,4,0,1,2,3],0,by decide⟩,
   ⟨746496,[4,0,1,4,2,3,1,4,0,1,2,3],0,by decide⟩,
   ⟨31104,[0,3,1,4,2,3,1,4,0,1,2,3],0,by decide⟩,
   ⟨93312,[4,3,1,4,2,3,1,4,0,1,2,3],-126214320739011526656,by decide⟩]

private theorem join150 : scan (tail 7) [3,1,4,0,1,2,3] = -11777310696798643575324672 :=
  (assemble ((tail 7).take 5) (tail 12) _ data150 (by decide)).trans (by decide)

private def data151 : List (Entry (tail 12)) :=
  [⟨248832,[3,1,0,4,3,1,2,4,0,1,2,3],0,by decide⟩,
   ⟨-373248,[4,1,0,4,3,1,2,4,0,1,2,3],0,by decide⟩,
   ⟨373248,[4,0,3,4,3,1,2,4,0,1,2,3],14023813415445725184,by decide⟩,
   ⟨-62208,[0,1,3,4,3,1,2,4,0,1,2,3],0,by decide⟩,
   ⟨-186624,[4,1,3,4,3,1,2,4,0,1,2,3],42071440246337175552,by decide⟩]

private theorem join151 : scan (tail 7) [1,2,4,0,1,2,3] = -2617180154844143016738816 :=
  (assemble ((tail 7).take 5) (tail 12) _ data151 (by decide)).trans (by decide)

private def data152 : List (Entry (tail 12)) :=
  [⟨-373248,[4,3,0,4,1,3,2,4,0,1,2,3],0,by decide⟩,
   ⟨-248832,[3,0,1,4,1,3,2,4,0,1,2,3],0,by decide⟩,
   ⟨373248,[4,0,1,4,1,3,2,4,0,1,2,3],0,by decide⟩,
   ⟨62208,[0,3,1,4,1,3,2,4,0,1,2,3],0,by decide⟩,
   ⟨186624,[4,3,1,4,1,3,2,4,0,1,2,3],42071440246337175552,by decide⟩]

private theorem join152 : scan (tail 7) [3,2,4,0,1,2,3] = 7851540464532429050216448 :=
  (assemble ((tail 7).take 5) (tail 12) _ data152 (by decide)).trans (by decide)

private def data153 : List (Entry (tail 12)) :=
  [⟨124416,[3,1,0,4,2,1,3,4,0,1,2,3],0,by decide⟩,
   ⟨-186624,[4,1,0,4,2,1,3,4,0,1,2,3],0,by decide⟩,
   ⟨-62208,[4,3,0,4,2,1,3,4,0,1,2,3],0,by decide⟩,
   ⟨248832,[4,0,3,4,2,1,3,4,0,1,2,3],0,by decide⟩,
   ⟨-31104,[0,1,3,4,2,1,3,4,0,1,2,3],0,by decide⟩,
   ⟨-93312,[4,1,3,4,2,1,3,4,0,1,2,3],0,by decide⟩]

private theorem join153 : scan (tail 7) [1,3,4,0,1,2,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data153 (by decide)).trans (by decide)

private def data154 : List (Entry (tail 12)) :=
  [⟨-248832,[4,3,0,4,1,2,3,4,0,1,2,3],0,by decide⟩,
   ⟨-124416,[3,0,1,4,1,2,3,4,0,1,2,3],0,by decide⟩,
   ⟨186624,[4,0,1,4,1,2,3,4,0,1,2,3],0,by decide⟩,
   ⟨31104,[0,3,1,4,1,2,3,4,0,1,2,3],0,by decide⟩,
   ⟨93312,[4,3,1,4,1,2,3,4,0,1,2,3],0,by decide⟩,
   ⟨62208,[4,0,3,4,1,2,3,4,0,1,2,3],0,by decide⟩]

private theorem join154 : scan (tail 7) [2,3,4,0,1,2,3] = 0 :=
  (assemble ((tail 7).take 5) (tail 12) _ data154 (by decide)).trans (by decide)

private def data155 : List (Entry (tail 7)) :=
  [⟨5184,[2,0,4,1,0,2,3],0,join143⟩,
   ⟨-5184,[3,0,4,1,0,2,3],-41874882477506288267821056,join144⟩,
   ⟨-5184,[0,2,4,1,0,2,3],-5234360309688286033477632,join145⟩,
   ⟨5184,[3,2,4,1,0,2,3],20937441238753144133910528,join146⟩,
   ⟨5184,[0,3,4,1,0,2,3],0,join147⟩,
   ⟨-5184,[2,3,4,1,0,2,3],0,join148⟩,
   ⟨-15552,[2,1,4,0,1,2,3],0,join149⟩,
   ⟨15552,[3,1,4,0,1,2,3],-11777310696798643575324672,join150⟩,
   ⟨15552,[1,2,4,0,1,2,3],-2617180154844143016738816,join151⟩,
   ⟨-15552,[3,2,4,0,1,2,3],7851540464532429050216448,join152⟩,
   ⟨-15552,[1,3,4,0,1,2,3],0,join153⟩,
   ⟨15552,[2,3,4,0,1,2,3],0,join154⟩]

private theorem join155 : scan (tail 2) [2,3] = 6783730961356018699387011072 :=
  (assemble ((tail 2).take 5) (tail 7) _ data155 (by decide)).trans (by decide)

private def data156 : List (Entry (tail 2)) :=
  [⟨-3,[1,0],-3907429033741066770846918377472,join12⟩,
   ⟨6,[2,0],-2496412993779014881374420074496,join25⟩,
   ⟨-3,[3,0],-651238172290177795141153062912,join38⟩,
   ⟨3,[0,1],-3296893247219025087902087380992,join51⟩,
   ⟨-9,[2,1],-1404232309000695870773111291904,join64⟩,
   ⟨6,[3,1],-183160735956612504883449298944,join77⟩,
   ⟨-6,[0,2],-1682365278416292637447978745856,join90⟩,
   ⟨9,[1,2],-1139666801507811141497017860096,join103⟩,
   ⟨-3,[3,2],108539695381696299190192177152,join116⟩,
   ⟨3,[0,3],-366321471913225009766898597888,join129⟩,
   ⟨-6,[1,3],-183160735956612504883449298944,join142⟩,
   ⟨3,[2,3],6783730961356018699387011072,join155⟩]

private theorem join156 : scan (tail 0) [] = -122107157304408336588966199296 :=
  (assemble ((tail 0).take 2) (tail 2) _ data156 (by decide)).trans (by decide)

theorem numerical : scan schedule [] = -122107157304408336588966199296 := join156

end MathPapers.Combinatorics.BKWFourFiveBlocks
