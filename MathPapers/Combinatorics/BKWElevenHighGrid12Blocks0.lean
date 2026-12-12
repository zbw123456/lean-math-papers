import MathPapers.Combinatorics.BKWElevenHighEnd

/-! Bounded signed-grid joins for the residual board. -/
namespace MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def prefixRows : List Row := [(0,[]),(1,[0]),(2,[1,0]),(3,[0,2]),(3,[0,3]),(4,[1,4,0]),(4,[2,0,5,1]),(3,[3,2]),(3,[0,3]),(3,[1,4,0]),(3,[2,1]),(4,[0,5,2]),(3,[1,0,3]),(3,[2,1,4,0]),(3,[3,1]),(3,[0,13,2]),(3,[1,0,3,6]),(4,[11,15,1,5]),(5,[15,3,0,16,2]),(4,[0,12,1,17,3]),(5,[16,1,9,14,2,8]),(3,[7,11,4]),(4,[15,2,0,12,5]),(5,[15,8,0,1,13,6])]

def finalRows : List Row := [(5,[20,5,0,17,4,1]),(3,[14,1,11,3])]

def schedule := prefixRows ++ finalRows

def terminal (p : List Int) : Int :=
  120 * (15 - (p[20]!+p[5]!+p[0]!+p[17]!+p[4]!+p[1]!)) * (6 * (6 - (p[13]!+p[0]!+p[10]!+p[2]!)) * 1)

def tail (depth : Nat) := prefixRows.drop depth

private def data0 : List (Entry terminal (tail 18)) :=
  [⟨-46656,[0,2,3,1,3,0,4,2,3,1,0,4,3,2,1,2,1,0],722369249280000,by decide +kernel⟩,
   ⟨15552,[2,2,3,1,3,0,4,2,3,1,0,4,3,2,1,2,1,0],21980664299520000,by decide +kernel⟩,
   ⟨31104,[0,1,2,3,3,0,4,2,3,1,0,4,3,2,1,2,1,0],-309586821120000,by decide +kernel⟩]

theorem join0 : run terminal (tail 13) [0,4,2,3,1,0,4,3,2,1,2,1,0] = 298511043007610880000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data0 (by decide +kernel)).trans (by decide +kernel)

private def data1 : List (Entry terminal (tail 18)) :=
  [⟨-248832,[0,1,2,0,0,3,4,2,3,1,0,4,3,2,1,2,1,0],-12177081630720000,by decide +kernel⟩,
   ⟨62208,[2,2,0,1,0,3,4,2,3,1,0,4,3,2,1,2,1,0],-24457358868480000,by decide +kernel⟩,
   ⟨186624,[0,0,2,1,0,3,4,2,3,1,0,4,3,2,1,2,1,0],-10422756311040000,by decide +kernel⟩]

theorem join1 : run terminal (tail 13) [3,4,2,3,1,0,4,3,2,1,2,1,0] = -436532277946613760000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data1 (by decide +kernel)).trans (by decide +kernel)

private def data2 : List (Entry terminal (tail 22)) :=
  [⟨-16588800,[0,2,2,4,0,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0],-257126400,by decide +kernel⟩,
   ⟨8294400,[1,2,2,4,0,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0],-414720000,by decide +kernel⟩,
   ⟨16588800,[0,5,2,4,0,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0],-257126400,by decide +kernel⟩,
   ⟨-8294400,[1,5,2,4,0,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0],-414720000,by decide +kernel⟩,
   ⟨49766400,[0,2,2,5,0,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0],-348364800,by decide +kernel⟩,
   ⟨-24883200,[1,2,2,5,0,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0],-630374400,by decide +kernel⟩]

theorem join2 : run terminal (tail 18) [0,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0] = -1651129712640000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data2 (by decide +kernel)).trans (by decide +kernel)

private def data3 : List (Entry terminal (tail 18)) :=
  [⟨-186624,[0,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0],-1651129712640000,join2⟩,
   ⟨62208,[2,2,3,1,2,0,4,3,3,1,0,4,3,2,1,2,1,0],21051903836160000,by decide +kernel⟩,
   ⟨186624,[0,1,3,2,2,0,4,3,3,1,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-62208,[2,1,3,2,2,0,4,3,3,1,0,4,3,2,1,2,1,0],18162426839040000,by decide +kernel⟩]

theorem join3 : run terminal (tail 13) [0,4,3,3,1,0,4,3,2,1,2,1,0] = 487889016528568320000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data3 (by decide +kernel)).trans (by decide +kernel)

private def data4 : List (Entry terminal (tail 22)) :=
  [⟨29859840,[1,0,0,4,2,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0],248832000,by decide +kernel⟩,
   ⟨-59719680,[2,0,0,4,2,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0],74649600,by decide +kernel⟩,
   ⟨-4976640,[1,5,0,4,2,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0],248832000,by decide +kernel⟩,
   ⟨9953280,[2,5,0,4,2,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0],74649600,by decide +kernel⟩,
   ⟨-74649600,[1,0,0,5,2,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0],398131200,by decide +kernel⟩,
   ⟨149299200,[2,0,0,5,2,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0],165888000,by decide +kernel⟩]

theorem join4 : run terminal (tail 18) [2,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0] = -2476694568960000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data4 (by decide +kernel)).trans (by decide +kernel)

private def data5 : List (Entry terminal (tail 18)) :=
  [⟨-373248,[0,1,3,0,0,2,4,3,3,1,0,4,3,2,1,2,1,0],-19607165337600000,by decide +kernel⟩,
   ⟨124416,[2,1,3,0,0,2,4,3,3,1,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨373248,[0,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0],-17336861982720000,by decide +kernel⟩,
   ⟨-124416,[2,0,3,1,0,2,4,3,3,1,0,4,3,2,1,2,1,0],-2476694568960000,join4⟩]

theorem join5 : run terminal (tail 13) [2,4,3,3,1,0,4,3,2,1,2,1,0] = 1155526618093977600000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data5 (by decide +kernel)).trans (by decide +kernel)

private def data6 : List (Entry terminal (tail 13)) :=
  [⟨1296,[3,0,2,3,1,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-1728,[0,4,2,3,1,0,4,3,2,1,2,1,0],298511043007610880000,join0⟩,
   ⟨432,[3,4,2,3,1,0,4,3,2,1,2,1,0],-436532277946613760000,join1⟩,
   ⟨-1944,[2,0,3,3,1,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨1296,[0,2,3,3,1,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨1296,[0,4,3,3,1,0,4,3,2,1,2,1,0],487889016528568320000,join3⟩,
   ⟨-648,[2,4,3,3,1,0,4,3,2,1,2,1,0],1155526618093977600000,join5⟩]

theorem join6 : run terminal (tail 9) [1,0,4,3,2,1,2,1,0] = -820886109493961687040000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data6 (by decide +kernel)).trans (by decide +kernel)

private def data7 : List (Entry terminal (tail 21)) :=
  [⟨447897600,[5,2,4,0,2,3,1,1,0,4,2,1,3,0,4,3,2,1,2,1,0],-1144627200,by decide +kernel⟩,
   ⟨238878720,[0,0,4,2,2,3,1,1,0,4,2,1,3,0,4,3,2,1,2,1,0],846028800,by decide +kernel⟩,
   ⟨-89579520,[5,0,4,2,2,3,1,1,0,4,2,1,3,0,4,3,2,1,2,1,0],846028800,by decide +kernel⟩,
   ⟨-597196800,[0,0,5,2,2,3,1,1,0,4,2,1,3,0,4,3,2,1,2,1,0],1194393600,by decide +kernel⟩]

theorem join7 : run terminal (tail 16) [3,1,1,0,4,2,1,3,0,4,3,2,1,2,1,0] = -1099652388618240000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data7 (by decide +kernel)).trans (by decide +kernel)

private def data8 : List (Entry terminal (tail 16)) :=
  [⟨-7776,[2,1,1,0,4,2,1,3,0,4,3,2,1,2,1,0],-1842660759306240000,by decide +kernel⟩,
   ⟨15552,[3,1,1,0,4,2,1,3,0,4,3,2,1,2,1,0],-1099652388618240000,join7⟩,
   ⟨-7776,[2,3,1,0,4,2,1,3,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨5184,[2,0,0,1,4,2,1,3,0,4,3,2,1,2,1,0],-3506999509647360000,by decide +kernel⟩,
   ⟨-10368,[3,0,0,1,4,2,1,3,0,4,3,2,1,2,1,0],-1486016741376000000,by decide +kernel⟩,
   ⟨2592,[0,3,0,1,4,2,1,3,0,4,3,2,1,2,1,0],-1887241261547520000,by decide +kernel⟩,
   ⟨2592,[2,3,0,1,4,2,1,3,0,4,3,2,1,2,1,0],460665189826560000,by decide +kernel⟩]

theorem join8 : run terminal (tail 12) [4,2,1,3,0,4,3,2,1,2,1,0] = -9244212944751820800000 :=
  (assemble terminal ((tail 12).take 4) (tail 16) _ data8 (by decide +kernel)).trans (by decide +kernel)

private def data9 : List (Entry terminal (tail 12)) :=
  [⟨324,[0,1,1,3,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-216,[2,1,1,3,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-108,[4,1,1,3,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-648,[0,2,1,3,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨576,[1,2,1,3,0,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨72,[4,2,1,3,0,4,3,2,1,2,1,0],-9244212944751820800000,join8⟩]

theorem join9 : run terminal (tail 9) [3,0,4,3,2,1,2,1,0] = -665583332022131097600000 :=
  (assemble terminal ((tail 9).take 3) (tail 12) _ data9 (by decide +kernel)).trans (by decide +kernel)

private def data10 : List (Entry terminal (tail 18)) :=
  [⟨-20736,[0,3,2,0,3,1,4,2,1,0,3,4,3,2,1,2,1,0],-1238347284480000,by decide +kernel⟩,
   ⟨31104,[0,2,3,0,3,1,4,2,1,0,3,4,3,2,1,2,1,0],4265418424320000,by decide +kernel⟩,
   ⟨-10368,[2,2,3,0,3,1,4,2,1,0,3,4,3,2,1,2,1,0],30133117255680000,by decide +kernel⟩,
   ⟨-5184,[2,2,0,3,3,1,4,2,1,0,3,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨5184,[0,0,2,3,3,1,4,2,1,0,3,4,3,2,1,2,1,0],0,by decide +kernel⟩]

theorem join10 : run terminal (tail 13) [1,4,2,1,0,3,4,3,2,1,2,1,0] = -154070215745863680000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data10 (by decide +kernel)).trans (by decide +kernel)

private def data11 : List (Entry terminal (tail 18)) :=
  [⟨-46656,[2,2,0,1,1,3,4,2,1,0,3,4,3,2,1,2,1,0],-16304905912320000,by decide +kernel⟩,
   ⟨46656,[0,0,2,1,1,3,4,2,1,0,3,4,3,2,1,2,1,0],-6398127636480000,by decide +kernel⟩]

theorem join11 : run terminal (tail 13) [3,4,2,1,0,3,4,3,2,1,2,1,0] = 462210647237591040000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data11 (by decide +kernel)).trans (by decide +kernel)

private def data12 : List (Entry terminal (tail 13)) :=
  [⟨2592,[3,2,1,1,0,3,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-5184,[2,4,1,1,0,3,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨2592,[3,4,1,1,0,3,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-1728,[3,1,2,1,0,3,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨2592,[1,4,2,1,0,3,4,3,2,1,2,1,0],-154070215745863680000,join10⟩,
   ⟨-864,[3,4,2,1,0,3,4,3,2,1,2,1,0],462210647237591040000,join11⟩]

theorem join12 : run terminal (tail 9) [0,3,4,3,2,1,2,1,0] = -798699998426557317120000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data12 (by decide +kernel)).trans (by decide +kernel)

private def data13 : List (Entry terminal (tail 18)) :=
  [⟨15552,[2,3,0,1,3,2,4,0,0,1,3,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-15552,[2,1,0,3,3,2,4,0,0,1,3,4,3,2,1,2,1,0],0,by decide +kernel⟩]

theorem join13 : run terminal (tail 13) [2,4,0,0,1,3,4,3,2,1,2,1,0] = 0 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data13 (by decide +kernel)).trans (by decide +kernel)

private def data14 : List (Entry terminal (tail 18)) :=
  [⟨62208,[2,2,0,1,2,3,4,0,0,1,3,4,3,2,1,2,1,0],-2012314337280000,by decide +kernel⟩,
   ⟨-62208,[2,1,0,2,2,3,4,0,0,1,3,4,3,2,1,2,1,0],-1341542891520000,by decide +kernel⟩]

theorem join14 : run terminal (tail 13) [3,4,0,0,1,3,4,3,2,1,2,1,0] = -41727350097838080000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data14 (by decide +kernel)).trans (by decide +kernel)

private def data15 : List (Entry terminal (tail 18)) :=
  [⟨-46656,[0,3,2,1,3,0,4,2,0,1,3,4,3,2,1,2,1,0],-515978035200000,by decide +kernel⟩,
   ⟨93312,[0,2,3,1,3,0,4,2,0,1,3,4,3,2,1,2,1,0],3199063818240000,by decide +kernel⟩,
   ⟨-31104,[2,2,3,1,3,0,4,2,0,1,3,4,3,2,1,2,1,0],24457358868480000,by decide +kernel⟩,
   ⟨-15552,[0,1,2,3,3,0,4,2,0,1,3,4,3,2,1,2,1,0],0,by decide +kernel⟩]

theorem join15 : run terminal (tail 13) [0,4,2,0,1,3,4,3,2,1,2,1,0] = -438137176027299840000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data15 (by decide +kernel)).trans (by decide +kernel)

private def data16 : List (Entry terminal (tail 18)) :=
  [⟨124416,[0,1,2,0,0,3,4,2,0,1,3,4,3,2,1,2,1,0],-12796255272960000,by decide +kernel⟩,
   ⟨-124416,[2,2,0,1,0,3,4,2,0,1,3,4,3,2,1,2,1,0],-25231325921280000,by decide +kernel⟩]

theorem join16 : run terminal (tail 13) [3,4,2,0,1,3,4,3,2,1,2,1,0] = 1547121749781381120000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data16 (by decide +kernel)).trans (by decide +kernel)

private def data17 : List (Entry terminal (tail 13)) :=
  [⟨1296,[3,2,0,0,1,3,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-2592,[2,4,0,0,1,3,4,3,2,1,2,1,0],0,join13⟩,
   ⟨1296,[3,4,0,0,1,3,4,3,2,1,2,1,0],-41727350097838080000,join14⟩,
   ⟨-648,[3,0,2,0,1,3,4,3,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨864,[0,4,2,0,1,3,4,3,2,1,2,1,0],-438137176027299840000,join15⟩,
   ⟨-216,[3,4,2,0,1,3,4,3,2,1,2,1,0],1547121749781381120000,join16⟩]

theorem join17 : run terminal (tail 9) [1,3,4,3,2,1,2,1,0] = -766807463767163535360000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data17 (by decide +kernel)).trans (by decide +kernel)

private def data18 : List (Entry terminal (tail 9)) :=
  [⟨-3456,[1,0,4,3,2,1,2,1,0],-820886109493961687040000,join6⟩,
   ⟨3456,[3,0,4,3,2,1,2,1,0],-665583332022131097600000,join9⟩,
   ⟨6912,[0,3,4,3,2,1,2,1,0],-798699998426557317120000,join12⟩,
   ⟨-6912,[1,3,4,3,2,1,2,1,0],-766807463767163535360000,join17⟩,
   ⟨3456,[1,0,3,4,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-3456,[3,0,3,4,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨-6912,[0,3,3,4,2,1,2,1,0],0,by decide +kernel⟩,
   ⟨6912,[1,3,3,4,2,1,2,1,0],0,by decide +kernel⟩]

theorem join18 : run terminal (tail 5) [2,1,2,1,0] = 316285199376916697579520000 :=
  (assemble terminal ((tail 5).take 4) (tail 9) _ data18 (by decide +kernel)).trans (by decide +kernel)

private def data19 : List (Entry terminal (tail 22)) :=
  [⟨18662400,[0,3,3,4,0,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0],-696729600,by decide +kernel⟩,
   ⟨-12441600,[1,3,3,4,0,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0],-945561600,by decide +kernel⟩,
   ⟨55987200,[0,5,3,4,0,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0],-696729600,by decide +kernel⟩,
   ⟨-37324800,[1,5,3,4,0,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0],-945561600,by decide +kernel⟩,
   ⟨-74649600,[0,3,3,5,0,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0],-879206400,by decide +kernel⟩,
   ⟨49766400,[1,3,3,5,0,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0],-1269043200,by decide +kernel⟩]

theorem join19 : run terminal (tail 18) [0,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0] = -2476694568960000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data19 (by decide +kernel)).trans (by decide +kernel)

private def data20 : List (Entry terminal (tail 18)) :=
  [⟨-10368,[0,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0],-2476694568960000,join19⟩,
   ⟨-5184,[3,3,2,1,3,0,4,2,2,1,0,4,2,3,1,2,1,0],21980664299520000,by decide +kernel⟩,
   ⟨10368,[0,1,2,3,3,0,4,2,2,1,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨5184,[3,1,2,3,3,0,4,2,2,1,0,4,2,3,1,2,1,0],13105842094080000,by decide +kernel⟩]

theorem join20 : run terminal (tail 13) [0,4,2,2,1,0,4,2,3,1,2,1,0] = -20328709022023680000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data20 (by decide +kernel)).trans (by decide +kernel)

private def data21 : List (Entry terminal (tail 22)) :=
  [⟨9953280,[1,0,0,4,3,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0],423014400,by decide +kernel⟩,
   ⟨-29859840,[3,0,0,4,3,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0],74649600,by decide +kernel⟩,
   ⟨-3732480,[1,5,0,4,3,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0],423014400,by decide +kernel⟩,
   ⟨11197440,[3,5,0,4,3,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0],74649600,by decide +kernel⟩,
   ⟨-24883200,[1,0,0,5,3,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0],597196800,by decide +kernel⟩,
   ⟨74649600,[3,0,0,5,3,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0],165888000,by decide +kernel⟩]

theorem join21 : run terminal (tail 18) [3,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0] = -1238347284480000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data21 (by decide +kernel)).trans (by decide +kernel)

private def data22 : List (Entry terminal (tail 18)) :=
  [⟨-82944,[0,1,2,0,0,3,4,2,2,1,0,4,2,3,1,2,1,0],8100855152640000,by decide +kernel⟩,
   ⟨-41472,[3,1,2,0,0,3,4,2,2,1,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨82944,[0,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0],6810910064640000,by decide +kernel⟩,
   ⟨41472,[3,0,2,1,0,3,4,2,2,1,0,4,2,3,1,2,1,0],-1238347284480000,join21⟩]

theorem join22 : run terminal (tail 13) [3,4,2,2,1,0,4,2,3,1,2,1,0] = -158349943961026560000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data22 (by decide +kernel)).trans (by decide +kernel)

private def data23 : List (Entry terminal (tail 18)) :=
  [⟨-41472,[0,3,2,1,2,0,4,3,2,1,0,4,2,3,1,2,1,0],-5572562780160000,by decide +kernel⟩,
   ⟨-20736,[3,3,2,1,2,0,4,3,2,1,0,4,2,3,1,2,1,0],21051903836160000,by decide +kernel⟩,
   ⟨62208,[0,1,3,2,2,0,4,3,2,1,0,4,2,3,1,2,1,0],722369249280000,by decide +kernel⟩]

theorem join23 : run terminal (tail 13) [0,4,3,2,1,0,4,2,3,1,2,1,0] = -160489808068608000000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data23 (by decide +kernel)).trans (by decide +kernel)

private def data24 : List (Entry terminal (tail 18)) :=
  [⟨-124416,[0,1,3,0,0,2,4,3,2,1,0,4,2,3,1,2,1,0],-8599633920000000,by decide +kernel⟩,
   ⟨-41472,[3,3,0,1,0,2,4,3,2,1,0,4,2,3,1,2,1,0],-23528598405120000,by decide +kernel⟩,
   ⟨165888,[0,0,3,1,0,2,4,3,2,1,0,4,2,3,1,2,1,0],-8049257349120000,by decide +kernel⟩]

theorem join24 : run terminal (tail 13) [2,4,3,2,1,0,4,2,3,1,2,1,0] = 710434883717038080000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data24 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
