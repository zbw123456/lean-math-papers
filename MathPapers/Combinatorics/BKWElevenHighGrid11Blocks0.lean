import MathPapers.Combinatorics.BKWElevenHighEnd

/-! Bounded signed-grid joins for the residual board. -/
namespace MathPapers.Combinatorics.BKWElevenHighGrid11Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def prefixRows : List Row := [(0,[]),(1,[0]),(2,[0,1]),(3,[0,1,2]),(4,[1,2,0,3]),(1,[3]),(3,[3,0,4]),(3,[0,1,5]),(3,[5,4]),(3,[0,5]),(3,[1,0,6]),(3,[8,10]),(3,[0,1,11]),(3,[1,3,0,12]),(4,[9,4,0]),(5,[6,3,0,5,1]),(4,[1,11,10]),(5,[1,14,0,2,12]),(4,[0,1,3,13,10]),(3,[0,11]),(3,[0,9,7]),(3,[4,1,0,15]),(3,[0,2,1])]

def finalRows : List Row := [(5,[0,14,11,2,12,10]),(5,[6,1,17,5,4,16]),(5,[7,2,18,8,3,19])]

def schedule := prefixRows ++ finalRows

def terminal (p : List Int) : Int :=
  120 * (15 - (p[0]!+p[14]!+p[11]!+p[2]!+p[12]!+p[10]!)) * (120 * (15 - (p[5]!+p[0]!+p[16]!+p[4]!+p[3]!+p[15]!)) * (120 * (15 - (p[5]!+p[0]!+p[16]!+p[6]!+p[1]!+p[17]!)) * 1))

def tail (depth : Nat) := prefixRows.drop depth

private def data0 : List (Entry terminal (tail 20)) :=
  [⟨-4320,[0,3,1,2,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],107495424000,by decide +kernel⟩,
   ⟨4320,[1,3,1,2,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],94058496000,by decide +kernel⟩,
   ⟨8640,[0,1,5,2,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8640,[3,1,5,2,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],-15676416000,by decide +kernel⟩,
   ⟨12960,[0,3,5,2,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-12960,[1,3,5,2,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join0 : run terminal (tail 17) [2,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0] = 77396705280000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data0 (by decide +kernel)).trans (by decide +kernel)

private def data1 : List (Entry terminal (tail 20)) :=
  [⟨-6480,[0,3,1,2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],107495424000,by decide +kernel⟩,
   ⟨6480,[1,3,1,2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],94058496000,by decide +kernel⟩,
   ⟨1440,[0,1,3,2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨-1440,[3,1,3,2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],31352832000,by decide +kernel⟩,
   ⟨4320,[0,1,5,2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-4320,[3,1,5,2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],-15676416000,by decide +kernel⟩,
   ⟨6480,[0,3,5,2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6480,[1,3,5,2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join1 : run terminal (tail 17) [2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0] = 12899450880000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data1 (by decide +kernel)).trans (by decide +kernel)

private def data2 : List (Entry terminal (tail 17)) :=
  [⟨4320,[1,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],361184624640000,by decide +kernel⟩,
   ⟨-17280,[2,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],77396705280000,join0⟩,
   ⟨12960,[3,3,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-17280,[1,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],180592312320000,by decide +kernel⟩,
   ⟨69120,[2,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],12899450880000,join1⟩,
   ⟨-51840,[3,4,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨14400,[1,5,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-57600,[2,5,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],-51597803520000,by decide +kernel⟩,
   ⟨43200,[3,5,0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join2 : run terminal (tail 15) [0,2,3,1,2,1,0,2,3,0,4,3,2,1,0] = 965910881894400000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data2 (by decide +kernel)).trans (by decide +kernel)

private def data3 : List (Entry terminal (tail 18)) :=
  [⟨829440,[0,1,4,3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨207360,[5,1,4,3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],7524679680000,by decide +kernel⟩,
   ⟨-1658880,[0,2,4,3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],752467968000,by decide +kernel⟩,
   ⟨777600,[1,2,4,3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-155520,[5,2,4,3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],-3009871872000,by decide +kernel⟩,
   ⟨-1382400,[0,1,5,3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2764800,[0,2,5,3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],752467968000,by decide +kernel⟩,
   ⟨-1382400,[1,2,5,3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join3 : run terminal (tail 15) [3,2,3,1,2,1,0,2,3,0,4,3,2,1,0] = 2860582227148800000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data3 (by decide +kernel)).trans (by decide +kernel)

private def data4 : List (Entry terminal (tail 20)) :=
  [⟨-6480,[0,3,1,2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],35831808000,by decide +kernel⟩,
   ⟨6480,[1,3,1,2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],31352832000,by decide +kernel⟩,
   ⟨1440,[0,1,3,2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨-1440,[3,1,3,2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],10450944000,by decide +kernel⟩,
   ⟨4320,[0,1,5,2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],5971968000,by decide +kernel⟩,
   ⟨-4320,[3,1,5,2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],-5225472000,by decide +kernel⟩,
   ⟨6480,[0,3,5,2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6480,[1,3,5,2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join4 : run terminal (tail 17) [2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0] = 38698352640000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data4 (by decide +kernel)).trans (by decide +kernel)

private def data5 : List (Entry terminal (tail 17)) :=
  [⟨-5760,[1,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],128994508800000,by decide +kernel⟩,
   ⟨23040,[2,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],38698352640000,join4⟩,
   ⟨-17280,[3,4,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨7200,[1,5,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-28800,[2,5,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨21600,[3,5,0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join5 : run terminal (tail 15) [0,2,1,3,2,1,0,2,3,0,4,3,2,1,0] = 148601674137600000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data5 (by decide +kernel)).trans (by decide +kernel)

private def data6 : List (Entry terminal (tail 18)) :=
  [⟨276480,[0,1,4,3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨69120,[5,1,4,3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],5374771200000,by decide +kernel⟩,
   ⟨-552960,[0,2,4,3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨259200,[1,2,4,3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-51840,[5,2,4,3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],-2149908480000,by decide +kernel⟩,
   ⟨-691200,[0,1,5,3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1382400,[0,2,5,3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-691200,[1,2,5,3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join6 : run terminal (tail 15) [3,2,1,3,2,1,0,2,3,0,4,3,2,1,0] = 482955440947200000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data6 (by decide +kernel)).trans (by decide +kernel)

private def data7 : List (Entry terminal (tail 15)) :=
  [⟨5184,[0,2,3,1,2,1,0,2,3,0,4,3,2,1,0],965910881894400000,join2⟩,
   ⟨-5184,[3,2,3,1,2,1,0,2,3,0,4,3,2,1,0],2860582227148800000,join3⟩,
   ⟨-5184,[0,2,1,3,2,1,0,2,3,0,4,3,2,1,0],148601674137600000,join5⟩,
   ⟨5184,[3,2,1,3,2,1,0,2,3,0,4,3,2,1,0],482955440947200000,join6⟩]

theorem join7 : run terminal (tail 10) [1,0,2,3,0,4,3,2,1,0] = -8088686326657843200000 :=
  (assemble terminal ((tail 10).take 5) (tail 15) _ data7 (by decide +kernel)).trans (by decide +kernel)

private def data8 : List (Entry terminal (tail 20)) :=
  [⟨-6480,[0,3,1,2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨6480,[1,3,1,2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],40310784000,by decide +kernel⟩,
   ⟨1440,[0,1,3,2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],35831808000,by decide +kernel⟩,
   ⟨-1440,[3,1,3,2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨4320,[0,1,5,2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨-4320,[3,1,5,2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],-6718464000,by decide +kernel⟩,
   ⟨6480,[0,3,5,2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6480,[1,3,5,2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join8 : run terminal (tail 17) [2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0] = 12899450880000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data8 (by decide +kernel)).trans (by decide +kernel)

private def data9 : List (Entry terminal (tail 17)) :=
  [⟨-5760,[1,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],180592312320000,by decide +kernel⟩,
   ⟨23040,[2,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],12899450880000,join8⟩,
   ⟨-17280,[3,4,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨7200,[1,5,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-28800,[2,5,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],-51597803520000,by decide +kernel⟩,
   ⟨21600,[3,5,0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join9 : run terminal (tail 15) [0,3,2,1,1,2,0,2,3,0,4,3,2,1,0] = 743008370688000000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data9 (by decide +kernel)).trans (by decide +kernel)

private def data10 : List (Entry terminal (tail 18)) :=
  [⟨552960,[0,2,4,1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],-1612431360000,by decide +kernel⟩,
   ⟨172800,[3,2,4,1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨311040,[5,2,4,1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-829440,[0,3,4,1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-207360,[5,3,4,1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],-3762339840000,by decide +kernel⟩,
   ⟨-921600,[0,2,5,1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],-1612431360000,by decide +kernel⟩,
   ⟨-460800,[3,2,5,1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1382400,[0,3,5,1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join10 : run terminal (tail 15) [1,3,2,1,1,2,0,2,3,0,4,3,2,1,0] = 1374565485772800000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data10 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid11Blocks
