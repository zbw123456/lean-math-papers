import MathPapers.Combinatorics.BKWElevenHighEnd

/-! Bounded signed-grid joins for the residual board. -/
namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def prefixRows : List Row := [(0,[]),(1,[0]),(2,[1,0]),(3,[2,0,1]),(4,[3,0,1,2]),(3,[4,2]),(3,[0,3]),(3,[1,0,4]),(3,[4,1]),(3,[8,0,5]),(3,[0,1,6,2]),(4,[2,4,6]),(4,[3,5,0,10]),(5,[3,7,4,6,1,0]),(3,[1,12]),(5,[1,14,0,2,13]),(4,[0,1,3,14]),(4,[5,12,0]),(5,[4,17,0,6,13]),(4,[0,1,7,14,4]),(3,[2,3]),(3,[0,1,6]),(3,[1,0,11,14]),(3,[0,2,1])]

def finalRows : List Row := [(5,[0,5,8,3,6,7]),(5,[1,15,19,2,14,17]),(5,[2,7,10,4,6,11])]

def schedule := prefixRows ++ finalRows

def terminal (p : List Int) : Int :=
  120 * (15 - (p[0]!+p[5]!+p[8]!+p[3]!+p[6]!+p[7]!)) * (120 * (15 - (p[0]!+p[14]!+p[18]!+p[1]!+p[13]!+p[16]!)) * (120 * (15 - (p[0]!+p[5]!+p[8]!+p[2]!+p[4]!+p[9]!)) * 1))

def tail (depth : Nat) := prefixRows.drop depth

private def data0 : List (Entry terminal (tail 19)) :=
  [⟨1440,[1,0,4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2880,[3,0,4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨-2400,[5,0,4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],3224862720000,by decide +kernel⟩,
   ⟨2160,[3,1,4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2160,[5,1,4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-360,[1,3,4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-120,[5,3,4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join0 : run terminal (tail 17) [4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0] = -12383472844800000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data0 (by decide +kernel)).trans (by decide +kernel)

private def data1 : List (Entry terminal (tail 19)) :=
  [⟨720,[1,0,2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],-1934917632000,by decide +kernel⟩,
   ⟨-1440,[3,0,2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],1074954240000,by decide +kernel⟩,
   ⟨-1200,[5,0,2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],1504935936000,by decide +kernel⟩,
   ⟨720,[3,1,2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨720,[5,1,2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨360,[1,3,2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨120,[5,3,2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],6019743744000,by decide +kernel⟩]

theorem join1 : run terminal (tail 17) [2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0] = -4024628674560000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data1 (by decide +kernel)).trans (by decide +kernel)

private def data2 : List (Entry terminal (tail 19)) :=
  [⟨1440,[1,0,4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],967458816000,by decide +kernel⟩,
   ⟨-2880,[3,0,4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨-2400,[5,0,4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],2257403904000,by decide +kernel⟩,
   ⟨2160,[3,1,4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2160,[5,1,4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],4514807808000,by decide +kernel⟩,
   ⟨-360,[1,3,4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-120,[5,3,4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],27088846848000,by decide +kernel⟩]

theorem join2 : run terminal (tail 17) [4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0] = -2167107747840000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data2 (by decide +kernel)).trans (by decide +kernel)

private def data3 : List (Entry terminal (tail 20)) :=
  [⟨34560,[0,3,1,0,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],-44789760000,by decide +kernel⟩,
   ⟨57600,[0,5,1,0,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],-31352832000,by decide +kernel⟩,
   ⟨11520,[3,5,1,0,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],62705664000,by decide +kernel⟩,
   ⟨-51840,[0,1,3,0,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨-86400,[0,5,3,0,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨34560,[1,5,3,0,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join3 : run terminal (tail 17) [0,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0] = -4024628674560000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data3 (by decide +kernel)).trans (by decide +kernel)

private def data4 : List (Entry terminal (tail 21)) :=
  [⟨432,[1,1,5,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],2985984000,by decide +kernel⟩,
   ⟨-576,[2,1,5,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],2985984000,by decide +kernel⟩,
   ⟨144,[3,1,5,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨216,[1,3,5,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨-288,[2,3,5,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],44789760000,by decide +kernel⟩,
   ⟨72,[3,3,5,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],77635584000,by decide +kernel⟩]

theorem join4 : run terminal (tail 19) [5,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data4 (by decide +kernel)).trans (by decide +kernel)

private def data5 : List (Entry terminal (tail 21)) :=
  [⟨320,[0,0,5,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],15676416000,by decide +kernel⟩,
   ⟨-480,[2,0,5,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨160,[3,0,5,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],15676416000,by decide +kernel⟩,
   ⟨64,[0,3,5,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],35831808000,by decide +kernel⟩,
   ⟨-96,[2,3,5,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],55987200000,by decide +kernel⟩,
   ⟨32,[3,3,5,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],96297984000,by decide +kernel⟩]

theorem join5 : run terminal (tail 19) [5,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0] = 7524679680000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data5 (by decide +kernel)).trans (by decide +kernel)

private def data6 : List (Entry terminal (tail 21)) :=
  [⟨2880,[0,0,5,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],26127360000,by decide +kernel⟩,
   ⟨-4320,[1,0,5,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1440,[2,0,5,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1152,[0,1,5,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨1728,[1,1,5,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],746496000,by decide +kernel⟩,
   ⟨-576,[2,1,5,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],746496000,by decide +kernel⟩]

theorem join6 : run terminal (tail 19) [5,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0] = 45148078080000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data6 (by decide +kernel)).trans (by decide +kernel)

private def data7 : List (Entry terminal (tail 19)) :=
  [⟨1440,[1,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2880,[3,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2400,[5,0,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,join4⟩,
   ⟨2160,[3,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2160,[5,1,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],7524679680000,join5⟩,
   ⟨-360,[1,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-120,[5,3,4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],45148078080000,join6⟩]

theorem join7 : run terminal (tail 17) [4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0] = 10835538739200000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data7 (by decide +kernel)).trans (by decide +kernel)

private def data8 : List (Entry terminal (tail 17)) :=
  [⟨5760,[4,2,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],-12383472844800000,join0⟩,
   ⟨-21600,[2,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],-4024628674560000,join1⟩,
   ⟨7200,[4,5,0,4,3,2,0,2,1,3,0,1,4,3,2,1,0],-2167107747840000,join2⟩,
   ⟨10800,[0,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],-4024628674560000,join3⟩,
   ⟨-2160,[4,5,2,4,3,2,0,2,1,3,0,1,4,3,2,1,0],10835538739200000,join7⟩]

theorem join8 : run terminal (tail 14) [4,3,2,0,2,1,3,0,1,4,3,2,1,0] = -66870753361920000000 :=
  (assemble terminal ((tail 14).take 3) (tail 17) _ data8 (by decide +kernel)).trans (by decide +kernel)

private def data9 : List (Entry terminal (tail 21)) :=
  [⟨38880,[1,3,1,0,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-51840,[2,3,1,0,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨12960,[3,3,1,0,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-38880,[1,1,3,0,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],-156764160000,by decide +kernel⟩,
   ⟨51840,[2,1,3,0,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],-143327232000,by decide +kernel⟩,
   ⟨-12960,[3,1,3,0,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],-125411328000,by decide +kernel⟩]

theorem join9 : run terminal (tail 18) [0,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0] = 290237644800000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data9 (by decide +kernel)).trans (by decide +kernel)

private def data10 : List (Entry terminal (tail 18)) :=
  [⟨-276480,[0,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],290237644800000,join9⟩,
   ⟨311040,[1,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-34560,[3,4,2,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨276480,[0,2,4,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],290237644800000,by decide +kernel⟩,
   ⟨-207360,[1,2,4,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-69120,[3,2,4,0,5,3,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-103680,[1,0,4,2,5,3,2,0,2,1,3,0,1,4,3,2,1,0],257989017600000,by decide +kernel⟩,
   ⟨103680,[3,0,4,2,5,3,2,0,2,1,3,0,1,4,3,2,1,0],-128994508800000,by decide +kernel⟩]

theorem join10 : run terminal (tail 14) [5,3,2,0,2,1,3,0,1,4,3,2,1,0] = -40122452017152000000 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data10 (by decide +kernel)).trans (by decide +kernel)

private def data11 : List (Entry terminal (tail 21)) :=
  [⟨-311040,[1,3,1,0,3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨311040,[2,3,1,0,3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1036800,[1,1,5,0,3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-83607552000,by decide +kernel⟩,
   ⟨-1036800,[2,1,5,0,3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-71663616000,by decide +kernel⟩,
   ⟨-1555200,[1,3,5,0,3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1555200,[2,3,5,0,3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨414720,[0,3,5,1,3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-2985984000,by decide +kernel⟩,
   ⟨-414720,[2,3,5,1,3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join11 : run terminal (tail 17) [3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0] = -13621820129280000 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data11 (by decide +kernel)).trans (by decide +kernel)

private def data12 : List (Entry terminal (tail 21)) :=
  [⟨-103680,[1,3,1,0,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨103680,[3,3,1,0,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨345600,[1,1,5,0,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-10450944000,by decide +kernel⟩,
   ⟨-345600,[3,1,5,0,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-518400,[1,3,5,0,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨518400,[3,3,5,0,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨138240,[0,3,5,1,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],5225472000,by decide +kernel⟩,
   ⟨-138240,[3,3,5,1,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],5225472000,by decide +kernel⟩,
   ⟨138240,[0,1,5,3,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],15676416000,by decide +kernel⟩,
   ⟨-138240,[1,1,5,3,2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],5225472000,by decide +kernel⟩]

theorem join12 : run terminal (tail 17) [2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0] = -3095868211200000 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data12 (by decide +kernel)).trans (by decide +kernel)

private def data13 : List (Entry terminal (tail 21)) :=
  [⟨-311040,[1,3,1,0,3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨311040,[2,3,1,0,3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1036800,[1,1,5,0,3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-5225472000,by decide +kernel⟩,
   ⟨-1036800,[2,1,5,0,3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1555200,[1,3,5,0,3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1555200,[2,3,5,0,3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨414720,[0,3,5,1,3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],10450944000,by decide +kernel⟩,
   ⟨-414720,[2,3,5,1,3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join13 : run terminal (tail 17) [3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0] = -1083553873920000 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data13 (by decide +kernel)).trans (by decide +kernel)

private def data14 : List (Entry terminal (tail 21)) :=
  [⟨-691200,[2,0,5,1,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨691200,[3,0,5,1,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-5225472000,by decide +kernel⟩,
   ⟨-138240,[2,3,5,1,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],11197440000,by decide +kernel⟩,
   ⟨138240,[3,3,5,1,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],21648384000,by decide +kernel⟩,
   ⟨207360,[1,0,1,3,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-52254720000,by decide +kernel⟩,
   ⟨-207360,[2,0,1,3,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-47775744000,by decide +kernel⟩,
   ⟨1036800,[1,0,5,3,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1036800,[2,0,5,3,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-414720,[1,1,5,3,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],3732480000,by decide +kernel⟩,
   ⟨414720,[2,1,5,3,0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],3732480000,by decide +kernel⟩]

theorem join14 : run terminal (tail 17) [0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0] = -3095868211200000 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data14 (by decide +kernel)).trans (by decide +kernel)

private def data15 : List (Entry terminal (tail 21)) :=
  [⟨-103680,[1,3,1,0,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],5971968000,by decide +kernel⟩,
   ⟨103680,[2,3,1,0,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],3732480000,by decide +kernel⟩,
   ⟨-1036800,[1,1,5,0,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],3732480000,by decide +kernel⟩,
   ⟨1036800,[2,1,5,0,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],3732480000,by decide +kernel⟩,
   ⟨-518400,[1,3,5,0,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨518400,[2,3,5,0,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],33592320000,by decide +kernel⟩,
   ⟨691200,[0,0,5,1,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],10450944000,by decide +kernel⟩,
   ⟨-691200,[2,0,5,1,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨138240,[0,3,5,1,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨-138240,[2,3,5,1,3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],44789760000,by decide +kernel⟩]

theorem join15 : run terminal (tail 17) [3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0] = 12228679434240000 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data15 (by decide +kernel)).trans (by decide +kernel)

private def data16 : List (Entry terminal (tail 21)) :=
  [⟨-1036800,[2,0,5,1,0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1036800,[3,0,5,1,0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-11943936000,by decide +kernel⟩,
   ⟨311040,[1,0,1,3,0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-311040,[2,0,1,3,0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1555200,[1,0,5,3,0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1555200,[2,0,5,3,0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-829440,[1,1,5,3,0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],1492992000,by decide +kernel⟩,
   ⟨829440,[2,1,5,3,0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join16 : run terminal (tail 17) [0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0] = -13621820129280000 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data16 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
