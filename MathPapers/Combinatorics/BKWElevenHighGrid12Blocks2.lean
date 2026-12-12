import MathPapers.Combinatorics.BKWElevenHighGrid12Blocks1

namespace MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data50 : List (Entry terminal (tail 18)) :=
  [⟨-20736,[0,1,3,0,3,2,4,1,3,0,2,4,2,1,3,2,1,0],5538164244480000,by decide +kernel⟩,
   ⟨20736,[3,1,0,3,3,2,4,1,3,0,2,4,2,1,3,2,1,0],6157337886720000,by decide +kernel⟩]

theorem join50 : run terminal (tail 13) [2,4,1,3,0,2,4,2,1,3,2,1,0] = 12839184645488640000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data50 (by decide +kernel)).trans (by decide +kernel)

private def data51 : List (Entry terminal (tail 18)) :=
  [⟨-41472,[0,1,2,0,2,3,4,1,3,0,2,4,2,1,3,2,1,0],-4815794995200000,by decide +kernel⟩,
   ⟨-20736,[3,1,2,0,2,3,4,1,3,0,2,4,2,1,3,2,1,0],26968451973120000,by decide +kernel⟩,
   ⟨62208,[3,1,0,2,2,3,4,1,3,0,2,4,2,1,3,2,1,0],0,by decide +kernel⟩]

theorem join51 : run terminal (tail 13) [3,4,1,3,0,2,4,2,1,3,2,1,0] = -359497170073681920000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data51 (by decide +kernel)).trans (by decide +kernel)

private def data52 : List (Entry terminal (tail 22)) :=
  [⟨-49766400,[0,1,2,4,0,2,3,0,2,1,4,3,3,0,2,4,2,1,3,2,1,0],-348364800,by decide +kernel⟩,
   ⟨24883200,[1,1,2,4,0,2,3,0,2,1,4,3,3,0,2,4,2,1,3,2,1,0],-667699200,by decide +kernel⟩,
   ⟨16588800,[0,5,2,4,0,2,3,0,2,1,4,3,3,0,2,4,2,1,3,2,1,0],-348364800,by decide +kernel⟩,
   ⟨-8294400,[1,5,2,4,0,2,3,0,2,1,4,3,3,0,2,4,2,1,3,2,1,0],-667699200,by decide +kernel⟩,
   ⟨124416000,[0,1,2,5,0,2,3,0,2,1,4,3,3,0,2,4,2,1,3,2,1,0],-423014400,by decide +kernel⟩,
   ⟨-62208000,[1,1,2,5,0,2,3,0,2,1,4,3,3,0,2,4,2,1,3,2,1,0],-846028800,by decide +kernel⟩]

theorem join52 : run terminal (tail 18) [0,2,3,0,2,1,4,3,3,0,2,4,2,1,3,2,1,0] = 481579499520000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data52 (by decide +kernel)).trans (by decide +kernel)

private def data53 : List (Entry terminal (tail 18)) :=
  [⟨-62208,[0,2,3,0,2,1,4,3,3,0,2,4,2,1,3,2,1,0],481579499520000,join52⟩,
   ⟨62208,[0,0,3,2,2,1,4,3,3,0,2,4,2,1,3,2,1,0],0,by decide +kernel⟩]

theorem join53 : run terminal (tail 13) [1,4,3,3,0,2,4,2,1,3,2,1,0] = -29958097506140160000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data53 (by decide +kernel)).trans (by decide +kernel)

private def data54 : List (Entry terminal (tail 18)) :=
  [⟨-186624,[0,1,3,0,1,2,4,3,3,0,2,4,2,1,3,2,1,0],-20776715550720000,by decide +kernel⟩,
   ⟨186624,[0,0,3,1,1,2,4,3,3,0,2,4,2,1,3,2,1,0],-16717688340480000,by decide +kernel⟩]

theorem join54 : run terminal (tail 13) [2,4,3,3,0,2,4,2,1,3,2,1,0] = 757511894083829760000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data54 (by decide +kernel)).trans (by decide +kernel)

private def data55 : List (Entry terminal (tail 13)) :=
  [⟨2592,[2,3,1,3,0,2,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-5184,[2,4,1,3,0,2,4,2,1,3,2,1,0],12839184645488640000,join50⟩,
   ⟨2592,[3,4,1,3,0,2,4,2,1,3,2,1,0],-359497170073681920000,join51⟩,
   ⟨-864,[2,1,3,3,0,2,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨2592,[1,4,3,3,0,2,4,2,1,3,2,1,0],-29958097506140160000,join53⟩,
   ⟨-1728,[2,4,3,3,0,2,4,2,1,3,2,1,0],757511894083829760000,join54⟩]

theorem join55 : run terminal (tail 9) [0,2,4,2,1,3,2,1,0] = -2385006939745969766400000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data55 (by decide +kernel)).trans (by decide +kernel)

private def data56 : List (Entry terminal (tail 22)) :=
  [⟨-3110400,[1,1,2,4,3,2,0,3,2,1,4,0,0,3,2,4,2,1,3,2,1,0],128563200,by decide +kernel⟩,
   ⟨-3110400,[3,1,2,4,3,2,0,3,2,1,4,0,0,3,2,4,2,1,3,2,1,0],-161740800,by decide +kernel⟩,
   ⟨1036800,[1,5,2,4,3,2,0,3,2,1,4,0,0,3,2,4,2,1,3,2,1,0],128563200,by decide +kernel⟩,
   ⟨1036800,[3,5,2,4,3,2,0,3,2,1,4,0,0,3,2,4,2,1,3,2,1,0],-161740800,by decide +kernel⟩,
   ⟨12441600,[1,1,2,5,3,2,0,3,2,1,4,0,0,3,2,4,2,1,3,2,1,0],149299200,by decide +kernel⟩,
   ⟨12441600,[3,1,2,5,3,2,0,3,2,1,4,0,0,3,2,4,2,1,3,2,1,0],-199065600,by decide +kernel⟩]

theorem join56 : run terminal (tail 18) [3,2,0,3,2,1,4,0,0,3,2,4,2,1,3,2,1,0] = -550376570880000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data56 (by decide +kernel)).trans (by decide +kernel)

private def data57 : List (Entry terminal (tail 18)) :=
  [⟨62208,[3,3,0,2,2,1,4,0,0,3,2,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-62208,[3,2,0,3,2,1,4,0,0,3,2,4,2,1,3,2,1,0],-550376570880000,join56⟩]

theorem join57 : run terminal (tail 13) [1,4,0,0,3,2,4,2,1,3,2,1,0] = 34237825721303040000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data57 (by decide +kernel)).trans (by decide +kernel)

private def data58 : List (Entry terminal (tail 18)) :=
  [⟨46656,[3,3,0,1,1,2,4,0,0,3,2,4,2,1,3,2,1,0],-7894463938560000,by decide +kernel⟩,
   ⟨-46656,[3,1,0,3,1,2,4,0,0,3,2,4,2,1,3,2,1,0],-3181864550400000,by decide +kernel⟩]

theorem join58 : run terminal (tail 13) [2,4,0,0,3,2,4,2,1,3,2,1,0] = -219871037053992960000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data58 (by decide +kernel)).trans (by decide +kernel)

private def data59 : List (Entry terminal (tail 18)) :=
  [⟨62208,[0,1,3,2,2,0,4,1,0,3,2,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-41472,[0,1,2,3,2,0,4,1,0,3,2,4,2,1,3,2,1,0],-1203948748800000,by decide +kernel⟩,
   ⟨-20736,[3,1,2,3,2,0,4,1,0,3,2,4,2,1,3,2,1,0],12314675773440000,by decide +kernel⟩]

theorem join59 : run terminal (tail 13) [0,4,1,0,3,2,4,2,1,3,2,1,0] = -205426954327818240000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data59 (by decide +kernel)).trans (by decide +kernel)

private def data60 : List (Entry terminal (tail 18)) :=
  [⟨41472,[0,1,3,0,0,2,4,1,0,3,2,4,2,1,3,2,1,0],-9631589990400000,by decide +kernel⟩,
   ⟨-41472,[3,1,0,3,0,2,4,1,0,3,2,4,2,1,3,2,1,0],-9012416348160000,by decide +kernel⟩]

theorem join60 : run terminal (tail 13) [2,4,1,0,3,2,4,2,1,3,2,1,0] = -25678369290977280000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data60 (by decide +kernel)).trans (by decide +kernel)

private def data61 : List (Entry terminal (tail 13)) :=
  [⟨1728,[2,1,0,0,3,2,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-5184,[1,4,0,0,3,2,4,2,1,3,2,1,0],34237825721303040000,join57⟩,
   ⟨3456,[2,4,0,0,3,2,4,2,1,3,2,1,0],-219871037053992960000,join58⟩,
   ⟨-1296,[2,0,1,0,3,2,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨2592,[0,4,1,0,3,2,4,2,1,3,2,1,0],-205426954327818240000,join59⟩,
   ⟨-1296,[2,4,1,0,3,2,4,2,1,3,2,1,0],-25678369290977280000,join60⟩]

theorem join61 : run terminal (tail 9) [3,2,4,2,1,3,2,1,0] = -1436550691614432952320000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data61 (by decide +kernel)).trans (by decide +kernel)

private def data62 : List (Entry terminal (tail 9)) :=
  [⟨-5184,[2,0,4,2,1,3,2,1,0],-2085494440336010772480000,join41⟩,
   ⟨5184,[3,0,4,2,1,3,2,1,0],-1630679163454221189120000,join49⟩,
   ⟨1728,[0,2,4,2,1,3,2,1,0],-2385006939745969766400000,join55⟩,
   ⟨-1728,[3,2,4,2,1,3,2,1,0],-1436550691614432952320000,join61⟩,
   ⟨5184,[2,0,2,4,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-5184,[3,0,2,4,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1728,[0,2,2,4,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨1728,[3,2,2,4,1,3,2,1,0],0,by decide +kernel⟩]

theorem join62 : run terminal (tail 5) [1,3,2,1,0] = 718829998583901585408000000 :=
  (assemble terminal ((tail 5).take 4) (tail 9) _ data62 (by decide +kernel)).trans (by decide +kernel)

private def data63 : List (Entry terminal (tail 21)) :=
  [⟨-149299200,[5,2,4,0,2,3,1,3,0,4,2,3,1,0,4,1,2,3,2,1,0],2239488000,by decide +kernel⟩,
   ⟨238878720,[0,0,4,2,2,3,1,3,0,4,2,3,1,0,4,1,2,3,2,1,0],4628275200,by decide +kernel⟩,
   ⟨-89579520,[5,0,4,2,2,3,1,3,0,4,2,3,1,0,4,1,2,3,2,1,0],4628275200,by decide +kernel⟩,
   ⟨-597196800,[0,0,5,2,2,3,1,3,0,4,2,3,1,0,4,1,2,3,2,1,0],6270566400,by decide +kernel⟩]

theorem join63 : run terminal (tail 16) [3,1,3,0,4,2,3,1,0,4,1,2,3,2,1,0] = -3388118170337280000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data63 (by decide +kernel)).trans (by decide +kernel)

private def data64 : List (Entry terminal (tail 21)) :=
  [⟨-66355200,[5,3,4,0,1,2,3,3,0,4,2,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨318504960,[0,0,4,3,1,2,3,3,0,4,2,3,1,0,4,1,2,3,2,1,0],3583180800,by decide +kernel⟩,
   ⟨-53084160,[5,0,4,3,1,2,3,3,0,4,2,3,1,0,4,1,2,3,2,1,0],3583180800,by decide +kernel⟩,
   ⟨-1194393600,[0,0,5,3,1,2,3,3,0,4,2,3,1,0,4,1,2,3,2,1,0],4628275200,by decide +kernel⟩]

theorem join64 : run terminal (tail 16) [2,3,3,0,4,2,3,1,0,4,1,2,3,2,1,0] = -4576931563438080000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data64 (by decide +kernel)).trans (by decide +kernel)

private def data65 : List (Entry terminal (tail 21)) :=
  [⟨-477757440,[0,3,4,2,2,0,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],-4628275200,by decide +kernel⟩,
   ⟨179159040,[5,3,4,2,2,0,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],-4628275200,by decide +kernel⟩,
   ⟨1194393600,[0,3,5,2,2,0,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],-5673369600,by decide +kernel⟩,
   ⟨1433272320,[0,2,4,3,2,0,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],-2388787200,by decide +kernel⟩,
   ⟨-238878720,[5,2,4,3,2,0,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],-2388787200,by decide +kernel⟩,
   ⟨-3583180800,[0,2,5,3,2,0,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],-3085516800,by decide +kernel⟩]

theorem join65 : run terminal (tail 16) [0,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0] = 2808571641200640000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data65 (by decide +kernel)).trans (by decide +kernel)

private def data66 : List (Entry terminal (tail 19)) :=
  [⟨-17280,[3,0,0,2,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨103680,[4,0,0,2,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],22789029888000,by decide +kernel⟩,
   ⟨-103680,[5,0,0,2,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-3456,[0,3,0,2,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨51840,[4,3,0,2,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-82944,[5,3,0,2,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],8599633920000,by decide +kernel⟩]

theorem join66 : run terminal (tail 16) [2,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0] = 1649478582927360000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data66 (by decide +kernel)).trans (by decide +kernel)

private def data67 : List (Entry terminal (tail 16)) :=
  [⟨-864,[2,1,3,0,4,2,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨1728,[3,1,3,0,4,2,3,1,0,4,1,2,3,2,1,0],-3388118170337280000,join63⟩,
   ⟨-864,[2,3,3,0,4,2,3,1,0,4,1,2,3,2,1,0],-4576931563438080000,join64⟩,
   ⟨-1728,[2,0,0,3,4,2,3,1,0,4,1,2,3,2,1,0],2020982768271360000,by decide +kernel⟩,
   ⟨864,[0,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],2808571641200640000,join65⟩,
   ⟨864,[2,1,0,3,4,2,3,1,0,4,1,2,3,2,1,0],1649478582927360000,join66⟩]

theorem join67 : run terminal (tail 12) [4,2,3,1,0,4,1,2,3,2,1,0] = -1540702157458636800000 :=
  (assemble terminal ((tail 12).take 4) (tail 16) _ data67 (by decide +kernel)).trans (by decide +kernel)

private def data68 : List (Entry terminal (tail 21)) :=
  [⟨99532800,[2,2,4,0,2,3,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0],-199065600,by decide +kernel⟩,
   ⟨-99532800,[5,2,4,0,2,3,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0],-199065600,by decide +kernel⟩,
   ⟨-298598400,[2,2,5,0,2,3,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨358318080,[0,0,4,2,2,3,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0],3085516800,by decide +kernel⟩,
   ⟨-59719680,[5,0,4,2,2,3,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0],3085516800,by decide +kernel⟩,
   ⟨-895795200,[0,0,5,2,2,3,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0],4180377600,by decide +kernel⟩]

theorem join68 : run terminal (tail 16) [3,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0] = -2823431808614400000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data68 (by decide +kernel)).trans (by decide +kernel)

private def data69 : List (Entry terminal (tail 21)) :=
  [⟨132710400,[2,2,4,0,1,3,2,2,0,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-132710400,[5,2,4,0,1,3,2,2,0,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-447897600,[2,2,5,0,1,3,2,2,0,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨477757440,[0,0,4,2,1,3,2,2,0,4,3,3,1,0,4,1,2,3,2,1,0],3284582400,by decide +kernel⟩,
   ⟨-79626240,[5,0,4,2,1,3,2,2,0,4,3,3,1,0,4,1,2,3,2,1,0],3284582400,by decide +kernel⟩,
   ⟨-1343692800,[0,0,5,2,1,3,2,2,0,4,3,3,1,0,4,1,2,3,2,1,0],4180377600,by decide +kernel⟩]

theorem join69 : run terminal (tail 16) [3,2,2,0,4,3,3,1,0,4,1,2,3,2,1,0] = -4309448549990400000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data69 (by decide +kernel)).trans (by decide +kernel)

private def data70 : List (Entry terminal (tail 21)) :=
  [⟨265420800,[2,2,4,0,1,3,0,0,2,4,3,3,1,0,4,1,2,3,2,1,0],-5076172800,by decide +kernel⟩,
   ⟨-265420800,[5,2,4,0,1,3,0,0,2,4,3,3,1,0,4,1,2,3,2,1,0],-5076172800,by decide +kernel⟩,
   ⟨-746496000,[2,2,5,0,1,3,0,0,2,4,3,3,1,0,4,1,2,3,2,1,0],-6370099200,by decide +kernel⟩,
   ⟨955514880,[0,0,4,2,1,3,0,0,2,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-159252480,[5,0,4,2,1,3,0,0,2,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2239488000,[0,0,5,2,1,3,0,0,2,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩]

theorem join70 : run terminal (tail 16) [3,0,0,2,4,3,3,1,0,4,1,2,3,2,1,0] = 4755253572403200000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data70 (by decide +kernel)).trans (by decide +kernel)

private def data71 : List (Entry terminal (tail 21)) :=
  [⟨298598400,[2,2,4,0,0,3,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0],-5275238400,by decide +kernel⟩,
   ⟨-298598400,[5,2,4,0,0,3,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0],-5275238400,by decide +kernel⟩,
   ⟨-895795200,[2,2,5,0,0,3,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0],-6370099200,by decide +kernel⟩,
   ⟨1074954240,[0,0,4,2,0,3,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0],-199065600,by decide +kernel⟩,
   ⟨-179159040,[5,0,4,2,0,3,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0],-199065600,by decide +kernel⟩,
   ⟨-2687385600,[0,0,5,2,0,3,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩]

theorem join71 : run terminal (tail 16) [3,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0] = 5527982277918720000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data71 (by decide +kernel)).trans (by decide +kernel)

private def data72 : List (Entry terminal (tail 16)) :=
  [⟨-5184,[2,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨10368,[3,1,2,0,4,3,3,1,0,4,1,2,3,2,1,0],-2823431808614400000,join68⟩,
   ⟨-5184,[3,2,2,0,4,3,3,1,0,4,1,2,3,2,1,0],-4309448549990400000,join69⟩,
   ⟨-5184,[3,0,0,2,4,3,3,1,0,4,1,2,3,2,1,0],4755253572403200000,join70⟩,
   ⟨1728,[0,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨3456,[3,1,0,2,4,3,3,1,0,4,1,2,3,2,1,0],5527982277918720000,join71⟩]

theorem join72 : run terminal (tail 12) [4,3,3,1,0,4,1,2,3,2,1,0] = -12479687475414958080000 :=
  (assemble terminal ((tail 12).take 4) (tail 16) _ data72 (by decide +kernel)).trans (by decide +kernel)

private def data73 : List (Entry terminal (tail 12)) :=
  [⟨72,[0,2,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨576,[3,2,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-648,[4,2,3,1,0,4,1,2,3,2,1,0],-1540702157458636800000,join67⟩,
   ⟨-108,[0,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-216,[2,3,3,1,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨324,[4,3,3,1,0,4,1,2,3,2,1,0],-12479687475414958080000,join72⟩]

theorem join73 : run terminal (tail 9) [1,0,4,1,2,3,2,1,0] = -3045043744001249771520000 :=
  (assemble terminal ((tail 9).take 3) (tail 12) _ data73 (by decide +kernel)).trans (by decide +kernel)

private def data74 : List (Entry terminal (tail 18)) :=
  [⟨-31104,[0,3,2,1,1,0,4,2,1,3,0,4,1,2,3,2,1,0],-10525951918080000,by decide +kernel⟩,
   ⟨-62208,[3,3,2,1,1,0,4,2,1,3,0,4,1,2,3,2,1,0],14240993771520000,by decide +kernel⟩,
   ⟨46656,[0,2,3,1,1,0,4,2,1,3,0,4,1,2,3,2,1,0],-5469367173120000,by decide +kernel⟩,
   ⟨46656,[2,2,3,1,1,0,4,2,1,3,0,4,1,2,3,2,1,0],12486668451840000,by decide +kernel⟩]

theorem join74 : run terminal (tail 13) [0,4,2,1,3,0,4,1,2,3,2,1,0] = -231105323618795520000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data74 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
