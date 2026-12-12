import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks7

namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data136 : List (Entry terminal (tail 21)) :=
  [⟨38880,[1,2,1,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-51840,[2,2,1,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],2239488000,by decide +kernel⟩,
   ⟨12960,[3,2,1,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-34560,[1,1,2,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-33592320000,by decide +kernel⟩,
   ⟨46080,[2,1,2,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-23887872000,by decide +kernel⟩,
   ⟨-11520,[3,1,2,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-14929920000,by decide +kernel⟩,
   ⟨-43200,[1,1,5,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨57600,[2,1,5,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],2985984000,by decide +kernel⟩,
   ⟨-14400,[3,1,5,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],11943936000,by decide +kernel⟩,
   ⟨64800,[1,2,5,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-86400,[2,2,5,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-2239488000,by decide +kernel⟩,
   ⟨21600,[3,2,5,0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join136 : run terminal (tail 18) [0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0] = 309586821120000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data136 (by decide +kernel)).trans (by decide +kernel)

private def data137 : List (Entry terminal (tail 18)) :=
  [⟨-1728,[0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],257989017600000,join135⟩,
   ⟨2304,[1,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],77396705280000,by decide +kernel⟩,
   ⟨-576,[2,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],154793410560000,by decide +kernel⟩,
   ⟨1152,[0,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],309586821120000,join136⟩,
   ⟨-1728,[1,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨576,[2,4,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],386983526400000,by decide +kernel⟩]

theorem join137 : run terminal (tail 16) [5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0] = -178322008965120000 :=
  (assemble terminal ((tail 16).take 2) (tail 18) _ data137 (by decide +kernel)).trans (by decide +kernel)

private def data138 : List (Entry terminal (tail 21)) :=
  [⟨1728,[1,1,5,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],4478976000,by decide +kernel⟩,
   ⟨-2304,[2,1,5,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],7464960000,by decide +kernel⟩,
   ⟨576,[3,1,5,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],16422912000,by decide +kernel⟩,
   ⟨-648,[1,2,5,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨864,[2,2,5,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],31352832000,by decide +kernel⟩,
   ⟨-216,[3,2,5,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],53747712000,by decide +kernel⟩]

theorem join138 : run terminal (tail 19) [5,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0] = 3869835264000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data138 (by decide +kernel)).trans (by decide +kernel)

private def data139 : List (Entry terminal (tail 21)) :=
  [⟨720,[0,0,5,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨-1080,[2,0,5,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨360,[3,0,5,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-144,[0,2,5,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨216,[2,2,5,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],40310784000,by decide +kernel⟩,
   ⟨-72,[3,2,5,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],67184640000,by decide +kernel⟩]

theorem join139 : run terminal (tail 19) [5,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0] = 14511882240000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data139 (by decide +kernel)).trans (by decide +kernel)

private def data140 : List (Entry terminal (tail 21)) :=
  [⟨2880,[0,0,5,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],20155392000,by decide +kernel⟩,
   ⟨-3240,[1,0,5,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨360,[3,0,5,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1536,[0,1,5,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],26127360000,by decide +kernel⟩,
   ⟨1728,[1,1,5,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],11197440000,by decide +kernel⟩,
   ⟨-192,[3,1,5,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],26127360000,by decide +kernel⟩]

theorem join140 : run terminal (tail 19) [5,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0] = 32248627200000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data140 (by decide +kernel)).trans (by decide +kernel)

private def data141 : List (Entry terminal (tail 19)) :=
  [⟨-57600,[2,1,0,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],3869835264000,by decide +kernel⟩,
   ⟨-28800,[5,1,0,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],6772211712000,by decide +kernel⟩,
   ⟨64800,[1,2,0,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],1289945088000,by decide +kernel⟩,
   ⟨21600,[5,2,0,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],5159780352000,by decide +kernel⟩,
   ⟨-25920,[1,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨46080,[2,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨14400,[5,0,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],3869835264000,join138⟩,
   ⟨-34560,[2,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-17280,[5,1,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],14511882240000,join139⟩,
   ⟨12960,[1,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨4320,[5,2,4,5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],32248627200000,join140⟩]

theorem join141 : run terminal (tail 16) [5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0] = -278628139008000000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data141 (by decide +kernel)).trans (by decide +kernel)

private def data142 : List (Entry terminal (tail 21)) :=
  [⟨-59719680,[1,2,1,0,4,3,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨79626240,[2,2,1,0,4,3,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-19906560,[3,2,1,0,4,3,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨59719680,[1,1,2,0,4,3,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],-78382080000,by decide +kernel⟩,
   ⟨-79626240,[2,1,2,0,4,3,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],-71663616000,by decide +kernel⟩,
   ⟨19906560,[3,1,2,0,4,3,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],-62705664000,by decide +kernel⟩]

theorem join142 : run terminal (tail 16) [3,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0] = -222902511206400000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data142 (by decide +kernel)).trans (by decide +kernel)

private def data143 : List (Entry terminal (tail 21)) :=
  [⟨-29859840,[1,2,1,0,3,4,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨29859840,[2,2,1,0,3,4,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],1866240000,by decide +kernel⟩,
   ⟨29859840,[1,1,2,0,3,4,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],-67184640000,by decide +kernel⟩,
   ⟨-29859840,[2,1,2,0,3,4,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],-59719680000,by decide +kernel⟩]

theorem join143 : run terminal (tail 16) [4,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0] = -167176883404800000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data143 (by decide +kernel)).trans (by decide +kernel)

private def data144 : List (Entry terminal (tail 16)) :=
  [⟨-129600,[3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-297203348275200000,join134⟩,
   ⟨216000,[5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-178322008965120000,join137⟩,
   ⟨-86400,[5,3,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-278628139008000000,join141⟩,
   ⟨691200,[3,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],-222902511206400000,join142⟩,
   ⟨-921600,[4,0,5,2,3,2,1,0,0,1,3,4,3,2,1,0],-167176883404800000,join143⟩,
   ⟨230400,[4,3,5,2,3,2,1,0,0,1,3,4,3,2,1,0],-167176883404800000,by decide +kernel⟩]

theorem join144 : run terminal (tail 13) [2,3,2,1,0,0,1,3,4,3,2,1,0] = -14444082726174720000000 :=
  (assemble terminal ((tail 13).take 3) (tail 16) _ data144 (by decide +kernel)).trans (by decide +kernel)

private def data145 : List (Entry terminal (tail 21)) :=
  [⟨8640,[1,2,1,0,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8640,[2,2,1,0,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],2985984000,by decide +kernel⟩,
   ⟨-86400,[1,1,5,0,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨86400,[2,1,5,0,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨129600,[1,2,5,0,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-129600,[2,2,5,0,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join145 : run terminal (tail 18) [0,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0] = 361184624640000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data145 (by decide +kernel)).trans (by decide +kernel)

private def data146 : List (Entry terminal (tail 18)) :=
  [⟨103680,[0,2,3,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],515978035200000,by decide +kernel⟩,
   ⟨-103680,[1,2,3,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],-154793410560000,by decide +kernel⟩,
   ⟨-518400,[0,2,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],386983526400000,by decide +kernel⟩,
   ⟨518400,[1,2,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨518400,[0,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],361184624640000,join145⟩,
   ⟨-691200,[1,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨172800,[2,3,5,0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],464380231680000,by decide +kernel⟩]

theorem join146 : run terminal (tail 15) [0,2,4,3,2,1,0,0,1,3,4,3,2,1,0] = -24073471210291200000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data146 (by decide +kernel)).trans (by decide +kernel)

private def data147 : List (Entry terminal (tail 21)) :=
  [⟨8640,[0,0,1,2,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨-8640,[1,0,1,2,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨129600,[0,0,5,2,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨-129600,[1,0,5,2,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-51840,[0,1,5,2,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨51840,[1,1,5,2,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join147 : run terminal (tail 18) [2,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0] = 1006157168640000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data147 (by decide +kernel)).trans (by decide +kernel)

private def data148 : List (Entry terminal (tail 18)) :=
  [⟨34560,[1,0,3,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],515978035200000,by decide +kernel⟩,
   ⟨-34560,[2,0,3,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],-154793410560000,by decide +kernel⟩,
   ⟨-172800,[1,0,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],386983526400000,by decide +kernel⟩,
   ⟨172800,[2,0,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨103680,[0,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-138240,[1,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],386983526400000,by decide +kernel⟩,
   ⟨34560,[2,3,5,2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],1006157168640000,join147⟩]

theorem join148 : run terminal (tail 15) [2,2,4,3,2,1,0,0,1,3,4,3,2,1,0] = -62412703137792000000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data148 (by decide +kernel)).trans (by decide +kernel)

private def data149 : List (Entry terminal (tail 19)) :=
  [⟨-20736000,[5,1,0,5,3,2,4,3,2,1,0,0,1,3,4,3,2,1,0],6772211712000,by decide +kernel⟩,
   ⟨5184000,[1,2,0,5,3,2,4,3,2,1,0,0,1,3,4,3,2,1,0],1289945088000,by decide +kernel⟩,
   ⟨15552000,[5,2,0,5,3,2,4,3,2,1,0,0,1,3,4,3,2,1,0],5159780352000,by decide +kernel⟩,
   ⟨-3110400,[1,0,2,5,3,2,4,3,2,1,0,0,1,3,4,3,2,1,0],644972544000,by decide +kernel⟩,
   ⟨15552000,[5,0,2,5,3,2,4,3,2,1,0,0,1,3,4,3,2,1,0],644972544000,by decide +kernel⟩,
   ⟨-12441600,[5,1,2,5,3,2,4,3,2,1,0,0,1,3,4,3,2,1,0],2902376448000,by decide +kernel⟩]

theorem join149 : run terminal (tail 15) [3,2,4,3,2,1,0,0,1,3,4,3,2,1,0] = -81582319101542400000 :=
  (assemble terminal ((tail 15).take 4) (tail 19) _ data149 (by decide +kernel)).trans (by decide +kernel)

private def data150 : List (Entry terminal (tail 19)) :=
  [⟨-24883200,[1,0,3,2,0,5,4,3,2,1,0,0,1,3,4,3,2,1,0],-752467968000,by decide +kernel⟩,
   ⟨49766400,[2,0,3,2,0,5,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-33177600,[2,1,3,2,0,5,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨8294400,[1,2,3,2,0,5,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨24883200,[1,0,2,3,0,5,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-49766400,[2,0,2,3,0,5,4,3,2,1,0,0,1,3,4,3,2,1,0],376233984000,by decide +kernel⟩,
   ⟨24883200,[2,1,2,3,0,5,4,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join150 : run terminal (tail 15) [0,5,4,3,2,1,0,0,1,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 15).take 4) (tail 19) _ data150 (by decide +kernel)).trans (by decide +kernel)

private def data151 : List (Entry terminal (tail 15)) :=
  [⟨-160,[0,2,4,3,2,1,0,0,1,3,4,3,2,1,0],-24073471210291200000,join146⟩,
   ⟨240,[2,2,4,3,2,1,0,0,1,3,4,3,2,1,0],-62412703137792000000,join148⟩,
   ⟨-80,[3,2,4,3,2,1,0,0,1,3,4,3,2,1,0],-81582319101542400000,join149⟩,
   ⟨-1280,[0,5,4,3,2,1,0,0,1,3,4,3,2,1,0],0,join150⟩,
   ⟨1920,[2,5,4,3,2,1,0,0,1,3,4,3,2,1,0],-6241270313779200000,by decide +kernel⟩,
   ⟨-640,[3,5,4,3,2,1,0,0,1,3,4,3,2,1,0],-9361905470668800000,by decide +kernel⟩]

theorem join151 : run terminal (tail 13) [4,3,2,1,0,0,1,3,4,3,2,1,0] = -10592327332528128000000 :=
  (assemble terminal ((tail 13).take 2) (tail 15) _ data151 (by decide +kernel)).trans (by decide +kernel)

private def data152 : List (Entry terminal (tail 19)) :=
  [⟨34560,[1,0,4,2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-1612431360000,by decide +kernel⟩,
   ⟨-69120,[3,0,4,2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-57600,[5,0,4,2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨51840,[3,1,4,2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨51840,[5,1,4,2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8640,[1,3,4,2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2880,[5,3,4,2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join152 : run terminal (tail 16) [2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0] = -148601674137600000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data152 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
