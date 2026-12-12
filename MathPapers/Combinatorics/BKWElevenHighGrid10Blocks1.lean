import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks0

namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data17 : List (Entry terminal (tail 21)) :=
  [⟨-1036800,[2,0,5,1,0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1036800,[3,0,5,1,0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-5225472000,by decide +kernel⟩,
   ⟨311040,[1,0,1,3,0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-311040,[2,0,1,3,0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1555200,[1,0,5,3,0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1555200,[2,0,5,3,0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-829440,[1,1,5,3,0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],5971968000,by decide +kernel⟩,
   ⟨829440,[2,1,5,3,0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],11197440000,by decide +kernel⟩]

theorem join17 : run terminal (tail 17) [0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0] = -1083553873920000 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data17 (by decide +kernel)).trans (by decide +kernel)

private def data18 : List (Entry terminal (tail 21)) :=
  [⟨-691200,[1,1,5,0,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],2985984000,by decide +kernel⟩,
   ⟨691200,[3,1,5,0,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨345600,[0,0,5,1,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],5225472000,by decide +kernel⟩,
   ⟨-345600,[3,0,5,1,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],5225472000,by decide +kernel⟩,
   ⟨103680,[0,0,1,3,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-2239488000,by decide +kernel⟩,
   ⟨-103680,[1,0,1,3,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨518400,[0,0,5,3,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],15676416000,by decide +kernel⟩,
   ⟨-518400,[1,0,5,3,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-276480,[0,1,5,3,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],22394880000,by decide +kernel⟩,
   ⟨276480,[1,1,5,3,2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],11943936000,by decide +kernel⟩]

theorem join18 : run terminal (tail 17) [2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0] = 12228679434240000 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data18 (by decide +kernel)).trans (by decide +kernel)

private def data19 : List (Entry terminal (tail 17)) :=
  [⟨7680,[3,2,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-13621820129280000,join11⟩,
   ⟨-57600,[2,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-3095868211200000,join12⟩,
   ⟨38400,[3,5,0,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-1083553873920000,join13⟩,
   ⟨28800,[0,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-3095868211200000,join14⟩,
   ⟨-11520,[3,5,2,3,4,2,0,2,1,3,0,1,4,3,2,1,0],12228679434240000,join15⟩,
   ⟨-1920,[0,2,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-13621820129280000,join16⟩,
   ⟨-9600,[0,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],-1083553873920000,join17⟩,
   ⟨5760,[2,5,3,3,4,2,0,2,1,3,0,1,4,3,2,1,0],12228679434240000,join18⟩]

theorem join19 : run terminal (tail 14) [3,4,2,0,2,1,3,0,1,4,3,2,1,0] = -90944224572211200000 :=
  (assemble terminal ((tail 14).take 3) (tail 17) _ data19 (by decide +kernel)).trans (by decide +kernel)

private def data20 : List (Entry terminal (tail 18)) :=
  [⟨-552960,[0,3,2,0,5,4,2,0,2,1,3,0,1,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨552960,[1,3,2,0,5,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨552960,[0,2,3,0,5,4,2,0,2,1,3,0,1,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨-414720,[1,2,3,0,5,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-138240,[3,2,3,0,5,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-207360,[1,0,3,2,5,4,2,0,2,1,3,0,1,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨207360,[3,0,3,2,5,4,2,0,2,1,3,0,1,4,3,2,1,0],-77396705280000,by decide +kernel⟩,
   ⟨69120,[1,0,2,3,5,4,2,0,2,1,3,0,1,4,3,2,1,0],464380231680000,by decide +kernel⟩,
   ⟨-69120,[3,0,2,3,5,4,2,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join20 : run terminal (tail 14) [5,4,2,0,2,1,3,0,1,4,3,2,1,0] = -32097961613721600000 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data20 (by decide +kernel)).trans (by decide +kernel)

private def data21 : List (Entry terminal (tail 21)) :=
  [⟨-864,[1,1,5,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-31352832000,by decide +kernel⟩,
   ⟨1152,[2,1,5,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-17915904000,by decide +kernel⟩,
   ⟨-288,[3,1,5,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1296,[1,2,5,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-10450944000,by decide +kernel⟩,
   ⟨-1728,[2,2,5,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-5971968000,by decide +kernel⟩,
   ⟨432,[3,2,5,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join21 : run terminal (tail 19) [5,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = 3224862720000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data21 (by decide +kernel)).trans (by decide +kernel)

private def data22 : List (Entry terminal (tail 19)) :=
  [⟨4320,[1,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],1074954240000,by decide +kernel⟩,
   ⟨-7680,[2,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨-2400,[5,0,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],3224862720000,join21⟩,
   ⟨5760,[2,1,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2880,[5,1,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2160,[1,2,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-720,[5,2,4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join22 : run terminal (tail 17) [4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = -15479341056000000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data22 (by decide +kernel)).trans (by decide +kernel)

private def data23 : List (Entry terminal (tail 19)) :=
  [⟨3240,[1,0,3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],1289945088000,by decide +kernel⟩,
   ⟨-5760,[2,0,3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],1719926784000,by decide +kernel⟩,
   ⟨-1800,[5,0,3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],3009871872000,by decide +kernel⟩,
   ⟨3840,[2,1,3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1920,[5,1,3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],2257403904000,by decide +kernel⟩,
   ⟨-1080,[1,2,3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-360,[5,2,3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],6019743744000,by decide +kernel⟩]

theorem join23 : run terminal (tail 17) [3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = -8978017812480000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data23 (by decide +kernel)).trans (by decide +kernel)

private def data24 : List (Entry terminal (tail 21)) :=
  [⟨-864,[1,1,5,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1152,[2,1,5,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],5971968000,by decide +kernel⟩,
   ⟨-288,[3,1,5,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨1296,[1,2,5,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1728,[2,2,5,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨432,[3,2,5,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],10450944000,by decide +kernel⟩]

theorem join24 : run terminal (tail 19) [5,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = 4514807808000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data24 (by decide +kernel)).trans (by decide +kernel)

private def data25 : List (Entry terminal (tail 19)) :=
  [⟨4320,[1,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],1934917632000,by decide +kernel⟩,
   ⟨-7680,[2,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],1934917632000,by decide +kernel⟩,
   ⟨-2400,[5,0,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],4514807808000,join24⟩,
   ⟨5760,[2,1,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2880,[5,1,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],6772211712000,by decide +kernel⟩,
   ⟨-2160,[1,2,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-720,[5,2,4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],15049359360000,by decide +kernel⟩]

theorem join25 : run terminal (tail 17) [4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = -8668430991360000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data25 (by decide +kernel)).trans (by decide +kernel)

private def data26 : List (Entry terminal (tail 20)) :=
  [⟨138240,[0,2,1,0,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-71663616000,by decide +kernel⟩,
   ⟨172800,[0,5,1,0,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-31352832000,by decide +kernel⟩,
   ⟨-34560,[2,5,1,0,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],62705664000,by decide +kernel⟩,
   ⟨-155520,[0,1,2,0,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-26873856000,by decide +kernel⟩,
   ⟨-259200,[0,5,2,0,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨138240,[1,5,2,0,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],31352832000,by decide +kernel⟩]

theorem join26 : run terminal (tail 17) [0,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = -8978017812480000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data26 (by decide +kernel)).trans (by decide +kernel)

private def data27 : List (Entry terminal (tail 21)) :=
  [⟨1728,[1,1,5,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨-2304,[2,1,5,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],14929920000,by decide +kernel⟩,
   ⟨576,[3,1,5,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],32845824000,by decide +kernel⟩,
   ⟨-648,[1,2,5,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨864,[2,2,5,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],44789760000,by decide +kernel⟩,
   ⟨-216,[3,2,5,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],77635584000,by decide +kernel⟩]

theorem join27 : run terminal (tail 19) [5,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = 4514807808000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data27 (by decide +kernel)).trans (by decide +kernel)

private def data28 : List (Entry terminal (tail 21)) :=
  [⟨720,[0,0,5,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],15676416000,by decide +kernel⟩,
   ⟨-1080,[2,0,5,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨360,[3,0,5,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],15676416000,by decide +kernel⟩,
   ⟨-144,[0,2,5,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],35831808000,by decide +kernel⟩,
   ⟨216,[2,2,5,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],55987200000,by decide +kernel⟩,
   ⟨-72,[3,2,5,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],96297984000,by decide +kernel⟩]

theorem join28 : run terminal (tail 19) [5,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = 16930529280000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data28 (by decide +kernel)).trans (by decide +kernel)

private def data29 : List (Entry terminal (tail 21)) :=
  [⟨2880,[0,0,5,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],20901888000,by decide +kernel⟩,
   ⟨-3240,[1,0,5,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨360,[3,0,5,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],20901888000,by decide +kernel⟩,
   ⟨-1536,[0,1,5,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],29859840000,by decide +kernel⟩,
   ⟨1728,[1,1,5,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],14929920000,by decide +kernel⟩,
   ⟨-192,[3,1,5,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],52254720000,by decide +kernel⟩]

theorem join29 : run terminal (tail 19) [5,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = 37623398400000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data29 (by decide +kernel)).trans (by decide +kernel)

private def data30 : List (Entry terminal (tail 19)) :=
  [⟨4320,[1,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-7680,[2,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2400,[5,0,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],4514807808000,join27⟩,
   ⟨5760,[2,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2880,[5,1,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],16930529280000,join28⟩,
   ⟨-2160,[1,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-720,[5,2,4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],37623398400000,join29⟩]

theorem join30 : run terminal (tail 17) [4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0] = 10835538739200000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data30 (by decide +kernel)).trans (by decide +kernel)

private def data31 : List (Entry terminal (tail 17)) :=
  [⟨8640,[4,3,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-15479341056000000,join22⟩,
   ⟨-28800,[3,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-8978017812480000,join23⟩,
   ⟨14400,[4,5,0,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-8668430991360000,join25⟩,
   ⟨7200,[0,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],-8978017812480000,join26⟩,
   ⟨-1440,[4,5,3,4,2,3,0,2,1,3,0,1,4,3,2,1,0],10835538739200000,join30⟩]

theorem join31 : run terminal (tail 14) [4,2,3,0,2,1,3,0,1,4,3,2,1,0] = -80244904034304000000 :=
  (assemble terminal ((tail 14).take 3) (tail 17) _ data31 (by decide +kernel)).trans (by decide +kernel)

private def data32 : List (Entry terminal (tail 21)) :=
  [⟨51840,[1,2,1,0,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],-94058496000,by decide +kernel⟩,
   ⟨-69120,[2,2,1,0,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],-89579520000,by decide +kernel⟩,
   ⟨17280,[3,2,1,0,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],-83607552000,by decide +kernel⟩,
   ⟨-51840,[1,1,2,0,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],-156764160000,by decide +kernel⟩,
   ⟨69120,[2,1,2,0,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],-143327232000,by decide +kernel⟩,
   ⟨-17280,[3,1,2,0,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],-125411328000,by decide +kernel⟩]

theorem join32 : run terminal (tail 18) [0,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0] = 257989017600000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data32 (by decide +kernel)).trans (by decide +kernel)

private def data33 : List (Entry terminal (tail 18)) :=
  [⟨-829440,[0,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],257989017600000,join32⟩,
   ⟨1244160,[1,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-414720,[2,4,3,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨829440,[0,3,4,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],257989017600000,by decide +kernel⟩,
   ⟨-1105920,[1,3,4,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨276480,[2,3,4,0,5,2,3,0,2,1,3,0,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-138240,[1,0,4,3,5,2,3,0,2,1,3,0,1,4,3,2,1,0],580475289600000,by decide +kernel⟩,
   ⟨138240,[2,0,4,3,5,2,3,0,2,1,3,0,1,4,3,2,1,0],193491763200000,by decide +kernel⟩]

theorem join33 : run terminal (tail 14) [5,2,3,0,2,1,3,0,1,4,3,2,1,0] = -53496602689536000000 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data33 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
