import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks6

namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data119 : List (Entry terminal (tail 18)) :=
  [⟨-829440,[0,3,2,0,5,4,3,0,1,2,1,0,3,4,3,2,1,0],90296156160000,by decide +kernel⟩,
   ⟨1105920,[1,3,2,0,5,4,3,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-276480,[2,3,2,0,5,4,3,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨829440,[0,2,3,0,5,4,3,0,1,2,1,0,3,4,3,2,1,0],90296156160000,by decide +kernel⟩,
   ⟨-829440,[1,2,3,0,5,4,3,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-414720,[1,0,3,2,5,4,3,0,1,2,1,0,3,4,3,2,1,0],90296156160000,by decide +kernel⟩,
   ⟨414720,[2,0,3,2,5,4,3,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨138240,[1,0,2,3,5,4,3,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-138240,[2,0,2,3,5,4,3,0,1,2,1,0,3,4,3,2,1,0],-135444234240000,by decide +kernel⟩]

theorem join119 : run terminal (tail 14) [5,4,3,0,1,2,1,0,3,4,3,2,1,0] = -18723810941337600000 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data119 (by decide +kernel)).trans (by decide +kernel)

private def data120 : List (Entry terminal (tail 14)) :=
  [⟨7464960,[4,3,1,0,1,2,1,0,3,4,3,2,1,0],-45472112286105600000,join115⟩,
   ⟨-19906560,[5,3,1,0,1,2,1,0,3,4,3,2,1,0],-21398641075814400000,join117⟩,
   ⟨14929920,[5,4,1,0,1,2,1,0,3,4,3,2,1,0],-13374150672384000000,join118⟩,
   ⟨-2488320,[5,4,3,0,1,2,1,0,3,4,3,2,1,0],-18723810941337600000,join119⟩]

theorem join120 : run terminal (tail 9) [2,1,0,3,4,3,2,1,0] = -66558333202213109760000000 :=
  (assemble terminal ((tail 9).take 5) (tail 14) _ data120 (by decide +kernel)).trans (by decide +kernel)

private def data121 : List (Entry terminal (tail 21)) :=
  [⟨-432,[1,1,5,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-33592320000,by decide +kernel⟩,
   ⟨576,[2,1,5,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-23887872000,by decide +kernel⟩,
   ⟨-144,[3,1,5,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-14929920000,by decide +kernel⟩,
   ⟨648,[1,3,5,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],20155392000,by decide +kernel⟩,
   ⟨-864,[2,3,5,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨216,[3,3,5,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],8957952000,by decide +kernel⟩]

theorem join121 : run terminal (tail 19) [5,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = 2418647040000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data121 (by decide +kernel)).trans (by decide +kernel)

private def data122 : List (Entry terminal (tail 19)) :=
  [⟨34560,[1,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-806215680000,by decide +kernel⟩,
   ⟨-69120,[3,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],806215680000,by decide +kernel⟩,
   ⟨-57600,[5,0,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],2418647040000,join121⟩,
   ⟨51840,[3,1,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨51840,[5,1,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8640,[1,3,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2880,[5,3,4,2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join122 : run terminal (tail 16) [2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = -222902511206400000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data122 (by decide +kernel)).trans (by decide +kernel)

private def data123 : List (Entry terminal (tail 21)) :=
  [⟨9720,[1,3,1,0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨-9720,[3,3,1,0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],47775744000,by decide +kernel⟩,
   ⟨-6480,[1,1,3,0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-35831808000,by decide +kernel⟩,
   ⟨6480,[3,1,3,0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-23887872000,by decide +kernel⟩,
   ⟨-10800,[1,1,5,0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨10800,[3,1,5,0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨16200,[1,3,5,0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-16200,[3,3,5,0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join123 : run terminal (tail 18) [0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = 232190115840000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data123 (by decide +kernel)).trans (by decide +kernel)

private def data124 : List (Entry terminal (tail 21)) :=
  [⟨29160,[1,3,1,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],35831808000,by decide +kernel⟩,
   ⟨-38880,[2,3,1,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],33592320000,by decide +kernel⟩,
   ⟨9720,[3,3,1,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨-19440,[1,1,3,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-17915904000,by decide +kernel⟩,
   ⟨25920,[2,1,3,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨-6480,[3,1,3,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-32400,[1,1,5,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨43200,[2,1,5,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],2985984000,by decide +kernel⟩,
   ⟨-10800,[3,1,5,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],11943936000,by decide +kernel⟩,
   ⟨48600,[1,3,5,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-64800,[2,3,5,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-2239488000,by decide +kernel⟩,
   ⟨16200,[3,3,5,0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join124 : run terminal (tail 18) [0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = 232190115840000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data124 (by decide +kernel)).trans (by decide +kernel)

private def data125 : List (Entry terminal (tail 18)) :=
  [⟨-576,[0,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],232190115840000,join123⟩,
   ⟨432,[1,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨144,[3,2,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],154793410560000,by decide +kernel⟩,
   ⟨384,[0,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],232190115840000,join124⟩,
   ⟨-432,[1,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨48,[3,4,5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],696570347520000,by decide +kernel⟩]

theorem join125 : run terminal (tail 16) [5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = -89161004482560000 :=
  (assemble terminal ((tail 16).take 2) (tail 18) _ data125 (by decide +kernel)).trans (by decide +kernel)

private def data126 : List (Entry terminal (tail 21)) :=
  [⟨432,[1,1,5,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-576,[2,1,5,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-2239488000,by decide +kernel⟩,
   ⟨144,[3,1,5,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨216,[1,3,5,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨-288,[2,3,5,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],31352832000,by decide +kernel⟩,
   ⟨72,[3,3,5,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],53747712000,by decide +kernel⟩]

theorem join126 : run terminal (tail 19) [5,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data126 (by decide +kernel)).trans (by decide +kernel)

private def data127 : List (Entry terminal (tail 21)) :=
  [⟨320,[0,0,5,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨-480,[2,0,5,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨160,[3,0,5,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨64,[0,3,5,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨-96,[2,3,5,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],40310784000,by decide +kernel⟩,
   ⟨32,[3,3,5,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],67184640000,by decide +kernel⟩]

theorem join127 : run terminal (tail 19) [5,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = 6449725440000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data127 (by decide +kernel)).trans (by decide +kernel)

private def data128 : List (Entry terminal (tail 21)) :=
  [⟨2880,[0,0,5,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨-4320,[1,0,5,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1440,[2,0,5,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨-1152,[0,1,5,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨1728,[1,1,5,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-576,[2,1,5,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-8957952000,by decide +kernel⟩]

theorem join128 : run terminal (tail 19) [5,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = 38698352640000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data128 (by decide +kernel)).trans (by decide +kernel)

private def data129 : List (Entry terminal (tail 19)) :=
  [⟨-21600,[3,1,0,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],1719926784000,by decide +kernel⟩,
   ⟨-21600,[5,1,0,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],1289945088000,by decide +kernel⟩,
   ⟨32400,[1,3,0,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-859963392000,by decide +kernel⟩,
   ⟨10800,[5,3,0,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8640,[1,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨17280,[3,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨14400,[5,0,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,join126⟩,
   ⟨-12960,[3,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-12960,[5,1,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],6449725440000,join127⟩,
   ⟨2160,[1,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨720,[5,3,4,5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],38698352640000,join128⟩]

theorem join129 : run terminal (tail 16) [5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0] = -148601674137600000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data129 (by decide +kernel)).trans (by decide +kernel)

private def data130 : List (Entry terminal (tail 21)) :=
  [⟨-29859840,[1,3,1,0,4,2,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],109734912000,by decide +kernel⟩,
   ⟨39813120,[2,3,1,0,4,2,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],107495424000,by decide +kernel⟩,
   ⟨-9953280,[3,3,1,0,4,2,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],104509440000,by decide +kernel⟩,
   ⟨29859840,[1,1,3,0,4,2,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],-78382080000,by decide +kernel⟩,
   ⟨-39813120,[2,1,3,0,4,2,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],-71663616000,by decide +kernel⟩,
   ⟨9953280,[3,1,3,0,4,2,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],-62705664000,by decide +kernel⟩]

theorem join130 : run terminal (tail 16) [2,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0] = -148601674137600000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data130 (by decide +kernel)).trans (by decide +kernel)

private def data131 : List (Entry terminal (tail 21)) :=
  [⟨-4976640,[1,3,1,0,2,4,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],78382080000,by decide +kernel⟩,
   ⟨4976640,[3,3,1,0,2,4,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],74649600000,by decide +kernel⟩,
   ⟨4976640,[1,1,3,0,2,4,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],-55987200000,by decide +kernel⟩,
   ⟨-4976640,[3,1,3,0,2,4,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],-44789760000,by decide +kernel⟩]

theorem join131 : run terminal (tail 16) [4,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0] = -74300837068800000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data131 (by decide +kernel)).trans (by decide +kernel)

private def data132 : List (Entry terminal (tail 16)) :=
  [⟨-86400,[2,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-222902511206400000,join122⟩,
   ⟨216000,[5,0,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-89161004482560000,join125⟩,
   ⟨-129600,[5,2,4,3,2,2,1,0,0,1,3,4,3,2,1,0],-148601674137600000,join129⟩,
   ⟨345600,[2,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],-148601674137600000,join130⟩,
   ⟨-691200,[4,0,5,3,2,2,1,0,0,1,3,4,3,2,1,0],-74300837068800000,join131⟩,
   ⟨345600,[4,2,5,3,2,2,1,0,0,1,3,4,3,2,1,0],-74300837068800000,by decide +kernel⟩]

theorem join132 : run terminal (tail 13) [3,2,2,1,0,0,1,3,4,3,2,1,0] = -6419592322744320000000 :=
  (assemble terminal ((tail 13).take 3) (tail 16) _ data132 (by decide +kernel)).trans (by decide +kernel)

private def data133 : List (Entry terminal (tail 18)) :=
  [⟨-265420800,[0,3,2,0,5,4,2,2,1,0,0,1,3,4,3,2,1,0],116095057920000,by decide +kernel⟩,
   ⟨265420800,[1,3,2,0,5,4,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨265420800,[0,2,3,0,5,4,2,2,1,0,0,1,3,4,3,2,1,0],116095057920000,by decide +kernel⟩,
   ⟨-199065600,[1,2,3,0,5,4,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-66355200,[3,2,3,0,5,4,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-99532800,[1,0,3,2,5,4,2,2,1,0,0,1,3,4,3,2,1,0],154793410560000,by decide +kernel⟩,
   ⟨99532800,[3,0,3,2,5,4,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨33177600,[1,0,2,3,5,4,2,2,1,0,0,1,3,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨-33177600,[3,0,2,3,5,4,2,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join133 : run terminal (tail 13) [4,2,2,1,0,0,1,3,4,3,2,1,0] = -7703510787293184000000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data133 (by decide +kernel)).trans (by decide +kernel)

private def data134 : List (Entry terminal (tail 19)) :=
  [⟨103680,[1,0,4,3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-184320,[2,0,4,3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],806215680000,by decide +kernel⟩,
   ⟨-57600,[5,0,4,3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],2579890176000,by decide +kernel⟩,
   ⟨138240,[2,1,4,3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨69120,[5,1,4,3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-51840,[1,2,4,3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-17280,[5,2,4,3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join134 : run terminal (tail 16) [3,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0] = -297203348275200000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data134 (by decide +kernel)).trans (by decide +kernel)

private def data135 : List (Entry terminal (tail 21)) :=
  [⟨25920,[1,2,1,0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-25920,[2,2,1,0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],2985984000,by decide +kernel⟩,
   ⟨-23040,[1,1,2,0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-44789760000,by decide +kernel⟩,
   ⟨23040,[2,1,2,0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-35831808000,by decide +kernel⟩,
   ⟨-28800,[1,1,5,0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨28800,[2,1,5,0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨43200,[1,2,5,0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-43200,[2,2,5,0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join135 : run terminal (tail 18) [0,3,5,0,4,2,3,2,1,0,0,1,3,4,3,2,1,0] = 257989017600000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data135 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
