import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks9

namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data170 : List (Entry terminal (tail 21)) :=
  [⟨2880,[0,0,5,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],19408896000,by decide +kernel⟩,
   ⟨-3240,[1,0,5,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨360,[3,0,5,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-20901888000,by decide +kernel⟩,
   ⟨-1536,[0,1,5,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],22394880000,by decide +kernel⟩,
   ⟨1728,[1,1,5,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],7464960000,by decide +kernel⟩,
   ⟨-192,[3,1,5,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join170 : run terminal (tail 19) [5,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0] = 26873856000000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data170 (by decide +kernel)).trans (by decide +kernel)

private def data171 : List (Entry terminal (tail 19)) :=
  [⟨-57600,[2,1,0,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],2579890176000,by decide +kernel⟩,
   ⟨-28800,[5,1,0,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],5643509760000,by decide +kernel⟩,
   ⟨64800,[1,2,0,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],644972544000,by decide +kernel⟩,
   ⟨21600,[5,2,0,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],4299816960000,by decide +kernel⟩,
   ⟨-25920,[1,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨46080,[2,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨14400,[5,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],3224862720000,join168⟩,
   ⟨-34560,[2,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-17280,[5,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],12093235200000,join169⟩,
   ⟨12960,[1,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨4320,[5,2,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],26873856000000,join170⟩]

theorem join171 : run terminal (tail 16) [5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0] = -222902511206400000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data171 (by decide +kernel)).trans (by decide +kernel)

private def data172 : List (Entry terminal (tail 21)) :=
  [⟨-59719680,[1,2,1,0,4,3,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],94058496000,by decide +kernel⟩,
   ⟨79626240,[2,2,1,0,4,3,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],89579520000,by decide +kernel⟩,
   ⟨-19906560,[3,2,1,0,4,3,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],83607552000,by decide +kernel⟩,
   ⟨59719680,[1,1,2,0,4,3,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-79626240,[2,1,2,0,4,3,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨19906560,[3,1,2,0,4,3,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join172 : run terminal (tail 16) [3,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0] = -148601674137600000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data172 (by decide +kernel)).trans (by decide +kernel)

private def data173 : List (Entry terminal (tail 21)) :=
  [⟨-29859840,[1,2,1,0,3,4,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],78382080000,by decide +kernel⟩,
   ⟨29859840,[2,2,1,0,3,4,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],78382080000,by decide +kernel⟩,
   ⟨29859840,[1,1,2,0,3,4,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],-3732480000,by decide +kernel⟩,
   ⟨-29859840,[2,1,2,0,3,4,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join173 : run terminal (tail 16) [4,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0] = -111451255603200000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data173 (by decide +kernel)).trans (by decide +kernel)

private def data174 : List (Entry terminal (tail 16)) :=
  [⟨-86400,[3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-222902511206400000,join164⟩,
   ⟨144000,[5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-133741506723840000,join167⟩,
   ⟨-57600,[5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-222902511206400000,join171⟩,
   ⟨518400,[3,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],-148601674137600000,join172⟩,
   ⟨-691200,[4,0,5,2,3,1,2,0,0,1,3,4,3,2,1,0],-111451255603200000,join173⟩,
   ⟨172800,[4,3,5,2,3,1,2,0,0,1,3,4,3,2,1,0],-111451255603200000,by decide +kernel⟩]

theorem join174 : run terminal (tail 13) [2,3,1,2,0,0,1,3,4,3,2,1,0] = -6419592322744320000000 :=
  (assemble terminal ((tail 13).take 3) (tail 16) _ data174 (by decide +kernel)).trans (by decide +kernel)

private def data175 : List (Entry terminal (tail 18)) :=
  [⟨-199065600,[0,3,2,0,5,4,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨265420800,[1,3,2,0,5,4,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-66355200,[2,3,2,0,5,4,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨199065600,[0,2,3,0,5,4,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-199065600,[1,2,3,0,5,4,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-99532800,[1,0,3,2,5,4,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨99532800,[2,0,3,2,5,4,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨33177600,[1,0,2,3,5,4,3,1,2,0,0,1,3,4,3,2,1,0],-270888468480000,by decide +kernel⟩,
   ⟨-33177600,[2,0,2,3,5,4,3,1,2,0,0,1,3,4,3,2,1,0],-270888468480000,by decide +kernel⟩]

theorem join175 : run terminal (tail 13) [4,3,1,2,0,0,1,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data175 (by decide +kernel)).trans (by decide +kernel)

private def data176 : List (Entry terminal (tail 13)) :=
  [⟨-82944,[3,2,2,1,0,0,1,3,4,3,2,1,0],-6419592322744320000000,join132⟩,
   ⟨124416,[4,2,2,1,0,0,1,3,4,3,2,1,0],-7703510787293184000000,join133⟩,
   ⟨20736,[2,3,2,1,0,0,1,3,4,3,2,1,0],-14444082726174720000000,join144⟩,
   ⟨-62208,[4,3,2,1,0,0,1,3,4,3,2,1,0],-10592327332528128000000,join151⟩,
   ⟨82944,[3,2,1,2,0,0,1,3,4,3,2,1,0],0,join162⟩,
   ⟨-124416,[4,2,1,2,0,0,1,3,4,3,2,1,0],0,join163⟩,
   ⟨-20736,[2,3,1,2,0,0,1,3,4,3,2,1,0],-6419592322744320000000,join174⟩,
   ⟨62208,[4,3,1,2,0,0,1,3,4,3,2,1,0],0,join175⟩]

theorem join176 : run terminal (tail 9) [0,0,1,3,4,3,2,1,0] = 66558333202213109760000000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data176 (by decide +kernel)).trans (by decide +kernel)

private def data177 : List (Entry terminal (tail 9)) :=
  [⟨-216,[1,3,0,1,4,3,2,1,0],0,join35⟩,
   ⟨216,[2,3,0,1,4,3,2,1,0],-39934999921327865856000000,join56⟩,
   ⟨324,[0,0,3,1,4,3,2,1,0],39934999921327865856000000,join81⟩,
   ⟨-432,[1,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨108,[2,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨648,[1,1,0,3,4,3,2,1,0],-66558333202213109760000000,join106⟩,
   ⟨-648,[2,1,0,3,4,3,2,1,0],-66558333202213109760000000,join120⟩,
   ⟨-324,[0,0,1,3,4,3,2,1,0],66558333202213109760000000,join176⟩,
   ⟨324,[2,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join177 : run terminal (tail 5) [4,3,2,1,0] = -17251919966013638049792000000 :=
  (assemble terminal ((tail 5).take 4) (tail 9) _ data177 (by decide +kernel)).trans (by decide +kernel)

private def data178 : List (Entry terminal (tail 5)) :=
  [⟨288,[4,3,2,1,0],-17251919966013638049792000000,join177⟩]

theorem join178 : run terminal (tail 0) [] = -4968552950211927758340096000000 :=
  (assemble terminal ((tail 0).take 5) (tail 5) _ data178 (by decide +kernel)).trans (by decide +kernel)

theorem numerical : run terminal prefixRows [] = -4968552950211927758340096000000 := join178

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
