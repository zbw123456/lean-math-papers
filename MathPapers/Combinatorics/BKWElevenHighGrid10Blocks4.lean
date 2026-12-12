import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks3

namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data68 : List (Entry terminal (tail 19)) :=
  [⟨-16588800,[2,0,3,2,0,5,4,1,2,1,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨24883200,[3,0,3,2,0,5,4,1,2,1,0,0,3,1,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨-8294400,[3,2,3,2,0,5,4,1,2,1,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨16588800,[2,0,2,3,0,5,4,1,2,1,0,0,3,1,4,3,2,1,0],-2418647040000,by decide +kernel⟩,
   ⟨-24883200,[3,0,2,3,0,5,4,1,2,1,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨8294400,[2,3,2,3,0,5,4,1,2,1,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join68 : run terminal (tail 15) [0,5,4,1,2,1,0,0,3,1,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 15).take 4) (tail 19) _ data68 (by decide +kernel)).trans (by decide +kernel)

private def data69 : List (Entry terminal (tail 15)) :=
  [⟨160,[0,2,4,1,2,1,0,0,3,1,4,3,2,1,0],0,join64⟩,
   ⟨-240,[2,2,4,1,2,1,0,0,3,1,4,3,2,1,0],-40122452017152000000,join66⟩,
   ⟨80,[3,2,4,1,2,1,0,0,3,1,4,3,2,1,0],-60183678025728000000,join67⟩,
   ⟨-2560,[0,5,4,1,2,1,0,0,3,1,4,3,2,1,0],0,join68⟩,
   ⟨3840,[2,5,4,1,2,1,0,0,3,1,4,3,2,1,0],-13374150672384000000,by decide +kernel⟩,
   ⟨-1280,[3,5,4,1,2,1,0,0,3,1,4,3,2,1,0],-20061226008576000000,by decide +kernel⟩]

theorem join69 : run terminal (tail 13) [4,1,2,1,0,0,3,1,4,3,2,1,0] = -20863675048919040000000 :=
  (assemble terminal ((tail 13).take 2) (tail 15) _ data69 (by decide +kernel)).trans (by decide +kernel)

private def data70 : List (Entry terminal (tail 18)) :=
  [⟨-265420800,[0,3,2,0,5,4,2,2,1,0,0,3,1,4,3,2,1,0],348285173760000,by decide +kernel⟩,
   ⟨265420800,[1,3,2,0,5,4,2,2,1,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨265420800,[0,2,3,0,5,4,2,2,1,0,0,3,1,4,3,2,1,0],348285173760000,by decide +kernel⟩,
   ⟨-199065600,[1,2,3,0,5,4,2,2,1,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-66355200,[3,2,3,0,5,4,2,2,1,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-99532800,[1,0,3,2,5,4,2,2,1,0,0,3,1,4,3,2,1,0],309586821120000,by decide +kernel⟩,
   ⟨99532800,[3,0,3,2,5,4,2,2,1,0,0,3,1,4,3,2,1,0],-154793410560000,by decide +kernel⟩,
   ⟨33177600,[1,0,2,3,5,4,2,2,1,0,0,3,1,4,3,2,1,0],696570347520000,by decide +kernel⟩,
   ⟨-33177600,[3,0,2,3,5,4,2,2,1,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join70 : run terminal (tail 13) [4,2,2,1,0,0,3,1,4,3,2,1,0] = -23110532361879552000000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data70 (by decide +kernel)).trans (by decide +kernel)

private def data71 : List (Entry terminal (tail 21)) :=
  [⟨-1296,[1,2,5,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨1728,[2,2,5,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],11943936000,by decide +kernel⟩,
   ⟨-432,[3,2,5,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1296,[1,3,5,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨-1728,[2,3,5,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨432,[3,3,5,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join71 : run terminal (tail 19) [5,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0] = 3224862720000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data71 (by decide +kernel)).trans (by decide +kernel)

private def data72 : List (Entry terminal (tail 19)) :=
  [⟨61440,[2,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],967458816000,by decide +kernel⟩,
   ⟨-69120,[3,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],1934917632000,by decide +kernel⟩,
   ⟨-38400,[5,0,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],3224862720000,join71⟩,
   ⟨34560,[3,2,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨34560,[5,2,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],3224862720000,by decide +kernel⟩,
   ⟨-15360,[2,3,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-7680,[5,3,4,3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],8062156800000,by decide +kernel⟩]

theorem join72 : run terminal (tail 16) [3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0] = -148601674137600000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data72 (by decide +kernel)).trans (by decide +kernel)

private def data73 : List (Entry terminal (tail 21)) :=
  [⟨-1296,[1,2,5,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1728,[2,2,5,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-5971968000,by decide +kernel⟩,
   ⟨-432,[3,2,5,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-13436928000,by decide +kernel⟩,
   ⟨1296,[1,3,5,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1728,[2,3,5,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-5971968000,by decide +kernel⟩,
   ⟨432,[3,3,5,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-13436928000,by decide +kernel⟩]

theorem join73 : run terminal (tail 19) [5,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data73 (by decide +kernel)).trans (by decide +kernel)

private def data74 : List (Entry terminal (tail 19)) :=
  [⟨92160,[2,0,3,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-103680,[3,0,3,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],1074954240000,by decide +kernel⟩,
   ⟨-57600,[5,0,3,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨34560,[3,2,3,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨34560,[5,2,3,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],4514807808000,by decide +kernel⟩,
   ⟨-61440,[2,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],644972544000,by decide +kernel⟩,
   ⟨69120,[3,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],1074954240000,by decide +kernel⟩,
   ⟨38400,[5,0,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,join73⟩,
   ⟨-34560,[3,2,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-34560,[5,2,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],9029615616000,by decide +kernel⟩,
   ⟨15360,[2,3,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨7680,[5,3,4,5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],22574039040000,by decide +kernel⟩]

theorem join74 : run terminal (tail 16) [5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0] = -59440669655040000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data74 (by decide +kernel)).trans (by decide +kernel)

private def data75 : List (Entry terminal (tail 21)) :=
  [⟨2160,[0,0,5,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],38071296000,by decide +kernel⟩,
   ⟨-3240,[1,0,5,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1080,[2,0,5,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-23887872000,by decide +kernel⟩,
   ⟨-432,[0,2,5,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],71663616000,by decide +kernel⟩,
   ⟨648,[1,2,5,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨-216,[2,2,5,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],54494208000,by decide +kernel⟩]

theorem join75 : run terminal (tail 19) [5,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0] = 48534183936000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data75 (by decide +kernel)).trans (by decide +kernel)

private def data76 : List (Entry terminal (tail 19)) :=
  [⟨-43200,[3,2,0,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨-43200,[5,2,0,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨57600,[2,3,0,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨28800,[5,3,0,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],3386105856000,by decide +kernel⟩,
   ⟨-15360,[2,0,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨17280,[3,0,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-537477120000,by decide +kernel⟩,
   ⟨9600,[5,0,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-4514807808000,by decide +kernel⟩,
   ⟨-8640,[3,2,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],4837294080000,by decide +kernel⟩,
   ⟨-8640,[5,2,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],22574039040000,by decide +kernel⟩,
   ⟨3840,[2,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],5159780352000,by decide +kernel⟩,
   ⟨1920,[5,3,4,5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],48534183936000,join75⟩]

theorem join76 : run terminal (tail 16) [5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0] = -148601674137600000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data76 (by decide +kernel)).trans (by decide +kernel)

private def data77 : List (Entry terminal (tail 21)) :=
  [⟨-59719680,[1,3,2,0,4,3,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0],149299200000,by decide +kernel⟩,
   ⟨79626240,[2,3,2,0,4,3,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0],143327232000,by decide +kernel⟩,
   ⟨-19906560,[3,3,2,0,4,3,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0],120932352000,by decide +kernel⟩,
   ⟨59719680,[1,2,3,0,4,3,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨-79626240,[2,2,3,0,4,3,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨19906560,[3,2,3,0,4,3,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0],40310784000,by decide +kernel⟩]

theorem join77 : run terminal (tail 16) [3,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0] = -178322008965120000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data77 (by decide +kernel)).trans (by decide +kernel)

private def data78 : List (Entry terminal (tail 16)) :=
  [⟨-259200,[3,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-148601674137600000,join72⟩,
   ⟨432000,[5,0,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-59440669655040000,join74⟩,
   ⟨-172800,[5,3,4,2,1,1,2,0,0,3,1,4,3,2,1,0],-148601674137600000,join76⟩,
   ⟨1036800,[3,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0],-178322008965120000,join77⟩,
   ⟨-1382400,[4,0,5,2,1,1,2,0,0,3,1,4,3,2,1,0],-133741506723840000,by decide +kernel⟩,
   ⟨345600,[4,3,5,2,1,1,2,0,0,3,1,4,3,2,1,0],-133741506723840000,by decide +kernel⟩]

theorem join78 : run terminal (tail 13) [2,1,1,2,0,0,3,1,4,3,2,1,0] = -7703510787293184000000 :=
  (assemble terminal ((tail 13).take 3) (tail 16) _ data78 (by decide +kernel)).trans (by decide +kernel)

private def data79 : List (Entry terminal (tail 18)) :=
  [⟨-132710400,[0,3,2,0,5,4,1,1,2,0,0,3,1,4,3,2,1,0],386983526400000,by decide +kernel⟩,
   ⟨132710400,[2,3,2,0,5,4,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨132710400,[0,2,3,0,5,4,1,1,2,0,0,3,1,4,3,2,1,0],386983526400000,by decide +kernel⟩,
   ⟨-132710400,[3,2,3,0,5,4,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-199065600,[2,0,3,2,5,4,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨199065600,[3,0,3,2,5,4,1,1,2,0,0,3,1,4,3,2,1,0],-128994508800000,by decide +kernel⟩,
   ⟨66355200,[2,0,2,3,5,4,1,1,2,0,0,3,1,4,3,2,1,0],193491763200000,by decide +kernel⟩,
   ⟨-66355200,[3,0,2,3,5,4,1,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join79 : run terminal (tail 13) [4,1,1,2,0,0,3,1,4,3,2,1,0] = -12839184645488640000000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data79 (by decide +kernel)).trans (by decide +kernel)

private def data80 : List (Entry terminal (tail 18)) :=
  [⟨-199065600,[0,3,2,0,5,4,2,1,2,0,0,3,1,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨199065600,[1,3,2,0,5,4,2,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨199065600,[0,2,3,0,5,4,2,1,2,0,0,3,1,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨-149299200,[1,2,3,0,5,4,2,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-49766400,[3,2,3,0,5,4,2,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-74649600,[1,0,3,2,5,4,2,1,2,0,0,3,1,4,3,2,1,0],232190115840000,by decide +kernel⟩,
   ⟨74649600,[3,0,3,2,5,4,2,1,2,0,0,3,1,4,3,2,1,0],-77396705280000,by decide +kernel⟩,
   ⟨24883200,[1,0,2,3,5,4,2,1,2,0,0,3,1,4,3,2,1,0],464380231680000,by decide +kernel⟩,
   ⟨-24883200,[3,0,2,3,5,4,2,1,2,0,0,3,1,4,3,2,1,0],0,by decide +kernel⟩]

theorem join80 : run terminal (tail 13) [4,2,1,2,0,0,3,1,4,3,2,1,0] = -11555266180939776000000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data80 (by decide +kernel)).trans (by decide +kernel)

private def data81 : List (Entry terminal (tail 13)) :=
  [⟨-20736,[2,1,2,1,0,0,3,1,4,3,2,1,0],-10592327332528128000000,join62⟩,
   ⟨62208,[4,1,2,1,0,0,3,1,4,3,2,1,0],-20863675048919040000000,join69⟩,
   ⟨-41472,[4,2,2,1,0,0,3,1,4,3,2,1,0],-23110532361879552000000,join70⟩,
   ⟨20736,[2,1,1,2,0,0,3,1,4,3,2,1,0],-7703510787293184000000,join78⟩,
   ⟨-62208,[4,1,1,2,0,0,3,1,4,3,2,1,0],-12839184645488640000000,join79⟩,
   ⟨41472,[4,2,1,2,0,0,3,1,4,3,2,1,0],-11555266180939776000000,join80⟩]

theorem join81 : run terminal (tail 9) [0,0,3,1,4,3,2,1,0] = 39934999921327865856000000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data81 (by decide +kernel)).trans (by decide +kernel)

private def data82 : List (Entry terminal (tail 19)) :=
  [⟨1440,[1,0,4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-1612431360000,by decide +kernel⟩,
   ⟨-2880,[3,0,4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2400,[5,0,4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨2160,[3,1,4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2160,[5,1,4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-360,[1,3,4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-120,[5,3,4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join82 : run terminal (tail 17) [4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0] = -6191736422400000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data82 (by decide +kernel)).trans (by decide +kernel)

private def data83 : List (Entry terminal (tail 19)) :=
  [⟨720,[1,0,2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-644972544000,by decide +kernel⟩,
   ⟨-1440,[3,0,2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],644972544000,by decide +kernel⟩,
   ⟨-1200,[5,0,2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],1074954240000,by decide +kernel⟩,
   ⟨720,[3,1,2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨720,[5,1,2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨360,[1,3,2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨120,[5,3,2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],4299816960000,by decide +kernel⟩]

theorem join83 : run terminal (tail 17) [2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0] = -2167107747840000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data83 (by decide +kernel)).trans (by decide +kernel)

private def data84 : List (Entry terminal (tail 19)) :=
  [⟨1440,[1,0,4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],322486272000,by decide +kernel⟩,
   ⟨-2880,[3,0,4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],967458816000,by decide +kernel⟩,
   ⟨-2400,[5,0,4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨2160,[3,1,4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2160,[5,1,4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],3224862720000,by decide +kernel⟩,
   ⟨-360,[1,3,4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-120,[5,3,4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],19349176320000,by decide +kernel⟩]

theorem join84 : run terminal (tail 17) [4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0] = -1547934105600000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data84 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
