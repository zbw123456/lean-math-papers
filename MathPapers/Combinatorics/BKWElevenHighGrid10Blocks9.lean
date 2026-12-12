import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks8

namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data153 : List (Entry terminal (tail 21)) :=
  [⟨9720,[1,3,1,0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],107495424000,by decide +kernel⟩,
   ⟨-9720,[3,3,1,0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],104509440000,by decide +kernel⟩,
   ⟨-6480,[1,1,3,0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨6480,[3,1,3,0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-10800,[1,1,5,0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-7464960000,by decide +kernel⟩,
   ⟨10800,[3,1,5,0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨16200,[1,3,5,0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-16200,[3,3,5,0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join153 : run terminal (tail 18) [0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0] = 167692861440000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data153 (by decide +kernel)).trans (by decide +kernel)

private def data154 : List (Entry terminal (tail 21)) :=
  [⟨29160,[1,3,1,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],71663616000,by decide +kernel⟩,
   ⟨-38880,[2,3,1,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],67184640000,by decide +kernel⟩,
   ⟨9720,[3,3,1,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],52254720000,by decide +kernel⟩,
   ⟨-19440,[1,1,3,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨25920,[2,1,3,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6480,[3,1,3,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-32400,[1,1,5,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨43200,[2,1,5,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-10800,[3,1,5,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨48600,[1,3,5,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-64800,[2,3,5,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨16200,[3,3,5,0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-10450944000,by decide +kernel⟩]

theorem join154 : run terminal (tail 18) [0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0] = 193491763200000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data154 (by decide +kernel)).trans (by decide +kernel)

private def data155 : List (Entry terminal (tail 18)) :=
  [⟨-576,[0,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],167692861440000,join153⟩,
   ⟨432,[1,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨144,[3,2,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],128994508800000,by decide +kernel⟩,
   ⟨384,[0,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],193491763200000,join154⟩,
   ⟨-432,[1,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],193491763200000,by decide +kernel⟩,
   ⟨48,[3,4,5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],580475289600000,by decide +kernel⟩]

theorem join155 : run terminal (tail 16) [5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0] = -59440669655040000 :=
  (assemble terminal ((tail 16).take 2) (tail 18) _ data155 (by decide +kernel)).trans (by decide +kernel)

private def data156 : List (Entry terminal (tail 21)) :=
  [⟨432,[1,1,5,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-2985984000,by decide +kernel⟩,
   ⟨-576,[2,1,5,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-7464960000,by decide +kernel⟩,
   ⟨144,[3,1,5,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-13436928000,by decide +kernel⟩,
   ⟨216,[1,3,5,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨-288,[2,3,5,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨72,[3,3,5,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],29859840000,by decide +kernel⟩]

theorem join156 : run terminal (tail 19) [5,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data156 (by decide +kernel)).trans (by decide +kernel)

private def data157 : List (Entry terminal (tail 21)) :=
  [⟨320,[0,0,5,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],11197440000,by decide +kernel⟩,
   ⟨-480,[2,0,5,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨160,[3,0,5,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-15676416000,by decide +kernel⟩,
   ⟨64,[0,3,5,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨-96,[2,3,5,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],24634368000,by decide +kernel⟩,
   ⟨32,[3,3,5,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],38071296000,by decide +kernel⟩]

theorem join157 : run terminal (tail 19) [5,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0] = 5374771200000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data157 (by decide +kernel)).trans (by decide +kernel)

private def data158 : List (Entry terminal (tail 21)) :=
  [⟨2880,[0,0,5,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],27620352000,by decide +kernel⟩,
   ⟨-4320,[1,0,5,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1440,[2,0,5,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-17915904000,by decide +kernel⟩,
   ⟨-1152,[0,1,5,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨1728,[1,1,5,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-746496000,by decide +kernel⟩,
   ⟨-576,[2,1,5,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-18662400000,by decide +kernel⟩]

theorem join158 : run terminal (tail 19) [5,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0] = 32248627200000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data158 (by decide +kernel)).trans (by decide +kernel)

private def data159 : List (Entry terminal (tail 19)) :=
  [⟨-21600,[3,1,0,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],1289945088000,by decide +kernel⟩,
   ⟨-21600,[5,1,0,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],1074954240000,by decide +kernel⟩,
   ⟨32400,[1,3,0,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-429981696000,by decide +kernel⟩,
   ⟨10800,[5,3,0,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8640,[1,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨17280,[3,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨14400,[5,0,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,join156⟩,
   ⟨-12960,[3,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-12960,[5,1,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],5374771200000,join157⟩,
   ⟨2160,[1,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨720,[5,3,4,5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],32248627200000,join158⟩]

theorem join159 : run terminal (tail 16) [5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0] = -111451255603200000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data159 (by decide +kernel)).trans (by decide +kernel)

private def data160 : List (Entry terminal (tail 21)) :=
  [⟨-29859840,[1,3,1,0,4,2,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],219469824000,by decide +kernel⟩,
   ⟨39813120,[2,3,1,0,4,2,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],214990848000,by decide +kernel⟩,
   ⟨-9953280,[3,3,1,0,4,2,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],209018880000,by decide +kernel⟩,
   ⟨29859840,[1,1,3,0,4,2,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-39813120,[2,1,3,0,4,2,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨9953280,[3,1,3,0,4,2,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join160 : run terminal (tail 16) [2,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0] = -74300837068800000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data160 (by decide +kernel)).trans (by decide +kernel)

private def data161 : List (Entry terminal (tail 21)) :=
  [⟨-4976640,[1,3,1,0,2,4,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],156764160000,by decide +kernel⟩,
   ⟨4976640,[3,3,1,0,2,4,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],156764160000,by decide +kernel⟩,
   ⟨4976640,[1,1,3,0,2,4,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],-7464960000,by decide +kernel⟩,
   ⟨-4976640,[3,1,3,0,2,4,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join161 : run terminal (tail 16) [4,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0] = -37150418534400000 :=
  (assemble terminal ((tail 16).take 5) (tail 21) _ data161 (by decide +kernel)).trans (by decide +kernel)

private def data162 : List (Entry terminal (tail 16)) :=
  [⟨-57600,[2,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-148601674137600000,join152⟩,
   ⟨144000,[5,0,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-59440669655040000,join155⟩,
   ⟨-86400,[5,2,4,3,2,1,2,0,0,1,3,4,3,2,1,0],-111451255603200000,join159⟩,
   ⟨259200,[2,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],-74300837068800000,join160⟩,
   ⟨-518400,[4,0,5,3,2,1,2,0,0,1,3,4,3,2,1,0],-37150418534400000,join161⟩,
   ⟨259200,[4,2,5,3,2,1,2,0,0,1,3,4,3,2,1,0],-37150418534400000,by decide +kernel⟩]

theorem join162 : run terminal (tail 13) [3,2,1,2,0,0,1,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 13).take 3) (tail 16) _ data162 (by decide +kernel)).trans (by decide +kernel)

private def data163 : List (Entry terminal (tail 18)) :=
  [⟨-199065600,[0,3,2,0,5,4,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨199065600,[1,3,2,0,5,4,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨199065600,[0,2,3,0,5,4,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-149299200,[1,2,3,0,5,4,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-49766400,[3,2,3,0,5,4,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-74649600,[1,0,3,2,5,4,2,1,2,0,0,1,3,4,3,2,1,0],77396705280000,by decide +kernel⟩,
   ⟨74649600,[3,0,3,2,5,4,2,1,2,0,0,1,3,4,3,2,1,0],77396705280000,by decide +kernel⟩,
   ⟨24883200,[1,0,2,3,5,4,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-24883200,[3,0,2,3,5,4,2,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join163 : run terminal (tail 13) [4,2,1,2,0,0,1,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data163 (by decide +kernel)).trans (by decide +kernel)

private def data164 : List (Entry terminal (tail 19)) :=
  [⟨103680,[1,0,4,3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-1074954240000,by decide +kernel⟩,
   ⟨-184320,[2,0,4,3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-57600,[5,0,4,3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],1934917632000,by decide +kernel⟩,
   ⟨138240,[2,1,4,3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨69120,[5,1,4,3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-51840,[1,2,4,3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-17280,[5,2,4,3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join164 : run terminal (tail 16) [3,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0] = -222902511206400000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data164 (by decide +kernel)).trans (by decide +kernel)

private def data165 : List (Entry terminal (tail 21)) :=
  [⟨25920,[1,2,1,0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],52254720000,by decide +kernel⟩,
   ⟨-25920,[2,2,1,0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨-23040,[1,1,2,0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-5971968000,by decide +kernel⟩,
   ⟨23040,[2,1,2,0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-28800,[1,1,5,0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-3732480000,by decide +kernel⟩,
   ⟨28800,[2,1,5,0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨43200,[1,2,5,0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-43200,[2,2,5,0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join165 : run terminal (tail 18) [0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0] = 206391214080000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data165 (by decide +kernel)).trans (by decide +kernel)

private def data166 : List (Entry terminal (tail 21)) :=
  [⟨38880,[1,2,1,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],41803776000,by decide +kernel⟩,
   ⟨-51840,[2,2,1,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],40310784000,by decide +kernel⟩,
   ⟨12960,[3,2,1,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],31352832000,by decide +kernel⟩,
   ⟨-34560,[1,1,2,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨46080,[2,1,2,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-11520,[3,1,2,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-43200,[1,1,5,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨57600,[2,1,5,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-14400,[3,1,5,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨64800,[1,2,5,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-86400,[2,2,5,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-4478976000,by decide +kernel⟩,
   ⟨21600,[3,2,5,0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-10450944000,by decide +kernel⟩]

theorem join166 : run terminal (tail 18) [0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0] = 257989017600000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data166 (by decide +kernel)).trans (by decide +kernel)

private def data167 : List (Entry terminal (tail 18)) :=
  [⟨-1728,[0,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],206391214080000,join165⟩,
   ⟨2304,[1,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],64497254400000,by decide +kernel⟩,
   ⟨-576,[2,3,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],128994508800000,by decide +kernel⟩,
   ⟨1152,[0,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],257989017600000,join166⟩,
   ⟨-1728,[1,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],193491763200000,by decide +kernel⟩,
   ⟨576,[2,4,5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0],322486272000000,by decide +kernel⟩]

theorem join167 : run terminal (tail 16) [5,0,4,2,3,1,2,0,0,1,3,4,3,2,1,0] = -133741506723840000 :=
  (assemble terminal ((tail 16).take 2) (tail 18) _ data167 (by decide +kernel)).trans (by decide +kernel)

private def data168 : List (Entry terminal (tail 21)) :=
  [⟨1728,[1,1,5,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2304,[2,1,5,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨576,[3,1,5,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-648,[1,2,5,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨864,[2,2,5,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨-216,[3,2,5,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],29859840000,by decide +kernel⟩]

theorem join168 : run terminal (tail 19) [5,0,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0] = 3224862720000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data168 (by decide +kernel)).trans (by decide +kernel)

private def data169 : List (Entry terminal (tail 21)) :=
  [⟨720,[0,0,5,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],11197440000,by decide +kernel⟩,
   ⟨-1080,[2,0,5,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨360,[3,0,5,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],-15676416000,by decide +kernel⟩,
   ⟨-144,[0,2,5,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨216,[2,2,5,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],24634368000,by decide +kernel⟩,
   ⟨-72,[3,2,5,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0],38071296000,by decide +kernel⟩]

theorem join169 : run terminal (tail 19) [5,1,4,5,3,4,2,3,1,2,0,0,1,3,4,3,2,1,0] = 12093235200000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data169 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
