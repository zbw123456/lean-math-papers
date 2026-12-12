import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks4

namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data85 : List (Entry terminal (tail 20)) :=
  [⟨34560,[0,3,1,0,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-26873856000,by decide +kernel⟩,
   ⟨57600,[0,5,1,0,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-22394880000,by decide +kernel⟩,
   ⟨11520,[3,5,1,0,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],44789760000,by decide +kernel⟩,
   ⟨-51840,[0,1,3,0,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨-86400,[0,5,3,0,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨34560,[1,5,3,0,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join85 : run terminal (tail 17) [0,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0] = -2167107747840000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data85 (by decide +kernel)).trans (by decide +kernel)

private def data86 : List (Entry terminal (tail 21)) :=
  [⟨432,[1,1,5,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-2985984000,by decide +kernel⟩,
   ⟨-576,[2,1,5,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-7464960000,by decide +kernel⟩,
   ⟨144,[3,1,5,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-13436928000,by decide +kernel⟩,
   ⟨216,[1,3,5,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨-288,[2,3,5,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨72,[3,3,5,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],29859840000,by decide +kernel⟩]

theorem join86 : run terminal (tail 19) [5,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data86 (by decide +kernel)).trans (by decide +kernel)

private def data87 : List (Entry terminal (tail 21)) :=
  [⟨320,[0,0,5,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],11197440000,by decide +kernel⟩,
   ⟨-480,[2,0,5,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨160,[3,0,5,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-15676416000,by decide +kernel⟩,
   ⟨64,[0,3,5,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨-96,[2,3,5,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],24634368000,by decide +kernel⟩,
   ⟨32,[3,3,5,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],38071296000,by decide +kernel⟩]

theorem join87 : run terminal (tail 19) [5,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0] = 5374771200000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data87 (by decide +kernel)).trans (by decide +kernel)

private def data88 : List (Entry terminal (tail 21)) :=
  [⟨2880,[0,0,5,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],27620352000,by decide +kernel⟩,
   ⟨-4320,[1,0,5,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1440,[2,0,5,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-17915904000,by decide +kernel⟩,
   ⟨-1152,[0,1,5,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨1728,[1,1,5,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-746496000,by decide +kernel⟩,
   ⟨-576,[2,1,5,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-18662400000,by decide +kernel⟩]

theorem join88 : run terminal (tail 19) [5,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0] = 32248627200000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data88 (by decide +kernel)).trans (by decide +kernel)

private def data89 : List (Entry terminal (tail 19)) :=
  [⟨1440,[1,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2880,[3,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2400,[5,0,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,join86⟩,
   ⟨2160,[3,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2160,[5,1,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],5374771200000,join87⟩,
   ⟨-360,[1,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-120,[5,3,4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],32248627200000,join88⟩]

theorem join89 : run terminal (tail 17) [4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0] = 7739670528000000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data89 (by decide +kernel)).trans (by decide +kernel)

private def data90 : List (Entry terminal (tail 17)) :=
  [⟨5760,[4,2,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-6191736422400000,join82⟩,
   ⟨-21600,[2,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-2167107747840000,join83⟩,
   ⟨7200,[4,5,0,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-1547934105600000,join84⟩,
   ⟨10800,[0,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],-2167107747840000,join85⟩,
   ⟨-2160,[4,5,2,4,3,2,0,2,1,1,0,3,4,3,2,1,0],7739670528000000,join89⟩]

theorem join90 : run terminal (tail 14) [4,3,2,0,2,1,1,0,3,4,3,2,1,0] = -40122452017152000000 :=
  (assemble terminal ((tail 14).take 3) (tail 17) _ data90 (by decide +kernel)).trans (by decide +kernel)

private def data91 : List (Entry terminal (tail 21)) :=
  [⟨38880,[1,3,1,0,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],219469824000,by decide +kernel⟩,
   ⟨-51840,[2,3,1,0,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],214990848000,by decide +kernel⟩,
   ⟨12960,[3,3,1,0,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],209018880000,by decide +kernel⟩,
   ⟨-38880,[1,1,3,0,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨51840,[2,1,3,0,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-12960,[3,1,3,0,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join91 : run terminal (tail 18) [0,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0] = 96745881600000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data91 (by decide +kernel)).trans (by decide +kernel)

private def data92 : List (Entry terminal (tail 18)) :=
  [⟨-276480,[0,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],96745881600000,join91⟩,
   ⟨311040,[1,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-34560,[3,4,2,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨276480,[0,2,4,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],96745881600000,by decide +kernel⟩,
   ⟨-207360,[1,2,4,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-69120,[3,2,4,0,5,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-103680,[1,0,4,2,5,3,2,0,2,1,1,0,3,4,3,2,1,0],128994508800000,by decide +kernel⟩,
   ⟨103680,[3,0,4,2,5,3,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join92 : run terminal (tail 14) [5,3,2,0,2,1,1,0,3,4,3,2,1,0] = -13374150672384000000 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data92 (by decide +kernel)).trans (by decide +kernel)

private def data93 : List (Entry terminal (tail 18)) :=
  [⟨-552960,[0,3,2,0,5,4,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨552960,[1,3,2,0,5,4,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨552960,[0,2,3,0,5,4,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-414720,[1,2,3,0,5,4,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-138240,[3,2,3,0,5,4,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-207360,[1,0,3,2,5,4,2,0,2,1,1,0,3,4,3,2,1,0],77396705280000,by decide +kernel⟩,
   ⟨207360,[3,0,3,2,5,4,2,0,2,1,1,0,3,4,3,2,1,0],77396705280000,by decide +kernel⟩,
   ⟨69120,[1,0,2,3,5,4,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-69120,[3,0,2,3,5,4,2,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join93 : run terminal (tail 14) [5,4,2,0,2,1,1,0,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data93 (by decide +kernel)).trans (by decide +kernel)

private def data94 : List (Entry terminal (tail 19)) :=
  [⟨4320,[1,0,4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-1074954240000,by decide +kernel⟩,
   ⟨-7680,[2,0,4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2400,[5,0,4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],1934917632000,by decide +kernel⟩,
   ⟨5760,[2,1,4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2880,[5,1,4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2160,[1,2,4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-720,[5,2,4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join94 : run terminal (tail 17) [4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0] = -9287604633600000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data94 (by decide +kernel)).trans (by decide +kernel)

private def data95 : List (Entry terminal (tail 19)) :=
  [⟨3240,[1,0,3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],429981696000,by decide +kernel⟩,
   ⟨-5760,[2,0,3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],859963392000,by decide +kernel⟩,
   ⟨-1800,[5,0,3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],2149908480000,by decide +kernel⟩,
   ⟨3840,[2,1,3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1920,[5,1,3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨-1080,[1,2,3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-360,[5,2,3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],4299816960000,by decide +kernel⟩]

theorem join95 : run terminal (tail 17) [3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0] = -5882149601280000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data95 (by decide +kernel)).trans (by decide +kernel)

private def data96 : List (Entry terminal (tail 19)) :=
  [⟨4320,[1,0,4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],644972544000,by decide +kernel⟩,
   ⟨-7680,[2,0,4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],967458816000,by decide +kernel⟩,
   ⟨-2400,[5,0,4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],3224862720000,by decide +kernel⟩,
   ⟨5760,[2,1,4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2880,[5,1,4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],4837294080000,by decide +kernel⟩,
   ⟨-2160,[1,2,4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-720,[5,2,4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],10749542400000,by decide +kernel⟩]

theorem join96 : run terminal (tail 17) [4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0] = -6191736422400000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data96 (by decide +kernel)).trans (by decide +kernel)

private def data97 : List (Entry terminal (tail 20)) :=
  [⟨138240,[0,2,1,0,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-35831808000,by decide +kernel⟩,
   ⟨172800,[0,5,1,0,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-22394880000,by decide +kernel⟩,
   ⟨-34560,[2,5,1,0,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],44789760000,by decide +kernel⟩,
   ⟨-155520,[0,1,2,0,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨-259200,[0,5,2,0,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨138240,[1,5,2,0,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],22394880000,by decide +kernel⟩]

theorem join97 : run terminal (tail 17) [0,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0] = -5882149601280000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data97 (by decide +kernel)).trans (by decide +kernel)

private def data98 : List (Entry terminal (tail 21)) :=
  [⟨1728,[1,1,5,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2304,[2,1,5,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨576,[3,1,5,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-648,[1,2,5,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨864,[2,2,5,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨-216,[3,2,5,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],29859840000,by decide +kernel⟩]

theorem join98 : run terminal (tail 19) [5,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0] = 3224862720000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data98 (by decide +kernel)).trans (by decide +kernel)

private def data99 : List (Entry terminal (tail 21)) :=
  [⟨720,[0,0,5,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],11197440000,by decide +kernel⟩,
   ⟨-1080,[2,0,5,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-8957952000,by decide +kernel⟩,
   ⟨360,[3,0,5,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-15676416000,by decide +kernel⟩,
   ⟨-144,[0,2,5,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨216,[2,2,5,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],24634368000,by decide +kernel⟩,
   ⟨-72,[3,2,5,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],38071296000,by decide +kernel⟩]

theorem join99 : run terminal (tail 19) [5,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0] = 12093235200000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data99 (by decide +kernel)).trans (by decide +kernel)

private def data100 : List (Entry terminal (tail 21)) :=
  [⟨2880,[0,0,5,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],19408896000,by decide +kernel⟩,
   ⟨-3240,[1,0,5,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨360,[3,0,5,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-20901888000,by decide +kernel⟩,
   ⟨-1536,[0,1,5,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],22394880000,by decide +kernel⟩,
   ⟨1728,[1,1,5,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],7464960000,by decide +kernel⟩,
   ⟨-192,[3,1,5,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join100 : run terminal (tail 19) [5,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0] = 26873856000000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data100 (by decide +kernel)).trans (by decide +kernel)

private def data101 : List (Entry terminal (tail 19)) :=
  [⟨4320,[1,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-7680,[2,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2400,[5,0,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],3224862720000,join98⟩,
   ⟨5760,[2,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2880,[5,1,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],12093235200000,join99⟩,
   ⟨-2160,[1,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-720,[5,2,4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],26873856000000,join100⟩]

theorem join101 : run terminal (tail 17) [4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0] = 7739670528000000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data101 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
