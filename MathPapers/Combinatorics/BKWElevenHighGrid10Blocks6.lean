import MathPapers.Combinatorics.BKWElevenHighGrid10Blocks5

namespace MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data102 : List (Entry terminal (tail 17)) :=
  [⟨8640,[4,3,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-9287604633600000,join94⟩,
   ⟨-28800,[3,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-5882149601280000,join95⟩,
   ⟨14400,[4,5,0,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-6191736422400000,join96⟩,
   ⟨7200,[0,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],-5882149601280000,join97⟩,
   ⟨-1440,[4,5,3,4,2,3,0,2,1,1,0,3,4,3,2,1,0],7739670528000000,join101⟩]

theorem join102 : run terminal (tail 14) [4,2,3,0,2,1,1,0,3,4,3,2,1,0] = -53496602689536000000 :=
  (assemble terminal ((tail 14).take 3) (tail 17) _ data102 (by decide +kernel)).trans (by decide +kernel)

private def data103 : List (Entry terminal (tail 21)) :=
  [⟨51840,[1,2,1,0,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],94058496000,by decide +kernel⟩,
   ⟨-69120,[2,2,1,0,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],89579520000,by decide +kernel⟩,
   ⟨17280,[3,2,1,0,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],83607552000,by decide +kernel⟩,
   ⟨-51840,[1,1,2,0,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨69120,[2,1,2,0,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-17280,[3,1,2,0,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join103 : run terminal (tail 18) [0,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0] = 128994508800000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data103 (by decide +kernel)).trans (by decide +kernel)

private def data104 : List (Entry terminal (tail 18)) :=
  [⟨-829440,[0,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],128994508800000,join103⟩,
   ⟨1244160,[1,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-414720,[2,4,3,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨829440,[0,3,4,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],128994508800000,by decide +kernel⟩,
   ⟨-1105920,[1,3,4,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨276480,[2,3,4,0,5,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-138240,[1,0,4,3,5,2,3,0,2,1,1,0,3,4,3,2,1,0],193491763200000,by decide +kernel⟩,
   ⟨138240,[2,0,4,3,5,2,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join104 : run terminal (tail 14) [5,2,3,0,2,1,1,0,3,4,3,2,1,0] = -26748301344768000000 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data104 (by decide +kernel)).trans (by decide +kernel)

private def data105 : List (Entry terminal (tail 18)) :=
  [⟨-829440,[0,3,2,0,5,4,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1105920,[1,3,2,0,5,4,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-276480,[2,3,2,0,5,4,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨829440,[0,2,3,0,5,4,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-829440,[1,2,3,0,5,4,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-414720,[1,0,3,2,5,4,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨414720,[2,0,3,2,5,4,3,0,2,1,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨138240,[1,0,2,3,5,4,3,0,2,1,1,0,3,4,3,2,1,0],-270888468480000,by decide +kernel⟩,
   ⟨-138240,[2,0,2,3,5,4,3,0,2,1,1,0,3,4,3,2,1,0],-270888468480000,by decide +kernel⟩]

theorem join105 : run terminal (tail 14) [5,4,3,0,2,1,1,0,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data105 (by decide +kernel)).trans (by decide +kernel)

private def data106 : List (Entry terminal (tail 14)) :=
  [⟨9953280,[4,3,2,0,2,1,1,0,3,4,3,2,1,0],-40122452017152000000,join90⟩,
   ⟨-29859840,[5,3,2,0,2,1,1,0,3,4,3,2,1,0],-13374150672384000000,join92⟩,
   ⟨22394880,[5,4,2,0,2,1,1,0,3,4,3,2,1,0],0,join93⟩,
   ⟨-2488320,[4,2,3,0,2,1,1,0,3,4,3,2,1,0],-53496602689536000000,join102⟩,
   ⟨7464960,[5,2,3,0,2,1,1,0,3,4,3,2,1,0],-26748301344768000000,join104⟩,
   ⟨-7464960,[5,4,3,0,2,1,1,0,3,4,3,2,1,0],0,join105⟩]

theorem join106 : run terminal (tail 9) [1,1,0,3,4,3,2,1,0] = -66558333202213109760000000 :=
  (assemble terminal ((tail 9).take 5) (tail 14) _ data106 (by decide +kernel)).trans (by decide +kernel)

private def data107 : List (Entry terminal (tail 21)) :=
  [⟨-1296,[1,2,5,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],26873856000,by decide +kernel⟩,
   ⟨1728,[2,2,5,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],26127360000,by decide +kernel⟩,
   ⟨-432,[3,2,5,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],14929920000,by decide +kernel⟩,
   ⟨1296,[1,3,5,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],47029248000,by decide +kernel⟩,
   ⟨-1728,[2,3,5,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],41803776000,by decide +kernel⟩,
   ⟨432,[3,3,5,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],23887872000,by decide +kernel⟩]

theorem join107 : run terminal (tail 19) [5,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0] = 2902376448000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data107 (by decide +kernel)).trans (by decide +kernel)

private def data108 : List (Entry terminal (tail 19)) :=
  [⟨2560,[2,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2880,[3,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],859963392000,by decide +kernel⟩,
   ⟨-1600,[5,0,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],2902376448000,join107⟩,
   ⟨1440,[3,2,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1440,[5,2,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],967458816000,by decide +kernel⟩,
   ⟨-640,[2,3,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-320,[5,3,4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],2418647040000,by decide +kernel⟩]

theorem join108 : run terminal (tail 17) [4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0] = -6501323243520000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data108 (by decide +kernel)).trans (by decide +kernel)

private def data109 : List (Entry terminal (tail 21)) :=
  [⟨-276480,[1,3,2,0,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],78382080000,by decide +kernel⟩,
   ⟨276480,[3,3,2,0,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],71663616000,by decide +kernel⟩,
   ⟨207360,[1,2,3,0,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨-207360,[3,2,3,0,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨345600,[1,2,5,0,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-345600,[3,2,5,0,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-345600,[1,3,5,0,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨345600,[3,3,5,0,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨138240,[0,2,5,3,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨-138240,[1,2,5,3,2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join109 : run terminal (tail 17) [2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data109 (by decide +kernel)).trans (by decide +kernel)

private def data110 : List (Entry terminal (tail 21)) :=
  [⟨-1296,[1,2,5,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1728,[2,2,5,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],-5225472000,by decide +kernel⟩,
   ⟨-432,[3,2,5,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],-11943936000,by decide +kernel⟩,
   ⟨1296,[1,3,5,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1728,[2,3,5,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],-5225472000,by decide +kernel⟩,
   ⟨432,[3,3,5,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],-11943936000,by decide +kernel⟩]

theorem join110 : run terminal (tail 19) [5,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data110 (by decide +kernel)).trans (by decide +kernel)

private def data111 : List (Entry terminal (tail 19)) :=
  [⟨2560,[2,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],483729408000,by decide +kernel⟩,
   ⟨-2880,[3,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],859963392000,by decide +kernel⟩,
   ⟨-1600,[5,0,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,join110⟩,
   ⟨1440,[3,2,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1440,[5,2,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],7739670528000,by decide +kernel⟩,
   ⟨-640,[2,3,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-320,[5,3,4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],19349176320000,by decide +kernel⟩]

theorem join111 : run terminal (tail 17) [4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0] = 3715041853440000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data111 (by decide +kernel)).trans (by decide +kernel)

private def data112 : List (Entry terminal (tail 21)) :=
  [⟨-207360,[1,0,3,2,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨207360,[3,0,3,2,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨-345600,[1,0,5,2,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨345600,[3,0,5,2,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-69120,[1,3,5,2,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],-11197440000,by decide +kernel⟩,
   ⟨69120,[3,3,5,2,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],15676416000,by decide +kernel⟩,
   ⟨552960,[1,0,2,3,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],35831808000,by decide +kernel⟩,
   ⟨-552960,[2,0,2,3,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],39191040000,by decide +kernel⟩,
   ⟨691200,[1,0,5,3,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-691200,[2,0,5,3,0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join112 : run terminal (tail 17) [0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0] = 0 :=
  (assemble terminal ((tail 17).take 4) (tail 21) _ data112 (by decide +kernel)).trans (by decide +kernel)

private def data113 : List (Entry terminal (tail 21)) :=
  [⟨640,[0,0,5,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],23141376000,by decide +kernel⟩,
   ⟨-720,[1,0,5,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨80,[3,0,5,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],-23887872000,by decide +kernel⟩,
   ⟨128,[0,3,5,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],41057280000,by decide +kernel⟩,
   ⟨-144,[1,3,5,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],33592320000,by decide +kernel⟩,
   ⟨16,[3,3,5,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],54494208000,by decide +kernel⟩]

theorem join113 : run terminal (tail 19) [5,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0] = 14189395968000 :=
  (assemble terminal ((tail 19).take 2) (tail 21) _ data113 (by decide +kernel)).trans (by decide +kernel)

private def data114 : List (Entry terminal (tail 19)) :=
  [⟨2560,[2,0,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],161243136000,by decide +kernel⟩,
   ⟨-2880,[3,0,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1600,[5,0,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],-2579890176000,by decide +kernel⟩,
   ⟨1440,[3,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],1719926784000,by decide +kernel⟩,
   ⟨1440,[5,2,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],14189395968000,join113⟩,
   ⟨-640,[2,3,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],1612431360000,by decide +kernel⟩,
   ⟨-320,[5,3,4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],32248627200000,by decide +kernel⟩]

theorem join114 : run terminal (tail 17) [4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0] = 16098514698240000 :=
  (assemble terminal ((tail 17).take 2) (tail 19) _ data114 (by decide +kernel)).trans (by decide +kernel)

private def data115 : List (Entry terminal (tail 17)) :=
  [⟨5760,[4,2,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],-6501323243520000,join108⟩,
   ⟨-21600,[2,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,join109⟩,
   ⟨7200,[4,5,0,4,3,1,0,1,2,1,0,3,4,3,2,1,0],3715041853440000,join111⟩,
   ⟨10800,[0,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],0,join112⟩,
   ⟨-2160,[4,5,2,4,3,1,0,1,2,1,0,3,4,3,2,1,0],16098514698240000,join114⟩]

theorem join115 : run terminal (tail 14) [4,3,1,0,1,2,1,0,3,4,3,2,1,0] = -45472112286105600000 :=
  (assemble terminal ((tail 14).take 3) (tail 17) _ data115 (by decide +kernel)).trans (by decide +kernel)

private def data116 : List (Entry terminal (tail 21)) :=
  [⟨155520,[1,3,2,0,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],188116992000,by decide +kernel⟩,
   ⟨-207360,[2,3,2,0,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],182891520000,by decide +kernel⟩,
   ⟨51840,[3,3,2,0,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],167215104000,by decide +kernel⟩,
   ⟨-155520,[1,2,3,0,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],74649600000,by decide +kernel⟩,
   ⟨207360,[2,2,3,0,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],73156608000,by decide +kernel⟩,
   ⟨-51840,[3,2,3,0,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],62705664000,by decide +kernel⟩]

theorem join116 : run terminal (tail 18) [0,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0] = 309586821120000 :=
  (assemble terminal ((tail 18).take 3) (tail 21) _ data116 (by decide +kernel)).trans (by decide +kernel)

private def data117 : List (Entry terminal (tail 18)) :=
  [⟨-138240,[0,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],309586821120000,join116⟩,
   ⟨207360,[2,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-69120,[3,4,2,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨138240,[0,2,4,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],309586821120000,by decide +kernel⟩,
   ⟨-138240,[3,2,4,0,5,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-207360,[2,0,4,2,5,3,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨207360,[3,0,4,2,5,3,1,0,1,2,1,0,3,4,3,2,1,0],-103195607040000,by decide +kernel⟩]

theorem join117 : run terminal (tail 14) [5,3,1,0,1,2,1,0,3,4,3,2,1,0] = -21398641075814400000 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data117 (by decide +kernel)).trans (by decide +kernel)

private def data118 : List (Entry terminal (tail 18)) :=
  [⟨-276480,[0,3,2,0,5,4,1,0,1,2,1,0,3,4,3,2,1,0],193491763200000,by decide +kernel⟩,
   ⟨276480,[2,3,2,0,5,4,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨276480,[0,2,3,0,5,4,1,0,1,2,1,0,3,4,3,2,1,0],193491763200000,by decide +kernel⟩,
   ⟨-276480,[3,2,3,0,5,4,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-414720,[2,0,3,2,5,4,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨414720,[3,0,3,2,5,4,1,0,1,2,1,0,3,4,3,2,1,0],-64497254400000,by decide +kernel⟩,
   ⟨138240,[2,0,2,3,5,4,1,0,1,2,1,0,3,4,3,2,1,0],96745881600000,by decide +kernel⟩,
   ⟨-138240,[3,0,2,3,5,4,1,0,1,2,1,0,3,4,3,2,1,0],0,by decide +kernel⟩]

theorem join118 : run terminal (tail 14) [5,4,1,0,1,2,1,0,3,4,3,2,1,0] = -13374150672384000000 :=
  (assemble terminal ((tail 14).take 4) (tail 18) _ data118 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid10Blocks
