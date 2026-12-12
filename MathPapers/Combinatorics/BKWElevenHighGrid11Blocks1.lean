import MathPapers.Combinatorics.BKWElevenHighGrid11Blocks0

namespace MathPapers.Combinatorics.BKWElevenHighGrid11Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data11 : List (Entry terminal (tail 20)) :=
  [⟨-6480,[0,3,1,2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],35831808000,by decide +kernel⟩,
   ⟨6480,[1,3,1,2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],31352832000,by decide +kernel⟩,
   ⟨1440,[0,1,3,2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],23887872000,by decide +kernel⟩,
   ⟨-1440,[3,1,3,2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],10450944000,by decide +kernel⟩,
   ⟨4320,[0,1,5,2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],5971968000,by decide +kernel⟩,
   ⟨-4320,[3,1,5,2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],-5225472000,by decide +kernel⟩,
   ⟨6480,[0,3,5,2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6480,[1,3,5,2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join11 : run terminal (tail 17) [2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0] = 38698352640000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data11 (by decide +kernel)).trans (by decide +kernel)

private def data12 : List (Entry terminal (tail 17)) :=
  [⟨-5760,[1,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],128994508800000,by decide +kernel⟩,
   ⟨23040,[2,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],38698352640000,join11⟩,
   ⟨-17280,[3,4,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨7200,[1,5,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-28800,[2,5,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨21600,[3,5,0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join12 : run terminal (tail 15) [0,1,2,3,1,2,0,2,3,0,4,3,2,1,0] = 148601674137600000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data12 (by decide +kernel)).trans (by decide +kernel)

private def data13 : List (Entry terminal (tail 18)) :=
  [⟨276480,[0,1,4,3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨69120,[5,1,4,3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],5374771200000,by decide +kernel⟩,
   ⟨-552960,[0,2,4,3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨259200,[1,2,4,3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-51840,[5,2,4,3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],-2149908480000,by decide +kernel⟩,
   ⟨-691200,[0,1,5,3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1382400,[0,2,5,3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-691200,[1,2,5,3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join13 : run terminal (tail 15) [3,1,2,3,1,2,0,2,3,0,4,3,2,1,0] = 482955440947200000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data13 (by decide +kernel)).trans (by decide +kernel)

private def data14 : List (Entry terminal (tail 15)) :=
  [⟨-15552,[0,3,2,1,1,2,0,2,3,0,4,3,2,1,0],743008370688000000,join9⟩,
   ⟨15552,[1,3,2,1,1,2,0,2,3,0,4,3,2,1,0],1374565485772800000,join10⟩,
   ⟨5184,[0,1,2,3,1,2,0,2,3,0,4,3,2,1,0],148601674137600000,join12⟩,
   ⟨-5184,[3,1,2,3,1,2,0,2,3,0,4,3,2,1,0],482955440947200000,join13⟩]

theorem join14 : run terminal (tail 10) [2,0,2,3,0,4,3,2,1,0] = 8088686326657843200000 :=
  (assemble terminal ((tail 10).take 5) (tail 15) _ data14 (by decide +kernel)).trans (by decide +kernel)

private def data15 : List (Entry terminal (tail 20)) :=
  [⟨-6912,[0,3,0,2,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],139968000000,by decide +kernel⟩,
   ⟨6912,[1,3,0,2,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],134369280000,by decide +kernel⟩,
   ⟨17280,[1,0,5,2,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-17280,[3,0,5,2,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨6912,[0,3,5,2,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6912,[1,3,5,2,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join15 : run terminal (tail 17) [2,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0] = -38698352640000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data15 (by decide +kernel)).trans (by decide +kernel)

private def data16 : List (Entry terminal (tail 20)) :=
  [⟨-9216,[0,3,0,2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],139968000000,by decide +kernel⟩,
   ⟨9216,[1,3,0,2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],134369280000,by decide +kernel⟩,
   ⟨2880,[1,0,3,2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨-2880,[3,0,3,2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],53747712000,by decide +kernel⟩,
   ⟨8640,[1,0,5,2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8640,[3,0,5,2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨3456,[0,3,5,2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-3456,[1,3,5,2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join16 : run terminal (tail 17) [2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0] = -51597803520000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data16 (by decide +kernel)).trans (by decide +kernel)

private def data17 : List (Entry terminal (tail 17)) :=
  [⟨-5760,[2,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],-38698352640000,join15⟩,
   ⟨5760,[3,3,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],-154793410560000,by decide +kernel⟩,
   ⟨25920,[2,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],-51597803520000,join16⟩,
   ⟨-25920,[3,4,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],-77396705280000,by decide +kernel⟩,
   ⟨-23040,[2,5,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],-64497254400000,by decide +kernel⟩,
   ⟨23040,[3,5,1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join17 : run terminal (tail 15) [1,2,3,1,2,0,1,2,3,0,4,3,2,1,0] = 1486016741376000000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data17 (by decide +kernel)).trans (by decide +kernel)

private def data18 : List (Entry terminal (tail 18)) :=
  [⟨829440,[0,1,4,3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨207360,[5,1,4,3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],6449725440000,by decide +kernel⟩,
   ⟨-1658880,[0,2,4,3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],376233984000,by decide +kernel⟩,
   ⟨777600,[1,2,4,3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-155520,[5,2,4,3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],-2579890176000,by decide +kernel⟩,
   ⟨-1382400,[0,1,5,3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2764800,[0,2,5,3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],376233984000,by decide +kernel⟩,
   ⟨-1382400,[1,2,5,3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join18 : run terminal (tail 15) [3,2,3,1,2,0,1,2,3,0,4,3,2,1,0] = 2154724274995200000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data18 (by decide +kernel)).trans (by decide +kernel)

private def data19 : List (Entry terminal (tail 18)) :=
  [⟨552960,[0,2,4,1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],806215680000,by decide +kernel⟩,
   ⟨172800,[3,2,4,1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨311040,[5,2,4,1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-829440,[0,3,4,1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-207360,[5,3,4,1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],-2149908480000,by decide +kernel⟩,
   ⟨-921600,[0,2,5,1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],806215680000,by decide +kernel⟩,
   ⟨-460800,[3,2,5,1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1382400,[0,3,5,1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join19 : run terminal (tail 15) [1,2,1,3,2,0,1,2,3,0,4,3,2,1,0] = 148601674137600000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data19 (by decide +kernel)).trans (by decide +kernel)

private def data20 : List (Entry terminal (tail 18)) :=
  [⟨276480,[0,1,4,3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨69120,[5,1,4,3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],4299816960000,by decide +kernel⟩,
   ⟨-552960,[0,2,4,3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],-376233984000,by decide +kernel⟩,
   ⟨259200,[1,2,4,3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-51840,[5,2,4,3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],-1719926784000,by decide +kernel⟩,
   ⟨-691200,[0,1,5,3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1382400,[0,2,5,3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],-376233984000,by decide +kernel⟩,
   ⟨-691200,[1,2,5,3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join20 : run terminal (tail 15) [3,2,1,3,2,0,1,2,3,0,4,3,2,1,0] = 74300837068800000 :=
  (assemble terminal ((tail 15).take 3) (tail 18) _ data20 (by decide +kernel)).trans (by decide +kernel)

private def data21 : List (Entry terminal (tail 15)) :=
  [⟨15552,[1,2,3,1,2,0,1,2,3,0,4,3,2,1,0],1486016741376000000,join17⟩,
   ⟨-15552,[3,2,3,1,2,0,1,2,3,0,4,3,2,1,0],2154724274995200000,join18⟩,
   ⟨-15552,[1,2,1,3,2,0,1,2,3,0,4,3,2,1,0],148601674137600000,join19⟩,
   ⟨15552,[3,2,1,3,2,0,1,2,3,0,4,3,2,1,0],74300837068800000,join20⟩]

theorem join21 : run terminal (tail 10) [0,1,2,3,0,4,3,2,1,0] = -11555266180939776000000 :=
  (assemble terminal ((tail 10).take 5) (tail 15) _ data21 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid11Blocks
