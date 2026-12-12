import MathPapers.Combinatorics.BKWElevenHighGrid11Blocks1

namespace MathPapers.Combinatorics.BKWElevenHighGrid11Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data22 : List (Entry terminal (tail 20)) :=
  [⟨-6480,[0,3,1,2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨6480,[1,3,1,2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1440,[0,1,3,2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],17915904000,by decide +kernel⟩,
   ⟨-1440,[3,1,3,2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨4320,[0,1,5,2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],13436928000,by decide +kernel⟩,
   ⟨-4320,[3,1,5,2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨6480,[0,3,5,2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6480,[1,3,5,2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join22 : run terminal (tail 17) [2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0] = 25798901760000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data22 (by decide +kernel)).trans (by decide +kernel)

private def data23 : List (Entry terminal (tail 17)) :=
  [⟨-4320,[1,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],154793410560000,by decide +kernel⟩,
   ⟨17280,[2,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],25798901760000,join22⟩,
   ⟨-12960,[3,4,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨5760,[1,5,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-23040,[2,5,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],-25798901760000,by decide +kernel⟩,
   ⟨17280,[3,5,0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join23 : run terminal (tail 15) [0,3,2,1,0,2,1,2,3,0,4,3,2,1,0] = 371504185344000000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data23 (by decide +kernel)).trans (by decide +kernel)

private def data24 : List (Entry terminal (tail 20)) :=
  [⟨-9216,[0,3,0,2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],5598720000,by decide +kernel⟩,
   ⟨9216,[1,3,0,2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨2880,[1,0,3,2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2880,[3,0,3,2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨8640,[1,0,5,2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8640,[3,0,5,2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨3456,[0,3,5,2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-3456,[1,3,5,2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join24 : run terminal (tail 17) [2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0] = -51597803520000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data24 (by decide +kernel)).trans (by decide +kernel)

private def data25 : List (Entry terminal (tail 17)) :=
  [⟨-144,[2,0,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨144,[3,0,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],-386983526400000,by decide +kernel⟩,
   ⟨6480,[2,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],-51597803520000,join24⟩,
   ⟨-6480,[3,4,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],-77396705280000,by decide +kernel⟩,
   ⟨-9216,[2,5,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],-64497254400000,by decide +kernel⟩,
   ⟨9216,[3,5,1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join25 : run terminal (tail 15) [1,3,2,1,0,2,1,2,3,0,4,3,2,1,0] = 705857952153600000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data25 (by decide +kernel)).trans (by decide +kernel)

private def data26 : List (Entry terminal (tail 20)) :=
  [⟨-6480,[0,3,1,2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨6480,[1,3,1,2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨1440,[0,1,3,2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨-1440,[3,1,3,2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨4320,[0,1,5,2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨-4320,[3,1,5,2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨6480,[0,3,5,2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-6480,[1,3,5,2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join26 : run terminal (tail 17) [2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0] = 51597803520000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data26 (by decide +kernel)).trans (by decide +kernel)

private def data27 : List (Entry terminal (tail 17)) :=
  [⟨-4320,[1,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],103195607040000,by decide +kernel⟩,
   ⟨17280,[2,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],51597803520000,join26⟩,
   ⟨-12960,[3,4,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨5760,[1,5,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-23040,[2,5,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],25798901760000,by decide +kernel⟩,
   ⟨17280,[3,5,0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join27 : run terminal (tail 15) [0,1,2,3,0,2,1,2,3,0,4,3,2,1,0] = -148601674137600000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data27 (by decide +kernel)).trans (by decide +kernel)

private def data28 : List (Entry terminal (tail 20)) :=
  [⟨9216,[0,1,0,2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],-7838208000,by decide +kernel⟩,
   ⟨-9216,[3,1,0,2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-12960,[1,0,1,2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨12960,[3,0,1,2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨12960,[1,0,5,2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-12960,[3,0,5,2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨-3456,[0,1,5,2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],8957952000,by decide +kernel⟩,
   ⟨3456,[3,1,5,2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩]

theorem join28 : run terminal (tail 17) [2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0] = -103195607040000 :=
  (assemble terminal ((tail 17).take 3) (tail 20) _ data28 (by decide +kernel)).trans (by decide +kernel)

private def data29 : List (Entry terminal (tail 17)) :=
  [⟨-432,[1,0,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],515978035200000,by decide +kernel⟩,
   ⟨432,[2,0,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],-154793410560000,by decide +kernel⟩,
   ⟨2160,[1,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],103195607040000,by decide +kernel⟩,
   ⟨-2160,[2,4,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],-103195607040000,join28⟩,
   ⟨-4608,[1,5,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],0,by decide +kernel⟩,
   ⟨4608,[2,5,3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],-90296156160000,by decide +kernel⟩]

theorem join29 : run terminal (tail 15) [3,1,2,3,0,2,1,2,3,0,4,3,2,1,0] = -260052929740800000 :=
  (assemble terminal ((tail 15).take 2) (tail 17) _ data29 (by decide +kernel)).trans (by decide +kernel)

private def data30 : List (Entry terminal (tail 15)) :=
  [⟨-31104,[0,3,2,1,0,2,1,2,3,0,4,3,2,1,0],371504185344000000,join23⟩,
   ⟨31104,[1,3,2,1,0,2,1,2,3,0,4,3,2,1,0],705857952153600000,join25⟩,
   ⟨10368,[0,1,2,3,0,2,1,2,3,0,4,3,2,1,0],-148601674137600000,join27⟩,
   ⟨-10368,[3,1,2,3,0,2,1,2,3,0,4,3,2,1,0],-260052929740800000,join29⟩]

theorem join30 : run terminal (tail 10) [2,1,2,3,0,4,3,2,1,0] = 11555266180939776000000 :=
  (assemble terminal ((tail 10).take 5) (tail 15) _ data30 (by decide +kernel)).trans (by decide +kernel)

private def data31 : List (Entry terminal (tail 10)) :=
  [⟨1296,[1,0,2,3,0,4,3,2,1,0],-8088686326657843200000,join7⟩,
   ⟨-1296,[2,0,2,3,0,4,3,2,1,0],8088686326657843200000,join14⟩,
   ⟨-648,[0,1,2,3,0,4,3,2,1,0],-11555266180939776000000,join21⟩,
   ⟨648,[2,1,2,3,0,4,3,2,1,0],11555266180939776000000,join30⟩]

theorem join31 : run terminal (tail 5) [4,3,2,1,0] = -5990249988199179878400000 :=
  (assemble terminal ((tail 5).take 5) (tail 10) _ data31 (by decide +kernel)).trans (by decide +kernel)

private def data32 : List (Entry terminal (tail 5)) :=
  [⟨288,[4,3,2,1,0],-5990249988199179878400000,join31⟩]

theorem join32 : run terminal (tail 0) [] = -1725191996601363804979200000 :=
  (assemble terminal ((tail 0).take 5) (tail 5) _ data32 (by decide +kernel)).trans (by decide +kernel)

theorem numerical : run terminal prefixRows [] = -1725191996601363804979200000 := join32

end MathPapers.Combinatorics.BKWElevenHighGrid11Blocks
