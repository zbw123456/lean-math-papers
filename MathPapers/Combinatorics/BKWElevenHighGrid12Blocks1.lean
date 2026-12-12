import MathPapers.Combinatorics.BKWElevenHighGrid12Blocks0

namespace MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data25 : List (Entry terminal (tail 13)) :=
  [⟨864,[3,0,2,2,1,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨1728,[0,3,2,2,1,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-3456,[0,4,2,2,1,0,4,2,3,1,2,1,0],-20328709022023680000,join20⟩,
   ⟨864,[3,4,2,2,1,0,4,2,3,1,2,1,0],-158349943961026560000,join22⟩,
   ⟨-1296,[2,0,3,2,1,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨2592,[0,4,3,2,1,0,4,2,3,1,2,1,0],-160489808068608000000,join23⟩,
   ⟨-1296,[2,4,3,2,1,0,4,2,3,1,2,1,0],710434883717038080000,join24⟩]

theorem join25 : run terminal (tail 9) [1,0,4,2,3,1,2,1,0] = -1403271525013326397440000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data25 (by decide +kernel)).trans (by decide +kernel)

private def data26 : List (Entry terminal (tail 19)) :=
  [⟨23040,[3,0,3,2,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-138240,[4,0,3,2,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0],11179524096000,by decide +kernel⟩,
   ⟨138240,[5,0,3,2,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨1152,[0,3,3,2,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-17280,[4,3,3,2,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0],17199267840000,by decide +kernel⟩,
   ⟨27648,[5,3,3,2,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0],51597803520000,by decide +kernel⟩]

theorem join26 : run terminal (tail 16) [2,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0] = -416084687585280000 :=
  (assemble terminal ((tail 16).take 3) (tail 19) _ data26 (by decide +kernel)).trans (by decide +kernel)

private def data27 : List (Entry terminal (tail 16)) :=
  [⟨-15552,[2,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0],-416084687585280000,join26⟩,
   ⟨31104,[3,1,1,0,4,3,1,2,0,4,2,3,1,2,1,0],-386364352757760000,by decide +kernel⟩,
   ⟨-15552,[3,2,1,0,4,3,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨7776,[2,0,0,1,4,3,1,2,0,4,2,3,1,2,1,0],-3011660595855360000,by decide +kernel⟩,
   ⟨-15552,[3,0,0,1,4,3,1,2,0,4,2,3,1,2,1,0],-1238347284480000000,by decide +kernel⟩,
   ⟨2592,[0,2,0,1,4,3,1,2,0,4,2,3,1,2,1,0],-5230778929643520000,by decide +kernel⟩,
   ⟨5184,[3,2,0,1,4,3,1,2,0,4,2,3,1,2,1,0],832169375170560000,by decide +kernel⟩]

theorem join27 : run terminal (tail 12) [4,3,1,2,0,4,2,3,1,2,1,0] = -18950636536741232640000 :=
  (assemble terminal ((tail 12).take 4) (tail 16) _ data27 (by decide +kernel)).trans (by decide +kernel)

private def data28 : List (Entry terminal (tail 12)) :=
  [⟨72,[0,1,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨144,[3,1,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-216,[4,1,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-216,[0,3,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨144,[1,3,1,2,0,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨72,[4,3,1,2,0,4,2,3,1,2,1,0],-18950636536741232640000,join27⟩]

theorem join28 : run terminal (tail 9) [2,0,4,2,3,1,2,1,0] = -1364445830645368750080000 :=
  (assemble terminal ((tail 9).take 3) (tail 12) _ data28 (by decide +kernel)).trans (by decide +kernel)

private def data29 : List (Entry terminal (tail 18)) :=
  [⟨-41472,[0,3,2,0,2,1,4,3,1,0,2,4,2,3,1,2,1,0],-5778953994240000,by decide +kernel⟩,
   ⟨-20736,[3,3,2,0,2,1,4,3,1,0,2,4,2,3,1,2,1,0],28894769971200000,by decide +kernel⟩,
   ⟨62208,[0,2,3,0,2,1,4,3,1,0,2,4,2,3,1,2,1,0],1444738498560000,by decide +kernel⟩,
   ⟨-20736,[3,3,0,2,2,1,4,3,1,0,2,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨20736,[0,0,3,2,2,1,4,3,1,0,2,4,2,3,1,2,1,0],0,by decide +kernel⟩]

theorem join29 : run terminal (tail 13) [1,4,3,1,0,2,4,2,3,1,2,1,0] = -269622877555261440000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data29 (by decide +kernel)).trans (by decide +kernel)

private def data30 : List (Entry terminal (tail 18)) :=
  [⟨-62208,[3,3,0,1,1,2,4,3,1,0,2,4,2,3,1,2,1,0],-11764299202560000,by decide +kernel⟩,
   ⟨62208,[0,0,3,1,1,2,4,3,1,0,2,4,2,3,1,2,1,0],-4334215495680000,by decide +kernel⟩]

theorem join30 : run terminal (tail 13) [2,4,3,1,0,2,4,2,3,1,2,1,0] = 462210647237591040000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data30 (by decide +kernel)).trans (by decide +kernel)

private def data31 : List (Entry terminal (tail 13)) :=
  [⟨2592,[2,3,1,1,0,2,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-5184,[2,4,1,1,0,2,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨2592,[3,4,1,1,0,2,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-864,[2,1,3,1,0,2,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨2592,[1,4,3,1,0,2,4,2,3,1,2,1,0],-269622877555261440000,join29⟩,
   ⟨-1728,[2,4,3,1,0,2,4,2,3,1,2,1,0],462210647237591040000,join30⟩]

theorem join31 : run terminal (tail 9) [0,2,4,2,3,1,2,1,0] = -1497562497049794969600000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data31 (by decide +kernel)).trans (by decide +kernel)

private def data32 : List (Entry terminal (tail 18)) :=
  [⟨15552,[3,3,0,1,3,2,4,0,0,1,2,4,2,3,1,2,1,0],2012314337280000,by decide +kernel⟩,
   ⟨-15552,[3,1,0,3,3,2,4,0,0,1,2,4,2,3,1,2,1,0],670771445760000,by decide +kernel⟩]

theorem join32 : run terminal (tail 13) [2,4,0,0,1,2,4,2,3,1,2,1,0] = 20863675048919040000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data32 (by decide +kernel)).trans (by decide +kernel)

private def data33 : List (Entry terminal (tail 18)) :=
  [⟨62208,[3,2,0,1,2,3,4,0,0,1,2,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-62208,[3,1,0,2,2,3,4,0,0,1,2,4,2,3,1,2,1,0],0,by decide +kernel⟩]

theorem join33 : run terminal (tail 13) [3,4,0,0,1,2,4,2,3,1,2,1,0] = 0 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data33 (by decide +kernel)).trans (by decide +kernel)

private def data34 : List (Entry terminal (tail 18)) :=
  [⟨-124416,[0,3,2,1,2,0,4,3,0,1,2,4,2,3,1,2,1,0],-4334215495680000,by decide +kernel⟩,
   ⟨-62208,[3,3,2,1,2,0,4,3,0,1,2,4,2,3,1,2,1,0],23528598405120000,by decide +kernel⟩,
   ⟨248832,[0,2,3,1,2,0,4,3,0,1,2,4,2,3,1,2,1,0],464380231680000,by decide +kernel⟩,
   ⟨-62208,[0,1,3,2,2,0,4,3,0,1,2,4,2,3,1,2,1,0],0,by decide +kernel⟩]

theorem join34 : run terminal (tail 13) [0,4,3,0,1,2,4,2,3,1,2,1,0] = -808868632665784320000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data34 (by decide +kernel)).trans (by decide +kernel)

private def data35 : List (Entry terminal (tail 18)) :=
  [⟨124416,[0,1,3,0,0,2,4,3,0,1,2,4,2,3,1,2,1,0],-11557907988480000,by decide +kernel⟩,
   ⟨-124416,[3,3,0,1,0,2,4,3,0,1,2,4,2,3,1,2,1,0],-25386119331840000,by decide +kernel⟩]

theorem join35 : run terminal (tail 13) [2,4,3,0,1,2,4,2,3,1,2,1,0] = 1720450742495477760000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data35 (by decide +kernel)).trans (by decide +kernel)

private def data36 : List (Entry terminal (tail 13)) :=
  [⟨1728,[2,3,0,0,1,2,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-3456,[2,4,0,0,1,2,4,2,3,1,2,1,0],20863675048919040000,join32⟩,
   ⟨1728,[3,4,0,0,1,2,4,2,3,1,2,1,0],0,join33⟩,
   ⟨-432,[2,0,3,0,1,2,4,2,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨864,[0,4,3,0,1,2,4,2,3,1,2,1,0],-808868632665784320000,join34⟩,
   ⟨-432,[2,4,3,0,1,2,4,2,3,1,2,1,0],1720450742495477760000,join35⟩]

theorem join36 : run terminal (tail 9) [1,2,4,2,3,1,2,1,0] = -1514202080350348247040000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data36 (by decide +kernel)).trans (by decide +kernel)

private def data37 : List (Entry terminal (tail 9)) :=
  [⟨-5184,[1,0,4,2,3,1,2,1,0],-1403271525013326397440000,join25⟩,
   ⟨5184,[2,0,4,2,3,1,2,1,0],-1364445830645368750080000,join28⟩,
   ⟨5184,[0,2,4,2,3,1,2,1,0],-1497562497049794969600000,join31⟩,
   ⟨-5184,[1,2,4,2,3,1,2,1,0],-1514202080350348247040000,join36⟩,
   ⟨5184,[1,0,2,4,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-5184,[2,0,2,4,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨-5184,[0,2,2,4,3,1,2,1,0],0,by decide +kernel⟩,
   ⟨5184,[1,2,2,4,3,1,2,1,0],0,by decide +kernel⟩]

theorem join37 : run terminal (tail 5) [3,1,2,1,0] = 287531999433560634163200000 :=
  (assemble terminal ((tail 5).take 4) (tail 9) _ data37 (by decide +kernel)).trans (by decide +kernel)

private def data38 : List (Entry terminal (tail 22)) :=
  [⟨99532800,[0,5,3,4,0,1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],-290304000,by decide +kernel⟩,
   ⟨-33177600,[2,5,3,4,0,1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],-945561600,by decide +kernel⟩,
   ⟨-119439360,[0,0,0,4,3,1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],306892800,by decide +kernel⟩,
   ⟨39813120,[2,0,0,4,3,1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨19906560,[0,5,0,4,3,1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],306892800,by decide +kernel⟩,
   ⟨-6635520,[2,5,0,4,3,1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨447897600,[0,0,0,5,3,1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨-149299200,[2,0,0,5,3,1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩]

theorem join38 : run terminal (tail 17) [1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0] = 150252803850240000 :=
  (assemble terminal ((tail 17).take 5) (tail 22) _ data38 (by decide +kernel)).trans (by decide +kernel)

private def data39 : List (Entry terminal (tail 17)) :=
  [⟨-20736,[1,3,2,3,0,4,1,3,2,0,4,2,1,3,2,1,0],66457970933760000,by decide +kernel⟩,
   ⟨20736,[1,2,3,3,0,4,1,3,2,0,4,2,1,3,2,1,0],150252803850240000,join38⟩,
   ⟨10368,[1,2,0,0,3,4,1,3,2,0,4,2,1,3,2,1,0],-250971716321280000,by decide +kernel⟩,
   ⟨-10368,[1,0,2,0,3,4,1,3,2,0,4,2,1,3,2,1,0],-412782428160000000,by decide +kernel⟩]

theorem join39 : run terminal (tail 12) [4,1,3,2,0,4,2,1,3,2,1,0] = 3415223115699978240000 :=
  (assemble terminal ((tail 12).take 5) (tail 17) _ data39 (by decide +kernel)).trans (by decide +kernel)

private def data40 : List (Entry terminal (tail 16)) :=
  [⟨-15552,[2,1,1,0,4,3,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨31104,[3,1,1,0,4,3,3,2,0,4,2,1,3,2,1,0],2407347121029120000,by decide +kernel⟩,
   ⟨-15552,[3,2,1,0,4,3,3,2,0,4,2,1,3,2,1,0],3749715577405440000,by decide +kernel⟩,
   ⟨7776,[2,0,0,1,4,3,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-15552,[3,0,0,1,4,3,3,2,0,4,2,1,3,2,1,0],5983694078607360000,by decide +kernel⟩,
   ⟨2592,[0,2,0,1,4,3,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨5184,[3,2,0,1,4,3,3,2,0,4,2,1,3,2,1,0],11145125560320000000,by decide +kernel⟩]

theorem join40 : run terminal (tail 12) [4,3,3,2,0,4,2,1,3,2,1,0] = -18719531213122437120000 :=
  (assemble terminal ((tail 12).take 4) (tail 16) _ data40 (by decide +kernel)).trans (by decide +kernel)

private def data41 : List (Entry terminal (tail 12)) :=
  [⟨72,[0,1,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨144,[3,1,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-216,[4,1,3,2,0,4,2,1,3,2,1,0],3415223115699978240000,join39⟩,
   ⟨-216,[0,3,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨144,[1,3,3,2,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨72,[4,3,3,2,0,4,2,1,3,2,1,0],-18719531213122437120000,join40⟩]

theorem join41 : run terminal (tail 9) [2,0,4,2,1,3,2,1,0] = -2085494440336010772480000 :=
  (assemble terminal ((tail 9).take 3) (tail 12) _ data41 (by decide +kernel)).trans (by decide +kernel)

private def data42 : List (Entry terminal (tail 18)) :=
  [⟨-62208,[0,1,3,2,2,0,4,1,2,3,0,4,2,1,3,2,1,0],-240789749760000,by decide +kernel⟩,
   ⟨41472,[0,1,2,3,2,0,4,1,2,3,0,4,2,1,3,2,1,0],-1307144355840000,by decide +kernel⟩,
   ⟨20736,[3,1,2,3,2,0,4,1,2,3,0,4,2,1,3,2,1,0],10663546060800000,by decide +kernel⟩]

theorem join42 : run terminal (tail 13) [0,4,1,2,3,0,4,2,1,3,2,1,0] = 181888449144422400000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data42 (by decide +kernel)).trans (by decide +kernel)

private def data43 : List (Entry terminal (tail 18)) :=
  [⟨-41472,[0,1,3,0,0,2,4,1,2,3,0,4,2,1,3,2,1,0],-11076328488960000,by decide +kernel⟩,
   ⟨41472,[3,1,0,3,0,2,4,1,2,3,0,4,2,1,3,2,1,0],-12314675773440000,by decide +kernel⟩]

theorem join43 : run terminal (tail 13) [2,4,1,2,3,0,4,2,1,3,2,1,0] = -51356738581954560000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data43 (by decide +kernel)).trans (by decide +kernel)

private def data44 : List (Entry terminal (tail 23)) :=
  [⟨-1433272320,[1,0,0,0,4,3,3,2,1,1,0,4,2,2,3,0,4,2,1,3,2,1,0],5875200,by decide +kernel⟩,
   ⟨447897600,[1,0,1,0,4,3,3,2,1,1,0,4,2,2,3,0,4,2,1,3,2,1,0],5875200,by decide +kernel⟩,
   ⟨89579520,[1,0,5,0,4,3,3,2,1,1,0,4,2,2,3,0,4,2,1,3,2,1,0],5875200,by decide +kernel⟩,
   ⟨3583180800,[1,0,0,0,5,3,3,2,1,1,0,4,2,2,3,0,4,2,1,3,2,1,0],8294400,by decide +kernel⟩,
   ⟨-1194393600,[1,0,1,0,5,3,3,2,1,1,0,4,2,2,3,0,4,2,1,3,2,1,0],8294400,by decide +kernel⟩]

theorem join44 : run terminal (tail 18) [3,3,2,1,1,0,4,2,2,3,0,4,2,1,3,2,1,0] = 14550580592640000 :=
  (assemble terminal ((tail 18).take 5) (tail 23) _ data44 (by decide +kernel)).trans (by decide +kernel)

private def data45 : List (Entry terminal (tail 22)) :=
  [⟨-6635520,[0,0,0,4,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],423014400,by decide +kernel⟩,
   ⟨-13271040,[3,0,0,4,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨2073600,[0,1,0,4,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],423014400,by decide +kernel⟩,
   ⟨4147200,[3,1,0,4,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨414720,[0,5,0,4,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],423014400,by decide +kernel⟩,
   ⟨829440,[3,5,0,4,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨24883200,[0,0,0,5,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],522547200,by decide +kernel⟩,
   ⟨49766400,[3,0,0,5,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-8294400,[0,1,0,5,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],522547200,by decide +kernel⟩,
   ⟨-16588800,[3,1,0,5,3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩]

theorem join45 : run terminal (tail 18) [3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0] = 6914105671680000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data45 (by decide +kernel)).trans (by decide +kernel)

private def data46 : List (Entry terminal (tail 18)) :=
  [⟨-31104,[0,3,2,1,1,0,4,2,2,3,0,4,2,1,3,2,1,0],-18575209267200000,by decide +kernel⟩,
   ⟨-15552,[3,3,2,1,1,0,4,2,2,3,0,4,2,1,3,2,1,0],14550580592640000,join44⟩,
   ⟨31104,[0,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],-9597191454720000,by decide +kernel⟩,
   ⟨15552,[3,1,2,3,1,0,4,2,2,3,0,4,2,1,3,2,1,0],6914105671680000,join45⟩]

theorem join46 : run terminal (tail 13) [0,4,2,2,3,0,4,2,1,3,2,1,0] = 160489808068608000000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data46 (by decide +kernel)).trans (by decide +kernel)

private def data47 : List (Entry terminal (tail 22)) :=
  [⟨9953280,[1,0,0,4,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],423014400,by decide +kernel⟩,
   ⟨-29859840,[3,0,0,4,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],141004800,by decide +kernel⟩,
   ⟨-3110400,[1,1,0,4,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],423014400,by decide +kernel⟩,
   ⟨9331200,[3,1,0,4,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],141004800,by decide +kernel⟩,
   ⟨-622080,[1,5,0,4,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],423014400,by decide +kernel⟩,
   ⟨1866240,[3,5,0,4,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],141004800,by decide +kernel⟩,
   ⟨-37324800,[1,0,0,5,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],522547200,by decide +kernel⟩,
   ⟨111974400,[3,0,0,5,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],199065600,by decide +kernel⟩,
   ⟨12441600,[1,1,0,5,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],522547200,by decide +kernel⟩,
   ⟨-37324800,[3,1,0,5,3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],199065600,by decide +kernel⟩]

theorem join47 : run terminal (tail 18) [3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0] = 1857520926720000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data47 (by decide +kernel)).trans (by decide +kernel)

private def data48 : List (Entry terminal (tail 18)) :=
  [⟨-27648,[0,3,2,0,0,1,4,2,2,3,0,4,2,1,3,2,1,0],-35989467955200000,by decide +kernel⟩,
   ⟨-13824,[3,3,2,0,0,1,4,2,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨27648,[0,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],-13931406950400000,by decide +kernel⟩,
   ⟨13824,[3,0,2,3,0,1,4,2,2,3,0,4,2,1,3,2,1,0],1857520926720000,join47⟩]

theorem join48 : run terminal (tail 13) [1,4,2,2,3,0,4,2,1,3,2,1,0] = 635539639951687680000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data48 (by decide +kernel)).trans (by decide +kernel)

private def data49 : List (Entry terminal (tail 13)) :=
  [⟨1296,[2,0,1,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2592,[0,4,1,2,3,0,4,2,1,3,2,1,0],181888449144422400000,join42⟩,
   ⟨1296,[2,4,1,2,3,0,4,2,1,3,2,1,0],-51356738581954560000,join43⟩,
   ⟨-2592,[1,0,2,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨1728,[0,1,2,2,3,0,4,2,1,3,2,1,0],0,by decide +kernel⟩,
   ⟨3456,[0,4,2,2,3,0,4,2,1,3,2,1,0],160489808068608000000,join46⟩,
   ⟨-2592,[1,4,2,2,3,0,4,2,1,3,2,1,0],635539639951687680000,join48⟩]

theorem join49 : run terminal (tail 9) [3,0,4,2,1,3,2,1,0] = -1630679163454221189120000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data49 (by decide +kernel)).trans (by decide +kernel)

end MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
