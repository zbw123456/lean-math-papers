import MathPapers.Combinatorics.BKWElevenHighGrid12Blocks2

namespace MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
open BKWHostSixLight (Row)
open BKWElevenHighEnd
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def data75 : List (Entry terminal (tail 22)) :=
  [⟨19906560,[2,0,0,4,3,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],597196800,by decide +kernel⟩,
   ⟨-29859840,[3,0,0,4,3,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨-3317760,[2,5,0,4,3,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],597196800,by decide +kernel⟩,
   ⟨4976640,[3,5,0,4,3,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨-74649600,[2,0,0,5,3,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],734054400,by decide +kernel⟩,
   ⟨111974400,[3,0,0,5,3,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],514252800,by decide +kernel⟩]

theorem join75 : run terminal (tail 18) [3,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0] = 2786281390080000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data75 (by decide +kernel)).trans (by decide +kernel)

private def data76 : List (Entry terminal (tail 18)) :=
  [⟨-27648,[0,3,2,0,0,1,4,2,1,3,0,4,1,2,3,2,1,0],-21051903836160000,by decide +kernel⟩,
   ⟨-55296,[3,3,2,0,0,1,4,2,1,3,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨41472,[0,2,3,0,0,1,4,2,1,3,0,4,1,2,3,2,1,0],-14034602557440000,by decide +kernel⟩,
   ⟨41472,[2,2,3,0,0,1,4,2,1,3,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨20736,[2,2,0,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],-20329534586880000,by decide +kernel⟩,
   ⟨-41472,[3,2,0,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],-15892123484160000,by decide +kernel⟩,
   ⟨6912,[0,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],-4643802316800000,by decide +kernel⟩,
   ⟨13824,[3,0,2,3,0,1,4,2,1,3,0,4,1,2,3,2,1,0],2786281390080000,join75⟩]

theorem join76 : run terminal (tail 13) [1,4,2,1,3,0,4,1,2,3,2,1,0] = 243944508264284160000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data76 (by decide +kernel)).trans (by decide +kernel)

private def data77 : List (Entry terminal (tail 13)) :=
  [⟨648,[2,0,1,1,3,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨1296,[0,2,1,1,3,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-3888,[0,4,1,1,3,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨1944,[2,4,1,1,3,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-1296,[1,0,2,1,3,0,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨5184,[0,4,2,1,3,0,4,1,2,3,2,1,0],-231105323618795520000,join74⟩,
   ⟨-3888,[1,4,2,1,3,0,4,1,2,3,2,1,0],243944508264284160000,join76⟩]

theorem join77 : run terminal (tail 9) [3,0,4,1,2,3,2,1,0] = -2146506245771372789760000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data77 (by decide +kernel)).trans (by decide +kernel)

private def data78 : List (Entry terminal (tail 22)) :=
  [⟨-19906560,[0,0,3,4,2,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-514252800,by decide +kernel⟩,
   ⟨13271040,[1,0,3,4,2,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-771379200,by decide +kernel⟩,
   ⟨7464960,[0,5,3,4,2,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-514252800,by decide +kernel⟩,
   ⟨-4976640,[1,5,3,4,2,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-771379200,by decide +kernel⟩,
   ⟨74649600,[0,0,3,5,2,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-609638400,by decide +kernel⟩,
   ⟨-49766400,[1,0,3,5,2,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-945561600,by decide +kernel⟩]

theorem join78 : run terminal (tail 18) [2,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0] = 1547934105600000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data78 (by decide +kernel)).trans (by decide +kernel)

private def data79 : List (Entry terminal (tail 22)) :=
  [⟨-29859840,[0,0,2,4,3,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-209433600,by decide +kernel⟩,
   ⟨19906560,[1,0,2,4,3,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-398131200,by decide +kernel⟩,
   ⟨4976640,[0,5,2,4,3,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-209433600,by decide +kernel⟩,
   ⟨-3317760,[1,5,2,4,3,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-398131200,by decide +kernel⟩,
   ⟨111974400,[0,0,2,5,3,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-257126400,by decide +kernel⟩,
   ⟨-74649600,[1,0,2,5,3,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],-514252800,by decide +kernel⟩]

theorem join79 : run terminal (tail 18) [3,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0] = 8204050759680000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data79 (by decide +kernel)).trans (by decide +kernel)

private def data80 : List (Entry terminal (tail 22)) :=
  [⟨-19906560,[1,0,0,4,3,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨9953280,[2,0,0,4,3,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],167961600,by decide +kernel⟩,
   ⟨3317760,[1,5,0,4,3,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨-1658880,[2,5,0,4,3,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],167961600,by decide +kernel⟩,
   ⟨74649600,[1,0,0,5,3,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],514252800,by decide +kernel⟩,
   ⟨-37324800,[2,0,0,5,3,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],236390400,by decide +kernel⟩]

theorem join80 : run terminal (tail 18) [3,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0] = 24354163261440000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data80 (by decide +kernel)).trans (by decide +kernel)

private def data81 : List (Entry terminal (tail 18)) :=
  [⟨-10368,[0,2,3,0,3,1,4,2,3,0,1,4,1,2,3,2,1,0],6191736422400000,by decide +kernel⟩,
   ⟨-10368,[2,2,3,0,3,1,4,2,3,0,1,4,1,2,3,2,1,0],52216977162240000,by decide +kernel⟩,
   ⟨-5184,[2,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],1547934105600000,join78⟩,
   ⟨10368,[3,2,0,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],8204050759680000,join79⟩,
   ⟨5184,[0,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨10368,[3,0,2,3,3,1,4,2,3,0,1,4,1,2,3,2,1,0],24354163261440000,join80⟩]

theorem join81 : run terminal (tail 13) [1,4,2,3,0,1,4,1,2,3,2,1,0] = -276042469878005760000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data81 (by decide +kernel)).trans (by decide +kernel)

private def data82 : List (Entry terminal (tail 18)) :=
  [⟨-62208,[0,1,2,0,1,3,4,2,3,0,1,4,1,2,3,2,1,0],-14034602557440000,by decide +kernel⟩,
   ⟨-124416,[3,1,2,0,1,3,4,2,3,0,1,4,1,2,3,2,1,0],17388459786240000,by decide +kernel⟩,
   ⟨-46656,[2,2,0,1,1,3,4,2,3,0,1,4,1,2,3,2,1,0],-23941380833280000,by decide +kernel⟩,
   ⟨93312,[3,2,0,1,1,3,4,2,3,0,1,4,1,2,3,2,1,0],-13983004753920000,by decide +kernel⟩,
   ⟨46656,[0,0,2,1,1,3,4,2,3,0,1,4,1,2,3,2,1,0],-10938734346240000,by decide +kernel⟩,
   ⟨93312,[3,0,2,1,1,3,4,2,3,0,1,4,1,2,3,2,1,0],16150112501760000,by decide +kernel⟩]

theorem join82 : run terminal (tail 13) [3,4,2,3,0,1,4,1,2,3,2,1,0] = -481469424205824000000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data82 (by decide +kernel)).trans (by decide +kernel)

private def data83 : List (Entry terminal (tail 22)) :=
  [⟨-22118400,[0,2,2,4,0,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0],-439603200,by decide +kernel⟩,
   ⟨11059200,[1,2,2,4,0,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0],-846028800,by decide +kernel⟩,
   ⟨22118400,[0,5,2,4,0,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0],-439603200,by decide +kernel⟩,
   ⟨-11059200,[1,5,2,4,0,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0],-846028800,by decide +kernel⟩,
   ⟨62208000,[0,2,2,5,0,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0],-530841600,by decide +kernel⟩,
   ⟨-31104000,[1,2,2,5,0,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0],-1061683200,by decide +kernel⟩]

theorem join83 : run terminal (tail 18) [0,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0] = 0 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data83 (by decide +kernel)).trans (by decide +kernel)

private def data84 : List (Entry terminal (tail 18)) :=
  [⟨-31104,[0,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0],0,join83⟩,
   ⟨-31104,[2,2,3,0,2,1,4,3,3,0,1,4,1,2,3,2,1,0],47951558737920000,by decide +kernel⟩,
   ⟨31104,[0,0,3,2,2,1,4,3,3,0,1,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨31104,[2,0,3,2,2,1,4,3,3,0,1,4,1,2,3,2,1,0],29926726041600000,by decide +kernel⟩]

theorem join84 : run terminal (tail 13) [1,4,3,3,0,1,4,1,2,3,2,1,0] = -560644396186337280000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data84 (by decide +kernel)).trans (by decide +kernel)

private def data85 : List (Entry terminal (tail 18)) :=
  [⟨-93312,[0,1,3,0,1,2,4,3,3,0,1,4,1,2,3,2,1,0],-16511297126400000,by decide +kernel⟩,
   ⟨-93312,[2,1,3,0,1,2,4,3,3,0,1,4,1,2,3,2,1,0],23425402798080000,by decide +kernel⟩,
   ⟨93312,[0,0,3,1,1,2,4,3,3,0,1,4,1,2,3,2,1,0],-13209037701120000,by decide +kernel⟩,
   ⟨93312,[2,0,3,1,1,2,4,3,3,0,1,4,1,2,3,2,1,0],19607165337600000,by decide +kernel⟩]

theorem join85 : run terminal (tail 13) [2,4,3,3,0,1,4,1,2,3,2,1,0] = -48146942420582400000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data85 (by decide +kernel)).trans (by decide +kernel)

private def data86 : List (Entry terminal (tail 13)) :=
  [⟨5184,[1,3,2,3,0,1,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-7776,[1,4,2,3,0,1,4,1,2,3,2,1,0],-276042469878005760000,join81⟩,
   ⟨2592,[3,4,2,3,0,1,4,1,2,3,2,1,0],-481469424205824000000,join82⟩,
   ⟨-2592,[1,2,3,3,0,1,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨7776,[1,4,3,3,0,1,4,1,2,3,2,1,0],-560644396186337280000,join84⟩,
   ⟨-5184,[2,4,3,3,0,1,4,1,2,3,2,1,0],-48146942420582400000,join85⟩]

theorem join86 : run terminal (tail 9) [0,1,4,1,2,3,2,1,0] = -3211439577006782545920000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data86 (by decide +kernel)).trans (by decide +kernel)

private def data87 : List (Entry terminal (tail 22)) :=
  [⟨-1382400,[1,2,2,4,3,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0],167961600,by decide +kernel⟩,
   ⟨-1382400,[3,2,2,4,3,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0],-209433600,by decide +kernel⟩,
   ⟨1382400,[1,5,2,4,3,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0],167961600,by decide +kernel⟩,
   ⟨1382400,[3,5,2,4,3,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0],-209433600,by decide +kernel⟩,
   ⟨6220800,[1,2,2,5,3,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0],194918400,by decide +kernel⟩,
   ⟨6220800,[3,2,2,5,3,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0],-257126400,by decide +kernel⟩]

theorem join87 : run terminal (tail 18) [3,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0] = -386983526400000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data87 (by decide +kernel)).trans (by decide +kernel)

private def data88 : List (Entry terminal (tail 18)) :=
  [⟨-62208,[2,3,0,2,2,1,4,0,0,3,1,4,1,2,3,2,1,0],-1960716533760000,by decide +kernel⟩,
   ⟨124416,[3,3,0,2,2,1,4,0,0,3,1,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨62208,[2,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0],-1066354606080000,by decide +kernel⟩,
   ⟨-124416,[3,2,0,3,2,1,4,0,0,3,1,4,1,2,3,2,1,0],-386983526400000,join87⟩]

theorem join88 : run terminal (tail 13) [1,4,0,0,3,1,4,1,2,3,2,1,0] = 103783409217699840000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data88 (by decide +kernel)).trans (by decide +kernel)

private def data89 : List (Entry terminal (tail 18)) :=
  [⟨-46656,[2,3,0,1,1,2,4,0,0,3,1,4,1,2,3,2,1,0],-6398127636480000,by decide +kernel⟩,
   ⟨93312,[3,3,0,1,1,2,4,0,0,3,1,4,1,2,3,2,1,0],-6398127636480000,by decide +kernel⟩,
   ⟨46656,[2,1,0,3,1,2,4,0,0,3,1,4,1,2,3,2,1,0],-1960716533760000,by decide +kernel⟩,
   ⟨-93312,[3,1,0,3,1,2,4,0,0,3,1,4,1,2,3,2,1,0],-2425096765440000,by decide +kernel⟩]

theorem join89 : run terminal (tail 13) [2,4,0,0,3,1,4,1,2,3,2,1,0] = -163699604229980160000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data89 (by decide +kernel)).trans (by decide +kernel)

private def data90 : List (Entry terminal (tail 22)) :=
  [⟨9953280,[2,0,0,4,3,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0],628300800,by decide +kernel⟩,
   ⟨-19906560,[3,0,0,4,3,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨-1658880,[2,5,0,4,3,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0],628300800,by decide +kernel⟩,
   ⟨3317760,[3,5,0,4,3,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨-37324800,[2,0,0,5,3,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0],771379200,by decide +kernel⟩,
   ⟨74649600,[3,0,0,5,3,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0],514252800,by decide +kernel⟩]

theorem join90 : run terminal (tail 18) [3,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0] = 8204050759680000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data90 (by decide +kernel)).trans (by decide +kernel)

private def data91 : List (Entry terminal (tail 18)) :=
  [⟨-46656,[0,3,2,1,1,0,4,2,0,3,1,4,1,2,3,2,1,0],-10938734346240000,by decide +kernel⟩,
   ⟨-93312,[3,3,2,1,1,0,4,2,0,3,1,4,1,2,3,2,1,0],16150112501760000,by decide +kernel⟩,
   ⟨93312,[0,2,3,1,1,0,4,2,0,3,1,4,1,2,3,2,1,0],-5469367173120000,by decide +kernel⟩,
   ⟨93312,[2,2,3,1,1,0,4,2,0,3,1,4,1,2,3,2,1,0],14137798164480000,by decide +kernel⟩,
   ⟨-15552,[0,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0],-3095868211200000,by decide +kernel⟩,
   ⟨-31104,[3,1,2,3,1,0,4,2,0,3,1,4,1,2,3,2,1,0],8204050759680000,join90⟩]

theorem join91 : run terminal (tail 13) [0,4,2,0,3,1,4,1,2,3,2,1,0] = -394804927848775680000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data91 (by decide +kernel)).trans (by decide +kernel)

private def data92 : List (Entry terminal (tail 22)) :=
  [⟨39813120,[1,0,0,4,3,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨-79626240,[2,0,0,4,3,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],199065600,by decide +kernel⟩,
   ⟨-6635520,[1,5,0,4,3,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],398131200,by decide +kernel⟩,
   ⟨13271040,[2,5,0,4,3,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],199065600,by decide +kernel⟩,
   ⟨-93312000,[1,0,0,5,3,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],514252800,by decide +kernel⟩,
   ⟨186624000,[2,0,0,5,3,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],273715200,by decide +kernel⟩]

theorem join92 : run terminal (tail 18) [3,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0] = 3095868211200000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data92 (by decide +kernel)).trans (by decide +kernel)

private def data93 : List (Entry terminal (tail 22)) :=
  [⟨13271040,[1,0,0,4,2,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],771379200,by decide +kernel⟩,
   ⟨-39813120,[3,0,0,4,2,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],257126400,by decide +kernel⟩,
   ⟨-4976640,[1,5,0,4,2,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],771379200,by decide +kernel⟩,
   ⟨14929920,[3,5,0,4,2,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],257126400,by decide +kernel⟩,
   ⟨-31104000,[1,0,0,5,2,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],945561600,by decide +kernel⟩,
   ⟨93312000,[3,0,0,5,2,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],348364800,by decide +kernel⟩]

theorem join93 : run terminal (tail 18) [2,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0] = 3095868211200000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data93 (by decide +kernel)).trans (by decide +kernel)

private def data94 : List (Entry terminal (tail 22)) :=
  [⟨4976640,[1,0,2,4,3,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0],167961600,by decide +kernel⟩,
   ⟨-14929920,[3,0,2,4,3,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0],-209433600,by decide +kernel⟩,
   ⟨-829440,[1,5,2,4,3,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0],167961600,by decide +kernel⟩,
   ⟨2488320,[3,5,2,4,3,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0],-209433600,by decide +kernel⟩,
   ⟨-18662400,[1,0,2,5,3,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0],194918400,by decide +kernel⟩,
   ⟨55987200,[3,0,2,5,3,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0],-257126400,by decide +kernel⟩]

theorem join94 : run terminal (tail 18) [3,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0] = -14731172904960000 :=
  (assemble terminal ((tail 18).take 4) (tail 22) _ data94 (by decide +kernel)).trans (by decide +kernel)

private def data95 : List (Entry terminal (tail 18)) :=
  [⟨-41472,[0,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],-21877468692480000,by decide +kernel⟩,
   ⟨-82944,[3,3,2,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],3095868211200000,join92⟩,
   ⟨82944,[0,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],-14034602557440000,by decide +kernel⟩,
   ⟨82944,[2,2,3,0,0,1,4,2,0,3,1,4,1,2,3,2,1,0],3095868211200000,join93⟩,
   ⟨41472,[2,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0],-19555567534080000,by decide +kernel⟩,
   ⟨-82944,[3,2,0,3,0,1,4,2,0,3,1,4,1,2,3,2,1,0],-14731172904960000,join94⟩]

theorem join95 : run terminal (tail 13) [1,4,2,0,3,1,4,1,2,3,2,1,0] = 154070215745863680000 :=
  (assemble terminal ((tail 13).take 5) (tail 18) _ data95 (by decide +kernel)).trans (by decide +kernel)

private def data96 : List (Entry terminal (tail 13)) :=
  [⟨1296,[1,2,0,0,3,1,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-3888,[1,4,0,0,3,1,4,1,2,3,2,1,0],103783409217699840000,join88⟩,
   ⟨2592,[2,4,0,0,3,1,4,1,2,3,2,1,0],-163699604229980160000,join89⟩,
   ⟨-648,[1,0,2,0,3,1,4,1,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨2592,[0,4,2,0,3,1,4,1,2,3,2,1,0],-394804927848775680000,join91⟩,
   ⟨-1944,[1,4,2,0,3,1,4,1,2,3,2,1,0],154070215745863680000,join95⟩]

theorem join96 : run terminal (tail 9) [3,1,4,1,2,3,2,1,0] = -2150666141596511109120000 :=
  (assemble terminal ((tail 9).take 4) (tail 13) _ data96 (by decide +kernel)).trans (by decide +kernel)

private def data97 : List (Entry terminal (tail 9)) :=
  [⟨-3456,[1,0,4,1,2,3,2,1,0],-3045043744001249771520000,join73⟩,
   ⟨3456,[3,0,4,1,2,3,2,1,0],-2146506245771372789760000,join77⟩,
   ⟨2304,[0,1,4,1,2,3,2,1,0],-3211439577006782545920000,join86⟩,
   ⟨-2304,[3,1,4,1,2,3,2,1,0],-2150666141596511109120000,join96⟩,
   ⟨3456,[1,0,1,4,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-3456,[3,0,1,4,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨-2304,[0,1,1,4,2,3,2,1,0],0,by decide +kernel⟩,
   ⟨2304,[3,1,1,4,2,3,2,1,0],0,by decide +kernel⟩]

theorem join97 : run terminal (tail 5) [2,3,2,1,0] = 661323598697189458575360000 :=
  (assemble terminal ((tail 5).take 4) (tail 9) _ data97 (by decide +kernel)).trans (by decide +kernel)

private def data98 : List (Entry terminal (tail 5)) :=
  [⟨36,[2,1,2,1,0],316285199376916697579520000,join18⟩,
   ⟨-36,[3,1,2,1,0],287531999433560634163200000,join37⟩,
   ⟨-36,[1,3,2,1,0],718829998583901585408000000,join62⟩,
   ⟨36,[2,3,2,1,0],661323598697189458575360000,join97⟩]

theorem join98 : run terminal (tail 0) [] = -1035115197960818282987520000 :=
  (assemble terminal ((tail 0).take 5) (tail 5) _ data98 (by decide +kernel)).trans (by decide +kernel)

theorem numerical : run terminal prefixRows [] = -1035115197960818282987520000 := join98

end MathPapers.Combinatorics.BKWElevenHighGrid12Blocks
