import MathPapers.Combinatorics.BKWLatinSevenEarly6

/-! Kernel-checked finite row blocks for the fixed seven-cycle fiber. -/
namespace MathPapers.Combinatorics.BKWLatinSevenEarly7

open BKWLatinSevenFiber BKWLatinSevenJoin BKWLatinSevenChunks BKWLatinSevenCertificate
  BKWLatinSevenLookup BKWLatinSevenJoinSum

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def entries112 : List Early := [
  ⟨44582373451788,false⟩,
  ⟨53378462279692,true⟩,
  ⟨53412819920908,false⟩,
  ⟨53396040607756,true⟩,
  ⟨44685446375436,true⟩,
  ⟨44668667062284,false⟩,
  ⟨44566393153548,false⟩,
  ⟨44582373191692,true⟩,
  ⟨53378462019596,false⟩,
  ⟨53412819660812,true⟩,
  ⟨53396040347660,false⟩,
  ⟨44685446115340,false⟩,
  ⟨44668666802188,true⟩,
  ⟨44566392893452,true⟩,
  ⟨106155024117772,true⟩,
  ⟨106189384343692,true⟩,
  ⟨106258099626124,false⟩,
  ⟨106258097041420,false⟩,
  ⟨106241317728268,true⟩,
  ⟨106139043819532,true⟩,
  ⟨106241188720652,true⟩,
  ⟨106138914811916,true⟩,
  ⟨106173404045452,true⟩,
  ⟨106173272453132,false⟩,
  ⟨106172473438220,false⟩,
  ⟨176523768293388,false⟩,
  ⟨176558128259212,false⟩,
  ⟨176626843541644,true⟩,
  ⟨176626841217036,true⟩,
  ⟨176610061903884,false⟩,
  ⟨176507787995148,false⟩,
  ⟨176609932896268,false⟩,
  ⟨176507658987532,false⟩,
  ⟨176542147960972,false⟩,
  ⟨176542016628748,true⟩,
  ⟨176541217613836,true⟩]

theorem row_112 : rowEarly ⟨35734731907076,495913166405752,false⟩ BKWLatinSevenData1.rows = entries112 := by decide

def entries113 : List Early := [
  ⟨53378460198924,true⟩,
  ⟨53412820164748,true⟩,
  ⟨53412819920908,false⟩,
  ⟨44685446619276,false⟩,
  ⟨44685446375436,true⟩,
  ⟨44582308687884,false⟩,
  ⟨53378397515788,true⟩,
  ⟨53395975843852,false⟩,
  ⟨44668602298380,true⟩,
  ⟨44566328389644,true⟩,
  ⟨106154959613964,false⟩,
  ⟨106189319335948,true⟩,
  ⟨106258097545356,false⟩,
  ⟨106258034618380,false⟩,
  ⟨106241253224460,true⟩,
  ⟨106138979315724,true⟩,
  ⟨106241124216844,true⟩,
  ⟨106138850308108,true⟩,
  ⟨106173339037708,false⟩,
  ⟨106172408934412,false⟩,
  ⟨176523703789580,true⟩,
  ⟨176558063755404,true⟩,
  ⟨176558063511564,false⟩,
  ⟨176626779037836,false⟩,
  ⟨176626778793996,true⟩,
  ⟨176609997400076,false⟩,
  ⟨176507723491340,false⟩,
  ⟨176609868392460,false⟩,
  ⟨176507594483724,false⟩,
  ⟨176542083457164,false⟩,
  ⟨176542083213324,true⟩,
  ⟨176541153110028,true⟩,
  ⟨53395909519372,true⟩,
  ⟨44668535973900,false⟩,
  ⟨44566262065164,false⟩,
  ⟨106173272957068,true⟩]

theorem row_113 : rowEarly ⟨35734667403268,495913295413368,true⟩ BKWLatinSevenData1.rows = entries113 := by decide

def entries114 : List Early := [
  ⟨53378193860620,false⟩,
  ⟨53412553826444,false⟩,
  ⟨53412553582604,true⟩,
  ⟨44685180280972,true⟩,
  ⟨44685180037132,false⟩,
  ⟨44582042349580,true⟩,
  ⟨53412488818700,false⟩,
  ⟨53361618202636,true⟩,
  ⟨44685115273228,true⟩,
  ⟨44566062051340,false⟩,
  ⟨106154693275660,true⟩,
  ⟨106189052997644,false⟩,
  ⟨106257831207052,true⟩,
  ⟨106257766199308,true⟩,
  ⟨106138712977420,false⟩,
  ⟨106241255305228,false⟩,
  ⟨106241124216844,true⟩,
  ⟨106173072699404,true⟩,
  ⟨106172941611020,false⟩,
  ⟨106138051293196,true⟩,
  ⟨176523437451276,false⟩,
  ⟨176557797417100,false⟩,
  ⟨176557797173260,true⟩,
  ⟨176626510374924,false⟩,
  ⟨176507457153036,true⟩,
  ⟨176609999724684,false⟩,
  ⟨176609999480844,true⟩,
  ⟨176609868392460,false⟩,
  ⟨176541817118860,true⟩,
  ⟨176541816875020,false⟩,
  ⟨176541685786636,true⟩,
  ⟨176506795468812,false⟩,
  ⟨53361551878156,false⟩,
  ⟨44565995726860,true⟩,
  ⟨106241189224588,true⟩,
  ⟨106173006618764,false⟩]

theorem row_114 : rowEarly ⟨35734401064964,495913828089976,false⟩ BKWLatinSevenData1.rows = entries114 := by decide

def entriesGroup14 : List Early := entries112 ++ entries113 ++ entries114

theorem group_14 : (pairs BKWLatinSevenData0.terms14 BKWLatinSevenData1.rows).map compress = entriesGroup14 := by
  simp only [BKWLatinSevenData0.terms14,entriesGroup14,early_cons,row_112,row_113,row_114]
  simp [pairs]


end MathPapers.Combinatorics.BKWLatinSevenEarly7
