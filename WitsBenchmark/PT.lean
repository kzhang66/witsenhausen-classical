/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.D_d1
public import WitsBenchmark.PUtil









/- Source module: A_d0 -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d0 12 21 6144 (cellsN gda pd_d0)
ktm Pan.tA_d0 (cellsT gda pd_d0 as_d0)
ktm Pan.tG_d0 (gate pd_d0 as_d0)
ktm Pan.tX_d0 (extraT 11 pd_d0 as_d0 [sg_d0_0,sg_d0_1,sg_d0_2,sg_d0_3,sg_d0_4,sg_d0_5,sg_d0_6,sg_d0_7,sg_d0_8,sg_d0_9,sg_d0_10,sg_d0_11,sg_d0_12])
end Pan
end

/- Source module: A_d1 -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defLL Pan.as_d1 12 21 6144 (cellsN gda pd_d1)
ktm Pan.tA_d1 (cellsT gda pd_d1 as_d1)
ktm Pan.tG_d1 (gate pd_d1 as_d1)
ktm Pan.tX_d1 (extraT 11 pd_d1 as_d1 [sg_d1_0,sg_d1_1,sg_d1_2,sg_d1_3,sg_d1_4,sg_d1_5,sg_d1_6,sg_d1_7,sg_d1_8,sg_d1_9,sg_d1_10,sg_d1_11,sg_d1_12])
end Pan
end

/- Source module: PT -/
@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Pan
defL Pan.hsA 20 409856 (tabN gda false)
defL Pan.hrA 20 409856 (tabN gda true)
ktm Pan.tab_a (tabT gda hsA hrA)
ktm Pan.tab_w (tabT gdw hsA hrA)
end Pan
end
