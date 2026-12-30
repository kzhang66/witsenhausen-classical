/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidHighCharge


public import WitsBenchmark.V14NewRapidHighNextZone170
public import WitsBenchmark.V14NewRapidRows40Gap

/- Source module: V14NewRapidHighNextZone060 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Area0 (s : Nat) := Range (Check s 7000) 131 160

private theorem line60_131 : Range (Check 60 7000) 131 137 := fromFin (by decide +kernel)
private theorem line60_137 : Range (Check 60 7000) 137 143 := fromFin (by decide +kernel)
private theorem line60_143 : Range (Check 60 7000) 143 149 := fromFin (by decide +kernel)
private theorem line60_149 : Range (Check 60 7000) 149 155 := fromFin (by decide +kernel)
private theorem line60_155 : Range (Check 60 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass60 : Area0 60 := (appendRange (appendRange line60_131 line60_137) (appendRange line60_143 (appendRange line60_149 line60_155)))

private theorem line61_131 : Range (Check 61 7000) 131 137 := fromFin (by decide +kernel)
private theorem line61_137 : Range (Check 61 7000) 137 143 := fromFin (by decide +kernel)
private theorem line61_143 : Range (Check 61 7000) 143 149 := fromFin (by decide +kernel)
private theorem line61_149 : Range (Check 61 7000) 149 155 := fromFin (by decide +kernel)
private theorem line61_155 : Range (Check 61 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass61 : Area0 61 := (appendRange (appendRange line61_131 line61_137) (appendRange line61_143 (appendRange line61_149 line61_155)))

private theorem line62_131 : Range (Check 62 7000) 131 137 := fromFin (by decide +kernel)
private theorem line62_137 : Range (Check 62 7000) 137 143 := fromFin (by decide +kernel)
private theorem line62_143 : Range (Check 62 7000) 143 149 := fromFin (by decide +kernel)
private theorem line62_149 : Range (Check 62 7000) 149 155 := fromFin (by decide +kernel)
private theorem line62_155 : Range (Check 62 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass62 : Area0 62 := (appendRange (appendRange line62_131 line62_137) (appendRange line62_143 (appendRange line62_149 line62_155)))

private theorem line63_131 : Range (Check 63 7000) 131 137 := fromFin (by decide +kernel)
private theorem line63_137 : Range (Check 63 7000) 137 143 := fromFin (by decide +kernel)
private theorem line63_143 : Range (Check 63 7000) 143 149 := fromFin (by decide +kernel)
private theorem line63_149 : Range (Check 63 7000) 149 155 := fromFin (by decide +kernel)
private theorem line63_155 : Range (Check 63 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass63 : Area0 63 := (appendRange (appendRange line63_131 line63_137) (appendRange line63_143 (appendRange line63_149 line63_155)))

private theorem line64_131 : Range (Check 64 7000) 131 137 := fromFin (by decide +kernel)
private theorem line64_137 : Range (Check 64 7000) 137 143 := fromFin (by decide +kernel)
private theorem line64_143 : Range (Check 64 7000) 143 149 := fromFin (by decide +kernel)
private theorem line64_149 : Range (Check 64 7000) 149 155 := fromFin (by decide +kernel)
private theorem line64_155 : Range (Check 64 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass64 : Area0 64 := (appendRange (appendRange line64_131 line64_137) (appendRange line64_143 (appendRange line64_149 line64_155)))

private theorem line65_131 : Range (Check 65 7000) 131 137 := fromFin (by decide +kernel)
private theorem line65_137 : Range (Check 65 7000) 137 143 := fromFin (by decide +kernel)
private theorem line65_143 : Range (Check 65 7000) 143 149 := fromFin (by decide +kernel)
private theorem line65_149 : Range (Check 65 7000) 149 155 := fromFin (by decide +kernel)
private theorem line65_155 : Range (Check 65 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass65 : Area0 65 := (appendRange (appendRange line65_131 line65_137) (appendRange line65_143 (appendRange line65_149 line65_155)))

private theorem line66_131 : Range (Check 66 7000) 131 137 := fromFin (by decide +kernel)
private theorem line66_137 : Range (Check 66 7000) 137 143 := fromFin (by decide +kernel)
private theorem line66_143 : Range (Check 66 7000) 143 149 := fromFin (by decide +kernel)
private theorem line66_149 : Range (Check 66 7000) 149 155 := fromFin (by decide +kernel)
private theorem line66_155 : Range (Check 66 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass66 : Area0 66 := (appendRange (appendRange line66_131 line66_137) (appendRange line66_143 (appendRange line66_149 line66_155)))

private theorem line67_131 : Range (Check 67 7000) 131 137 := fromFin (by decide +kernel)
private theorem line67_137 : Range (Check 67 7000) 137 143 := fromFin (by decide +kernel)
private theorem line67_143 : Range (Check 67 7000) 143 149 := fromFin (by decide +kernel)
private theorem line67_149 : Range (Check 67 7000) 149 155 := fromFin (by decide +kernel)
private theorem line67_155 : Range (Check 67 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass67 : Area0 67 := (appendRange (appendRange line67_131 line67_137) (appendRange line67_143 (appendRange line67_149 line67_155)))

private theorem line68_131 : Range (Check 68 7000) 131 137 := fromFin (by decide +kernel)
private theorem line68_137 : Range (Check 68 7000) 137 143 := fromFin (by decide +kernel)
private theorem line68_143 : Range (Check 68 7000) 143 149 := fromFin (by decide +kernel)
private theorem line68_149 : Range (Check 68 7000) 149 155 := fromFin (by decide +kernel)
private theorem line68_155 : Range (Check 68 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass68 : Area0 68 := (appendRange (appendRange line68_131 line68_137) (appendRange line68_143 (appendRange line68_149 line68_155)))

private theorem line69_131 : Range (Check 69 7000) 131 137 := fromFin (by decide +kernel)
private theorem line69_137 : Range (Check 69 7000) 137 143 := fromFin (by decide +kernel)
private theorem line69_143 : Range (Check 69 7000) 143 149 := fromFin (by decide +kernel)
private theorem line69_149 : Range (Check 69 7000) 149 155 := fromFin (by decide +kernel)
private theorem line69_155 : Range (Check 69 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass69 : Area0 69 := (appendRange (appendRange line69_131 line69_137) (appendRange line69_143 (appendRange line69_149 line69_155)))

theorem window0_60 : Range Area0 60 70 := by
  intro s hs hu
  by_cases h60 : s=60
  · subst s; exact pass60
  by_cases h61 : s=61
  · subst s; exact pass61
  by_cases h62 : s=62
  · subst s; exact pass62
  by_cases h63 : s=63
  · subst s; exact pass63
  by_cases h64 : s=64
  · subst s; exact pass64
  by_cases h65 : s=65
  · subst s; exact pass65
  by_cases h66 : s=66
  · subst s; exact pass66
  by_cases h67 : s=67
  · subst s; exact pass67
  by_cases h68 : s=68
  · subst s; exact pass68
  have he : s=69 := by omega
  subst s; exact pass69
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- Source module: V14NewRapidHighNextZone070 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem line70_131 : Range (Check 70 7000) 131 137 := fromFin (by decide +kernel)
private theorem line70_137 : Range (Check 70 7000) 137 143 := fromFin (by decide +kernel)
private theorem line70_143 : Range (Check 70 7000) 143 149 := fromFin (by decide +kernel)
private theorem line70_149 : Range (Check 70 7000) 149 155 := fromFin (by decide +kernel)
private theorem line70_155 : Range (Check 70 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass70 : Area0 70 := (appendRange (appendRange line70_131 line70_137) (appendRange line70_143 (appendRange line70_149 line70_155)))

private theorem line71_131 : Range (Check 71 7000) 131 137 := fromFin (by decide +kernel)
private theorem line71_137 : Range (Check 71 7000) 137 143 := fromFin (by decide +kernel)
private theorem line71_143 : Range (Check 71 7000) 143 149 := fromFin (by decide +kernel)
private theorem line71_149 : Range (Check 71 7000) 149 155 := fromFin (by decide +kernel)
private theorem line71_155 : Range (Check 71 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass71 : Area0 71 := (appendRange (appendRange line71_131 line71_137) (appendRange line71_143 (appendRange line71_149 line71_155)))

private theorem line72_131 : Range (Check 72 7000) 131 137 := fromFin (by decide +kernel)
private theorem line72_137 : Range (Check 72 7000) 137 143 := fromFin (by decide +kernel)
private theorem line72_143 : Range (Check 72 7000) 143 149 := fromFin (by decide +kernel)
private theorem line72_149 : Range (Check 72 7000) 149 155 := fromFin (by decide +kernel)
private theorem line72_155 : Range (Check 72 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass72 : Area0 72 := (appendRange (appendRange line72_131 line72_137) (appendRange line72_143 (appendRange line72_149 line72_155)))

private theorem line73_131 : Range (Check 73 7000) 131 137 := fromFin (by decide +kernel)
private theorem line73_137 : Range (Check 73 7000) 137 143 := fromFin (by decide +kernel)
private theorem line73_143 : Range (Check 73 7000) 143 149 := fromFin (by decide +kernel)
private theorem line73_149 : Range (Check 73 7000) 149 155 := fromFin (by decide +kernel)
private theorem line73_155 : Range (Check 73 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass73 : Area0 73 := (appendRange (appendRange line73_131 line73_137) (appendRange line73_143 (appendRange line73_149 line73_155)))

private theorem line74_131 : Range (Check 74 7000) 131 137 := fromFin (by decide +kernel)
private theorem line74_137 : Range (Check 74 7000) 137 143 := fromFin (by decide +kernel)
private theorem line74_143 : Range (Check 74 7000) 143 149 := fromFin (by decide +kernel)
private theorem line74_149 : Range (Check 74 7000) 149 155 := fromFin (by decide +kernel)
private theorem line74_155 : Range (Check 74 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass74 : Area0 74 := (appendRange (appendRange line74_131 line74_137) (appendRange line74_143 (appendRange line74_149 line74_155)))

private theorem line75_131 : Range (Check 75 7000) 131 137 := fromFin (by decide +kernel)
private theorem line75_137 : Range (Check 75 7000) 137 143 := fromFin (by decide +kernel)
private theorem line75_143 : Range (Check 75 7000) 143 149 := fromFin (by decide +kernel)
private theorem line75_149 : Range (Check 75 7000) 149 155 := fromFin (by decide +kernel)
private theorem line75_155 : Range (Check 75 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass75 : Area0 75 := (appendRange (appendRange line75_131 line75_137) (appendRange line75_143 (appendRange line75_149 line75_155)))

private theorem line76_131 : Range (Check 76 7000) 131 137 := fromFin (by decide +kernel)
private theorem line76_137 : Range (Check 76 7000) 137 143 := fromFin (by decide +kernel)
private theorem line76_143 : Range (Check 76 7000) 143 149 := fromFin (by decide +kernel)
private theorem line76_149 : Range (Check 76 7000) 149 155 := fromFin (by decide +kernel)
private theorem line76_155 : Range (Check 76 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass76 : Area0 76 := (appendRange (appendRange line76_131 line76_137) (appendRange line76_143 (appendRange line76_149 line76_155)))

private theorem line77_131 : Range (Check 77 7000) 131 137 := fromFin (by decide +kernel)
private theorem line77_137 : Range (Check 77 7000) 137 143 := fromFin (by decide +kernel)
private theorem line77_143 : Range (Check 77 7000) 143 149 := fromFin (by decide +kernel)
private theorem line77_149 : Range (Check 77 7000) 149 155 := fromFin (by decide +kernel)
private theorem line77_155 : Range (Check 77 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass77 : Area0 77 := (appendRange (appendRange line77_131 line77_137) (appendRange line77_143 (appendRange line77_149 line77_155)))

private theorem line78_131 : Range (Check 78 7000) 131 137 := fromFin (by decide +kernel)
private theorem line78_137 : Range (Check 78 7000) 137 143 := fromFin (by decide +kernel)
private theorem line78_143 : Range (Check 78 7000) 143 149 := fromFin (by decide +kernel)
private theorem line78_149 : Range (Check 78 7000) 149 155 := fromFin (by decide +kernel)
private theorem line78_155 : Range (Check 78 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass78 : Area0 78 := (appendRange (appendRange line78_131 line78_137) (appendRange line78_143 (appendRange line78_149 line78_155)))

private theorem line79_131 : Range (Check 79 7000) 131 137 := fromFin (by decide +kernel)
private theorem line79_137 : Range (Check 79 7000) 137 143 := fromFin (by decide +kernel)
private theorem line79_143 : Range (Check 79 7000) 143 149 := fromFin (by decide +kernel)
private theorem line79_149 : Range (Check 79 7000) 149 155 := fromFin (by decide +kernel)
private theorem line79_155 : Range (Check 79 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass79 : Area0 79 := (appendRange (appendRange line79_131 line79_137) (appendRange line79_143 (appendRange line79_149 line79_155)))

theorem window0_70 : Range Area0 70 80 := by
  intro s hs hu
  by_cases h70 : s=70
  · subst s; exact pass70
  by_cases h71 : s=71
  · subst s; exact pass71
  by_cases h72 : s=72
  · subst s; exact pass72
  by_cases h73 : s=73
  · subst s; exact pass73
  by_cases h74 : s=74
  · subst s; exact pass74
  by_cases h75 : s=75
  · subst s; exact pass75
  by_cases h76 : s=76
  · subst s; exact pass76
  by_cases h77 : s=77
  · subst s; exact pass77
  by_cases h78 : s=78
  · subst s; exact pass78
  have he : s=79 := by omega
  subst s; exact pass79
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end

/- Source module: V14NewRapidHighNextZones -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
theorem zone0 : Range Area0 60 80 := appendRange window0_60 window0_70
theorem zone1 : Range Area1 60 80 := appendRange window1_60 window1_70
theorem zone2 : Range Area2 60 80 := appendRange window2_60 window2_70
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
end
