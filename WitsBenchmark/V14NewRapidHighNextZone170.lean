/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidHighCharge


/- Source module: V14NewRapidHighNextZone160 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Area1 (s : Nat) := Range (Check s 5450) 160 179

private theorem line60_160 : Range (Check 60 5450) 160 166 := fromFin (by decide +kernel)
private theorem line60_166 : Range (Check 60 5450) 166 172 := fromFin (by decide +kernel)
private theorem line60_172 : Range (Check 60 5450) 172 178 := fromFin (by decide +kernel)
private theorem line60_178 : Range (Check 60 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass60 : Area1 60 := (appendRange (appendRange line60_160 line60_166) (appendRange line60_172 line60_178))

private theorem line61_160 : Range (Check 61 5450) 160 166 := fromFin (by decide +kernel)
private theorem line61_166 : Range (Check 61 5450) 166 172 := fromFin (by decide +kernel)
private theorem line61_172 : Range (Check 61 5450) 172 178 := fromFin (by decide +kernel)
private theorem line61_178 : Range (Check 61 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass61 : Area1 61 := (appendRange (appendRange line61_160 line61_166) (appendRange line61_172 line61_178))

private theorem line62_160 : Range (Check 62 5450) 160 166 := fromFin (by decide +kernel)
private theorem line62_166 : Range (Check 62 5450) 166 172 := fromFin (by decide +kernel)
private theorem line62_172 : Range (Check 62 5450) 172 178 := fromFin (by decide +kernel)
private theorem line62_178 : Range (Check 62 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass62 : Area1 62 := (appendRange (appendRange line62_160 line62_166) (appendRange line62_172 line62_178))

private theorem line63_160 : Range (Check 63 5450) 160 166 := fromFin (by decide +kernel)
private theorem line63_166 : Range (Check 63 5450) 166 172 := fromFin (by decide +kernel)
private theorem line63_172 : Range (Check 63 5450) 172 178 := fromFin (by decide +kernel)
private theorem line63_178 : Range (Check 63 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass63 : Area1 63 := (appendRange (appendRange line63_160 line63_166) (appendRange line63_172 line63_178))

private theorem line64_160 : Range (Check 64 5450) 160 166 := fromFin (by decide +kernel)
private theorem line64_166 : Range (Check 64 5450) 166 172 := fromFin (by decide +kernel)
private theorem line64_172 : Range (Check 64 5450) 172 178 := fromFin (by decide +kernel)
private theorem line64_178 : Range (Check 64 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass64 : Area1 64 := (appendRange (appendRange line64_160 line64_166) (appendRange line64_172 line64_178))

private theorem line65_160 : Range (Check 65 5450) 160 166 := fromFin (by decide +kernel)
private theorem line65_166 : Range (Check 65 5450) 166 172 := fromFin (by decide +kernel)
private theorem line65_172 : Range (Check 65 5450) 172 178 := fromFin (by decide +kernel)
private theorem line65_178 : Range (Check 65 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass65 : Area1 65 := (appendRange (appendRange line65_160 line65_166) (appendRange line65_172 line65_178))

private theorem line66_160 : Range (Check 66 5450) 160 166 := fromFin (by decide +kernel)
private theorem line66_166 : Range (Check 66 5450) 166 172 := fromFin (by decide +kernel)
private theorem line66_172 : Range (Check 66 5450) 172 178 := fromFin (by decide +kernel)
private theorem line66_178 : Range (Check 66 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass66 : Area1 66 := (appendRange (appendRange line66_160 line66_166) (appendRange line66_172 line66_178))

private theorem line67_160 : Range (Check 67 5450) 160 166 := fromFin (by decide +kernel)
private theorem line67_166 : Range (Check 67 5450) 166 172 := fromFin (by decide +kernel)
private theorem line67_172 : Range (Check 67 5450) 172 178 := fromFin (by decide +kernel)
private theorem line67_178 : Range (Check 67 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass67 : Area1 67 := (appendRange (appendRange line67_160 line67_166) (appendRange line67_172 line67_178))

private theorem line68_160 : Range (Check 68 5450) 160 166 := fromFin (by decide +kernel)
private theorem line68_166 : Range (Check 68 5450) 166 172 := fromFin (by decide +kernel)
private theorem line68_172 : Range (Check 68 5450) 172 178 := fromFin (by decide +kernel)
private theorem line68_178 : Range (Check 68 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass68 : Area1 68 := (appendRange (appendRange line68_160 line68_166) (appendRange line68_172 line68_178))

private theorem line69_160 : Range (Check 69 5450) 160 166 := fromFin (by decide +kernel)
private theorem line69_166 : Range (Check 69 5450) 166 172 := fromFin (by decide +kernel)
private theorem line69_172 : Range (Check 69 5450) 172 178 := fromFin (by decide +kernel)
private theorem line69_178 : Range (Check 69 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass69 : Area1 69 := (appendRange (appendRange line69_160 line69_166) (appendRange line69_172 line69_178))

theorem window1_60 : Range Area1 60 70 := by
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

/- Source module: V14NewRapidHighNextZone170 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem line70_160 : Range (Check 70 5450) 160 166 := fromFin (by decide +kernel)
private theorem line70_166 : Range (Check 70 5450) 166 172 := fromFin (by decide +kernel)
private theorem line70_172 : Range (Check 70 5450) 172 178 := fromFin (by decide +kernel)
private theorem line70_178 : Range (Check 70 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass70 : Area1 70 := (appendRange (appendRange line70_160 line70_166) (appendRange line70_172 line70_178))

private theorem line71_160 : Range (Check 71 5450) 160 166 := fromFin (by decide +kernel)
private theorem line71_166 : Range (Check 71 5450) 166 172 := fromFin (by decide +kernel)
private theorem line71_172 : Range (Check 71 5450) 172 178 := fromFin (by decide +kernel)
private theorem line71_178 : Range (Check 71 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass71 : Area1 71 := (appendRange (appendRange line71_160 line71_166) (appendRange line71_172 line71_178))

private theorem line72_160 : Range (Check 72 5450) 160 166 := fromFin (by decide +kernel)
private theorem line72_166 : Range (Check 72 5450) 166 172 := fromFin (by decide +kernel)
private theorem line72_172 : Range (Check 72 5450) 172 178 := fromFin (by decide +kernel)
private theorem line72_178 : Range (Check 72 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass72 : Area1 72 := (appendRange (appendRange line72_160 line72_166) (appendRange line72_172 line72_178))

private theorem line73_160 : Range (Check 73 5450) 160 166 := fromFin (by decide +kernel)
private theorem line73_166 : Range (Check 73 5450) 166 172 := fromFin (by decide +kernel)
private theorem line73_172 : Range (Check 73 5450) 172 178 := fromFin (by decide +kernel)
private theorem line73_178 : Range (Check 73 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass73 : Area1 73 := (appendRange (appendRange line73_160 line73_166) (appendRange line73_172 line73_178))

private theorem line74_160 : Range (Check 74 5450) 160 166 := fromFin (by decide +kernel)
private theorem line74_166 : Range (Check 74 5450) 166 172 := fromFin (by decide +kernel)
private theorem line74_172 : Range (Check 74 5450) 172 178 := fromFin (by decide +kernel)
private theorem line74_178 : Range (Check 74 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass74 : Area1 74 := (appendRange (appendRange line74_160 line74_166) (appendRange line74_172 line74_178))

private theorem line75_160 : Range (Check 75 5450) 160 166 := fromFin (by decide +kernel)
private theorem line75_166 : Range (Check 75 5450) 166 172 := fromFin (by decide +kernel)
private theorem line75_172 : Range (Check 75 5450) 172 178 := fromFin (by decide +kernel)
private theorem line75_178 : Range (Check 75 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass75 : Area1 75 := (appendRange (appendRange line75_160 line75_166) (appendRange line75_172 line75_178))

private theorem line76_160 : Range (Check 76 5450) 160 166 := fromFin (by decide +kernel)
private theorem line76_166 : Range (Check 76 5450) 166 172 := fromFin (by decide +kernel)
private theorem line76_172 : Range (Check 76 5450) 172 178 := fromFin (by decide +kernel)
private theorem line76_178 : Range (Check 76 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass76 : Area1 76 := (appendRange (appendRange line76_160 line76_166) (appendRange line76_172 line76_178))

private theorem line77_160 : Range (Check 77 5450) 160 166 := fromFin (by decide +kernel)
private theorem line77_166 : Range (Check 77 5450) 166 172 := fromFin (by decide +kernel)
private theorem line77_172 : Range (Check 77 5450) 172 178 := fromFin (by decide +kernel)
private theorem line77_178 : Range (Check 77 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass77 : Area1 77 := (appendRange (appendRange line77_160 line77_166) (appendRange line77_172 line77_178))

private theorem line78_160 : Range (Check 78 5450) 160 166 := fromFin (by decide +kernel)
private theorem line78_166 : Range (Check 78 5450) 166 172 := fromFin (by decide +kernel)
private theorem line78_172 : Range (Check 78 5450) 172 178 := fromFin (by decide +kernel)
private theorem line78_178 : Range (Check 78 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass78 : Area1 78 := (appendRange (appendRange line78_160 line78_166) (appendRange line78_172 line78_178))

private theorem line79_160 : Range (Check 79 5450) 160 166 := fromFin (by decide +kernel)
private theorem line79_166 : Range (Check 79 5450) 166 172 := fromFin (by decide +kernel)
private theorem line79_172 : Range (Check 79 5450) 172 178 := fromFin (by decide +kernel)
private theorem line79_178 : Range (Check 79 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass79 : Area1 79 := (appendRange (appendRange line79_160 line79_166) (appendRange line79_172 line79_178))

theorem window1_70 : Range Area1 70 80 := by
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
