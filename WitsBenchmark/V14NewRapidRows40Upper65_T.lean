/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RWGain
public import WitsBenchmark.V14NewRapidRows60UpperQuotes
public import WitsBenchmark.V14NewRapidRows60Quoted
public import WitsBenchmark.V14NewRapidRows60Grid
















public import WitsBenchmark.V14NewRapidRows40Gap

public import WitsBenchmark.V14NewRapidHighNextZones
public import WitsBenchmark.V14NewRapidRows60Toll


public import WitsBenchmark.V14NewRapidRows60Raised
public import WitsBenchmark.RWCore




public import WitsBenchmark.V14NewRapidRows60UpperChecks


public import WitsBenchmark.BP_V14CP94Depot033_M
public import WitsBenchmark.V14GainTrace


public import WitsBenchmark.V14NewRapidRows40Front_T

/- Source module: V14NewRapidRows60UpperVal63 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open GateCount Gain.Rows60Rapid Gain.Rows60Pack
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private def offset60_44cut983 : Gain.Quote := {high983 with k := 44}
private theorem offset60_44cut983_ok : Gain.Good offset60_44cut983 := limit_quote high983_ok (k:=44) (by decide)
private theorem offset60_44zone10 : Gain.Rows60Rapid.Band offset60_44cut983 44 28275 35000 250 1225 3114 := by rwk
private theorem offset60_44zone50 : Gain.Rows60Rapid.Band offset60_44cut983 44 28275 35000 1250 2000 2330 := by rwk
private theorem offset60_44zone81 : Gain.Rows60Rapid.Band offset60_44cut983 44 28275 35000 2025 2425 1893 := by rwk
private theorem offset60_44zone98 : Gain.Rows60Rapid.Band offset60_44cut983 44 28275 35000 2450 2625 1704 := by rwk
private def offset60_44cut548 : Gain.Quote := {high548 with k := 44}
private theorem offset60_44cut548_ok : Gain.Good offset60_44cut548 := limit_quote high548_ok (k:=44) (by decide)
private theorem offset60_44zone106 : Gain.Rows60Rapid.Band offset60_44cut548 44 28275 35000 2650 3000 1625 := by rwk
private def offset60_44cut600 : Gain.Quote := {high600 with k := 44}
private theorem offset60_44cut600_ok : Gain.Good offset60_44cut600 := limit_quote high600_ok (k:=44) (by decide)
private theorem offset60_44zone121 : Gain.Rows60Rapid.Band offset60_44cut600 44 28275 35000 3025 3350 1492 := by rwk
private def offset60_44cut640 : Gain.Quote := {high640 with k := 44}
private theorem offset60_44cut640_ok : Gain.Good offset60_44cut640 := limit_quote high640_ok (k:=44) (by decide)
private theorem offset60_44zone135 : Gain.Rows60Rapid.Band offset60_44cut640 44 28275 35000 3375 3850 1384 := by rwk

theorem offset60_44 (hp : p.σ=5) (hk : 44 ≤ k) (hu : k < 45)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 154)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h49 : i-j ≤ 49
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_44cut983_ok offset60_44zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h80 : i-j ≤ 80
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_44cut983_ok offset60_44zone50 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h97 : i-j ≤ 97
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_44cut983_ok offset60_44zone81 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h105 : i-j ≤ 105
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_44cut983_ok offset60_44zone98 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1080 ≤ spanGap i j := Rows60.corner (d:=106) (t:=141) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_44cut548_ok offset60_44zone106 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  by_cases h134 : i-j ≤ 134
  · have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=121) (t:=153) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_44cut600_ok offset60_44zone121 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 44 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := Rows60.corner (d:=135) (t:=164) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_44cut640_ok offset60_44zone135 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 44 by omega) (by simp) hn

private def offset60_43cut983 : Gain.Quote := {high983 with k := 43}
private theorem offset60_43cut983_ok : Gain.Good offset60_43cut983 := limit_quote high983_ok (k:=43) (by decide)
private theorem offset60_43zone10 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 250 1150 3077 := by rwk
private theorem offset60_43zone47 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 1175 1850 2344 := by rwk
private theorem offset60_43zone75 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 1875 2275 1935 := by rwk
private theorem offset60_43zone92 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 2300 2475 1737 := by rwk
private theorem offset60_43zone100 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 2500 2550 1654 := by rwk
private theorem offset60_43zone103 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 2575 2575 1624 := by rwk
private theorem offset60_43zone104 : Gain.Rows60Rapid.Band offset60_43cut983 43 28275 35000 2600 2600 1615 := by rwk
private def offset60_43cut548 : Gain.Quote := {high548 with k := 43}
private theorem offset60_43cut548_ok : Gain.Good offset60_43cut548 := limit_quote high548_ok (k:=43) (by decide)
private theorem offset60_43zone105 : Gain.Rows60Rapid.Band offset60_43cut548 43 28275 35000 2625 2900 1605 := by rwk
private def offset60_43cut550 : Gain.Quote := {high550 with k := 43}
private theorem offset60_43cut550_ok : Gain.Good offset60_43cut550 := limit_quote high550_ok (k:=43) (by decide)
private theorem offset60_43zone117 : Gain.Rows60Rapid.Band offset60_43cut550 43 28275 35000 2925 3100 1498 := by rwk
private def offset60_43cut600 : Gain.Quote := {high600 with k := 43}
private theorem offset60_43cut600_ok : Gain.Good offset60_43cut600 := limit_quote high600_ok (k:=43) (by decide)
private theorem offset60_43zone125 : Gain.Rows60Rapid.Band offset60_43cut600 43 28275 35000 3125 3325 1432 := by rwk
private def offset60_43cut640 : Gain.Quote := {high640 with k := 43}
private theorem offset60_43cut640_ok : Gain.Good offset60_43cut640 := limit_quote high640_ok (k:=43) (by decide)
private theorem offset60_43zone134 : Gain.Rows60Rapid.Band offset60_43cut640 43 28275 35000 3350 3900 1365 := by rwk

theorem offset60_43 (hp : p.σ=5) (hk : 43 ≤ k) (hu : k < 44)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 156)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h46 : i-j ≤ 46
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h74 : i-j ≤ 74
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone47 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h91 : i-j ≤ 91
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone75 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h99 : i-j ≤ 99
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone92 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h102 : i-j ≤ 102
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone100 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h103 : i-j ≤ 103
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone103 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h104 : i-j ≤ 104
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_43cut983_ok offset60_43zone104 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1080 ≤ spanGap i j := Rows60.corner (d:=105) (t:=139) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_43cut548_ok offset60_43zone105 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h124 : i-j ≤ 124
  · have hg : 1100 ≤ spanGap i j := Rows60.corner (d:=117) (t:=148) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_43cut550_ok offset60_43zone117 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  by_cases h133 : i-j ≤ 133
  · have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=125) (t:=155) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_43cut600_ok offset60_43zone125 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 43 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := Rows60.corner (d:=134) (t:=162) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_43cut640_ok offset60_43zone134 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 43 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
end
end

/- Source module: V14NewRapidRows60UpperVal62 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open GateCount Gain.Rows60Rapid Gain.Rows60Pack
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private def offset60_47cut982 : Gain.Quote := {high982 with k := 47}
private theorem offset60_47cut982_ok : Gain.Good offset60_47cut982 := limit_quote high982_ok (k:=47) (by decide)
private theorem offset60_47zone10 : Gain.Rows60Rapid.Band offset60_47cut982 47 28275 35000 250 1375 3224 := by rwk
private theorem offset60_47zone56 : Gain.Rows60Rapid.Band offset60_47cut982 47 28275 35000 1400 2250 2337 := by rwk
private theorem offset60_47zone91 : Gain.Rows60Rapid.Band offset60_47cut982 47 28275 35000 2275 2725 1870 := by rwk
private def offset60_47cut550 : Gain.Quote := {high550 with k := 47}
private theorem offset60_47cut550_ok : Gain.Good offset60_47cut550 := limit_quote high550_ok (k:=47) (by decide)
private theorem offset60_47zone110 : Gain.Rows60Rapid.Band offset60_47cut550 47 28275 35000 2750 3425 1673 := by rwk
private def offset60_47cut640 : Gain.Quote := {high640 with k := 47}
private theorem offset60_47cut640_ok : Gain.Good offset60_47cut640 := limit_quote high640_ok (k:=47) (by decide)
private theorem offset60_47zone138 : Gain.Rows60Rapid.Band offset60_47cut640 47 28275 35000 3450 3775 1440 := by rwk

theorem offset60_47 (hp : p.σ=5) (hk : 47 ≤ k) (hu : k < 48)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 151)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h55 : i-j ≤ 55
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_47cut982_ok offset60_47zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  by_cases h90 : i-j ≤ 90
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_47cut982_ok offset60_47zone56 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_47cut982_ok offset60_47zone91 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  by_cases h137 : i-j ≤ 137
  · have hg : 1100 ≤ spanGap i j := Rows60.corner (d:=110) (t:=148) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_47cut550_ok offset60_47zone110 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 47 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := Rows60.corner (d:=138) (t:=170) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_47cut640_ok offset60_47zone138 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 47 by omega) (by simp) hn

private theorem offset60_45zone10 : Gain.Rows60Rapid.Band high983 45 28275 35000 250 1275 3187 := by rwk
private theorem offset60_45zone52 : Gain.Rows60Rapid.Band high983 45 28275 35000 1300 2075 2367 := by rwk
private theorem offset60_45zone84 : Gain.Rows60Rapid.Band high983 45 28275 35000 2100 2525 1920 := by rwk
private theorem offset60_45zone102 : Gain.Rows60Rapid.Band high983 45 28275 35000 2550 2725 1723 := by rwk
private def offset60_45cut550 : Gain.Quote := {high550 with k := 46}
private theorem offset60_45cut550_ok : Gain.Good offset60_45cut550 := limit_quote high550_ok (k:=46) (by decide)
private theorem offset60_45zone110 : Gain.Rows60Rapid.Band offset60_45cut550 45 28275 35000 2750 3175 1645 := by rwk
private def offset60_45cut600 : Gain.Quote := {high600 with k := 46}
private theorem offset60_45cut600_ok : Gain.Good offset60_45cut600 := limit_quote high600_ok (k:=46) (by decide)
private theorem offset60_45zone128 : Gain.Rows60Rapid.Band offset60_45cut600 45 28275 35000 3200 3525 1490 := by rwk
private def offset60_45cut640 : Gain.Quote := {high640 with k := 46}
private theorem offset60_45cut640_ok : Gain.Good offset60_45cut640 := limit_quote high640_ok (k:=46) (by decide)
private theorem offset60_45zone142 : Gain.Rows60Rapid.Band offset60_45cut640 45 28275 35000 3550 3825 1385 := by rwk

theorem offset60_45 (hp : p.σ=5) (hk : 45 ≤ k) (hu : k < 47)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 153)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h51 : i-j ≤ 51
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high983_ok offset60_45zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high983_ok offset60_45zone52 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h101 : i-j ≤ 101
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high983_ok offset60_45zone84 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high983_ok offset60_45zone102 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h127 : i-j ≤ 127
  · have hg : 1100 ≤ spanGap i j := Rows60.corner (d:=110) (t:=145) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_45cut550_ok offset60_45zone110 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  by_cases h141 : i-j ≤ 141
  · have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=128) (t:=159) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_45cut600_ok offset60_45zone128 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 46 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := Rows60.corner (d:=142) (t:=171) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_45cut640_ok offset60_45zone142 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 46 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
end
end

/- Source module: V14NewRapidRows60UpperVal61 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open GateCount Gain.Rows60Rapid Gain.Rows60Pack
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem offset60_55zone10 : Gain.Rows60Rapid.Band high980 55 28275 35000 250 1700 3567 := by rwk
private theorem offset60_55zone69 : Gain.Rows60Rapid.Band high980 55 28275 35000 1725 2650 2456 := by rwk
private def offset60_55cut500 : Gain.Quote := {high500 with k := 57}
private theorem offset60_55cut500_ok : Gain.Good offset60_55cut500 := limit_quote high500_ok (k:=57) (by decide)
private theorem offset60_55zone107 : Gain.Rows60Rapid.Band offset60_55cut500 55 28275 35000 2675 3275 1979 := by rwk
private def offset60_55cut600 : Gain.Quote := {high600 with k := 57}
private theorem offset60_55cut600_ok : Gain.Good offset60_55cut600 := limit_quote high600_ok (k:=57) (by decide)
private theorem offset60_55zone132 : Gain.Rows60Rapid.Band offset60_55cut600 55 28275 35000 3300 3500 1739 := by rwk

theorem offset60_55 (hp : p.σ=5) (hk : 55 ≤ k) (hu : k < 58)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 960 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 140)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h68 : i-j ≤ 68
  · have hg : 960 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high980_ok offset60_55zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  by_cases h106 : i-j ≤ 106
  · have hg : 960 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high980_ok offset60_55zone69 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hg : 1000 ≤ spanGap i j := Rows60.corner (d:=107) (t:=157) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_55cut500_ok offset60_55zone107 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=132) (t:=174) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_55cut600_ok offset60_55zone132 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 57 by omega) (by simp) hn

private theorem offset60_51zone10 : Gain.Rows60Rapid.Band high981 51 28275 35000 250 1525 3467 := by rwk
private theorem offset60_51zone62 : Gain.Rows60Rapid.Band high981 51 28275 35000 1550 2375 2470 := by rwk
private theorem offset60_51zone96 : Gain.Rows60Rapid.Band high981 51 28275 35000 2400 2750 2018 := by rwk
private def offset60_51cut500 : Gain.Quote := {high500 with k := 54}
private theorem offset60_51cut500_ok : Gain.Good offset60_51cut500 := limit_quote high500_ok (k:=54) (by decide)
private theorem offset60_51zone111 : Gain.Rows60Rapid.Band offset60_51cut500 51 28275 35000 2775 2925 1857 := by rwk
private def offset60_51cut600 : Gain.Quote := {high600 with k := 54}
private theorem offset60_51cut600_ok : Gain.Good offset60_51cut600 := limit_quote high600_ok (k:=54) (by decide)
private theorem offset60_51zone118 : Gain.Rows60Rapid.Band offset60_51cut600 51 28275 35000 2950 3625 1789 := by rwk

theorem offset60_51 (hp : p.σ=5) (hk : 51 ≤ k) (hu : k < 55)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 980 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 145)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h61 : i-j ≤ 61
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high981_ok offset60_51zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high981_ok offset60_51zone62 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high981_ok offset60_51zone96 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1000 ≤ spanGap i j := Rows60.corner (d:=111) (t:=154) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_51cut500_ok offset60_51zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=118) (t:=159) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_51cut600_ok offset60_51zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 54 by omega) (by simp) hn

private def offset60_50cut981 : Gain.Quote := {high981 with k := 50}
private theorem offset60_50cut981_ok : Gain.Good offset60_50cut981 := limit_quote high981_ok (k:=50) (by decide)
private theorem offset60_50zone10 : Gain.Rows60Rapid.Band offset60_50cut981 50 28275 35000 250 1525 3330 := by rwk
private theorem offset60_50zone62 : Gain.Rows60Rapid.Band offset60_50cut981 50 28275 35000 1550 2375 2343 := by rwk
private theorem offset60_50zone96 : Gain.Rows60Rapid.Band offset60_50cut981 50 28275 35000 2400 2750 1903 := by rwk
private def offset60_50cut500 : Gain.Quote := {high500 with k := 50}
private theorem offset60_50cut500_ok : Gain.Good offset60_50cut500 := limit_quote high500_ok (k:=50) (by decide)
private theorem offset60_50zone111 : Gain.Rows60Rapid.Band offset60_50cut500 50 28275 35000 2775 2925 1748 := by rwk
private def offset60_50cut600 : Gain.Quote := {high600 with k := 50}
private theorem offset60_50cut600_ok : Gain.Good offset60_50cut600 := limit_quote high600_ok (k:=50) (by decide)
private theorem offset60_50zone118 : Gain.Rows60Rapid.Band offset60_50cut600 50 28275 35000 2950 3675 1682 := by rwk

theorem offset60_50 (hp : p.σ=5) (hk : 50 ≤ k) (hu : k < 51)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 147)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h61 : i-j ≤ 61
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_50cut981_ok offset60_50zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_50cut981_ok offset60_50zone62 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_50cut981_ok offset60_50zone96 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_50cut500_ok offset60_50zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=118) (t:=158) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_50cut600_ok offset60_50zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 50 by omega) (by simp) hn

private theorem offset60_48zone10 : Gain.Rows60Rapid.Band high982 48 28275 35000 250 1425 3295 := by rwk
private theorem offset60_48zone58 : Gain.Rows60Rapid.Band high982 48 28275 35000 1450 2350 2372 := by rwk
private theorem offset60_48zone95 : Gain.Rows60Rapid.Band high982 48 28275 35000 2375 2825 1885 := by rwk
private theorem offset60_48zone114 : Gain.Rows60Rapid.Band high982 48 28275 35000 2850 3000 1692 := by rwk
private def offset60_48cut600 : Gain.Quote := {high600 with k := 49}
private theorem offset60_48cut600_ok : Gain.Good offset60_48cut600 := limit_quote high600_ok (k:=49) (by decide)
private theorem offset60_48zone121 : Gain.Rows60Rapid.Band offset60_48cut600 48 28275 35000 3025 3725 1629 := by rwk

theorem offset60_48 (hp : p.σ=5) (hk : 48 ≤ k) (hu : k < 50)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 149)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h57 : i-j ≤ 57
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high982_ok offset60_48zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h94 : i-j ≤ 94
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high982_ok offset60_48zone58 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high982_ok offset60_48zone95 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp high982_ok offset60_48zone114 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := Rows60.corner (d:=121) (t:=158) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_48cut600_ok offset60_48zone121 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 49 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
end
end

/- Source module: V14NewRapidRows60UpperVal60 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open GateCount Gain.Rows60Rapid Gain.Rows60Pack
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private def offset60_58cut451 : Gain.Quote := {high451 with k := 64}
private theorem offset60_58cut451_ok : Gain.Good offset60_58cut451 := limit_quote high451_ok (k:=64) (by decide)
private theorem offset60_58zone10 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 250 950 3789 := by rwk
private theorem offset60_58zone39 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 975 1475 3173 := by rwk
private theorem offset60_58zone60 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 1500 1800 2802 := by rwk
private theorem offset60_58zone73 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 1825 1950 2601 := by rwk
private theorem offset60_58zone79 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 1975 2025 2514 := by rwk
private theorem offset60_58zone82 : Gain.Rows60Rapid.Band offset60_58cut451 58 28275 35000 2050 2075 2473 := by rwk
private def offset60_58cut51 : Gain.Quote := {high51 with k := 64}
private theorem offset60_58cut51_ok : Gain.Good offset60_58cut51 := limit_quote high51_ok (k:=64) (by decide)
private theorem offset60_58zone84 : Gain.Rows60Rapid.Band offset60_58cut51 58 28275 35000 2100 2675 2446 := by rwk
private def offset60_58cut50 : Gain.Quote := {high50 with k := 64}
private theorem offset60_58cut50_ok : Gain.Good offset60_58cut50 := limit_quote high50_ok (k:=64) (by decide)
private theorem offset60_58zone108 : Gain.Rows60Rapid.Band offset60_58cut50 58 28275 35000 2700 3375 2152 := by rwk

theorem offset60_58 (hp : p.σ=5) (hk : 58 ≤ k) (hu : k < 65)
    (hr : 28275 ≤ Gain.Rows60Rapid.radius s j) (hR : Gain.Rows60Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 900 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 135)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h38 : i-j ≤ 38
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone39 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h72 : i-j ≤ 72
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone60 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone73 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone79 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rows60Rapid.exclude hp offset60_58cut451_ok offset60_58zone82 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h107 : i-j ≤ 107
  · have hg : 1000 ≤ spanGap i j := Rows60.corner (d:=84) (t:=146) hk
      (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
    exact Gain.Rows60Rapid.exclude hp offset60_58cut51_ok offset60_58zone84 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := Rows60.corner (d:=108) (t:=161) hk
    (by omega) (by decide) (by decide) (Rows60.exact_price hn.gate (by omega))
  exact Gain.Rows60Rapid.exclude hp offset60_58cut50_ok offset60_58zone108 hg (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 64 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
end
end

/- Source module: V14NewRapidRows60Strong -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem mid60row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+10 ≤ i) (_hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=56) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=133) (u:=175) (K:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h202 : i ≤ 202
  · exact smallCap (l:=176) (u:=202) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h216 : i ≤ 216
  · exact smallCap (l:=203) (u:=216) (K:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h223 : i ≤ 223
  · exact smallCap (l:=217) (u:=223) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h227 : i ≤ 227
  · exact smallCap (l:=224) (u:=227) (K:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=228) (u:=229) (K:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by rwk) hn
  exact smallCap (l:=230) (u:=230) (K:=40) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by rwk) hn

theorem mid60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+10 ≤ i) (hu : i-j < 101)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact mid60row123 hp hc hs (by omega) hh hd hu hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

/-- Splitting the original first ten cells into two groups strengthens the
binary lower bound without assuming the sign of the displacement. -/
theorem first_ten_65 (hi : i ≤ 110)
    (hn : Necessary p false s i j k m L β ξ c y w) : 65 ≤ k := by
  have hi' := hn.indices.2.1
  have h₁ : (101:ℝ) ≤ i := by exact_mod_cast hi'
  rcases le_or_gt i 105 with hl|hl
  · have h₂ : (i:ℝ) ≤ 105 := by exact_mod_cast hl
    refine risk_floor (l:=1287) (r:=1338) (w:=500000000000000000)
      (e:=1150) (h:=16) (n:=100) (g:=135713893977844767258166732874778)
      hi' ?_ ?_ (by decide) (by decide) (by decide +kernel) ?_ hn
    · unfold node; norm_num; linarith only [h₁]
    · unfold node; norm_num; linarith only [h₂]
    · norm_num [floorV,payment,node,readQ,Saving.Hard.Price.Acc.Q]
  have h₂ : (i:ℝ) ≤ 110 := by exact_mod_cast hi
  refine risk_floor (a:=106) (l:=1287) (r:=1400) (w:=500000000000000000)
    (e:=1150) (h:=16) (n:=100) (g:=121570028607503784347285448060014)
    (by omega) ?_ ?_ (by decide) (by decide) (by decide +kernel) ?_ hn
  · unfold node; norm_num; linarith only [h₁]
  · unfold node; norm_num; linarith only [h₂]
  · norm_num [floorV,payment,node,readQ,Saving.Hard.Price.Acc.Q]

theorem short_entry (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hJ : j ≤ 130)
    (hn : Necessary p false s i j k m L β ξ c y w) : 140 ≤ i := by
  have hl : 111 ≤ i := by
    by_contra! hl
    have hk := first_ten_65 (by omega) hn
    have hh : 400*(k:ℤ) + (if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j)^2 else ((i:ℤ)-j+1)^2)
        < 8800 + ((j:ℤ)+1)^2 := hn.gate.2.1
    have ht := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)+1)
      (by omega : (j:ℤ)+1 ≤ 131) 2
    have hk' : (65:ℤ) ≤ k := by omega
    split at hh
    · linarith only [hh,ht,hk',sq_nonneg ((i:ℤ)-j)]
    linarith only [hh,ht,hk',sq_nonneg ((i:ℤ)-j+1)]
  by_contra! hi
  have hj := frontier hp hr hs hn
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=50) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hr <;> first | omega | norm_num
  rcases le_or_gt i 120 with ht|ht
  · exact smallCap (l:=111) (u:=120) (K:=65) hw hm (by decide) (by decide)
      hl ht hJ (by decide) (by rwk) hn
  exact smallCap (l:=121) (u:=139) (K:=65) hw hm (by decide) (by decide)
    (by omega) (by omega) hJ (by decide) (by rwk) hn

theorem floor27 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 27 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : 123 ≤ j := by
  by_contra! hj
  have hi := short_entry hp hr hs (by omega) hn
  have hz : i-j < 126 := by
    by_contra! hz
    have hx := (exact_price hn.gate (by omega)).1
    have he := Nat.mul_le_mul hz hz
    have hb := Nat.mul_le_mul (show j+1 ≤ 123 by omega) (show j+1 ≤ 123 by omega)
    omega
  exact rear60 hp hr hs (frontier hp hr hs hn) (by omega) (by omega) hz hn

theorem floor40 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 40 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : 131 ≤ j := by
  by_contra! hj
  have hi := short_entry hp hr hs (by omega) hn
  have hz : i-j < 101 := by
    by_contra! hz
    have hx := (exact_price hn.gate (by omega)).1
    have he := Nat.mul_le_mul hz hz
    have hb := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    omega
  exact mid60 hp hr hs (floor27 hp hr hs (by omega) hn) (by omega) (by omega) hz hn

theorem higher_departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    (0.27 ≤ R (p.fit T) u → 3.075 ≤ q) ∧ (0.40 ≤ R (p.fit T) u → 3.275 ≤ q) := by
  obtain ⟨s,i,j,k,_,_,hs,_,_,_,hh,_,hn⟩ := late_grid ht hp hk hi ha ho hq hu hc
  have hl := hh.qCell.1
  unfold node at hl
  constructor
  · intro hv
    have hj : (123:ℝ) ≤ j := by exact_mod_cast floor27 hp (.late hs) hs (risk_cell hh hv) hn
    linarith only [hl,hj]
  intro hv
  have hb := hh.vCell.2
  unfold floorV at hb
  have hk' : 39 < k := by exact_mod_cast (show (39:ℝ)<k by linarith only [hv,hb])
  have hj : (131:ℝ) ≤ j := by exact_mod_cast floor40 hp (.late hs) hs (by omega) hn
  linarith only [hl,hj]

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidRows60Charge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem charge60row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 131 ≤ j) (hh : j ≤ 159)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := zone0 s hs hu j (by omega) (by omega)
  by_cases h108 : i ≤ 108
  · exact Toll.exclude_all_late (z:=60) (l:=101) (u:=108) (B:=8) (d:=57) (g:=345)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h127 : i ≤ 127
  · exact Toll.exclude_all_late (z:=60) (l:=109) (u:=127) (B:=4) (d:=49) (g:=385)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h150 : i ≤ 150
  · exact Toll.exclude_all_late (z:=60) (l:=128) (u:=150) (B:=4) (d:=30) (g:=480)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=60) (l:=151) (u:=168) (B:=2) (d:=7) (g:=595)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee60_first (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 131 ≤ j) (hh : j ≤ 159)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  exact charge60row131 hp hc hs hu (by omega) hh hn

private theorem charge60row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 160 ≤ j) (hh : j ≤ 169)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone1 s hs hu j (by omega) (by omega)
  by_cases h131 : i ≤ 131
  · exact Toll.exclude_all_late (z:=68) (l:=101) (u:=131) (B:=2) (d:=67) (g:=335)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h175 : i ≤ 175
  · exact Toll.exclude_all_late (z:=68) (l:=132) (u:=175) (B:=1) (d:=36) (g:=490)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h201 : i ≤ 201
  · exact Toll.exclude_all_late (z:=68) (l:=176) (u:=201) (B:=1) (d:=0) (g:=702)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h209 : i ≤ 209
  · exact Toll.exclude_all_late (z:=68) (l:=202) (u:=209) (B:=1) (d:=0) (g:=806)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h212 : i ≤ 212
  · exact Toll.exclude_all_late (z:=68) (l:=210) (u:=212) (B:=1) (d:=0) (g:=838)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=68) (l:=213) (u:=213) (B:=1) (d:=0) (g:=850)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

private theorem charge60row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 170 ≤ j) (hh : j ≤ 178)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone1 s hs hu j (by omega) (by omega)
  by_cases h130 : i ≤ 130
  · exact Toll.exclude_all_late (z:=71) (l:=101) (u:=130) (B:=2) (d:=76) (g:=326)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h177 : i ≤ 177
  · exact Toll.exclude_all_late (z:=71) (l:=131) (u:=177) (B:=1) (d:=46) (g:=476)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h205 : i ≤ 205
  · exact Toll.exclude_all_late (z:=71) (l:=178) (u:=205) (B:=1) (d:=0) (g:=710)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h213 : i ≤ 213
  · exact Toll.exclude_all_late (z:=71) (l:=206) (u:=213) (B:=1) (d:=0) (g:=822)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=71) (l:=214) (u:=215) (B:=1) (d:=0) (g:=854)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee60_second (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 160 ≤ j) (hh : j ≤ 178)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_cases h169 : j ≤ 169
  · exact charge60row160 hp hc hs hu (by omega) h169 hn
  exact charge60row170 hp hc hs hu (by omega) hh hn

private theorem charge60row179 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 179 ≤ j) (hh : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=72) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := zone2 s hs hu j (by omega) (by omega)
  by_cases h145 : i ≤ 145
  · exact Toll.exclude_all_late (z:=74) (l:=101) (u:=145) (B:=1) (d:=98) (g:=304)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h194 : i ≤ 194
  · exact Toll.exclude_all_late (z:=74) (l:=146) (u:=194) (B:=1) (d:=53) (g:=529)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h217 : i ≤ 217
  · exact Toll.exclude_all_late (z:=74) (l:=195) (u:=217) (B:=1) (d:=4) (g:=774)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=74) (l:=218) (u:=220) (B:=1) (d:=0) (g:=870)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee60_last (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hj : 179 ≤ j) (hh : j ≤ 200)
    (hn : Necessary p false s i j k m L β ξ c y w) : 900 ≤ spanGap i j := by
  exact charge60row179 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem large60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hu : s < 80) (hj : 131 ≤ j) (hn : Necessary p false s i j k m L β ξ c y w) :
    900 ≤ spanGap i j ∧ j+10 ≤ i ∧ j ≤ 200 ∧ k < 105 ∧
    28275 ≤ 10000+250*s+25*j ∧ 10000+250*s+25*j ≤ 35000 := by
  have hj' := Rows60.upper_j hp hc hs hu hn
  have hg : 900 ≤ spanGap i j := by
    rcases le_or_gt 179 j with hh|hh
    · exact fee60_last hp hc hs hu hh (by omega) hn
    rcases le_or_gt 160 j with ht|ht
    · exact fee60_second hp hc hs hu ht (by omega) hn
    by_contra! hx
    have hd := fee60_first hp hc hs hu hj (by omega) hn
    exact ridge60 hp hc hs hj (by omega) hd (by unfold spanGap at hx; omega) hx hn
  have hd : j+10 ≤ i := by unfold spanGap at hg; omega
  have hc' := Rows60.cap hp hc hs hu (by omega) hn
  omega

theorem cap60 {K d : ℕ} (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hk : K ≤ k)
    (h₁ : 5100^2 ≤ 250000*K+625*((d+1)*(d+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : i-j ≤ d := by
  by_contra! hi
  have hd : d+1 ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul hd hd
  have hc' := Rows60.cap hp hc hs hu (by omega) hn
  omega

theorem upper_band (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hu : s < 80) (hk : 43 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) :
    131 ≤ j ∧ j ≤ 200 ∧ j+10 ≤ i ∧ i ≤ j+156 ∧ k < 105 ∧
    900 ≤ spanGap i j := by
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  obtain ⟨hg,hl,hh,ht,_,_⟩ := large60 hp hc hs hu hj hn
  have hd : i-j ≤ 156 := cap60 hp hc hs hu hk (by decide) hn
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
end
end

/- Source module: V14NewRapidRows60Pay -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

def readQuote (q : Quote) : Gain.Quote := ⟨q.m,q.k,q.j,q.l,q.p,q.cut,q.idx,q.tr,q.w⟩

def readBand (b : Early.Band) : Gain.Early.Band := ⟨b.L,b.K,b.P,b.Q,b.B⟩

/-- The numerical checks have identical meaning after transport to the original types. -/
theorem paid_iff (b : Early.Band) : Early.Paid b ↔ Gain.Early.Paid (readBand b) := Iff.rfl
theorem raised_iff (b : Early.Band) : Early.Raised b ↔ Gain.Early.Rows60Extras.Raised (readBand b) := Iff.rfl
theorem region_iff (b : Early.Band) (q : Quote) (K r R D : ℕ) :
    FirstGrid.Region b q K r R D ↔
      Gain.Rows60Rapid.FirstGrid.Region (readBand b) (readQuote q) K r R D := Iff.rfl
theorem band_iff (q : Quote) (K r R d D a : ℕ) :
    Band q K r R d D a ↔ Gain.Rows60Rapid.Band (readQuote q) K r R d D a := Iff.rfl

theorem unpaid (hp : p.σ=5) (hd : j+2 ≤ i) (hi : i ≤ 416)
    (h : Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) :
    ∃ q, Listed q ∧ ¬ Gain.Good (readQuote q) := by
  cases h with
  | @early b q K r R D hb hq h hg hr hR hz hD hK hk hpt =>
    refine ⟨q,hq,?_⟩
    intro hu
    have ht := (region_iff b q K r R D).mp h
    rcases hb with hb|hb
    · exact Gain.Rows60Rapid.FirstGrid.reject hp ((paid_iff b).mp hb) hu ht hg hd hi
        hr hR hz hD hK hk hpt hn
    exact Gain.Rows60Rapid.FirstGrid.reject_raised hp ((raised_iff b).mp hb) hu ht hg hd hi
      hr hR hz hD hK hk hpt hn
  | @late q K r R d D a hq h hg hr hR hz hD hK hk =>
    refine ⟨q,hq,?_⟩
    intro hu
    exact Gain.Rows60Rapid.exclude (next:=false) hp hu ((band_iff q K r R d D a).mp h)
      hg (by omega) hi hr hR hz hD hK hk (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end

/- Source module: V14NewRapidRows60Exclude -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem reject_hit (hp : p.σ=5) (hd : j+2 ≤ i) (hi : i ≤ 416)
    (h : Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hq,hg⟩ := unpaid hp hd hi h hn
  exact hg (listed_price hq)

theorem risk_small (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hK : k < 43) (hJ : j ≤ 180)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  have hd := displacement hp hr hs hK (by omega) hn
  have hc := gate_cap hn.gate hJ (by omega)
  obtain ⟨_,hz,hi,h⟩ := real_width_hit hp hr hs hS hk hK (by omega) hc hn
  exact reject_hit hp (by omega) hi h hn

theorem small_control (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ico (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.43)
    (hc' : q < 4.525 ∨ q < 5.025 ∧ R (p.fit T) u + 0.04*(u-(a+q))^2 < 1.0404) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hd,hi',_,_,_,hn,h⟩ :=
    expensive_hit ht hp hk hi ha ho hq hu hc ⟨hv',hv⟩ hc'
  exact reject_hit hp (by omega) hi' h hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidRows60BandRisk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem band_risk (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hK : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  obtain ⟨_,_,hd,hi,h⟩ := bounded_hit hp hr hs hS hk hK hn
  exact reject_hit hp (by omega) hi h hn

theorem band_control (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) :
    0.43 ≤ R (p.fit T) u := by
  by_contra! hv'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hJ,hd,hi',_,_,_,hn,h⟩ :=
    closed_hit ht hp hk hi ha ho hq hu hc ⟨hv,hv'⟩
  exact reject_hit hp (by omega) (by omega) h hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidRows60Below27 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open GateCount Gain.Rows60Rapid Gain.Rows60Pack
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem band65_10 : Gain.Rows60Rapid.Band high451 65 28275 33425 250 1250 4230 :=
  (Rows60.band_iff Rows60.UpperChecks.high451 65 28275 33425 250 1250 4230).mp Rows60.UpperChecks.band65_10
private theorem band65_51 : Gain.Rows60Rapid.Band high451 65 28275 33425 1275 1950 3376 :=
  (Rows60.band_iff Rows60.UpperChecks.high451 65 28275 33425 1275 1950 3376).mp Rows60.UpperChecks.band65_51
private theorem band65_79 : Gain.Rows60Rapid.Band high51 65 28275 33425 1975 2750 2914 :=
  (Rows60.band_iff Rows60.UpperChecks.high51 65 28275 33425 1975 2750 2914).mp Rows60.UpperChecks.band65_79
private theorem band65_111 : Gain.Rows60Rapid.Band high51 65 28275 33425 2775 3100 2489 :=
  (Rows60.band_iff Rows60.UpperChecks.high51 65 28275 33425 2775 3100 2489).mp Rows60.UpperChecks.band65_111
private theorem band80_10 : Gain.Rows60Rapid.Band high452 80 28275 33425 250 1475 4880 :=
  (Rows60.band_iff Rows60.UpperChecks.high452 80 28275 33425 250 1475 4880).mp Rows60.UpperChecks.band80_10
private theorem band80_60 : Gain.Rows60Rapid.Band high452 80 28275 33425 1500 2100 3839 :=
  (Rows60.band_iff Rows60.UpperChecks.high452 80 28275 33425 1500 2100 3839).mp Rows60.UpperChecks.band80_60
private theorem band80_85 : Gain.Rows60Rapid.Band high452 80 28275 33425 2125 2450 3422 :=
  (Rows60.band_iff Rows60.UpperChecks.high452 80 28275 33425 2125 2450 3422).mp Rows60.UpperChecks.band80_85

theorem risk60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s) (hu : s < 75)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 65 := by
  by_contra! hk
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  have hJ := Rows60.short_stop hp hc hs hu hn
  obtain ⟨hg,hl,_,ht,_,_⟩ := large60 hp hc hs (by omega) hj hn
  have hr : 28275 ≤ Gain.Rows60Rapid.radius s j := by unfold Gain.Rows60Rapid.radius; omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 33425 := by unfold Gain.Rows60Rapid.radius; omega
  have hd : i-j ≤ 124 := cap60 hp hc hs (by omega) hk (by decide) hn
  have hi : i ≤ 416 := by omega
  rcases le_or_gt 80 k with he|he
  · have hd' : i-j ≤ 98 := cap60 hp hc hs (by omega) he (by decide) hn
    by_cases h : i ≤ j+59
    · exact Gain.Rows60Rapid.exclude hp high452_ok band80_10 hg (by omega) hi hr hR
        (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) he
        (show k ≤ 104 by omega) (by simp) hn
    by_cases h' : i ≤ j+84
    · exact Gain.Rows60Rapid.exclude hp high452_ok band80_60 hg (by omega) hi hr hR
        (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) he
        (show k ≤ 104 by omega) (by simp) hn
    exact Gain.Rows60Rapid.exclude hp high452_ok band80_85 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) he
      (show k ≤ 104 by omega) (by simp) hn
  by_cases h : i ≤ j+50
  · exact Gain.Rows60Rapid.exclude hp high451_ok band65_10 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  by_cases h' : i ≤ j+78
  · exact Gain.Rows60Rapid.exclude hp high451_ok band65_51 hg (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  have hg' : 1000 ≤ spanGap i j := by
    have hj' : 153 ≤ j := by
      by_contra! hx
      have hx' := (Rows60.exact_price hn.gate (by omega)).1
      have hh : 79 ≤ i-j := by omega
      have hh' := Nat.mul_le_mul hh hh
      have hj' := Nat.mul_le_mul (show j+1 ≤ 153 by omega) (show j+1 ≤ 153 by omega)
      omega
    unfold spanGap; omega
  by_cases h'' : i ≤ j+110
  · exact Gain.Rows60Rapid.exclude hp high51_ok band65_79 hg' (by omega) hi hr hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  exact Gain.Rows60Rapid.exclude hp high51_ok band65_111 hg' (by omega) hi hr hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega) hk
    (show k ≤ 79 by omega) (by simp) hn
theorem below58 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (h65 : k < 65) (hn : Necessary p false s i j k m L β ξ c y w) : k < 58 := by
  by_contra! hk
  have hl := h65
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  obtain ⟨hg,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have hd' : i-j ≤ 135 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_58 hp hk hl hr hR (by omega) hg (by omega) hd' hn

theorem below48 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (h65 : k < 65) (hn : Necessary p false s i j k m L β ξ c y w) : k < 48 := by
  by_contra! hk
  have hl := below58 hp hc hs hu h65 hn
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  obtain ⟨g900,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have g960 : 960 ≤ spanGap i j := by
    by_contra! hx
    exact rise960 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g900 hx (by omega) hn
  rcases le_or_gt 55 k with h55|h55
  · have hu' : i-j ≤ 140 := cap60 hp hc hs hu h55 (by decide) hn
    exact offset60_55 hp h55 (by omega) hr hR (by omega) g960 (by omega) hu' hn
  have g980 : 980 ≤ spanGap i j := by
    by_contra! hx
    exact rise980 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g960 hx (by omega) hn
  rcases le_or_gt 51 k with h51|h51
  · have hu' : i-j ≤ 145 := cap60 hp hc hs hu h51 (by decide) hn
    exact offset60_51 hp h51 (by omega) hr hR (by omega) g980 (by omega) hu' hn
  have g1000 : 1000 ≤ spanGap i j := by
    by_contra! hx
    exact rise1000 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g980 hx (by omega) hn
  rcases le_or_gt 50 k with h50|h50
  · have hu' : i-j ≤ 147 := cap60 hp hc hs hu h50 (by decide) hn
    exact offset60_50 hp h50 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  have hu' : i-j ≤ 149 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_48 hp hk (by omega) hr hR (by omega) g1000 (by omega) hu' hn

theorem below43 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (h65 : k < 65) (hn : Necessary p false s i j k m L β ξ c y w) : k < 43 := by
  by_contra! hk
  have hl := below48 hp hc hs hu h65 hn
  have hj := Rows60.floor40 hp hc hs (by omega) hn
  obtain ⟨g900,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have g960 : 960 ≤ spanGap i j := by
    by_contra! hx
    exact rise960 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g900 hx (by omega) hn
  have g980 : 980 ≤ spanGap i j := by
    by_contra! hx
    exact rise980 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g960 hx (by omega) hn
  have g1000 : 1000 ≤ spanGap i j := by
    by_contra! hx
    exact rise1000 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g980 hx (by omega) hn
  rcases le_or_gt 47 k with h47|h47
  · have hu' : i-j ≤ 151 := cap60 hp hc hs hu h47 (by decide) hn
    exact offset60_47 hp h47 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  rcases le_or_gt 45 k with h45|h45
  · have hu' : i-j ≤ 153 := cap60 hp hc hs hu h45 (by decide) hn
    exact offset60_45 hp h45 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  rcases le_or_gt 44 k with h44|h44
  · have hu' : i-j ≤ 154 := cap60 hp hc hs hu h44 (by decide) hn
    exact offset60_44 hp h44 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  have hu' : i-j ≤ 156 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_43 hp hk (by omega) hr hR (by omega) g1000 (by omega) hu' hn

theorem below27 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 75)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 :=
  Rows60.band_risk hp hc hs hu (below43 hp hc hs (by omega) (risk60 hp hc hs hu hn) hn) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine.Below
end
end

/- Source module: V14NewRapidRows60NoExpensive -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force.Curved.Rows60Fine.Below
set_option maxHeartbeats 14000000
set_option maxRecDepth 45000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

/-- Exclusion on the full closed band in the first-passage formulation. -/
theorem low_band (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.27 := by
  obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := closed_grid ht hp hk hi ha ho hq hu hc
  by_contra! hv
  exact not_lt_of_ge (risk_cell hh hv) (below27 hp (.late hs) hs hS hn)

/-- Drop the extra NearConclusion and FirstDeparture data from the negative
target. The resulting exclusion applies to every witness in Atlas.Seven. -/
theorem no_expensive (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (ha : 25 ≤ a) :
    ¬(a ≤ 28.75 ∧ IncomingData T (R (p.fit T)) r a ∧
      ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (R (p.fit T) a) ∧
      Reach T (R (p.fit T)) a q ∧
      ∃ u, Candidate T (R (p.fit T)) a q u ∧ 0.27 ≤ R (p.fit T) u) := by
  rintro ⟨hA,hi,_,_,hq,hl,hg,ho,_,hc,hv⟩
  exact not_lt_of_ge hv (low_band ht hp hk hi ⟨ha,hA⟩ ho hq (hl.trans_le hg) hc)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidRows60Pass_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open FineGate.Force.Curved.Rows60Fine.Below
set_option maxHeartbeats 14000000
set_option maxRecDepth 45000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q : ℝ}


/-- The proposition in AtlasSeven.Expensive, reproduced literally so that
this branch can be verified without replaying the unrelated later rows. -/
def AtlasExpensive (T f : ℝ → ℝ) (r a : ℝ) : Prop :=
  a ≤ 28.75 ∧ IncomingData T f r a ∧ ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
    NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
    ∃ u, Candidate T f a q u ∧ 0.27 ≤ f u

theorem no_atlas_expensive (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (ha : 25 ≤ a) : ¬ AtlasExpensive T (R (p.fit T)) r a := by
  rintro ⟨hA,hi,L,q,hq,hl,hg,_,_,ho,u,hc,hv⟩
  exact no_expensive ht hp hk ha ⟨hA,hi,L,q,hq,hl,hg,ho,u,hc,hv⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
end
end

/- Source module: V14NewRapidRows40Bid3_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_68


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower42_69


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower42_69
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower40_68 : Quote := ⟨40,68,40,1175979934698984192,702279390059099245,790,361,88,111327533003835523072⟩
theorem lower40_68_ok : Good lower40_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower40_68) (h:=740) (by decide +kernel) Acc.Rows40Orders.lower40_68.trialOK_here Acc.Rows40Orders.lower40_68.pricing⟩

def lower42_69 : Quote := ⟨42,69,40,1129863074514710272,607753499018245845,783,355,87,95820495652119838720⟩
theorem lower42_69_ok : Good lower42_69 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower42_69) (h:=735) (by decide +kernel) Acc.Rows40Orders.lower42_69.trialOK_here Acc.Rows40Orders.lower42_69.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper65_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack
private def bid65_lower40_68 : Gain.Quote := {lower40_68 with k := 68}
private theorem bid65_lower40_68_ok : Gain.Good bid65_lower40_68 :=
  limit_quote lower40_68_ok (k:=68) (by decide)
private theorem band65_1 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23275 29475 25 250 4129 := by rwk
private theorem band65_11 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23275 29475 275 475 3888 := by rwk
private theorem band65_20 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23300 29475 500 700 3684 := by rwk
private theorem band65_29 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23350 29475 725 900 3492 := by rwk
private theorem band65_37 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23400 29475 925 1050 3331 := by rwk
private theorem band65_43 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23450 29475 1075 1175 3216 := by rwk
private theorem band65_48 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23475 29475 1200 1275 3124 := by rwk
private theorem band65_52 :
    Gain.Rows60Rapid.Band bid65_lower40_68 65 23525 29475 1300 1350 3053 := by rwk
private def bid65_lower42_69 : Gain.Quote := {lower42_69 with k := 68}
private theorem bid65_lower42_69_ok : Gain.Good bid65_lower42_69 :=
  limit_quote lower42_69_ok (k:=68) (by decide)
private theorem band65_55 :
    Gain.Rows60Rapid.Band bid65_lower42_69 65 23550 29475 1375 1750 3001 := by rwk
private def bid65_451 : Gain.Quote := {high451 with k := 68}
private theorem bid65_451_ok : Gain.Good bid65_451 :=
  limit_quote high451_ok (k:=68) (by decide)
private theorem band65_71 :
    Gain.Rows60Rapid.Band bid65_451 65 23725 29475 1775 2200 2742 := by rwk
private def bid65_51 : Gain.Quote := {high51 with k := 68}
private theorem bid65_51_ok : Gain.Good bid65_51 :=
  limit_quote high51_ok (k:=68) (by decide)
private theorem band65_89 :
    Gain.Rows60Rapid.Band bid65_51 65 23950 29475 2225 3100 2487 := by rwk

theorem range65 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 65 ≤ k) (hK : k ≤ 68) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 124 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h10 : i-j ≤ 10
  · have hj' := cornerJ (d:=1) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h19 : i-j ≤ 19
  · have hj' := cornerJ (d:=11) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_11 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h28 : i-j ≤ 28
  · have hj' := cornerJ (d:=20) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_20 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h36 : i-j ≤ 36
  · have hj' := cornerJ (d:=29) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h42 : i-j ≤ 42
  · have hj' := cornerJ (d:=37) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_37 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h47 : i-j ≤ 47
  · have hj' := cornerJ (d:=43) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_43 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h51 : i-j ≤ 51
  · have hj' := cornerJ (d:=48) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h54 : i-j ≤ 54
  · have hj' := cornerJ (d:=52) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower40_68_ok band65_52 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h70 : i-j ≤ 70
  · have hj' := cornerJ (d:=55) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_lower42_69_ok band65_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerJ (d:=71) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid65_451_ok band65_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=89) (t:=158) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid65_51_ok band65_89 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below65 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 65 := by
  by_contra! hk
  obtain ⟨hj,hg⟩ := high_span hp hr hs hS (by omega) hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  have hu := below69 hp hr hs hS hn
  exact range65 hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual65 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.65 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 64 := by
      exact_mod_cast Nat.le_of_lt_succ (below65 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)



end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
