/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RW40
public import WitsBenchmark.V14NewRapidRows40Upper48

public import WitsBenchmark.V14NewRapidRows40Front_T
public import WitsBenchmark.V14NewRapidRows40Gap

public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.V14NewRapidRows40Bid14_T

/- Source module: V14NewRapidRows40Upper45 -/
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
private def bid45L_lower44_49 : Gain.Quote := {lower44_49 with k := 47}
private theorem bid45L_lower44_49_ok : Gain.Good bid45L_lower44_49 :=
  limit_quote lower44_49_ok (k:=47) (by decide)
private theorem band45L_25 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 22525 25475 625 1025 2585 := by rwk
private theorem band45L_42 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 22600 25475 1050 1400 2225 := by rwk
private theorem band45L_57 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 22775 25475 1425 1675 1957 := by rwk
private theorem band45L_68 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 22925 25475 1700 1900 1788 := by rwk
private theorem band45L_77 :
    Gain.Rows40Harm.HarmBand bid45L_lower44_49 45 23075 25475 1925 2025 1664 := by rwk
private def bid45L_lower45_49 : Gain.Quote := {lower45_49 with k := 47}
private theorem bid45L_lower45_49_ok : Gain.Good bid45L_lower45_49 :=
  limit_quote lower45_49_ok (k:=47) (by decide)
private theorem band45L_82 :
    Gain.Rows40Harm.HarmBand bid45L_lower45_49 45 23150 25475 2050 2175 1601 := by rwk
private def bid45L_lower47_50 : Gain.Quote := {lower47_50 with k := 47}
private theorem bid45L_lower47_50_ok : Gain.Good bid45L_lower47_50 :=
  limit_quote lower47_50_ok (k:=47) (by decide)
private theorem band45L_88 :
    Gain.Rows40Harm.HarmBand bid45L_lower47_50 45 23250 25475 2200 2425 1529 := by rwk
private def bid45L_982 : Gain.Quote := {high982 with k := 47}
private theorem bid45L_982_ok : Gain.Good bid45L_982 :=
  limit_quote high982_ok (k:=47) (by decide)
private theorem band45L_98 :
    Gain.Rows40Harm.HarmBand bid45L_982 45 23425 25475 2450 2875 1421 := by rwk
private def bid45L_550 : Gain.Quote := {high550 with k := 47}
private theorem bid45L_550_ok : Gain.Good bid45L_550 :=
  limit_quote high550_ok (k:=47) (by decide)
private theorem band45L_116 :
    Gain.Rows60Rapid.Band bid45L_550 45 23750 25475 2900 3025 1618 := by rwk
private def bid45L_600 : Gain.Quote := {high600 with k := 47}
private theorem bid45L_600_ok : Gain.Good bid45L_600 :=
  limit_quote high600_ok (k:=47) (by decide)
private theorem band45L_122 :
    Gain.Rows60Rapid.Band bid45L_600 45 23875 25475 3050 3225 1566 := by rwk
private def bid45L_640 : Gain.Quote := {high640 with k := 47}
private theorem bid45L_640_ok : Gain.Good bid45L_640 :=
  limit_quote high640_ok (k:=47) (by decide)
private theorem band45L_130 :
    Gain.Rows60Rapid.Band bid45L_640 45 24025 25475 3250 3750 1501 := by rwk
private theorem band45L_151 :
    Gain.Rows60Rapid.Band bid45L_640 45 24450 25475 3775 3825 1349 := by rwk

theorem range45L (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 44)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hk : 45 ≤ k) (hK : k ≤ 47) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 25 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 153 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h41 : i-j ≤ 41
  · have hj' := cornerSplitJ (d:=25) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h56 : i-j ≤ 56
  · have hj' := cornerSplitJ (d:=42) (t:=104) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_42 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h67 : i-j ≤ 67
  · have hj' := cornerSplitJ (d:=57) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_57 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h76 : i-j ≤ 76
  · have hj' := cornerSplitJ (d:=68) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h81 : i-j ≤ 81
  · have hj' := cornerSplitJ (d:=77) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower44_49_ok band45L_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h87 : i-j ≤ 87
  · have hj' := cornerSplitJ (d:=82) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower45_49_ok band45L_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h97 : i-j ≤ 97
  · have hj' := cornerSplitJ (d:=88) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_lower47_50_ok band45L_88 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h115 : i-j ≤ 115
  · have hj' := cornerSplitJ (d:=98) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45L_982_ok band45L_98 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h121 : i-j ≤ 121
  · have hj' := cornerSplitJ (d:=116) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45L_550_ok band45L_116 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h129 : i-j ≤ 129
  · have hj' := cornerSplitJ (d:=122) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45L_600_ok band45L_122 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h150 : i-j ≤ 150
  · have hj' := cornerSplitJ (d:=130) (t:=161) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45L_640_ok band45L_130 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=151) (t:=178) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid45L_640_ok band45L_151 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid45H_lower44_49 : Gain.Quote := {lower44_49 with k := 47}
private theorem bid45H_lower44_49_ok : Gain.Good bid45H_lower44_49 :=
  limit_quote lower44_49_ok (k:=47) (by decide)
private theorem band45H_25 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 23525 29475 625 1025 2585 := by rwk
private theorem band45H_42 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 23600 29475 1050 1375 2225 := by rwk
private theorem band45H_56 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 23775 29475 1400 1650 1974 := by rwk
private theorem band45H_67 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 23925 29475 1675 1850 1802 := by rwk
private theorem band45H_75 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 24025 29475 1875 1950 1690 := by rwk
private theorem band45H_79 :
    Gain.Rows40Harm.HarmBand bid45H_lower44_49 45 24100 29475 1975 2000 1638 := by rwk
private def bid45H_lower45_49 : Gain.Quote := {lower45_49 with k := 47}
private theorem bid45H_lower45_49_ok : Gain.Good bid45H_lower45_49 :=
  limit_quote lower45_49_ok (k:=47) (by decide)
private theorem band45H_81 :
    Gain.Rows40Harm.HarmBand bid45H_lower45_49 45 24125 29475 2025 2125 1613 := by rwk
private def bid45H_lower47_50 : Gain.Quote := {lower47_50 with k := 47}
private theorem bid45H_lower47_50_ok : Gain.Good bid45H_lower47_50 :=
  limit_quote lower47_50_ok (k:=47) (by decide)
private theorem band45H_86 :
    Gain.Rows40Harm.HarmBand bid45H_lower47_50 45 24200 29475 2150 2350 1552 := by rwk
private def bid45H_982 : Gain.Quote := {high982 with k := 47}
private theorem bid45H_982_ok : Gain.Good bid45H_982 :=
  limit_quote high982_ok (k:=47) (by decide)
private theorem band45H_95 :
    Gain.Rows40Harm.HarmBand bid45H_982 45 24375 29475 2375 2800 1452 := by rwk
private def bid45H_550 : Gain.Quote := {high550 with k := 47}
private theorem bid45H_550_ok : Gain.Good bid45H_550 :=
  limit_quote high550_ok (k:=47) (by decide)
private theorem band45H_113 :
    Gain.Rows40Harm.HarmBand bid45H_550 45 24700 29475 2825 3000 1400 := by rwk
private def bid45H_600 : Gain.Quote := {high600 with k := 47}
private theorem bid45H_600_ok : Gain.Good bid45H_600 :=
  limit_quote high600_ok (k:=47) (by decide)
private theorem band45H_121 :
    Gain.Rows60Rapid.Band bid45H_600 45 24850 29475 3025 3200 1574 := by rwk
private def bid45H_640 : Gain.Quote := {high640 with k := 47}
private theorem bid45H_640_ok : Gain.Good bid45H_640 :=
  limit_quote high640_ok (k:=47) (by decide)
private theorem band45H_129 :
    Gain.Rows60Rapid.Band bid45H_640 45 25000 29475 3225 3750 1508 := by rwk
private theorem band45H_151 :
    Gain.Rows60Rapid.Band bid45H_640 45 25450 29475 3775 3825 1349 := by rwk

theorem range45H (hp : p.σ=5) (hs : 44 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hk : 45 ≤ k) (hK : k ≤ 47) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 25 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 153 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h41 : i-j ≤ 41
  · have hj' := cornerSplitJ (d:=25) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h55 : i-j ≤ 55
  · have hj' := cornerSplitJ (d:=42) (t:=104) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_42 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := cornerSplitJ (d:=56) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h74 : i-j ≤ 74
  · have hj' := cornerSplitJ (d:=67) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h78 : i-j ≤ 78
  · have hj' := cornerSplitJ (d:=75) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_75 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := cornerSplitJ (d:=79) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower44_49_ok band45H_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h85 : i-j ≤ 85
  · have hj' := cornerSplitJ (d:=81) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower45_49_ok band45H_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h94 : i-j ≤ 94
  · have hj' := cornerSplitJ (d:=86) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_lower47_50_ok band45H_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h112 : i-j ≤ 112
  · have hj' := cornerSplitJ (d:=95) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_982_ok band45H_95 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=113) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid45H_550_ok band45H_113 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h128 : i-j ≤ 128
  · have hj' := cornerSplitJ (d:=121) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45H_600_ok band45H_121 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h150 : i-j ≤ 150
  · have hj' := cornerSplitJ (d:=129) (t:=160) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45H_640_ok band45H_129 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=151) (t:=178) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid45H_640_ok band45H_151 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below45 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 45 := by
  by_contra! hk
  have hu := below48 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread45L hp hr hs hS hk (by omega) hn
  rcases lt_or_ge s 44 with hx|hx
  · exact range45L hp hs hx hj hJ hg hk (by omega) hd hc hn
  exact range45H hp hx hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual45 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.45 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 44 := by
      exact_mod_cast Nat.le_of_lt_succ (below45 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Spread42 -/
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

private theorem press42 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=45 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 45) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower42_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 114) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=35) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 186 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 73 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h135 : i ≤ 135
  · exact press42 (l:=111) (u:=135) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h164 : i ≤ 164
  · exact press42 (l:=136) (u:=164) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h184 : i ≤ 184
  · exact press42 (l:=165) (u:=184) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=185) (u:=186) (A:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_115 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 115 ≤ j) (hJ : j ≤ 119) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=39) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 198 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 80 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h147 : i ≤ 147
  · exact press42 (l:=116) (u:=147) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h177 : i ≤ 177
  · exact press42 (l:=148) (u:=177) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h193 : i ≤ 193
  · exact press42 (l:=178) (u:=193) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=194) (u:=198) (A:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 120 ≤ j) (hJ : j ≤ 121) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=40) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 203 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 83 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h154 : i ≤ 154
  · exact press42 (l:=121) (u:=154) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h183 : i ≤ 183
  · exact press42 (l:=155) (u:=183) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press42 (l:=184) (u:=196) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press42 (l:=197) (u:=201) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=202) (u:=203) (A:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_122 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 122 ≤ j) (hJ : j ≤ 125) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=40) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 81 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h158 : i ≤ 158
  · exact press42 (l:=123) (u:=158) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h186 : i ≤ 186
  · exact press42 (l:=159) (u:=186) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h199 : i ≤ 199
  · exact press42 (l:=187) (u:=199) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press42 (l:=200) (u:=203) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press42 (l:=204) (u:=204) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=205) (u:=205) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_126 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 126 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=41) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 206 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 75 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h162 : i ≤ 162
  · exact press42 (l:=127) (u:=162) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h189 : i ≤ 189
  · exact press42 (l:=163) (u:=189) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press42 (l:=190) (u:=200) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press42 (l:=201) (u:=204) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press42 (l:=205) (u:=205) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=206) (u:=206) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 141) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=43) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 68 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h171 : i ≤ 171
  · exact press42 (l:=134) (u:=171) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press42 (l:=172) (u:=195) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press42 (l:=196) (u:=204) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press42 (l:=205) (u:=207) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=208) (u:=208) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_142 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 142 ≤ j) (hJ : j ≤ 151) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 210 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 60 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h180 : i ≤ 180
  · exact press42 (l:=143) (u:=180) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press42 (l:=181) (u:=200) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press42 (l:=201) (u:=208) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=209) (u:=210) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_152 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 152 ≤ j) (hJ : j ≤ 164) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=47) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 212 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 49 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h188 : i ≤ 188
  · exact press42 (l:=153) (u:=188) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press42 (l:=189) (u:=205) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press42 (l:=206) (u:=211) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=212) (u:=212) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_165 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 165 ≤ j) (hJ : j ≤ 179) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=50) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 215 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 37 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h197 : i ≤ 197
  · exact press42 (l:=166) (u:=197) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press42 (l:=198) (u:=210) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=211) (u:=215) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower42_180 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 180 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=54) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 217 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 29 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h208 : i ≤ 208
  · exact press42 (l:=181) (u:=208) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press42 (l:=209) (u:=217) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread42 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 42 ≤ k) (hK : k < 45)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 900 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h114 : j ≤ 114
  · exact lower42_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h119 : j ≤ 119
  · exact lower42_115 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h121 : j ≤ 121
  · exact lower42_120 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h125 : j ≤ 125
  · exact lower42_122 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower42_126 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h141 : j ≤ 141
  · exact lower42_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h151 : j ≤ 151
  · exact lower42_142 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h164 : j ≤ 164
  · exact lower42_152 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h179 : j ≤ 179
  · exact lower42_165 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower42_180 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid13_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_44


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_44
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_44


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_44
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower60_44


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower60_44
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower45_44 : Quote := ⟨45,44,40,899278773593340672,340908833804017994,735,343,78,70985569093854257152⟩
theorem lower45_44_ok : Good lower45_44 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower45_44) (h:=690) (by decide +kernel) Acc.Rows40Orders.lower45_44.trialOK_here Acc.Rows40Orders.lower45_44.pricing⟩

def lower48_44 : Quote := ⟨48,44,40,830103483316929792,277976496167577229,722,336,76,59589334349127401472⟩
theorem lower48_44_ok : Good lower48_44 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_44) (h:=680) (by decide +kernel) Acc.Rows40Orders.lower48_44.trialOK_here Acc.Rows40Orders.lower48_44.pricing⟩

def lower60_44 : Quote := ⟨60,44,33,876220343501203712,168446945104425232,654,346,64,76514219867785101312⟩
theorem lower60_44_ok : Good lower60_44 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower60_44) (h:=620) (by decide +kernel) Acc.Rows40Orders.lower60_44.trialOK_here Acc.Rows40Orders.lower60_44.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper42 -/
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
private def bid42A_lower45_44 : Gain.Quote := {lower45_44 with k := 42}
private theorem bid42A_lower45_44_ok : Gain.Good bid42A_lower45_44 :=
  limit_quote lower45_44_ok (k:=42) (by decide)
private theorem band42A_29 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22525 29475 725 1125 2263 := by rwk
private theorem band42A_46 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22525 29475 1150 1475 1925 := by rwk
private theorem band42A_60 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22675 29475 1500 1725 1693 := by rwk
private theorem band42A_70 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22825 29475 1750 1900 1551 := by rwk
private theorem band42A_77 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 22950 29475 1925 2000 1461 := by rwk
private theorem band42A_81 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 23000 29475 2025 2050 1414 := by rwk
private theorem band42A_83 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 23050 29475 2075 2100 1391 := by rwk
private theorem band42A_85 :
    Gain.Rows40Harm.HarmBand bid42A_lower45_44 42 23075 29475 2125 2125 1368 := by rwk
private def bid42A_lower46_42 : Gain.Quote := {lower46_42 with k := 42}
private theorem bid42A_lower46_42_ok : Gain.Good bid42A_lower46_42 :=
  limit_quote lower46_42_ok (k:=42) (by decide)
private theorem band42A_86 :
    Gain.Rows40Harm.HarmBand bid42A_lower46_42 42 23100 29475 2150 2300 1357 := by rwk
private def bid42A_lower48_44 : Gain.Quote := {lower48_44 with k := 42}
private theorem bid42A_lower48_44_ok : Gain.Good bid42A_lower48_44 :=
  limit_quote lower48_44_ok (k:=42) (by decide)
private theorem band42A_93 :
    Gain.Rows40Harm.HarmBand bid42A_lower48_44 42 23225 29475 2325 2450 1300 := by rwk
private def bid42A_994 : Gain.Quote := {high994 with k := 42}
private theorem bid42A_994_ok : Gain.Good bid42A_994 :=
  limit_quote high994_ok (k:=42) (by decide)
private theorem band42A_99 :
    Gain.Rows40Harm.HarmBand bid42A_994 42 23325 29475 2475 2850 1300 := by rwk
private def bid42A_550 : Gain.Quote := {high550 with k := 42}
private theorem bid42A_550_ok : Gain.Good bid42A_550 :=
  limit_quote high550_ok (k:=42) (by decide)
private theorem band42A_115 :
    Gain.Rows40Harm.HarmBand bid42A_550 42 23625 29475 2875 3025 1300 := by rwk
private def bid42A_lower60_44 : Gain.Quote := {lower60_44 with k := 42}
private theorem bid42A_lower60_44_ok : Gain.Good bid42A_lower60_44 :=
  limit_quote lower60_44_ok (k:=42) (by decide)
private theorem band42A_122 :
    Gain.Rows60Rapid.Band bid42A_lower60_44 42 23775 29475 3050 3200 1429 := by rwk
private theorem band42A_129 :
    Gain.Rows60Rapid.Band bid42A_lower60_44 42 23900 29475 3225 3300 1374 := by rwk
private def bid42A_640 : Gain.Quote := {high640 with k := 42}
private theorem bid42A_640_ok : Gain.Good bid42A_640 :=
  limit_quote high640_ok (k:=42) (by decide)
private theorem band42A_133 :
    Gain.Rows60Rapid.Band bid42A_640 42 24000 29475 3325 3475 1345 := by rwk
private theorem band42A_140 :
    Gain.Rows60Rapid.Band bid42A_640 42 24150 29475 3500 3600 1296 := by rwk
private def bid42A_lower70_44 : Gain.Quote := {lower70_44 with k := 42}
private theorem bid42A_lower70_44_ok : Gain.Good bid42A_lower70_44 :=
  limit_quote lower70_44_ok (k:=42) (by decide)
private theorem band42A_145 :
    Gain.Rows60Rapid.Band bid42A_lower70_44 42 24250 29475 3625 3925 1263 := by rwk

theorem range42A (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 42 ≤ k) (hK : k ≤ 42) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 29 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 157 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h45 : i-j ≤ 45
  · have hj' := cornerSplitJ (d:=29) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h59 : i-j ≤ 59
  · have hj' := cornerSplitJ (d:=46) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := cornerSplitJ (d:=60) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h76 : i-j ≤ 76
  · have hj' := cornerSplitJ (d:=70) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := cornerSplitJ (d:=77) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h82 : i-j ≤ 82
  · have hj' := cornerSplitJ (d:=81) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h84 : i-j ≤ 84
  · have hj' := cornerSplitJ (d:=83) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h85 : i-j ≤ 85
  · have hj' := cornerSplitJ (d:=85) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower45_44_ok band42A_85 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=86) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower46_42_ok band42A_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h98 : i-j ≤ 98
  · have hj' := cornerSplitJ (d:=93) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_lower48_44_ok band42A_93 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h114 : i-j ≤ 114
  · have hj' := cornerSplitJ (d:=99) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_994_ok band42A_99 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h121 : i-j ≤ 121
  · have hj' := cornerSplitJ (d:=115) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42A_550_ok band42A_115 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h128 : i-j ≤ 128
  · have hj' := cornerSplitJ (d:=122) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42A_lower60_44_ok band42A_122 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h132 : i-j ≤ 132
  · have hj' := cornerSplitJ (d:=129) (t:=156) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42A_lower60_44_ok band42A_129 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h139 : i-j ≤ 139
  · have hj' := cornerSplitJ (d:=133) (t:=160) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42A_640_ok band42A_133 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h144 : i-j ≤ 144
  · have hj' := cornerSplitJ (d:=140) (t:=166) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42A_640_ok band42A_140 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=145) (t:=170) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid42A_lower70_44_ok band42A_145 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid42B_lower45_44 : Gain.Quote := {lower45_44 with k := 44}
private theorem bid42B_lower45_44_ok : Gain.Good bid42B_lower45_44 :=
  limit_quote lower45_44_ok (k:=44) (by decide)
private theorem band42B_29 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 22525 29475 725 1125 2358 := by rwk
private theorem band42B_46 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 22550 29475 1150 1475 2017 := by rwk
private theorem band42B_60 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 22725 29475 1500 1775 1781 := by rwk
private theorem band42B_72 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 22900 29475 1800 1950 1609 := by rwk
private theorem band42B_79 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 23025 29475 1975 2075 1519 := by rwk
private theorem band42B_84 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 23100 29475 2100 2125 1460 := by rwk
private theorem band42B_86 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 23125 29475 2150 2150 1437 := by rwk
private theorem band42B_87 :
    Gain.Rows40Harm.HarmBand bid42B_lower45_44 43 23150 29475 2175 2175 1426 := by rwk
private def bid42B_lower47_50 : Gain.Quote := {lower47_50 with k := 44}
private theorem bid42B_lower47_50_ok : Gain.Good bid42B_lower47_50 :=
  limit_quote lower47_50_ok (k:=44) (by decide)
private theorem band42B_88 :
    Gain.Rows40Harm.HarmBand bid42B_lower47_50 43 23175 29475 2200 2225 1415 := by rwk
private def bid42B_lower48_44 : Gain.Quote := {lower48_44 with k := 44}
private theorem bid42B_lower48_44_ok : Gain.Good bid42B_lower48_44 :=
  limit_quote lower48_44_ok (k:=44) (by decide)
private theorem band42B_90 :
    Gain.Rows40Harm.HarmBand bid42B_lower48_44 43 23200 29475 2250 2450 1400 := by rwk
private def bid42B_983 : Gain.Quote := {high983 with k := 44}
private theorem bid42B_983_ok : Gain.Good bid42B_983 :=
  limit_quote high983_ok (k:=44) (by decide)
private theorem band42B_99 :
    Gain.Rows40Harm.HarmBand bid42B_983 43 23350 29475 2475 2650 1400 := by rwk
private def bid42B_548 : Gain.Quote := {high548 with k := 44}
private theorem bid42B_548_ok : Gain.Good bid42B_548 :=
  limit_quote high548_ok (k:=44) (by decide)
private theorem band42B_107 :
    Gain.Rows40Harm.HarmBand bid42B_548 43 23500 29475 2675 2950 1400 := by rwk
private def bid42B_550 : Gain.Quote := {high550 with k := 44}
private theorem bid42B_550_ok : Gain.Good bid42B_550 :=
  limit_quote high550_ok (k:=44) (by decide)
private theorem band42B_119 :
    Gain.Rows40Harm.HarmBand bid42B_550 43 23750 29475 2975 3000 1400 := by rwk
private def bid42B_lower60_44 : Gain.Quote := {lower60_44 with k := 44}
private theorem bid42B_lower60_44_ok : Gain.Good bid42B_lower60_44 :=
  limit_quote lower60_44_ok (k:=44) (by decide)
private theorem band42B_121 :
    Gain.Rows60Rapid.Band bid42B_lower60_44 43 23775 29475 3025 3250 1492 := by rwk
private def bid42B_640 : Gain.Quote := {high640 with k := 44}
private theorem bid42B_640_ok : Gain.Good bid42B_640 :=
  limit_quote high640_ok (k:=44) (by decide)
private theorem band42B_131 :
    Gain.Rows60Rapid.Band bid42B_640 43 23975 29475 3275 3500 1413 := by rwk
private theorem band42B_141 :
    Gain.Rows60Rapid.Band bid42B_640 43 24200 29475 3525 3700 1341 := by rwk
private def bid42B_lower70_44 : Gain.Quote := {lower70_44 with k := 44}
private theorem bid42B_lower70_44_ok : Gain.Good bid42B_lower70_44 :=
  limit_quote lower70_44_ok (k:=44) (by decide)
private theorem band42B_149 :
    Gain.Rows60Rapid.Band bid42B_lower70_44 43 24350 29475 3725 3900 1288 := by rwk

theorem range42B (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 43 ≤ k) (hK : k ≤ 44) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 29 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 156 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h45 : i-j ≤ 45
  · have hj' := cornerSplitJ (d:=29) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h59 : i-j ≤ 59
  · have hj' := cornerSplitJ (d:=46) (t:=102) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h71 : i-j ≤ 71
  · have hj' := cornerSplitJ (d:=60) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h78 : i-j ≤ 78
  · have hj' := cornerSplitJ (d:=72) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_72 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := cornerSplitJ (d:=79) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h85 : i-j ≤ 85
  · have hj' := cornerSplitJ (d:=84) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h86 : i-j ≤ 86
  · have hj' := cornerSplitJ (d:=86) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h87 : i-j ≤ 87
  · have hj' := cornerSplitJ (d:=87) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower45_44_ok band42B_87 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h89 : i-j ≤ 89
  · have hj' := cornerSplitJ (d:=88) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower47_50_ok band42B_88 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h98 : i-j ≤ 98
  · have hj' := cornerSplitJ (d:=90) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_lower48_44_ok band42B_90 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h106 : i-j ≤ 106
  · have hj' := cornerSplitJ (d:=99) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_983_ok band42B_99 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h118 : i-j ≤ 118
  · have hj' := cornerSplitJ (d:=107) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_548_ok band42B_107 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=119) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid42B_550_ok band42B_119 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h130 : i-j ≤ 130
  · have hj' := cornerSplitJ (d:=121) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42B_lower60_44_ok band42B_121 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h140 : i-j ≤ 140
  · have hj' := cornerSplitJ (d:=131) (t:=159) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42B_640_ok band42B_131 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h148 : i-j ≤ 148
  · have hj' := cornerSplitJ (d:=141) (t:=168) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid42B_640_ok band42B_141 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=149) (t:=174) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid42B_lower70_44_ok band42B_149 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below42 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 42 := by
  by_contra! hk
  have hu := below45 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread42 hp hr hs hS hk hu hn
  rcases lt_or_ge k 43 with hx|hx
  · exact range42A hp hs hS hj hJ hg hk (by omega) hd hc hn
  exact range42B hp hs hS hj hJ hg hx (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual42 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.42 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 41 := by
      exact_mod_cast Nat.le_of_lt_succ (below42 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
