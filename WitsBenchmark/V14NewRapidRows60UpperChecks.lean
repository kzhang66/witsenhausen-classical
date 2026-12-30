/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.RWGain
public import WitsBenchmark.V14NewRapidRows60UpperQuotes
public import WitsBenchmark.V14NewRapidRows60Quoted
public import WitsBenchmark.V14CP51Cap
public import WitsBenchmark.V14NewRapidRows40Gap

public import WitsBenchmark.BP_V14CP94Depot033_M



public import WitsBenchmark.V14NewRapidRows60Core

/- Source module: V14NewRapidRows40Bid1 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
set_option maxHeartbeats 380000000
set_option maxRecDepth 74000
set_option Elab.async false

def lower40_104 : Quote := ⟨40,104,40,1383505805528216832,1005167020930173986,830,364,96,119998183381895413760⟩
theorem lower40_104_ok : Good lower40_104 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper87 -/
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

theorem cornerJ {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 131 ≤ j) (hc : t ≤ 131 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid87_lower40_104 : Gain.Quote := {lower40_104 with k := 93}
private theorem bid87_lower40_104_ok : Gain.Good bid87_lower40_104 :=
  limit_quote lower40_104_ok (k:=93) (by decide)
private theorem band87_1 :
    Gain.Rows60Rapid.Band bid87_lower40_104 87 24025 29475 25 450 4823 := by rwk
private theorem band87_19 :
    Gain.Rows60Rapid.Band bid87_lower40_104 87 24050 29475 475 875 4396 := by rwk
private theorem band87_36 :
    Gain.Rows60Rapid.Band bid87_lower40_104 87 24125 29475 900 1250 4031 := by rwk
private def bid87_452 : Gain.Quote := {high452 with k := 93}
private theorem bid87_452_ok : Gain.Good bid87_452 :=
  limit_quote high452_ok (k:=93) (by decide)
private theorem band87_51 :
    Gain.Rows60Rapid.Band bid87_452 87 24225 29475 1275 2050 3738 := by rwk

theorem range87 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 87 ≤ k) (hK : k ≤ 93) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 82 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h18 : i-j ≤ 18
  · have hj' := cornerJ (d:=1) (t:=161) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid87_lower40_104_ok band87_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h35 : i-j ≤ 35
  · have hj' := cornerJ (d:=19) (t:=162) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid87_lower40_104_ok band87_19 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h50 : i-j ≤ 50
  · have hj' := cornerJ (d:=36) (t:=165) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid87_lower40_104_ok band87_36 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=51) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid87_452_ok band87_51 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid94_lower40_104 : Gain.Quote := {lower40_104 with k := 104}
private theorem bid94_lower40_104_ok : Gain.Good bid94_lower40_104 :=
  limit_quote lower40_104_ok (k:=104) (by decide)
private theorem band94_1 :
    Gain.Rows60Rapid.Band bid94_lower40_104 94 24225 29475 25 850 5099 := by rwk
private theorem band94_35 :
    Gain.Rows60Rapid.Band bid94_lower40_104 94 24325 29475 875 1575 4323 := by rwk

theorem range94 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 94 ≤ k) (hK : k ≤ 104) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 63 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h34 : i-j ≤ 34
  · have hj' := cornerJ (d:=1) (t:=169) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid94_lower40_104_ok band94_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=35) (t:=173) hk (by omega) hj (by decide) hd.le hn
  have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid94_lower40_104_ok band94_35 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below87 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 87 := by
  by_contra! hk
  obtain ⟨hj,hg⟩ := high_span hp hr hs hS (by omega) hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  by_cases h94 : 94 ≤ k
  · exact range94 hp hs hS hj hJ hg h94 (by omega) hd hc hn
  exact range87 hp hs hS hj hJ hg hk (by omega) hd hc hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid2_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_86


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_86
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_74


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_74
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower40_86 : Quote := ⟨40,86,40,1268213655067532032,865078602081156130,810,364,92,119998183381895413760⟩
theorem lower40_86_ok : Good lower40_86 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower40_86) (h:=760) (by decide +kernel) Acc.Rows40Orders.lower40_86.trialOK_here Acc.Rows40Orders.lower40_86.pricing⟩

def lower40_74 : Quote := ⟨40,74,40,1199038364791121152,765131555047938754,795,364,89,119998183381895413760⟩
theorem lower40_74_ok : Good lower40_74 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower40_74) (h:=745) (by decide +kernel) Acc.Rows40Orders.lower40_74.trialOK_here Acc.Rows40Orders.lower40_74.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper69 -/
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
private def bid69_lower40_74 : Gain.Quote := {lower40_74 with k := 74}
private theorem bid69_lower40_74_ok : Gain.Good bid69_lower40_74 :=
  limit_quote lower40_74_ok (k:=74) (by decide)
private theorem band69_1 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23425 29475 25 275 4306 := by rwk
private theorem band69_12 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23425 29475 300 525 4041 := by rwk
private theorem band69_22 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23450 29475 550 750 3815 := by rwk
private theorem band69_31 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23500 29475 775 950 3624 := by rwk
private theorem band69_39 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23550 29475 975 1125 3464 := by rwk
private theorem band69_46 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23600 29475 1150 1250 3331 := by rwk
private theorem band69_51 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23650 29475 1275 1350 3239 := by rwk
private theorem band69_55 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23675 29475 1375 1425 3169 := by rwk
private theorem band69_58 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23700 29475 1450 1475 3117 := by rwk
private theorem band69_60 :
    Gain.Rows60Rapid.Band bid69_lower40_74 69 23725 29475 1500 1525 3083 := by rwk
private def bid69_451 : Gain.Quote := {high451 with k := 74}
private theorem bid69_451_ok : Gain.Good bid69_451 :=
  limit_quote high451_ok (k:=74) (by decide)
private theorem band69_62 :
    Gain.Rows60Rapid.Band bid69_451 69 23750 29475 1550 2300 3050 := by rwk
private def bid69_51 : Gain.Quote := {high51 with k := 74}
private theorem bid69_51_ok : Gain.Good bid69_51 :=
  limit_quote high51_ok (k:=74) (by decide)
private theorem band69_93 :
    Gain.Rows60Rapid.Band bid69_51 69 24125 29475 2325 2950 2590 := by rwk

theorem range69 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 69 ≤ k) (hK : k ≤ 74) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 118 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h11 : i-j ≤ 11
  · have hj' := cornerJ (d:=1) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h21 : i-j ≤ 21
  · have hj' := cornerJ (d:=12) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_12 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h30 : i-j ≤ 30
  · have hj' := cornerJ (d:=22) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_22 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h38 : i-j ≤ 38
  · have hj' := cornerJ (d:=31) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_31 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h45 : i-j ≤ 45
  · have hj' := cornerJ (d:=39) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_39 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h50 : i-j ≤ 50
  · have hj' := cornerJ (d:=46) (t:=144) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h54 : i-j ≤ 54
  · have hj' := cornerJ (d:=51) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_51 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h57 : i-j ≤ 57
  · have hj' := cornerJ (d:=55) (t:=147) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hj' := cornerJ (d:=58) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h61 : i-j ≤ 61
  · have hj' := cornerJ (d:=60) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_lower40_74_ok band69_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerJ (d:=62) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid69_451_ok band69_62 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=93) (t:=165) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid69_51_ok band69_93 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid75_lower40_86 : Gain.Quote := {lower40_86 with k := 79}
private theorem bid75_lower40_86_ok : Gain.Good bid75_lower40_86 :=
  limit_quote lower40_86_ok (k:=79) (by decide)
private theorem band75_1 :
    Gain.Rows60Rapid.Band bid75_lower40_86 75 23625 29475 25 300 4448 := by rwk
private theorem band75_13 :
    Gain.Rows60Rapid.Band bid75_lower40_86 75 23650 29475 325 600 4159 := by rwk
private theorem band75_25 :
    Gain.Rows60Rapid.Band bid75_lower40_86 75 23675 29475 625 850 3891 := by rwk
private theorem band75_35 :
    Gain.Rows60Rapid.Band bid75_lower40_86 75 23725 29475 875 1075 3682 := by rwk
private theorem band75_44 :
    Gain.Rows60Rapid.Band bid75_lower40_86 75 23800 29475 1100 1250 3506 := by rwk
private theorem band75_51 :
    Gain.Rows60Rapid.Band bid75_lower40_86 75 23850 29475 1275 1400 3376 := by rwk
private def bid75_451 : Gain.Quote := {high451 with k := 79}
private theorem bid75_451_ok : Gain.Good bid75_451 :=
  limit_quote high451_ok (k:=79) (by decide)
private theorem band75_57 :
    Gain.Rows60Rapid.Band bid75_451 75 23900 29475 1425 2675 3269 := by rwk

theorem range75 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 75 ≤ k) (hK : k ≤ 79) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 107 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h12 : i-j ≤ 12
  · have hj' := cornerJ (d:=1) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid75_lower40_86_ok band75_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h24 : i-j ≤ 24
  · have hj' := cornerJ (d:=13) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid75_lower40_86_ok band75_13 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h34 : i-j ≤ 34
  · have hj' := cornerJ (d:=25) (t:=147) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid75_lower40_86_ok band75_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h43 : i-j ≤ 43
  · have hj' := cornerJ (d:=35) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid75_lower40_86_ok band75_35 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h50 : i-j ≤ 50
  · have hj' := cornerJ (d:=44) (t:=152) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid75_lower40_86_ok band75_44 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h56 : i-j ≤ 56
  · have hj' := cornerJ (d:=51) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid75_lower40_86_ok band75_51 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=57) (t:=156) hk (by omega) hj (by decide) hd.le hn
  have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid75_451_ok band75_57 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid80_lower40_86 : Gain.Quote := {lower40_86 with k := 86}
private theorem bid80_lower40_86_ok : Gain.Good bid80_lower40_86 :=
  limit_quote lower40_86_ok (k:=86) (by decide)
private theorem band80_1 :
    Gain.Rows60Rapid.Band bid80_lower40_86 80 23800 29475 25 600 4639 := by rwk
private theorem band80_25 :
    Gain.Rows60Rapid.Band bid80_lower40_86 80 23850 29475 625 1150 4081 := by rwk
private theorem band80_47 :
    Gain.Rows60Rapid.Band bid80_lower40_86 80 23975 29475 1175 1625 3635 := by rwk
private def bid80_452 : Gain.Quote := {high452 with k := 86}
private theorem bid80_452_ok : Gain.Good bid80_452 :=
  limit_quote high452_ok (k:=86) (by decide)
private theorem band80_66 :
    Gain.Rows60Rapid.Band bid80_452 80 24150 29475 1650 2450 3297 := by rwk

theorem range80 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 80 ≤ k) (hK : k ≤ 86) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 98 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h24 : i-j ≤ 24
  · have hj' := cornerJ (d:=1) (t:=152) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid80_lower40_86_ok band80_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h46 : i-j ≤ 46
  · have hj' := cornerJ (d:=25) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid80_lower40_86_ok band80_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h65 : i-j ≤ 65
  · have hj' := cornerJ (d:=47) (t:=159) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid80_lower40_86_ok band80_47 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=66) (t:=166) hk (by omega) hj (by decide) hd.le hn
  have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid80_452_ok band80_66 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below69 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 69 := by
  by_contra! hk
  obtain ⟨hj,hg⟩ := high_span hp hr hs hS (by omega) hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  have hu := below87 hp hr hs hS hn
  by_cases h80 : 80 ≤ k
  · exact range80 hp hs hS hj hJ hg h80 (by omega) hd hc hn
  by_cases h75 : 75 ≤ k
  · exact range75 hp hs hS hj hJ hg h75 (by omega) hd hc hn
  exact range69 hp hs hS hj hJ hg hk (by omega) hd hc hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows60UpperChecks -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60.UpperChecks
set_option maxHeartbeats 50000000
set_option maxRecDepth 54000
set_option Elab.async false
def high451 : Quote := ⟨45,79,40,1106804644422573056,553129554015075656,776,355,86,95820495652119838720⟩
def high452 : Quote := ⟨45,104,40,1222096794883257856,707864850087248839,798,362,90,114145802919501070336⟩
def high51 : Quote := ⟨50,79,40,1014570924054025344,389379605314763553,756,348,82,80437187808765722624⟩
theorem band65_10 :
    Band high451 65 28275 33425 250 1250 4230 := by decide +kernel
theorem band65_51 :
    Band high451 65 28275 33425 1275 1950 3376 := by decide +kernel
theorem band65_79 :
    Band high51 65 28275 33425 1975 2750 2914 := by decide +kernel
theorem band65_111 :
    Band high51 65 28275 33425 2775 3100 2489 := by decide +kernel
theorem band80_10 :
    Band high452 80 28275 33425 250 1475 4880 := by decide +kernel
theorem band80_60 :
    Band high452 80 28275 33425 1500 2100 3839 := by decide +kernel
theorem band80_85 :
    Band high452 80 28275 33425 2125 2450 3422 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60.UpperChecks
end
