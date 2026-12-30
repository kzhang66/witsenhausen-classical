/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWCP58Wide6



public import WitsBenchmark.V14CP58Zero
public import WitsBenchmark.V14CP54Final
public import WitsBenchmark.V14CP55GapReal




public import WitsBenchmark.V14CP61Credit
public import WitsBenchmark.V14CP61Drop
public import WitsBenchmark.V14CP60Rect
public import WitsBenchmark.BWCP58North
public import WitsBenchmark.V14NewRapidRows40Upper27
public import WitsBenchmark.V14CP59Dense
public import WitsBenchmark.BWCP60Windows
public import WitsBenchmark.BWCP61Chain

public import WitsBenchmark.V14CP62Bound
public import WitsBenchmark.V14CP63Moment_M

/- Source module: BWCP58Wide5 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain Gain.Rows60Rapid.FirstGrid
set_option maxHeartbeats 85000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {i k : ℕ} {y w : ℝ}
variable {s b : ℕ}

private theorem split6 (hs : s ≤ 6) (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101)
    (h60 : Clear s b 101 161 170 35)
    (h70 : Clear s b 101 171 177 31)
    (h77 : Clear s b 101 178 181 29)
    (hn : Necessary p false s i 101 k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y w) : False := by
  unfold spanGap at hg
  have hu := dual_bound hs (le_refl 101) (by omega) hn
  rw [show topRisk 6 + (101+1)*(101+1) = 17204 by decide] at hu
  by_cases h : i ≤ 170
  · have hm := Nat.mul_le_mul (show 60 ≤ i-101 by omega) (show 60 ≤ i-101 by omega)
    exact h60 hp (by omega) h (by omega) hn
  by_cases h : i ≤ 177
  · have hm := Nat.mul_le_mul (show 70 ≤ i-101 by omega) (show 70 ≤ i-101 by omega)
    exact h70 hp (by omega) h (by omega) hn
  by_cases h : i ≤ 181
  · have hm := Nat.mul_le_mul (show 77 ≤ i-101 by omega) (show 77 ≤ i-101 by omega)
    exact h77 hp (by omega) h (by omega) hn
  have hm := Nat.mul_le_mul (show 81 ≤ i-101 by omega) (show 81 ≤ i-101 by omega)
  omega

private def H5D60 : Early.Band := ⟨60,35,4243,3771,22025649⟩
private theorem raisedH5D60 : Early.Rows40Advanced.Raised H5D60 := BW.Fee.raised_of (by decide +kernel)

private def H5D70 : Early.Band := ⟨70,31,5122,3124,0⟩
private theorem raisedH5D70 : Early.Rows40Advanced.Raised H5D70 := BW.Fee.raised_of (by decide +kernel)

private def H5D77 : Early.Band := ⟨77,29,5331,3002,0⟩
private theorem raisedH5D77 : Early.Rows40Advanced.Raised H5D77 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS5B5 : Room 5 5 101 146 316 9474 14291 := BW.Fee.room_of (by decide +kernel)

private theorem clearS5B5L60 : Clear 5 5 101 161 170 35 := by
  apply band (H:=H5D60) (by decide) (by decide) raisedH5D60 (by decide) (by decide) roomS5B5
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1325,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1300,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5112,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5093,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B5L70 : Clear 5 5 101 171 177 31 := by
  apply band (H:=H5D70) (by decide) (by decide) raisedH5D70 (by decide) (by decide) roomS5B5
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1050,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1009,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,990,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,970,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B5L77 : Clear 5 5 101 178 181 29 := by
  apply band (H:=H5D77) (by decide) (by decide) raisedH5D77 (by decide) (by decide) roomS5B5
  intro i hl hu
  interval_cases i
  · exact ⟨4946,952,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,933,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,915,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4893,897,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS5B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 5 i 101 k ((width 5:ℝ)/40) (span 5 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  split6 (by decide) hp hk hg clearS5B5L60 clearS5B5L70 clearS5B5L77

private theorem roomS5B7 : Room 5 7 101 158 328 13867 14364 := BW.Fee.room_of (by decide +kernel)

private theorem clearS5B7L60 : Clear 5 7 101 161 170 35 := by
  apply band (H:=H5D60) (by decide) (by decide) raisedH5D60 (by decide) (by decide) roomS5B7
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1325,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1300,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5112,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5093,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B7L70 : Clear 5 7 101 171 177 31 := by
  apply band (H:=H5D70) (by decide) (by decide) raisedH5D70 (by decide) (by decide) roomS5B7
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1050,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1009,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,990,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,970,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B7L77 : Clear 5 7 101 178 181 29 := by
  apply band (H:=H5D77) (by decide) (by decide) raisedH5D77 (by decide) (by decide) roomS5B7
  intro i hl hu
  interval_cases i
  · exact ⟨4946,952,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,933,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,915,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4893,897,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS5B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 5 i 101 k ((width 7:ℝ)/40) (span 5 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  split6 (by decide) hp hk hg clearS5B7L60 clearS5B7L70 clearS5B7L77

private theorem roomS5B10 : Room 5 10 101 168 338 20894 14539 := BW.Fee.room_of (by decide +kernel)

private theorem clearS5B10L60 : Clear 5 10 101 161 170 35 := by
  apply band (H:=H5D60) (by decide) (by decide) raisedH5D60 (by decide) (by decide) roomS5B10
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1325,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1300,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5112,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5093,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B10L70 : Clear 5 10 101 171 177 31 := by
  apply band (H:=H5D70) (by decide) (by decide) raisedH5D70 (by decide) (by decide) roomS5B10
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1050,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1009,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,990,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,970,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS5B10L77 : Clear 5 10 101 178 181 29 := by
  apply band (H:=H5D77) (by decide) (by decide) raisedH5D77 (by decide) (by decide) roomS5B10
  intro i hl hu
  interval_cases i
  · exact ⟨4946,952,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,933,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,915,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4893,897,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS5B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 5 i 101 k ((width 10:ℝ)/40) (span 5 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  split6 (by decide) hp hk hg clearS5B10L60 clearS5B10L70 clearS5B10L77
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
end
end

/- Source module: BWCP58Wide1 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain Gain.Rows60Rapid.FirstGrid
set_option maxHeartbeats 85000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {i k : ℕ} {y w : ℝ}
variable {s b : ℕ}

private theorem split1 (hs : s ≤ 1) (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101)
    (h60 : Clear s b 101 161 170 34)
    (h70 : Clear s b 101 171 177 30)
    (h77 : Clear s b 101 178 178 28)
    (hn : Necessary p false s i 101 k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y w) : False := by
  unfold spanGap at hg
  have hu := dual_bound hs (le_refl 101) (by omega) hn
  rw [show topRisk 1 + (101+1)*(101+1) = 16804 by decide] at hu
  by_cases h : i ≤ 170
  · have hm := Nat.mul_le_mul (show 60 ≤ i-101 by omega) (show 60 ≤ i-101 by omega)
    exact h60 hp (by omega) h (by omega) hn
  by_cases h : i ≤ 177
  · have hm := Nat.mul_le_mul (show 70 ≤ i-101 by omega) (show 70 ≤ i-101 by omega)
    exact h70 hp (by omega) h (by omega) hn
  by_cases h : i ≤ 178
  · have hm := Nat.mul_le_mul (show 77 ≤ i-101 by omega) (show 77 ≤ i-101 by omega)
    exact h77 hp (by omega) h (by omega) hn
  have hm := Nat.mul_le_mul (show 78 ≤ i-101 by omega) (show 78 ≤ i-101 by omega)
  omega

private def H1D60 : Early.Band := ⟨60,34,4442,3602,19515213⟩
private theorem raisedH1D60 : Early.Rows40Advanced.Raised H1D60 := BW.Fee.raised_of (by decide +kernel)

private def H1D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH1D70 : Early.Rows40Advanced.Raised H1D70 := BW.Fee.raised_of (by decide +kernel)

private def H1D77 : Early.Band := ⟨77,28,5343,2995,0⟩
private theorem raisedH1D77 : Early.Rows40Advanced.Raised H1D77 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS1B5 : Room 1 5 101 90 360 7937 14034 := BW.Fee.room_of (by decide +kernel)

private theorem clearS1B5L60 : Clear 1 5 101 161 170 34 := by
  apply band (H:=H1D60) (by decide) (by decide) raisedH1D60 (by decide) (by decide) roomS1B5
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1541,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1513,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1485,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1458,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1431,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1405,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1379,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5960,1354,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5937,1329,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5915,1304,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B5L70 : Clear 1 5 101 171 177 30 := by
  apply band (H:=H1D70) (by decide) (by decide) raisedH1D70 (by decide) (by decide) roomS1B5
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1280,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1256,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1233,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1210,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1188,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1166,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1144,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B5L77 : Clear 1 5 101 178 178 28 := by
  apply band (H:=H1D77) (by decide) (by decide) raisedH1D77 (by decide) (by decide) roomS1B5
  intro i hl hu
  interval_cases i
  · exact ⟨5737,1123,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS1B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 1 i 101 k ((width 5:ℝ)/40) (span 1 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  split1 (by decide) hp hk hg clearS1B5L60 clearS1B5L70 clearS1B5L77

private theorem roomS1B7 : Room 1 7 101 152 322 11339 14050 := BW.Fee.room_of (by decide +kernel)

private theorem clearS1B7L60 : Clear 1 7 101 161 170 34 := by
  apply band (H:=H1D60) (by decide) (by decide) raisedH1D60 (by decide) (by decide) roomS1B7
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1541,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1513,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1485,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1458,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1431,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1405,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1379,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5960,1354,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5937,1329,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5915,1304,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B7L70 : Clear 1 7 101 171 177 30 := by
  apply band (H:=H1D70) (by decide) (by decide) raisedH1D70 (by decide) (by decide) roomS1B7
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1280,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1256,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1233,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1210,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1188,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1166,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1144,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B7L77 : Clear 1 7 101 178 178 28 := by
  apply band (H:=H1D77) (by decide) (by decide) raisedH1D77 (by decide) (by decide) roomS1B7
  intro i hl hu
  interval_cases i
  · exact ⟨5737,1123,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS1B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 1 i 101 k ((width 7:ℝ)/40) (span 1 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  split1 (by decide) hp hk hg clearS1B7L60 clearS1B7L70 clearS1B7L77

private theorem roomS1B10 : Room 1 10 101 162 332 16593 14103 := BW.Fee.room_of (by decide +kernel)

private theorem clearS1B10L60 : Clear 1 10 101 161 170 34 := by
  apply band (H:=H1D60) (by decide) (by decide) raisedH1D60 (by decide) (by decide) roomS1B10
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1541,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1513,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1485,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1458,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1431,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1405,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1379,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5960,1354,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5937,1329,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5915,1304,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B10L70 : Clear 1 10 101 171 177 30 := by
  apply band (H:=H1D70) (by decide) (by decide) raisedH1D70 (by decide) (by decide) roomS1B10
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1280,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1256,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1233,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1210,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1188,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1166,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1144,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS1B10L77 : Clear 1 10 101 178 178 28 := by
  apply band (H:=H1D77) (by decide) (by decide) raisedH1D77 (by decide) (by decide) roomS1B10
  intro i hl hu
  interval_cases i
  · exact ⟨5737,1123,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS1B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 1 i 101 k ((width 10:ℝ)/40) (span 1 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  split1 (by decide) hp hk hg clearS1B10L60 clearS1B10L70 clearS1B10L77
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
end
end

/- Source module: V14CP58ZeroReal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 62000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

open Primal

variable {r a q u : ℝ} {T : ℝ → ℝ}
theorem no_zero (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo 0) (centerHi 0))
    (hb : Bands a (a-r) (centerHi 0) m L β ξ c) (hr : RowCode 0 m L β ξ c)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hq : 1.2 < q) (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i 101 k q (u-(a+q)) (R (p.fit T) u)) (hK : 27 ≤ k)
    (hn : Necessary p false 0 i 101 k m L β ξ c y w) : False := by
  have hg := span700 hp hr (by decide) hK hn
  cases hr with
  | short _ =>
    have hb' : Bands a (a-r) (centerHi 0) ((width 5:ℝ)/40) (span 0 5)
        ((5:ℝ)/40) (shift 5) (pad 5) := by
      norm_num [width,span,shift,pad] at hb ⊢
      exact hb
    have h₀ : (10.125:ℝ) ≤ a := by linarith only [hi.first]
    have hA : a < 20 := ha.2.trans_lt (by norm_num [centerHi,centerLo])
    exact no_short_zero hp hK hg (balanced_of_actual ht hp hk hi ho (by decide) ha hb' hA hm
      hq hu hc hh le_rfl h₀ (by decide : 0 < 7763) (offset_mass hp))
  | medium _ =>
    have hx : Necessary p false 0 i 101 k ((width 7:ℝ)/40) (span 0 7)
        ((7:ℝ)/40) (shift 7) (pad 7) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    exact allS0B7 hp hK hg hx
  | long _ =>
    have hx : Necessary p false 0 i 101 k ((width 10:ℝ)/40) (span 0 10)
        ((10:ℝ)/40) (shift 10) (pad 10) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    exact allS0B10 hp hK hg hx
  | middle _ _ => omega
  | late _ => omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 16000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u L : ℝ}
variable {s i j k : ℕ} {m ℓ β ξ c y w : ℝ}

theorem bottom_interval (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (hA : a < 10.25)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hQ : q < 2.55) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,_,he,hb,hr,hj,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early70 ht hp hk hi (by linarith only [hA]) ho hq hu hm hc hv
  have hJ : j = 101 := by
    have he' := hh.qCell.1
    unfold node at he'
    have h : (j:ℝ) < 102 := by linarith only [he',hQ]
    have hh' : j < 102 := by exact_mod_cast h
    omega

  have hS : (s:ℝ) < 1 := by
    have h := he.1
    unfold centerLo at h
    linarith only [h,hA]
  have hS' : s < 1 := by exact_mod_cast hS
  have hs : s=0 := by omega
  subst j
  subst s
  exact CutBills.no_zero ht hp hk hi ho he hb hr hm hq hu hc hh hK hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP58WideReal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 62000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

open Primal
theorem no_wide (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 1 ≤ s) (hS : s ≤ 6)
    (hk : 27 ≤ k) (hn : Necessary p false s i 101 k m L β ξ c y w) : False := by
  have hg := span700 hp hr (by omega) hk hn
  · cases hr with
    | short _ =>
      have hc : Necessary p false s i 101 k ((width 5:ℝ)/40) (span s 5)
          ((5:ℝ)/40) (shift 5) (pad 5) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS1B5 hp hk hg hc
      · exact allS2B5 hp hk hg hc
      · exact allS3B5 hp hk hg hc
      · exact allS4B5 hp hk hg hc
      · exact allS5B5 hp hk hg hc
      · exact allS6B5 hp hk hg hc
    | medium _ =>
      have hc : Necessary p false s i 101 k ((width 7:ℝ)/40) (span s 7)
          ((7:ℝ)/40) (shift 7) (pad 7) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS1B7 hp hk hg hc
      · exact allS2B7 hp hk hg hc
      · exact allS3B7 hp hk hg hc
      · exact allS4B7 hp hk hg hc
      · exact allS5B7 hp hk hg hc
      · exact allS6B7 hp hk hg hc
    | long _ =>
      have hc : Necessary p false s i 101 k ((width 10:ℝ)/40) (span s 10)
          ((10:ℝ)/40) (shift 10) (pad 10) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS1B10 hp hk hg hc
      · exact allS2B10 hp hk hg hc
      · exact allS3B10 hp hk hg hc
      · exact allS4B10 hp hk hg hc
      · exact allS5B10 hp hk hg hc
      · exact allS6B10 hp hk hg hc
    | middle _ _ => omega
    | late _ => omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 16000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u L : ℝ}
variable {s i j k : ℕ} {m ℓ β ξ c y w : ℝ}

theorem wider_interval (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : 10.25 < a) (hA : a < 11.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hQ : q < 2.55) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,_,he,_,hr,hj,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early78 ht hp hk hi (by linarith only [hA]) ho hq hu hm hc hv
  have hJ : j = 101 := by
    have he' := hh.qCell.1
    unfold node at he'
    have h : (j:ℝ) < 102 := by linarith only [he',hQ]
    have hh' : j < 102 := by exact_mod_cast h
    omega
  obtain ⟨hl,hu'⟩ := he
  unfold centerHi centerLo at hu'
  unfold centerLo at hl
  have hs : (0:ℝ) < s := by linarith only [ha,hu']
  have hS : (s:ℝ) < 7 := by linarith only [hl,hA]
  have hs' : 0 < s := by exact_mod_cast hs
  have hS' : s < 7 := by exact_mod_cast hS
  subst j
  exact CutBills.no_wide hp hr (by omega) (by omega) hK hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP61Force -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

theorem subset_edge (hl : K+3132 ≤ l) (hk : 468 ≤ K) :
    Ioc (edge (80+count (l-K+468))) (edge 80) ⊆ Ico (1-(l:ℝ)/1000) 0 := by
  intro y hy
  have h : 10*(80+count (l-K+468))+1000 ≤ l := by unfold count; omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  obtain ⟨h₀,h₁⟩ := hy
  unfold edge at h₀ h₁
  push_cast at h₀ h₁
  constructor <;> linarith only [h₀,h₁,h']

theorem full_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : K+3132 ≤ l) (hK : 468 ≤ K)
    (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A J m) (hz : 0 < z) (hw : β=(b:ℝ)/40)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
    (u-leftSignal T (a+q))^2 * val (tally z (h+25*b) (l-K+468)) ≤ R (p.fit T) u := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have h₀ : (K:ℝ)+3132 ≤ l := by exact_mod_cast hl
  have hn : 3600 ≤ l-K+468 := by omega
  have hg : 0 < (((l-K+468:ℕ):ℝ)-468)/1000 := by
    have h₁ : (3600:ℝ) ≤ ((l-K+468:ℕ):ℝ) := by exact_mod_cast hn
    linarith only [h₁]
  have he : (((l-K+468:ℕ):ℝ)-468)/1000 ≤ u-leftSignal T (a+q) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    linarith only [hd.1,hj]
  have hbar := (pressure_bounds (E':=∅) ht hp hk' hi ho hb.range.1 hb.weight ha hq
    (by unfold node; positivity) hM (Numeric.positive hz) hd.2 hd.1 hc.chosen (hg.trans_le he) le_rfl
    measurableSet_Ioc MeasurableSet.empty (subset_edge hl hK) (empty_subset _) (by norm_num : (0:ℝ)<1)).1
  have heq : (h:ℝ)/1000+β=((h+25*b:ℕ):ℝ)/1000 := by push_cast;linarith only [hw]
  rw [heq] at hbar
  have hh := risk_sum (D:=((h+25*b:ℕ):ℝ)/1000) (Numeric.positive hz) (by positivity)
    hg he (count (l-K+468))
  exact (mul_le_mul_of_nonneg_left (price61 hn hz) (sq_nonneg _)).trans (hh.trans hbar)

theorem reject (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hK : 468 ≤ K) (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A J m) (hz : 0 < z) (hw : β=(b:ℝ)/40)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    (hx : Test b z Q K C l h) : False := by
  have hP := full_pressure ht hp hk hi ho ha hb hq hc hx.1 hK hd hM hz hw hj
  have hg := cash_out (D:=u-(a+q)) hx hP hj (by linarith only [hd.1])
    (by linarith only [hd.1]) (by linarith only [ho.lower]) hQ
  linarith only [hg,trace_square ho hc.chosen,hC]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit
end
end

/- Source module: V14CP60Rate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A b l h z : ℕ} {a q r u m M β ξ c : ℝ}

/-- The range of integration fits inside the physical observation interval. -/
theorem inside (hl : 4025 ≤ l) :
    Ioc (edge (80+count l)) (edge 80) ⊆ Ico (1-(l:ℝ)/1000) 0 := by
  intro y hy
  have h : 10*(80+count l)+1000 ≤ l := by unfold count; omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  obtain ⟨h₀,h₁⟩ := hy
  unfold edge at h₀ h₁
  push_cast at h₀ h₁
  constructor <;> linarith only [h₀,h₁,h']

theorem fine_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4025 ≤ l) (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A 103 m) (hz : 0 < z) (hw : β=(b:ℝ)/40) :
    (((l:ℝ)-468)/1000)^2 * val (tally z (h+25*b) l) ≤ R (p.fit T) u := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have h₀ : (4025:ℝ) ≤ l := by exact_mod_cast hl
  have hg : 0 < ((l:ℝ)-468)/1000 := by linarith only [h₀]
  have hj : ((l:ℝ)-468)/1000 ≤ u-leftSignal T (a+q) := by
    have hv := hc.gap
    rw [Saving.Near.rate,if_pos (by linarith only [hq.2] : q ≤ 3)] at hv
    linarith only [hv,hq.2,hd.1]
  have hq' : node 103 ≤ q := by norm_num [node];linarith only [hq.1]
  have hbar := (pressure_bounds (E':=∅) ht hp hk' hi ho hb.range.1 hb.weight ha hq'
    (by unfold node; positivity) hM (Numeric.positive hz) hd.2 hd.1 hc.chosen hg hj
    measurableSet_Ioc MeasurableSet.empty (inside hl) (empty_subset _) (by norm_num : (0:ℝ)<1)).1
  have he : (h:ℝ)/1000+β=((h+25*b:ℕ):ℝ)/1000 := by push_cast;linarith only [hw]
  rw [he] at hbar
  exact (mul_le_mul_of_nonneg_left (price hl hz) (sq_nonneg _)).trans
    ((risk_sum (D:=((h+25*b:ℕ):ℝ)/1000) (Numeric.positive hz) (by positivity) hg le_rfl (count l)).trans hbar)

theorem fine_reject (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4025 ≤ l) (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A 103 m) (hz : 0 < z) (hw : β=(b:ℝ)/40)
    (hx : Good b z l h) : False := by
  have H := fine_pressure ht hp hk hi ho ha hb hq hc hl hd hM hz hw
  have h₀ : (4025:ℝ) ≤ l := by exact_mod_cast hl
  have h₁ := pow_le_pow_left₀ (by linarith only [h₀] : 0 ≤ ((l:ℝ)-2600)/1000)
    (by linarith only [hd.1,hq.2] : ((l:ℝ)-2600)/1000 ≤ u-(a+q)) 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hq.1]) hq.2.le 2
  linarith only [price_cast hl hx,H,h₁,h₂,hc.high,hi.risk]

theorem signal_limit (hi : IncomingData T (R (p.fit T)) r a)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) : u-a < 4.95 := by
  by_contra! h
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.35)
    (by linarith only [h,hq.2] : 2.35 ≤ u-(a+q)) 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hq.1]) hq.2.le 2
  linarith only [h₁,h₂,hc.high,hi.risk,hv]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
end
end

/- Source module: V14CP58Advance -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance255 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.55:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  have hA : a < 20 := by
    by_contra! he
    exact not_lt_of_ge hv (Rows40.actual27 ht hp hk hi ⟨he,ha⟩ ho hq hu hc)
  obtain ⟨hQ,_,_,_,hV,s,i,j,k,m,M,β,ξ,c,y,w,hs,he,hb,hr,hj,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hV⟩
  by_contra! hlt
  have hJ : j = 101 := by
    have he' := hh.qCell.1
    unfold node at he'
    have h : (j:ℝ) < 102 := by linarith only [he',hlt]
    have hh' : j < 102 := by exact_mod_cast h
    omega
  subst j
  by_cases hs0 : s=0
  · subst s
    exact CutBills.no_zero ht hp hk hi ho he hb hr hm hq hu hc hh hK hn
  by_cases hs1 : s ≤ 6
  · exact CutBills.no_wide hp hr (by omega) hs1 hK hn
  exact CutBills.north_strip hp hr (by omega) hs hK hn

theorem below255 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.55) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance255 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: BWCP59Beyond_M -/
@[expose] public section

/-! ### BWCP59Beyond -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
set_option maxHeartbeats 105000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem dense7x5 : Dense 7 102 102 5 10527 8800 34 := by score_decide [Dense]
theorem dense7x7 : Dense 7 102 102 7 15592 8800 34 := by score_decide [Dense]
theorem dense7x10 : Dense 7 102 102 10 23838 8800 34 := by score_decide [Dense]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
end

/-! ### BWCP59Near -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
set_option maxHeartbeats 105000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem dense0x5 : Dense 0 102 103 5 7715 6800 25 := by score_decide [Dense]
theorem dense0x7 : Dense 0 102 103 7 10950 6800 25 := by score_decide [Dense]
theorem dense0x10 : Dense 0 102 103 10 15903 6800 25 := by score_decide [Dense]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
end
end

/- Source module: V14CP59Physical -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s i j k : ℕ} {a q r u m M β ξ c y w : ℝ}

theorem second_strip (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo s) (centerHi s)) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hr : RowCode s m M β ξ c) (hs : s < 40) (hK : 27 ≤ k)
    (hn : Necessary p false s i j k m M β ξ c y w)
    (hm : Marked.ThreeBounds (R (p.fit T)) a) (hj : 102 ≤ j) :
    103 ≤ j ∧ (s ≤ 6 → 104 ≤ j) := by
  have hg := span700 hp hr hs hK hn
  unfold spanGap at hg
  have hl : 161 ≤ i := by omega
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  by_cases hs' : s ≤ 6
  · suffices h : 104 ≤ j from ⟨by omega,fun _ => h⟩
    apply le_of_not_gt
    intro h
    have h1 : j ≤ 103 := by omega
    have hu := dual_bound hs' h1 (by omega) hn
    rw [show topRisk 6 + (103+1)*(103+1) = 17616 by decide] at hu
    have hI : i < 161+25 := by
      apply lt_of_not_ge
      intro hh'
      have h₂ := Nat.mul_le_mul (show 83 ≤ i-j by omega) (show 83 ≤ i-j by omega)
      omega
    have he : R (p.fit T) a < ((6800:ℕ):ℝ)/40000 := by
      have ha' := ha.2
      have h₀ : (s:ℝ) ≤ 6 := by exact_mod_cast hs'
      unfold centerHi centerLo at ha'
      have h₁ : |a| ≤ 11.80 := by
        rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
        linarith only [ha',h₀]
      linarith only [hm.2.1 h₁]
    have H {z : ℕ} (hz : Dense 0 102 103 b z 6800 25) :=
      reject_dense ht hp hk hi ho ha hb hq hc hh hz (Nat.zero_le _) hj h1 (by decide)
        hl hI hm₀ rfl he
    rcases hw with rfl|rfl|rfl
    · exact H dense0x5
    · exact H dense0x7
    exact H dense0x10
  refine ⟨?_,fun he => False.elim (hs' he)⟩
  apply le_of_not_gt
  intro h
  have h1 : j ≤ 102 := by omega
  have hu := dual_bound (show s ≤ 39 by omega) h1 (by omega) hn
  rw [show topRisk 39 + (102+1)*(102+1) = 19409 by decide] at hu
  have hI : i < 161+34 := by
    apply lt_of_not_ge
    intro hh'
    have h₂ := Nat.mul_le_mul (show 93 ≤ i-j by omega) (show 93 ≤ i-j by omega)
    omega
  have he : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by linarith only [hi.risk]
  have H {z : ℕ} (hz : Dense 7 102 102 b z 8800 34) :=
    reject_dense ht hp hk hi ho ha hb hq hc hh hz (by omega) hj h1 (by decide)
      hl hI hm₀ rfl he
  rcases hw with rfl|rfl|rfl
  · exact H dense7x5
  · exact H dense7x7
  exact H dense7x10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance2575 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.575:ℝ) 4.55 ∧ (a < 11.75 → 2.60 ≤ q) ∧
      R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hv'⟩ := advance255 ht hp hk hi ha ho hq hu hm hc hv
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,he,hb,hr,_,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  have hj : 102 ≤ j := by
    have hv'' := hh.qCell.2
    unfold node at hv''
    have h : (101:ℝ) < j := by linarith only [hv'',hQ.1]
    have : 101 < j := by exact_mod_cast h
    omega
  obtain ⟨hj',hj''⟩ := CutBills.Reserve.second_strip ht hp hk hi ho he hb hq hc hh hr hs hK hn hm hj
  have h₁ := hh.qCell.1
  unfold node at h₁
  have h₂ : (103:ℝ) ≤ j := by exact_mod_cast hj'
  refine ⟨hA,⟨by linarith only [h₁,h₂],hQ.2⟩,?_,hv'⟩
  intro h
  have h₃ : s ≤ 6 := by
    have h₀ := he.1
    unfold centerLo at h₀
    have ht' : (s:ℝ) < 7 := by linarith only [h₀,h]
    have : s < 7 := by exact_mod_cast ht'
    omega
  have h₄ : (104:ℝ) ≤ j := by exact_mod_cast hj'' h₃
  linarith only [h₁,h₄]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP60Sweep -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s b z : ℕ} {a q r u m M β ξ c : ℝ}

theorem check_windows (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : 11.75 ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hm : (width b:ℝ)/40 ≤ m) (hw : β=(b:ℝ)/40)
    {hs : List ℕ} (he : Windows b z hs) : False := by
  obtain ⟨h₀,hz,hz',hW⟩ := he
  have hM := Numeric.mass (p:=p) (s:=7) (j:=103) hp h₀ hm hz'
  have h₁ : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [ha]
  obtain ⟨l,h,hl,hg,hd⟩ := locate hW le_rfl
    (by norm_num;linarith only [hu] : ((4025:ℕ):ℝ)/1000 ≤ u-a) (signal_limit hi hq hc hv)
  exact fine_reject ht hp hk hi ho h₁ hb hq hc hl hd hM hz hw hg

theorem third_strip (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : 11.75 ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hr : RowCode s m M β ξ c) (hs : s < 40) : False := by
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  have H {z : ℕ} {steps : List ℕ} (he : Windows b z steps) :=
    check_windows ht hp hk hi ho ha hb hq hc hu hv hm₀ rfl he
  rcases hw with rfl|rfl|rfl
  · exact H win5
  · exact H win7
  exact H win10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance260 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.60:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hne,hv'⟩ := advance2575 ht hp hk hi ha ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hv'⟩
  by_contra! hlt
  have h₀ : 11.75 ≤ a := le_of_not_gt (fun hh => not_le_of_gt hlt (hne hh))
  have hx := (early_gap ht hp hk hi hA ho hq hu hm hc hv).1
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,hb,hr,_⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  exact CutBills.Fine.third_strip ht hp hk hi ho h₀ hb ⟨hQ.1,hlt⟩ hc hx hv hr hs
theorem below260 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.60) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance260 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP61Sweep -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b D z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

theorem size_limit (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) (hq : 0 ≤ q)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    (hD : Q ≤ D) (h : Q^2+25000*C ≤ (D-Q)^2+25000*270) :
    u-a < (D:ℝ)/1000 := by
  apply lt_of_not_ge
  intro hx
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast [Nat.cast_sub hD] at h'
  have hh : (Q:ℝ) ≤ D := by exact_mod_cast hD
  have h₁ := pow_le_pow_left₀ hq hQ 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hh] : 0 ≤ ((D:ℝ)-Q)/1000)
    (by linarith only [hx,hQ] : ((D:ℝ)-Q)/1000 ≤ u-(a+q)) 2
  linarith only [hv,hC,hc.high,h',h₁,h₂]

theorem pay (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hm : (width b:ℝ)/40 ≤ m) (hw : β=(b:ℝ)/40)
    (hK : 468 ≤ K) (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    {steps : List ℕ} (h : Proof A J b z Q K C D steps) : False := by
  obtain ⟨h₀,hz,hz',hD,hv',hW⟩ := h
  have hM := Numeric.mass (p:=p) (s:=A) (j:=J) hp h₀ hm hz'
  have h₁ := size_limit hc hv (by linarith only [ho.lower]) hQ hC hD hv'
  obtain ⟨l,w,hx,hd⟩ := find hW
    (by norm_num;linarith only [hl] : ((4025:ℕ):ℝ)/1000 ≤ u-a) h₁
  exact reject ht hp hk hi ho ha hb hq hc hK hd hM hz hw hj hQ hC hx

theorem fourth_strip (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.60:ℝ) 2.625) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hr : RowCode s m M β ξ c) (hs : s < 40) : False := by
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  have hq' : node 104 ≤ q := by norm_num [node];linarith only [hq.1]
  have hQ : q ≤ ((2625:ℕ):ℝ)/1000 := by norm_num;linarith only [hq.2]
  have hj : leftSignal T (a+q)-a ≤ ((473:ℕ):ℝ)/1000 := by
    have hx := hc.gap
    rw [Saving.Near.rate,if_pos (by linarith only [hq.2] : q ≤ 3)] at hx
    push_cast
    linarith only [hx,hq.2]
  rcases le_total a 11.75 with h|h
  · have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
    have h₁ : |a| ≤ 11.80 := by
      rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
      linarith only [h]
    have hC : R (p.fit T) a < ((170:ℕ):ℝ)/1000 := by linarith only [hm.2.1 h₁]
    have H {z D : ℕ} {steps : List ℕ} (he : Proof 0 104 b z 2625 473 170 D steps) :=
      pay ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
    rcases hw with rfl|rfl|rfl
    · exact H sweep0x5
    · exact H sweep0x7
    exact H sweep0x10
  have ha : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [h]
  have hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by linarith only [hi.risk]
  have H {z D : ℕ} {steps : List ℕ} (he : Proof 7 104 b z 2625 473 220 D steps) :=
    pay ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
  rcases hw with rfl|rfl|rfl
  · exact H sweep7x5
  · exact H sweep7x7
  exact H sweep7x10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance2625 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.625:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hv'⟩ := advance260 ht hp hk hi ha ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hv'⟩
  by_contra! hlt
  have hx := (early_gap ht hp hk hi hA ho hq hu hm hc hv).1
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,hb,hr,_⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  exact CutBills.Fine.Credit.fourth_strip ht hp hk hi ho hm hb ⟨hQ.1,hlt⟩ hc hx hv hr hs
theorem below2625 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.625) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance2625 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP62Weighted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}

theorem mix_beta (hw : w ≤ z) (hc : (z-w)*25*b ≤ z*B) (hb : β=(b:ℝ)/40) :
    Numeric.trial w ≤ Numeric.trial z ∧
    (Numeric.trial z-Numeric.trial w)*β ≤ Numeric.trial z*((B:ℝ)/1000) := by
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr hw
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast [Nat.cast_sub hw] at h₁
  rw [hb]
  unfold Numeric.trial
  constructor <;> linarith only [h₀,h₁]

theorem mixed_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : K+3132 ≤ l) (hK : 468 ≤ K)
    (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A J m) (hz : 0 < z)
    (hW : Numeric.trial w ≤ floorProb p A J 0) (hw : Numeric.trial w ≤ Numeric.trial z)
    (hβ : (Numeric.trial z-Numeric.trial w)*β ≤ Numeric.trial z*((B:ℝ)/1000))
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
    (u-leftSignal T (a+q))^2 * val (tally z (h+B) (l-K+468)) ≤ R (p.fit T) u := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have h₀ : (K:ℝ)+3132 ≤ l := by exact_mod_cast hl
  have hn : 3600 ≤ l-K+468 := by omega
  have hg : 0 < (((l-K+468:ℕ):ℝ)-468)/1000 := by
    have h₁ : (3600:ℝ) ≤ ((l-K+468:ℕ):ℝ) := by exact_mod_cast hn
    linarith only [h₁]
  have he : (((l-K+468:ℕ):ℝ)-468)/1000 ≤ u-leftSignal T (a+q) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    linarith only [hd.1,hj]
  have ho' : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have h₁ := subset_edge hl hK
  have hbar := barrier_cost (B:=baseOdds (Numeric.trial z) ((h:ℝ)/1000+(B:ℝ)/1000))
    ht ho' (hg.trans_le he) le_rfl measurableSet_Ioc (fun _ hy => (h₁ hy).2)
    (fun _ => mul_pos (Numeric.positive hz) (Real.exp_pos _))
    (fun _ hy => split_odds ht hp hk' hi ho hb.range.1 hb.weight ha hq
      (by unfold node; positivity) hM hW (by positivity) (by unfold Numeric.trial;positivity)
      hw hβ hd.2 (by linarith only [hd.1,(h₁ hy).1]))
  rw [show (h:ℝ)/1000+(B:ℝ)/1000=((h+B:ℕ):ℝ)/1000 by push_cast;ring] at hbar
  have hh := risk_sum (D:=((h+B:ℕ):ℝ)/1000) (Numeric.positive hz) (by positivity)
    hg he (count (l-K+468))
  exact (mul_le_mul_of_nonneg_left (price61 hn hz) (sq_nonneg _)).trans (hh.trans hbar)


theorem payment (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hm : (width b:ℝ)/40 ≤ m) (hw : β=(b:ℝ)/40)
    (hK : 468 ≤ K) (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    {steps : List (ℕ × ℕ)} (he : Grid A J b z w B Q K C D steps) : False := by
  obtain ⟨h₀,hz,hW,hb',hz',hw',hD,hv',hG⟩ := he
  obtain ⟨hw₁,hw₂⟩ := mix_beta hW hb' hw
  have hM := Numeric.mass (p:=p) (s:=A) (j:=J) hp h₀ hm hz'
  have hN := Numeric.mass (p:=p) (s:=A) (j:=J) (w:=0) (m:=0) hp
    (by unfold origin;omega) (by norm_num) hw'
  have h₁ := size_limit hc hv (by linarith only [ho.lower]) hQ hC hD hv'
  obtain ⟨l,h,t,hx,hd⟩ := cover hG
    (by norm_num;linarith only [hl] : ((4025:ℕ):ℝ)/1000 ≤ u-a) h₁
  have hP := mixed_pressure ht hp hk hi ho ha hb hq hc hx.1 hK hd hM hz hN hw₁ hw₂ hj
  have hg := paid (r:=u-(a+q)) hx hP hj (by linarith only [hd.1])
    (by linarith only [hd.1]) (by linarith only [ho.lower]) hQ hv
  linarith only [hg,trace_square ho hc.chosen,hC]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
end
end
