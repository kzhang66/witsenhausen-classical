/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP58Balance
public import WitsBenchmark.BWCP58Wide6
meta import WitsBenchmark.BWInl
@[expose] public section

section
/-! The tests of `BWBeat` for `Flat` and `Budget`: `ExactBeats` is `Beats` without the reserve `1/4`. -/
namespace BW.Fee
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
open Calc (F g k frac hiH loH common charge)
open Gain.Rows60Rapid Gain.Rows60Rapid.FirstGrid CutBills.Primal
noncomputable section
def btE (r d n Q B b i G e z : Nat) : Bool := hH r fun hr => chg r (raw% r+d) hr fun c => chg r r hr fun c0 => chg r (raw% r+8000) hr fun c8 =>
  gg (raw% th hr+1-r) fun x1 => gg (raw% th c0+1) fun x2 => gg (raw% th c8+1) fun x3 =>
  fr 8 10000 fun f => ml f x1 fun s1 => fr Q (raw% 10^5) fun f => ml f x2 fun s2 => ad s1 s2 fun s => fr B (raw% 10^9) fun f => fr 25 (raw% 10^6) fun f' => ad f f' fun f => ad s f fun s =>
  fr 1 10 fun f => ml f x3 fun f => ad s f fun cst =>
  gg r fun gr => gg d fun gd => ml (2,1) gd fun gd => ad gr gd fun gr => ml hr gr fun a => gg e fun ge => ad ge a fun a => ad a c fun a => ml (25,1) cst fun cst => ad a cst fun lhs =>
  gg G fun g' => ml g' g' fun g2 => fr (sumF z b i i) U fun f => ml g2 f fun p => ml (25,1) p fun p => gg n fun gn => com (raw% r+d) fun w => ad gn w fun q => ad q p fun rhs =>
  Nat.ble (Nat.succ (raw% lhs.1*rhs.2)) (raw% rhs.1*lhs.2)
theorem btE_ok {r d n Q B b i j e z G : Nat} {H : Gain.Early.Band} (hQ : H.Q = Q) (hB : H.B = B) (hG : 5*(5*i-(j+1)+CutBills.Affine.extra j) = G)
    (h : btE r d n Q B b i G e z = true) : CutBills.Primal.ExactBeats r d n H (debit b i j z) (g e) := by
  subst hQ hB hG
  unfold btE at h
  rw [hH_eq,chg_eq,chg_eq,chg_eq,th1,th2,th3,gg_eq,gg_eq,gg_eq,fr_eq,ml_eq,fr_eq,ml_eq,ad_eq,fr_eq,fr_eq,ad_eq,ad_eq,fr_eq,ml_eq,ad_eq,
    gg_eq,gg_eq,k_eq,ml_eq,ad_eq,ml_eq,gg_eq,ad_eq,ad_eq,k_eq,ml_eq,ad_eq,gg_eq,ml_eq,sumF_eq,U_eq,fr_eq,ml_eq,ml_eq,gg_eq,com_eq,ad_eq,ad_eq,ble_iff] at h
  exact h
def tstE (r d Q B b i G e t n z : Nat) : Bool := both (crt (raw% r+275) (raw% r+275+(d+25)) t n) (btE r d n Q B b i G e z)
theorem flat_of {s b j i z e t n Q B : Nat} {H : Gain.Early.Band} (hQ : H.Q = Q) (hB : H.B = B)
    (h : tstE (raw% 10000+250*s+25*j) (raw% 25*(i-j)) Q B b i (raw% 5*(5*i-(j+1)+CutBills.Affine.extra j)) e t n z = true) : CutBills.Primal.FlatTest s b j i z e t n H := by
  unfold tstE at h; rw [both_iff] at h
  exact ⟨crt_ok h.1,btE_ok hQ hB rfl h.2⟩
theorem budget_of {s b j A B e : Nat}
    (h : rmT (Calc.start s) (raw% Calc.start s+250) (Calc.BackRoof.endpoint j) (CutBills.Fee.len s b) (Calc.BackRoof.signal s j (CutBills.Fee.delta b)) A B e = true) : CutBills.Primal.Budget s b j A B e := by
  obtain ⟨h₁,h₂⟩ := rmT_ok h
  exact ⟨h₁,h₂⟩
end
end BW.Fee
end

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

private def H0D60 : Early.Band := ⟨60,34,4519,3541,22413185⟩
private theorem raisedH0D60 : Early.Rows40Advanced.Raised H0D60 := BW.Fee.raised_of (by decide +kernel)

private def H0D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH0D70 : Early.Rows40Advanced.Raised H0D70 := BW.Fee.raised_of (by decide +kernel)

private def H0D77 : Early.Band := ⟨77,28,5343,2995,0⟩
private theorem raisedH0D77 : Early.Rows40Advanced.Raised H0D77 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS0B5 : Budget 0 5 101 113 333 13995 := BW.Fee.budget_of (by decide +kernel)

private theorem clearS0B5L60 : Flat 0 5 101 161 170 34 7763 := by
  apply flat_band (H:=H0D60) (by decide) raisedH0D60 (by decide) (by decide) roomS0B5
  intro i hl hu
  interval_cases i
  · exact ⟨6364,1601,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6339,1572,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6315,1544,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6290,1515,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6266,1488,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6242,1461,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6217,1434,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6193,1408,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6170,1383,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6146,1358,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩

private theorem clearS0B5L70 : Flat 0 5 101 171 177 30 7763 := by
  apply flat_band (H:=H0D70) (by decide) raisedH0D70 (by decide) (by decide) roomS0B5
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1333,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1308,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1284,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1261,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1238,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1215,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1193,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩

private theorem clearS0B5L77 : Flat 0 5 101 178 178 28 7763 := by
  apply flat_band (H:=H0D77) (by decide) raisedH0D77 (by decide) (by decide) roomS0B5
  intro i hl hu
  interval_cases i
  · exact ⟨5960,1171,BW.Fee.flat_of rfl rfl (by decide +kernel)⟩


theorem no_short_zero (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101)
    (hbal : Balanced p 0 5 i 101 k 7763) : False := by
  have hu : 400*k+(i-101)*(i-101)<16804 := by
    unfold spanGap at hg
    obtain ⟨_,_,_,hn,_⟩ := hbal
    exact dual_bound (le_refl 0) (le_refl 101) (by omega) hn
  unfold spanGap at hg
  by_cases h : i ≤ 170
  · have hm := Nat.mul_le_mul (show 60 ≤ i-101 by omega) (show 60 ≤ i-101 by omega)
    exact clearS0B5L60 hp (by omega) h (by omega) hbal
  by_cases h : i ≤ 177
  · have hm := Nat.mul_le_mul (show 70 ≤ i-101 by omega) (show 70 ≤ i-101 by omega)
    exact clearS0B5L70 hp (by omega) h (by omega) hbal
  by_cases h : i ≤ 178
  · have hm := Nat.mul_le_mul (show 77 ≤ i-101 by omega) (show 77 ≤ i-101 by omega)
    exact clearS0B5L77 hp (by omega) h (by omega) hbal
  have hm := Nat.mul_le_mul (show 78 ≤ i-101 by omega) (show 78 ≤ i-101 by omega)
  omega
private theorem roomS0B7 : Room 0 7 101 150 320 10782 13982 := BW.Fee.room_of (by decide +kernel)

private theorem clearS0B7L60 : Clear 0 7 101 161 170 34 := by
  apply band (H:=H0D60) (by decide) (by decide) raisedH0D60 (by decide) (by decide) roomS0B7
  intro i hl hu
  interval_cases i
  · exact ⟨6364,1601,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6339,1572,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6315,1544,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6290,1515,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6266,1488,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6242,1461,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6217,1434,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6193,1408,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6170,1383,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6146,1358,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS0B7L70 : Clear 0 7 101 171 177 30 := by
  apply band (H:=H0D70) (by decide) (by decide) raisedH0D70 (by decide) (by decide) roomS0B7
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1333,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1308,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1284,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1261,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1238,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1215,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1193,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS0B7L77 : Clear 0 7 101 178 178 28 := by
  apply band (H:=H0D77) (by decide) (by decide) raisedH0D77 (by decide) (by decide) roomS0B7
  intro i hl hu
  interval_cases i
  · exact ⟨5960,1171,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS0B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 0 i 101 k ((width 7:ℝ)/40) (span 0 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  split1 (by decide) hp hk hg clearS0B7L60 clearS0B7L70 clearS0B7L77

private theorem roomS0B10 : Room 0 10 101 160 330 15665 14000 := BW.Fee.room_of (by decide +kernel)

private theorem clearS0B10L60 : Clear 0 10 101 161 170 34 := by
  apply band (H:=H0D60) (by decide) (by decide) raisedH0D60 (by decide) (by decide) roomS0B10
  intro i hl hu
  interval_cases i
  · exact ⟨6364,1601,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6339,1572,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6315,1544,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6290,1515,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6266,1488,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6242,1461,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6217,1434,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6193,1408,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6170,1383,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6146,1358,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS0B10L70 : Clear 0 10 101 171 177 30 := by
  apply band (H:=H0D70) (by decide) (by decide) raisedH0D70 (by decide) (by decide) roomS0B10
  intro i hl hu
  interval_cases i
  · exact ⟨6122,1333,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6099,1308,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6075,1284,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6052,1261,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6029,1238,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨6006,1215,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5983,1193,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS0B10L77 : Clear 0 10 101 178 178 28 := by
  apply band (H:=H0D77) (by decide) (by decide) raisedH0D77 (by decide) (by decide) roomS0B10
  intro i hl hu
  interval_cases i
  · exact ⟨5960,1171,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS0B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 0 i 101 k ((width 10:ℝ)/40) (span 0 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  split1 (by decide) hp hk hg clearS0B10L60 clearS0B10L70 clearS0B10L77
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
