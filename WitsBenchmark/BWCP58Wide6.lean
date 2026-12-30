/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP47Fee

public import WitsBenchmark.V14CP57Band





/- Source module: BWFee -/
@[expose] public section

/-! the sums and the odds test of the namespace `CutBills` -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Fee
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
noncomputable section
theorem sumF_eq (z b l u : Nat) : sumF z b l u = CutBills.sumFee z b l u := by
  unfold sumF; rw [fee_eq,cnt_eq]; rfl
theorem cert_ok {i l z : Nat} (h : cert i l z = true) : CutBills.Numeric.Certified i l z := by
  unfold cert at h; rw [fr_eq,hM_eq,ml_eq,hH_eq,ml_eq,fal_eq,ml_eq,ble_iff] at h; exact h
end
end BW.Fee
end

/- Source module: BWBeat -/
@[expose] public section

/-! Fast exact test for `CutBills.Primal.Test` and `Room` (families V14CP56Strip, V14CP58Wide). -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Fee
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
open Calc (F g k frac hiH loH common charge)
open Gain.Rows60Rapid Gain.Rows60Rapid.FirstGrid CutBills.Primal
noncomputable section
def th (x : P) : Nat := raw% (1000*x.1)/x.2
def dcy {α : Type} (i j : Nat) (c : P → α) : α := fr (force (raw% (j*j-i*i)/25+1) lE) QQ c
theorem dcy_eq {α : Type} (i j : Nat) (c : P → α) : dcy i j c = c (rp (Calc.Rebate.decay i j)) := by unfold dcy; rw [fr_eq,fe,lE_eq,QQ_eq]; rfl
def crt (i j t e : Nat) : Bool := gg t fun a => both
  (gg j fun b => ml (25,1) b fun b => ad a b fun b => hH j fun c => ml b c fun b => com j fun c => ml (25,1) c fun c => Nat.ble (raw% b.1*c.2) (raw% c.1*b.2))
  (gg e fun b => ml (25,1) b fun b => lH i fun c => ml a c fun c => dcy i j fun d => ml c d fun c => Nat.ble (raw% b.1*c.2) (raw% c.1*b.2))
theorem crt_ok {i j t e : Nat} (h : crt i j t e = true) : Calc.Rebate.Cert i j t e := by
  unfold crt at h
  simp only [gg_eq,k_eq,ml_eq,ad_eq,hH_eq,com_eq,lH_eq,dcy_eq,both_iff,ble_iff] at h
  exact h
def bt (r d n Q B b i G e z : Nat) : Bool := hH r fun hr => chg r (raw% r+d) hr fun c => chg r r hr fun c0 => chg r (raw% r+8000) hr fun c8 =>
  gg (raw% th hr+1-r) fun x1 => gg (raw% th c0+1) fun x2 => gg (raw% th c8+1) fun x3 =>
  fr 8 10000 fun f => ml f x1 fun s1 => fr Q (raw% 10^5) fun f => ml f x2 fun s2 => ad s1 s2 fun s => fr B (raw% 10^9) fun f => fr 25 (raw% 10^6) fun f' => ad f f' fun f => ad s f fun s =>
  fr 1 10 fun f => ml f x3 fun f => ad s f fun cst =>
  gg r fun gr => gg d fun gd => ml (2,1) gd fun gd => ad gr gd fun gr => ml hr gr fun a => gg e fun ge => ad ge a fun a => ad a c fun a => ml (25,1) cst fun cst => ad a cst fun a => fr 1 4 fun f => ad a f fun lhs =>
  gg G fun g' => ml g' g' fun g2 => fr (sumF z b i i) U fun f => ml g2 f fun p => ml (25,1) p fun p => gg n fun gn => com (raw% r+d) fun w => ad gn w fun q => ad q p fun rhs =>
  Nat.ble (Nat.succ (raw% lhs.1*rhs.2)) (raw% rhs.1*lhs.2)
theorem th1 (r : Nat) : Nat.sub (Nat.add (th (rp (hiH r))) 1) r = leftRate r := rfl
theorem th2 (r : Nat) : Nat.add (th (rp (charge r r))) 1 = firstCost r := rfl
theorem th3 (r : Nat) : Nat.add (th (rp (charge r (Nat.add r 8000)))) 1 = lastCost r := rfl
theorem p5 : (raw% 10^5) = 10^5 := by decide
theorem p9 : (raw% 10^9) = 10^9 := by decide
theorem p6 : (raw% 10^6) = 10^6 := by decide
theorem bt_ok {r d n Q B b i j e z G : Nat} {H : Gain.Early.Band} (hQ : H.Q = Q) (hB : H.B = B) (hG : 5*(5*i-(j+1)+CutBills.Affine.extra j) = G)
    (h : bt r d n Q B b i G e z = true) : Beats r d n H (debit b i j z) (g e) := by
  subst hQ hB hG
  unfold bt at h
  rw [hH_eq,chg_eq,chg_eq,chg_eq,th1,th2,th3,gg_eq,gg_eq,gg_eq,fr_eq,ml_eq,fr_eq,ml_eq,ad_eq,fr_eq,fr_eq,ad_eq,ad_eq,fr_eq,ml_eq,ad_eq,
    gg_eq,gg_eq,k_eq,ml_eq,ad_eq,ml_eq,gg_eq,ad_eq,ad_eq,k_eq,ml_eq,ad_eq,fr_eq,ad_eq,gg_eq,ml_eq,sumF_eq,U_eq,fr_eq,ml_eq,ml_eq,gg_eq,com_eq,ad_eq,ad_eq,ble_iff] at h
  exact h
/-- the whole test; the numbers `r d G Q B` are given as literals -/
def tst (r d Q B b i G e t n z : Nat) : Bool := both (crt (raw% r+275) (raw% r+275+(d+25)) t n) (bt r d n Q B b i G e z)
theorem test_of {s b j i z e t n Q B : Nat} {H : Gain.Early.Band} (hQ : H.Q = Q) (hB : H.B = B)
    (h : tst (raw% 10000+250*s+25*j) (raw% 25*(i-j)) Q B b i (raw% 5*(5*i-(j+1)+CutBills.Affine.extra j)) e t n z = true) : Test s b j i z e t n H := by
  unfold tst at h; rw [both_iff] at h
  exact ⟨crt_ok h.1,bt_ok hQ hB rfl h.2⟩
/-! the room and the raised bands -/
def rmT (l A q L v m n e : Nat) : Bool := both (gd l A q L v) (both (wn A q v m n) (hH (raw% l+q-25) fun hr => alw l A q L v m n hr fun a => gg e fun b => Nat.ble (raw% a.1*b.2) (raw% b.1*a.2)))
def roomT (s b j A B z e : Nat) : Bool := force (CutBills.width b) fun w => both (both (Nat.ble (Nat.succ w) (org s)) (Nat.ble 1 z))
  (both (cert (raw% 25*(org s-w)) (raw% 25*(org s+j)) z)
    (rmT (Calc.start s) (raw% Calc.start s+250) (Calc.BackRoof.endpoint j) (CutBills.Fee.len s b) (Calc.BackRoof.signal s j (CutBills.Fee.delta b)) A B e))
theorem rmT_ok {l A q L v m n e : Nat} (h : rmT l A q L v m n e = true) :
    (Calc.Guarded l A q L v ∧ Calc.BackWide.Window A q v m n) ∧ Calc.Rebate.Below (Calc.BackWide.allowance l A q L v m n) (g e) := by
  unfold rmT at h
  rw [both_iff,both_iff,show Nat.sub (Nat.add l q) 25 = l+q-25 from rfl,hH_eq,alw_eq,gg_eq,ble_iff] at h
  have e : Calc.Quick.allowance l A q L v m n = Calc.BackWide.allowance l A q L v m n := by
    unfold Calc.Quick.allowance Calc.BackWide.allowance Calc.Quick.fineTable Calc.BackWide.fineTable; rfl
  rw [e] at h
  exact ⟨⟨gd_ok h.1,wn_ok h.2.1⟩,h.2.2⟩
theorem room_of {s b j A B z e : Nat} (h : roomT s b j A B z e = true) : Room s b j A B z e := by
  unfold roomT at h
  rw [fe,both_iff,both_iff,both_iff,ble_iff,ble_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
  obtain ⟨h₅,h₆⟩ := rmT_ok h₄
  exact ⟨⟨h₁,h₂,cert_ok h₃⟩,h₅,h₆⟩
def rsd (L K P Q B : Nat) : Bool := both (both (Nat.ble K 48) (both (Nat.ble 16000000 (raw% P*Q)) (Nat.ble Q 4000)))
  (both (all (fun j => inl% let t := P*j*j-B; pick (Nat.ble t 0) true (pick (Nat.ble ((t+1308*(K-35)*Nat.pow (j+1) 2)*1000000000) (2*L*Saving.Hard.Price.Acc.sinLo j+4000000000000*j*j)) true
      (both (Nat.ble K 35) (Nat.ble (t*1000000000) (10*(35-K)*Saving.Hard.Price.Acc.cosLo j+2*L*Saving.Hard.Price.Acc.sinLo j+4000000000000*j*j))))) 0 194)
    (all (fun j => inl% Nat.ble ((P*j*j-B)+10000000*K+101+320000*j) (4000*j*(5*L+j)+166400000)) 194 607))
theorem raised_of {H : Gain.Early.Band} (h : rsd H.L H.K H.P H.Q H.B = true) : Gain.Early.Rows40Advanced.Raised H := by
  unfold rsd at h
  simp only [both_iff,all_iff,ble_iff] at h
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := h
  refine ⟨h₁,h₂,h₃,fun j => ?_,fun j => h₅ j.val j.isLt⟩
  have h := h₄ j.val j.isLt
  rw [Nat.zero_add] at h
  rcases pick_or h with h | h
  · rw [ble_iff] at h; exact Or.inr (Or.inl (Nat.le_zero.mp h))
  rcases pick_or h with h | h
  · rw [ble_iff] at h; exact Or.inr (Or.inr h)
  rw [both_iff,ble_iff,ble_iff] at h
  exact Or.inl ⟨h.1,h.2⟩
end
end BW.Fee
end

/- Source module: BWCP56Strip2 -/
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

private def H2D60 : Early.Band := ⟨60,34,4431,3611,19101217⟩
private theorem raisedH2D60 : Early.Rows40Advanced.Raised H2D60 := BW.Fee.raised_of (by decide +kernel)

private def H2D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH2D70 : Early.Rows40Advanced.Raised H2D70 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS2B5 : Room 2 5 101 141 311 8297 14126 := BW.Fee.room_of (by decide +kernel)

private theorem clearS2B5L60 : Clear 2 5 101 161 170 34 := by
  apply band (H:=H2D60) (by decide) (by decide) raisedH2D60 (by decide) (by decide) roomS2B5
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1483,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1456,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1429,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1402,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1376,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1351,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1326,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5737,1301,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5716,1277,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5694,1253,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS2B5L70 : Clear 2 5 101 171 178 30 := by
  apply band (H:=H2D70) (by decide) (by decide) raisedH2D70 (by decide) (by decide) roomS2B5
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1230,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1207,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1184,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1162,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1140,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1119,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1098,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1077,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS2B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 2 i 101 k ((width 5:ℝ)/40) (span 2 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  first_band (by decide) hp hk hg clearS2B5L60 clearS2B5L70

private theorem roomS2B7 : Room 2 7 101 153 323 11925 14122 := BW.Fee.room_of (by decide +kernel)

private theorem clearS2B7L60 : Clear 2 7 101 161 170 34 := by
  apply band (H:=H2D60) (by decide) (by decide) raisedH2D60 (by decide) (by decide) roomS2B7
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1483,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1456,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1429,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1402,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1376,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1351,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1326,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5737,1301,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5716,1277,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5694,1253,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS2B7L70 : Clear 2 7 101 171 178 30 := by
  apply band (H:=H2D70) (by decide) (by decide) raisedH2D70 (by decide) (by decide) roomS2B7
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1230,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1207,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1184,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1162,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1140,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1119,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1098,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1077,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS2B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 2 i 101 k ((width 7:ℝ)/40) (span 2 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  first_band (by decide) hp hk hg clearS2B7L60 clearS2B7L70

private theorem roomS2B10 : Room 2 10 101 163 333 17577 14206 := BW.Fee.room_of (by decide +kernel)

private theorem clearS2B10L60 : Clear 2 10 101 161 170 34 := by
  apply band (H:=H2D60) (by decide) (by decide) raisedH2D60 (by decide) (by decide) roomS2B10
  intro i hl hu
  interval_cases i
  · exact ⟨5892,1483,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5870,1456,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5847,1429,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5825,1402,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5803,1376,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5781,1351,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5759,1326,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5737,1301,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5716,1277,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5694,1253,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS2B10L70 : Clear 2 10 101 171 178 30 := by
  apply band (H:=H2D70) (by decide) (by decide) raisedH2D70 (by decide) (by decide) roomS2B10
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1230,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1207,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1184,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1162,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1140,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1119,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1098,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1077,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS2B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 2 i 101 k ((width 10:ℝ)/40) (span 2 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  first_band (by decide) hp hk hg clearS2B10L60 clearS2B10L70
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
end
end

/- Source module: BWCP56Strip3 -/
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

private def H3D60 : Early.Band := ⟨60,34,4374,3658,16955965⟩
private theorem raisedH3D60 : Early.Rows40Advanced.Raised H3D60 := BW.Fee.raised_of (by decide +kernel)

private def H3D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH3D70 : Early.Rows40Advanced.Raised H3D70 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS3B5 : Room 3 5 101 143 313 8673 14176 := BW.Fee.room_of (by decide +kernel)

private theorem clearS3B5L60 : Clear 3 5 101 161 170 34 := by
  apply band (H:=H3D60) (by decide) (by decide) raisedH3D60 (by decide) (by decide) roomS3B5
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1428,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1401,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1350,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1251,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5505,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5484,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS3B5L70 : Clear 3 5 101 171 178 30 := by
  apply band (H:=H3D70) (by decide) (by decide) raisedH3D70 (by decide) (by decide) roomS3B5
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1182,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1159,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1137,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1116,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1095,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1074,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1053,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1033,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS3B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 3 i 101 k ((width 5:ℝ)/40) (span 3 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  first_band (by decide) hp hk hg clearS3B5L60 clearS3B5L70

private theorem roomS3B7 : Room 3 7 101 155 325 12540 14197 := BW.Fee.room_of (by decide +kernel)

private theorem clearS3B7L60 : Clear 3 7 101 161 170 34 := by
  apply band (H:=H3D60) (by decide) (by decide) raisedH3D60 (by decide) (by decide) roomS3B7
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1428,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1401,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1350,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1251,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5505,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5484,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS3B7L70 : Clear 3 7 101 171 178 30 := by
  apply band (H:=H3D70) (by decide) (by decide) raisedH3D70 (by decide) (by decide) roomS3B7
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1182,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1159,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1137,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1116,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1095,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1074,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1053,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1033,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS3B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 3 i 101 k ((width 7:ℝ)/40) (span 3 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  first_band (by decide) hp hk hg clearS3B7L60 clearS3B7L70

private theorem roomS3B10 : Room 3 10 101 165 335 18619 14312 := BW.Fee.room_of (by decide +kernel)

private theorem clearS3B10L60 : Clear 3 10 101 161 170 34 := by
  apply band (H:=H3D60) (by decide) (by decide) raisedH3D60 (by decide) (by decide) roomS3B10
  intro i hl hu
  interval_cases i
  · exact ⟨5673,1428,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5651,1401,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5630,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5609,1350,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5588,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5567,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5546,1275,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5525,1251,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5505,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5484,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS3B10L70 : Clear 3 10 101 171 178 30 := by
  apply band (H:=H3D70) (by decide) (by decide) raisedH3D70 (by decide) (by decide) roomS3B10
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1182,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1159,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1137,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1116,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1095,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1074,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1053,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1033,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS3B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 3 i 101 k ((width 10:ℝ)/40) (span 3 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  first_band (by decide) hp hk hg clearS3B10L60 clearS3B10L70
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
end
end

/- Source module: BWCP56Strip4 -/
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

private def H4D60 : Early.Band := ⟨60,34,4299,3722,14133265⟩
private theorem raisedH4D60 : Early.Rows40Advanced.Raised H4D60 := BW.Fee.raised_of (by decide +kernel)

private def H4D70 : Early.Band := ⟨70,30,5139,3114,0⟩
private theorem raisedH4D70 : Early.Rows40Advanced.Raised H4D70 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS4B5 : Room 4 5 101 144 314 9065 14232 := BW.Fee.room_of (by decide +kernel)

private theorem clearS4B5L60 : Clear 4 5 101 161 170 34 := by
  apply band (H:=H4D60) (by decide) (by decide) raisedH4D60 (by decide) (by decide) roomS4B5
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1349,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1274,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5303,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5284,1158,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS4B5L70 : Clear 4 5 101 171 178 30 := by
  apply band (H:=H4D70) (by decide) (by decide) raisedH4D70 (by decide) (by decide) roomS4B5
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1114,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1093,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1071,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1051,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1031,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1011,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,991,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS4B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 4 i 101 k ((width 5:ℝ)/40) (span 4 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  first_band (by decide) hp hk hg clearS4B5L60 clearS4B5L70

private theorem roomS4B7 : Room 4 7 101 156 326 13187 14281 := BW.Fee.room_of (by decide +kernel)

private theorem clearS4B7L60 : Clear 4 7 101 161 170 34 := by
  apply band (H:=H4D60) (by decide) (by decide) raisedH4D60 (by decide) (by decide) roomS4B7
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1349,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1274,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5303,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5284,1158,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS4B7L70 : Clear 4 7 101 171 178 30 := by
  apply band (H:=H4D70) (by decide) (by decide) raisedH4D70 (by decide) (by decide) roomS4B7
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1114,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1093,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1071,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1051,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1031,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1011,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,991,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS4B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 4 i 101 k ((width 7:ℝ)/40) (span 4 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  first_band (by decide) hp hk hg clearS4B7L60 clearS4B7L70

private theorem roomS4B10 : Room 4 10 101 166 336 19724 14422 := BW.Fee.room_of (by decide +kernel)

private theorem clearS4B10L60 : Clear 4 10 101 161 170 34 := by
  apply band (H:=H4D60) (by decide) (by decide) raisedH4D60 (by decide) (by decide) roomS4B10
  intro i hl hu
  interval_cases i
  · exact ⟨5464,1375,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5443,1349,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5423,1324,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5403,1299,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5383,1274,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5363,1250,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5343,1226,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5323,1203,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5303,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5284,1158,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS4B10L70 : Clear 4 10 101 171 178 30 := by
  apply band (H:=H4D70) (by decide) (by decide) raisedH4D70 (by decide) (by decide) roomS4B10
  intro i hl hu
  interval_cases i
  · exact ⟨5264,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5245,1114,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5226,1093,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5206,1071,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5187,1051,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5168,1031,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5149,1011,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5130,991,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS4B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 4 i 101 k ((width 10:ℝ)/40) (span 4 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  first_band (by decide) hp hk hg clearS4B10L60 clearS4B10L70
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
end
end

/- Source module: BWCP58Wide6 -/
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

private def H6D60 : Early.Band := ⟨60,35,4205,3805,20595481⟩
private theorem raisedH6D60 : Early.Rows40Advanced.Raised H6D60 := BW.Fee.raised_of (by decide +kernel)

private def H6D70 : Early.Band := ⟨70,31,5122,3124,0⟩
private theorem raisedH6D70 : Early.Rows40Advanced.Raised H6D70 := BW.Fee.raised_of (by decide +kernel)

private def H6D77 : Early.Band := ⟨77,29,5331,3002,0⟩
private theorem raisedH6D77 : Early.Rows40Advanced.Raised H6D77 := BW.Fee.raised_of (by decide +kernel)

private theorem roomS6B5 : Room 6 5 101 147 317 9901 14354 := BW.Fee.room_of (by decide +kernel)

private theorem clearS6B5L60 : Clear 6 5 101 161 170 35 := by
  apply band (H:=H6D60) (by decide) (by decide) raisedH6D60 (by decide) (by decide) roomS6B5
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1276,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1252,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4946,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B5L70 : Clear 6 5 101 171 177 31 := by
  apply band (H:=H6D70) (by decide) (by decide) raisedH6D70 (by decide) (by decide) roomS6B5
  intro i hl hu
  interval_cases i
  · exact ⟨4893,1049,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4875,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4857,1008,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4840,989,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4822,969,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4805,950,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4788,932,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B5L77 : Clear 6 5 101 178 181 29 := by
  apply band (H:=H6D77) (by decide) (by decide) raisedH6D77 (by decide) (by decide) roomS6B5
  intro i hl hu
  interval_cases i
  · exact ⟨4771,914,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4753,895,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4736,878,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4719,860,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS6B5 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 6 i 101 k ((width 5:ℝ)/40) (span 6 5) ((5:ℝ)/40)
      (shift 5) (pad 5) y w :=
  split6 (by decide) hp hk hg clearS6B5L60 clearS6B5L70 clearS6B5L77

private theorem roomS6B7 : Room 6 7 101 159 329 14581 14450 := BW.Fee.room_of (by decide +kernel)

private theorem clearS6B7L60 : Clear 6 7 101 161 170 35 := by
  apply band (H:=H6D60) (by decide) (by decide) raisedH6D60 (by decide) (by decide) roomS6B7
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1276,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1252,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4946,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B7L70 : Clear 6 7 101 171 177 31 := by
  apply band (H:=H6D70) (by decide) (by decide) raisedH6D70 (by decide) (by decide) roomS6B7
  intro i hl hu
  interval_cases i
  · exact ⟨4893,1049,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4875,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4857,1008,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4840,989,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4822,969,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4805,950,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4788,932,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B7L77 : Clear 6 7 101 178 181 29 := by
  apply band (H:=H6D77) (by decide) (by decide) raisedH6D77 (by decide) (by decide) roomS6B7
  intro i hl hu
  interval_cases i
  · exact ⟨4771,914,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4753,895,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4736,878,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4719,860,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS6B7 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 6 i 101 k ((width 7:ℝ)/40) (span 6 7) ((7:ℝ)/40)
      (shift 7) (pad 7) y w :=
  split6 (by decide) hp hk hg clearS6B7L60 clearS6B7L70 clearS6B7L77

private theorem roomS6B10 : Room 6 10 101 169 339 22135 14655 := BW.Fee.room_of (by decide +kernel)

private theorem clearS6B10L60 : Clear 6 10 101 161 170 35 := by
  apply band (H:=H6D60) (by decide) (by decide) raisedH6D60 (by decide) (by decide) roomS6B10
  intro i hl hu
  interval_cases i
  · exact ⟨5074,1276,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5056,1252,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5037,1227,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5019,1204,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨5001,1180,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4982,1157,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4964,1135,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4946,1113,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4928,1091,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4910,1070,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B10L70 : Clear 6 10 101 171 177 31 := by
  apply band (H:=H6D70) (by decide) (by decide) raisedH6D70 (by decide) (by decide) roomS6B10
  intro i hl hu
  interval_cases i
  · exact ⟨4893,1049,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4875,1029,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4857,1008,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4840,989,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4822,969,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4805,950,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4788,932,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

private theorem clearS6B10L77 : Clear 6 10 101 178 181 29 := by
  apply band (H:=H6D77) (by decide) (by decide) raisedH6D77 (by decide) (by decide) roomS6B10
  intro i hl hu
  interval_cases i
  · exact ⟨4771,914,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4753,895,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4736,878,BW.Fee.test_of rfl rfl (by decide +kernel)⟩
  · exact ⟨4719,860,BW.Fee.test_of rfl rfl (by decide +kernel)⟩

theorem allS6B10 (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101) :
    ¬Necessary p false 6 i 101 k ((width 10:ℝ)/40) (span 6 10) ((10:ℝ)/40)
      (shift 10) (pad 10) y w :=
  split6 (by decide) hp hk hg clearS6B10L60 clearS6B10L70 clearS6B10L77
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
end
end
