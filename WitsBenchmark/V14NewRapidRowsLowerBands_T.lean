/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BP_V14CP94Depot033_M
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.V14NewRapidRows34Upper32

public import WitsBenchmark.RWLower


/- Source module: V14NewRapidRows34Bid4_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief48_27_24


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief48_27_24
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief50_28_28


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief50_28_28
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief69_28_20


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief69_28_20
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def brief48_27_24 : Quote := ⟨48,27,24,1567973246265312512,192921968605146459,662,359,64,105898025150340399104⟩
theorem brief48_27_24_ok : Good brief48_27_24 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief48_27_24) (h:=620) (by decide +kernel) Acc.Rows34Orders.brief48_27_24.trialOK_here Acc.Rows34Orders.brief48_27_24.pricing⟩

def brief50_28_28 : Quote := ⟨50,28,28,1245155224975395072,183422687994653510,660,352,64,88896840698030030848⟩
theorem brief50_28_28_ok : Good brief50_28_28 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief50_28_28) (h:=620) (by decide +kernel) Acc.Rows34Orders.brief50_28_28.trialOK_here Acc.Rows34Orders.brief50_28_28.pricing⟩

def brief69_28_20 : Quote := ⟨69,28,20,1614090106449586432,71939220617460984,604,322,55,41991894190096736256⟩
theorem brief69_28_20_ok : Good brief69_28_20 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief69_28_20) (h:=575) (by decide +kernel) Acc.Rows34Orders.brief69_28_20.trialOK_here Acc.Rows34Orders.brief69_28_20.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
end

/- Source module: V14NewRapidRows34Upper29 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows34
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine FineGate.Force.Curved.CutBills
set_option maxHeartbeats 70000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {m L β ξ c y w a r q u : ℝ}

private theorem cell940_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 108) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 203 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 96 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu178 : i ≤ 178
  · exact press (l:=145) (U:=178) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=179) (U:=197) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=198) (U:=203) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_109 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 109 ≤ j) (hJ : j ≤ 112) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨34,2,40,2,45,3⟩ 34 109 := by decide +kernel
  have hU : i ≤ 210 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 99 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=145) (U:=180) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=181) (U:=200) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu207 : i ≤ 207
  · exact press (l:=201) (U:=207) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=208) (U:=210) (K:=31) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_113 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 113 ≤ j) (hJ : j ≤ 117) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨35,2,41,2,46,3⟩ 34 113 := by decide +kernel
  have hU : i ≤ 211 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 95 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu181 : i ≤ 181
  · exact press (l:=145) (U:=181) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=182) (U:=201) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu208 : i ≤ 208
  · exact press (l:=202) (U:=208) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu210 : i ≤ 210
  · exact press (l:=209) (U:=210) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=211) (U:=211) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 118 ≤ j) (hJ : j ≤ 122) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,42,2,47,3⟩ 34 118 := by decide +kernel
  have hU : i ≤ 212 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu182 : i ≤ 182
  · exact press (l:=145) (U:=182) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=183) (U:=203) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu210 : i ≤ 210
  · exact press (l:=204) (U:=210) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=211) (U:=212) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_123 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 123 ≤ j) (hJ : j ≤ 127) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,43,2,48,3⟩ 34 123 := by decide +kernel
  have hU : i ≤ 213 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 87 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=145) (U:=183) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=184) (U:=204) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu211 : i ≤ 211
  · exact press (l:=205) (U:=211) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=212) (U:=213) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 128 ≤ j) (hJ : j ≤ 135) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,1,44,2,50,2⟩ 34 128 := by decide +kernel
  have hU : i ≤ 215 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 81 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu184 : i ≤ 184
  · exact press (l:=145) (U:=184) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=185) (U:=205) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu212 : i ≤ 212
  · exact press (l:=206) (U:=212) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu214 : i ≤ 214
  · exact press (l:=213) (U:=214) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=215) (U:=215) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_136 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 136 ≤ j) (hJ : j ≤ 145) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,3,51,3⟩ 34 136 := by decide +kernel
  have hU : i ≤ 217 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 73 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu185 : i ≤ 185
  · exact press (l:=145) (U:=185) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu207 : i ≤ 207
  · exact press (l:=186) (U:=207) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu214 : i ≤ 214
  · exact press (l:=208) (U:=214) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu216 : i ≤ 216
  · exact press (l:=215) (U:=216) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=217) (U:=217) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_146 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 146 ≤ j) (hJ : j ≤ 160) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,2⟩ 34 146 := by decide +kernel
  have hU : i ≤ 220 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 61 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu191 : i ≤ 191
  · exact press (l:=150) (U:=191) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu212 : i ≤ 212
  · exact press (l:=192) (U:=212) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu219 : i ≤ 219
  · exact press (l:=213) (U:=219) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=220) (U:=220) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_161 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 161 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨46,2,51,3,57,3⟩ 34 161 := by decide +kernel
  have hU : i ≤ 224 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 44 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu202 : i ≤ 202
  · exact press (l:=165) (U:=202) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu218 : i ≤ 218
  · exact press (l:=203) (U:=218) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu222 : i ≤ 222
  · exact press (l:=219) (U:=222) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=223) (U:=224) (K:=32) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread940 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 29 ≤ k) (hK : k < 32) (hn : Necessary p false s i j k m L β ξ c y w) :
    940 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h108 : j ≤ 108
  · exact cell940_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h112 : j ≤ 112
  · exact cell940_109 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact cell940_113 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h122 : j ≤ 122
  · exact cell940_118 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact cell940_123 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h135 : j ≤ 135
  · exact cell940_128 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h145 : j ≤ 145
  · exact cell940_136 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h160 : j ≤ 160
  · exact cell940_146 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell940_161 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows34
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine FineGate.Force.Curved.CutBills
set_option maxHeartbeats 70000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {m L β ξ c y w a r q u : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack Gain.Rows34Pack
private def bid31E_brief47_31_24 : Gain.Quote := {brief47_31_24 with k := 31}
private theorem bid31E_brief47_31_24_ok : Gain.Good bid31E_brief47_31_24 :=
  limit_quote brief47_31_24_ok (k:=31) (by decide)
private def grid31E_70 : Gain.Early.Band := ⟨70,32,5109,3132,0⟩
private theorem grid31E_70_ok : Gain.Early.Rows40Advanced.Raised grid31E_70 := by rwk
private theorem band31E_70 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_70 bid31E_brief47_31_24 31 21025 24275 90 := by rwk
private def grid31E_91 : Gain.Early.Band := ⟨91,32,5631,2842,0⟩
private theorem grid31E_91_ok : Gain.Early.Rows40Advanced.Raised grid31E_91 := by rwk
private theorem band31E_91 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_91 bid31E_brief47_31_24 31 21225 24275 97 := by rwk
private def grid31E_98 : Gain.Early.Band := ⟨98,32,5809,2755,0⟩
private theorem grid31E_98_ok : Gain.Early.Rows40Advanced.Raised grid31E_98 := by rwk
private theorem band31E_98 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_98 bid31E_brief47_31_24 31 21350 24275 99 := by rwk
private def bid31E_lower48_31 : Gain.Quote := {lower48_31 with k := 31}
private theorem bid31E_lower48_31_ok : Gain.Good bid31E_lower48_31 :=
  limit_quote lower48_31_ok (k:=31) (by decide)
private def grid31E_100 : Gain.Early.Band := ⟨100,32,5857,2732,0⟩
private theorem grid31E_100_ok : Gain.Early.Rows40Advanced.Raised grid31E_100 := by rwk
private theorem band31E_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_100 bid31E_lower48_31 31 21400 24275 103 := by rwk
private def grid31E_104 : Gain.Early.Band := ⟨104,32,5960,2685,101⟩
private theorem grid31E_104_ok : Gain.Early.Rows40Advanced.Raised grid31E_104 := by rwk
private theorem band31E_104 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_104 bid31E_lower48_31 31 21500 24275 104 := by rwk
private def bid31E_lower50_33 : Gain.Quote := {lower50_33 with k := 31}
private theorem bid31E_lower50_33_ok : Gain.Good bid31E_lower50_33 :=
  limit_quote lower50_33_ok (k:=31) (by decide)
private def grid31E_105 : Gain.Early.Band := ⟨105,32,5985,2674,101⟩
private theorem grid31E_105_ok : Gain.Early.Rows40Advanced.Raised grid31E_105 := by rwk
private theorem band31E_105 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_105 bid31E_lower50_33 31 21500 24275 107 := by rwk
private def grid31E_108 : Gain.Early.Band := ⟨108,32,6058,2642,0⟩
private theorem grid31E_108_ok : Gain.Early.Rows40Advanced.Raised grid31E_108 := by rwk
private theorem band31E_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_108 bid31E_lower50_33 31 21575 24275 108 := by rwk
private def bid31E_lower52_33 : Gain.Quote := {lower52_33 with k := 31}
private theorem bid31E_lower52_33_ok : Gain.Good bid31E_lower52_33 :=
  limit_quote lower52_33_ok (k:=31) (by decide)
private def grid31E_109 : Gain.Early.Band := ⟨109,32,6084,2630,0⟩
private theorem grid31E_109_ok : Gain.Early.Rows40Advanced.Raised grid31E_109 := by rwk
private theorem band31E_109 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_109 bid31E_lower52_33 31 21600 24275 114 := by rwk
private def grid31E_115 : Gain.Early.Band := ⟨115,32,6235,2567,101⟩
private theorem grid31E_115_ok : Gain.Early.Rows40Advanced.Raised grid31E_115 := by rwk
private theorem band31E_115 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_115 bid31E_lower52_33 31 21725 24275 115 := by rwk
private def grid31E_116 : Gain.Early.Band := ⟨116,32,6260,2556,101⟩
private theorem grid31E_116_ok : Gain.Early.Rows40Advanced.Raised grid31E_116 := by rwk
private theorem band31E_116 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_116 bid31E_lower52_33 31 21750 24275 116 := by rwk
private def bid31E_high556 : Gain.Quote := {high556 with k := 31}
private theorem bid31E_high556_ok : Gain.Good bid31E_high556 :=
  limit_quote high556_ok (k:=31) (by decide)
private def grid31E_117 : Gain.Early.Band := ⟨117,32,6285,2546,101⟩
private theorem grid31E_117_ok : Gain.Early.Rows40Advanced.Raised grid31E_117 := by rwk
private theorem band31E_117 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_117 bid31E_high556 31 21775 24275 122 := by rwk
private def bid31E_high573 : Gain.Quote := {high573 with k := 31}
private theorem bid31E_high573_ok : Gain.Good bid31E_high573 :=
  limit_quote high573_ok (k:=31) (by decide)
private def grid31E_123 : Gain.Early.Band := ⟨123,32,6432,2488,0⟩
private theorem grid31E_123_ok : Gain.Early.Rows40Advanced.Raised grid31E_123 := by rwk
private theorem band31E_123 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_123 bid31E_high573 31 21900 24275 128 := by rwk
private def bid31E_high596 : Gain.Quote := {high596 with k := 31}
private theorem bid31E_high596_ok : Gain.Good bid31E_high596 :=
  limit_quote high596_ok (k:=31) (by decide)
private def grid31E_129 : Gain.Early.Band := ⟨129,32,6582,2431,0⟩
private theorem grid31E_129_ok : Gain.Early.Rows40Advanced.Raised grid31E_129 := by rwk
private theorem band31E_129 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_129 bid31E_high596 31 22050 24275 138 := by rwk
private def bid31E_high646 : Gain.Quote := {high646 with k := 31}
private theorem bid31E_high646_ok : Gain.Good bid31E_high646 :=
  limit_quote high646_ok (k:=31) (by decide)
private def grid31E_139 : Gain.Early.Band := ⟨139,32,6831,2343,0⟩
private theorem grid31E_139_ok : Gain.Early.Rows40Advanced.Raised grid31E_139 := by rwk
private theorem band31E_139 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_139 bid31E_high646 31 22275 24275 153 := by rwk
private def grid31E_154 : Gain.Early.Band := ⟨154,32,7210,2220,101⟩
private theorem grid31E_154_ok : Gain.Early.Rows40Advanced.Raised grid31E_154 := by rwk
private theorem band31E_154 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_154 bid31E_high646 31 22625 24275 157 := by rwk
private def bid31E_high733 : Gain.Quote := {high733 with k := 31}
private theorem bid31E_high733_ok : Gain.Good bid31E_high733 :=
  limit_quote high733_ok (k:=31) (by decide)
private def grid31E_158 : Gain.Early.Band := ⟨158,32,7308,2190,0⟩
private theorem grid31E_158_ok : Gain.Early.Rows40Advanced.Raised grid31E_158 := by rwk
private theorem band31E_158 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_158 bid31E_high733 31 22725 24275 160 := by rwk

theorem range31E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 940 ≤ spanGap i j)
    (hk : 31 ≤ k) (hK : k ≤ 31) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 70 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=32) (J:=149) (Z:=70) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 160 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h90 : i-j ≤ 90
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_70_ok bid31E_brief47_31_24_ok band31E_70 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 70 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h97 : i-j ≤ 97
  · have hj' := Rows40.cornerSplitJ (d:=91) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_91_ok bid31E_brief47_31_24_ok band31E_91 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 91 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h99 : i-j ≤ 99
  · have hj' := Rows40.cornerSplitJ (d:=98) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_98_ok bid31E_brief47_31_24_ok band31E_98 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 98 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h103 : i-j ≤ 103
  · have hj' := Rows40.cornerSplitJ (d:=100) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_100_ok bid31E_lower48_31_ok band31E_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h104 : i-j ≤ 104
  · have hj' := Rows40.cornerSplitJ (d:=104) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_104_ok bid31E_lower48_31_ok band31E_104 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 104 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := Rows40.cornerSplitJ (d:=105) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_105_ok bid31E_lower50_33_ok band31E_105 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 105 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := Rows40.cornerSplitJ (d:=108) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_108_ok bid31E_lower50_33_ok band31E_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := Rows40.cornerSplitJ (d:=109) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_109_ok bid31E_lower52_33_ok band31E_109 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 109 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h115 : i-j ≤ 115
  · have hj' := Rows40.cornerSplitJ (d:=115) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_115_ok bid31E_lower52_33_ok band31E_115 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 115 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h116 : i-j ≤ 116
  · have hj' := Rows40.cornerSplitJ (d:=116) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_116_ok bid31E_lower52_33_ok band31E_116 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 116 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h122 : i-j ≤ 122
  · have hj' := Rows40.cornerSplitJ (d:=117) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_117_ok bid31E_high556_ok band31E_117 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 117 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h128 : i-j ≤ 128
  · have hj' := Rows40.cornerSplitJ (d:=123) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_123_ok bid31E_high573_ok band31E_123 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 123 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h138 : i-j ≤ 138
  · have hj' := Rows40.cornerSplitJ (d:=129) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_129_ok bid31E_high596_ok band31E_129 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 129 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h153 : i-j ≤ 153
  · have hj' := Rows40.cornerSplitJ (d:=139) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_139_ok bid31E_high646_ok band31E_139 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 139 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h157 : i-j ≤ 157
  · have hj' := Rows40.cornerSplitJ (d:=154) (t:=165) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_154_ok bid31E_high646_ok band31E_154 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 154 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=158) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_158_ok bid31E_high733_ok band31E_158 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 158 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
private def bid30E_brief47_31_24 : Gain.Quote := {brief47_31_24 with k := 30}
private theorem bid30E_brief47_31_24_ok : Gain.Good bid30E_brief47_31_24 :=
  limit_quote brief47_31_24_ok (k:=30) (by decide)
private def grid30E_71 : Gain.Early.Band := ⟨71,31,5146,3110,0⟩
private theorem grid30E_71_ok : Gain.Early.Rows40Advanced.Raised grid30E_71 := by rwk
private theorem band30E_71 :
    Gain.Rows60Rapid.FirstGrid.Region grid30E_71 bid30E_brief47_31_24 30 21025 24275 85 := by rwk
private theorem band30E_86 :
    Gain.Rows34Thirty.Region bid30E_brief47_31_24 30 21050 24275 103 := by rwk
private def bid30E_lower49_30 : Gain.Quote := {lower49_30 with k := 30}
private theorem bid30E_lower49_30_ok : Gain.Good bid30E_lower49_30 :=
  limit_quote lower49_30_ok (k:=30) (by decide)
private theorem band30E_104 :
    Gain.Rows34Thirty.Region bid30E_lower49_30 30 21450 24275 113 := by rwk
private def bid30E_high991 : Gain.Quote := {high991 with k := 30}
private theorem bid30E_high991_ok : Gain.Good bid30E_high991 :=
  limit_quote high991_ok (k:=30) (by decide)
private theorem band30E_114 :
    Gain.Rows34Thirty.Region bid30E_high991 30 21675 24275 127 := by rwk
private def bid30E_high596 : Gain.Quote := {high596 with k := 30}
private theorem bid30E_high596_ok : Gain.Good bid30E_high596 :=
  limit_quote high596_ok (k:=30) (by decide)
private theorem band30E_128 :
    Gain.Rows34Thirty.Region bid30E_high596 30 21975 24275 136 := by rwk
private def bid30E_lower60_30 : Gain.Quote := {lower60_30 with k := 30}
private theorem bid30E_lower60_30_ok : Gain.Good bid30E_lower60_30 :=
  limit_quote lower60_30_ok (k:=30) (by decide)
private theorem band30E_137 :
    Gain.Rows34Thirty.Region bid30E_lower60_30 30 22200 24275 147 := by rwk
private def bid30E_lower65_30 : Gain.Quote := {lower65_30 with k := 30}
private theorem bid30E_lower65_30_ok : Gain.Good bid30E_lower65_30 :=
  limit_quote lower65_30_ok (k:=30) (by decide)
private theorem band30E_148 :
    Gain.Rows34Thirty.Region bid30E_lower65_30 30 22450 24275 158 := by rwk
private def bid30E_high733 : Gain.Quote := {high733 with k := 30}
private theorem bid30E_high733_ok : Gain.Good bid30E_high733 :=
  limit_quote high733_ok (k:=30) (by decide)
private theorem band30E_159 :
    Gain.Rows34Thirty.Region bid30E_high733 30 22700 24275 161 := by rwk

theorem range30E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 940 ≤ spanGap i j)
    (hk : 30 ≤ k) (hK : k ≤ 30) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 71 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=31) (J:=148) (Z:=71) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 161 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h85 : i-j ≤ 85
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30E_71_ok bid30E_brief47_31_24_ok band30E_71 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 71 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h103 : i-j ≤ 103
  · have hj' := Rows40.cornerSplitJ (d:=86) (t:=102) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_brief47_31_24_ok band30E_86 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h113 : i-j ≤ 113
  · have hj' := Rows40.cornerSplitJ (d:=104) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_lower49_30_ok band30E_104 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=114) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_high991_ok band30E_114 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h136 : i-j ≤ 136
  · have hj' := Rows40.cornerSplitJ (d:=128) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_high596_ok band30E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h147 : i-j ≤ 147
  · have hj' := Rows40.cornerSplitJ (d:=137) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_lower60_30_ok band30E_137 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h158 : i-j ≤ 158
  · have hj' := Rows40.cornerSplitJ (d:=148) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_lower65_30_ok band30E_148 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := Rows40.cornerSplitJ (d:=159) (t:=168) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows34Thirty.reject hp bid30E_high733_ok band30E_159 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid29E_brief47_31_24 : Gain.Quote := {brief47_31_24 with k := 29}
private theorem bid29E_brief47_31_24_ok : Gain.Good bid29E_brief47_31_24 :=
  limit_quote brief47_31_24_ok (k:=29) (by decide)
private def grid29E_72 : Gain.Early.Band := ⟨72,30,5190,3083,0⟩
private theorem grid29E_72_ok : Gain.Early.Rows40Advanced.Raised grid29E_72 := by rwk
private theorem band29E_72 :
    Gain.Rows60Rapid.FirstGrid.Region grid29E_72 bid29E_brief47_31_24 29 21025 24275 81 := by rwk
private def grid29E_82 : Gain.Early.Band := ⟨82,30,5441,2941,0⟩
private theorem grid29E_82_ok : Gain.Early.Rows40Advanced.Raised grid29E_82 := by rwk
private theorem band29E_82 :
    Gain.Rows60Rapid.FirstGrid.Region grid29E_82 bid29E_brief47_31_24 29 21025 24275 83 := by rwk
private theorem band29E_84 :
    Gain.Rows34Broad.Region bid29E_brief47_31_24 29 21025 24275 102 := by rwk
private def bid29E_lower48_30 : Gain.Quote := {lower48_30 with k := 29}
private theorem bid29E_lower48_30_ok : Gain.Good bid29E_lower48_30 :=
  limit_quote lower48_30_ok (k:=29) (by decide)
private theorem band29E_103 :
    Gain.Rows40LowCost.Region bid29E_lower48_30 29 21375 24275 108 := by rwk
private def bid29E_lower51_29 : Gain.Quote := {lower51_29 with k := 29}
private theorem bid29E_lower51_29_ok : Gain.Good bid29E_lower51_29 :=
  limit_quote lower51_29_ok (k:=29) (by decide)
private theorem band29E_109 :
    Gain.Rows40LowCost.Region bid29E_lower51_29 29 21525 24275 121 := by rwk
private def bid29E_high991 : Gain.Quote := {high991 with k := 29}
private theorem bid29E_high991_ok : Gain.Good bid29E_high991 :=
  limit_quote high991_ok (k:=29) (by decide)
private theorem band29E_122 :
    Gain.Rows40LowCost.Region bid29E_high991 29 21800 24275 127 := by rwk
private def bid29E_high589 : Gain.Quote := {high589 with k := 29}
private theorem bid29E_high589_ok : Gain.Good bid29E_high589 :=
  limit_quote high589_ok (k:=29) (by decide)
private theorem band29E_128 :
    Gain.Rows40LowCost.Region bid29E_high589 29 21950 24275 144 := by rwk
private def bid29E_lower65_30 : Gain.Quote := {lower65_30 with k := 29}
private theorem bid29E_lower65_30_ok : Gain.Good bid29E_lower65_30 :=
  limit_quote lower65_30_ok (k:=29) (by decide)
private theorem band29E_145 :
    Gain.Rows40LowCost.Region bid29E_lower65_30 29 22350 24275 157 := by rwk
private def bid29E_high709 : Gain.Quote := {high709 with k := 29}
private theorem bid29E_high709_ok : Gain.Good bid29E_high709 :=
  limit_quote high709_ok (k:=29) (by decide)
private theorem band29E_158 :
    Gain.Rows40LowCost.Region bid29E_high709 29 22650 24275 162 := by rwk

theorem range29E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 940 ≤ spanGap i j)
    (hk : 29 ≤ k) (hK : k ≤ 29) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 72 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=30) (J:=147) (Z:=72) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 162 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h81 : i-j ≤ 81
  · have hj' := Rows40.cornerSplitJ (d:=72) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29E_72_ok bid29E_brief47_31_24_ok band29E_72 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 72 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=82) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29E_82_ok bid29E_brief47_31_24_ok band29E_82 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 82 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Broad.reject hp bid29E_brief47_31_24_ok band29E_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := Rows40.cornerSplitJ (d:=103) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_lower48_30_ok band29E_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h121 : i-j ≤ 121
  · have hj' := Rows40.cornerSplitJ (d:=109) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_lower51_29_ok band29E_109 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=122) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_high991_ok band29E_122 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h144 : i-j ≤ 144
  · have hj' := Rows40.cornerSplitJ (d:=128) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_high589_ok band29E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h157 : i-j ≤ 157
  · have hj' := Rows40.cornerSplitJ (d:=145) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_lower65_30_ok band29E_145 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := Rows40.cornerSplitJ (d:=158) (t:=166) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid29E_high709_ok band29E_158 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below29 : Below 34 29 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below32 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread940 hp hr hs hS hk hu hn
  by_cases h31 : 31 ≤ k
  · exact range31E hp hs hS hj hJ hg h31 (by omega) hd hc hn
  by_cases h30 : 30 ≤ k
  · exact range30E hp hs hS hj hJ hg h30 (by omega) hd hc hn
  exact range29E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual29 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.29 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (29:ℕ))
    below29 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end
end

/- Source module: V14NewRapidRows34Upper27 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows34
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine FineGate.Force.Curved.CutBills
set_option maxHeartbeats 70000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {m L β ξ c y w a r q u : ℝ}

private theorem cell960_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 107) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 205 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 99 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=145) (U:=180) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=181) (U:=200) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=201) (U:=205) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_108 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 108 ≤ j) (hJ : j ≤ 111) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨34,2,39,2,45,3⟩ 34 108 := by decide +kernel
  have hU : i ≤ 213 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 103 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=145) (U:=183) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=184) (U:=204) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu211 : i ≤ 211
  · exact press (l:=205) (U:=211) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=212) (U:=213) (K:=28) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_112 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 112 ≤ j) (hJ : j ≤ 117) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨35,2,40,2,46,3⟩ 34 112 := by decide +kernel
  have hU : i ≤ 215 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 99 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu184 : i ≤ 184
  · exact press (l:=145) (U:=184) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=185) (U:=205) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu212 : i ≤ 212
  · exact press (l:=206) (U:=212) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu214 : i ≤ 214
  · exact press (l:=213) (U:=214) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=215) (U:=215) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 118 ≤ j) (hJ : j ≤ 122) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,42,2,47,3⟩ 34 118 := by decide +kernel
  have hU : i ≤ 216 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 95 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu185 : i ≤ 185
  · exact press (l:=145) (U:=185) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu206 : i ≤ 206
  · exact press (l:=186) (U:=206) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu213 : i ≤ 213
  · exact press (l:=207) (U:=213) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu215 : i ≤ 215
  · exact press (l:=214) (U:=215) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=216) (U:=216) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_123 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 123 ≤ j) (hJ : j ≤ 127) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,43,2,48,3⟩ 34 123 := by decide +kernel
  have hU : i ≤ 217 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu186 : i ≤ 186
  · exact press (l:=145) (U:=186) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu208 : i ≤ 208
  · exact press (l:=187) (U:=208) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu215 : i ≤ 215
  · exact press (l:=209) (U:=215) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=216) (U:=217) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 128 ≤ j) (hJ : j ≤ 132) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,1,44,2,50,2⟩ 34 128 := by decide +kernel
  have hU : i ≤ 218 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 87 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu186 : i ≤ 186
  · exact press (l:=145) (U:=186) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu209 : i ≤ 209
  · exact press (l:=187) (U:=209) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu216 : i ≤ 216
  · exact press (l:=210) (U:=216) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=217) (U:=218) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 133 ≤ j) (hJ : j ≤ 145) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,2⟩ 34 133 := by decide +kernel
  have hU : i ≤ 221 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu188 : i ≤ 188
  · exact press (l:=145) (U:=188) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu211 : i ≤ 211
  · exact press (l:=189) (U:=211) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu218 : i ≤ 218
  · exact press (l:=212) (U:=218) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu220 : i ≤ 220
  · exact press (l:=219) (U:=220) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=221) (U:=221) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_146 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 146 ≤ j) (hJ : j ≤ 159) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,2⟩ 34 146 := by decide +kernel
  have hU : i ≤ 223 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu194 : i ≤ 194
  · exact press (l:=150) (U:=194) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu216 : i ≤ 216
  · exact press (l:=195) (U:=216) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu222 : i ≤ 222
  · exact press (l:=217) (U:=222) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=223) (U:=223) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_160 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 160 ≤ j) (hJ : j ≤ 174) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨46,2,51,2,57,3⟩ 34 160 := by decide +kernel
  have hU : i ≤ 226 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 53 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu205 : i ≤ 205
  · exact press (l:=164) (U:=205) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu222 : i ≤ 222
  · exact press (l:=206) (U:=222) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=223) (U:=226) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_175 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 175 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨49,2,54,3,60,3⟩ 34 175 := by decide +kernel
  have hU : i ≤ 228 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 48 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu215 : i ≤ 215
  · exact press (l:=179) (U:=215) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu227 : i ≤ 227
  · exact press (l:=216) (U:=227) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=228) (U:=228) (K:=29) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread960 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 27 ≤ k) (hK : k < 29) (hn : Necessary p false s i j k m L β ξ c y w) :
    960 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h107 : j ≤ 107
  · exact cell960_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h111 : j ≤ 111
  · exact cell960_108 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact cell960_112 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h122 : j ≤ 122
  · exact cell960_118 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact cell960_123 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact cell960_128 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h145 : j ≤ 145
  · exact cell960_133 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h159 : j ≤ 159
  · exact cell960_146 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h174 : j ≤ 174
  · exact cell960_160 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell960_175 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows34
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine FineGate.Force.Curved.CutBills
set_option maxHeartbeats 70000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {m L β ξ c y w a r q u : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack Gain.Rows34Pack
private def bid28E_lower48_28 : Gain.Quote := {lower48_28 with k := 28}
private theorem bid28E_lower48_28_ok : Gain.Good bid28E_lower48_28 :=
  limit_quote lower48_28_ok (k:=28) (by decide)
private def grid28E_75 : Gain.Early.Band := ⟨75,29,5278,3032,0⟩
private theorem grid28E_75_ok : Gain.Early.Rows40Advanced.Raised grid28E_75 := by rwk
private theorem band28E_75 :
    Gain.Rows60Rapid.FirstGrid.Region grid28E_75 bid28E_lower48_28 28 21025 24275 83 := by rwk
private theorem band28E_84 :
    Gain.Rows34Broad.Region bid28E_lower48_28 28 21025 24275 105 := by rwk
private def bid28E_lower49_30 : Gain.Quote := {lower49_30 with k := 28}
private theorem bid28E_lower49_30_ok : Gain.Good bid28E_lower49_30 :=
  limit_quote lower49_30_ok (k:=28) (by decide)
private theorem band28E_106 :
    Gain.Rows40LowCost.Region bid28E_lower49_30 28 21400 24275 106 := by rwk
private def bid28E_brief50_28_28 : Gain.Quote := {brief50_28_28 with k := 28}
private theorem bid28E_brief50_28_28_ok : Gain.Good bid28E_brief50_28_28 :=
  limit_quote brief50_28_28_ok (k:=28) (by decide)
private theorem band28E_107 :
    Gain.Rows40LowCost.Region bid28E_brief50_28_28 28 21425 24275 109 := by rwk
private def bid28E_lower51_29 : Gain.Quote := {lower51_29 with k := 28}
private theorem bid28E_lower51_29_ok : Gain.Good bid28E_lower51_29 :=
  limit_quote lower51_29_ok (k:=28) (by decide)
private theorem band28E_110 :
    Gain.Rows40LowCost.Region bid28E_lower51_29 28 21500 24275 115 := by rwk
private def bid28E_high991 : Gain.Quote := {high991 with k := 28}
private theorem bid28E_high991_ok : Gain.Good bid28E_high991 :=
  limit_quote high991_ok (k:=28) (by decide)
private theorem band28E_116 :
    Gain.Rows40LowCost.Region bid28E_high991 28 21625 24275 120 := by rwk
private def bid28E_high990 : Gain.Quote := {high990 with k := 28}
private theorem bid28E_high990_ok : Gain.Good bid28E_high990 :=
  limit_quote high990_ok (k:=28) (by decide)
private theorem band28E_121 :
    Gain.Rows40LowCost.Region bid28E_high990 28 21750 24275 127 := by rwk
private def bid28E_high589 : Gain.Quote := {high589 with k := 28}
private theorem bid28E_high589_ok : Gain.Good bid28E_high589 :=
  limit_quote high589_ok (k:=28) (by decide)
private theorem band28E_128 :
    Gain.Rows40LowCost.Region bid28E_high589 28 21925 24275 136 := by rwk
private def bid28E_high639 : Gain.Quote := {high639 with k := 28}
private theorem bid28E_high639_ok : Gain.Good bid28E_high639 :=
  limit_quote high639_ok (k:=28) (by decide)
private theorem band28E_137 :
    Gain.Rows40LowCost.Region bid28E_high639 28 22125 24275 146 := by rwk
private def bid28E_lower65_30 : Gain.Quote := {lower65_30 with k := 28}
private theorem bid28E_lower65_30_ok : Gain.Good bid28E_lower65_30 :=
  limit_quote lower65_30_ok (k:=28) (by decide)
private theorem band28E_147 :
    Gain.Rows40LowCost.Region bid28E_lower65_30 28 22350 24275 150 := by rwk
private def bid28E_brief69_28_20 : Gain.Quote := {brief69_28_20 with k := 28}
private theorem bid28E_brief69_28_20_ok : Gain.Good bid28E_brief69_28_20 :=
  limit_quote brief69_28_20_ok (k:=28) (by decide)
private theorem band28E_151 :
    Gain.Rows40LowCost.Region bid28E_brief69_28_20 28 22450 24275 153 := by rwk
private def bid28E_high709 : Gain.Quote := {high709 with k := 28}
private theorem bid28E_high709_ok : Gain.Good bid28E_high709 :=
  limit_quote high709_ok (k:=28) (by decide)
private theorem band28E_154 :
    Gain.Rows40LowCost.Region bid28E_high709 28 22525 24275 163 := by rwk

theorem range28E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 960 ≤ spanGap i j)
    (hk : 28 ≤ k) (hK : k ≤ 28) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 75 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=29) (J:=148) (Z:=75) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 163 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=75) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28E_75_ok bid28E_lower48_28_ok band28E_75 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 75 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Broad.reject hp bid28E_lower48_28_ok band28E_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := Rows40.cornerSplitJ (d:=106) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_lower49_30_ok band28E_106 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := Rows40.cornerSplitJ (d:=107) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_brief50_28_28_ok band28E_107 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h115 : i-j ≤ 115
  · have hj' := Rows40.cornerSplitJ (d:=110) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_lower51_29_ok band28E_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := Rows40.cornerSplitJ (d:=116) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_high991_ok band28E_116 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=121) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_high990_ok band28E_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h136 : i-j ≤ 136
  · have hj' := Rows40.cornerSplitJ (d:=128) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_high589_ok band28E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h146 : i-j ≤ 146
  · have hj' := Rows40.cornerSplitJ (d:=137) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_high639_ok band28E_137 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h150 : i-j ≤ 150
  · have hj' := Rows40.cornerSplitJ (d:=147) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_lower65_30_ok band28E_147 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h153 : i-j ≤ 153
  · have hj' := Rows40.cornerSplitJ (d:=151) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1380 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_brief69_28_20_ok band28E_151 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := Rows40.cornerSplitJ (d:=154) (t:=161) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid28E_high709_ok band28E_154 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid27E_brief48_27_24 : Gain.Quote := {brief48_27_24 with k := 27}
private theorem bid27E_brief48_27_24_ok : Gain.Good bid27E_brief48_27_24 :=
  limit_quote brief48_27_24_ok (k:=27) (by decide)
private def grid27E_76 : Gain.Early.Band := ⟨76,28,5319,3009,0⟩
private theorem grid27E_76_ok : Gain.Early.Rows40Advanced.Raised grid27E_76 := by rwk
private theorem band27E_76 :
    Gain.Rows60Rapid.FirstGrid.Region grid27E_76 bid27E_brief48_27_24 27 21025 24275 81 := by rwk
private def grid27E_82 : Gain.Early.Band := ⟨82,28,5468,2927,0⟩
private theorem grid27E_82_ok : Gain.Early.Rows40Advanced.Raised grid27E_82 := by rwk
private theorem band27E_82 :
    Gain.Rows60Rapid.FirstGrid.Region grid27E_82 bid27E_brief48_27_24 27 21025 24275 82 := by rwk
private def grid27E_83 : Gain.Early.Band := ⟨83,28,5493,2913,0⟩
private theorem grid27E_83_ok : Gain.Early.Rows40Advanced.Raised grid27E_83 := by rwk
private theorem band27E_83 :
    Gain.Rows60Rapid.FirstGrid.Region grid27E_83 bid27E_brief48_27_24 27 21025 24275 83 := by rwk
private theorem band27E_84 :
    Gain.Rows34Broad.Region bid27E_brief48_27_24 27 21025 24275 101 := by rwk
private def bid27E_lower48_28 : Gain.Quote := {lower48_28 with k := 27}
private theorem bid27E_lower48_28_ok : Gain.Good bid27E_lower48_28 :=
  limit_quote lower48_28_ok (k:=27) (by decide)
private theorem band27E_102 :
    Gain.Rows34Small.Region bid27E_lower48_28 27 21275 24275 106 := by rwk
private def bid27E_lower49_27 : Gain.Quote := {lower49_27 with k := 27}
private theorem bid27E_lower49_27_ok : Gain.Good bid27E_lower49_27 :=
  limit_quote lower49_27_ok (k:=27) (by decide)
private theorem band27E_107 :
    Gain.Rows34Small.Region bid27E_lower49_27 27 21375 24275 111 := by rwk
private def bid27E_lower51_29 : Gain.Quote := {lower51_29 with k := 27}
private theorem bid27E_lower51_29_ok : Gain.Good bid27E_lower51_29 :=
  limit_quote lower51_29_ok (k:=27) (by decide)
private theorem band27E_112 :
    Gain.Rows34Small.Region bid27E_lower51_29 27 21500 24275 114 := by rwk
private def bid27E_lower52_27 : Gain.Quote := {lower52_27 with k := 27}
private theorem bid27E_lower52_27_ok : Gain.Good bid27E_lower52_27 :=
  limit_quote lower52_27_ok (k:=27) (by decide)
private theorem band27E_115 :
    Gain.Rows34Small.Region bid27E_lower52_27 27 21575 24275 122 := by rwk
private def bid27E_high990 : Gain.Quote := {high990 with k := 27}
private theorem bid27E_high990_ok : Gain.Good bid27E_high990 :=
  limit_quote high990_ok (k:=27) (by decide)
private theorem band27E_123 :
    Gain.Rows34Small.Region bid27E_high990 27 21750 24275 127 := by rwk
private def bid27E_high589 : Gain.Quote := {high589 with k := 27}
private theorem bid27E_high589_ok : Gain.Good bid27E_high589 :=
  limit_quote high589_ok (k:=27) (by decide)
private theorem band27E_128 :
    Gain.Rows34Small.Region bid27E_high589 27 21875 24275 137 := by rwk
private def bid27E_high639 : Gain.Quote := {high639 with k := 27}
private theorem bid27E_high639_ok : Gain.Good bid27E_high639 :=
  limit_quote high639_ok (k:=27) (by decide)
private theorem band27E_138 :
    Gain.Rows34Small.Region bid27E_high639 27 22125 24275 148 := by rwk
private def bid27E_high992 : Gain.Quote := {high992 with k := 27}
private theorem bid27E_high992_ok : Gain.Good bid27E_high992 :=
  limit_quote high992_ok (k:=27) (by decide)
private theorem band27E_149 :
    Gain.Rows34Small.Region bid27E_high992 27 22375 24275 165 := by rwk

theorem range27E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 960 ≤ spanGap i j)
    (hk : 27 ≤ k) (hK : k ≤ 27) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 76 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=28) (J:=147) (Z:=76) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 165 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h81 : i-j ≤ 81
  · have hj' := Rows40.cornerSplitJ (d:=76) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27E_76_ok bid27E_brief48_27_24_ok band27E_76 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 76 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=82) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27E_82_ok bid27E_brief48_27_24_ok band27E_82 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 82 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27E_83_ok bid27E_brief48_27_24_ok band27E_83 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 83 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h101 : i-j ≤ 101
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Broad.reject hp bid27E_brief48_27_24_ok band27E_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := Rows40.cornerSplitJ (d:=102) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_lower48_28_ok band27E_102 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h111 : i-j ≤ 111
  · have hj' := Rows40.cornerSplitJ (d:=107) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_lower49_27_ok band27E_107 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := Rows40.cornerSplitJ (d:=112) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_lower51_29_ok band27E_112 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h122 : i-j ≤ 122
  · have hj' := Rows40.cornerSplitJ (d:=115) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_lower52_27_ok band27E_115 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=123) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_high990_ok band27E_123 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h137 : i-j ≤ 137
  · have hj' := Rows40.cornerSplitJ (d:=128) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_high589_ok band27E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h148 : i-j ≤ 148
  · have hj' := Rows40.cornerSplitJ (d:=138) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_high639_ok band27E_138 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := Rows40.cornerSplitJ (d:=149) (t:=155) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1360 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows34Small.reject hp bid27E_high992_ok band27E_149 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below27 : Below 34 27 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below29 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread960 hp hr hs hS hk hu hn
  by_cases h28 : 28 ≤ k
  · exact range28E hp hs hS hj hJ hg h28 (by omega) hd hc hn
  exact range27E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual27 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.27 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (27:ℕ))
    below27 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end
end

/- Source module: V14NewRapidRowsLowerBands_T -/
@[expose] public section

/- Bands -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial45_27_27


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial45_27_27
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial45_28_29


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial45_28_29
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial46_27_27


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial46_27_27
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial46_28_29


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial46_28_29
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Bands {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def trial45_27_27 : Quote := ⟨45,27,27,1429622665712490752,235466023505406658,680,358,67,103283393593330679808⟩
theorem trial45_27_27_ok : Good trial45_27_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Bands (q:=trial45_27_27) (h:=635) (by decide +kernel) Acc.RowsLowerOrders.trial45_27_27.trialOK_here Acc.RowsLowerOrders.trial45_27_27.pricing⟩

def trial45_28_29 : Quote := ⟨45,28,29,1337388945343942912,235148094801558076,690,350,69,84561290617129172992⟩
theorem trial45_28_29_ok : Good trial45_28_29 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Bands (q:=trial45_28_29) (h:=645) (by decide +kernel) Acc.RowsLowerOrders.trial45_28_29.trialOK_here Acc.RowsLowerOrders.trial45_28_29.pricing⟩

def trial46_27_27 : Quote := ⟨46,27,27,1383505805528216832,226826968066428467,674,358,66,103283393593330679808⟩
theorem trial46_27_27_ok : Good trial46_27_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Bands (q:=trial46_27_27) (h:=630) (by decide +kernel) Acc.RowsLowerOrders.trial46_27_27.trialOK_here Acc.RowsLowerOrders.trial46_27_27.pricing⟩

def trial46_28_29 : Quote := ⟨46,28,29,1291272085159668992,226674379175153181,684,350,68,84561290617129172992⟩
theorem trial46_28_29_ok : Good trial46_28_29 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Bands (q:=trial46_28_29) (h:=640) (by decide +kernel) Acc.RowsLowerOrders.trial46_28_29.trialOK_here Acc.RowsLowerOrders.trial46_28_29.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {s i j : ℕ}

private theorem radius_next_step_Bands {r s j : ℕ} (h : ¬radius s j ≤ 25*r) :
    25*(r+1) ≤ radius s j := by
  unfold radius at h ⊢
  omega

private def b27x58 : Policy := ⟨58,28,12800,32,1250,974,704⟩
private theorem b27x58_facts : Facts b27x58 := facts (validF_ok (by decide +kernel))
private theorem b27x58_15725 : Region b27x58 trial45_28_29 27 15725 18400 67 := regF_ok (by decide +kernel)
private theorem b27x58_18425 : Region b27x58 trial45_27_27 27 18425 24275 67 := regF_ok (by decide +kernel)

private theorem b27x58_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 67)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18400 : radius s j ≤ 18400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x58_facts trial45_28_29_ok b27x58_15725 (by decide +kernel) hii hi
      hr hx18400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x58_facts trial45_27_27_ok b27x58_18425 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=736) hx18400) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x68 : Policy := ⟨68,28,12800,46,1250,1422,1012⟩
private theorem b27x68_facts : Facts b27x68 := facts (validF_ok (by decide +kernel))
private theorem b27x68_15725 : Region b27x68 trial45_27_27 27 15725 16475 81 := regF_ok (by decide +kernel)
private theorem b27x68_16500 : Region b27x68 trial45_27_27 27 16500 18600 81 := regF_ok (by decide +kernel)
private theorem b27x68_18625 : Region b27x68 trial45_27_27 27 18625 24275 81 := regF_ok (by decide +kernel)

private theorem b27x68_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 68 ≤ i-j) (hD : i-j ≤ 81)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16475 : radius s j ≤ 16475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x68_facts trial45_27_27_ok b27x68_15725 (by decide +kernel) hii hi
      hr hx16475
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18600 : radius s j ≤ 18600
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x68_facts trial45_27_27_ok b27x68_16500 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=659) hx16475) hx18600
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x68_facts trial45_27_27_ok b27x68_18625 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=744) hx18600) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x82 : Policy := ⟨82,28,12800,67,1250,2094,1474⟩
private theorem b27x82_facts : Facts b27x82 := facts (validF_ok (by decide +kernel))
private theorem b27x82_15725 : Region b27x82 trial45_27_27 27 15725 16425 91 := regF_ok (by decide +kernel)
private theorem b27x82_16450 : Region b27x82 trial45_27_27 27 16450 18025 91 := regF_ok (by decide +kernel)
private theorem b27x82_18050 : Region b27x82 trial45_27_27 27 18050 21700 91 := regF_ok (by decide +kernel)
private theorem b27x82_21725 : Region b27x82 trial45_27_27 27 21725 24275 91 := regF_ok (by decide +kernel)

private theorem b27x82_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 82 ≤ i-j) (hD : i-j ≤ 91)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16425 : radius s j ≤ 16425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x82_facts trial45_27_27_ok b27x82_15725 (by decide +kernel) hii hi
      hr hx16425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18025 : radius s j ≤ 18025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x82_facts trial45_27_27_ok b27x82_16450 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=657) hx16425) hx18025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21700 : radius s j ≤ 21700
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x82_facts trial45_27_27_ok b27x82_18050 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=721) hx18025) hx21700
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x82_facts trial45_27_27_ok b27x82_21725 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=868) hx21700) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x92 : Policy := ⟨92,28,12800,78,1250,2446,1716⟩
private theorem b27x92_facts : Facts b27x92 := facts (validF_ok (by decide +kernel))
private theorem b27x92_15725 : Region b27x92 trial45_27_27 27 15725 15800 96 := regF_ok (by decide +kernel)
private theorem b27x92_15825 : Region b27x92 trial45_27_27 27 15825 15975 96 := regF_ok (by decide +kernel)
private theorem b27x92_16000 : Region b27x92 trial45_27_27 27 16000 16325 96 := regF_ok (by decide +kernel)
private theorem b27x92_16350 : Region b27x92 trial45_27_27 27 16350 16975 96 := regF_ok (by decide +kernel)
private theorem b27x92_17000 : Region b27x92 trial45_27_27 27 17000 18225 96 := regF_ok (by decide +kernel)
private theorem b27x92_18250 : Region b27x92 trial45_27_27 27 18250 20625 96 := regF_ok (by decide +kernel)
private theorem b27x92_20650 : Region b27x92 trial45_27_27 27 20650 24275 96 := regF_ok (by decide +kernel)

private theorem b27x92_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 92 ≤ i-j) (hD : i-j ≤ 96)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx15800 : radius s j ≤ 15800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_15725 (by decide +kernel) hii hi
      hr hx15800
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx15975 : radius s j ≤ 15975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_15825 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=632) hx15800) hx15975
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16325 : radius s j ≤ 16325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_16000 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=639) hx15975) hx16325
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16975 : radius s j ≤ 16975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_16350 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=653) hx16325) hx16975
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18225 : radius s j ≤ 18225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_17000 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=679) hx16975) hx18225
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20625 : radius s j ≤ 20625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_18250 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=729) hx18225) hx20625
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_20650 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=825) hx20625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x97 : Policy := ⟨97,28,12800,84,1250,2638,1848⟩
private theorem b27x97_facts : Facts b27x97 := facts (validF_ok (by decide +kernel))
private theorem b27x97_15725 : Region b27x97 trial46_27_27 27 15725 16125 100 := regF_ok (by decide +kernel)
private theorem b27x97_16150 : Region b27x97 trial46_27_27 27 16150 16950 100 := regF_ok (by decide +kernel)
private theorem b27x97_16975 : Region b27x97 trial46_27_27 27 16975 18475 100 := regF_ok (by decide +kernel)
private theorem b27x97_18500 : Region b27x97 trial46_27_27 27 18500 21325 100 := regF_ok (by decide +kernel)
private theorem b27x97_21350 : Region b27x97 trial46_27_27 27 21350 24275 100 := regF_ok (by decide +kernel)

private theorem b27x97_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 97 ≤ i-j) (hD : i-j ≤ 100)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16125 : radius s j ≤ 16125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_15725 (by decide +kernel) hii hi
      hr hx16125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16950 : radius s j ≤ 16950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_16150 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=645) hx16125) hx16950
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18475 : radius s j ≤ 18475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_16975 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=678) hx16950) hx18475
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21325 : radius s j ≤ 21325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_18500 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=739) hx18475) hx21325
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_21350 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=853) hx21325) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x101 : Policy := ⟨101,28,12800,88,1250,2766,1936⟩
private theorem b27x101_facts : Facts b27x101 := facts (validF_ok (by decide +kernel))
private theorem b27x101_15750 : Region b27x101 brief48_27_24 27 15750 18550 102 := regF_ok (by decide +kernel)
private theorem b27x101_18575 : Region b27x101 brief48_27_24 27 18575 24275 102 := regF_ok (by decide +kernel)

private theorem b27x101_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 101 ≤ i-j) (hD : i-j ≤ 102)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15750 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18550 : radius s j ≤ 18550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x101_facts brief48_27_24_ok b27x101_15750 (by decide +kernel) hii hi
      hr hx18550
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x101_facts brief48_27_24_ok b27x101_18575 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=742) hx18550) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x103 : Policy := ⟨103,28,12800,90,1250,2830,1980⟩
private theorem b27x103_facts : Facts b27x103 := facts (validF_ok (by decide +kernel))
private theorem b27x103_15800 : Region b27x103 lower49_27 27 15800 16925 109 := regF_ok (by decide +kernel)
private theorem b27x103_16950 : Region b27x103 lower49_27 27 16950 19825 109 := regF_ok (by decide +kernel)
private theorem b27x103_19850 : Region b27x103 lower49_27 27 19850 24275 109 := regF_ok (by decide +kernel)

private theorem b27x103_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 103 ≤ i-j) (hD : i-j ≤ 109)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 112 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 112 by omega) (show j+1 ≤ 112 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15800 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16925 : radius s j ≤ 16925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x103_facts lower49_27_ok b27x103_15800 (by decide +kernel) hii hi
      hr hx16925
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19825 : radius s j ≤ 19825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x103_facts lower49_27_ok b27x103_16950 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=677) hx16925) hx19825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x103_facts lower49_27_ok b27x103_19850 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=793) hx19825) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x110 : Policy := ⟨110,28,12800,98,1250,3086,2156⟩
private theorem b27x110_facts : Facts b27x110 := facts (validF_ok (by decide +kernel))
private theorem b27x110_15950 : Region b27x110 lower52_27 27 15950 17075 120 := regF_ok (by decide +kernel)
private theorem b27x110_17100 : Region b27x110 lower52_27 27 17100 19900 120 := regF_ok (by decide +kernel)
private theorem b27x110_19925 : Region b27x110 lower52_27 27 19925 24275 120 := regF_ok (by decide +kernel)

private theorem b27x110_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 110 ≤ i-j) (hD : i-j ≤ 120)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 118 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 118 by omega) (show j+1 ≤ 118 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15950 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17075 : radius s j ≤ 17075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x110_facts lower52_27_ok b27x110_15950 (by decide +kernel) hii hi
      hr hx17075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19900 : radius s j ≤ 19900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x110_facts lower52_27_ok b27x110_17100 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=683) hx17075) hx19900
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x110_facts lower52_27_ok b27x110_19925 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=796) hx19900) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x121 : Policy := ⟨121,28,12800,111,1250,3502,2442⟩
private theorem b27x121_facts : Facts b27x121 := facts (validF_ok (by decide +kernel))
private theorem b27x121_16225 : Region b27x121 high579 27 16225 20025 127 := regF_ok (by decide +kernel)
private theorem b27x121_20050 : Region b27x121 high579 27 20050 24275 127 := regF_ok (by decide +kernel)

private theorem b27x121_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 121 ≤ i-j) (hD : i-j ≤ 127)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 129 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 129 by omega) (show j+1 ≤ 129 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16225 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx20025 : radius s j ≤ 20025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x121_facts high579_ok b27x121_16225 (by decide +kernel) hii hi
      hr hx20025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x121_facts high579_ok b27x121_20050 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=801) hx20025) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x128 : Policy := ⟨128,28,12800,119,1250,3758,2618⟩
private theorem b27x128_facts : Facts b27x128 := facts (validF_ok (by decide +kernel))
private theorem b27x128_16375 : Region b27x128 lower60_30 27 16375 18225 138 := regF_ok (by decide +kernel)
private theorem b27x128_18250 : Region b27x128 lower60_30 27 18250 22525 138 := regF_ok (by decide +kernel)
private theorem b27x128_22550 : Region b27x128 high589 27 22550 24275 138 := regF_ok (by decide +kernel)

private theorem b27x128_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 128 ≤ i-j) (hD : i-j ≤ 138)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 135 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 135 by omega) (show j+1 ≤ 135 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16375 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18225 : radius s j ≤ 18225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x128_facts lower60_30_ok b27x128_16375 (by decide +kernel) hii hi
      hr hx18225
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx22525 : radius s j ≤ 22525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x128_facts lower60_30_ok b27x128_18250 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=729) hx18225) hx22525
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x128_facts high589_ok b27x128_22550 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=901) hx22525) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x139 : Policy := ⟨139,28,12800,131,1250,4142,2882⟩
private theorem b27x139_facts : Facts b27x139 := facts (validF_ok (by decide +kernel))
private theorem b27x139_16650 : Region b27x139 lower65_30 27 16650 20000 146 := regF_ok (by decide +kernel)
private theorem b27x139_20025 : Region b27x139 high639 27 20025 24275 146 := regF_ok (by decide +kernel)

private theorem b27x139_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 139 ≤ i-j) (hD : i-j ≤ 146)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 146 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 146 by omega) (show j+1 ≤ 146 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16650 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx20000 : radius s j ≤ 20000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x139_facts lower65_30_ok b27x139_16650 (by decide +kernel) hii hi
      hr hx20000
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x139_facts high639_ok b27x139_20025 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=800) hx20000) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x147 : Policy := ⟨147,28,12800,140,1250,4430,3080⟩
private theorem b27x147_facts : Facts b27x147 := facts (validF_ok (by decide +kernel))
private theorem b27x147_16825 : Region b27x147 high992 27 16825 17475 165 := regF_ok (by decide +kernel)
private theorem b27x147_17500 : Region b27x147 high992 27 17500 19225 165 := regF_ok (by decide +kernel)
private theorem b27x147_19250 : Region b27x147 high992 27 19250 24275 165 := regF_ok (by decide +kernel)

private theorem b27x147_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 147 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 153 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 153 by omega) (show j+1 ≤ 153 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16825 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17475 : radius s j ≤ 17475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x147_facts high992_ok b27x147_16825 (by decide +kernel) hii hi
      hr hx17475
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19225 : radius s j ≤ 19225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x147_facts high992_ok b27x147_17500 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=699) hx17475) hx19225
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x147_facts high992_ok b27x147_19250 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=769) hx19225) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid27 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  by_cases h67 : i-j ≤ 67
  · exact b27x58_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h81 : i-j ≤ 81
  · exact b27x68_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h91 : i-j ≤ 91
  · exact b27x82_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h96 : i-j ≤ 96
  · exact b27x92_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h100 : i-j ≤ 100
  · exact b27x97_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h102 : i-j ≤ 102
  · exact b27x101_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h109 : i-j ≤ 109
  · exact b27x103_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h120 : i-j ≤ 120
  · exact b27x110_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h127 : i-j ≤ 127
  · exact b27x121_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h138 : i-j ≤ 138
  · exact b27x128_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h146 : i-j ≤ 146
  · exact b27x139_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b27x147_reject hp hs hS hj hJ (by omega) (by omega) hm hn


private def b28x58 : Policy := ⟨58,29,11600,33,1380,907,627⟩
private theorem b28x58_facts : Facts b28x58 := facts (validF_ok (by decide +kernel))
private theorem b28x58_15725 : Region b28x58 trial45_28_29 28 15725 19200 67 := regF_ok (by decide +kernel)
private theorem b28x58_19225 : Region b28x58 trial45_28_29 28 19225 24275 67 := regF_ok (by decide +kernel)

private theorem b28x58_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 67)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx19200 : radius s j ≤ 19200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x58_facts trial45_28_29_ok b28x58_15725 (by decide +kernel) hii hi
      hr hx19200
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x58_facts trial45_28_29_ok b28x58_19225 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=768) hx19200) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x68 : Policy := ⟨68,29,11600,50,1380,1400,950⟩
private theorem b28x68_facts : Facts b28x68 := facts (validF_ok (by decide +kernel))
private theorem b28x68_15725 : Region b28x68 trial45_28_29 28 15725 16550 83 := regF_ok (by decide +kernel)
private theorem b28x68_16575 : Region b28x68 trial45_28_29 28 16575 18775 83 := regF_ok (by decide +kernel)
private theorem b28x68_18800 : Region b28x68 trial45_28_29 28 18800 24275 83 := regF_ok (by decide +kernel)

private theorem b28x68_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 68 ≤ i-j) (hD : i-j ≤ 83)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16550 : radius s j ≤ 16550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x68_facts trial45_28_29_ok b28x68_15725 (by decide +kernel) hii hi
      hr hx16550
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18775 : radius s j ≤ 18775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x68_facts trial45_28_29_ok b28x68_16575 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=662) hx16550) hx18775
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x68_facts trial45_28_29_ok b28x68_18800 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=751) hx18775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x84 : Policy := ⟨84,29,11600,80,1380,2270,1520⟩
private theorem b28x84_facts : Facts b28x84 := facts (validF_ok (by decide +kernel))
private theorem b28x84_15725 : Region b28x84 trial45_28_29 28 15725 16050 95 := regF_ok (by decide +kernel)
private theorem b28x84_16075 : Region b28x84 trial45_28_29 28 16075 16725 95 := regF_ok (by decide +kernel)
private theorem b28x84_16750 : Region b28x84 trial45_28_29 28 16750 18075 95 := regF_ok (by decide +kernel)
private theorem b28x84_18100 : Region b28x84 trial45_28_29 28 18100 20775 95 := regF_ok (by decide +kernel)
private theorem b28x84_20800 : Region b28x84 trial45_28_29 28 20800 24275 95 := regF_ok (by decide +kernel)

private theorem b28x84_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 84 ≤ i-j) (hD : i-j ≤ 95)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16050 : radius s j ≤ 16050
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_15725 (by decide +kernel) hii hi
      hr hx16050
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16725 : radius s j ≤ 16725
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_16075 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=642) hx16050) hx16725
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18075 : radius s j ≤ 18075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_16750 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=669) hx16725) hx18075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20775 : radius s j ≤ 20775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_18100 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=723) hx18075) hx20775
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_20800 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=831) hx20775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x96 : Policy := ⟨96,29,11600,96,1380,2734,1824⟩
private theorem b28x96_facts : Facts b28x96 := facts (validF_ok (by decide +kernel))
private theorem b28x96_15725 : Region b28x96 trial46_28_29 28 15725 17100 99 := regF_ok (by decide +kernel)
private theorem b28x96_17125 : Region b28x96 trial46_28_29 28 17125 19800 99 := regF_ok (by decide +kernel)
private theorem b28x96_19825 : Region b28x96 trial46_28_29 28 19825 24275 99 := regF_ok (by decide +kernel)

private theorem b28x96_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 96 ≤ i-j) (hD : i-j ≤ 99)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17100 : radius s j ≤ 17100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x96_facts trial46_28_29_ok b28x96_15725 (by decide +kernel) hii hi
      hr hx17100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19800 : radius s j ≤ 19800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x96_facts trial46_28_29_ok b28x96_17125 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=684) hx17100) hx19800
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x96_facts trial46_28_29_ok b28x96_19825 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=792) hx19800) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x100 : Policy := ⟨100,29,11600,101,1380,2879,1919⟩
private theorem b28x100_facts : Facts b28x100 := facts (validF_ok (by decide +kernel))
private theorem b28x100_15775 : Region b28x100 lower48_28 28 15775 17075 106 := regF_ok (by decide +kernel)
private theorem b28x100_17100 : Region b28x100 lower48_28 28 17100 20475 106 := regF_ok (by decide +kernel)
private theorem b28x100_20500 : Region b28x100 lower48_28 28 20500 24275 106 := regF_ok (by decide +kernel)

private theorem b28x100_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 100 ≤ i-j) (hD : i-j ≤ 106)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 111 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 111 by omega) (show j+1 ≤ 111 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15775 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17075 : radius s j ≤ 17075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x100_facts lower48_28_ok b28x100_15775 (by decide +kernel) hii hi
      hr hx17075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20475 : radius s j ≤ 20475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x100_facts lower48_28_ok b28x100_17100 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=683) hx17075) hx20475
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x100_facts lower48_28_ok b28x100_20500 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=819) hx20475) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x107 : Policy := ⟨107,29,11600,110,1380,3140,2090⟩
private theorem b28x107_facts : Facts b28x107 := facts (validF_ok (by decide +kernel))
private theorem b28x107_15925 : Region b28x107 lower51_29 28 15925 18650 113 := regF_ok (by decide +kernel)
private theorem b28x107_18675 : Region b28x107 lower51_29 28 18675 24275 113 := regF_ok (by decide +kernel)

private theorem b28x107_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 107 ≤ i-j) (hD : i-j ≤ 113)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 117 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 117 by omega) (show j+1 ≤ 117 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15925 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18650 : radius s j ≤ 18650
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x107_facts lower51_29_ok b28x107_15925 (by decide +kernel) hii hi
      hr hx18650
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x107_facts lower51_29_ok b28x107_18675 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=746) hx18650) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x114 : Policy := ⟨114,29,11600,119,1380,3401,2261⟩
private theorem b28x114_facts : Facts b28x114 := facts (validF_ok (by decide +kernel))
private theorem b28x114_16100 : Region b28x114 high990 28 16100 17450 127 := regF_ok (by decide +kernel)
private theorem b28x114_17475 : Region b28x114 high990 28 17475 21425 127 := regF_ok (by decide +kernel)
private theorem b28x114_21450 : Region b28x114 high990 28 21450 24275 127 := regF_ok (by decide +kernel)

private theorem b28x114_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 114 ≤ i-j) (hD : i-j ≤ 127)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 124 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 124 by omega) (show j+1 ≤ 124 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16100 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17450 : radius s j ≤ 17450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x114_facts high990_ok b28x114_16100 (by decide +kernel) hii hi
      hr hx17450
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21425 : radius s j ≤ 21425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x114_facts high990_ok b28x114_17475 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=698) hx17450) hx21425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x114_facts high990_ok b28x114_21450 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=857) hx21425) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x128 : Policy := ⟨128,29,11600,138,1380,3952,2622⟩
private theorem b28x128_facts : Facts b28x128 := facts (validF_ok (by decide +kernel))
private theorem b28x128_16425 : Region b28x128 lower60_30 28 16425 19825 138 := regF_ok (by decide +kernel)
private theorem b28x128_19850 : Region b28x128 lower60_30 28 19850 24275 138 := regF_ok (by decide +kernel)

private theorem b28x128_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 128 ≤ i-j) (hD : i-j ≤ 138)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 137 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 137 by omega) (show j+1 ≤ 137 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16425 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx19825 : radius s j ≤ 19825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x128_facts lower60_30_ok b28x128_16425 (by decide +kernel) hii hi
      hr hx19825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x128_facts lower60_30_ok b28x128_19850 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=793) hx19825) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x139 : Policy := ⟨139,29,11600,152,1380,4358,2888⟩
private theorem b28x139_facts : Facts b28x139 := facts (validF_ok (by decide +kernel))
private theorem b28x139_16675 : Region b28x139 lower65_30 28 16675 19850 149 := regF_ok (by decide +kernel)
private theorem b28x139_19875 : Region b28x139 lower65_30 28 19875 24275 149 := regF_ok (by decide +kernel)

private theorem b28x139_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 139 ≤ i-j) (hD : i-j ≤ 149)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 147 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 147 by omega) (show j+1 ≤ 147 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16675 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx19850 : radius s j ≤ 19850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x139_facts lower65_30_ok b28x139_16675 (by decide +kernel) hii hi
      hr hx19850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x139_facts lower65_30_ok b28x139_19875 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=794) hx19850) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x150 : Policy := ⟨150,29,11600,167,1380,4793,3173⟩
private theorem b28x150_facts : Facts b28x150 := facts (validF_ok (by decide +kernel))
private theorem b28x150_16925 : Region b28x150 high709 28 16925 17450 165 := regF_ok (by decide +kernel)
private theorem b28x150_17475 : Region b28x150 high709 28 17475 19425 165 := regF_ok (by decide +kernel)
private theorem b28x150_19450 : Region b28x150 high709 28 19450 24275 165 := regF_ok (by decide +kernel)

private theorem b28x150_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 150 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 157 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 157 by omega) (show j+1 ≤ 157 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16925 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17450 : radius s j ≤ 17450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x150_facts high709_ok b28x150_16925 (by decide +kernel) hii hi
      hr hx17450
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19425 : radius s j ≤ 19425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x150_facts high709_ok b28x150_17475 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=698) hx17450) hx19425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x150_facts high709_ok b28x150_19450 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=777) hx19425) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid28 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  by_cases h67 : i-j ≤ 67
  · exact b28x58_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h83 : i-j ≤ 83
  · exact b28x68_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h95 : i-j ≤ 95
  · exact b28x84_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h99 : i-j ≤ 99
  · exact b28x96_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h106 : i-j ≤ 106
  · exact b28x100_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h113 : i-j ≤ 113
  · exact b28x107_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h127 : i-j ≤ 127
  · exact b28x114_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h138 : i-j ≤ 138
  · exact b28x128_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h149 : i-j ≤ 149
  · exact b28x139_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b28x150_reject hp hs hS hj hJ (by omega) (by omega) hm hn


open FineGate.Force.Curved.CutBills

/-- Exclusion on the actual real-valued candidate, prior to any price rounding.
The last two hypotheses are established by the CP77 gap estimate. -/
theorem exclude_low45 {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (13:ℝ) 20)
    (hr : R (p.fit T) U ∈ Ico (0.27:ℝ) 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hg : 4.5 ≤ U-leftSignal T (x+q)) (hD : 1.45 ≤ U-(x+q)) : False := by
  have hq' : 1.2 < q := by linarith only [hq.1]
  let s := ⌊4*(x-10)⌋₊
  have hs : 12 ≤ s := by
    apply Nat.le_floor
    norm_num
    linarith only [ha.1]
  have he : x ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(x-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(x-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 40 := by
    have h := he.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 40 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ x < 20 := iff_of_true hS ha.2
  have h₆ : s < 60 ↔ x < 25 := iff_of_true (by omega) (by linarith only [ha.2])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi he.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) he hc' h₆
    (Rows40.marks hi (by linarith only [ha.1])) hq' hu hc hh (next:=false) (by simp)
  have hv := hh.vCell
  unfold floorV at hv
  have hkl : 27 ≤ k := by
    have h : (26:ℝ) < k := by linarith only [hr.1,hv.2]
    have h' : 26 < k := by exact_mod_cast h
    omega
  have hku : k < 29 := by
    exact_mod_cast (show (k:ℝ) < 29 by linarith only [hr.2,hv.1])
  obtain ⟨_,hJ,hd,hU,_⟩ := early_limits hp hrow hS hkl hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hd' : 58 ≤ i-j := by
    have h := hh.dCell.2
    unfold floorD node at h
    have h' : j + 57 < i := by
      exact_mod_cast (show (j:ℝ)+57 < i by linarith only [h,hD])
    omega
  have hm := (Rows60.exact_price hn.gate (by omega)).1
  have hb := bills (m0:=45) ht hp hk hi ho hc he hh (by omega) (by norm_num; linarith only [hg])
  rcases show k=27 ∨ k=28 by omega with h|h
  · subst k
    exact grid27 hp hs hS hj hJ hd' (by omega) hm hb
  subst k
  exact grid28 hp hs hS hj hJ hd' (by omega) hm hb


theorem exclude_low {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (13:ℝ) 20)
    (hr : R (p.fit T) U ∈ Ico (0.27:ℝ) 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hg : 4.6 < U-leftSignal T (x+q)) (hD : 1.72 < U-(x+q)) : False := by
  exact exclude_low45 ht hp hk hi ho hc ha hr hq hu
    (by linarith only [hg]) (by linarith only [hD])

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end

/- End -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_29_30


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_29_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_30_30


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_30_30
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_End {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def trial44_29_30 : Quote := ⟨44,29,30,1291272085159668992,265007506181955278,696,353,70,91147274934564028416⟩
theorem trial44_29_30_ok : Good trial44_29_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_End (q:=trial44_29_30) (h:=650) (by decide +kernel) Acc.RowsLowerOrders.trial44_29_30.trialOK_here Acc.RowsLowerOrders.trial44_29_30.pricing⟩

def trial44_30_30 : Quote := ⟨44,30,30,1291272085159668992,276841966682661066,696,356,70,98246203048276377600⟩
theorem trial44_30_30_ok : Good trial44_30_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_End (q:=trial44_30_30) (h:=650) (by decide +kernel) Acc.RowsLowerOrders.trial44_30_30.trialOK_here Acc.RowsLowerOrders.trial44_30_30.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {s i j : ℕ}

private theorem radius_next_step_End {r s j : ℕ} (h : ¬radius s j ≤ 25*r) :
    25*(r+1) ≤ radius s j := by
  unfold radius at h ⊢
  omega


private def b29x50 : Policy := ⟨50,30,8000,35,2000,650,350⟩
private theorem b29x50_facts : Facts b29x50 := facts (validF_ok (by decide +kernel))
private theorem b29x50_15725 : Region b29x50 trial44_29_30 29 15725 19175 55 := regF_ok (by decide +kernel)
private theorem b29x50_19200 : Region b29x50 trial44_29_30 29 19200 24275 55 := regF_ok (by decide +kernel)

private theorem b29x50_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 55)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx19175 : radius s j ≤ 19175
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x50_facts trial44_29_30_ok b29x50_15725 (by decide +kernel) hii hi
      hr hx19175
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x50_facts trial44_29_30_ok b29x50_19200 (by decide +kernel) hii hi
      (radius_next_step_End (r:=767) hx19175) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x56 : Policy := ⟨56,30,10400,32,1539,782,512⟩
private theorem b29x56_facts : Facts b29x56 := facts (validF_ok (by decide +kernel))
private theorem b29x56_15725 : Region b29x56 trial44_29_30 29 15725 17625 66 := regF_ok (by decide +kernel)
private theorem b29x56_17650 : Region b29x56 trial44_29_30 29 17650 24275 66 := regF_ok (by decide +kernel)

private theorem b29x56_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 56 ≤ i-j) (hD : i-j ≤ 66)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17625 : radius s j ≤ 17625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x56_facts trial44_29_30_ok b29x56_15725 (by decide +kernel) hii hi
      hr hx17625
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x56_facts trial44_29_30_ok b29x56_17650 (by decide +kernel) hii hi
      (radius_next_step_End (r:=705) hx17625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x67 : Policy := ⟨67,30,10400,54,1539,1354,864⟩
private theorem b29x67_facts : Facts b29x67 := facts (validF_ok (by decide +kernel))
private theorem b29x67_15725 : Region b29x67 trial44_29_30 29 15725 17875 77 := regF_ok (by decide +kernel)
private theorem b29x67_17900 : Region b29x67 trial44_29_30 29 17900 24275 77 := regF_ok (by decide +kernel)

private theorem b29x67_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 67 ≤ i-j) (hD : i-j ≤ 77)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17875 : radius s j ≤ 17875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x67_facts trial44_29_30_ok b29x67_15725 (by decide +kernel) hii hi
      hr hx17875
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x67_facts trial44_29_30_ok b29x67_17900 (by decide +kernel) hii hi
      (radius_next_step_End (r:=715) hx17875) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x78 : Policy := ⟨78,30,10400,80,1539,2030,1280⟩
private theorem b29x78_facts : Facts b29x78 := facts (validF_ok (by decide +kernel))
private theorem b29x78_15725 : Region b29x78 trial44_29_30 29 15725 16750 88 := regF_ok (by decide +kernel)
private theorem b29x78_16775 : Region b29x78 trial44_29_30 29 16775 19125 88 := regF_ok (by decide +kernel)
private theorem b29x78_19150 : Region b29x78 trial44_29_30 29 19150 24275 88 := regF_ok (by decide +kernel)

private theorem b29x78_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 78 ≤ i-j) (hD : i-j ≤ 88)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16750 : radius s j ≤ 16750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x78_facts trial44_29_30_ok b29x78_15725 (by decide +kernel) hii hi
      hr hx16750
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19125 : radius s j ≤ 19125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x78_facts trial44_29_30_ok b29x78_16775 (by decide +kernel) hii hi
      (radius_next_step_End (r:=670) hx16750) hx19125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x78_facts trial44_29_30_ok b29x78_19150 (by decide +kernel) hii hi
      (radius_next_step_End (r:=765) hx19125) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x89 : Policy := ⟨89,30,10400,103,1539,2628,1648⟩
private theorem b29x89_facts : Facts b29x89 := facts (validF_ok (by decide +kernel))
private theorem b29x89_15725 : Region b29x89 trial44_29_30 29 15725 16125 94 := regF_ok (by decide +kernel)
private theorem b29x89_16150 : Region b29x89 trial44_29_30 29 16150 16925 94 := regF_ok (by decide +kernel)
private theorem b29x89_16950 : Region b29x89 trial44_29_30 29 16950 18425 94 := regF_ok (by decide +kernel)
private theorem b29x89_18450 : Region b29x89 trial44_29_30 29 18450 21275 94 := regF_ok (by decide +kernel)
private theorem b29x89_21300 : Region b29x89 trial44_29_30 29 21300 24275 94 := regF_ok (by decide +kernel)

private theorem b29x89_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 89 ≤ i-j) (hD : i-j ≤ 94)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16125 : radius s j ≤ 16125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_15725 (by decide +kernel) hii hi
      hr hx16125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16925 : radius s j ≤ 16925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_16150 (by decide +kernel) hii hi
      (radius_next_step_End (r:=645) hx16125) hx16925
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18425 : radius s j ≤ 18425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_16950 (by decide +kernel) hii hi
      (radius_next_step_End (r:=677) hx16925) hx18425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21275 : radius s j ≤ 21275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_18450 (by decide +kernel) hii hi
      (radius_next_step_End (r:=737) hx18425) hx21275
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_21300 (by decide +kernel) hii hi
      (radius_next_step_End (r:=851) hx21275) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x95 : Policy := ⟨95,30,10400,112,1539,2862,1792⟩
private theorem b29x95_facts : Facts b29x95 := facts (validF_ok (by decide +kernel))
private theorem b29x95_15725 : Region b29x95 trial44_29_30 29 15725 15825 96 := regF_ok (by decide +kernel)
private theorem b29x95_15850 : Region b29x95 trial44_29_30 29 15850 16025 96 := regF_ok (by decide +kernel)
private theorem b29x95_16050 : Region b29x95 trial44_29_30 29 16050 16375 96 := regF_ok (by decide +kernel)
private theorem b29x95_16400 : Region b29x95 trial44_29_30 29 16400 17000 96 := regF_ok (by decide +kernel)
private theorem b29x95_17025 : Region b29x95 trial44_29_30 29 17025 18075 96 := regF_ok (by decide +kernel)
private theorem b29x95_18100 : Region b29x95 brief46_32_21 29 18100 20900 96 := regF_ok (by decide +kernel)
private theorem b29x95_20925 : Region b29x95 brief46_32_21 29 20925 24275 96 := regF_ok (by decide +kernel)

private theorem b29x95_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 95 ≤ i-j) (hD : i-j ≤ 96)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx15825 : radius s j ≤ 15825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_15725 (by decide +kernel) hii hi
      hr hx15825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16025 : radius s j ≤ 16025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_15850 (by decide +kernel) hii hi
      (radius_next_step_End (r:=633) hx15825) hx16025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16375 : radius s j ≤ 16375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_16050 (by decide +kernel) hii hi
      (radius_next_step_End (r:=641) hx16025) hx16375
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17000 : radius s j ≤ 17000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_16400 (by decide +kernel) hii hi
      (radius_next_step_End (r:=655) hx16375) hx17000
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18075 : radius s j ≤ 18075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_17025 (by decide +kernel) hii hi
      (radius_next_step_End (r:=680) hx17000) hx18075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20900 : radius s j ≤ 20900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts brief46_32_21_ok b29x95_18100 (by decide +kernel) hii hi
      (radius_next_step_End (r:=723) hx18075) hx20900
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts brief46_32_21_ok b29x95_20925 (by decide +kernel) hii hi
      (radius_next_step_End (r:=836) hx20900) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x97 : Policy := ⟨97,30,10400,115,1539,2940,1840⟩
private theorem b29x97_facts : Facts b29x97 := facts (validF_ok (by decide +kernel))
private theorem b29x97_15750 : Region b29x97 brief47_31_24 29 15750 17900 98 := regF_ok (by decide +kernel)
private theorem b29x97_17925 : Region b29x97 brief47_31_24 29 17925 23800 98 := regF_ok (by decide +kernel)
private theorem b29x97_23825 : Region b29x97 brief47_31_24 29 23825 24275 98 := regF_ok (by decide +kernel)

private theorem b29x97_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 97 ≤ i-j) (hD : i-j ≤ 98)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15750 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17900 : radius s j ≤ 17900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x97_facts brief47_31_24_ok b29x97_15750 (by decide +kernel) hii hi
      hr hx17900
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx23800 : radius s j ≤ 23800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x97_facts brief47_31_24_ok b29x97_17925 (by decide +kernel) hii hi
      (radius_next_step_End (r:=716) hx17900) hx23800
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x97_facts brief47_31_24_ok b29x97_23825 (by decide +kernel) hii hi
      (radius_next_step_End (r:=952) hx23800) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x99 : Policy := ⟨99,30,10400,118,1539,3018,1888⟩
private theorem b29x99_facts : Facts b29x99 := facts (validF_ok (by decide +kernel))
private theorem b29x99_15800 : Region b29x99 lower48_30 29 15800 17400 105 := regF_ok (by decide +kernel)
private theorem b29x99_17425 : Region b29x99 lower48_30 29 17425 21500 105 := regF_ok (by decide +kernel)
private theorem b29x99_21525 : Region b29x99 lower48_30 29 21525 24275 105 := regF_ok (by decide +kernel)

private theorem b29x99_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 99 ≤ i-j) (hD : i-j ≤ 105)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 112 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 112 by omega) (show j+1 ≤ 112 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15800 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17400 : radius s j ≤ 17400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x99_facts lower48_30_ok b29x99_15800 (by decide +kernel) hii hi
      hr hx17400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21500 : radius s j ≤ 21500
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x99_facts lower48_30_ok b29x99_17425 (by decide +kernel) hii hi
      (radius_next_step_End (r:=696) hx17400) hx21500
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x99_facts lower48_30_ok b29x99_21525 (by decide +kernel) hii hi
      (radius_next_step_End (r:=860) hx21500) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x106 : Policy := ⟨106,30,10400,129,1539,3304,2064⟩
private theorem b29x106_facts : Facts b29x106 := facts (validF_ok (by decide +kernel))
private theorem b29x106_15950 : Region b29x106 lower51_29 29 15950 16875 119 := regF_ok (by decide +kernel)
private theorem b29x106_16900 : Region b29x106 lower51_29 29 16900 19200 119 := regF_ok (by decide +kernel)
private theorem b29x106_19225 : Region b29x106 lower51_29 29 19225 24275 119 := regF_ok (by decide +kernel)

private theorem b29x106_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 106 ≤ i-j) (hD : i-j ≤ 119)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 118 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 118 by omega) (show j+1 ≤ 118 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15950 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16875 : radius s j ≤ 16875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x106_facts lower51_29_ok b29x106_15950 (by decide +kernel) hii hi
      hr hx16875
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19200 : radius s j ≤ 19200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x106_facts lower51_29_ok b29x106_16900 (by decide +kernel) hii hi
      (radius_next_step_End (r:=675) hx16875) hx19200
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x106_facts lower51_29_ok b29x106_19225 (by decide +kernel) hii hi
      (radius_next_step_End (r:=768) hx19200) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x120 : Policy := ⟨120,30,10400,151,1539,3876,2416⟩
private theorem b29x120_facts : Facts b29x120 := facts (validF_ok (by decide +kernel))
private theorem b29x120_16275 : Region b29x120 high579 29 16275 17125 137 := regF_ok (by decide +kernel)
private theorem b29x120_17150 : Region b29x120 high579 29 17150 19625 137 := regF_ok (by decide +kernel)
private theorem b29x120_19650 : Region b29x120 high579 29 19650 24275 137 := regF_ok (by decide +kernel)

private theorem b29x120_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 120 ≤ i-j) (hD : i-j ≤ 137)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 131 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16275 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17125 : radius s j ≤ 17125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x120_facts high579_ok b29x120_16275 (by decide +kernel) hii hi
      hr hx17125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19625 : radius s j ≤ 19625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x120_facts high579_ok b29x120_17150 (by decide +kernel) hii hi
      (radius_next_step_End (r:=685) hx17125) hx19625
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x120_facts high579_ok b29x120_19650 (by decide +kernel) hii hi
      (radius_next_step_End (r:=785) hx19625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x138 : Policy := ⟨138,30,10400,179,1539,4604,2864⟩
private theorem b29x138_facts : Facts b29x138 := facts (validF_ok (by decide +kernel))
private theorem b29x138_16675 : Region b29x138 lower65_30 29 16675 21300 148 := regF_ok (by decide +kernel)
private theorem b29x138_21325 : Region b29x138 high639 29 21325 24275 148 := regF_ok (by decide +kernel)

private theorem b29x138_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 138 ≤ i-j) (hD : i-j ≤ 148)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 147 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 147 by omega) (show j+1 ≤ 147 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16675 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx21300 : radius s j ≤ 21300
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x138_facts lower65_30_ok b29x138_16675 (by decide +kernel) hii hi
      hr hx21300
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x138_facts high639_ok b29x138_21325 (by decide +kernel) hii hi
      (radius_next_step_End (r:=852) hx21300) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x149 : Policy := ⟨149,30,10400,193,1539,4968,3088⟩
private theorem b29x149_facts : Facts b29x149 := facts (validF_ok (by decide +kernel))
private theorem b29x149_16950 : Region b29x149 high709 29 16950 17400 165 := regF_ok (by decide +kernel)
private theorem b29x149_17425 : Region b29x149 high709 29 17425 19225 165 := regF_ok (by decide +kernel)
private theorem b29x149_19250 : Region b29x149 high709 29 19250 24275 165 := regF_ok (by decide +kernel)

private theorem b29x149_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 149 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 158 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 158 by omega) (show j+1 ≤ 158 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16950 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17400 : radius s j ≤ 17400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x149_facts high709_ok b29x149_16950 (by decide +kernel) hii hi
      hr hx17400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19225 : radius s j ≤ 19225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x149_facts high709_ok b29x149_17425 (by decide +kernel) hii hi
      (radius_next_step_End (r:=696) hx17400) hx19225
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x149_facts high709_ok b29x149_19250 (by decide +kernel) hii hi
      (radius_next_step_End (r:=769) hx19225) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid29 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  by_cases h55 : i-j ≤ 55
  · exact b29x50_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h66 : i-j ≤ 66
  · exact b29x56_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h77 : i-j ≤ 77
  · exact b29x67_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h88 : i-j ≤ 88
  · exact b29x78_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h94 : i-j ≤ 94
  · exact b29x89_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h96 : i-j ≤ 96
  · exact b29x95_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h98 : i-j ≤ 98
  · exact b29x97_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h105 : i-j ≤ 105
  · exact b29x99_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h119 : i-j ≤ 119
  · exact b29x106_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h137 : i-j ≤ 137
  · exact b29x120_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h148 : i-j ≤ 148
  · exact b29x138_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b29x149_reject hp hs hS hj hJ (by omega) (by omega) hm hn


private def b30x50 : Policy := ⟨50,31,6400,48,2500,718,288⟩
private theorem b30x50_facts : Facts b30x50 := facts (validF_ok (by decide +kernel))
private theorem b30x50_15725 : Region b30x50 trial44_30_30 30 15725 17950 57 := regF_ok (by decide +kernel)
private theorem b30x50_17975 : Region b30x50 trial44_30_30 30 17975 24275 57 := regF_ok (by decide +kernel)

private theorem b30x50_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 57)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17950 : radius s j ≤ 17950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x50_facts trial44_30_30_ok b30x50_15725 (by decide +kernel) hii hi
      hr hx17950
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x50_facts trial44_30_30_ok b30x50_17975 (by decide +kernel) hii hi
      (radius_next_step_End (r:=718) hx17950) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x58 : Policy := ⟨58,31,9200,39,1740,847,507⟩
private theorem b30x58_facts : Facts b30x58 := facts (validF_ok (by decide +kernel))
private theorem b30x58_15725 : Region b30x58 trial44_30_30 30 15725 17775 68 := regF_ok (by decide +kernel)
private theorem b30x58_17800 : Region b30x58 trial44_30_30 30 17800 24275 68 := regF_ok (by decide +kernel)

private theorem b30x58_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 68)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17775 : radius s j ≤ 17775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x58_facts trial44_30_30_ok b30x58_15725 (by decide +kernel) hii hi
      hr hx17775
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x58_facts trial44_30_30_ok b30x58_17800 (by decide +kernel) hii hi
      (radius_next_step_End (r:=711) hx17775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x69 : Policy := ⟨69,31,9200,68,1740,1514,884⟩
private theorem b30x69_facts : Facts b30x69 := facts (validF_ok (by decide +kernel))
private theorem b30x69_15725 : Region b30x69 trial44_30_30 30 15725 17975 79 := regF_ok (by decide +kernel)
private theorem b30x69_18000 : Region b30x69 trial44_30_30 30 18000 24275 79 := regF_ok (by decide +kernel)

private theorem b30x69_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 69 ≤ i-j) (hD : i-j ≤ 79)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17975 : radius s j ≤ 17975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x69_facts trial44_30_30_ok b30x69_15725 (by decide +kernel) hii hi
      hr hx17975
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x69_facts trial44_30_30_ok b30x69_18000 (by decide +kernel) hii hi
      (radius_next_step_End (r:=719) hx17975) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x80 : Policy := ⟨80,31,9200,106,1740,2388,1378⟩
private theorem b30x80_facts : Facts b30x80 := facts (validF_ok (by decide +kernel))
private theorem b30x80_15725 : Region b30x80 trial44_30_30 30 15725 16750 90 := regF_ok (by decide +kernel)
private theorem b30x80_16775 : Region b30x80 trial44_30_30 30 16775 19075 90 := regF_ok (by decide +kernel)
private theorem b30x80_19100 : Region b30x80 trial44_30_30 30 19100 24275 90 := regF_ok (by decide +kernel)

private theorem b30x80_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 80 ≤ i-j) (hD : i-j ≤ 90)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16750 : radius s j ≤ 16750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x80_facts trial44_30_30_ok b30x80_15725 (by decide +kernel) hii hi
      hr hx16750
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19075 : radius s j ≤ 19075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x80_facts trial44_30_30_ok b30x80_16775 (by decide +kernel) hii hi
      (radius_next_step_End (r:=670) hx16750) hx19075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x80_facts trial44_30_30_ok b30x80_19100 (by decide +kernel) hii hi
      (radius_next_step_End (r:=763) hx19075) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x91 : Policy := ⟨91,31,9200,130,1740,2940,1690⟩
private theorem b30x91_facts : Facts b30x91 := facts (validF_ok (by decide +kernel))
private theorem b30x91_15725 : Region b30x91 trial44_30_30 30 15725 15875 95 := regF_ok (by decide +kernel)
private theorem b30x91_15900 : Region b30x91 trial44_30_30 30 15900 16200 95 := regF_ok (by decide +kernel)
private theorem b30x91_16225 : Region b30x91 trial44_30_30 30 16225 16825 95 := regF_ok (by decide +kernel)
private theorem b30x91_16850 : Region b30x91 trial44_30_30 30 16850 18000 95 := regF_ok (by decide +kernel)
private theorem b30x91_18025 : Region b30x91 trial44_30_30 30 18025 20275 95 := regF_ok (by decide +kernel)
private theorem b30x91_20300 : Region b30x91 trial44_30_30 30 20300 24275 95 := regF_ok (by decide +kernel)

private theorem b30x91_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 91 ≤ i-j) (hD : i-j ≤ 95)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx15875 : radius s j ≤ 15875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_15725 (by decide +kernel) hii hi
      hr hx15875
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16200 : radius s j ≤ 16200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_15900 (by decide +kernel) hii hi
      (radius_next_step_End (r:=635) hx15875) hx16200
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16825 : radius s j ≤ 16825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_16225 (by decide +kernel) hii hi
      (radius_next_step_End (r:=648) hx16200) hx16825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18000 : radius s j ≤ 18000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_16850 (by decide +kernel) hii hi
      (radius_next_step_End (r:=673) hx16825) hx18000
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20275 : radius s j ≤ 20275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_18025 (by decide +kernel) hii hi
      (radius_next_step_End (r:=720) hx18000) hx20275
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_20300 (by decide +kernel) hii hi
      (radius_next_step_End (r:=811) hx20275) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x96 : Policy := ⟨96,31,9200,140,1740,3170,1820⟩
private theorem b30x96_facts : Facts b30x96 := facts (validF_ok (by decide +kernel))
private theorem b30x96_15775 : Region b30x96 brief47_31_24 30 15775 17100 101 := regF_ok (by decide +kernel)
private theorem b30x96_17125 : Region b30x96 brief47_31_24 30 17125 20625 101 := regF_ok (by decide +kernel)
private theorem b30x96_20650 : Region b30x96 brief47_31_24 30 20650 24275 101 := regF_ok (by decide +kernel)

private theorem b30x96_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 96 ≤ i-j) (hD : i-j ≤ 101)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 111 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 111 by omega) (show j+1 ≤ 111 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15775 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17100 : radius s j ≤ 17100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x96_facts brief47_31_24_ok b30x96_15775 (by decide +kernel) hii hi
      hr hx17100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20625 : radius s j ≤ 20625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x96_facts brief47_31_24_ok b30x96_17125 (by decide +kernel) hii hi
      (radius_next_step_End (r:=684) hx17100) hx20625
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x96_facts brief47_31_24_ok b30x96_20650 (by decide +kernel) hii hi
      (radius_next_step_End (r:=825) hx20625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x102 : Policy := ⟨102,31,9200,151,1740,3423,1963⟩
private theorem b30x102_facts : Facts b30x102 := facts (validF_ok (by decide +kernel))
private theorem b30x102_15900 : Region b30x102 lower49_30 30 15900 18125 109 := regF_ok (by decide +kernel)
private theorem b30x102_18150 : Region b30x102 lower49_30 30 18150 24275 109 := regF_ok (by decide +kernel)

private theorem b30x102_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 102 ≤ i-j) (hD : i-j ≤ 109)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 116 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 116 by omega) (show j+1 ≤ 116 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15900 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18125 : radius s j ≤ 18125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x102_facts lower49_30_ok b30x102_15900 (by decide +kernel) hii hi
      hr hx18125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x102_facts lower49_30_ok b30x102_18150 (by decide +kernel) hii hi
      (radius_next_step_End (r:=725) hx18125) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x110 : Policy := ⟨110,31,9200,167,1740,3791,2171⟩
private theorem b30x110_facts : Facts b30x110 := facts (validF_ok (by decide +kernel))
private theorem b30x110_16075 : Region b30x110 high991 30 16075 17025 125 := regF_ok (by decide +kernel)
private theorem b30x110_17050 : Region b30x110 high991 30 17050 19650 125 := regF_ok (by decide +kernel)
private theorem b30x110_19675 : Region b30x110 high991 30 19675 24275 125 := regF_ok (by decide +kernel)

private theorem b30x110_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 110 ≤ i-j) (hD : i-j ≤ 125)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 123 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 123 by omega) (show j+1 ≤ 123 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16075 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17025 : radius s j ≤ 17025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x110_facts high991_ok b30x110_16075 (by decide +kernel) hii hi
      hr hx17025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19650 : radius s j ≤ 19650
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x110_facts high991_ok b30x110_17050 (by decide +kernel) hii hi
      (radius_next_step_End (r:=681) hx17025) hx19650
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x110_facts high991_ok b30x110_19675 (by decide +kernel) hii hi
      (radius_next_step_End (r:=786) hx19650) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x126 : Policy := ⟨126,31,9200,193,1740,4389,2509⟩
private theorem b30x126_facts : Facts b30x126 := facts (validF_ok (by decide +kernel))
private theorem b30x126_16450 : Region b30x126 lower60_30 30 16450 21750 137 := regF_ok (by decide +kernel)
private theorem b30x126_21775 : Region b30x126 lower60_30 30 21775 24275 137 := regF_ok (by decide +kernel)

private theorem b30x126_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 126 ≤ i-j) (hD : i-j ≤ 137)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 138 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 138 by omega) (show j+1 ≤ 138 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16450 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx21750 : radius s j ≤ 21750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x126_facts lower60_30_ok b30x126_16450 (by decide +kernel) hii hi
      hr hx21750
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x126_facts lower60_30_ok b30x126_21775 (by decide +kernel) hii hi
      (radius_next_step_End (r:=870) hx21750) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x138 : Policy := ⟨138,31,9200,193,1740,4389,2509⟩
private theorem b30x138_facts : Facts b30x138 := facts (validF_ok (by decide +kernel))
private theorem b30x138_16725 : Region b30x138 lower65_30 30 16725 17450 155 := regF_ok (by decide +kernel)
private theorem b30x138_17475 : Region b30x138 lower65_30 30 17475 19550 155 := regF_ok (by decide +kernel)
private theorem b30x138_19575 : Region b30x138 lower65_30 30 19575 24275 155 := regF_ok (by decide +kernel)

private theorem b30x138_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 138 ≤ i-j) (hD : i-j ≤ 155)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 149 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 149 by omega) (show j+1 ≤ 149 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17450 : radius s j ≤ 17450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x138_facts lower65_30_ok b30x138_16725 (by decide +kernel) hii hi
      hr hx17450
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19550 : radius s j ≤ 19550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x138_facts lower65_30_ok b30x138_17475 (by decide +kernel) hii hi
      (radius_next_step_End (r:=698) hx17450) hx19550
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x138_facts lower65_30_ok b30x138_19575 (by decide +kernel) hii hi
      (radius_next_step_End (r:=782) hx19550) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x156 : Policy := ⟨156,31,9200,193,1740,4389,2509⟩
private theorem b30x156_facts : Facts b30x156 := facts (validF_ok (by decide +kernel))
private theorem b30x156_17125 : Region b30x156 high733 30 17125 17150 165 := regF_ok (by decide +kernel)
private theorem b30x156_17175 : Region b30x156 high733 30 17175 17325 165 := regF_ok (by decide +kernel)
private theorem b30x156_17350 : Region b30x156 high733 30 17350 17850 165 := regF_ok (by decide +kernel)
private theorem b30x156_17875 : Region b30x156 high733 30 17875 19525 165 := regF_ok (by decide +kernel)
private theorem b30x156_19550 : Region b30x156 high733 30 19550 24275 165 := regF_ok (by decide +kernel)

private theorem b30x156_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 156 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 165 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 165 by omega) (show j+1 ≤ 165 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 17125 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17150 : radius s j ≤ 17150
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_17125 (by decide +kernel) hii hi
      hr hx17150
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17325 : radius s j ≤ 17325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_17175 (by decide +kernel) hii hi
      (radius_next_step_End (r:=686) hx17150) hx17325
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17850 : radius s j ≤ 17850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_17350 (by decide +kernel) hii hi
      (radius_next_step_End (r:=693) hx17325) hx17850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19525 : radius s j ≤ 19525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_17875 (by decide +kernel) hii hi
      (radius_next_step_End (r:=714) hx17850) hx19525
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_19550 (by decide +kernel) hii hi
      (radius_next_step_End (r:=781) hx19525) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid30 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  by_cases h57 : i-j ≤ 57
  · exact b30x50_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h68 : i-j ≤ 68
  · exact b30x58_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h79 : i-j ≤ 79
  · exact b30x69_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h90 : i-j ≤ 90
  · exact b30x80_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h95 : i-j ≤ 95
  · exact b30x91_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h101 : i-j ≤ 101
  · exact b30x96_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h109 : i-j ≤ 109
  · exact b30x102_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h125 : i-j ≤ 125
  · exact b30x110_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h137 : i-j ≤ 137
  · exact b30x126_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h155 : i-j ≤ 155
  · exact b30x138_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b30x156_reject hp hs hS hj hJ (by omega) (by omega) hm hn


open FineGate.Force.Curved.CutBills

/-- Exclusion on the actual real-valued candidate, prior to any price rounding.
The two estimates on jump and displacement are explicit inputs. -/
theorem exclude_next44 {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (13:ℝ) 20)
    (hr : R (p.fit T) U ∈ Ico (0.29:ℝ) 0.31)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hg : 4.4 ≤ U-leftSignal T (x+q)) (hD : 1.25 ≤ U-(x+q)) : False := by
  have hq' : 1.2 < q := by linarith only [hq.1]
  let s := ⌊4*(x-10)⌋₊
  have hs : 12 ≤ s := by
    apply Nat.le_floor
    norm_num
    linarith only [ha.1]
  have he : x ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(x-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(x-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 40 := by
    have h := he.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 40 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ x < 20 := iff_of_true hS ha.2
  have h₆ : s < 60 ↔ x < 25 := iff_of_true (by omega) (by linarith only [ha.2])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi he.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) he hc' h₆
    (Rows40.marks hi (by linarith only [ha.1])) hq' hu hc hh (next:=false) (by simp)
  have hv := hh.vCell
  unfold floorV at hv
  have hkl : 29 ≤ k := by
    have h : (28:ℝ) < k := by linarith only [hr.1,hv.2]
    have h' : 28 < k := by exact_mod_cast h
    omega
  have hku : k < 31 := by
    exact_mod_cast (show (k:ℝ) < 31 by linarith only [hr.2,hv.1])
  obtain ⟨_,hJ,hd,hU,_⟩ := early_limits hp hrow hS (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hd' : 50 ≤ i-j := by
    have h := hh.dCell.2
    unfold floorD node at h
    have h' : j + 49 < i := by
      exact_mod_cast (show (j:ℝ)+49 < i by linarith only [h,hD])
    omega
  have hm := (Rows60.exact_price hn.gate (by omega)).1
  have hb := bills (m0:=44) ht hp hk hi ho hc he hh (by omega) (by norm_num; linarith only [hg])
  rcases show k=29 ∨ k=30 by omega with h|h
  · subst k
    exact grid29 hp hs hS hj hJ hd' (by omega) hm hb
  subst k
  exact grid30 hp hs hS hj hJ hd' (by omega) hm hb


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end

/- Shelf -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_31_30


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_31_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial70_31_18


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial70_31_18
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Shelf {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def trial44_31_30 : Quote := ⟨44,31,30,1314330515251805952,281393108902077817,701,354,71,93454679184974266368⟩
theorem trial44_31_30_ok : Good trial44_31_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Shelf (q:=trial44_31_30) (h:=655) (by decide +kernel) Acc.RowsLowerOrders.trial44_31_30.trialOK_here Acc.RowsLowerOrders.trial44_31_30.pricing⟩

def trial70_31_18 : Quote := ⟨70,31,18,1660206966633860352,93881187293013236,574,375,49,157981289350677692416⟩
theorem trial70_31_18_ok : Good trial70_31_18 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Shelf (q:=trial70_31_18) (h:=545) (by decide +kernel) Acc.RowsLowerOrders.trial70_31_18.trialOK_here Acc.RowsLowerOrders.trial70_31_18.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {s i j : ℕ}

private theorem radius_next_step_Shelf {r s j : ℕ} (h : ¬radius s j ≤ 25*r) :
    25*(r+1) ≤ radius s j := by
  unfold radius at h ⊢
  omega



private def b31x50 : Policy := ⟨50,32,5000,104,3200,1250,260⟩
private theorem b31x50_facts : Facts b31x50 := facts (validF_ok (by decide +kernel))
private theorem b31x50_15725 : Region b31x50 trial44_31_30 31 15725 17825 57 := regF_ok (by decide +kernel)
private theorem b31x50_17850 : Region b31x50 trial44_31_30 31 17850 24275 57 := regF_ok (by decide +kernel)

private theorem b31x50_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 57)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17825 : radius s j ≤ 17825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x50_facts trial44_31_30_ok b31x50_15725 (by decide +kernel) hii hi
      hr hx17825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x50_facts trial44_31_30_ok b31x50_17850 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=713) hx17825) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x58 : Policy := ⟨58,32,5600,193,2858,2652,772⟩
private theorem b31x58_facts : Facts b31x58 := facts (validF_ok (by decide +kernel))
private theorem b31x58_15725 : Region b31x58 trial44_31_30 31 15725 17775 69 := regF_ok (by decide +kernel)
private theorem b31x58_17800 : Region b31x58 trial44_31_30 31 17800 24275 69 := regF_ok (by decide +kernel)

private theorem b31x58_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 69)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17775 : radius s j ≤ 17775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x58_facts trial44_31_30_ok b31x58_15725 (by decide +kernel) hii hi
      hr hx17775
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x58_facts trial44_31_30_ok b31x58_17800 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=711) hx17775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x70 : Policy := ⟨70,32,7000,150,2286,2575,1125⟩
private theorem b31x70_facts : Facts b31x70 := facts (validF_ok (by decide +kernel))
private theorem b31x70_15725 : Region b31x70 trial44_31_30 31 15725 16725 83 := regF_ok (by decide +kernel)
private theorem b31x70_16750 : Region b31x70 trial44_31_30 31 16750 19400 83 := regF_ok (by decide +kernel)
private theorem b31x70_19425 : Region b31x70 trial44_31_30 31 19425 24275 83 := regF_ok (by decide +kernel)

private theorem b31x70_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 70 ≤ i-j) (hD : i-j ≤ 83)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16725 : radius s j ≤ 16725
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x70_facts trial44_31_30_ok b31x70_15725 (by decide +kernel) hii hi
      hr hx16725
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19400 : radius s j ≤ 19400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x70_facts trial44_31_30_ok b31x70_16750 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=669) hx16725) hx19400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x70_facts trial44_31_30_ok b31x70_19425 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=776) hx19400) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x84 : Policy := ⟨84,32,7950,152,2013,2971,1501⟩
private theorem b31x84_facts : Facts b31x84 := facts (validF_ok (by decide +kernel))
private theorem b31x84_15725 : Region b31x84 trial44_31_30 31 15725 16025 92 := regF_ok (by decide +kernel)
private theorem b31x84_16050 : Region b31x84 trial44_31_30 31 16050 16700 92 := regF_ok (by decide +kernel)
private theorem b31x84_16725 : Region b31x84 trial44_31_30 31 16725 18150 92 := regF_ok (by decide +kernel)
private theorem b31x84_18175 : Region b31x84 trial44_31_30 31 18175 21375 92 := regF_ok (by decide +kernel)
private theorem b31x84_21400 : Region b31x84 trial44_31_30 31 21400 24275 92 := regF_ok (by decide +kernel)

private theorem b31x84_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 84 ≤ i-j) (hD : i-j ≤ 92)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16025 : radius s j ≤ 16025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_15725 (by decide +kernel) hii hi
      hr hx16025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16700 : radius s j ≤ 16700
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_16050 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=641) hx16025) hx16700
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18150 : radius s j ≤ 18150
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_16725 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=668) hx16700) hx18150
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21375 : radius s j ≤ 21375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_18175 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=726) hx18150) hx21375
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_21400 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=855) hx21375) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x93 : Policy := ⟨93,32,8000,175,2000,3450,1750⟩
private theorem b31x93_facts : Facts b31x93 := facts (validF_ok (by decide +kernel))
private theorem b31x93_15750 : Region b31x93 brief46_34_36 31 15750 16875 94 := regF_ok (by decide +kernel)
private theorem b31x93_16900 : Region b31x93 brief46_32_21 31 16900 19025 94 := regF_ok (by decide +kernel)
private theorem b31x93_19050 : Region b31x93 brief46_32_21 31 19050 24275 94 := regF_ok (by decide +kernel)

private theorem b31x93_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 93 ≤ i-j) (hD : i-j ≤ 94)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15750 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16875 : radius s j ≤ 16875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x93_facts brief46_34_36_ok b31x93_15750 (by decide +kernel) hii hi
      hr hx16875
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19025 : radius s j ≤ 19025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x93_facts brief46_32_21_ok b31x93_16900 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=675) hx16875) hx19025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x93_facts brief46_32_21_ok b31x93_19050 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=761) hx19025) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x95 : Policy := ⟨95,32,8000,180,2000,3550,1800⟩
private theorem b31x95_facts : Facts b31x95 := facts (validF_ok (by decide +kernel))
private theorem b31x95_15800 : Region b31x95 brief47_31_24 31 15800 18800 97 := regF_ok (by decide +kernel)
private theorem b31x95_18825 : Region b31x95 brief47_31_24 31 18825 24275 97 := regF_ok (by decide +kernel)

private theorem b31x95_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 95 ≤ i-j) (hD : i-j ≤ 97)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 112 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 112 by omega) (show j+1 ≤ 112 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15800 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18800 : radius s j ≤ 18800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x95_facts brief47_31_24_ok b31x95_15800 (by decide +kernel) hii hi
      hr hx18800
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x95_facts brief47_31_24_ok b31x95_18825 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=752) hx18800) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x98 : Policy := ⟨98,32,8000,187,2000,3690,1870⟩
private theorem b31x98_facts : Facts b31x98 := facts (validF_ok (by decide +kernel))
private theorem b31x98_15850 : Region b31x98 lower48_31 31 15850 16975 106 := regF_ok (by decide +kernel)
private theorem b31x98_17000 : Region b31x98 lower48_31 31 17000 19850 106 := regF_ok (by decide +kernel)
private theorem b31x98_19875 : Region b31x98 lower48_31 31 19875 24275 106 := regF_ok (by decide +kernel)

private theorem b31x98_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 98 ≤ i-j) (hD : i-j ≤ 106)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 114 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 114 by omega) (show j+1 ≤ 114 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15850 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16975 : radius s j ≤ 16975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x98_facts lower48_31_ok b31x98_15850 (by decide +kernel) hii hi
      hr hx16975
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19850 : radius s j ≤ 19850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x98_facts lower48_31_ok b31x98_17000 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=679) hx16975) hx19850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x98_facts lower48_31_ok b31x98_19875 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=794) hx19850) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x107 : Policy := ⟨107,32,8000,193,2000,3810,1930⟩
private theorem b31x107_facts : Facts b31x107 := facts (validF_ok (by decide +kernel))
private theorem b31x107_16050 : Region b31x107 lower52_33 31 16050 18600 113 := regF_ok (by decide +kernel)
private theorem b31x107_18625 : Region b31x107 lower52_33 31 18625 24275 113 := regF_ok (by decide +kernel)

private theorem b31x107_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 107 ≤ i-j) (hD : i-j ≤ 113)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 122 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 122 by omega) (show j+1 ≤ 122 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16050 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18600 : radius s j ≤ 18600
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x107_facts lower52_33_ok b31x107_16050 (by decide +kernel) hii hi
      hr hx18600
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x107_facts lower52_33_ok b31x107_18625 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=744) hx18600) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x114 : Policy := ⟨114,32,8000,193,2000,3810,1930⟩
private theorem b31x114_facts : Facts b31x114 := facts (validF_ok (by decide +kernel))
private theorem b31x114_16200 : Region b31x114 high556 31 16200 17025 122 := regF_ok (by decide +kernel)
private theorem b31x114_17050 : Region b31x114 high556 31 17050 19175 122 := regF_ok (by decide +kernel)
private theorem b31x114_19200 : Region b31x114 high556 31 19200 24275 122 := regF_ok (by decide +kernel)

private theorem b31x114_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 114 ≤ i-j) (hD : i-j ≤ 122)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 128 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 128 by omega) (show j+1 ≤ 128 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16200 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17025 : radius s j ≤ 17025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x114_facts high556_ok b31x114_16200 (by decide +kernel) hii hi
      hr hx17025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19175 : radius s j ≤ 19175
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x114_facts high556_ok b31x114_17050 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=681) hx17025) hx19175
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x114_facts high556_ok b31x114_19200 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=767) hx19175) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x123 : Policy := ⟨123,32,8000,193,2000,3810,1930⟩
private theorem b31x123_facts : Facts b31x123 := facts (validF_ok (by decide +kernel))
private theorem b31x123_16400 : Region b31x123 high596 31 16400 16425 134 := regF_ok (by decide +kernel)
private theorem b31x123_16450 : Region b31x123 high596 31 16450 16550 134 := regF_ok (by decide +kernel)
private theorem b31x123_16575 : Region b31x123 high596 31 16575 16925 134 := regF_ok (by decide +kernel)
private theorem b31x123_16950 : Region b31x123 high596 31 16950 17950 134 := regF_ok (by decide +kernel)
private theorem b31x123_17975 : Region b31x123 high596 31 17975 21100 134 := regF_ok (by decide +kernel)
private theorem b31x123_21125 : Region b31x123 high596 31 21125 24275 134 := regF_ok (by decide +kernel)

private theorem b31x123_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 123 ≤ i-j) (hD : i-j ≤ 134)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 136 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 136 by omega) (show j+1 ≤ 136 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16400 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16425 : radius s j ≤ 16425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_16400 (by decide +kernel) hii hi
      hr hx16425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16550 : radius s j ≤ 16550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_16450 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=657) hx16425) hx16550
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16925 : radius s j ≤ 16925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_16575 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=662) hx16550) hx16925
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17950 : radius s j ≤ 17950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_16950 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=677) hx16925) hx17950
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21100 : radius s j ≤ 21100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_17975 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=718) hx17950) hx21100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_21125 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=844) hx21100) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x135 : Policy := ⟨135,32,8000,193,2000,3810,1930⟩
private theorem b31x135_facts : Facts b31x135 := facts (validF_ok (by decide +kernel))
private theorem b31x135_16675 : Region b31x135 high646 31 16675 17075 145 := regF_ok (by decide +kernel)
private theorem b31x135_17100 : Region b31x135 high646 31 17100 18400 145 := regF_ok (by decide +kernel)
private theorem b31x135_18425 : Region b31x135 high646 31 18425 23100 145 := regF_ok (by decide +kernel)
private theorem b31x135_23125 : Region b31x135 high646 31 23125 24275 145 := regF_ok (by decide +kernel)

private theorem b31x135_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 135 ≤ i-j) (hD : i-j ≤ 145)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 147 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 147 by omega) (show j+1 ≤ 147 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16675 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17075 : radius s j ≤ 17075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x135_facts high646_ok b31x135_16675 (by decide +kernel) hii hi
      hr hx17075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18400 : radius s j ≤ 18400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x135_facts high646_ok b31x135_17100 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=683) hx17075) hx18400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx23100 : radius s j ≤ 23100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x135_facts high646_ok b31x135_18425 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=736) hx18400) hx23100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x135_facts high646_ok b31x135_23125 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=924) hx23100) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x146 : Policy := ⟨146,32,8000,193,2000,3810,1930⟩
private theorem b31x146_facts : Facts b31x146 := facts (validF_ok (by decide +kernel))
private theorem b31x146_16925 : Region b31x146 high646 31 16925 16950 147 := regF_ok (by decide +kernel)
private theorem b31x146_16975 : Region b31x146 high646 31 16975 17100 147 := regF_ok (by decide +kernel)
private theorem b31x146_17125 : Region b31x146 high646 31 17125 17525 147 := regF_ok (by decide +kernel)
private theorem b31x146_17550 : Region b31x146 high646 31 17550 18850 147 := regF_ok (by decide +kernel)
private theorem b31x146_18875 : Region b31x146 high646 31 18875 23450 147 := regF_ok (by decide +kernel)
private theorem b31x146_23475 : Region b31x146 high646 31 23475 24275 147 := regF_ok (by decide +kernel)

private theorem b31x146_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 146 ≤ i-j) (hD : i-j ≤ 147)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 157 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 157 by omega) (show j+1 ≤ 157 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16925 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16950 : radius s j ≤ 16950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_16925 (by decide +kernel) hii hi
      hr hx16950
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17100 : radius s j ≤ 17100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_16975 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=678) hx16950) hx17100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17525 : radius s j ≤ 17525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_17125 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=684) hx17100) hx17525
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18850 : radius s j ≤ 18850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_17550 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=701) hx17525) hx18850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx23450 : radius s j ≤ 23450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_18875 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=754) hx18850) hx23450
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_23475 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=938) hx23450) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x148 : Policy := ⟨148,32,8000,193,2000,3810,1930⟩
private theorem b31x148_facts : Facts b31x148 := facts (validF_ok (by decide +kernel))
private theorem b31x148_16975 : Region b31x148 trial70_31_18 31 16975 24275 151 := regF_ok (by decide +kernel)

private theorem b31x148_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 148 ≤ i-j) (hD : i-j ≤ 151)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 159 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 159 by omega) (show j+1 ≤ 159 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x148_facts trial70_31_18_ok b31x148_16975 (by decide +kernel) hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x152 : Policy := ⟨152,32,8000,193,2000,3810,1930⟩
private theorem b31x152_facts : Facts b31x152 := facts (validF_ok (by decide +kernel))
private theorem b31x152_17075 : Region b31x152 trial70_31_18 31 17075 17250 165 := regF_ok (by decide +kernel)
private theorem b31x152_17275 : Region b31x152 trial70_31_18 31 17275 17850 165 := regF_ok (by decide +kernel)
private theorem b31x152_17875 : Region b31x152 trial70_31_18 31 17875 19700 165 := regF_ok (by decide +kernel)
private theorem b31x152_19725 : Region b31x152 trial70_31_18 31 19725 24275 165 := regF_ok (by decide +kernel)

private theorem b31x152_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 152 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 163 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 163 by omega) (show j+1 ≤ 163 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 17075 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17250 : radius s j ≤ 17250
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x152_facts trial70_31_18_ok b31x152_17075 (by decide +kernel) hii hi
      hr hx17250
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17850 : radius s j ≤ 17850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x152_facts trial70_31_18_ok b31x152_17275 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=690) hx17250) hx17850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19700 : radius s j ≤ 19700
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x152_facts trial70_31_18_ok b31x152_17875 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=714) hx17850) hx19700
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x152_facts trial70_31_18_ok b31x152_19725 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=788) hx19700) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid31 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  by_cases h57 : i-j ≤ 57
  · exact b31x50_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h69 : i-j ≤ 69
  · exact b31x58_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h83 : i-j ≤ 83
  · exact b31x70_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h92 : i-j ≤ 92
  · exact b31x84_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h94 : i-j ≤ 94
  · exact b31x93_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h97 : i-j ≤ 97
  · exact b31x95_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h106 : i-j ≤ 106
  · exact b31x98_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h113 : i-j ≤ 113
  · exact b31x107_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h122 : i-j ≤ 122
  · exact b31x114_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h134 : i-j ≤ 134
  · exact b31x123_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h145 : i-j ≤ 145
  · exact b31x135_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h147 : i-j ≤ 147
  · exact b31x146_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h151 : i-j ≤ 151
  · exact b31x148_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b31x152_reject hp hs hS hj hJ (by omega) (by omega) hm hn

open FineGate.Force.Curved.CutBills

/-- Exclusion on the actual real-valued candidate, prior to any price rounding.
The two estimates on jump and displacement are explicit inputs. -/
theorem exclude_top44 {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (13:ℝ) 20)
    (hr : R (p.fit T) U ∈ Ico (0.31:ℝ) 0.32)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hg : 4.4 ≤ U-leftSignal T (x+q)) (hD : 1.25 ≤ U-(x+q)) : False := by
  have hq' : 1.2 < q := by linarith only [hq.1]
  let s := ⌊4*(x-10)⌋₊
  have hs : 12 ≤ s := by
    apply Nat.le_floor
    norm_num
    linarith only [ha.1]
  have he : x ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(x-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(x-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 40 := by
    have h := he.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 40 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ x < 20 := iff_of_true hS ha.2
  have h₆ : s < 60 ↔ x < 25 := iff_of_true (by omega) (by linarith only [ha.2])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi he.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) he hc' h₆
    (Rows40.marks hi (by linarith only [ha.1])) hq' hu hc hh (next:=false) (by simp)
  have hv := hh.vCell
  unfold floorV at hv
  have hkl : 31 ≤ k := by
    have h : (30:ℝ) < k := by linarith only [hr.1,hv.2]
    have h' : 30 < k := by exact_mod_cast h
    omega
  have hku : k < 32 := by
    exact_mod_cast (show (k:ℝ) < 32 by linarith only [hr.2,hv.1])
  obtain ⟨_,hJ,hd,hU,_⟩ := early_limits hp hrow hS (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hd' : 50 ≤ i-j := by
    have h := hh.dCell.2
    unfold floorD node at h
    have h' : j + 49 < i := by
      exact_mod_cast (show (j:ℝ)+49 < i by linarith only [h,hD])
    omega
  have hm := (Rows60.exact_price hn.gate (by omega)).1
  have hb := bills (m0:=44) ht hp hk hi ho hc he hh (by omega) (by norm_num; linarith only [hg])
  have heq : k=31 := by omega
  subst k
  exact grid31 hp hs hS hj hJ hd' (by omega) hm hb

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end
end
