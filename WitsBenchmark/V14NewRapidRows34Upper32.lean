/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BP_V14CP94Depot033_M
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.V14NewRapidRows34Upper42


/- Source module: V14NewRapidRows34Bid3_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief46_32_21


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief46_32_21
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief46_34_36


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief46_34_36
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief47_31_24


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief47_31_24
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def brief46_32_21 : Quote := ⟨46,32,21,1913849697647366912,238315244046315828,679,367,67,129344140002308390912⟩
theorem brief46_32_21_ok : Good brief46_32_21 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief46_32_21) (h:=635) (by decide +kernel) Acc.Rows34Orders.brief46_32_21.trialOK_here Acc.Rows34Orders.brief46_32_21.pricing⟩

def brief46_34_36 : Quote := ⟨46,34,36,968454063869751552,266486881134125594,704,346,72,76514219867785101312⟩
theorem brief46_34_36_ok : Good brief46_34_36 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief46_34_36) (h:=660) (by decide +kernel) Acc.Rows34Orders.brief46_34_36.trialOK_here Acc.Rows34Orders.brief46_34_36.pricing⟩

def brief47_31_24 : Quote := ⟨47,31,24,1637148536541723392,227169828132332489,678,359,67,105898025150340399104⟩
theorem brief47_31_24_ok : Good brief47_31_24 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief47_31_24) (h:=635) (by decide +kernel) Acc.Rows34Orders.brief47_31_24.trialOK_here Acc.Rows34Orders.brief47_31_24.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
end

/- Source module: V14NewRapidRows34Upper37 -/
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

private theorem cell900_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 110) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 189 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 80 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu170 : i ≤ 170
  · exact press (l:=145) (U:=170) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=171) (U:=186) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=187) (U:=189) (K:=38) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_111 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 111 ≤ j) (hJ : j ≤ 115) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨35,2,40,2,46,2⟩ 34 111 := by decide +kernel
  have hU : i ≤ 201 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 87 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=145) (U:=174) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=175) (U:=191) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=192) (U:=198) (K:=41) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=199) (U:=201) (K:=38) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_116 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 116 ≤ j) (hJ : j ≤ 118) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,41,2,47,3⟩ 34 116 := by decide +kernel
  have hU : i ≤ 203 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 86 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu175 : i ≤ 175
  · exact press (l:=145) (U:=175) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=176) (U:=193) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=194) (U:=199) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu202 : i ≤ 202
  · exact press (l:=200) (U:=202) (K:=41) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=203) (U:=203) (K:=40) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_119 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 119 ≤ j) (hJ : j ≤ 119) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,1,42,2,48,2⟩ 34 119 := by decide +kernel
  have hU : i ≤ 203 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 85 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu175 : i ≤ 175
  · exact press (l:=145) (U:=175) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=176) (U:=193) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=194) (U:=199) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=200) (U:=201) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=202) (U:=203) (K:=41) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 120 ≤ j) (hJ : j ≤ 123) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,42,2,48,2⟩ 34 120 := by decide +kernel
  have hU : i ≤ 204 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 82 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu176 : i ≤ 176
  · exact press (l:=145) (U:=176) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=177) (U:=194) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=195) (U:=201) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=202) (U:=203) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=204) (U:=204) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 124 ≤ j) (hJ : j ≤ 124) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,1,43,2,49,2⟩ 34 124 := by decide +kernel
  have hU : i ≤ 204 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 81 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu176 : i ≤ 176
  · exact press (l:=145) (U:=176) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=177) (U:=194) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=195) (U:=201) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=202) (U:=203) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=204) (U:=204) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_125 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 125 ≤ j) (hJ : j ≤ 128) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,2,43,2,49,3⟩ 34 125 := by decide +kernel
  have hU : i ≤ 205 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 78 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu177 : i ≤ 177
  · exact press (l:=145) (U:=177) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=178) (U:=195) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu202 : i ≤ 202
  · exact press (l:=196) (U:=202) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=203) (U:=204) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=205) (U:=205) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 129 ≤ j) (hJ : j ≤ 132) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,44,2,50,3⟩ 34 129 := by decide +kernel
  have hU : i ≤ 206 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 75 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu178 : i ≤ 178
  · exact press (l:=145) (U:=178) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=179) (U:=197) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=198) (U:=204) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=205) (U:=206) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 133 ≤ j) (hJ : j ≤ 137) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,2⟩ 34 133 := by decide +kernel
  have hU : i ≤ 207 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 71 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu179 : i ≤ 179
  · exact press (l:=145) (U:=179) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=180) (U:=198) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=199) (U:=205) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=206) (U:=207) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_138 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 138 ≤ j) (hJ : j ≤ 145) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,2,52,3⟩ 34 138 := by decide +kernel
  have hU : i ≤ 209 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu179 : i ≤ 179
  · exact press (l:=145) (U:=179) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=180) (U:=199) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu206 : i ≤ 206
  · exact press (l:=200) (U:=206) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu208 : i ≤ 208
  · exact press (l:=207) (U:=208) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=209) (U:=209) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_146 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 146 ≤ j) (hJ : j ≤ 155) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,2⟩ 34 146 := by decide +kernel
  have hU : i ≤ 211 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 57 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu185 : i ≤ 185
  · exact press (l:=150) (U:=185) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=186) (U:=203) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu209 : i ≤ 209
  · exact press (l:=204) (U:=209) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=210) (U:=211) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_156 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 156 ≤ j) (hJ : j ≤ 165) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,2,56,3⟩ 34 156 := by decide +kernel
  have hU : i ≤ 213 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 49 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu192 : i ≤ 192
  · exact press (l:=160) (U:=192) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu207 : i ≤ 207
  · exact press (l:=193) (U:=207) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu212 : i ≤ 212
  · exact press (l:=208) (U:=212) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=213) (U:=213) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell900_166 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 166 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 37 ≤ k) (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨47,2,52,3,58,3⟩ 34 166 := by decide +kernel
  have hU : i ≤ 216 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 36 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu198 : i ≤ 198
  · exact press (l:=170) (U:=198) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu210 : i ≤ 210
  · exact press (l:=199) (U:=210) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu214 : i ≤ 214
  · exact press (l:=211) (U:=214) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu215 : i ≤ 215
  · exact press (l:=215) (U:=215) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=216) (U:=216) (K:=42) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread900 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 37 ≤ k) (hK : k < 42) (hn : Necessary p false s i j k m L β ξ c y w) :
    900 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h110 : j ≤ 110
  · exact cell900_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h115 : j ≤ 115
  · exact cell900_111 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h118 : j ≤ 118
  · exact cell900_116 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h119 : j ≤ 119
  · exact cell900_119 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact cell900_120 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h124 : j ≤ 124
  · exact cell900_124 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact cell900_125 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact cell900_129 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h137 : j ≤ 137
  · exact cell900_133 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h145 : j ≤ 145
  · exact cell900_138 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h155 : j ≤ 155
  · exact cell900_146 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h165 : j ≤ 165
  · exact cell900_156 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell900_166 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid41E_lower45_44 : Gain.Quote := {lower45_44 with k := 41}
private theorem bid41E_lower45_44_ok : Gain.Good bid41E_lower45_44 :=
  limit_quote lower45_44_ok (k:=41) (by decide)
private theorem band41E_55 :
    Gain.Rows34Harm.HarmBand bid41E_lower45_44 41 21075 24275 1375 1600 1726 := by rwk
private theorem band41E_65 :
    Gain.Rows34Harm.HarmBand bid41E_lower45_44 41 21200 24275 1625 1800 1576 := by rwk
private theorem band41E_73 :
    Gain.Rows34Harm.HarmBand bid41E_lower45_44 41 21325 24275 1825 1925 1469 := by rwk
private theorem band41E_78 :
    Gain.Rows34Harm.HarmBand bid41E_lower45_44 41 21400 24275 1950 2000 1407 := by rwk
private def grid41E_81 : Gain.Early.Band := ⟨81,42,4000,4000,34035838⟩
private theorem grid41E_81_ok : Gain.Early.Rows40Advanced.Raised grid41E_81 := by rwk
private theorem band41E_81 :
    Gain.Rows60Rapid.FirstGrid.Region grid41E_81 bid41E_lower45_44 41 21475 24275 83 := by rwk
private def grid41E_84 : Gain.Early.Band := ⟨84,42,4295,3726,33591116⟩
private theorem grid41E_84_ok : Gain.Early.Rows40Advanced.Raised grid41E_84 := by rwk
private theorem band41E_84 :
    Gain.Rows60Rapid.FirstGrid.Region grid41E_84 bid41E_lower45_44 41 21525 24275 87 := by rwk
private def bid41E_lower46_42 : Gain.Quote := {lower46_42 with k := 41}
private theorem bid41E_lower46_42_ok : Gain.Good bid41E_lower46_42 :=
  limit_quote lower46_42_ok (k:=41) (by decide)
private def grid41E_88 : Gain.Early.Band := ⟨88,42,4747,3371,35113731⟩
private theorem grid41E_88_ok : Gain.Early.Rows40Advanced.Raised grid41E_88 := by rwk
private theorem band41E_88 :
    Gain.Rows60Rapid.FirstGrid.Region grid41E_88 bid41E_lower46_42 41 21575 24275 96 := by rwk
private def bid41E_high983 : Gain.Quote := {high983 with k := 41}
private theorem bid41E_high983_ok : Gain.Good bid41E_high983 :=
  limit_quote high983_ok (k:=41) (by decide)
private def grid41E_97 : Gain.Early.Band := ⟨97,42,5353,2989,33188719⟩
private theorem grid41E_97_ok : Gain.Early.Rows40Advanced.Raised grid41E_97 := by rwk
private theorem band41E_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid41E_97 bid41E_high983 41 21750 24275 112 := by rwk
private def bid41E_high560 : Gain.Quote := {high560 with k := 41}
private theorem bid41E_high560_ok : Gain.Good bid41E_high560 :=
  limit_quote high560_ok (k:=41) (by decide)
private def grid41E_113 : Gain.Early.Band := ⟨113,42,6063,2639,28024274⟩
private theorem grid41E_113_ok : Gain.Early.Rows40Advanced.Raised grid41E_113 := by rwk
private theorem band41E_113 :
    Gain.Rows60Rapid.FirstGrid.Region grid41E_113 bid41E_high560 41 22050 24275 147 := by rwk

theorem range41E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 900 ≤ spanGap i j)
    (hk : 41 ≤ k) (hK : k ≤ 41) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 55 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=42) (J:=158) (Z:=55) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 147 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h64 : i-j ≤ 64
  · have hj' := Rows40.cornerSplitJ (d:=55) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid41E_lower45_44_ok band41E_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h72 : i-j ≤ 72
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid41E_lower45_44_ok band41E_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := Rows40.cornerSplitJ (d:=73) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid41E_lower45_44_ok band41E_73 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := Rows40.cornerSplitJ (d:=78) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid41E_lower45_44_ok band41E_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=81) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41E_81_ok bid41E_lower45_44_ok band41E_81 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 81 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h87 : i-j ≤ 87
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41E_84_ok bid41E_lower45_44_ok band41E_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 84 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h96 : i-j ≤ 96
  · have hj' := Rows40.cornerSplitJ (d:=88) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41E_88_ok bid41E_lower46_42_ok band41E_88 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 88 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h112 : i-j ≤ 112
  · have hj' := Rows40.cornerSplitJ (d:=97) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41E_97_ok bid41E_high983_ok band41E_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=113) (t:=142) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1120 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41E_113_ok bid41E_high560_ok band41E_113 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 113 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
private def bid40E_lower45_44 : Gain.Quote := {lower45_44 with k := 40}
private theorem bid40E_lower45_44_ok : Gain.Good bid40E_lower45_44 :=
  limit_quote lower45_44_ok (k:=40) (by decide)
private theorem band40E_56 :
    Gain.Rows34Harm.HarmBand bid40E_lower45_44 40 21025 24275 1400 1550 1663 := by rwk
private theorem band40E_63 :
    Gain.Rows34Harm.HarmBand bid40E_lower45_44 40 21125 24275 1575 1675 1559 := by rwk
private def grid40E_68 : Gain.Early.Band := ⟨68,41,4000,4000,41840101⟩
private theorem grid40E_68_ok : Gain.Early.Rows40Advanced.Raised grid40E_68 := by rwk
private theorem band40E_68 :
    Gain.Rows60Rapid.FirstGrid.Region grid40E_68 bid40E_lower45_44 40 21200 24275 75 := by rwk
private def grid40E_76 : Gain.Early.Band := ⟨76,41,4420,3620,26607221⟩
private theorem grid40E_76_ok : Gain.Early.Rows40Advanced.Raised grid40E_76 := by rwk
private theorem band40E_76 :
    Gain.Rows60Rapid.FirstGrid.Region grid40E_76 bid40E_lower45_44 40 21325 24275 87 := by rwk
private def bid40E_lower46_42 : Gain.Quote := {lower46_42 with k := 40}
private theorem bid40E_lower46_42_ok : Gain.Good bid40E_lower46_42 :=
  limit_quote lower46_42_ok (k:=40) (by decide)
private def grid40E_88 : Gain.Early.Band := ⟨88,41,5461,2930,27469085⟩
private theorem grid40E_88_ok : Gain.Early.Rows40Advanced.Raised grid40E_88 := by rwk
private theorem band40E_88 :
    Gain.Rows60Rapid.FirstGrid.Region grid40E_88 bid40E_lower46_42 40 21550 24275 101 := by rwk
private def bid40E_high994 : Gain.Quote := {high994 with k := 40}
private theorem bid40E_high994_ok : Gain.Good bid40E_high994 :=
  limit_quote high994_ok (k:=40) (by decide)
private def grid40E_102 : Gain.Early.Band := ⟨102,41,5800,2759,21397103⟩
private theorem grid40E_102_ok : Gain.Early.Rows40Advanced.Raised grid40E_102 := by rwk
private theorem band40E_102 :
    Gain.Rows60Rapid.FirstGrid.Region grid40E_102 bid40E_high994 40 21800 24275 127 := by rwk
private def bid40E_lower60_44 : Gain.Quote := {lower60_44 with k := 40}
private theorem bid40E_lower60_44_ok : Gain.Good bid40E_lower60_44 :=
  limit_quote lower60_44_ok (k:=40) (by decide)
private def grid40E_128 : Gain.Early.Band := ⟨128,41,6439,2485,15637266⟩
private theorem grid40E_128_ok : Gain.Early.Rows40Advanced.Raised grid40E_128 := by rwk
private theorem band40E_128 :
    Gain.Rows60Rapid.FirstGrid.Region grid40E_128 bid40E_lower60_44 40 22325 24275 148 := by rwk

theorem range40E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 900 ≤ spanGap i j)
    (hk : 40 ≤ k) (hK : k ≤ 40) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 56 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=41) (J:=157) (Z:=56) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 148 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h62 : i-j ≤ 62
  · have hj' := Rows40.cornerSplitJ (d:=56) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid40E_lower45_44_ok band40E_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h67 : i-j ≤ 67
  · have hj' := Rows40.cornerSplitJ (d:=63) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid40E_lower45_44_ok band40E_63 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h75 : i-j ≤ 75
  · have hj' := Rows40.cornerSplitJ (d:=68) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid40E_68_ok bid40E_lower45_44_ok band40E_68 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 68 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h87 : i-j ≤ 87
  · have hj' := Rows40.cornerSplitJ (d:=76) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid40E_76_ok bid40E_lower45_44_ok band40E_76 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 76 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h101 : i-j ≤ 101
  · have hj' := Rows40.cornerSplitJ (d:=88) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid40E_88_ok bid40E_lower46_42_ok band40E_88 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 88 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=102) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid40E_102_ok bid40E_high994_ok band40E_102 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 102 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=128) (t:=153) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid40E_128_ok bid40E_lower60_44_ok band40E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 128 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
private def bid39E_lower45_44 : Gain.Quote := {lower45_44 with k := 39}
private theorem bid39E_lower45_44_ok : Gain.Good bid39E_lower45_44 :=
  limit_quote lower45_44_ok (k:=39) (by decide)
private theorem band39E_57 :
    Gain.Rows34Harm.HarmBand bid39E_lower45_44 39 21025 24275 1425 1525 1601 := by rwk
private theorem band39E_62 :
    Gain.Rows34Harm.HarmBand bid39E_lower45_44 39 21075 24275 1550 1600 1527 := by rwk
private def grid39E_65 : Gain.Early.Band := ⟨65,40,4000,4000,43480101⟩
private theorem grid39E_65_ok : Gain.Early.Rows40Advanced.Raised grid39E_65 := by rwk
private theorem band39E_65 :
    Gain.Rows60Rapid.FirstGrid.Region grid39E_65 bid39E_lower45_44 39 21125 24275 69 := by rwk
private def grid39E_70 : Gain.Early.Band := ⟨70,40,4000,4000,24080101⟩
private theorem grid39E_70_ok : Gain.Early.Rows40Advanced.Raised grid39E_70 := by rwk
private theorem band39E_70 :
    Gain.Rows60Rapid.FirstGrid.Region grid39E_70 bid39E_lower45_44 39 21200 24275 79 := by rwk
private def grid39E_80 : Gain.Early.Band := ⟨80,40,4793,3339,15187242⟩
private theorem grid39E_80_ok : Gain.Early.Rows40Advanced.Raised grid39E_80 := by rwk
private theorem band39E_80 :
    Gain.Rows60Rapid.FirstGrid.Region grid39E_80 bid39E_lower45_44 39 21350 24275 92 := by rwk
private def bid39E_lower48_44 : Gain.Quote := {lower48_44 with k := 39}
private theorem bid39E_lower48_44_ok : Gain.Good bid39E_lower48_44 :=
  limit_quote lower48_44_ok (k:=39) (by decide)
private def grid39E_93 : Gain.Early.Band := ⟨93,40,5580,2868,14921159⟩
private theorem grid39E_93_ok : Gain.Early.Rows40Advanced.Raised grid39E_93 := by rwk
private theorem band39E_93 :
    Gain.Rows60Rapid.FirstGrid.Region grid39E_93 bid39E_lower48_44 39 21600 24275 107 := by rwk
private def bid39E_high994 : Gain.Quote := {high994 with k := 39}
private theorem bid39E_high994_ok : Gain.Good bid39E_high994 :=
  limit_quote high994_ok (k:=39) (by decide)
private def grid39E_108 : Gain.Early.Band := ⟨108,40,5951,2689,12307281⟩
private theorem grid39E_108_ok : Gain.Early.Rows40Advanced.Raised grid39E_108 := by rwk
private theorem band39E_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid39E_108 bid39E_high994 39 21875 24275 129 := by rwk
private def bid39E_lower60_44 : Gain.Quote := {lower60_44 with k := 39}
private theorem bid39E_lower60_44_ok : Gain.Good bid39E_lower60_44 :=
  limit_quote lower60_44_ok (k:=39) (by decide)
private def grid39E_130 : Gain.Early.Band := ⟨130,40,6498,2463,10016720⟩
private theorem grid39E_130_ok : Gain.Early.Rows40Advanced.Raised grid39E_130 := by rwk
private theorem band39E_130 :
    Gain.Rows60Rapid.FirstGrid.Region grid39E_130 bid39E_lower60_44 39 22325 24275 149 := by rwk

theorem range39E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 900 ≤ spanGap i j)
    (hk : 39 ≤ k) (hK : k ≤ 39) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 57 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=40) (J:=156) (Z:=57) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 149 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h61 : i-j ≤ 61
  · have hj' := Rows40.cornerSplitJ (d:=57) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid39E_lower45_44_ok band39E_57 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h64 : i-j ≤ 64
  · have hj' := Rows40.cornerSplitJ (d:=62) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid39E_lower45_44_ok band39E_62 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39E_65_ok bid39E_lower45_44_ok band39E_65 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 65 ≤ i-j; omega) (by omega)
      hk hK (by change k < 40; omega) hn
  by_cases h79 : i-j ≤ 79
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39E_70_ok bid39E_lower45_44_ok band39E_70 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 70 ≤ i-j; omega) (by omega)
      hk hK (by change k < 40; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := Rows40.cornerSplitJ (d:=80) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39E_80_ok bid39E_lower45_44_ok band39E_80 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 80 ≤ i-j; omega) (by omega)
      hk hK (by change k < 40; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := Rows40.cornerSplitJ (d:=93) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39E_93_ok bid39E_lower48_44_ok band39E_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 93 ≤ i-j; omega) (by omega)
      hk hK (by change k < 40; omega) hn
  by_cases h129 : i-j ≤ 129
  · have hj' := Rows40.cornerSplitJ (d:=108) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39E_108_ok bid39E_high994_ok band39E_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 40; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=130) (t:=153) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39E_130_ok bid39E_lower60_44_ok band39E_130 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 130 ≤ i-j; omega) (by omega)
      hk hK (by change k < 40; omega) hn
private def bid38E_lower45_44 : Gain.Quote := {lower45_44 with k := 38}
private theorem bid38E_lower45_44_ok : Gain.Good bid38E_lower45_44 :=
  limit_quote lower45_44_ok (k:=38) (by decide)
private theorem band38E_58 :
    Gain.Rows34Harm.HarmBand bid38E_lower45_44 38 21025 24275 1450 1475 1537 := by rwk
private theorem band38E_60 :
    Gain.Rows34Harm.HarmBand bid38E_lower45_44 38 21025 24275 1500 1525 1508 := by rwk
private def grid38E_62 : Gain.Early.Band := ⟨62,39,4000,4000,45120101⟩
private theorem grid38E_62_ok : Gain.Early.Rows40Advanced.Raised grid38E_62 := by rwk
private theorem band38E_62 :
    Gain.Rows60Rapid.FirstGrid.Region grid38E_62 bid38E_lower45_44 38 21025 24275 64 := by rwk
private def grid38E_65 : Gain.Early.Band := ⟨65,39,4000,4000,33480101⟩
private theorem grid38E_65_ok : Gain.Early.Rows40Advanced.Raised grid38E_65 := by rwk
private theorem band38E_65 :
    Gain.Rows60Rapid.FirstGrid.Region grid38E_65 bid38E_lower45_44 38 21075 24275 70 := by rwk
private def grid38E_71 : Gain.Early.Band := ⟨71,39,4000,4000,10200101⟩
private theorem grid38E_71_ok : Gain.Early.Rows40Advanced.Raised grid38E_71 := by rwk
private theorem band38E_71 :
    Gain.Rows60Rapid.FirstGrid.Region grid38E_71 bid38E_lower45_44 38 21150 24275 82 := by rwk
private def grid38E_83 : Gain.Early.Band := ⟨83,39,5209,3072,9142025⟩
private theorem grid38E_83_ok : Gain.Early.Rows40Advanced.Raised grid38E_83 := by rwk
private theorem band38E_83 :
    Gain.Rows60Rapid.FirstGrid.Region grid38E_83 bid38E_lower45_44 38 21375 24275 94 := by rwk
private def bid38E_lower48_44 : Gain.Quote := {lower48_44 with k := 38}
private theorem bid38E_lower48_44_ok : Gain.Good bid38E_lower48_44 :=
  limit_quote lower48_44_ok (k:=38) (by decide)
private def grid38E_95 : Gain.Early.Band := ⟨95,39,5634,2840,8293606⟩
private theorem grid38E_95_ok : Gain.Early.Rows40Advanced.Raised grid38E_95 := by rwk
private theorem band38E_95 :
    Gain.Rows60Rapid.FirstGrid.Region grid38E_95 bid38E_lower48_44 38 21600 24275 107 := by rwk
private def bid38E_high994 : Gain.Quote := {high994 with k := 38}
private theorem bid38E_high994_ok : Gain.Good bid38E_high994 :=
  limit_quote high994_ok (k:=38) (by decide)
private def grid38E_108 : Gain.Early.Band := ⟨108,39,5962,2684,7291436⟩
private theorem grid38E_108_ok : Gain.Early.Rows40Advanced.Raised grid38E_108 := by rwk
private theorem band38E_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid38E_108 bid38E_high994 38 21850 24275 127 := by rwk
private def bid38E_high573 : Gain.Quote := {high573 with k := 38}
private theorem bid38E_high573_ok : Gain.Good bid38E_high573 :=
  limit_quote high573_ok (k:=38) (by decide)
private def grid38E_128 : Gain.Early.Band := ⟨128,39,6456,2479,6259265⟩
private theorem grid38E_128_ok : Gain.Early.Rows40Advanced.Raised grid38E_128 := by rwk
private theorem band38E_128 :
    Gain.Rows60Rapid.FirstGrid.Region grid38E_128 bid38E_high573 38 22250 24275 151 := by rwk

theorem range38E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 900 ≤ spanGap i j)
    (hk : 38 ≤ k) (hK : k ≤ 38) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 58 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=39) (J:=154) (Z:=58) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 151 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h59 : i-j ≤ 59
  · have hj' := Rows40.cornerSplitJ (d:=58) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid38E_lower45_44_ok band38E_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h61 : i-j ≤ 61
  · have hj' := Rows40.cornerSplitJ (d:=60) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid38E_lower45_44_ok band38E_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h64 : i-j ≤ 64
  · have hj' := Rows40.cornerSplitJ (d:=62) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid38E_62_ok bid38E_lower45_44_ok band38E_62 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 62 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h70 : i-j ≤ 70
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid38E_65_ok bid38E_lower45_44_ok band38E_65 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 65 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid38E_71_ok bid38E_lower45_44_ok band38E_71 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 71 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h94 : i-j ≤ 94
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid38E_83_ok bid38E_lower45_44_ok band38E_83 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 83 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := Rows40.cornerSplitJ (d:=95) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid38E_95_ok bid38E_lower48_44_ok band38E_95 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 95 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=108) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid38E_108_ok bid38E_high994_ok band38E_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=128) (t:=150) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid38E_128_ok bid38E_high573_ok band38E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 128 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
private def bid37E_lower45_44 : Gain.Quote := {lower45_44 with k := 37}
private theorem bid37E_lower45_44_ok : Gain.Good bid37E_lower45_44 :=
  limit_quote lower45_44_ok (k:=37) (by decide)
private def grid37E_59 : Gain.Early.Band := ⟨59,38,4000,4000,46760101⟩
private theorem grid37E_59_ok : Gain.Early.Rows40Advanced.Raised grid37E_59 := by rwk
private theorem band37E_59 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_59 bid37E_lower45_44 37 21025 24275 59 := by rwk
private def grid37E_60 : Gain.Early.Band := ⟨60,38,4000,4000,42880101⟩
private theorem grid37E_60_ok : Gain.Early.Rows40Advanced.Raised grid37E_60 := by rwk
private theorem band37E_60 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_60 bid37E_lower45_44 37 21025 24275 61 := by rwk
private def grid37E_62 : Gain.Early.Band := ⟨62,38,4000,4000,35120101⟩
private theorem grid37E_62_ok : Gain.Early.Rows40Advanced.Raised grid37E_62 := by rwk
private theorem band37E_62 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_62 bid37E_lower45_44 37 21025 24275 65 := by rwk
private def grid37E_66 : Gain.Early.Band := ⟨66,38,4000,4000,19600101⟩
private theorem grid37E_66_ok : Gain.Early.Rows40Advanced.Raised grid37E_66 := by rwk
private theorem band37E_66 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_66 bid37E_lower45_44 37 21025 24275 73 := by rwk
private def grid37E_74 : Gain.Early.Band := ⟨74,38,4393,3643,3406878⟩
private theorem grid37E_74_ok : Gain.Early.Rows40Advanced.Raised grid37E_74 := by rwk
private theorem band37E_74 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_74 bid37E_lower45_44 37 21175 24275 86 := by rwk
private def grid37E_87 : Gain.Early.Band := ⟨87,38,5446,2938,4650803⟩
private theorem grid37E_87_ok : Gain.Early.Rows40Advanced.Raised grid37E_87 := by rwk
private theorem band37E_87 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_87 bid37E_lower45_44 37 21400 24275 93 := by rwk
private def bid37E_lower46_42 : Gain.Quote := {lower46_42 with k := 37}
private theorem bid37E_lower46_42_ok : Gain.Good bid37E_lower46_42 :=
  limit_quote lower46_42_ok (k:=37) (by decide)
private def grid37E_94 : Gain.Early.Band := ⟨94,38,5619,2848,4361279⟩
private theorem grid37E_94_ok : Gain.Early.Rows40Advanced.Raised grid37E_94 := by rwk
private theorem band37E_94 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_94 bid37E_lower46_42 37 21525 24275 101 := by rwk
private def bid37E_high994 : Gain.Quote := {high994 with k := 37}
private theorem bid37E_high994_ok : Gain.Good bid37E_high994 :=
  limit_quote high994_ok (k:=37) (by decide)
private def grid37E_102 : Gain.Early.Band := ⟨102,38,5822,2749,4107569⟩
private theorem grid37E_102_ok : Gain.Early.Rows40Advanced.Raised grid37E_102 := by rwk
private theorem band37E_102 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_102 bid37E_high994 37 21700 24275 123 := by rwk
private def bid37E_high573 : Gain.Quote := {high573 with k := 37}
private theorem bid37E_high573_ok : Gain.Good bid37E_high573 :=
  limit_quote high573_ok (k:=37) (by decide)
private def grid37E_124 : Gain.Early.Band := ⟨124,38,6369,2513,3618505⟩
private theorem grid37E_124_ok : Gain.Early.Rows40Advanced.Raised grid37E_124 := by rwk
private theorem band37E_124 :
    Gain.Rows60Rapid.FirstGrid.Region grid37E_124 bid37E_high573 37 22150 24275 152 := by rwk

theorem range37E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 900 ≤ spanGap i j)
    (hk : 37 ≤ k) (hK : k ≤ 37) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 59 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=38) (J:=153) (Z:=59) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 152 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h59 : i-j ≤ 59
  · have hj' := Rows40.cornerSplitJ (d:=59) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_59_ok bid37E_lower45_44_ok band37E_59 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 59 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn
  by_cases h61 : i-j ≤ 61
  · have hj' := Rows40.cornerSplitJ (d:=60) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_60_ok bid37E_lower45_44_ok band37E_60 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 60 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn
  by_cases h65 : i-j ≤ 65
  · have hj' := Rows40.cornerSplitJ (d:=62) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_62_ok bid37E_lower45_44_ok band37E_62 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 62 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := Rows40.cornerSplitJ (d:=66) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_66_ok bid37E_lower45_44_ok band37E_66 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 66 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn
  by_cases h86 : i-j ≤ 86
  · have hj' := Rows40.cornerSplitJ (d:=74) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_74_ok bid37E_lower45_44_ok band37E_74 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 74 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn
  by_cases h93 : i-j ≤ 93
  · have hj' := Rows40.cornerSplitJ (d:=87) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_87_ok bid37E_lower45_44_ok band37E_87 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 87 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn
  by_cases h101 : i-j ≤ 101
  · have hj' := Rows40.cornerSplitJ (d:=94) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_94_ok bid37E_lower46_42_ok band37E_94 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 94 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := Rows40.cornerSplitJ (d:=102) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_102_ok bid37E_high994_ok band37E_102 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 102 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=124) (t:=146) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37E_124_ok bid37E_high573_ok band37E_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 124 ≤ i-j; omega) (by omega)
      hk hK (by change k < 38; omega) hn

theorem below37 : Below 34 37 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below42 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread900 hp hr hs hS hk hu hn
  by_cases h41 : 41 ≤ k
  · exact range41E hp hs hS hj hJ hg h41 (by omega) hd hc hn
  by_cases h40 : 40 ≤ k
  · exact range40E hp hs hS hj hJ hg h40 (by omega) hd hc hn
  by_cases h39 : 39 ≤ k
  · exact range39E hp hs hS hj hJ hg h39 (by omega) hd hc hn
  by_cases h38 : 38 ≤ k
  · exact range38E hp hs hS hj hJ hg h38 (by omega) hd hc hn
  exact range37E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual37 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.37 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (37:ℕ))
    below37 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end
end

/- Source module: V14NewRapidRows34Upper32 -/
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

private theorem cell920_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 109) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 198 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 90 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=145) (U:=174) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=175) (U:=191) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=192) (U:=198) (K:=36) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_110 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 110 ≤ j) (hJ : j ≤ 113) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨35,1,40,2,46,2⟩ 34 110 := by decide +kernel
  have hU : i ≤ 206 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 94 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu176 : i ≤ 176
  · exact press (l:=145) (U:=176) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=177) (U:=194) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=195) (U:=201) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=202) (U:=205) (K:=35) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=206) (U:=206) (K:=33) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_114 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 114 ≤ j) (hJ : j ≤ 115) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,1,41,2,47,2⟩ 34 114 := by decide +kernel
  have hU : i ≤ 207 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 93 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu178 : i ≤ 178
  · exact press (l:=145) (U:=178) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu196 : i ≤ 196
  · exact press (l:=179) (U:=196) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=197) (U:=203) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu206 : i ≤ 206
  · exact press (l:=204) (U:=206) (K:=36) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=207) (U:=207) (K:=35) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_116 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 116 ≤ j) (hJ : j ≤ 118) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,41,2,47,3⟩ 34 116 := by decide +kernel
  have hU : i ≤ 207 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 90 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu179 : i ≤ 179
  · exact press (l:=145) (U:=179) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=180) (U:=198) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=199) (U:=205) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=206) (U:=207) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_119 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 119 ≤ j) (hJ : j ≤ 119) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,1,42,2,48,2⟩ 34 119 := by decide +kernel
  have hU : i ≤ 207 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 89 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu179 : i ≤ 179
  · exact press (l:=145) (U:=179) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=180) (U:=198) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=199) (U:=204) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu206 : i ≤ 206
  · exact press (l:=205) (U:=206) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=207) (U:=207) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 120 ≤ j) (hJ : j ≤ 123) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,42,2,48,2⟩ 34 120 := by decide +kernel
  have hU : i ≤ 208 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 86 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=145) (U:=180) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=181) (U:=199) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu206 : i ≤ 206
  · exact press (l:=200) (U:=206) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=207) (U:=208) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 124 ≤ j) (hJ : j ≤ 124) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,1,43,2,49,2⟩ 34 124 := by decide +kernel
  have hU : i ≤ 208 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 85 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=145) (U:=180) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=181) (U:=199) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu206 : i ≤ 206
  · exact press (l:=200) (U:=206) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=207) (U:=208) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_125 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 125 ≤ j) (hJ : j ≤ 131) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,2,43,2,49,3⟩ 34 125 := by decide +kernel
  have hU : i ≤ 210 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 80 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=145) (U:=180) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=181) (U:=200) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu207 : i ≤ 207
  · exact press (l:=201) (U:=207) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu209 : i ≤ 209
  · exact press (l:=208) (U:=209) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=210) (U:=210) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_132 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 132 ≤ j) (hJ : j ≤ 137) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,45,2,50,3⟩ 34 132 := by decide +kernel
  have hU : i ≤ 211 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 75 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu181 : i ≤ 181
  · exact press (l:=145) (U:=181) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=182) (U:=201) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu208 : i ≤ 208
  · exact press (l:=202) (U:=208) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu210 : i ≤ 210
  · exact press (l:=209) (U:=210) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=211) (U:=211) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_138 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 138 ≤ j) (hJ : j ≤ 146) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,2,52,3⟩ 34 138 := by decide +kernel
  have hU : i ≤ 213 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 68 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=145) (U:=183) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=184) (U:=204) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu211 : i ≤ 211
  · exact press (l:=205) (U:=211) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=212) (U:=213) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_147 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 147 ≤ j) (hJ : j ≤ 157) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,3⟩ 34 147 := by decide +kernel
  have hU : i ≤ 215 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 59 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu188 : i ≤ 188
  · exact press (l:=151) (U:=188) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu207 : i ≤ 207
  · exact press (l:=189) (U:=207) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu213 : i ≤ 213
  · exact press (l:=208) (U:=213) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=214) (U:=215) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_158 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 158 ≤ j) (hJ : j ≤ 170) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,3,56,3⟩ 34 158 := by decide +kernel
  have hU : i ≤ 218 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 49 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu196 : i ≤ 196
  · exact press (l:=162) (U:=196) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu211 : i ≤ 211
  · exact press (l:=197) (U:=211) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu216 : i ≤ 216
  · exact press (l:=212) (U:=216) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=217) (U:=218) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell920_171 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 171 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 32 ≤ k) (hK : k < 37) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨48,2,53,3,59,3⟩ 34 171 := by decide +kernel
  have hU : i ≤ 220 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 40 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu205 : i ≤ 205
  · exact press (l:=175) (U:=205) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu217 : i ≤ 217
  · exact press (l:=206) (U:=217) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=218) (U:=220) (K:=37) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread920 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 32 ≤ k) (hK : k < 37) (hn : Necessary p false s i j k m L β ξ c y w) :
    920 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h109 : j ≤ 109
  · exact cell920_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h113 : j ≤ 113
  · exact cell920_110 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h115 : j ≤ 115
  · exact cell920_114 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h118 : j ≤ 118
  · exact cell920_116 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h119 : j ≤ 119
  · exact cell920_119 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact cell920_120 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h124 : j ≤ 124
  · exact cell920_124 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h131 : j ≤ 131
  · exact cell920_125 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h137 : j ≤ 137
  · exact cell920_132 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h146 : j ≤ 146
  · exact cell920_138 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h157 : j ≤ 157
  · exact cell920_147 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h170 : j ≤ 170
  · exact cell920_158 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell920_171 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid36E_lower46_42 : Gain.Quote := {lower46_42 with k := 36}
private theorem bid36E_lower46_42_ok : Gain.Good bid36E_lower46_42 :=
  limit_quote lower46_42_ok (k:=36) (by decide)
private def grid36E_62 : Gain.Early.Band := ⟨62,37,4000,4000,25120101⟩
private theorem grid36E_62_ok : Gain.Early.Rows40Advanced.Raised grid36E_62 := by rwk
private theorem band36E_62 :
    Gain.Rows60Rapid.FirstGrid.Region grid36E_62 bid36E_lower46_42 36 21025 24275 72 := by rwk
private def grid36E_73 : Gain.Early.Band := ⟨73,37,4501,3555,1320884⟩
private theorem grid36E_73_ok : Gain.Early.Rows40Advanced.Raised grid36E_73 := by rwk
private theorem band36E_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid36E_73 bid36E_lower46_42 36 21100 24275 89 := by rwk
private def grid36E_90 : Gain.Early.Band := ⟨90,37,5533,2892,1973889⟩
private theorem grid36E_90_ok : Gain.Early.Rows40Advanced.Raised grid36E_90 := by rwk
private theorem band36E_90 :
    Gain.Rows60Rapid.FirstGrid.Region grid36E_90 bid36E_lower46_42 36 21425 24275 97 := by rwk
private def bid36E_lower48_44 : Gain.Quote := {lower48_44 with k := 36}
private theorem bid36E_lower48_44_ok : Gain.Good bid36E_lower48_44 :=
  limit_quote lower48_44_ok (k:=36) (by decide)
private def grid36E_98 : Gain.Early.Band := ⟨98,37,5731,2792,1907345⟩
private theorem grid36E_98_ok : Gain.Early.Rows40Advanced.Raised grid36E_98 := by rwk
private theorem band36E_98 :
    Gain.Rows60Rapid.FirstGrid.Region grid36E_98 bid36E_lower48_44 36 21575 24275 102 := by rwk
private def bid36E_high994 : Gain.Quote := {high994 with k := 36}
private theorem bid36E_high994_ok : Gain.Good bid36E_high994 :=
  limit_quote high994_ok (k:=36) (by decide)
private def grid36E_103 : Gain.Early.Band := ⟨103,37,5857,2732,1877845⟩
private theorem grid36E_103_ok : Gain.Early.Rows40Advanced.Raised grid36E_103 := by rwk
private theorem band36E_103 :
    Gain.Rows60Rapid.FirstGrid.Region grid36E_103 bid36E_high994 36 21675 24275 120 := by rwk
private def bid36E_high573 : Gain.Quote := {high573 with k := 36}
private theorem bid36E_high573_ok : Gain.Good bid36E_high573 :=
  limit_quote high573_ok (k:=36) (by decide)
private def grid36E_121 : Gain.Early.Band := ⟨121,37,6309,2537,1803923⟩
private theorem grid36E_121_ok : Gain.Early.Rows40Advanced.Raised grid36E_121 := by rwk
private theorem band36E_121 :
    Gain.Rows60Rapid.FirstGrid.Region grid36E_121 bid36E_high573 36 22050 24275 153 := by rwk

theorem range36E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 920 ≤ spanGap i j)
    (hk : 36 ≤ k) (hK : k ≤ 36) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 62 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=37) (J:=154) (Z:=62) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 153 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h72 : i-j ≤ 72
  · have hj' := Rows40.cornerSplitJ (d:=62) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36E_62_ok bid36E_lower46_42_ok band36E_62 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 62 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h89 : i-j ≤ 89
  · have hj' := Rows40.cornerSplitJ (d:=73) (t:=104) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36E_73_ok bid36E_lower46_42_ok band36E_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h97 : i-j ≤ 97
  · have hj' := Rows40.cornerSplitJ (d:=90) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36E_90_ok bid36E_lower46_42_ok band36E_90 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 90 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := Rows40.cornerSplitJ (d:=98) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36E_98_ok bid36E_lower48_44_ok band36E_98 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 98 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := Rows40.cornerSplitJ (d:=103) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36E_103_ok bid36E_high994_ok band36E_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 103 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=121) (t:=142) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36E_121_ok bid36E_high573_ok band36E_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 121 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
private def bid35E_lower46_42 : Gain.Quote := {lower46_42 with k := 35}
private theorem bid35E_lower46_42_ok : Gain.Good bid35E_lower46_42 :=
  limit_quote lower46_42_ok (k:=35) (by decide)
private def grid35E_63 : Gain.Early.Band := ⟨63,36,4000,4000,11240101⟩
private theorem grid35E_63_ok : Gain.Early.Rows40Advanced.Raised grid35E_63 := by rwk
private theorem band35E_63 :
    Gain.Rows60Rapid.FirstGrid.Region grid35E_63 bid35E_lower46_42 35 21025 24275 75 := by rwk
private def grid35E_76 : Gain.Early.Band := ⟨76,36,5055,3166,517147⟩
private theorem grid35E_76_ok : Gain.Early.Rows40Advanced.Raised grid35E_76 := by rwk
private theorem band35E_76 :
    Gain.Rows60Rapid.FirstGrid.Region grid35E_76 bid35E_lower46_42 35 21100 24275 90 := by rwk
private def grid35E_91 : Gain.Early.Band := ⟨91,36,5572,2872,637686⟩
private theorem grid35E_91_ok : Gain.Early.Rows40Advanced.Raised grid35E_91 := by rwk
private theorem band35E_91 :
    Gain.Rows60Rapid.FirstGrid.Region grid35E_91 bid35E_lower46_42 35 21400 24275 94 := by rwk
private def bid35E_lower47_35 : Gain.Quote := {lower47_35 with k := 35}
private theorem bid35E_lower47_35_ok : Gain.Good bid35E_lower47_35 :=
  limit_quote lower47_35_ok (k:=35) (by decide)
private def grid35E_95 : Gain.Early.Band := ⟨95,36,5670,2822,644913⟩
private theorem grid35E_95_ok : Gain.Early.Rows40Advanced.Raised grid35E_95 := by rwk
private theorem band35E_95 :
    Gain.Rows60Rapid.FirstGrid.Region grid35E_95 bid35E_lower47_35 35 21475 24275 110 := by rwk
private def bid35E_high541 : Gain.Quote := {high541 with k := 35}
private theorem bid35E_high541_ok : Gain.Good bid35E_high541 :=
  limit_quote high541_ok (k:=35) (by decide)
private def grid35E_111 : Gain.Early.Band := ⟨111,36,6069,2637,682053⟩
private theorem grid35E_111_ok : Gain.Early.Rows40Advanced.Raised grid35E_111 := by rwk
private theorem band35E_111 :
    Gain.Rows60Rapid.FirstGrid.Region grid35E_111 bid35E_high541 35 21800 24275 133 := by rwk
private def bid35E_high596 : Gain.Quote := {high596 with k := 35}
private theorem bid35E_high596_ok : Gain.Good bid35E_high596 :=
  limit_quote high596_ok (k:=35) (by decide)
private def grid35E_134 : Gain.Early.Band := ⟨134,36,6647,2408,742655⟩
private theorem grid35E_134_ok : Gain.Early.Rows40Advanced.Raised grid35E_134 := by rwk
private theorem band35E_134 :
    Gain.Rows60Rapid.FirstGrid.Region grid35E_134 bid35E_high596 35 22300 24275 155 := by rwk

theorem range35E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 920 ≤ spanGap i j)
    (hk : 35 ≤ k) (hK : k ≤ 35) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 63 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=36) (J:=153) (Z:=63) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 155 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h75 : i-j ≤ 75
  · have hj' := Rows40.cornerSplitJ (d:=63) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid35E_63_ok bid35E_lower46_42_ok band35E_63 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 63 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h90 : i-j ≤ 90
  · have hj' := Rows40.cornerSplitJ (d:=76) (t:=104) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid35E_76_ok bid35E_lower46_42_ok band35E_76 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 76 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h94 : i-j ≤ 94
  · have hj' := Rows40.cornerSplitJ (d:=91) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid35E_91_ok bid35E_lower46_42_ok band35E_91 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 91 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := Rows40.cornerSplitJ (d:=95) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid35E_95_ok bid35E_lower47_35_ok band35E_95 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 95 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h133 : i-j ≤ 133
  · have hj' := Rows40.cornerSplitJ (d:=111) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid35E_111_ok bid35E_high541_ok band35E_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 111 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=134) (t:=152) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid35E_134_ok bid35E_high596_ok band35E_134 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 134 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
private def bid34E_brief46_34_36 : Gain.Quote := {brief46_34_36 with k := 34}
private theorem bid34E_brief46_34_36_ok : Gain.Good bid34E_brief46_34_36 :=
  limit_quote brief46_34_36_ok (k:=34) (by decide)
private def grid34E_65 : Gain.Early.Band := ⟨65,35,4172,3836,235⟩
private theorem grid34E_65_ok : Gain.Early.Rows40Advanced.Raised grid34E_65 := by rwk
private theorem band34E_65 :
    Gain.Rows60Rapid.FirstGrid.Region grid34E_65 bid34E_brief46_34_36 34 21025 24275 87 := by rwk
private def grid34E_88 : Gain.Early.Band := ⟨88,35,5512,2903,87416⟩
private theorem grid34E_88_ok : Gain.Early.Rows40Advanced.Raised grid34E_88 := by rwk
private theorem band34E_88 :
    Gain.Rows60Rapid.FirstGrid.Region grid34E_88 bid34E_brief46_34_36 34 21300 24275 99 := by rwk
private def bid34E_lower47_35 : Gain.Quote := {lower47_35 with k := 34}
private theorem bid34E_lower47_35_ok : Gain.Good bid34E_lower47_35 :=
  limit_quote lower47_35_ok (k:=34) (by decide)
private def grid34E_100 : Gain.Early.Band := ⟨100,35,5809,2755,116048⟩
private theorem grid34E_100_ok : Gain.Early.Rows40Advanced.Raised grid34E_100 := by rwk
private theorem band34E_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid34E_100 bid34E_lower47_35 34 21525 24275 107 := by rwk
private def bid34E_high995 : Gain.Quote := {high995 with k := 34}
private theorem bid34E_high995_ok : Gain.Good bid34E_high995 :=
  limit_quote high995_ok (k:=34) (by decide)
private def grid34E_108 : Gain.Early.Band := ⟨108,35,6011,2662,136559⟩
private theorem grid34E_108_ok : Gain.Early.Rows40Advanced.Raised grid34E_108 := by rwk
private theorem band34E_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid34E_108 bid34E_high995 34 21700 24275 125 := by rwk
private def bid34E_high596 : Gain.Quote := {high596 with k := 34}
private theorem bid34E_high596_ok : Gain.Good bid34E_high596 :=
  limit_quote high596_ok (k:=34) (by decide)
private def grid34E_126 : Gain.Early.Band := ⟨126,35,6461,2477,184226⟩
private theorem grid34E_126_ok : Gain.Early.Rows40Advanced.Raised grid34E_126 := by rwk
private theorem band34E_126 :
    Gain.Rows60Rapid.FirstGrid.Region grid34E_126 bid34E_high596 34 22075 24275 156 := by rwk

theorem range34E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 920 ≤ spanGap i j)
    (hk : 34 ≤ k) (hK : k ≤ 34) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 65 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=35) (J:=151) (Z:=65) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 156 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h87 : i-j ≤ 87
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34E_65_ok bid34E_brief46_34_36_ok band34E_65 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 65 ≤ i-j; omega) (by omega)
      hk hK (by change k < 35; omega) hn
  by_cases h99 : i-j ≤ 99
  · have hj' := Rows40.cornerSplitJ (d:=88) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34E_88_ok bid34E_brief46_34_36_ok band34E_88 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 88 ≤ i-j; omega) (by omega)
      hk hK (by change k < 35; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := Rows40.cornerSplitJ (d:=100) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34E_100_ok bid34E_lower47_35_ok band34E_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 35; omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := Rows40.cornerSplitJ (d:=108) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34E_108_ok bid34E_high995_ok band34E_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 35; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=126) (t:=143) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34E_126_ok bid34E_high596_ok band34E_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 126 ≤ i-j; omega) (by omega)
      hk hK (by change k < 35; omega) hn
private def bid33E_brief46_34_36 : Gain.Quote := {brief46_34_36 with k := 33}
private theorem bid33E_brief46_34_36_ok : Gain.Good bid33E_brief46_34_36 :=
  limit_quote brief46_34_36_ok (k:=33) (by decide)
private def grid33E_65 : Gain.Early.Band := ⟨65,34,4441,3603,77577⟩
private theorem grid33E_65_ok : Gain.Early.Rows40Advanced.Raised grid33E_65 := by rwk
private theorem band33E_65 :
    Gain.Rows60Rapid.FirstGrid.Region grid33E_65 bid33E_brief46_34_36 33 21025 24275 85 := by rwk
private def grid33E_86 : Gain.Early.Band := ⟨86,34,5478,2921,96⟩
private theorem grid33E_86_ok : Gain.Early.Rows40Advanced.Raised grid33E_86 := by rwk
private theorem band33E_86 :
    Gain.Rows60Rapid.FirstGrid.Region grid33E_86 bid33E_brief46_34_36 33 21200 24275 95 := by rwk
private def bid33E_lower47_33 : Gain.Quote := {lower47_33 with k := 33}
private theorem bid33E_lower47_33_ok : Gain.Good bid33E_lower47_33 :=
  limit_quote lower47_33_ok (k:=33) (by decide)
private def grid33E_96 : Gain.Early.Band := ⟨96,34,5726,2795,1514⟩
private theorem grid33E_96_ok : Gain.Early.Rows40Advanced.Raised grid33E_96 := by rwk
private theorem band33E_96 :
    Gain.Rows60Rapid.FirstGrid.Region grid33E_96 bid33E_lower47_33 33 21400 24275 105 := by rwk
private def bid33E_lower50_33 : Gain.Quote := {lower50_33 with k := 33}
private theorem bid33E_lower50_33_ok : Gain.Good bid33E_lower50_33 :=
  limit_quote lower50_33_ok (k:=33) (by decide)
private def grid33E_106 : Gain.Early.Band := ⟨106,34,5975,2678,5170⟩
private theorem grid33E_106_ok : Gain.Early.Rows40Advanced.Raised grid33E_106 := by rwk
private theorem band33E_106 :
    Gain.Rows60Rapid.FirstGrid.Region grid33E_106 bid33E_lower50_33 33 21625 24275 118 := by rwk
private def bid33E_high556 : Gain.Quote := {high556 with k := 33}
private theorem bid33E_high556_ok : Gain.Good bid33E_high556 :=
  limit_quote high556_ok (k:=33) (by decide)
private def grid33E_119 : Gain.Early.Band := ⟨119,34,6299,2541,13353⟩
private theorem grid33E_119_ok : Gain.Early.Rows40Advanced.Raised grid33E_119 := by rwk
private theorem band33E_119 :
    Gain.Rows60Rapid.FirstGrid.Region grid33E_119 bid33E_high556 33 21900 24275 134 := by rwk
private def bid33E_high596 : Gain.Quote := {high596 with k := 33}
private theorem bid33E_high596_ok : Gain.Good bid33E_high596 :=
  limit_quote high596_ok (k:=33) (by decide)
private def grid33E_135 : Gain.Early.Band := ⟨135,34,6699,2389,29008⟩
private theorem grid33E_135_ok : Gain.Early.Rows40Advanced.Raised grid33E_135 := by rwk
private theorem band33E_135 :
    Gain.Rows60Rapid.FirstGrid.Region grid33E_135 bid33E_high596 33 22250 24275 152 := by rwk
private def bid33E_lower70_44 : Gain.Quote := {lower70_44 with k := 33}
private theorem bid33E_lower70_44_ok : Gain.Good bid33E_lower70_44 :=
  limit_quote lower70_44_ok (k:=33) (by decide)
private def grid33E_153 : Gain.Early.Band := ⟨153,34,7150,2238,52358⟩
private theorem grid33E_153_ok : Gain.Early.Rows40Advanced.Raised grid33E_153 := by rwk
private theorem band33E_153 :
    Gain.Rows60Rapid.FirstGrid.Region grid33E_153 bid33E_lower70_44 33 22650 24275 157 := by rwk

theorem range33E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 920 ≤ spanGap i j)
    (hk : 33 ≤ k) (hK : k ≤ 33) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 65 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=34) (J:=151) (Z:=65) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 157 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h85 : i-j ≤ 85
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid33E_65_ok bid33E_brief46_34_36_ok band33E_65 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 65 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := Rows40.cornerSplitJ (d:=86) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid33E_86_ok bid33E_brief46_34_36_ok band33E_86 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 86 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := Rows40.cornerSplitJ (d:=96) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid33E_96_ok bid33E_lower47_33_ok band33E_96 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 96 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h118 : i-j ≤ 118
  · have hj' := Rows40.cornerSplitJ (d:=106) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid33E_106_ok bid33E_lower50_33_ok band33E_106 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 106 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h134 : i-j ≤ 134
  · have hj' := Rows40.cornerSplitJ (d:=119) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid33E_119_ok bid33E_high556_ok band33E_119 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 119 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h152 : i-j ≤ 152
  · have hj' := Rows40.cornerSplitJ (d:=135) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid33E_135_ok bid33E_high596_ok band33E_135 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 135 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=153) (t:=166) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid33E_153_ok bid33E_lower70_44_ok band33E_153 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 153 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
private def bid32E_brief46_34_36 : Gain.Quote := {brief46_34_36 with k := 32}
private theorem bid32E_brief46_34_36_ok : Gain.Good bid32E_brief46_34_36 :=
  limit_quote brief46_34_36_ok (k:=32) (by decide)
private def grid32E_66 : Gain.Early.Band := ⟨66,33,4805,3330,0⟩
private theorem grid32E_66_ok : Gain.Early.Rows40Advanced.Raised grid32E_66 := by rwk
private theorem band32E_66 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_66 bid32E_brief46_34_36 32 21025 24275 85 := by rwk
private def bid32E_brief46_32_21 : Gain.Quote := {brief46_32_21 with k := 32}
private theorem bid32E_brief46_32_21_ok : Gain.Good bid32E_brief46_32_21 :=
  limit_quote brief46_32_21_ok (k:=32) (by decide)
private def grid32E_86 : Gain.Early.Band := ⟨86,33,5493,2913,0⟩
private theorem grid32E_86_ok : Gain.Early.Rows40Advanced.Raised grid32E_86 := by rwk
private theorem band32E_86 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_86 bid32E_brief46_32_21 32 21150 24275 92 := by rwk
private def grid32E_93 : Gain.Early.Band := ⟨93,33,5665,2825,0⟩
private theorem grid32E_93_ok : Gain.Early.Rows40Advanced.Raised grid32E_93 := by rwk
private theorem band32E_93 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_93 bid32E_brief46_32_21 32 21300 24275 95 := by rwk
private def grid32E_96 : Gain.Early.Band := ⟨96,33,5743,2787,0⟩
private theorem grid32E_96_ok : Gain.Early.Rows40Advanced.Raised grid32E_96 := by rwk
private theorem band32E_96 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_96 bid32E_brief46_32_21 32 21350 24275 96 := by rwk
private def bid32E_lower47_33 : Gain.Quote := {lower47_33 with k := 32}
private theorem bid32E_lower47_33_ok : Gain.Good bid32E_lower47_33 :=
  limit_quote lower47_33_ok (k:=32) (by decide)
private def grid32E_97 : Gain.Early.Band := ⟨97,33,5765,2776,0⟩
private theorem grid32E_97_ok : Gain.Early.Rows40Advanced.Raised grid32E_97 := by rwk
private theorem band32E_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_97 bid32E_lower47_33 32 21375 24275 100 := by rwk
private def bid32E_lower48_33 : Gain.Quote := {lower48_33 with k := 32}
private theorem bid32E_lower48_33_ok : Gain.Good bid32E_lower48_33 :=
  limit_quote lower48_33_ok (k:=32) (by decide)
private def grid32E_101 : Gain.Early.Band := ⟨101,33,5869,2727,0⟩
private theorem grid32E_101_ok : Gain.Early.Rows40Advanced.Raised grid32E_101 := by rwk
private theorem band32E_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_101 bid32E_lower48_33 32 21475 24275 105 := by rwk
private def bid32E_lower50_33 : Gain.Quote := {lower50_33 with k := 32}
private theorem bid32E_lower50_33_ok : Gain.Good bid32E_lower50_33 :=
  limit_quote lower50_33_ok (k:=32) (by decide)
private def grid32E_106 : Gain.Early.Band := ⟨106,33,5990,2672,0⟩
private theorem grid32E_106_ok : Gain.Early.Rows40Advanced.Raised grid32E_106 := by rwk
private theorem band32E_106 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_106 bid32E_lower50_33 32 21575 24275 112 := by rwk
private def bid32E_lower52_33 : Gain.Quote := {lower52_33 with k := 32}
private theorem bid32E_lower52_33_ok : Gain.Good bid32E_lower52_33 :=
  limit_quote lower52_33_ok (k:=32) (by decide)
private def grid32E_113 : Gain.Early.Band := ⟨113,33,6169,2594,0⟩
private theorem grid32E_113_ok : Gain.Early.Rows40Advanced.Raised grid32E_113 := by rwk
private theorem band32E_113 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_113 bid32E_lower52_33 32 21725 24275 120 := by rwk
private def bid32E_high573 : Gain.Quote := {high573 with k := 32}
private theorem bid32E_high573_ok : Gain.Good bid32E_high573 :=
  limit_quote high573_ok (k:=32) (by decide)
private def grid32E_121 : Gain.Early.Band := ⟨121,33,6369,2513,0⟩
private theorem grid32E_121_ok : Gain.Early.Rows40Advanced.Raised grid32E_121 := by rwk
private theorem band32E_121 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_121 bid32E_high573 32 21900 24275 133 := by rwk
private def bid32E_high596 : Gain.Quote := {high596 with k := 32}
private theorem bid32E_high596_ok : Gain.Good bid32E_high596 :=
  limit_quote high596_ok (k:=32) (by decide)
private def grid32E_134 : Gain.Early.Band := ⟨134,33,6694,2391,0⟩
private theorem grid32E_134_ok : Gain.Early.Rows40Advanced.Raised grid32E_134 := by rwk
private theorem band32E_134 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_134 bid32E_high596 32 22200 24275 145 := by rwk
private def bid32E_high650 : Gain.Quote := {high650 with k := 32}
private theorem bid32E_high650_ok : Gain.Good bid32E_high650 :=
  limit_quote high650_ok (k:=32) (by decide)
private def grid32E_146 : Gain.Early.Band := ⟨146,33,6991,2289,490⟩
private theorem grid32E_146_ok : Gain.Early.Rows40Advanced.Raised grid32E_146 := by rwk
private theorem band32E_146 :
    Gain.Rows60Rapid.FirstGrid.Region grid32E_146 bid32E_high650 32 22475 24275 158 := by rwk

theorem range32E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 920 ≤ spanGap i j)
    (hk : 32 ≤ k) (hK : k ≤ 32) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 66 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=33) (J:=149) (Z:=66) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 158 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h85 : i-j ≤ 85
  · have hj' := Rows40.cornerSplitJ (d:=66) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_66_ok bid32E_brief46_34_36_ok band32E_66 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 66 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := Rows40.cornerSplitJ (d:=86) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_86_ok bid32E_brief46_32_21_ok band32E_86 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 86 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := Rows40.cornerSplitJ (d:=93) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_93_ok bid32E_brief46_32_21_ok band32E_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 93 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h96 : i-j ≤ 96
  · have hj' := Rows40.cornerSplitJ (d:=96) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_96_ok bid32E_brief46_32_21_ok band32E_96 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 96 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h100 : i-j ≤ 100
  · have hj' := Rows40.cornerSplitJ (d:=97) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_97_ok bid32E_lower47_33_ok band32E_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := Rows40.cornerSplitJ (d:=101) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_101_ok bid32E_lower48_33_ok band32E_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h112 : i-j ≤ 112
  · have hj' := Rows40.cornerSplitJ (d:=106) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_106_ok bid32E_lower50_33_ok band32E_106 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 106 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := Rows40.cornerSplitJ (d:=113) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_113_ok bid32E_lower52_33_ok band32E_113 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 113 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h133 : i-j ≤ 133
  · have hj' := Rows40.cornerSplitJ (d:=121) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_121_ok bid32E_high573_ok band32E_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 121 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  by_cases h145 : i-j ≤ 145
  · have hj' := Rows40.cornerSplitJ (d:=134) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_134_ok bid32E_high596_ok band32E_134 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 134 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=146) (t:=159) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32E_146_ok bid32E_high650_ok band32E_146 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 146 ≤ i-j; omega) (by omega)
      hk hK (by change k < 33; omega) hn

theorem below32 : Below 34 32 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below37 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread920 hp hr hs hS hk hu hn
  by_cases h36 : 36 ≤ k
  · exact range36E hp hs hS hj hJ hg h36 (by omega) hd hc hn
  by_cases h35 : 35 ≤ k
  · exact range35E hp hs hS hj hJ hg h35 (by omega) hd hc hn
  by_cases h34 : 34 ≤ k
  · exact range34E hp hs hS hj hJ hg h34 (by omega) hd hc hn
  by_cases h33 : 33 ≤ k
  · exact range33E hp hs hS hj hJ hg h33 (by omega) hd hc hn
  exact range32E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual32 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.32 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (32:ℕ))
    below32 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end
end
