/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows34Upper63

public import WitsBenchmark.BP_V14CP94Depot033_M
public import WitsBenchmark.V14GainTrace

/- Source module: V14NewRapidRows34Upper57 -/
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

private theorem cell820_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 118 ≤ j) (hJ : j ≤ 127) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,42,2,47,3⟩ 34 118 := by decide +kernel
  have hU : i ≤ 175 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 49 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu163 : i ≤ 163
  · exact press (l:=145) (U:=163) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=164) (U:=175) (K:=60) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 128 ≤ j) (hJ : j ≤ 131) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,1,44,2,50,2⟩ 34 128 := by decide +kernel
  have hU : i ≤ 189 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 59 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu165 : i ≤ 165
  · exact press (l:=145) (U:=165) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu178 : i ≤ 178
  · exact press (l:=166) (U:=178) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu185 : i ≤ 185
  · exact press (l:=179) (U:=185) (K:=60) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=186) (U:=189) (K:=58) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_132 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 132 ≤ j) (hJ : j ≤ 133) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,45,2,50,3⟩ 34 132 := by decide +kernel
  have hU : i ≤ 190 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 58 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu166 : i ≤ 166
  · exact press (l:=145) (U:=166) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu179 : i ≤ 179
  · exact press (l:=167) (U:=179) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=180) (U:=186) (K:=62) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=187) (U:=190) (K:=60) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_134 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 134 ≤ j) (hJ : j ≤ 136) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,3⟩ 34 134 := by decide +kernel
  have hU : i ≤ 191 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu167 : i ≤ 167
  · exact press (l:=145) (U:=167) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu181 : i ≤ 181
  · exact press (l:=168) (U:=181) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=182) (U:=187) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=188) (U:=190) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=191) (U:=191) (K:=62) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_137 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 137 ≤ j) (hJ : j ≤ 137) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,1,46,2,52,2⟩ 34 137 := by decide +kernel
  have hU : i ≤ 191 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 55 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu167 : i ≤ 167
  · exact press (l:=145) (U:=167) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu181 : i ≤ 181
  · exact press (l:=168) (U:=181) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=182) (U:=187) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=188) (U:=189) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=190) (U:=190) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=191) (U:=191) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_138 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 138 ≤ j) (hJ : j ≤ 142) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,2,52,3⟩ 34 138 := by decide +kernel
  have hU : i ≤ 192 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 51 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu168 : i ≤ 168
  · exact press (l:=145) (U:=168) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=169) (U:=182) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=183) (U:=188) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=189) (U:=191) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=192) (U:=192) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 143 ≤ j) (hJ : j ≤ 147) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨42,2,47,2,53,3⟩ 34 143 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 47 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu170 : i ≤ 170
  · exact press (l:=147) (U:=170) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu184 : i ≤ 184
  · exact press (l:=171) (U:=184) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=185) (U:=190) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=191) (U:=192) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=193) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_148 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 148 ≤ j) (hJ : j ≤ 152) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,3,54,3⟩ 34 148 := by decide +kernel
  have hU : i ≤ 194 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 43 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=152) (U:=174) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=175) (U:=187) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=188) (U:=192) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=194) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_153 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 153 ≤ j) (hJ : j ≤ 159) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨44,2,49,3,55,3⟩ 34 153 := by decide +kernel
  have hU : i ≤ 195 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 37 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu178 : i ≤ 178
  · exact press (l:=157) (U:=178) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=179) (U:=189) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=190) (U:=194) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=195) (U:=195) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_160 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 160 ≤ j) (hJ : j ≤ 170) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨46,2,51,2,57,3⟩ 34 160 := by decide +kernel
  have hU : i ≤ 198 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 29 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=164) (U:=183) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=184) (U:=193) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=194) (U:=197) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=198) (U:=198) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_171 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 171 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨48,2,53,3,59,3⟩ 34 171 := by decide +kernel
  have hU : i ≤ 200 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 20 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu190 : i ≤ 190
  · exact press (l:=175) (U:=190) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=191) (U:=197) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=198) (U:=200) (K:=63) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread820 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 57 ≤ k) (hK : k < 63) (hn : Necessary p false s i j k m L β ξ c y w) :
    820 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 118 ≤ j := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hl : j+1 ≤ 118 := by omega
    have hh := Nat.mul_le_mul hl hl
    omega
  by_cases h127 : j ≤ 127
  · exact cell820_118 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h131 : j ≤ 131
  · exact cell820_128 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h133 : j ≤ 133
  · exact cell820_132 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h136 : j ≤ 136
  · exact cell820_134 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h137 : j ≤ 137
  · exact cell820_137 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact cell820_138 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h147 : j ≤ 147
  · exact cell820_143 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h152 : j ≤ 152
  · exact cell820_148 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h159 : j ≤ 159
  · exact cell820_153 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h170 : j ≤ 170
  · exact cell820_160 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell820_171 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid61E_lower41_64 : Gain.Quote := {lower41_64 with k := 62}
private theorem bid61E_lower41_64_ok : Gain.Good bid61E_lower41_64 :=
  limit_quote lower41_64_ok (k:=62) (by decide)
private theorem band61E_21 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21650 24275 525 700 3479 := by rwk
private theorem band61E_29 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21700 24275 725 900 3310 := by rwk
private theorem band61E_37 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21750 24275 925 1100 3151 := by rwk
private theorem band61E_45 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21800 24275 1125 1250 3001 := by rwk
private theorem band61E_51 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21850 24275 1275 1375 2894 := by rwk
private theorem band61E_56 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21900 24275 1400 1475 2809 := by rwk
private def bid61E_lower42_69 : Gain.Quote := {lower42_69 with k := 62}
private theorem bid61E_lower42_69_ok : Gain.Good bid61E_lower42_69 :=
  limit_quote lower42_69_ok (k:=62) (by decide)
private theorem band61E_60 :
    Gain.Rows60Rapid.Band bid61E_lower42_69 61 21950 24275 1500 1575 2743 := by rwk
private theorem band61E_64 :
    Gain.Rows60Rapid.Band bid61E_lower42_69 61 22000 24275 1600 1650 2680 := by rwk
private theorem band61E_67 :
    Gain.Rows60Rapid.Band bid61E_lower42_69 61 22025 24275 1675 1725 2633 := by rwk
private def bid61E_high451 : Gain.Quote := {high451 with k := 62}
private theorem bid61E_high451_ok : Gain.Good bid61E_high451 :=
  limit_quote high451_ok (k:=62) (by decide)
private theorem band61E_70 :
    Gain.Rows60Rapid.Band bid61E_high451 61 22075 24275 1750 1950 2588 := by rwk
private theorem band61E_79 :
    Gain.Rows60Rapid.Band bid61E_high451 61 22175 24275 1975 2100 2458 := by rwk
private def bid61E_high51 : Gain.Quote := {high51 with k := 62}
private theorem bid61E_high51_ok : Gain.Good bid61E_high51 :=
  limit_quote high51_ok (k:=62) (by decide)
private theorem band61E_85 :
    Gain.Rows60Rapid.Band bid61E_high51 61 22275 24275 2125 2800 2377 := by rwk
private theorem band61E_113 :
    Gain.Rows60Rapid.Band bid61E_high51 61 22700 24275 2825 2900 2047 := by rwk

theorem range61E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 820 ≤ spanGap i j)
    (hk : 61 ≤ k) (hK : k ≤ 62) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 21 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=63) (J:=181) (Z:=21) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 116 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h28 : i-j ≤ 28
  · have hj' := Rows40.cornerSplitJ (d:=21) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_21 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h36 : i-j ≤ 36
  · have hj' := Rows40.cornerSplitJ (d:=29) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h44 : i-j ≤ 44
  · have hj' := Rows40.cornerSplitJ (d:=37) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_37 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h50 : i-j ≤ 50
  · have hj' := Rows40.cornerSplitJ (d:=45) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h55 : i-j ≤ 55
  · have hj' := Rows40.cornerSplitJ (d:=51) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_51 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hj' := Rows40.cornerSplitJ (d:=56) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h63 : i-j ≤ 63
  · have hj' := Rows40.cornerSplitJ (d:=60) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower42_69_ok band61E_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=64) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower42_69_ok band61E_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower42_69_ok band61E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_high451_ok band61E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h84 : i-j ≤ 84
  · have hj' := Rows40.cornerSplitJ (d:=79) (t:=147) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_high451_ok band61E_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h112 : i-j ≤ 112
  · have hj' := Rows40.cornerSplitJ (d:=85) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_high51_ok band61E_85 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=113) (t:=168) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid61E_high51_ok band61E_113 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid57E_lower41_64 : Gain.Quote := {lower41_64 with k := 60}
private theorem bid57E_lower41_64_ok : Gain.Good bid57E_lower41_64 :=
  limit_quote lower41_64_ok (k:=60) (by decide)
private theorem band57E_24 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21500 24275 600 700 3137 := by rwk
private theorem band57E_29 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21525 24275 725 850 3021 := by rwk
private theorem band57E_35 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21575 24275 875 975 2889 := by rwk
private theorem band57E_40 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21600 24275 1000 1100 2784 := by rwk
private theorem band57E_45 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21650 24275 1125 1200 2684 := by rwk
private theorem band57E_49 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21700 24275 1225 1300 2606 := by rwk
private theorem band57E_53 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21725 24275 1325 1375 2532 := by rwk
private theorem band57E_56 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21750 24275 1400 1450 2478 := by rwk
private theorem band57E_59 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21800 24275 1475 1500 2425 := by rwk
private theorem band57E_61 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21825 24275 1525 1550 2391 := by rwk
private def bid57E_lower42_69 : Gain.Quote := {lower42_69 with k := 60}
private theorem bid57E_lower42_69_ok : Gain.Good bid57E_lower42_69 :=
  limit_quote lower42_69_ok (k:=60) (by decide)
private theorem band57E_63 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21850 24275 1575 1600 2357 := by rwk
private theorem band57E_65 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21875 24275 1625 1650 2324 := by rwk
private theorem band57E_67 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21875 24275 1675 1700 2291 := by rwk
private theorem band57E_69 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21900 24275 1725 1725 2260 := by rwk
private theorem band57E_70 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21925 24275 1750 1750 2244 := by rwk
private def bid57E_high451 : Gain.Quote := {high451 with k := 60}
private theorem bid57E_high451_ok : Gain.Good bid57E_high451 :=
  limit_quote high451_ok (k:=60) (by decide)
private theorem band57E_71 :
    Gain.Rows34Harm.HarmBand bid57E_high451 57 21925 24275 1775 1950 2228 := by rwk
private theorem band57E_79 :
    Gain.Rows34Harm.HarmBand bid57E_high451 57 22050 24275 1975 2075 2109 := by rwk
private theorem band57E_84 :
    Gain.Rows34Harm.HarmBand bid57E_high451 57 22125 24275 2100 2150 2039 := by rwk
private def bid57E_high51 : Gain.Quote := {high51 with k := 60}
private theorem bid57E_high51_ok : Gain.Good bid57E_high51 :=
  limit_quote high51_ok (k:=60) (by decide)
private theorem band57E_87 :
    Gain.Rows60Rapid.Band bid57E_high51 57 22150 24275 2175 2475 2295 := by rwk
private def bid57E_high50 : Gain.Quote := {high50 with k := 60}
private theorem bid57E_high50_ok : Gain.Good bid57E_high50 :=
  limit_quote high50_ok (k:=60) (by decide)
private theorem band57E_100 :
    Gain.Rows60Rapid.Band bid57E_high50 57 22350 24275 2500 3075 2137 := by rwk

theorem range57E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 820 ≤ spanGap i j)
    (hk : 57 ≤ k) (hK : k ≤ 60) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 24 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=61) (J:=177) (Z:=24) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 123 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h28 : i-j ≤ 28
  · have hj' := Rows40.cornerSplitJ (d:=24) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_24 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h34 : i-j ≤ 34
  · have hj' := Rows40.cornerSplitJ (d:=29) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h39 : i-j ≤ 39
  · have hj' := Rows40.cornerSplitJ (d:=35) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_35 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h44 : i-j ≤ 44
  · have hj' := Rows40.cornerSplitJ (d:=40) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_40 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h48 : i-j ≤ 48
  · have hj' := Rows40.cornerSplitJ (d:=45) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h52 : i-j ≤ 52
  · have hj' := Rows40.cornerSplitJ (d:=49) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h55 : i-j ≤ 55
  · have hj' := Rows40.cornerSplitJ (d:=53) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_53 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h58 : i-j ≤ 58
  · have hj' := Rows40.cornerSplitJ (d:=56) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h60 : i-j ≤ 60
  · have hj' := Rows40.cornerSplitJ (d:=59) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_59 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h62 : i-j ≤ 62
  · have hj' := Rows40.cornerSplitJ (d:=61) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h64 : i-j ≤ 64
  · have hj' := Rows40.cornerSplitJ (d:=63) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_63 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h68 : i-j ≤ 68
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=69) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h70 : i-j ≤ 70
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h78 : i-j ≤ 78
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_high451_ok band57E_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=79) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_high451_ok band57E_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h86 : i-j ≤ 86
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_high451_ok band57E_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h99 : i-j ≤ 99
  · have hj' := Rows40.cornerSplitJ (d:=87) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid57E_high51_ok band57E_87 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=100) (t:=154) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid57E_high50_ok band57E_100 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below57 : Below 34 57 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below63 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread820 hp hr hs hS hk hu hn
  by_cases h61 : 61 ≤ k
  · exact range61E hp hs hS hj hJ hg h61 (by omega) hd hc hn
  exact range57E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual57 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.57 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (57:ℕ))
    below57 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end
end

/- Source module: V14NewRapidRows34Upper51 -/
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

private theorem cell840_107 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 107 ≤ j) (hJ : j ≤ 119) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨34,2,39,2,45,3⟩ 34 107 := by decide +kernel
  have hU : i ≤ 171 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 53 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu164 : i ≤ 164
  · exact press (l:=145) (U:=164) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=165) (U:=171) (K:=53) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 120 ≤ j) (hJ : j ≤ 126) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,42,2,48,2⟩ 34 120 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 68 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu167 : i ≤ 167
  · exact press (l:=145) (U:=167) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu181 : i ≤ 181
  · exact press (l:=168) (U:=181) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=182) (U:=188) (K:=55) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=189) (U:=192) (K:=53) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=193) (K:=52) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_127 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 127 ≤ j) (hJ : j ≤ 129) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,2,44,2,49,3⟩ 34 127 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu168 : i ≤ 168
  · exact press (l:=145) (U:=168) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=169) (U:=182) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=183) (U:=188) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=189) (U:=191) (K:=56) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=192) (U:=193) (K:=55) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_130 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 130 ≤ j) (hJ : j ≤ 133) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,44,2,50,3⟩ 34 130 := by decide +kernel
  have hU : i ≤ 194 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 62 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu169 : i ≤ 169
  · exact press (l:=145) (U:=169) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu184 : i ≤ 184
  · exact press (l:=170) (U:=184) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=185) (U:=190) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=191) (U:=192) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=193) (U:=193) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=194) (U:=194) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_134 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 134 ≤ j) (hJ : j ≤ 137) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,3⟩ 34 134 := by decide +kernel
  have hU : i ≤ 195 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 59 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu170 : i ≤ 170
  · exact press (l:=145) (U:=170) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu185 : i ≤ 185
  · exact press (l:=171) (U:=185) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=186) (U:=192) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=193) (U:=194) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=195) (U:=195) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_138 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 138 ≤ j) (hJ : j ≤ 142) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,2,52,3⟩ 34 138 := by decide +kernel
  have hU : i ≤ 196 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 55 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu171 : i ≤ 171
  · exact press (l:=145) (U:=171) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=172) (U:=187) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=188) (U:=193) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=194) (U:=195) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=196) (U:=196) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 143 ≤ j) (hJ : j ≤ 148) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨42,2,47,2,53,3⟩ 34 143 := by decide +kernel
  have hU : i ≤ 197 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 50 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu173 : i ≤ 173
  · exact press (l:=147) (U:=173) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=174) (U:=188) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=189) (U:=194) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=195) (U:=197) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_149 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 149 ≤ j) (hJ : j ≤ 155) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,3,54,3⟩ 34 149 := by decide +kernel
  have hU : i ≤ 199 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 45 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu178 : i ≤ 178
  · exact press (l:=153) (U:=178) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=179) (U:=191) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu196 : i ≤ 196
  · exact press (l:=192) (U:=196) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=197) (U:=198) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=199) (U:=199) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_156 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 156 ≤ j) (hJ : j ≤ 165) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,2,56,3⟩ 34 156 := by decide +kernel
  have hU : i ≤ 201 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 37 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=160) (U:=183) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=184) (U:=195) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=196) (U:=199) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=200) (U:=201) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_166 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 166 ≤ j) (hJ : j ≤ 176) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨47,2,52,3,58,3⟩ 34 166 := by decide +kernel
  have hU : i ≤ 203 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 28 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu190 : i ≤ 190
  · exact press (l:=170) (U:=190) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=191) (U:=199) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu202 : i ≤ 202
  · exact press (l:=200) (U:=202) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=203) (U:=203) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_177 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 177 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨49,3,55,2,61,3⟩ 34 177 := by decide +kernel
  have hU : i ≤ 204 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 24 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu198 : i ≤ 198
  · exact press (l:=181) (U:=198) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=199) (U:=204) (K:=57) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread840 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 51 ≤ k) (hK : k < 57) (hn : Necessary p false s i j k m L β ξ c y w) :
    840 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 107 ≤ j := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hl : j+1 ≤ 107 := by omega
    have hh := Nat.mul_le_mul hl hl
    omega
  by_cases h119 : j ≤ 119
  · exact cell840_107 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h126 : j ≤ 126
  · exact cell840_120 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h129 : j ≤ 129
  · exact cell840_127 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h133 : j ≤ 133
  · exact cell840_130 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h137 : j ≤ 137
  · exact cell840_134 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact cell840_138 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h148 : j ≤ 148
  · exact cell840_143 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h155 : j ≤ 155
  · exact cell840_149 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h165 : j ≤ 165
  · exact cell840_156 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h176 : j ≤ 176
  · exact cell840_166 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell840_177 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid53E_lower42_59 : Gain.Quote := {lower42_59 with k := 56}
private theorem bid53E_lower42_59_ok : Gain.Good bid53E_lower42_59 :=
  limit_quote lower42_59_ok (k:=56) (by decide)
private theorem band53E_31 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21375 24275 775 950 2824 := by rwk
private theorem band53E_39 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21425 24275 975 1125 2654 := by rwk
private theorem band53E_46 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21500 24275 1150 1275 2514 := by rwk
private theorem band53E_52 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21550 24275 1300 1425 2402 := by rwk
private theorem band53E_58 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21625 24275 1450 1550 2296 := by rwk
private theorem band53E_63 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21675 24275 1575 1650 2212 := by rwk
private theorem band53E_67 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21725 24275 1675 1725 2148 := by rwk
private def bid53E_lower43_59 : Gain.Quote := {lower43_59 with k := 56}
private theorem bid53E_lower43_59_ok : Gain.Good bid53E_lower43_59 :=
  limit_quote lower43_59_ok (k:=56) (by decide)
private theorem band53E_70 :
    Gain.Rows34Harm.HarmBand bid53E_lower43_59 53 21775 24275 1750 1900 2102 := by rwk
private theorem band53E_77 :
    Gain.Rows34Harm.HarmBand bid53E_lower43_59 53 21875 24275 1925 2025 1999 := by rwk
private def bid53E_high980 : Gain.Quote := {high980 with k := 56}
private theorem bid53E_high980_ok : Gain.Good bid53E_high980 :=
  limit_quote high980_ok (k:=56) (by decide)
private theorem band53E_82 :
    Gain.Rows34Harm.HarmBand bid53E_high980 53 21950 24275 2050 2450 1930 := by rwk
private theorem band53E_99 :
    Gain.Rows34Harm.HarmBand bid53E_high980 53 22225 24275 2475 2675 1720 := by rwk
private def bid53E_high50 : Gain.Quote := {high50 with k := 56}
private theorem bid53E_high50_ok : Gain.Good bid53E_high50 :=
  limit_quote high50_ok (k:=56) (by decide)
private theorem band53E_108 :
    Gain.Rows60Rapid.Band bid53E_high50 53 22375 24275 2700 2925 1942 := by rwk
private def bid53E_high600 : Gain.Quote := {high600 with k := 56}
private theorem bid53E_high600_ok : Gain.Good bid53E_high600 :=
  limit_quote high600_ok (k:=56) (by decide)
private theorem band53E_118 :
    Gain.Rows60Rapid.Band bid53E_high600 53 22550 24275 2950 3225 1841 := by rwk

theorem range53E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 840 ≤ spanGap i j)
    (hk : 53 ≤ k) (hK : k ≤ 56) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 31 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=57) (J:=173) (Z:=31) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 129 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h38 : i-j ≤ 38
  · have hj' := Rows40.cornerSplitJ (d:=31) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_31 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h45 : i-j ≤ 45
  · have hj' := Rows40.cornerSplitJ (d:=39) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_39 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h51 : i-j ≤ 51
  · have hj' := Rows40.cornerSplitJ (d:=46) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h57 : i-j ≤ 57
  · have hj' := Rows40.cornerSplitJ (d:=52) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_52 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h62 : i-j ≤ 62
  · have hj' := Rows40.cornerSplitJ (d:=58) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=63) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_63 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h76 : i-j ≤ 76
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower43_59_ok band53E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h81 : i-j ≤ 81
  · have hj' := Rows40.cornerSplitJ (d:=77) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower43_59_ok band53E_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h98 : i-j ≤ 98
  · have hj' := Rows40.cornerSplitJ (d:=82) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_high980_ok band53E_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h107 : i-j ≤ 107
  · have hj' := Rows40.cornerSplitJ (d:=99) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_high980_ok band53E_99 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h117 : i-j ≤ 117
  · have hj' := Rows40.cornerSplitJ (d:=108) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53E_high50_ok band53E_108 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=118) (t:=162) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid53E_high600_ok band53E_118 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid52E_lower42_59 : Gain.Quote := {lower42_59 with k := 52}
private theorem bid52E_lower42_59_ok : Gain.Good bid52E_lower42_59 :=
  limit_quote lower42_59_ok (k:=52) (by decide)
private theorem band52E_35 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21375 24275 875 1100 2578 := by rwk
private theorem band52E_45 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21450 24275 1125 1325 2376 := by rwk
private theorem band52E_54 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21550 24275 1350 1525 2212 := by rwk
private theorem band52E_62 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21625 24275 1550 1675 2077 := by rwk
private theorem band52E_68 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21700 24275 1700 1775 1984 := by rwk
private def bid52E_lower44_52 : Gain.Quote := {lower44_52 with k := 52}
private theorem bid52E_lower44_52_ok : Gain.Good bid52E_lower44_52 :=
  limit_quote lower44_52_ok (k:=52) (by decide)
private theorem band52E_72 :
    Gain.Rows34Harm.HarmBand bid52E_lower44_52 52 21775 24275 1800 2300 1925 := by rwk
private def bid52E_high981 : Gain.Quote := {high981 with k := 52}
private theorem bid52E_high981_ok : Gain.Good bid52E_high981 :=
  limit_quote high981_ok (k:=52) (by decide)
private theorem band52E_93 :
    Gain.Rows34Harm.HarmBand bid52E_high981 52 22075 24275 2325 2725 1653 := by rwk
private def bid52E_high50 : Gain.Quote := {high50 with k := 52}
private theorem bid52E_high50_ok : Gain.Good bid52E_high50 :=
  limit_quote high50_ok (k:=52) (by decide)
private theorem band52E_110 :
    Gain.Rows60Rapid.Band bid52E_high50 52 22375 24275 2750 2950 1813 := by rwk
private def bid52E_high600 : Gain.Quote := {high600 with k := 52}
private theorem bid52E_high600_ok : Gain.Good bid52E_high600 :=
  limit_quote high600_ok (k:=52) (by decide)
private theorem band52E_119 :
    Gain.Rows60Rapid.Band bid52E_high600 52 22525 24275 2975 3275 1727 := by rwk

theorem range52E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 840 ≤ spanGap i j)
    (hk : 52 ≤ k) (hK : k ≤ 52) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 35 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=53) (J:=168) (Z:=35) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 131 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h44 : i-j ≤ 44
  · have hj' := Rows40.cornerSplitJ (d:=35) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_35 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h53 : i-j ≤ 53
  · have hj' := Rows40.cornerSplitJ (d:=45) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h61 : i-j ≤ 61
  · have hj' := Rows40.cornerSplitJ (d:=54) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h67 : i-j ≤ 67
  · have hj' := Rows40.cornerSplitJ (d:=62) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_62 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h71 : i-j ≤ 71
  · have hj' := Rows40.cornerSplitJ (d:=68) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h92 : i-j ≤ 92
  · have hj' := Rows40.cornerSplitJ (d:=72) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower44_52_ok band52E_72 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h109 : i-j ≤ 109
  · have hj' := Rows40.cornerSplitJ (d:=93) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_high981_ok band52E_93 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h118 : i-j ≤ 118
  · have hj' := Rows40.cornerSplitJ (d:=110) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52E_high50_ok band52E_110 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=119) (t:=161) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid52E_high600_ok band52E_119 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid51E_lower42_59 : Gain.Quote := {lower42_59 with k := 51}
private theorem bid51E_lower42_59_ok : Gain.Good bid51E_lower42_59 :=
  limit_quote lower42_59_ok (k:=51) (by decide)
private theorem band51E_36 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21325 24275 900 1050 2515 := by rwk
private theorem band51E_43 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21375 24275 1075 1200 2374 := by rwk
private theorem band51E_49 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21450 24275 1225 1350 2261 := by rwk
private theorem band51E_55 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21500 24275 1375 1475 2155 := by rwk
private theorem band51E_60 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21575 24275 1500 1575 2071 := by rwk
private theorem band51E_64 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21625 24275 1600 1650 2007 := by rwk
private theorem band51E_67 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21650 24275 1675 1700 1961 := by rwk
private theorem band51E_69 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21675 24275 1725 1725 1931 := by rwk
private def bid51E_lower43_53 : Gain.Quote := {lower43_53 with k := 51}
private theorem bid51E_lower43_53_ok : Gain.Good bid51E_lower43_53 :=
  limit_quote lower43_53_ok (k:=51) (by decide)
private theorem band51E_70 :
    Gain.Rows34Harm.HarmBand bid51E_lower43_53 51 21700 24275 1750 2050 1916 := by rwk
private def bid51E_lower45_51 : Gain.Quote := {lower45_51 with k := 51}
private theorem bid51E_lower45_51_ok : Gain.Good bid51E_lower45_51 :=
  limit_quote lower45_51_ok (k:=51) (by decide)
private theorem band51E_83 :
    Gain.Rows34Harm.HarmBand bid51E_lower45_51 51 21875 24275 2075 2550 1738 := by rwk
private def bid51E_high981 : Gain.Quote := {high981 with k := 51}
private theorem bid51E_high981_ok : Gain.Good bid51E_high981 :=
  limit_quote high981_ok (k:=51) (by decide)
private theorem band51E_103 :
    Gain.Rows34Harm.HarmBand bid51E_high981 51 22225 24275 2575 2875 1509 := by rwk
private def bid51E_high600 : Gain.Quote := {high600 with k := 51}
private theorem bid51E_high600_ok : Gain.Good bid51E_high600 :=
  limit_quote high600_ok (k:=51) (by decide)
private theorem band51E_116 :
    Gain.Rows60Rapid.Band bid51E_high600 51 22450 24275 2900 3300 1728 := by rwk

theorem range51E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 840 ≤ spanGap i j)
    (hk : 51 ≤ k) (hK : k ≤ 51) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 36 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=52) (J:=167) (Z:=36) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 132 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h42 : i-j ≤ 42
  · have hj' := Rows40.cornerSplitJ (d:=36) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_36 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h48 : i-j ≤ 48
  · have hj' := Rows40.cornerSplitJ (d:=43) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_43 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h54 : i-j ≤ 54
  · have hj' := Rows40.cornerSplitJ (d:=49) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h59 : i-j ≤ 59
  · have hj' := Rows40.cornerSplitJ (d:=55) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h63 : i-j ≤ 63
  · have hj' := Rows40.cornerSplitJ (d:=60) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=64) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h68 : i-j ≤ 68
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=69) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower43_53_ok band51E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h102 : i-j ≤ 102
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower45_51_ok band51E_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h115 : i-j ≤ 115
  · have hj' := Rows40.cornerSplitJ (d:=103) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_high981_ok band51E_103 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  have hj' := Rows40.cornerSplitJ (d:=116) (t:=158) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid51E_high600_ok band51E_116 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below51 : Below 34 51 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below57 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread840 hp hr hs hS hk hu hn
  by_cases h53 : 53 ≤ k
  · exact range53E hp hs hS hj hJ hg h53 (by omega) hd hc hn
  by_cases h52 : 52 ≤ k
  · exact range52E hp hs hS hj hJ hg h52 (by omega) hd hc hn
  exact range51E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual51 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.51 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (51:ℕ))
    below51 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end
end

/- Source module: V14NewRapidRows34Bid2_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief43_47_40


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief43_47_40
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief44_43_40


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief44_43_40
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief44_44_40


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief44_44_40
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def brief43_47_40 : Quote := ⟨43,47,40,945395633777614592,419788784637061191,747,349,80,82473464912770514944⟩
theorem brief43_47_40_ok : Good brief43_47_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief43_47_40) (h:=700) (by decide +kernel) Acc.Rows34Orders.brief43_47_40.trialOK_here Acc.Rows34Orders.brief43_47_40.pricing⟩

def brief44_43_40 : Quote := ⟨44,43,40,922337203685477632,351733980702743507,741,341,79,67523562036997439488⟩
theorem brief44_43_40_ok : Good brief44_43_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief44_43_40) (h:=695) (by decide +kernel) Acc.Rows34Orders.brief44_43_40.trialOK_here Acc.Rows34Orders.brief44_43_40.pricing⟩

def brief44_44_40 : Quote := ⟨44,44,40,922337203685477632,361903613993128801,741,343,79,70985569093854257152⟩
theorem brief44_44_40_ok : Good brief44_44_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief44_44_40) (h:=695) (by decide +kernel) Acc.Rows34Orders.brief44_44_40.trialOK_here Acc.Rows34Orders.brief44_44_40.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
end

/- Source module: V14NewRapidRows34Upper46 -/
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

private theorem cell860_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 114) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 174 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 61 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu164 : i ≤ 164
  · exact press (l:=145) (U:=164) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=165) (U:=174) (K:=49) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_115 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 115 ≤ j) (hJ : j ≤ 119) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,1,41,2,47,2⟩ 34 115 := by decide +kernel
  have hU : i ≤ 188 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 70 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu168 : i ≤ 168
  · exact press (l:=145) (U:=168) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=169) (U:=182) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=183) (U:=188) (K:=48) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 120 ≤ j) (hJ : j ≤ 123) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,42,2,48,2⟩ 34 120 := by decide +kernel
  have hU : i ≤ 196 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 74 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu171 : i ≤ 171
  · exact press (l:=145) (U:=171) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=172) (U:=186) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=187) (U:=192) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=196) (K:=49) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 124 ≤ j) (hJ : j ≤ 124) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,1,43,2,49,2⟩ 34 124 := by decide +kernel
  have hU : i ≤ 196 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 73 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu171 : i ≤ 171
  · exact press (l:=145) (U:=171) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=172) (U:=186) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=187) (U:=192) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=193) (U:=195) (K:=50) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=196) (U:=196) (K:=49) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_125 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 125 ≤ j) (hJ : j ≤ 128) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,2,43,2,49,3⟩ 34 125 := by decide +kernel
  have hU : i ≤ 197 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 70 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu172 : i ≤ 172
  · exact press (l:=145) (U:=172) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=173) (U:=188) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=189) (U:=194) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu196 : i ≤ 196
  · exact press (l:=195) (U:=196) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=197) (U:=197) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 129 ≤ j) (hJ : j ≤ 132) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,44,2,50,3⟩ 34 129 := by decide +kernel
  have hU : i ≤ 198 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 67 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu173 : i ≤ 173
  · exact press (l:=145) (U:=173) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=174) (U:=189) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=190) (U:=195) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=196) (U:=198) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 133 ≤ j) (hJ : j ≤ 139) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,2⟩ 34 133 := by decide +kernel
  have hU : i ≤ 199 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 61 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu173 : i ≤ 173
  · exact press (l:=145) (U:=173) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=174) (U:=190) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu196 : i ≤ 196
  · exact press (l:=191) (U:=196) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=197) (U:=199) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_140 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 140 ≤ j) (hJ : j ≤ 146) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,3,52,3⟩ 34 140 := by decide +kernel
  have hU : i ≤ 201 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=145) (U:=174) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=175) (U:=191) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=192) (U:=198) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=199) (U:=200) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=201) (U:=201) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_147 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 147 ≤ j) (hJ : j ≤ 156) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,3⟩ 34 147 := by decide +kernel
  have hU : i ≤ 203 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 48 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=151) (U:=180) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=181) (U:=195) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=196) (U:=201) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=202) (U:=203) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_157 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 157 ≤ j) (hJ : j ≤ 167) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,3,56,3⟩ 34 157 := by decide +kernel
  have hU : i ≤ 205 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 39 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu187 : i ≤ 187
  · exact press (l:=161) (U:=187) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=188) (U:=199) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=200) (U:=204) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=205) (U:=205) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_168 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 168 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨47,3,53,2,58,4⟩ 34 168 := by decide +kernel
  have hU : i ≤ 208 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 28 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu195 : i ≤ 195
  · exact press (l:=172) (U:=195) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=196) (U:=205) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=206) (U:=208) (K:=51) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread860 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 46 ≤ k) (hK : k < 51) (hn : Necessary p false s i j k m L β ξ c y w) :
    860 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h114 : j ≤ 114
  · exact cell860_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h119 : j ≤ 119
  · exact cell860_115 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact cell860_120 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h124 : j ≤ 124
  · exact cell860_124 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact cell860_125 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact cell860_129 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h139 : j ≤ 139
  · exact cell860_133 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h146 : j ≤ 146
  · exact cell860_140 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h156 : j ≤ 156
  · exact cell860_147 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h167 : j ≤ 167
  · exact cell860_157 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell860_168 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid48E_lower43_53 : Gain.Quote := {lower43_53 with k := 50}
private theorem bid48E_lower43_53_ok : Gain.Good bid48E_lower43_53 :=
  limit_quote lower43_53_ok (k:=50) (by decide)
private theorem band48E_40 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21225 24275 1000 1175 2392 := by rwk
private theorem band48E_48 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21300 24275 1200 1350 2239 := by rwk
private theorem band48E_55 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21375 24275 1375 1525 2114 := by rwk
private theorem band48E_62 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21475 24275 1550 1650 1999 := by rwk
private theorem band48E_67 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21550 24275 1675 1750 1922 := by rwk
private theorem band48E_71 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21600 24275 1775 1800 1863 := by rwk
private theorem band48E_73 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21625 24275 1825 1850 1834 := by rwk
private theorem band48E_75 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21650 24275 1875 1875 1807 := by rwk
private def bid48E_lower44_50 : Gain.Quote := {lower44_50 with k := 50}
private theorem bid48E_lower44_50_ok : Gain.Good bid48E_lower44_50 :=
  limit_quote lower44_50_ok (k:=50) (by decide)
private theorem band48E_76 :
    Gain.Rows34Harm.HarmBand bid48E_lower44_50 48 21675 24275 1900 2100 1793 := by rwk
private def bid48E_lower47_50 : Gain.Quote := {lower47_50 with k := 50}
private theorem bid48E_lower47_50_ok : Gain.Good bid48E_lower47_50 :=
  limit_quote lower47_50_ok (k:=50) (by decide)
private theorem band48E_85 :
    Gain.Rows34Harm.HarmBand bid48E_lower47_50 48 21800 24275 2125 2525 1676 := by rwk
private def bid48E_lower50_50 : Gain.Quote := {lower50_50 with k := 50}
private theorem bid48E_lower50_50_ok : Gain.Good bid48E_lower50_50 :=
  limit_quote lower50_50_ok (k:=50) (by decide)
private theorem band48E_102 :
    Gain.Rows34Harm.HarmBand bid48E_lower50_50 48 22100 24275 2550 2900 1485 := by rwk
private def bid48E_high600 : Gain.Quote := {high600 with k := 50}
private theorem bid48E_high600_ok : Gain.Good bid48E_high600 :=
  limit_quote high600_ok (k:=50) (by decide)
private theorem band48E_117 :
    Gain.Rows60Rapid.Band bid48E_high600 48 22375 24275 2925 3300 1691 := by rwk
private theorem band48E_133 :
    Gain.Rows60Rapid.Band bid48E_high600 48 22675 24275 3325 3425 1555 := by rwk

theorem range48E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 860 ≤ spanGap i j)
    (hk : 48 ≤ k) (hK : k ≤ 50) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 40 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=51) (J:=167) (Z:=40) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 137 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h47 : i-j ≤ 47
  · have hj' := Rows40.cornerSplitJ (d:=40) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_40 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h54 : i-j ≤ 54
  · have hj' := Rows40.cornerSplitJ (d:=48) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h61 : i-j ≤ 61
  · have hj' := Rows40.cornerSplitJ (d:=55) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=62) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_62 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h70 : i-j ≤ 70
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h72 : i-j ≤ 72
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h74 : i-j ≤ 74
  · have hj' := Rows40.cornerSplitJ (d:=73) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_73 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h75 : i-j ≤ 75
  · have hj' := Rows40.cornerSplitJ (d:=75) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_75 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h84 : i-j ≤ 84
  · have hj' := Rows40.cornerSplitJ (d:=76) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower44_50_ok band48E_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h101 : i-j ≤ 101
  · have hj' := Rows40.cornerSplitJ (d:=85) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower47_50_ok band48E_85 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h116 : i-j ≤ 116
  · have hj' := Rows40.cornerSplitJ (d:=102) (t:=144) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower50_50_ok band48E_102 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h132 : i-j ≤ 132
  · have hj' := Rows40.cornerSplitJ (d:=117) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_high600_ok band48E_117 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=133) (t:=167) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid48E_high600_ok band48E_133 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid46E_brief43_47_40 : Gain.Quote := {brief43_47_40 with k := 47}
private theorem bid46E_brief43_47_40_ok : Gain.Good bid46E_brief43_47_40 :=
  limit_quote brief43_47_40_ok (k:=47) (by decide)
private theorem band46E_43 :
    Gain.Rows34Harm.HarmBand bid46E_brief43_47_40 46 21175 24275 1075 1350 2206 := by rwk
private theorem band46E_55 :
    Gain.Rows34Harm.HarmBand bid46E_brief43_47_40 46 21300 24275 1375 1600 1990 := by rwk
private theorem band46E_65 :
    Gain.Rows34Harm.HarmBand bid46E_brief43_47_40 46 21425 24275 1625 1800 1832 := by rwk
private theorem band46E_73 :
    Gain.Rows34Harm.HarmBand bid46E_brief43_47_40 46 21550 24275 1825 1925 1717 := by rwk
private def bid46E_lower44_49 : Gain.Quote := {lower44_49 with k := 47}
private theorem bid46E_lower44_49_ok : Gain.Good bid46E_lower44_49 :=
  limit_quote lower44_49_ok (k:=47) (by decide)
private theorem band46E_78 :
    Gain.Rows34Harm.HarmBand bid46E_lower44_49 46 21625 24275 1950 2075 1651 := by rwk
private def bid46E_lower46_49 : Gain.Quote := {lower46_49 with k := 47}
private theorem bid46E_lower46_49_ok : Gain.Good bid46E_lower46_49 :=
  limit_quote lower46_49_ok (k:=47) (by decide)
private theorem band46E_84 :
    Gain.Rows34Harm.HarmBand bid46E_lower46_49 46 21725 24275 2100 2350 1576 := by rwk
private def bid46E_high982 : Gain.Quote := {high982 with k := 47}
private theorem bid46E_high982_ok : Gain.Good bid46E_high982 :=
  limit_quote high982_ok (k:=47) (by decide)
private theorem band46E_95 :
    Gain.Rows34Harm.HarmBand bid46E_high982 46 21900 24275 2375 2875 1452 := by rwk
private theorem band46E_116 :
    Gain.Rows34Harm.HarmBand bid46E_high982 46 22275 24275 2900 3100 1300 := by rwk
private def bid46E_high600 : Gain.Quote := {high600 with k := 47}
private theorem bid46E_high600_ok : Gain.Good bid46E_high600 :=
  limit_quote high600_ok (k:=47) (by decide)
private theorem band46E_125 :
    Gain.Rows60Rapid.Band bid46E_high600 46 22450 24275 3125 3300 1541 := by rwk
private def bid46E_high640 : Gain.Quote := {high640 with k := 47}
private theorem bid46E_high640_ok : Gain.Good bid46E_high640 :=
  limit_quote high640_ok (k:=47) (by decide)
private theorem band46E_133 :
    Gain.Rows60Rapid.Band bid46E_high640 46 22625 24275 3325 3500 1477 := by rwk

theorem range46E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 860 ≤ spanGap i j)
    (hk : 46 ≤ k) (hK : k ≤ 47) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 43 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=48) (J:=163) (Z:=43) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 140 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h54 : i-j ≤ 54
  · have hj' := Rows40.cornerSplitJ (d:=43) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_brief43_47_40_ok band46E_43 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h64 : i-j ≤ 64
  · have hj' := Rows40.cornerSplitJ (d:=55) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_brief43_47_40_ok band46E_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h72 : i-j ≤ 72
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_brief43_47_40_ok band46E_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := Rows40.cornerSplitJ (d:=73) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_brief43_47_40_ok band46E_73 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=78) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_lower44_49_ok band46E_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h94 : i-j ≤ 94
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_lower46_49_ok band46E_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h115 : i-j ≤ 115
  · have hj' := Rows40.cornerSplitJ (d:=95) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_high982_ok band46E_95 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h124 : i-j ≤ 124
  · have hj' := Rows40.cornerSplitJ (d:=116) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_high982_ok band46E_116 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h132 : i-j ≤ 132
  · have hj' := Rows40.cornerSplitJ (d:=125) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid46E_high600_ok band46E_125 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=133) (t:=165) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid46E_high640_ok band46E_133 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below46 : Below 34 46 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below51 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread860 hp hr hs hS hk hu hn
  by_cases h48 : 48 ≤ k
  · exact range48E hp hs hS hj hJ hg h48 (by omega) hd hc hn
  exact range46E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual46 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.46 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (46:ℕ))
    below46 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end
end

/- Source module: V14NewRapidRows34Upper42 -/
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

private theorem cell880_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 113) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 183 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 71 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu168 : i ≤ 168
  · exact press (l:=145) (U:=168) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=169) (U:=182) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=183) (U:=183) (K:=43) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_114 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 114 ≤ j) (hJ : j ≤ 117) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,1,41,2,47,2⟩ 34 114 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu171 : i ≤ 171
  · exact press (l:=145) (U:=171) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=172) (U:=187) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=188) (U:=193) (K:=45) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 118 ≤ j) (hJ : j ≤ 120) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,42,2,47,3⟩ 34 118 := by decide +kernel
  have hU : i ≤ 200 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 81 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu173 : i ≤ 173
  · exact press (l:=145) (U:=173) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=174) (U:=189) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=190) (U:=195) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=196) (U:=198) (K:=45) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=199) (U:=200) (K:=43) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_121 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 121 ≤ j) (hJ : j ≤ 123) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,42,2,48,3⟩ 34 121 := by decide +kernel
  have hU : i ≤ 200 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 78 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=145) (U:=174) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=175) (U:=190) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=191) (U:=197) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=198) (U:=199) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=200) (U:=200) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 124 ≤ j) (hJ : j ≤ 124) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,1,43,2,49,2⟩ 34 124 := by decide +kernel
  have hU : i ≤ 200 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=145) (U:=174) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=175) (U:=190) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=191) (U:=197) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=198) (U:=199) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=200) (U:=200) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_125 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 125 ≤ j) (hJ : j ≤ 128) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,2,43,2,49,3⟩ 34 125 := by decide +kernel
  have hU : i ≤ 201 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 74 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu175 : i ≤ 175
  · exact press (l:=145) (U:=175) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=176) (U:=192) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=193) (U:=198) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=199) (U:=200) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=201) (U:=201) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 129 ≤ j) (hJ : j ≤ 133) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,44,2,50,3⟩ 34 129 := by decide +kernel
  have hU : i ≤ 202 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 70 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu175 : i ≤ 175
  · exact press (l:=145) (U:=175) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=176) (U:=193) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=194) (U:=200) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=201) (U:=202) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_134 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 134 ≤ j) (hJ : j ≤ 140) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,3⟩ 34 134 := by decide +kernel
  have hU : i ≤ 204 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu176 : i ≤ 176
  · exact press (l:=145) (U:=176) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=177) (U:=194) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=195) (U:=201) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=202) (U:=203) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=204) (U:=204) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_141 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 141 ≤ j) (hJ : j ≤ 147) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,47,2,52,3⟩ 34 141 := by decide +kernel
  have hU : i ≤ 205 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 59 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu177 : i ≤ 177
  · exact press (l:=145) (U:=177) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=178) (U:=195) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu202 : i ≤ 202
  · exact press (l:=196) (U:=202) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=203) (U:=204) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=205) (U:=205) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_148 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 148 ≤ j) (hJ : j ≤ 156) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,3,54,3⟩ 34 148 := by decide +kernel
  have hU : i ≤ 207 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 52 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=152) (U:=183) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=184) (U:=199) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=200) (U:=205) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=206) (U:=207) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_157 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 157 ≤ j) (hJ : j ≤ 169) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,3,56,3⟩ 34 157 := by decide +kernel
  have hU : i ≤ 209 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 41 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu190 : i ≤ 190
  · exact press (l:=161) (U:=190) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=191) (U:=203) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu208 : i ≤ 208
  · exact press (l:=204) (U:=208) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=209) (U:=209) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 170 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨48,2,53,3,59,3⟩ 34 170 := by decide +kernel
  have hU : i ≤ 212 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 32 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu199 : i ≤ 199
  · exact press (l:=174) (U:=199) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu209 : i ≤ 209
  · exact press (l:=200) (U:=209) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=210) (U:=212) (K:=46) hp hr hs hS hj hJ ht
      (by rwk) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread880 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 42 ≤ k) (hK : k < 46) (hn : Necessary p false s i j k m L β ξ c y w) :
    880 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h113 : j ≤ 113
  · exact cell880_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact cell880_114 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h120 : j ≤ 120
  · exact cell880_118 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact cell880_121 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h124 : j ≤ 124
  · exact cell880_124 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact cell880_125 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h133 : j ≤ 133
  · exact cell880_129 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h140 : j ≤ 140
  · exact cell880_134 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h147 : j ≤ 147
  · exact cell880_141 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h156 : j ≤ 156
  · exact cell880_148 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact cell880_157 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell880_170 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid45E_lower44_49 : Gain.Quote := {lower44_49 with k := 45}
private theorem bid45E_lower44_49_ok : Gain.Good bid45E_lower44_49 :=
  limit_quote lower44_49_ok (k:=45) (by decide)
private theorem band45E_48 :
    Gain.Rows34Harm.HarmBand bid45E_lower44_49 45 21175 24275 1200 1500 2025 := by rwk
private theorem band45E_61 :
    Gain.Rows34Harm.HarmBand bid45E_lower44_49 45 21325 24275 1525 1750 1809 := by rwk
private theorem band45E_71 :
    Gain.Rows34Harm.HarmBand bid45E_lower44_49 45 21475 24275 1775 1925 1664 := by rwk
private theorem band45E_78 :
    Gain.Rows34Harm.HarmBand bid45E_lower44_49 45 21575 24275 1950 2050 1572 := by rwk
private def bid45E_lower45_49 : Gain.Quote := {lower45_49 with k := 45}
private theorem bid45E_lower45_49_ok : Gain.Good bid45E_lower45_49 :=
  limit_quote lower45_49_ok (k:=45) (by decide)
private theorem band45E_83 :
    Gain.Rows34Harm.HarmBand bid45E_lower45_49 45 21650 24275 2075 2200 1511 := by rwk
private def bid45E_lower47_50 : Gain.Quote := {lower47_50 with k := 45}
private theorem bid45E_lower47_50_ok : Gain.Good bid45E_lower47_50 :=
  limit_quote lower47_50_ok (k:=45) (by decide)
private theorem band45E_89 :
    Gain.Rows34Harm.HarmBand bid45E_lower47_50 45 21750 24275 2225 2450 1442 := by rwk
private def bid45E_high983 : Gain.Quote := {high983 with k := 45}
private theorem bid45E_high983_ok : Gain.Good bid45E_high983 :=
  limit_quote high983_ok (k:=45) (by decide)
private theorem band45E_99 :
    Gain.Rows34Harm.HarmBand bid45E_high983 45 21925 24275 2475 2975 1338 := by rwk
private def bid45E_high600 : Gain.Quote := {high600 with k := 45}
private theorem bid45E_high600_ok : Gain.Good bid45E_high600 :=
  limit_quote high600_ok (k:=45) (by decide)
private theorem band45E_120 :
    Gain.Rows60Rapid.Band bid45E_high600 45 22325 24275 3000 3125 1528 := by rwk
private theorem band45E_126 :
    Gain.Rows60Rapid.Band bid45E_high600 45 22450 24275 3150 3275 1479 := by rwk
private def bid45E_high640 : Gain.Quote := {high640 with k := 45}
private theorem bid45E_high640_ok : Gain.Good bid45E_high640 :=
  limit_quote high640_ok (k:=45) (by decide)
private theorem band45E_132 :
    Gain.Rows60Rapid.Band bid45E_high640 45 22575 24275 3300 3525 1432 := by rwk

theorem range45E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 880 ≤ spanGap i j)
    (hk : 45 ≤ k) (hK : k ≤ 45) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 48 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=46) (J:=162) (Z:=48) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 141 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h60 : i-j ≤ 60
  · have hj' := Rows40.cornerSplitJ (d:=48) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower44_49_ok band45E_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h70 : i-j ≤ 70
  · have hj' := Rows40.cornerSplitJ (d:=61) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower44_49_ok band45E_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower44_49_ok band45E_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=78) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower44_49_ok band45E_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h88 : i-j ≤ 88
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower45_49_ok band45E_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h98 : i-j ≤ 98
  · have hj' := Rows40.cornerSplitJ (d:=89) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower47_50_ok band45E_89 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h119 : i-j ≤ 119
  · have hj' := Rows40.cornerSplitJ (d:=99) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_high983_ok band45E_99 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h125 : i-j ≤ 125
  · have hj' := Rows40.cornerSplitJ (d:=120) (t:=153) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45E_high600_ok band45E_120 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hj' := Rows40.cornerSplitJ (d:=126) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45E_high600_ok band45E_126 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=132) (t:=163) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid45E_high640_ok band45E_132 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid43E_brief44_44_40 : Gain.Quote := {brief44_44_40 with k := 44}
private theorem bid43E_brief44_44_40_ok : Gain.Good bid43E_brief44_44_40 :=
  limit_quote brief44_44_40_ok (k:=44) (by decide)
private theorem band43E_49 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21075 24275 1225 1450 1963 := by rwk
private theorem band43E_59 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21225 24275 1475 1675 1797 := by rwk
private theorem band43E_68 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21350 24275 1700 1825 1664 := by rwk
private theorem band43E_74 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21425 24275 1850 1925 1582 := by rwk
private theorem band43E_78 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21500 24275 1950 2000 1531 := by rwk
private theorem band43E_81 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21550 24275 2025 2050 1495 := by rwk
private def bid43E_lower45_44 : Gain.Quote := {lower45_44 with k := 44}
private theorem bid43E_lower45_44_ok : Gain.Good bid43E_lower45_44 :=
  limit_quote lower45_44_ok (k:=44) (by decide)
private theorem band43E_83 :
    Gain.Rows34Harm.HarmBand bid43E_lower45_44 43 21575 24275 2075 2175 1471 := by rwk
private def bid43E_lower47_50 : Gain.Quote := {lower47_50 with k := 44}
private theorem bid43E_lower47_50_ok : Gain.Good bid43E_lower47_50 :=
  limit_quote lower47_50_ok (k:=44) (by decide)
private theorem band43E_88 :
    Gain.Rows34Harm.HarmBand bid43E_lower47_50 43 21675 24275 2200 2275 1415 := by rwk
private def bid43E_lower48_44 : Gain.Quote := {lower48_44 with k := 44}
private theorem bid43E_lower48_44_ok : Gain.Good bid43E_lower48_44 :=
  limit_quote lower48_44_ok (k:=44) (by decide)
private theorem band43E_92 :
    Gain.Rows34Harm.HarmBand bid43E_lower48_44 43 21725 24275 2300 2525 1372 := by rwk
private def bid43E_high983 : Gain.Quote := {high983 with k := 44}
private theorem bid43E_high983_ok : Gain.Good bid43E_high983 :=
  limit_quote high983_ok (k:=44) (by decide)
private theorem band43E_102 :
    Gain.Rows34Harm.HarmBand bid43E_high983 43 21925 24275 2550 2800 1300 := by rwk
private def bid43E_high550 : Gain.Quote := {high550 with k := 44}
private theorem bid43E_high550_ok : Gain.Good bid43E_high550 :=
  limit_quote high550_ok (k:=44) (by decide)
private theorem band43E_113 :
    Gain.Rows34Harm.HarmBand bid43E_high550 43 22125 24275 2825 3100 1300 := by rwk
private def bid43E_lower60_44 : Gain.Quote := {lower60_44 with k := 44}
private theorem bid43E_lower60_44_ok : Gain.Good bid43E_lower60_44 :=
  limit_quote lower60_44_ok (k:=44) (by decide)
private def grid43E_125 : Gain.Early.Band := ⟨125,45,4862,3291,48145449⟩
private theorem grid43E_125_ok : Gain.Early.Rows40Advanced.Raised grid43E_125 := by rwk
private theorem band43E_125 :
    Gain.Rows60Rapid.FirstGrid.Region grid43E_125 bid43E_lower60_44 43 22375 24275 139 := by rwk
private def grid43E_140 : Gain.Early.Band := ⟨140,45,5525,2896,41675577⟩
private theorem grid43E_140_ok : Gain.Early.Rows40Advanced.Raised grid43E_140 := by rwk
private theorem band43E_140 :
    Gain.Rows60Rapid.FirstGrid.Region grid43E_140 bid43E_lower60_44 43 22675 24275 144 := by rwk

theorem range43E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 880 ≤ spanGap i j)
    (hk : 43 ≤ k) (hK : k ≤ 44) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 49 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=45) (J:=161) (Z:=49) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 144 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h58 : i-j ≤ 58
  · have hj' := Rows40.cornerSplitJ (d:=49) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h67 : i-j ≤ 67
  · have hj' := Rows40.cornerSplitJ (d:=59) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_59 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h73 : i-j ≤ 73
  · have hj' := Rows40.cornerSplitJ (d:=68) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := Rows40.cornerSplitJ (d:=74) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := Rows40.cornerSplitJ (d:=78) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=81) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h87 : i-j ≤ 87
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_lower45_44_ok band43E_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h91 : i-j ≤ 91
  · have hj' := Rows40.cornerSplitJ (d:=88) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_lower47_50_ok band43E_88 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h101 : i-j ≤ 101
  · have hj' := Rows40.cornerSplitJ (d:=92) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_lower48_44_ok band43E_92 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h112 : i-j ≤ 112
  · have hj' := Rows40.cornerSplitJ (d:=102) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_high983_ok band43E_102 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h124 : i-j ≤ 124
  · have hj' := Rows40.cornerSplitJ (d:=113) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_high550_ok band43E_113 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h139 : i-j ≤ 139
  · have hj' := Rows40.cornerSplitJ (d:=125) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid43E_125_ok bid43E_lower60_44_ok band43E_125 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 125 ≤ i-j; omega) (by omega)
      hk hK (by change k < 45; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=140) (t:=167) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid43E_140_ok bid43E_lower60_44_ok band43E_140 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 140 ≤ i-j; omega) (by omega)
      hk hK (by change k < 45; omega) hn
private def bid42E_brief44_43_40 : Gain.Quote := {brief44_43_40 with k := 42}
private theorem bid42E_brief44_43_40_ok : Gain.Good bid42E_brief44_43_40 :=
  limit_quote brief44_43_40_ok (k:=42) (by decide)
private theorem band42E_51 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21050 24275 1275 1500 1838 := by rwk
private theorem band42E_61 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21200 24275 1525 1725 1678 := by rwk
private theorem band42E_70 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21325 24275 1750 1875 1551 := by rwk
private theorem band42E_76 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21425 24275 1900 1975 1474 := by rwk
private theorem band42E_80 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21500 24275 2000 2025 1425 := by rwk
private theorem band42E_82 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21525 24275 2050 2075 1402 := by rwk
private def bid42E_lower45_44 : Gain.Quote := {lower45_44 with k := 42}
private theorem bid42E_lower45_44_ok : Gain.Good bid42E_lower45_44 :=
  limit_quote lower45_44_ok (k:=42) (by decide)
private theorem band42E_84 :
    Gain.Rows34Harm.HarmBand bid42E_lower45_44 42 21550 24275 2100 2150 1379 := by rwk
private def bid42E_lower46_42 : Gain.Quote := {lower46_42 with k := 42}
private theorem bid42E_lower46_42_ok : Gain.Good bid42E_lower46_42 :=
  limit_quote lower46_42_ok (k:=42) (by decide)
private theorem band42E_87 :
    Gain.Rows34Harm.HarmBand bid42E_lower46_42 42 21600 24275 2175 2350 1347 := by rwk
private def bid42E_lower48_44 : Gain.Quote := {lower48_44 with k := 42}
private theorem bid42E_lower48_44_ok : Gain.Good bid42E_lower48_44 :=
  limit_quote lower48_44_ok (k:=42) (by decide)
private theorem band42E_95 :
    Gain.Rows34Harm.HarmBand bid42E_lower48_44 42 21750 24275 2375 2500 1300 := by rwk
private def bid42E_high994 : Gain.Quote := {high994 with k := 42}
private theorem bid42E_high994_ok : Gain.Good bid42E_high994 :=
  limit_quote high994_ok (k:=42) (by decide)
private def grid42E_101 : Gain.Early.Band := ⟨101,43,4856,3295,39636490⟩
private theorem grid42E_101_ok : Gain.Early.Rows40Advanced.Raised grid42E_101 := by rwk
private theorem band42E_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid42E_101 bid42E_high994 42 21850 24275 118 := by rwk
private def bid42E_high550 : Gain.Quote := {high550 with k := 42}
private theorem bid42E_high550_ok : Gain.Good bid42E_high550 :=
  limit_quote high550_ok (k:=42) (by decide)
private def grid42E_119 : Gain.Early.Band := ⟨119,43,5770,2773,33497661⟩
private theorem grid42E_119_ok : Gain.Early.Rows40Advanced.Raised grid42E_119 := by rwk
private theorem band42E_119 :
    Gain.Rows60Rapid.FirstGrid.Region grid42E_119 bid42E_high550 42 22200 24275 138 := by rwk
private def bid42E_lower60_44 : Gain.Quote := {lower60_44 with k := 42}
private theorem bid42E_lower60_44_ok : Gain.Good bid42E_lower60_44 :=
  limit_quote lower60_44_ok (k:=42) (by decide)
private def grid42E_139 : Gain.Early.Band := ⟨139,43,6689,2392,29157584⟩
private theorem grid42E_139_ok : Gain.Early.Rows40Advanced.Raised grid42E_139 := by rwk
private theorem band42E_139 :
    Gain.Rows60Rapid.FirstGrid.Region grid42E_139 bid42E_lower60_44 42 22625 24275 145 := by rwk

theorem range42E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 880 ≤ spanGap i j)
    (hk : 42 ≤ k) (hK : k ≤ 42) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 51 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=43) (J:=158) (Z:=51) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 145 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h60 : i-j ≤ 60
  · have hj' := Rows40.cornerSplitJ (d:=51) (t:=102) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_51 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=61) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h75 : i-j ≤ 75
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h79 : i-j ≤ 79
  · have hj' := Rows40.cornerSplitJ (d:=76) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h81 : i-j ≤ 81
  · have hj' := Rows40.cornerSplitJ (d:=80) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_80 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=82) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h86 : i-j ≤ 86
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_lower45_44_ok band42E_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h94 : i-j ≤ 94
  · have hj' := Rows40.cornerSplitJ (d:=87) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_lower46_42_ok band42E_87 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h100 : i-j ≤ 100
  · have hj' := Rows40.cornerSplitJ (d:=95) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_lower48_44_ok band42E_95 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h118 : i-j ≤ 118
  · have hj' := Rows40.cornerSplitJ (d:=101) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid42E_101_ok bid42E_high994_ok band42E_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 43; omega) hn
  by_cases h138 : i-j ≤ 138
  · have hj' := Rows40.cornerSplitJ (d:=119) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid42E_119_ok bid42E_high550_ok band42E_119 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 119 ≤ i-j; omega) (by omega)
      hk hK (by change k < 43; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=139) (t:=165) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid42E_139_ok bid42E_lower60_44_ok band42E_139 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 139 ≤ i-j; omega) (by omega)
      hk hK (by change k < 43; omega) hn

theorem below42 : Below 34 42 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below46 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread880 hp hr hs hS hk hu hn
  by_cases h45 : 45 ≤ k
  · exact range45E hp hs hS hj hJ hg h45 (by omega) hd hc hn
  by_cases h43 : 43 ≤ k
  · exact range43E hp hs hS hj hJ hg h43 (by omega) hd hc hn
  exact range42E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual42 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.42 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (42:ℕ))
    below42 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end
end
