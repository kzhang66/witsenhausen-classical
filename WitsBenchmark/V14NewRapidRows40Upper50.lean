/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP51Cap
public import WitsBenchmark.V14NewRapidRows40Gap

public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.V14NewRapidRows40Upper52
public import WitsBenchmark.V14NewRapidRows40Bid8_T

/- Source module: V14NewRapidRows40Spread50 -/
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

private theorem press50 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=52 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 52) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower50_105 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 105 ≤ j) (hJ : j ≤ 119) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=36) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 175 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 57 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h130 : i ≤ 130
  · exact press50 (l:=111) (u:=130) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h157 : i ≤ 157
  · exact press50 (l:=131) (u:=157) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=158) (u:=175) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 120 ≤ j) (hJ : j ≤ 125) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 193 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 69 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h150 : i ≤ 150
  · exact press50 (l:=121) (u:=150) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h176 : i ≤ 176
  · exact press50 (l:=151) (u:=176) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h189 : i ≤ 189
  · exact press50 (l:=177) (u:=189) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=190) (u:=193) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_126 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 126 ≤ j) (hJ : j ≤ 127) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 198 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 72 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h159 : i ≤ 159
  · exact press50 (l:=127) (u:=159) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h184 : i ≤ 184
  · exact press50 (l:=160) (u:=184) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press50 (l:=185) (u:=195) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=196) (u:=198) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 128 ≤ j) (hJ : j ≤ 128) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 74 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h161 : i ≤ 161
  · exact press50 (l:=129) (u:=161) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h185 : i ≤ 185
  · exact press50 (l:=162) (u:=185) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press50 (l:=186) (u:=195) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h199 : i ≤ 199
  · exact press50 (l:=196) (u:=199) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=200) (u:=201) (A:=51) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 129 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 202 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 71 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h163 : i ≤ 163
  · exact press50 (l:=130) (u:=163) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h187 : i ≤ 187
  · exact press50 (l:=164) (u:=187) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h197 : i ≤ 197
  · exact press50 (l:=188) (u:=197) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press50 (l:=198) (u:=200) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press50 (l:=201) (u:=201) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=202) (u:=202) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 137) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 203 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 67 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h167 : i ≤ 167
  · exact press50 (l:=134) (u:=167) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h189 : i ≤ 189
  · exact press50 (l:=168) (u:=189) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press50 (l:=190) (u:=198) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press50 (l:=199) (u:=202) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=203) (u:=203) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_138 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 138 ≤ j) (hJ : j ≤ 142) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=44) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 204 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 63 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h172 : i ≤ 172
  · exact press50 (l:=139) (u:=172) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h192 : i ≤ 192
  · exact press50 (l:=173) (u:=192) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press50 (l:=193) (u:=200) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press50 (l:=201) (u:=203) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=204) (u:=204) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 143 ≤ j) (hJ : j ≤ 147) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 59 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h177 : i ≤ 177
  · exact press50 (l:=144) (u:=177) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press50 (l:=178) (u:=195) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press50 (l:=196) (u:=202) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=203) (u:=205) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_148 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 148 ≤ j) (hJ : j ≤ 152) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=46) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 206 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 55 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h181 : i ≤ 181
  · exact press50 (l:=149) (u:=181) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press50 (l:=182) (u:=198) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press50 (l:=199) (u:=204) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=205) (u:=206) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_153 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 153 ≤ j) (hJ : j ≤ 165) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=48) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 209 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 45 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h185 : i ≤ 185
  · exact press50 (l:=154) (u:=185) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press50 (l:=186) (u:=201) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press50 (l:=202) (u:=207) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press50 (l:=208) (u:=208) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=209) (u:=209) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_166 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 166 ≤ j) (hJ : j ≤ 179) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=51) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 211 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 33 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h195 : i ≤ 195
  · exact press50 (l:=167) (u:=195) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press50 (l:=196) (u:=207) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=208) (u:=211) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower50_180 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 180 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 50 ≤ k)
    (hK : k < 52) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 213 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 25 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h204 : i ≤ 204
  · exact press50 (l:=181) (u:=204) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press50 (l:=205) (u:=213) (A:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread50 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 50 ≤ k) (hK : k < 52)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    105 ≤ j ∧ 880 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj : 105 ≤ j := by
    by_contra! ht
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hx := Nat.mul_le_mul (show j+1 ≤ 105 by omega) (show j+1 ≤ 105 by omega)
    omega
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h119 : j ≤ 119
  · exact lower50_105 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h125 : j ≤ 125
  · exact lower50_120 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact lower50_126 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact lower50_128 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower50_129 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h137 : j ≤ 137
  · exact lower50_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact lower50_138 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h147 : j ≤ 147
  · exact lower50_143 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h152 : j ≤ 152
  · exact lower50_148 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h165 : j ≤ 165
  · exact lower50_153 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h179 : j ≤ 179
  · exact lower50_166 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower50_180 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid7_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_51


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_51
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_51


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_51
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_50


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_50
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower44_51 : Quote := ⟨44,51,40,968454063869751552,410685715089203271,751,346,81,76514219867785101312⟩
theorem lower44_51_ok : Good lower44_51 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_51) (h:=705) (by decide +kernel) Acc.Rows40Orders.lower44_51.trialOK_here Acc.Rows40Orders.lower44_51.pricing⟩

def lower45_51 : Quote := ⟨45,51,40,922337203685477632,392913830665235591,745,345,80,74625077048150999040⟩
theorem lower45_51_ok : Good lower45_51 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower45_51) (h:=700) (by decide +kernel) Acc.Rows40Orders.lower45_51.trialOK_here Acc.Rows40Orders.lower45_51.pricing⟩

def lower44_50 : Quote := ⟨44,50,40,968454063869751552,399159004529602292,751,344,81,72782577330947227648⟩
theorem lower44_50_ok : Good lower44_50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_50) (h:=705) (by decide +kernel) Acc.Rows40Orders.lower44_50.trialOK_here Acc.Rows40Orders.lower44_50.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper50 -/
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
theorem corner50J {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 105 ≤ j) (hc : t ≤ 105 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid50_lower44_50 : Gain.Quote := {lower44_50 with k := 50}
private theorem bid50_lower44_50_ok : Gain.Good bid50_lower44_50 :=
  limit_quote lower44_50_ok (k:=50) (by decide)
private theorem band50_1 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22625 29475 25 375 3546 := by rwk
private theorem band50_16 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22675 29475 400 750 3194 := by rwk
private theorem band50_31 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22750 29475 775 1075 2879 := by rwk
private theorem band50_44 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22850 29475 1100 1325 2637 := by rwk
private theorem band50_54 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 22950 29475 1350 1550 2468 := by rwk
private theorem band50_63 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23075 29475 1575 1700 2328 := by rwk
private theorem band50_69 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23150 29475 1725 1800 2241 := by rwk
private theorem band50_73 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23200 29475 1825 1850 2186 := by rwk
private theorem band50_75 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23225 29475 1875 1875 2159 := by rwk
private theorem band50_76 :
    Gain.Rows60Rapid.Band bid50_lower44_50 50 23250 29475 1900 1900 2145 := by rwk
private def bid50_lower45_50 : Gain.Quote := {lower45_50 with k := 50}
private theorem bid50_lower45_50_ok : Gain.Good bid50_lower45_50 :=
  limit_quote lower45_50_ok (k:=50) (by decide)
private theorem band50_77 :
    Gain.Rows60Rapid.Band bid50_lower45_50 50 23250 29475 1925 2025 2132 := by rwk
private def bid50_lower47_50 : Gain.Quote := {lower47_50 with k := 50}
private theorem bid50_lower47_50_ok : Gain.Good bid50_lower47_50 :=
  limit_quote lower47_50_ok (k:=50) (by decide)
private theorem band50_82 :
    Gain.Rows60Rapid.Band bid50_lower47_50 50 23325 29475 2050 2300 2068 := by rwk
private def bid50_lower50_50 : Gain.Quote := {lower50_50 with k := 50}
private theorem bid50_lower50_50_ok : Gain.Good bid50_lower50_50 :=
  limit_quote lower50_50_ok (k:=50) (by decide)
private theorem band50_93 :
    Gain.Rows60Rapid.Band bid50_lower50_50 50 23500 29475 2325 2675 1936 := by rwk
private theorem band50_108 :
    Gain.Rows60Rapid.Band bid50_lower50_50 50 23775 29475 2700 2875 1777 := by rwk
private def bid50_600 : Gain.Quote := {high600 with k := 50}
private theorem bid50_600_ok : Gain.Good bid50_600 :=
  limit_quote high600_ok (k:=50) (by decide)
private theorem band50_116 :
    Gain.Rows60Rapid.Band bid50_600 50 23925 29475 2900 3625 1701 := by rwk
private theorem band50_146 :
    Gain.Rows60Rapid.Band bid50_600 50 24500 29475 3650 3675 1457 := by rwk

theorem range50 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 105 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hk : 50 ≤ k) (hK : k ≤ 50) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 147 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h15 : i-j ≤ 15
  · have hj' := corner50J (d:=1) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h30 : i-j ≤ 30
  · have hj' := corner50J (d:=16) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_16 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h43 : i-j ≤ 43
  · have hj' := corner50J (d:=31) (t:=110) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_31 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h53 : i-j ≤ 53
  · have hj' := corner50J (d:=44) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_44 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h62 : i-j ≤ 62
  · have hj' := corner50J (d:=54) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := corner50J (d:=63) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_63 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h72 : i-j ≤ 72
  · have hj' := corner50J (d:=69) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h74 : i-j ≤ 74
  · have hj' := corner50J (d:=73) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_73 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h75 : i-j ≤ 75
  · have hj' := corner50J (d:=75) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_75 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := corner50J (d:=76) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower44_50_ok band50_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hj' := corner50J (d:=77) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower45_50_ok band50_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := corner50J (d:=82) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower47_50_ok band50_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := corner50J (d:=93) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower50_50_ok band50_93 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h115 : i-j ≤ 115
  · have hj' := corner50J (d:=108) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_lower50_50_ok band50_108 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h145 : i-j ≤ 145
  · have hj' := corner50J (d:=116) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid50_600_ok band50_116 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner50J (d:=146) (t:=180) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid50_600_ok band50_146 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid51_lower44_51 : Gain.Quote := {lower44_51 with k := 51}
private theorem bid51_lower44_51_ok : Gain.Good bid51_lower44_51 :=
  limit_quote lower44_51_ok (k:=51) (by decide)
private theorem band51_1 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 22675 29475 25 425 3581 := by rwk
private theorem band51_18 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 22725 29475 450 825 3184 := by rwk
private theorem band51_34 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 22800 29475 850 1175 2855 := by rwk
private theorem band51_48 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 22925 29475 1200 1475 2601 := by rwk
private theorem band51_60 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 23075 29475 1500 1700 2406 := by rwk
private theorem band51_69 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 23175 29475 1725 1825 2272 := by rwk
private theorem band51_74 :
    Gain.Rows60Rapid.Band bid51_lower44_51 51 23250 29475 1850 1925 2203 := by rwk
private def bid51_lower45_51 : Gain.Quote := {lower45_51 with k := 51}
private theorem bid51_lower45_51_ok : Gain.Good bid51_lower45_51 :=
  limit_quote lower45_51_ok (k:=51) (by decide)
private theorem band51_78 :
    Gain.Rows60Rapid.Band bid51_lower45_51 51 23300 29475 1950 2100 2150 := by rwk
private def bid51_980 : Gain.Quote := {high980 with k := 51}
private theorem bid51_980_ok : Gain.Good bid51_980 :=
  limit_quote high980_ok (k:=51) (by decide)
private theorem band51_85 :
    Gain.Rows60Rapid.Band bid51_980 51 23425 29475 2125 2325 2061 := by rwk
private def bid51_981 : Gain.Quote := {high981 with k := 51}
private theorem bid51_981_ok : Gain.Good bid51_981 :=
  limit_quote high981_ok (k:=51) (by decide)
private theorem band51_94 :
    Gain.Rows60Rapid.Band bid51_981 51 23550 29475 2350 2625 1954 := by rwk
private def bid51_50 : Gain.Quote := {high50 with k := 51}
private theorem bid51_50_ok : Gain.Good bid51_50 :=
  limit_quote high50_ok (k:=51) (by decide)
private theorem band51_106 :
    Gain.Rows60Rapid.Band bid51_50 51 23775 29475 2650 2775 1825 := by rwk
private theorem band51_112 :
    Gain.Rows60Rapid.Band bid51_50 51 23875 29475 2800 2850 1766 := by rwk
private def bid51_600 : Gain.Quote := {high600 with k := 51}
private theorem bid51_600_ok : Gain.Good bid51_600 :=
  limit_quote high600_ok (k:=51) (by decide)
private theorem band51_115 :
    Gain.Rows60Rapid.Band bid51_600 51 23925 29475 2875 3625 1737 := by rwk

theorem range51 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 105 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hk : 51 ≤ k) (hK : k ≤ 51) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 145 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h17 : i-j ≤ 17
  · have hj' := corner50J (d:=1) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h33 : i-j ≤ 33
  · have hj' := corner50J (d:=18) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_18 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h47 : i-j ≤ 47
  · have hj' := corner50J (d:=34) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_34 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hj' := corner50J (d:=48) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := corner50J (d:=60) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := corner50J (d:=69) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h77 : i-j ≤ 77
  · have hj' := corner50J (d:=74) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower44_51_ok band51_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h84 : i-j ≤ 84
  · have hj' := corner50J (d:=78) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_lower45_51_ok band51_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h93 : i-j ≤ 93
  · have hj' := corner50J (d:=85) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_980_ok band51_85 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := corner50J (d:=94) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_981_ok band51_94 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h111 : i-j ≤ 111
  · have hj' := corner50J (d:=106) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_50_ok band51_106 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := corner50J (d:=112) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid51_50_ok band51_112 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner50J (d:=115) (t:=157) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid51_600_ok band51_115 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below50 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 50 := by
  by_contra! hk
  have hu := below52 hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread50 hp hr hs hS hk hu hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  by_cases h51 : 51 ≤ k
  · exact range51 hp hs hS hj hJ hg h51 (by omega) hd hc hn
  exact range50 hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual50 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.50 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 49 := by
      exact_mod_cast Nat.le_of_lt_succ (below50 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
