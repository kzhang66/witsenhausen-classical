/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP51Cap
public import WitsBenchmark.V14NewRapidRows40Gap

public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.V14NewRapidRows40Upper56

/- Source module: V14NewRapidRows40Spread52 -/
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

private theorem press52 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=56 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 56) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower52_109 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 109 ≤ j) (hJ : j ≤ 121) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=37) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 174 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 54 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h127 : i ≤ 127
  · exact press52 (l:=111) (u:=127) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h153 : i ≤ 153
  · exact press52 (l:=128) (u:=153) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h173 : i ≤ 173
  · exact press52 (l:=154) (u:=173) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=174) (u:=174) (A:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower52_122 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 122 ≤ j) (hJ : j ≤ 127) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=40) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 193 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 67 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h151 : i ≤ 151
  · exact press52 (l:=123) (u:=151) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h175 : i ≤ 175
  · exact press52 (l:=152) (u:=175) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press52 (l:=176) (u:=188) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=189) (u:=193) (A:=54) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower52_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 128 ≤ j) (hJ : j ≤ 130) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 198 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 69 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h158 : i ≤ 158
  · exact press52 (l:=129) (u:=158) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h181 : i ≤ 181
  · exact press52 (l:=159) (u:=181) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h191 : i ≤ 191
  · exact press52 (l:=182) (u:=191) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press52 (l:=192) (u:=195) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h197 : i ≤ 197
  · exact press52 (l:=196) (u:=197) (A:=55) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=198) (u:=198) (A:=54) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower52_131 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 131 ≤ j) (hJ : j ≤ 133) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 198 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 66 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h162 : i ≤ 162
  · exact press52 (l:=132) (u:=162) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h184 : i ≤ 184
  · exact press52 (l:=163) (u:=184) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h194 : i ≤ 194
  · exact press52 (l:=185) (u:=194) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h197 : i ≤ 197
  · exact press52 (l:=195) (u:=197) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=198) (u:=198) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower52_134 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 134 ≤ j) (hJ : j ≤ 139) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=43) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 199 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 61 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h166 : i ≤ 166
  · exact press52 (l:=135) (u:=166) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h187 : i ≤ 187
  · exact press52 (l:=167) (u:=187) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press52 (l:=188) (u:=195) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press52 (l:=196) (u:=198) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=199) (u:=199) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower52_140 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 140 ≤ j) (hJ : j ≤ 146) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=44) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h171 : i ≤ 171
  · exact press52 (l:=141) (u:=171) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h190 : i ≤ 190
  · exact press52 (l:=172) (u:=190) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h197 : i ≤ 197
  · exact press52 (l:=191) (u:=197) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press52 (l:=198) (u:=200) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=201) (u:=201) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower52_147 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 147 ≤ j) (hJ : j ≤ 156) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=46) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 203 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 48 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h178 : i ≤ 178
  · exact press52 (l:=148) (u:=178) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h194 : i ≤ 194
  · exact press52 (l:=179) (u:=194) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press52 (l:=195) (u:=200) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press52 (l:=201) (u:=202) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=203) (u:=203) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower52_157 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 157 ≤ j) (hJ : j ≤ 166) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=48) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 40 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h185 : i ≤ 185
  · exact press52 (l:=158) (u:=185) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h199 : i ≤ 199
  · exact press52 (l:=186) (u:=199) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press52 (l:=200) (u:=204) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=205) (u:=205) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower52_167 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 167 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 52 ≤ k)
    (hK : k < 56) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=51) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 209 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 21 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h192 : i ≤ 192
  · exact press52 (l:=168) (u:=192) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press52 (l:=193) (u:=203) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press52 (l:=204) (u:=207) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press52 (l:=208) (u:=208) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press52 (l:=209) (u:=209) (A:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread52 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 52 ≤ k) (hK : k < 56)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    109 ≤ j ∧ 860 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj : 109 ≤ j := by
    by_contra! ht
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hx := Nat.mul_le_mul (show j+1 ≤ 109 by omega) (show j+1 ≤ 109 by omega)
    omega
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h121 : j ≤ 121
  · exact lower52_109 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact lower52_122 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h130 : j ≤ 130
  · exact lower52_128 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h133 : j ≤ 133
  · exact lower52_131 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h139 : j ≤ 139
  · exact lower52_134 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h146 : j ≤ 146
  · exact lower52_140 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h156 : j ≤ 156
  · exact lower52_147 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h166 : j ≤ 166
  · exact lower52_157 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower52_167 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid6_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_55


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_55
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_53


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_53
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_52


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_52
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower43_55 : Quote := ⟨43,55,40,1014570924054025472,468221665054403422,762,348,83,80437187808765722624⟩
theorem lower43_55_ok : Good lower43_55 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower43_55) (h:=715) (by decide +kernel) Acc.Rows40Orders.lower43_55.trialOK_here Acc.Rows40Orders.lower43_55.pricing⟩

def lower43_53 : Quote := ⟨43,53,40,1014570924054025472,449128885746800946,762,345,83,74625077048150999040⟩
theorem lower43_53_ok : Good lower43_53 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower43_53) (h:=715) (by decide +kernel) Acc.Rows40Orders.lower43_53.trialOK_here Acc.Rows40Orders.lower43_53.pricing⟩

def lower44_52 : Quote := ⟨44,52,40,968454063869751552,422816281420558624,751,348,81,80437187808765722624⟩
theorem lower44_52_ok : Good lower44_52 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_52) (h:=705) (by decide +kernel) Acc.Rows40Orders.lower44_52.trialOK_here Acc.Rows40Orders.lower44_52.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper52 -/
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
theorem corner52J {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 109 ≤ j) (hc : t ≤ 109 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid52_lower43_53 : Gain.Quote := {lower43_53 with k := 52}
private theorem bid52_lower43_53_ok : Gain.Good bid52_lower43_53 :=
  limit_quote lower43_53_ok (k:=52) (by decide)
private theorem band52_1 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22725 29475 25 325 3616 := by rwk
private theorem band52_14 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22750 29475 350 650 3307 := by rwk
private theorem band52_27 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22800 29475 675 925 3028 := by rwk
private theorem band52_38 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22875 29475 950 1150 2812 := by rwk
private theorem band52_47 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 22975 29475 1175 1350 2651 := by rwk
private theorem band52_55 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23050 29475 1375 1500 2517 := by rwk
private theorem band52_61 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23125 29475 1525 1600 2422 := by rwk
private theorem band52_65 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23175 29475 1625 1675 2362 := by rwk
private theorem band52_68 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23200 29475 1700 1725 2318 := by rwk
private theorem band52_70 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23250 29475 1750 1750 2289 := by rwk
private theorem band52_71 :
    Gain.Rows60Rapid.Band bid52_lower43_53 52 23250 29475 1775 1775 2275 := by rwk
private def bid52_lower44_52 : Gain.Quote := {lower44_52 with k := 52}
private theorem bid52_lower44_52_ok : Gain.Good bid52_lower44_52 :=
  limit_quote lower44_52_ok (k:=52) (by decide)
private theorem band52_72 :
    Gain.Rows60Rapid.Band bid52_lower44_52 52 23275 29475 1800 1950 2261 := by rwk
private theorem band52_79 :
    Gain.Rows60Rapid.Band bid52_lower44_52 52 23375 29475 1975 2050 2167 := by rwk
private def bid52_980 : Gain.Quote := {high980 with k := 52}
private theorem bid52_980_ok : Gain.Good bid52_980 :=
  limit_quote high980_ok (k:=52) (by decide)
private theorem band52_83 :
    Gain.Rows60Rapid.Band bid52_980 52 23425 29475 2075 2375 2115 := by rwk
private def bid52_981 : Gain.Quote := {high981 with k := 52}
private theorem bid52_981_ok : Gain.Good bid52_981 :=
  limit_quote high981_ok (k:=52) (by decide)
private theorem band52_96 :
    Gain.Rows60Rapid.Band bid52_981 52 23625 29475 2400 2725 1961 := by rwk
private theorem band52_110 :
    Gain.Rows60Rapid.Band bid52_981 52 23875 29475 2750 2900 1813 := by rwk
private def bid52_600 : Gain.Quote := {high600 with k := 52}
private theorem bid52_600_ok : Gain.Good bid52_600 :=
  limit_quote high600_ok (k:=52) (by decide)
private theorem band52_117 :
    Gain.Rows60Rapid.Band bid52_600 52 24000 29475 2925 3600 1745 := by rwk

theorem range52 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 109 ≤ j) (hJ : j ≤ 189) (hg : 860 ≤ spanGap i j)
    (hk : 52 ≤ k) (hK : k ≤ 52) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 144 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h13 : i-j ≤ 13
  · have hj' := corner52J (d:=1) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h26 : i-j ≤ 26
  · have hj' := corner52J (d:=14) (t:=110) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_14 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h37 : i-j ≤ 37
  · have hj' := corner52J (d:=27) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_27 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h46 : i-j ≤ 46
  · have hj' := corner52J (d:=38) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_38 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h54 : i-j ≤ 54
  · have hj' := corner52J (d:=47) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_47 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h60 : i-j ≤ 60
  · have hj' := corner52J (d:=55) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h64 : i-j ≤ 64
  · have hj' := corner52J (d:=61) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := corner52J (d:=65) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h69 : i-j ≤ 69
  · have hj' := corner52J (d:=68) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h70 : i-j ≤ 70
  · have hj' := corner52J (d:=70) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h71 : i-j ≤ 71
  · have hj' := corner52J (d:=71) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower43_53_ok band52_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hj' := corner52J (d:=72) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower44_52_ok band52_72 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := corner52J (d:=79) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_lower44_52_ok band52_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := corner52J (d:=83) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_980_ok band52_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := corner52J (d:=96) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_981_ok band52_96 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hj' := corner52J (d:=110) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52_981_ok band52_110 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner52J (d:=117) (t:=160) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid52_600_ok band52_117 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid53_lower43_55 : Gain.Quote := {lower43_55 with k := 54}
private theorem bid53_lower43_55_ok : Gain.Good bid53_lower43_55 :=
  limit_quote lower43_55_ok (k:=54) (by decide)
private theorem band53_1 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 22775 29475 25 300 3684 := by rwk
private theorem band53_13 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 22800 29475 325 600 3398 := by rwk
private theorem band53_25 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 22850 29475 625 875 3136 := by rwk
private theorem band53_36 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 22925 29475 900 1125 2916 := by rwk
private theorem band53_46 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23000 29475 1150 1325 2733 := by rwk
private theorem band53_54 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23075 29475 1350 1475 2597 := by rwk
private theorem band53_60 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23150 29475 1500 1575 2501 := by rwk
private theorem band53_64 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23200 29475 1600 1650 2439 := by rwk
private theorem band53_67 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23225 29475 1675 1700 2394 := by rwk
private theorem band53_69 :
    Gain.Rows60Rapid.Band bid53_lower43_55 53 23275 29475 1725 1750 2365 := by rwk
private def bid53_lower44_54 : Gain.Quote := {lower44_54 with k := 54}
private theorem bid53_lower44_54_ok : Gain.Good bid53_lower44_54 :=
  limit_quote lower44_54_ok (k:=54) (by decide)
private theorem band53_71 :
    Gain.Rows60Rapid.Band bid53_lower44_54 53 23300 29475 1775 1925 2337 := by rwk
private theorem band53_78 :
    Gain.Rows60Rapid.Band bid53_lower44_54 53 23375 29475 1950 2025 2240 := by rwk
private def bid53_980 : Gain.Quote := {high980 with k := 54}
private theorem bid53_980_ok : Gain.Good bid53_980 :=
  limit_quote high980_ok (k:=54) (by decide)
private theorem band53_82 :
    Gain.Rows60Rapid.Band bid53_980 53 23450 29475 2050 2425 2188 := by rwk
private def bid53_981 : Gain.Quote := {high981 with k := 54}
private theorem bid53_981_ok : Gain.Good bid53_981 :=
  limit_quote high981_ok (k:=54) (by decide)
private theorem band53_98 :
    Gain.Rows60Rapid.Band bid53_981 53 23700 29475 2450 2800 1995 := by rwk
private def bid53_50 : Gain.Quote := {high50 with k := 54}
private theorem bid53_50_ok : Gain.Good bid53_50 :=
  limit_quote high50_ok (k:=54) (by decide)
private theorem band53_113 :
    Gain.Rows60Rapid.Band bid53_50 53 23950 29475 2825 3000 1837 := by rwk
private def bid53_600 : Gain.Quote := {high600 with k := 54}
private theorem bid53_600_ok : Gain.Good bid53_600 :=
  limit_quote high600_ok (k:=54) (by decide)
private theorem band53_121 :
    Gain.Rows60Rapid.Band bid53_600 53 24100 29475 3025 3550 1761 := by rwk

theorem range53 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 109 ≤ j) (hJ : j ≤ 189) (hg : 860 ≤ spanGap i j)
    (hk : 53 ≤ k) (hK : k ≤ 54) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 142 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h12 : i-j ≤ 12
  · have hj' := corner52J (d:=1) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h24 : i-j ≤ 24
  · have hj' := corner52J (d:=13) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_13 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h35 : i-j ≤ 35
  · have hj' := corner52J (d:=25) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h45 : i-j ≤ 45
  · have hj' := corner52J (d:=36) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_36 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h53 : i-j ≤ 53
  · have hj' := corner52J (d:=46) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hj' := corner52J (d:=54) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h63 : i-j ≤ 63
  · have hj' := corner52J (d:=60) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h66 : i-j ≤ 66
  · have hj' := corner52J (d:=64) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := corner52J (d:=67) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h70 : i-j ≤ 70
  · have hj' := corner52J (d:=69) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower43_55_ok band53_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h77 : i-j ≤ 77
  · have hj' := corner52J (d:=71) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower44_54_ok band53_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hj' := corner52J (d:=78) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_lower44_54_ok band53_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h97 : i-j ≤ 97
  · have hj' := corner52J (d:=82) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_980_ok band53_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h112 : i-j ≤ 112
  · have hj' := corner52J (d:=98) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_981_ok band53_98 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := corner52J (d:=113) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53_50_ok band53_113 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner52J (d:=121) (t:=164) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid53_600_ok band53_121 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid55_lower43_55 : Gain.Quote := {lower43_55 with k := 55}
private theorem bid55_lower43_55_ok : Gain.Good bid55_lower43_55 :=
  limit_quote lower43_55_ok (k:=55) (by decide)
private theorem band55_1 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 22850 29475 25 475 3717 := by rwk
private theorem band55_20 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 22900 29475 500 950 3275 := by rwk
private theorem band55_39 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 23025 29475 975 1375 2892 := by rwk
private theorem band55_56 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 23175 29475 1400 1675 2595 := by rwk
private theorem band55_68 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 23325 29475 1700 1900 2410 := by rwk
private theorem band55_77 :
    Gain.Rows60Rapid.Band bid55_lower43_55 55 23450 29475 1925 2050 2283 := by rwk
private def bid55_980 : Gain.Quote := {high980 with k := 55}
private theorem bid55_980_ok : Gain.Good bid55_980 :=
  limit_quote high980_ok (k:=55) (by decide)
private theorem band55_83 :
    Gain.Rows60Rapid.Band bid55_980 55 23525 29475 2075 2600 2204 := by rwk
private def bid55_50 : Gain.Quote := {high50 with k := 55}
private theorem bid55_50_ok : Gain.Good bid55_50 :=
  limit_quote high50_ok (k:=55) (by decide)
private theorem band55_105 :
    Gain.Rows60Rapid.Band bid55_50 55 23875 29475 2625 3075 1946 := by rwk
private def bid55_600 : Gain.Quote := {high600 with k := 55}
private theorem bid55_600_ok : Gain.Good bid55_600 :=
  limit_quote high600_ok (k:=55) (by decide)
private theorem band55_124 :
    Gain.Rows60Rapid.Band bid55_600 55 24225 29475 3100 3500 1760 := by rwk

theorem range55 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 109 ≤ j) (hJ : j ≤ 189) (hg : 860 ≤ spanGap i j)
    (hk : 55 ≤ k) (hK : k ≤ 55) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 140 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h19 : i-j ≤ 19
  · have hj' := corner52J (d:=1) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h38 : i-j ≤ 38
  · have hj' := corner52J (d:=20) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_20 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h55 : i-j ≤ 55
  · have hj' := corner52J (d:=39) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_39 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := corner52J (d:=56) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := corner52J (d:=68) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := corner52J (d:=77) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_lower43_55_ok band55_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h104 : i-j ≤ 104
  · have hj' := corner52J (d:=83) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_980_ok band55_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := corner52J (d:=105) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid55_50_ok band55_105 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner52J (d:=124) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid55_600_ok band55_124 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below52 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 52 := by
  by_contra! hk
  have hu := below56 hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread52 hp hr hs hS hk hu hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  by_cases h55 : 55 ≤ k
  · exact range55 hp hs hS hj hJ hg h55 (by omega) hd hc hn
  by_cases h53 : 53 ≤ k
  · exact range53 hp hs hS hj hJ hg h53 (by omega) hd hc hn
  exact range52 hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual52 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.52 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 51 := by
      exact_mod_cast Nat.le_of_lt_succ (below52 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
