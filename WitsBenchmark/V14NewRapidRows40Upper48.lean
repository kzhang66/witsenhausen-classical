/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows40Front_T
public import WitsBenchmark.V14NewRapidRows40Gap




public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.V14NewRapidRows40Upper50

/- Source module: V14NewRapidRows40Spread45L -/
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

private theorem press45L {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=50 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 50) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower45L_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 115) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 180 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 66 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h131 : i ≤ 131
  · exact press45L (l:=111) (u:=131) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h158 : i ≤ 158
  · exact press45L (l:=132) (u:=158) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h177 : i ≤ 177
  · exact press45L (l:=159) (u:=177) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=178) (u:=180) (A:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45L_116 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 116 ≤ j) (hJ : j ≤ 121) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 196 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 76 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h145 : i ≤ 145
  · exact press45L (l:=117) (u:=145) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h173 : i ≤ 173
  · exact press45L (l:=146) (u:=173) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press45L (l:=174) (u:=188) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press45L (l:=189) (u:=195) (A:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=196) (u:=196) (A:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45L_122 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 122 ≤ j) (hJ : j ≤ 125) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h155 : i ≤ 155
  · exact press45L (l:=123) (u:=155) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h181 : i ≤ 181
  · exact press45L (l:=156) (u:=181) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h194 : i ≤ 194
  · exact press45L (l:=182) (u:=194) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press45L (l:=195) (u:=198) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=199) (u:=201) (A:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45L_126 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 126 ≤ j) (hJ : j ≤ 130) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 202 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 73 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h160 : i ≤ 160
  · exact press45L (l:=127) (u:=160) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h185 : i ≤ 185
  · exact press45L (l:=161) (u:=185) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press45L (l:=186) (u:=196) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press45L (l:=197) (u:=200) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press45L (l:=201) (u:=201) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=202) (u:=202) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45L_131 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 131 ≤ j) (hJ : j ≤ 137) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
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
  by_cases h165 : i ≤ 165
  · exact press45L (l:=132) (u:=165) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press45L (l:=166) (u:=188) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press45L (l:=189) (u:=198) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press45L (l:=199) (u:=201) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press45L (l:=202) (u:=202) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=203) (u:=203) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45L_138 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 138 ≤ j) (hJ : j ≤ 146) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 60 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h173 : i ≤ 173
  · exact press45L (l:=139) (u:=173) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h194 : i ≤ 194
  · exact press45L (l:=174) (u:=194) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press45L (l:=195) (u:=202) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=203) (u:=205) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45L_147 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 147 ≤ j) (hJ : j ≤ 157) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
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
  have hU : i ≤ 207 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 51 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h181 : i ≤ 181
  · exact press45L (l:=148) (u:=181) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h199 : i ≤ 199
  · exact press45L (l:=182) (u:=199) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press45L (l:=200) (u:=205) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=206) (u:=207) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45L_158 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 158 ≤ j) (hJ : j ≤ 173) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=49) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 210 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 38 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h190 : i ≤ 190
  · exact press45L (l:=159) (u:=190) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press45L (l:=191) (u:=204) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h209 : i ≤ 209
  · exact press45L (l:=205) (u:=209) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=210) (u:=210) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45L_174 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 174 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=53) (n:=2) hp hr hs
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
  by_cases h201 : i ≤ 201
  · exact press45L (l:=175) (u:=201) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h212 : i ≤ 212
  · exact press45L (l:=202) (u:=212) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45L (l:=213) (u:=213) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread45L (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 45 ≤ k) (hK : k < 50)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 880 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h115 : j ≤ 115
  · exact lower45L_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h121 : j ≤ 121
  · exact lower45L_116 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h125 : j ≤ 125
  · exact lower45L_122 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h130 : j ≤ 130
  · exact lower45L_126 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h137 : j ≤ 137
  · exact lower45L_131 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h146 : j ≤ 146
  · exact lower45L_138 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h157 : j ≤ 157
  · exact lower45L_147 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h173 : j ≤ 173
  · exact lower45L_158 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower45L_174 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Spread45H -/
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

private theorem press45H {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=50 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 50) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower45H_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 116) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 182 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 67 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h134 : i ≤ 134
  · exact press45H (l:=111) (u:=134) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h163 : i ≤ 163
  · exact press45H (l:=135) (u:=163) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=164) (u:=182) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_117 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 117 ≤ j) (hJ : j ≤ 123) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 79 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h150 : i ≤ 150
  · exact press45H (l:=118) (u:=150) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h180 : i ≤ 180
  · exact press45H (l:=151) (u:=180) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press45H (l:=181) (u:=195) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=196) (u:=201) (A:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 124 ≤ j) (hJ : j ≤ 126) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=43) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 80 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h159 : i ≤ 159
  · exact press45H (l:=125) (u:=159) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h186 : i ≤ 186
  · exact press45H (l:=160) (u:=186) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press45H (l:=187) (u:=198) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press45H (l:=199) (u:=203) (A:=49) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=204) (u:=205) (A:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_127 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 127 ≤ j) (hJ : j ≤ 128) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 78 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h164 : i ≤ 164
  · exact press45H (l:=128) (u:=164) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h190 : i ≤ 190
  · exact press45H (l:=165) (u:=190) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press45H (l:=191) (u:=200) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press45H (l:=201) (u:=204) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=205) (u:=205) (A:=49) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 129 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 206 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 75 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h166 : i ≤ 166
  · exact press45H (l:=130) (u:=166) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h192 : i ≤ 192
  · exact press45H (l:=167) (u:=192) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press45H (l:=193) (u:=202) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press45H (l:=203) (u:=205) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=206) (u:=206) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 139) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 207 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 69 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h171 : i ≤ 171
  · exact press45H (l:=134) (u:=171) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press45H (l:=172) (u:=195) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press45H (l:=196) (u:=204) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=205) (u:=207) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_140 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 140 ≤ j) (hJ : j ≤ 146) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=47) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 209 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 64 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h177 : i ≤ 177
  · exact press45H (l:=141) (u:=177) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press45H (l:=178) (u:=198) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h206 : i ≤ 206
  · exact press45H (l:=199) (u:=206) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press45H (l:=207) (u:=208) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=209) (u:=209) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_147 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 147 ≤ j) (hJ : j ≤ 156) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 211 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h183 : i ≤ 183
  · exact press45H (l:=148) (u:=183) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press45H (l:=184) (u:=202) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press45H (l:=203) (u:=208) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press45H (l:=209) (u:=210) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=211) (u:=211) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_157 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 157 ≤ j) (hJ : j ≤ 169) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 213 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 45 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h192 : i ≤ 192
  · exact press45H (l:=158) (u:=192) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press45H (l:=193) (u:=208) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=209) (u:=213) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower45H_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 170 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h200 : i ≤ 200
  · exact press45H (l:=171) (u:=200) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h212 : i ≤ 212
  · exact press45H (l:=201) (u:=212) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h216 : i ≤ 216
  · exact press45H (l:=213) (u:=216) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press45H (l:=217) (u:=217) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread45H (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hk : 45 ≤ k) (hK : k < 50)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 900 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h116 : j ≤ 116
  · exact lower45H_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact lower45H_117 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h126 : j ≤ 126
  · exact lower45H_124 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact lower45H_127 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower45H_129 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h139 : j ≤ 139
  · exact lower45H_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h146 : j ≤ 146
  · exact lower45H_140 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h156 : j ≤ 156
  · exact lower45H_147 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact lower45H_157 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower45H_170 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid9_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_49


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_49
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_49


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_49
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower46_49


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower46_49
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower44_49 : Quote := ⟨44,49,40,945395633777614592,399840647958635180,746,347,80,78451186565583519744⟩
theorem lower44_49_ok : Good lower44_49 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_49) (h:=700) (by decide +kernel) Acc.Rows40Orders.lower44_49.trialOK_here Acc.Rows40Orders.lower44_49.pricing⟩

def lower45_49 : Quote := ⟨45,49,40,899278773593340672,388262190272033627,740,347,79,78451186565583519744⟩
theorem lower45_49_ok : Good lower45_49 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower45_49) (h:=695) (by decide +kernel) Acc.Rows40Orders.lower45_49.trialOK_here Acc.Rows40Orders.lower45_49.pricing⟩

def lower46_49 : Quote := ⟨46,49,40,876220343501203712,360787254254337254,734,346,78,76514219867785101312⟩
theorem lower46_49_ok : Good lower46_49 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower46_49) (h:=690) (by decide +kernel) Acc.Rows40Orders.lower46_49.trialOK_here Acc.Rows40Orders.lower46_49.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper48 -/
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
theorem cornerSplitJ {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 101 ≤ j) (hc : t ≤ 101 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid48C_lower44_49 : Gain.Quote := {lower44_49 with k := 49}
private theorem bid48C_lower44_49_ok : Gain.Good bid48C_lower44_49 :=
  limit_quote lower44_49_ok (k:=49) (by decide)
private theorem band48C_25 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 22625 25475 625 925 2966 := by rwk
private theorem band48C_38 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 22700 25175 950 1200 2711 := by rwk
private theorem band48C_49 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 22825 24825 1225 1425 2517 := by rwk
private theorem band48C_58 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 22925 24550 1450 1600 2372 := by rwk
private theorem band48C_65 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23000 24325 1625 1725 2267 := by rwk
private theorem band48C_70 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23075 24175 1750 1825 2195 := by rwk
private theorem band48C_74 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23150 24050 1850 1875 2141 := by rwk
private theorem band48C_76 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23175 24000 1900 1900 2114 := by rwk
private theorem band48C_77 :
    Gain.Rows60Rapid.Band bid48C_lower44_49 48 23175 23950 1925 1925 2101 := by rwk

theorem range48C (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 44)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 880 ≤ spanGap i j)
    (hG : spanGap i j < 900) (hk : 48 ≤ k) (hK : k ≤ 49) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 25 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 149 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  unfold spanGap at hG
  have hLast : i-j ≤ 77 := by
    by_contra! hx
    have hj' := cornerSplitJ (d:=78) (t:=128) hk (by omega) hj (by decide) hd.le hn
    omega
  by_cases h37 : i-j ≤ 37
  · have hj' := cornerSplitJ (d:=25) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_25 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h48 : i-j ≤ 48
  · have hj' := cornerSplitJ (d:=38) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_38 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h57 : i-j ≤ 57
  · have hj' := cornerSplitJ (d:=49) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h64 : i-j ≤ 64
  · have hj' := cornerSplitJ (d:=58) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h69 : i-j ≤ 69
  · have hj' := cornerSplitJ (d:=65) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := cornerSplitJ (d:=70) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h75 : i-j ≤ 75
  · have hj' := cornerSplitJ (d:=74) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := cornerSplitJ (d:=76) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=77) (t:=127) hk (by omega) hj (by decide) hd.le hn
  have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid48C_lower44_49_ok band48C_77 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid48D_lower45_49 : Gain.Quote := {lower45_49 with k := 49}
private theorem bid48D_lower45_49_ok : Gain.Good bid48D_lower45_49 :=
  limit_quote lower45_49_ok (k:=49) (by decide)
private theorem band48D_29 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 22650 25475 725 1100 2885 := by rwk
private theorem band48D_45 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 22775 25475 1125 1400 2586 := by rwk
private theorem band48D_57 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 22900 25475 1425 1650 2387 := by rwk
private theorem band48D_67 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 23050 25475 1675 1825 2238 := by rwk
private theorem band48D_74 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 23150 25475 1850 1925 2141 := by rwk
private theorem band48D_78 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 23200 25475 1950 1975 2088 := by rwk
private theorem band48D_80 :
    Gain.Rows60Rapid.Band bid48D_lower45_49 48 23225 25475 2000 2025 2063 := by rwk
private def bid48D_lower46_49 : Gain.Quote := {lower46_49 with k := 49}
private theorem bid48D_lower46_49_ok : Gain.Good bid48D_lower46_49 :=
  limit_quote lower46_49_ok (k:=49) (by decide)
private theorem band48D_82 :
    Gain.Rows60Rapid.Band bid48D_lower46_49 48 23250 25475 2050 2150 2037 := by rwk
private def bid48D_lower47_50 : Gain.Quote := {lower47_50 with k := 49}
private theorem bid48D_lower47_50_ok : Gain.Good bid48D_lower47_50 :=
  limit_quote lower47_50_ok (k:=49) (by decide)
private theorem band48D_87 :
    Gain.Rows60Rapid.Band bid48D_lower47_50 48 23350 25475 2175 2300 1976 := by rwk
private def bid48D_982 : Gain.Quote := {high982 with k := 49}
private theorem bid48D_982_ok : Gain.Good bid48D_982 :=
  limit_quote high982_ok (k:=49) (by decide)
private theorem band48D_93 :
    Gain.Rows60Rapid.Band bid48D_982 48 23450 25475 2325 2650 1907 := by rwk
private theorem band48D_107 :
    Gain.Rows60Rapid.Band bid48D_982 48 23675 25475 2675 2850 1759 := by rwk
private theorem band48D_115 :
    Gain.Rows60Rapid.Band bid48D_982 48 23825 25475 2875 2950 1682 := by rwk
private def bid48D_600 : Gain.Quote := {high600 with k := 49}
private theorem bid48D_600_ok : Gain.Good bid48D_600 :=
  limit_quote high600_ok (k:=49) (by decide)
private theorem band48D_119 :
    Gain.Rows60Rapid.Band bid48D_600 48 23900 25475 2975 3525 1646 := by rwk
private theorem band48D_142 :
    Gain.Rows60Rapid.Band bid48D_600 48 24350 25475 3550 3725 1461 := by rwk

theorem range48D (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 44)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 48 ≤ k) (hK : k ≤ 49) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 29 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 149 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h44 : i-j ≤ 44
  · have hj' := cornerSplitJ (d:=29) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h56 : i-j ≤ 56
  · have hj' := cornerSplitJ (d:=45) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h66 : i-j ≤ 66
  · have hj' := cornerSplitJ (d:=57) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_57 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := cornerSplitJ (d:=67) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h77 : i-j ≤ 77
  · have hj' := cornerSplitJ (d:=74) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h79 : i-j ≤ 79
  · have hj' := cornerSplitJ (d:=78) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hj' := cornerSplitJ (d:=80) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower45_49_ok band48D_80 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h86 : i-j ≤ 86
  · have hj' := cornerSplitJ (d:=82) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower46_49_ok band48D_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=87) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_lower47_50_ok band48D_87 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := cornerSplitJ (d:=93) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_982_ok band48D_93 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := cornerSplitJ (d:=107) (t:=147) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_982_ok band48D_107 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h118 : i-j ≤ 118
  · have hj' := cornerSplitJ (d:=115) (t:=153) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_982_ok band48D_115 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h141 : i-j ≤ 141
  · have hj' := cornerSplitJ (d:=119) (t:=156) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48D_600_ok band48D_119 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=142) (t:=174) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid48D_600_ok band48D_142 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid48E_lower45_49 : Gain.Quote := {lower45_49 with k := 49}
private theorem bid48E_lower45_49_ok : Gain.Good bid48E_lower45_49 :=
  limit_quote lower45_49_ok (k:=49) (by decide)
private theorem band48E_29 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 23650 29475 725 1100 2885 := by rwk
private theorem band48E_45 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 23775 29475 1125 1425 2586 := by rwk
private theorem band48E_58 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 23925 29475 1450 1675 2372 := by rwk
private theorem band48E_68 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 24050 29475 1700 1825 2224 := by rwk
private theorem band48E_74 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 24150 29475 1850 1900 2141 := by rwk
private theorem band48E_77 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 24175 29475 1925 1950 2101 := by rwk
private theorem band48E_79 :
    Gain.Rows60Rapid.Band bid48E_lower45_49 48 24225 29475 1975 2000 2075 := by rwk
private def bid48E_lower46_49 : Gain.Quote := {lower46_49 with k := 49}
private theorem bid48E_lower46_49_ok : Gain.Good bid48E_lower46_49 :=
  limit_quote lower46_49_ok (k:=49) (by decide)
private theorem band48E_81 :
    Gain.Rows60Rapid.Band bid48E_lower46_49 48 24250 29475 2025 2125 2050 := by rwk
private def bid48E_lower47_50 : Gain.Quote := {lower47_50 with k := 49}
private theorem bid48E_lower47_50_ok : Gain.Good bid48E_lower47_50 :=
  limit_quote lower47_50_ok (k:=49) (by decide)
private theorem band48E_86 :
    Gain.Rows60Rapid.Band bid48E_lower47_50 48 24325 29475 2150 2250 1988 := by rwk
private def bid48E_981 : Gain.Quote := {high981 with k := 49}
private theorem bid48E_981_ok : Gain.Good bid48E_981 :=
  limit_quote high981_ok (k:=49) (by decide)
private theorem band48E_91 :
    Gain.Rows60Rapid.Band bid48E_981 48 24400 29475 2275 2375 1930 := by rwk
private def bid48E_982 : Gain.Quote := {high982 with k := 49}
private theorem bid48E_982_ok : Gain.Good bid48E_982 :=
  limit_quote high982_ok (k:=49) (by decide)
private theorem band48E_96 :
    Gain.Rows60Rapid.Band bid48E_982 48 24500 29475 2400 2675 1874 := by rwk
private theorem band48E_108 :
    Gain.Rows60Rapid.Band bid48E_982 48 24700 29475 2700 2825 1749 := by rwk
private theorem band48E_114 :
    Gain.Rows60Rapid.Band bid48E_982 48 24800 29475 2850 2900 1692 := by rwk
private def bid48E_600 : Gain.Quote := {high600 with k := 49}
private theorem bid48E_600_ok : Gain.Good bid48E_600 :=
  limit_quote high600_ok (k:=49) (by decide)
private theorem band48E_117 :
    Gain.Rows60Rapid.Band bid48E_600 48 24875 29475 2925 3500 1664 := by rwk
private theorem band48E_141 :
    Gain.Rows60Rapid.Band bid48E_600 48 25350 29475 3525 3725 1468 := by rwk

theorem range48E (hp : p.σ=5) (hs : 44 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 48 ≤ k) (hK : k ≤ 49) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 29 ≤ i-j := by unfold spanGap at hg; omega
  have hU : i-j ≤ 149 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h44 : i-j ≤ 44
  · have hj' := cornerSplitJ (d:=29) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h57 : i-j ≤ 57
  · have hj' := cornerSplitJ (d:=45) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := cornerSplitJ (d:=58) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h73 : i-j ≤ 73
  · have hj' := cornerSplitJ (d:=68) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := cornerSplitJ (d:=74) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hj' := cornerSplitJ (d:=77) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h80 : i-j ≤ 80
  · have hj' := cornerSplitJ (d:=79) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower45_49_ok band48E_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h85 : i-j ≤ 85
  · have hj' := cornerSplitJ (d:=81) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower46_49_ok band48E_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h90 : i-j ≤ 90
  · have hj' := cornerSplitJ (d:=86) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_lower47_50_ok band48E_86 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := cornerSplitJ (d:=91) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_981_ok band48E_91 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := cornerSplitJ (d:=96) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_982_ok band48E_96 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hj' := cornerSplitJ (d:=108) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_982_ok band48E_108 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hj' := cornerSplitJ (d:=114) (t:=152) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_982_ok band48E_114 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h140 : i-j ≤ 140
  · have hj' := cornerSplitJ (d:=117) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_600_ok band48E_117 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerSplitJ (d:=141) (t:=174) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid48E_600_ok band48E_141 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below48 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 48 := by
  by_contra! hk
  have hu := below50 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  rcases lt_or_ge s 44 with hx|hx
  · obtain ⟨hj,hg⟩ := spread45L hp hr hs hS (by omega) hu hn
    rcases lt_or_ge (spanGap i j) 900 with hG|hG
    · exact range48C hp hs hx hj hJ hg hG hk (by omega) hd hc hn
    exact range48D hp hs hx hj hJ hG hk (by omega) hd hc hn
  obtain ⟨hj,hg⟩ := spread45H hp hr hx hS (by omega) hu hn
  exact range48E hp hx hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual48 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.48 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 47 := by
      exact_mod_cast Nat.le_of_lt_succ (below48 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
