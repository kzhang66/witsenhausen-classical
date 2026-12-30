/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows40Front_T
public import WitsBenchmark.V14NewRapidRows40Gap

public import WitsBenchmark.V14NewRapidRows40Upper32

public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.V14NewRapidRows40Bid18_T

/- Source module: V14NewRapidRows40Spread28 -/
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

private theorem press28 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=32 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 32) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower28_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 109) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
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
  have hU : i ≤ 207 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 99 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h145 : i ≤ 145
  · exact press28 (l:=111) (u:=145) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h182 : i ≤ 182
  · exact press28 (l:=146) (u:=182) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press28 (l:=183) (u:=201) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=202) (u:=207) (A:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_110 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 110 ≤ j) (hJ : j ≤ 113) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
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
  have hU : i ≤ 214 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 102 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h148 : i ≤ 148
  · exact press28 (l:=111) (u:=148) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h186 : i ≤ 186
  · exact press28 (l:=149) (u:=186) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press28 (l:=187) (u:=205) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press28 (l:=206) (u:=211) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=212) (u:=214) (A:=30) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_114 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 114 ≤ j) (hJ : j ≤ 117) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=38) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 215 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 99 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h155 : i ≤ 155
  · exact press28 (l:=115) (u:=155) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h192 : i ≤ 192
  · exact press28 (l:=156) (u:=192) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press28 (l:=193) (u:=208) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press28 (l:=209) (u:=213) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h214 : i ≤ 214
  · exact press28 (l:=214) (u:=214) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=215) (u:=215) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 118 ≤ j) (hJ : j ≤ 122) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=39) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 216 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 95 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h160 : i ≤ 160
  · exact press28 (l:=119) (u:=160) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press28 (l:=161) (u:=196) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press28 (l:=197) (u:=210) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h214 : i ≤ 214
  · exact press28 (l:=211) (u:=214) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=215) (u:=216) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_123 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 123 ≤ j) (hJ : j ≤ 127) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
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
  have hU : i ≤ 217 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h167 : i ≤ 167
  · exact press28 (l:=124) (u:=167) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press28 (l:=168) (u:=200) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h212 : i ≤ 212
  · exact press28 (l:=201) (u:=212) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h216 : i ≤ 216
  · exact press28 (l:=213) (u:=216) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=217) (u:=217) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 128 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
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
  have hU : i ≤ 218 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 87 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h173 : i ≤ 173
  · exact press28 (l:=129) (u:=173) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press28 (l:=174) (u:=203) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h214 : i ≤ 214
  · exact press28 (l:=204) (u:=214) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h217 : i ≤ 217
  · exact press28 (l:=215) (u:=217) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=218) (u:=218) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 143) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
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
  have hU : i ≤ 220 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 78 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h179 : i ≤ 179
  · exact press28 (l:=134) (u:=179) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press28 (l:=180) (u:=208) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h217 : i ≤ 217
  · exact press28 (l:=209) (u:=217) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=218) (u:=220) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_144 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 144 ≤ j) (hJ : j ≤ 155) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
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
  have hU : i ≤ 223 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 69 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h190 : i ≤ 190
  · exact press28 (l:=145) (u:=190) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press28 (l:=191) (u:=213) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h220 : i ≤ 220
  · exact press28 (l:=214) (u:=220) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h222 : i ≤ 222
  · exact press28 (l:=221) (u:=222) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=223) (u:=223) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_156 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 156 ≤ j) (hJ : j ≤ 169) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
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
  have hU : i ≤ 225 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 57 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h200 : i ≤ 200
  · exact press28 (l:=157) (u:=200) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h219 : i ≤ 219
  · exact press28 (l:=201) (u:=219) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=220) (u:=225) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower28_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 170 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 28 ≤ k)
    (hK : k < 32) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=52) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 229 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 41 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h210 : i ≤ 210
  · exact press28 (l:=171) (u:=210) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h225 : i ≤ 225
  · exact press28 (l:=211) (u:=225) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press28 (l:=226) (u:=229) (A:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread28 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 28 ≤ k) (hK : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 960 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h109 : j ≤ 109
  · exact lower28_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h113 : j ≤ 113
  · exact lower28_110 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact lower28_114 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h122 : j ≤ 122
  · exact lower28_118 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact lower28_123 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower28_128 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h143 : j ≤ 143
  · exact lower28_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h155 : j ≤ 155
  · exact lower28_144 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact lower28_156 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower28_170 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Upper31 -/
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
private def bid31Row40_lower48_31 : Gain.Quote := {lower48_31 with k := 31}
private theorem bid31Row40_lower48_31_ok : Gain.Good bid31Row40_lower48_31 :=
  limit_quote lower48_31_ok (k:=31) (by decide)
private def grid31Row40_73 : Gain.Early.Band := ⟨73,32,5185,3086,101⟩
private theorem grid31Row40_73_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_73 := by rwk
private theorem band31Row40_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_73 bid31Row40_lower48_31 31 22525 25725 99 := by rwk
private def grid31Row40_100 : Gain.Early.Band := ⟨100,32,5857,2732,0⟩
private theorem grid31Row40_100_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_100 := by rwk
private theorem band31Row40_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_100 bid31Row40_lower48_31 31 22900 25725 106 := by rwk
private def bid31Row40_lower50_33 : Gain.Quote := {lower50_33 with k := 31}
private theorem bid31Row40_lower50_33_ok : Gain.Good bid31Row40_lower50_33 :=
  limit_quote lower50_33_ok (k:=31) (by decide)
private def grid31Row40_107 : Gain.Early.Band := ⟨107,32,6033,2653,0⟩
private theorem grid31Row40_107_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_107 := by rwk
private theorem band31Row40_107 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_107 bid31Row40_lower50_33 31 23050 25725 110 := by rwk
private def bid31Row40_lower52_33 : Gain.Quote := {lower52_33 with k := 31}
private theorem bid31Row40_lower52_33_ok : Gain.Good bid31Row40_lower52_33 :=
  limit_quote lower52_33_ok (k:=31) (by decide)
private def grid31Row40_111 : Gain.Early.Band := ⟨111,32,6133,2609,0⟩
private theorem grid31Row40_111_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_111 := by rwk
private theorem band31Row40_111 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_111 bid31Row40_lower52_33 31 23150 25725 117 := by rwk
private def bid31Row40_556 : Gain.Quote := {high556 with k := 31}
private theorem bid31Row40_556_ok : Gain.Good bid31Row40_556 :=
  limit_quote high556_ok (k:=31) (by decide)
private def grid31Row40_118 : Gain.Early.Band := ⟨118,32,6309,2537,0⟩
private theorem grid31Row40_118_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_118 := by rwk
private theorem band31Row40_118 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_118 bid31Row40_556 31 23300 25725 125 := by rwk
private def bid31Row40_596 : Gain.Quote := {high596 with k := 31}
private theorem bid31Row40_596_ok : Gain.Good bid31Row40_596 :=
  limit_quote high596_ok (k:=31) (by decide)
private def grid31Row40_126 : Gain.Early.Band := ⟨126,32,6508,2459,0⟩
private theorem grid31Row40_126_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_126 := by rwk
private theorem band31Row40_126 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_126 bid31Row40_596 31 23475 25725 140 := by rwk
private def bid31Row40_646 : Gain.Quote := {high646 with k := 31}
private theorem bid31Row40_646_ok : Gain.Good bid31Row40_646 :=
  limit_quote high646_ok (k:=31) (by decide)
private def grid31Row40_141 : Gain.Early.Band := ⟨141,32,6883,2325,0⟩
private theorem grid31Row40_141_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_141 := by rwk
private theorem band31Row40_141 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_141 bid31Row40_646 31 23825 25725 157 := by rwk
private def bid31Row40_733 : Gain.Quote := {high733 with k := 31}
private theorem bid31Row40_733_ok : Gain.Good bid31Row40_733 :=
  limit_quote high733_ok (k:=31) (by decide)
private def grid31Row40_158 : Gain.Early.Band := ⟨158,32,7308,2190,0⟩
private theorem grid31Row40_158_ok : Gain.Early.Rows40Advanced.Raised grid31Row40_158 := by rwk
private theorem band31Row40_158 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row40_158 bid31Row40_733 31 24225 25725 170 := by rwk

theorem range31Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 45)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 31 ≤ k) (hK : k ≤ 31) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 73 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=32) (J:=151) (Z:=73) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 170 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h99 : i-j ≤ 99
  · have hj' := cornerSplitJ (d:=73) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_73_ok bid31Row40_lower48_31_ok band31Row40_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := cornerSplitJ (d:=100) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_100_ok bid31Row40_lower48_31_ok band31Row40_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := cornerSplitJ (d:=107) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_107_ok bid31Row40_lower50_33_ok band31Row40_107 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 107 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h117 : i-j ≤ 117
  · have hj' := cornerSplitJ (d:=111) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_111_ok bid31Row40_lower52_33_ok band31Row40_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 111 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := cornerSplitJ (d:=118) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_118_ok bid31Row40_556_ok band31Row40_118 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 118 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h140 : i-j ≤ 140
  · have hj' := cornerSplitJ (d:=126) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_126_ok bid31Row40_596_ok band31Row40_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 126 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h157 : i-j ≤ 157
  · have hj' := cornerSplitJ (d:=141) (t:=153) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_141_ok bid31Row40_646_ok band31Row40_141 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 141 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  have hj' := cornerSplitJ (d:=158) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row40_158_ok bid31Row40_733_ok band31Row40_158 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 158 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
private def bid31Row45_lower48_31 : Gain.Quote := {lower48_31 with k := 31}
private theorem bid31Row45_lower48_31_ok : Gain.Good bid31Row45_lower48_31 :=
  limit_quote lower48_31_ok (k:=31) (by decide)
private def grid31Row45_73 : Gain.Early.Band := ⟨73,32,5185,3086,101⟩
private theorem grid31Row45_73_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_73 := by rwk
private theorem band31Row45_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_73 bid31Row45_lower48_31 31 23775 29475 99 := by rwk
private def grid31Row45_100 : Gain.Early.Band := ⟨100,32,5857,2732,0⟩
private theorem grid31Row45_100_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_100 := by rwk
private theorem band31Row45_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_100 bid31Row45_lower48_31 31 24150 29475 105 := by rwk
private def bid31Row45_lower50_33 : Gain.Quote := {lower50_33 with k := 31}
private theorem bid31Row45_lower50_33_ok : Gain.Good bid31Row45_lower50_33 :=
  limit_quote lower50_33_ok (k:=31) (by decide)
private def grid31Row45_106 : Gain.Early.Band := ⟨106,32,6006,2665,0⟩
private theorem grid31Row45_106_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_106 := by rwk
private theorem band31Row45_106 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_106 bid31Row45_lower50_33 31 24275 29475 109 := by rwk
private def bid31Row45_lower52_33 : Gain.Quote := {lower52_33 with k := 31}
private theorem bid31Row45_lower52_33_ok : Gain.Good bid31Row45_lower52_33 :=
  limit_quote lower52_33_ok (k:=31) (by decide)
private def grid31Row45_110 : Gain.Early.Band := ⟨110,32,6108,2620,0⟩
private theorem grid31Row45_110_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_110 := by rwk
private theorem band31Row45_110 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_110 bid31Row45_lower52_33 31 24375 29475 116 := by rwk
private def bid31Row45_556 : Gain.Quote := {high556 with k := 31}
private theorem bid31Row45_556_ok : Gain.Good bid31Row45_556 :=
  limit_quote high556_ok (k:=31) (by decide)
private def grid31Row45_117 : Gain.Early.Band := ⟨117,32,6285,2546,101⟩
private theorem grid31Row45_117_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_117 := by rwk
private theorem band31Row45_117 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_117 bid31Row45_556 31 24525 29475 124 := by rwk
private def bid31Row45_573 : Gain.Quote := {high573 with k := 31}
private theorem bid31Row45_573_ok : Gain.Good bid31Row45_573 :=
  limit_quote high573_ok (k:=31) (by decide)
private def grid31Row45_125 : Gain.Early.Band := ⟨125,32,6484,2468,0⟩
private theorem grid31Row45_125_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_125 := by rwk
private theorem band31Row45_125 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_125 bid31Row45_573 31 24700 29475 131 := by rwk
private def bid31Row45_596 : Gain.Quote := {high596 with k := 31}
private theorem bid31Row45_596_ok : Gain.Good bid31Row45_596 :=
  limit_quote high596_ok (k:=31) (by decide)
private def grid31Row45_132 : Gain.Early.Band := ⟨132,32,6657,2404,0⟩
private theorem grid31Row45_132_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_132 := by rwk
private theorem band31Row45_132 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_132 bid31Row45_596 31 24850 29475 141 := by rwk
private def bid31Row45_646 : Gain.Quote := {high646 with k := 31}
private theorem bid31Row45_646_ok : Gain.Good bid31Row45_646 :=
  limit_quote high646_ok (k:=31) (by decide)
private def grid31Row45_142 : Gain.Early.Band := ⟨142,32,6910,2316,101⟩
private theorem grid31Row45_142_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_142 := by rwk
private theorem band31Row45_142 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_142 bid31Row45_646 31 25100 29475 157 := by rwk
private def bid31Row45_733 : Gain.Quote := {high733 with k := 31}
private theorem bid31Row45_733_ok : Gain.Good bid31Row45_733 :=
  limit_quote high733_ok (k:=31) (by decide)
private def grid31Row45_158 : Gain.Early.Band := ⟨158,32,7308,2190,0⟩
private theorem grid31Row45_158_ok : Gain.Early.Rows40Advanced.Raised grid31Row45_158 := by rwk
private theorem band31Row45_158 :
    Gain.Rows60Rapid.FirstGrid.Region grid31Row45_158 bid31Row45_733 31 25475 29475 170 := by rwk

theorem range31Row45 (hp : p.σ=5) (hs : 45 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 31 ≤ k) (hK : k ≤ 31) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 73 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=32) (J:=151) (Z:=73) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 170 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h99 : i-j ≤ 99
  · have hj' := cornerSplitJ (d:=73) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_73_ok bid31Row45_lower48_31_ok band31Row45_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := cornerSplitJ (d:=100) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_100_ok bid31Row45_lower48_31_ok band31Row45_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=106) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_106_ok bid31Row45_lower50_33_ok band31Row45_106 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 106 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h116 : i-j ≤ 116
  · have hj' := cornerSplitJ (d:=110) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_110_ok bid31Row45_lower52_33_ok band31Row45_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 110 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h124 : i-j ≤ 124
  · have hj' := cornerSplitJ (d:=117) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_117_ok bid31Row45_556_ok band31Row45_117 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 117 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h131 : i-j ≤ 131
  · have hj' := cornerSplitJ (d:=125) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_125_ok bid31Row45_573_ok band31Row45_125 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 125 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h141 : i-j ≤ 141
  · have hj' := cornerSplitJ (d:=132) (t:=144) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_132_ok bid31Row45_596_ok band31Row45_132 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 132 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h157 : i-j ≤ 157
  · have hj' := cornerSplitJ (d:=142) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_142_ok bid31Row45_646_ok band31Row45_142 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 142 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  have hj' := cornerSplitJ (d:=158) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31Row45_158_ok bid31Row45_733_ok band31Row45_158 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 158 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn

theorem below31 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 31 := by
  by_contra! hk
  have hu := below32 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread28 hp hr hs hS (by omega) (by omega) hn
  by_cases h45 : s < 45
  · exact range31Row40 hp (by omega) h45 hj hJ hg hk (by omega) hd hc hn
  exact range31Row45 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual31 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.31 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 30 := by
      exact_mod_cast Nat.le_of_lt_succ (below31 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid17_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_30


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower49_30


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower49_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower51_30


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower51_30
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower48_30 : Quote := ⟨48,30,24,1567973246265312512,218090181030822621,667,362,65,114145802919501070336⟩
theorem lower48_30_ok : Good lower48_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_30) (h:=625) (by decide +kernel) Acc.Rows40Orders.lower48_30.trialOK_here Acc.Rows40Orders.lower48_30.pricing⟩

def lower49_30 : Quote := ⟨49,30,24,1544914816173175552,206989669813945228,661,363,64,117035417677800275968⟩
theorem lower49_30_ok : Good lower49_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower49_30) (h:=620) (by decide +kernel) Acc.Rows40Orders.lower49_30.trialOK_here Acc.Rows40Orders.lower49_30.pricing⟩

def lower51_30 : Quote := ⟨51,30,23,1567973246265312512,187729072990892154,650,365,62,123035951856966811648⟩
theorem lower51_30_ok : Good lower51_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower51_30) (h:=610) (by decide +kernel) Acc.Rows40Orders.lower51_30.trialOK_here Acc.Rows40Orders.lower51_30.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper30 -/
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
private def bid30Row40_lower48_30 : Gain.Quote := {lower48_30 with k := 30}
private theorem bid30Row40_lower48_30_ok : Gain.Good bid30Row40_lower48_30 :=
  limit_quote lower48_30_ok (k:=30) (by decide)
private def grid30Row40_73 : Gain.Early.Band := ⟨73,31,5200,3077,0⟩
private theorem grid30Row40_73_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_73 := by rwk
private theorem band30Row40_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_73 bid30Row40_lower48_30 30 22525 25725 96 := by rwk
private def grid30Row40_97 : Gain.Early.Band := ⟨97,31,5800,2759,0⟩
private theorem grid30Row40_97_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_97 := by rwk
private theorem band30Row40_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_97 bid30Row40_lower48_30 30 22800 25725 102 := by rwk
private def bid30Row40_lower49_30 : Gain.Quote := {lower49_30 with k := 30}
private theorem bid30Row40_lower49_30_ok : Gain.Good bid30Row40_lower49_30 :=
  limit_quote lower49_30_ok (k:=30) (by decide)
private def grid30Row40_103 : Gain.Early.Band := ⟨103,31,5946,2691,0⟩
private theorem grid30Row40_103_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_103 := by rwk
private theorem band30Row40_103 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_103 bid30Row40_lower49_30 30 22925 25725 107 := by rwk
private def bid30Row40_lower51_30 : Gain.Quote := {lower51_30 with k := 30}
private theorem bid30Row40_lower51_30_ok : Gain.Good bid30Row40_lower51_30 :=
  limit_quote lower51_30_ok (k:=30) (by decide)
private def grid30Row40_108 : Gain.Early.Band := ⟨108,31,6074,2635,0⟩
private theorem grid30Row40_108_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_108 := by rwk
private theorem band30Row40_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_108 bid30Row40_lower51_30 30 23025 25725 115 := by rwk
private def bid30Row40_991 : Gain.Quote := {high991 with k := 30}
private theorem bid30Row40_991_ok : Gain.Good bid30Row40_991 :=
  limit_quote high991_ok (k:=30) (by decide)
private def grid30Row40_116 : Gain.Early.Band := ⟨116,31,6275,2550,0⟩
private theorem grid30Row40_116_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_116 := by rwk
private theorem band30Row40_116 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_116 bid30Row40_991 30 23225 25725 123 := by rwk
private def grid30Row40_124 : Gain.Early.Band := ⟨124,31,6474,2472,0⟩
private theorem grid30Row40_124_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_124 := by rwk
private theorem band30Row40_124 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_124 bid30Row40_991 30 23400 25725 125 := by rwk
private def bid30Row40_596 : Gain.Quote := {high596 with k := 30}
private theorem bid30Row40_596_ok : Gain.Good bid30Row40_596 :=
  limit_quote high596_ok (k:=30) (by decide)
private def grid30Row40_126 : Gain.Early.Band := ⟨126,31,6525,2453,0⟩
private theorem grid30Row40_126_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_126 := by rwk
private theorem band30Row40_126 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_126 bid30Row40_596 30 23450 25725 134 := by rwk
private def bid30Row40_lower60_30 : Gain.Quote := {lower60_30 with k := 30}
private theorem bid30Row40_lower60_30_ok : Gain.Good bid30Row40_lower60_30 :=
  limit_quote lower60_30_ok (k:=30) (by decide)
private def grid30Row40_135 : Gain.Early.Band := ⟨135,31,6748,2372,0⟩
private theorem grid30Row40_135_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_135 := by rwk
private theorem band30Row40_135 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_135 bid30Row40_lower60_30 30 23650 25725 146 := by rwk
private def bid30Row40_lower65_30 : Gain.Quote := {lower65_30 with k := 30}
private theorem bid30Row40_lower65_30_ok : Gain.Good bid30Row40_lower65_30 :=
  limit_quote lower65_30_ok (k:=30) (by decide)
private def grid30Row40_147 : Gain.Early.Band := ⟨147,31,7047,2271,0⟩
private theorem grid30Row40_147_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_147 := by rwk
private theorem band30Row40_147 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_147 bid30Row40_lower65_30 30 23925 25725 159 := by rwk
private def bid30Row40_733 : Gain.Quote := {high733 with k := 30}
private theorem bid30Row40_733_ok : Gain.Good bid30Row40_733 :=
  limit_quote high733_ok (k:=30) (by decide)
private def grid30Row40_160 : Gain.Early.Band := ⟨160,31,7373,2171,0⟩
private theorem grid30Row40_160_ok : Gain.Early.Rows40Advanced.Raised grid30Row40_160 := by rwk
private theorem band30Row40_160 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row40_160 bid30Row40_733 30 24225 25725 172 := by rwk

theorem range30Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 45)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 30 ≤ k) (hK : k ≤ 30) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 73 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=31) (J:=151) (Z:=73) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 172 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h96 : i-j ≤ 96
  · have hj' := cornerSplitJ (d:=73) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_73_ok bid30Row40_lower48_30_ok band30Row40_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := cornerSplitJ (d:=97) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_97_ok bid30Row40_lower48_30_ok band30Row40_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := cornerSplitJ (d:=103) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_103_ok bid30Row40_lower49_30_ok band30Row40_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 103 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h115 : i-j ≤ 115
  · have hj' := cornerSplitJ (d:=108) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_108_ok bid30Row40_lower51_30_ok band30Row40_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := cornerSplitJ (d:=116) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_116_ok bid30Row40_991_ok band30Row40_116 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 116 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := cornerSplitJ (d:=124) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_124_ok bid30Row40_991_ok band30Row40_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 124 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h134 : i-j ≤ 134
  · have hj' := cornerSplitJ (d:=126) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_126_ok bid30Row40_596_ok band30Row40_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 126 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h146 : i-j ≤ 146
  · have hj' := cornerSplitJ (d:=135) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_135_ok bid30Row40_lower60_30_ok band30Row40_135 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 135 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h159 : i-j ≤ 159
  · have hj' := cornerSplitJ (d:=147) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_147_ok bid30Row40_lower65_30_ok band30Row40_147 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 147 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  have hj' := cornerSplitJ (d:=160) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row40_160_ok bid30Row40_733_ok band30Row40_160 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 160 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
private def bid30Row45_lower48_30 : Gain.Quote := {lower48_30 with k := 30}
private theorem bid30Row45_lower48_30_ok : Gain.Good bid30Row45_lower48_30 :=
  limit_quote lower48_30_ok (k:=30) (by decide)
private def grid30Row45_73 : Gain.Early.Band := ⟨73,31,5200,3077,0⟩
private theorem grid30Row45_73_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_73 := by rwk
private theorem band30Row45_73 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_73 bid30Row45_lower48_30 30 23775 29475 96 := by rwk
private def grid30Row45_97 : Gain.Early.Band := ⟨97,31,5800,2759,0⟩
private theorem grid30Row45_97_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_97 := by rwk
private theorem band30Row45_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_97 bid30Row45_lower48_30 30 24050 29475 102 := by rwk
private def bid30Row45_lower49_30 : Gain.Quote := {lower49_30 with k := 30}
private theorem bid30Row45_lower49_30_ok : Gain.Good bid30Row45_lower49_30 :=
  limit_quote lower49_30_ok (k:=30) (by decide)
private def grid30Row45_103 : Gain.Early.Band := ⟨103,31,5946,2691,0⟩
private theorem grid30Row45_103_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_103 := by rwk
private theorem band30Row45_103 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_103 bid30Row45_lower49_30 30 24175 29475 106 := by rwk
private def grid30Row45_107 : Gain.Early.Band := ⟨107,31,6050,2645,0⟩
private theorem grid30Row45_107_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_107 := by rwk
private theorem band30Row45_107 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_107 bid30Row45_lower49_30 30 24275 29475 107 := by rwk
private def bid30Row45_lower51_30 : Gain.Quote := {lower51_30 with k := 30}
private theorem bid30Row45_lower51_30_ok : Gain.Good bid30Row45_lower51_30 :=
  limit_quote lower51_30_ok (k:=30) (by decide)
private def grid30Row45_108 : Gain.Early.Band := ⟨108,31,6074,2635,0⟩
private theorem grid30Row45_108_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_108 := by rwk
private theorem band30Row45_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_108 bid30Row45_lower51_30 30 24275 29475 114 := by rwk
private def bid30Row45_991 : Gain.Quote := {high991 with k := 30}
private theorem bid30Row45_991_ok : Gain.Good bid30Row45_991 :=
  limit_quote high991_ok (k:=30) (by decide)
private def grid30Row45_115 : Gain.Early.Band := ⟨115,31,6250,2560,0⟩
private theorem grid30Row45_115_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_115 := by rwk
private theorem band30Row45_115 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_115 bid30Row45_991 30 24450 29475 123 := by rwk
private def grid30Row45_124 : Gain.Early.Band := ⟨124,31,6474,2472,0⟩
private theorem grid30Row45_124_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_124 := by rwk
private theorem band30Row45_124 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_124 bid30Row45_991 30 24650 29475 125 := by rwk
private def bid30Row45_596 : Gain.Quote := {high596 with k := 30}
private theorem bid30Row45_596_ok : Gain.Good bid30Row45_596 :=
  limit_quote high596_ok (k:=30) (by decide)
private def grid30Row45_126 : Gain.Early.Band := ⟨126,31,6525,2453,0⟩
private theorem grid30Row45_126_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_126 := by rwk
private theorem band30Row45_126 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_126 bid30Row45_596 30 24700 29475 134 := by rwk
private def bid30Row45_lower60_30 : Gain.Quote := {lower60_30 with k := 30}
private theorem bid30Row45_lower60_30_ok : Gain.Good bid30Row45_lower60_30 :=
  limit_quote lower60_30_ok (k:=30) (by decide)
private def grid30Row45_135 : Gain.Early.Band := ⟨135,31,6748,2372,0⟩
private theorem grid30Row45_135_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_135 := by rwk
private theorem band30Row45_135 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_135 bid30Row45_lower60_30 30 24900 29475 146 := by rwk
private def bid30Row45_lower65_30 : Gain.Quote := {lower65_30 with k := 30}
private theorem bid30Row45_lower65_30_ok : Gain.Good bid30Row45_lower65_30 :=
  limit_quote lower65_30_ok (k:=30) (by decide)
private def grid30Row45_147 : Gain.Early.Band := ⟨147,31,7047,2271,0⟩
private theorem grid30Row45_147_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_147 := by rwk
private theorem band30Row45_147 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_147 bid30Row45_lower65_30 30 25175 29475 159 := by rwk
private def bid30Row45_733 : Gain.Quote := {high733 with k := 30}
private theorem bid30Row45_733_ok : Gain.Good bid30Row45_733 :=
  limit_quote high733_ok (k:=30) (by decide)
private def grid30Row45_160 : Gain.Early.Band := ⟨160,31,7373,2171,0⟩
private theorem grid30Row45_160_ok : Gain.Early.Rows40Advanced.Raised grid30Row45_160 := by rwk
private theorem band30Row45_160 :
    Gain.Rows60Rapid.FirstGrid.Region grid30Row45_160 bid30Row45_733 30 25475 29475 172 := by rwk

theorem range30Row45 (hp : p.σ=5) (hs : 45 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 30 ≤ k) (hK : k ≤ 30) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 73 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=31) (J:=151) (Z:=73) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 172 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h96 : i-j ≤ 96
  · have hj' := cornerSplitJ (d:=73) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_73_ok bid30Row45_lower48_30_ok band30Row45_73 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 73 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := cornerSplitJ (d:=97) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_97_ok bid30Row45_lower48_30_ok band30Row45_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := cornerSplitJ (d:=103) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_103_ok bid30Row45_lower49_30_ok band30Row45_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 103 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := cornerSplitJ (d:=107) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_107_ok bid30Row45_lower49_30_ok band30Row45_107 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 107 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := cornerSplitJ (d:=108) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_108_ok bid30Row45_lower51_30_ok band30Row45_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := cornerSplitJ (d:=115) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_115_ok bid30Row45_991_ok band30Row45_115 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 115 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := cornerSplitJ (d:=124) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_124_ok bid30Row45_991_ok band30Row45_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 124 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h134 : i-j ≤ 134
  · have hj' := cornerSplitJ (d:=126) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_126_ok bid30Row45_596_ok band30Row45_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 126 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h146 : i-j ≤ 146
  · have hj' := cornerSplitJ (d:=135) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_135_ok bid30Row45_lower60_30_ok band30Row45_135 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 135 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h159 : i-j ≤ 159
  · have hj' := cornerSplitJ (d:=147) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_147_ok bid30Row45_lower65_30_ok band30Row45_147 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 147 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  have hj' := cornerSplitJ (d:=160) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30Row45_160_ok bid30Row45_733_ok band30Row45_160 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 160 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn

theorem below30 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 30 := by
  by_contra! hk
  have hu := below31 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread28 hp hr hs hS (by omega) (by omega) hn
  by_cases h45 : s < 45
  · exact range30Row40 hp (by omega) h45 hj hJ hg hk (by omega) hd hc hn
  exact range30Row45 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual30 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.30 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 29 := by
      exact_mod_cast Nat.le_of_lt_succ (below30 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
