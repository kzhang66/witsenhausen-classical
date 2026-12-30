/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows40Front_T
public import WitsBenchmark.V14NewRapidRows40Gap

public import WitsBenchmark.V14NewRapidRows40Upper42








public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.V14NewRapidRows40Bid16_T

/- Source module: V14NewRapidRows40Spread41 -/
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

private theorem press41 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=42 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 42) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower41_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 113) (hd : j < i) (_ht : 41 ≤ k)
    (hK : k < 42) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 186 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 74 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h138 : i ≤ 138
  · exact press41 (l:=111) (u:=138) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h169 : i ≤ 169
  · exact press41 (l:=139) (u:=169) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press41 (l:=170) (u:=186) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower41_114 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 114 ≤ j) (hJ : j ≤ 121) (hd : j < i) (_ht : 41 ≤ k)
    (hK : k < 42) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 204 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 84 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h147 : i ≤ 147
  · exact press41 (l:=115) (u:=147) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h179 : i ≤ 179
  · exact press41 (l:=148) (u:=179) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press41 (l:=180) (u:=196) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press41 (l:=197) (u:=202) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press41 (l:=203) (u:=204) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower41_122 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 122 ≤ j) (hJ : j ≤ 131) (hd : j < i) (_ht : 41 ≤ k)
    (hK : k < 42) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 206 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 76 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h159 : i ≤ 159
  · exact press41 (l:=123) (u:=159) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press41 (l:=160) (u:=188) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press41 (l:=189) (u:=201) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press41 (l:=202) (u:=205) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press41 (l:=206) (u:=206) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower41_132 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 132 ≤ j) (hJ : j ≤ 144) (hd : j < i) (_ht : 41 ≤ k)
    (hK : k < 42) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h170 : i ≤ 170
  · exact press41 (l:=133) (u:=170) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press41 (l:=171) (u:=195) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press41 (l:=196) (u:=205) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press41 (l:=206) (u:=208) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower41_145 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 145 ≤ j) (hJ : j ≤ 163) (hd : j < i) (_ht : 41 ≤ k)
    (hK : k < 42) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 212 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 50 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h184 : i ≤ 184
  · exact press41 (l:=146) (u:=184) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press41 (l:=185) (u:=204) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press41 (l:=205) (u:=211) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press41 (l:=212) (u:=212) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower41_164 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 164 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 41 ≤ k)
    (hK : k < 42) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=50) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 217 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 29 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h198 : i ≤ 198
  · exact press41 (l:=165) (u:=198) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h212 : i ≤ 212
  · exact press41 (l:=199) (u:=212) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press41 (l:=213) (u:=217) (A:=42) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread41 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 41 ≤ k) (hK : k < 42)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 900 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h113 : j ≤ 113
  · exact lower41_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h121 : j ≤ 121
  · exact lower41_114 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h131 : j ≤ 131
  · exact lower41_122 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h144 : j ≤ 144
  · exact lower41_132 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h163 : j ≤ 163
  · exact lower41_145 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower41_164 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Upper41 -/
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
theorem cornerLower {K J Z : ℕ} (hg : priceGate i j k) (hl : j ≤ i)
    (hd : i < j+Z) (hk : k < K) (h : 2000*K+5*Z^2 ≤ 4*J^2) : j < J := by
  by_contra! hj
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
  have hb := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
    (by omega : (i:ℤ)-j+1 ≤ Z) 2
  have ht := pow_le_pow_left₀ (by omega : 0 ≤ (J:ℤ))
    (by omega : (J:ℤ) ≤ j) 2
  have hs : 2000*(K:ℤ)+5*(Z:ℤ)^2 ≤ 4*(J:ℤ)^2 := by exact_mod_cast h
  have hk' : (k:ℤ)+1 ≤ K := by omega
  linarith only [hh,hb,ht,hk',hs]


private def bid41F_lower45_44 : Gain.Quote := {lower45_44 with k := 41}
private theorem bid41F_lower45_44_ok : Gain.Good bid41F_lower45_44 :=
  limit_quote lower45_44_ok (k:=41) (by decide)
private theorem band41F_55 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22575 29475 1375 1575 1726 := by rwk
private theorem band41F_64 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22700 29475 1600 1725 1590 := by rwk
private theorem band41F_70 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22775 29475 1750 1850 1508 := by rwk
private theorem band41F_75 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22875 29475 1875 1925 1444 := by rwk
private theorem band41F_78 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22900 29475 1950 1950 1407 := by rwk
private theorem band41F_79 :
    Gain.Rows40Harm.HarmBand bid41F_lower45_44 41 22925 29475 1975 1975 1395 := by rwk
private def grid41F_80 : Gain.Early.Band := ⟨80,42,4000,4000,37869905⟩
private theorem grid41F_80_ok : Gain.Early.Rows40Advanced.Raised grid41F_80 := by rwk
private theorem band41F_80 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_80 bid41F_lower45_44 41 22950 29475 80 := by rwk
private def grid41F_81 : Gain.Early.Band := ⟨81,42,4000,4000,34035838⟩
private theorem grid41F_81_ok : Gain.Early.Rows40Advanced.Raised grid41F_81 := by rwk
private theorem band41F_81 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_81 bid41F_lower45_44 41 22975 29475 82 := by rwk
private def grid41F_83 : Gain.Early.Band := ⟨83,42,4183,3826,33224862⟩
private theorem grid41F_83_ok : Gain.Early.Rows40Advanced.Raised grid41F_83 := by rwk
private theorem band41F_83 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_83 bid41F_lower45_44 41 23000 29475 84 := by rwk
private def grid41F_85 : Gain.Early.Band := ⟨85,42,4408,3630,33971769⟩
private theorem grid41F_85_ok : Gain.Early.Rows40Advanced.Raised grid41F_85 := by rwk
private theorem band41F_85 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_85 bid41F_lower45_44 41 23025 29475 86 := by rwk
private def bid41F_lower46_42 : Gain.Quote := {lower46_42 with k := 41}
private theorem bid41F_lower46_42_ok : Gain.Good bid41F_lower46_42 :=
  limit_quote lower46_42_ok (k:=41) (by decide)
private def grid41F_87 : Gain.Early.Band := ⟨87,42,4627,3458,34632277⟩
private theorem grid41F_87_ok : Gain.Early.Rows40Advanced.Raised grid41F_87 := by rwk
private theorem band41F_87 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_87 bid41F_lower46_42 41 23075 29475 93 := by rwk
private def bid41F_lower48_44 : Gain.Quote := {lower48_44 with k := 41}
private theorem bid41F_lower48_44_ok : Gain.Good bid41F_lower48_44 :=
  limit_quote lower48_44_ok (k:=41) (by decide)
private def grid41F_94 : Gain.Early.Band := ⟨94,42,5065,3159,32667865⟩
private theorem grid41F_94_ok : Gain.Early.Rows40Advanced.Raised grid41F_94 := by rwk
private theorem band41F_94 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_94 bid41F_lower48_44 41 23200 29475 101 := by rwk
private def bid41F_994 : Gain.Quote := {high994 with k := 41}
private theorem bid41F_994_ok : Gain.Good bid41F_994 :=
  limit_quote high994_ok (k:=41) (by decide)
private def grid41F_102 : Gain.Early.Band := ⟨102,42,5448,2937,29913301⟩
private theorem grid41F_102_ok : Gain.Early.Rows40Advanced.Raised grid41F_102 := by rwk
private theorem band41F_102 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_102 bid41F_994 41 23350 29475 122 := by rwk
private def bid41F_560 : Gain.Quote := {high560 with k := 41}
private theorem bid41F_560_ok : Gain.Good bid41F_560 :=
  limit_quote high560_ok (k:=41) (by decide)
private def grid41F_123 : Gain.Early.Band := ⟨123,42,6314,2535,24556987⟩
private theorem grid41F_123_ok : Gain.Early.Rows40Advanced.Raised grid41F_123 := by rwk
private theorem band41F_123 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_123 bid41F_560 41 23750 29475 155 := by rwk
private def bid41F_lower70_44 : Gain.Quote := {lower70_44 with k := 41}
private theorem bid41F_lower70_44_ok : Gain.Good bid41F_lower70_44 :=
  limit_quote lower70_44_ok (k:=41) (by decide)
private def grid41F_156 : Gain.Early.Band := ⟨156,42,7128,2245,17824233⟩
private theorem grid41F_156_ok : Gain.Early.Rows40Advanced.Raised grid41F_156 := by rwk
private theorem band41F_156 :
    Gain.Rows60Rapid.FirstGrid.Region grid41F_156 bid41F_lower70_44 41 24450 29475 158 := by rwk

theorem range41F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 900 ≤ spanGap i j)
    (hk : 41 ≤ k) (hK : k ≤ 41) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 55 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=42) (J:=158) (Z:=55) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 158 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h63 : i-j ≤ 63
  · have hj' := cornerSplitJ (d:=55) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := cornerSplitJ (d:=64) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h74 : i-j ≤ 74
  · have hj' := cornerSplitJ (d:=70) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := cornerSplitJ (d:=75) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_75 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h78 : i-j ≤ 78
  · have hj' := cornerSplitJ (d:=78) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h79 : i-j ≤ 79
  · have hj' := cornerSplitJ (d:=79) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid41F_lower45_44_ok band41F_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := cornerSplitJ (d:=80) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_80_ok bid41F_lower45_44_ok band41F_80 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 80 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := cornerSplitJ (d:=81) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_81_ok bid41F_lower45_44_ok band41F_81 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 81 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h84 : i-j ≤ 84
  · have hj' := cornerSplitJ (d:=83) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_83_ok bid41F_lower45_44_ok band41F_83 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 83 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h86 : i-j ≤ 86
  · have hj' := cornerSplitJ (d:=85) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_85_ok bid41F_lower45_44_ok band41F_85 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 85 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h93 : i-j ≤ 93
  · have hj' := cornerSplitJ (d:=87) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_87_ok bid41F_lower46_42_ok band41F_87 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 87 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h101 : i-j ≤ 101
  · have hj' := cornerSplitJ (d:=94) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_94_ok bid41F_lower48_44_ok band41F_94 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 94 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h122 : i-j ≤ 122
  · have hj' := cornerSplitJ (d:=102) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_102_ok bid41F_994_ok band41F_102 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 102 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  by_cases h155 : i-j ≤ 155
  · have hj' := cornerSplitJ (d:=123) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1120 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_123_ok bid41F_560_ok band41F_123 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 123 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn
  have hj' := cornerSplitJ (d:=156) (t:=178) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid41F_156_ok bid41F_lower70_44_ok band41F_156 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 156 ≤ i-j; omega) (by omega)
      hk hK (by change k < 42; omega) hn

theorem below41 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 41 := by
  by_contra! hk
  have hu := below42 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread41 hp hr hs hS hk hu hn
  exact range41F hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual41 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.41 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 40 := by
      exact_mod_cast Nat.le_of_lt_succ (below41 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Spread36 -/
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

private theorem press36 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=41 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 41) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower36_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 111) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 194 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 84 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h139 : i ≤ 139
  · exact press36 (l:=111) (u:=139) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h171 : i ≤ 171
  · exact press36 (l:=140) (u:=171) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h190 : i ≤ 190
  · exact press36 (l:=172) (u:=190) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=191) (u:=194) (A:=38) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_112 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 112 ≤ j) (hJ : j ≤ 117) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 207 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h146 : i ≤ 146
  · exact press36 (l:=113) (u:=146) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h179 : i ≤ 179
  · exact press36 (l:=147) (u:=179) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h197 : i ≤ 197
  · exact press36 (l:=180) (u:=197) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press36 (l:=198) (u:=203) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=204) (u:=207) (A:=38) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 118 ≤ j) (hJ : j ≤ 119) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 207 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 89 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h155 : i ≤ 155
  · exact press36 (l:=119) (u:=155) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h186 : i ≤ 186
  · exact press36 (l:=156) (u:=186) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press36 (l:=187) (u:=200) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press36 (l:=201) (u:=205) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=206) (u:=207) (A:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 120 ≤ j) (hJ : j ≤ 120) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 89 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h157 : i ≤ 157
  · exact press36 (l:=121) (u:=157) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h187 : i ≤ 187
  · exact press36 (l:=158) (u:=187) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press36 (l:=188) (u:=201) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press36 (l:=202) (u:=205) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press36 (l:=206) (u:=207) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=208) (u:=208) (A:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_121 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 121 ≤ j) (hJ : j ≤ 123) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 86 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h159 : i ≤ 159
  · exact press36 (l:=122) (u:=159) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h189 : i ≤ 189
  · exact press36 (l:=160) (u:=189) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press36 (l:=190) (u:=202) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press36 (l:=203) (u:=207) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=208) (u:=208) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 124 ≤ j) (hJ : j ≤ 124) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=41) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 85 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h162 : i ≤ 162
  · exact press36 (l:=125) (u:=162) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h191 : i ≤ 191
  · exact press36 (l:=163) (u:=191) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press36 (l:=192) (u:=203) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press36 (l:=204) (u:=207) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=208) (u:=208) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_125 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 125 ≤ j) (hJ : j ≤ 128) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 209 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 82 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h164 : i ≤ 164
  · exact press36 (l:=126) (u:=164) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h193 : i ≤ 193
  · exact press36 (l:=165) (u:=193) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press36 (l:=194) (u:=205) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press36 (l:=206) (u:=208) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=209) (u:=209) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 129 ≤ j) (hJ : j ≤ 135) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 211 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h169 : i ≤ 169
  · exact press36 (l:=130) (u:=169) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press36 (l:=170) (u:=196) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h206 : i ≤ 206
  · exact press36 (l:=197) (u:=206) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press36 (l:=207) (u:=210) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=211) (u:=211) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_136 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 136 ≤ j) (hJ : j ≤ 142) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 212 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 71 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h176 : i ≤ 176
  · exact press36 (l:=137) (u:=176) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press36 (l:=177) (u:=200) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press36 (l:=201) (u:=208) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press36 (l:=209) (u:=211) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=212) (u:=212) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 143 ≤ j) (hJ : j ≤ 151) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 214 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 64 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h183 : i ≤ 183
  · exact press36 (l:=144) (u:=183) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press36 (l:=184) (u:=204) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press36 (l:=205) (u:=211) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=212) (u:=214) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_152 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 152 ≤ j) (hJ : j ≤ 161) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=47) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 216 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h191 : i ≤ 191
  · exact press36 (l:=153) (u:=191) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h209 : i ≤ 209
  · exact press36 (l:=192) (u:=209) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h215 : i ≤ 215
  · exact press36 (l:=210) (u:=215) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=216) (u:=216) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_162 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 162 ≤ j) (hJ : j ≤ 178) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=50) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 219 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 42 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h198 : i ≤ 198
  · exact press36 (l:=163) (u:=198) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press36 (l:=199) (u:=213) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h218 : i ≤ 218
  · exact press36 (l:=214) (u:=218) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=219) (u:=219) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower36_179 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 179 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 221 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 33 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h210 : i ≤ 210
  · exact press36 (l:=180) (u:=210) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press36 (l:=211) (u:=221) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread36 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 36 ≤ k) (hK : k < 41)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 920 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h111 : j ≤ 111
  · exact lower36_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact lower36_112 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h119 : j ≤ 119
  · exact lower36_118 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h120 : j ≤ 120
  · exact lower36_120 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact lower36_121 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h124 : j ≤ 124
  · exact lower36_124 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact lower36_125 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h135 : j ≤ 135
  · exact lower36_129 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact lower36_136 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h151 : j ≤ 151
  · exact lower36_143 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h161 : j ≤ 161
  · exact lower36_152 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h178 : j ≤ 178
  · exact lower36_162 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower36_179 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Upper36 -/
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
private def bid36F_lower46_42 : Gain.Quote := {lower46_42 with k := 36}
private theorem bid36F_lower46_42_ok : Gain.Good bid36F_lower46_42 :=
  limit_quote lower46_42_ok (k:=36) (by decide)
private def grid36F_62 : Gain.Early.Band := ⟨62,37,4000,4000,25120101⟩
private theorem grid36F_62_ok : Gain.Early.Rows40Advanced.Raised grid36F_62 := by rwk
private theorem band36F_62 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_62 bid36F_lower46_42 36 22525 29475 71 := by rwk
private def grid36F_72 : Gain.Early.Band := ⟨72,37,4398,3639,1299229⟩
private theorem grid36F_72_ok : Gain.Early.Rows40Advanced.Raised grid36F_72 := by rwk
private theorem band36F_72 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_72 bid36F_lower46_42 36 22575 29475 87 := by rwk
private def grid36F_88 : Gain.Early.Band := ⟨88,37,5485,2918,2000101⟩
private theorem grid36F_88_ok : Gain.Early.Rows40Advanced.Raised grid36F_88 := by rwk
private theorem band36F_88 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_88 bid36F_lower46_42 36 22875 29475 94 := by rwk
private def grid36F_95 : Gain.Early.Band := ⟨95,37,5658,2828,1932396⟩
private theorem grid36F_95_ok : Gain.Early.Rows40Advanced.Raised grid36F_95 := by rwk
private theorem band36F_95 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_95 bid36F_lower46_42 36 23000 29475 96 := by rwk
private def bid36F_lower48_44 : Gain.Quote := {lower48_44 with k := 36}
private theorem bid36F_lower48_44_ok : Gain.Good bid36F_lower48_44 :=
  limit_quote lower48_44_ok (k:=36) (by decide)
private def grid36F_97 : Gain.Early.Band := ⟨97,37,5709,2803,1918541⟩
private theorem grid36F_97_ok : Gain.Early.Rows40Advanced.Raised grid36F_97 := by rwk
private theorem band36F_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_97 bid36F_lower48_44 36 23050 29475 99 := by rwk
private def grid36F_100 : Gain.Early.Band := ⟨100,37,5782,2768,1896280⟩
private theorem grid36F_100_ok : Gain.Early.Rows40Advanced.Raised grid36F_100 := by rwk
private theorem band36F_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_100 bid36F_lower48_44 36 23100 29475 100 := by rwk
private def bid36F_983 : Gain.Quote := {high983 with k := 36}
private theorem bid36F_983_ok : Gain.Good bid36F_983 :=
  limit_quote high983_ok (k:=36) (by decide)
private def grid36F_101 : Gain.Early.Band := ⟨101,37,5809,2755,1892585⟩
private theorem grid36F_101_ok : Gain.Early.Rows40Advanced.Raised grid36F_101 := by rwk
private theorem band36F_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_101 bid36F_983 36 23125 29475 108 := by rwk
private def bid36F_995 : Gain.Quote := {high995 with k := 36}
private theorem bid36F_995_ok : Gain.Good bid36F_995 :=
  limit_quote high995_ok (k:=36) (by decide)
private def grid36F_109 : Gain.Early.Band := ⟨109,37,6006,2665,1846097⟩
private theorem grid36F_109_ok : Gain.Early.Rows40Advanced.Raised grid36F_109 := by rwk
private theorem band36F_109 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_109 bid36F_995 36 23300 29475 133 := by rwk
private def bid36F_646 : Gain.Quote := {high646 with k := 36}
private theorem bid36F_646_ok : Gain.Good bid36F_646 :=
  limit_quote high646_ok (k:=36) (by decide)
private def grid36F_134 : Gain.Early.Band := ⟨134,37,6632,2413,1772716⟩
private theorem grid36F_134_ok : Gain.Early.Rows40Advanced.Raised grid36F_134 := by rwk
private theorem band36F_134 :
    Gain.Rows60Rapid.FirstGrid.Region grid36F_134 bid36F_646 36 23825 29475 164 := by rwk

theorem range36F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 920 ≤ spanGap i j)
    (hk : 36 ≤ k) (hK : k ≤ 36) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 62 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=37) (J:=154) (Z:=62) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 164 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h71 : i-j ≤ 71
  · have hj' := cornerSplitJ (d:=62) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_62_ok bid36F_lower46_42_ok band36F_62 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 62 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h87 : i-j ≤ 87
  · have hj' := cornerSplitJ (d:=72) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_72_ok bid36F_lower46_42_ok band36F_72 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 72 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h94 : i-j ≤ 94
  · have hj' := cornerSplitJ (d:=88) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_88_ok bid36F_lower46_42_ok band36F_88 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 88 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h96 : i-j ≤ 96
  · have hj' := cornerSplitJ (d:=95) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_95_ok bid36F_lower46_42_ok band36F_95 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 95 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h99 : i-j ≤ 99
  · have hj' := cornerSplitJ (d:=97) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_97_ok bid36F_lower48_44_ok band36F_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h100 : i-j ≤ 100
  · have hj' := cornerSplitJ (d:=100) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_100_ok bid36F_lower48_44_ok band36F_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := cornerSplitJ (d:=101) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_101_ok bid36F_983_ok band36F_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  by_cases h133 : i-j ≤ 133
  · have hj' := cornerSplitJ (d:=109) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_109_ok bid36F_995_ok band36F_109 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 109 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
  have hj' := cornerSplitJ (d:=134) (t:=153) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid36F_134_ok bid36F_646_ok band36F_134 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 134 ≤ i-j; omega) (by omega)
      hk hK (by change k < 37; omega) hn
private def bid37F_lower46_42 : Gain.Quote := {lower46_42 with k := 38}
private theorem bid37F_lower46_42_ok : Gain.Good bid37F_lower46_42 :=
  limit_quote lower46_42_ok (k:=38) (by decide)
private def grid37F_61 : Gain.Early.Band := ⟨61,39,4000,4000,49000101⟩
private theorem grid37F_61_ok : Gain.Early.Rows40Advanced.Raised grid37F_61 := by rwk
private theorem band37F_61 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_61 bid37F_lower46_42 37 22525 29475 63 := by rwk
private def grid37F_64 : Gain.Early.Band := ⟨64,39,4000,4000,37360101⟩
private theorem grid37F_64_ok : Gain.Early.Rows40Advanced.Raised grid37F_64 := by rwk
private theorem band37F_64 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_64 bid37F_lower46_42 37 22525 29475 68 := by rwk
private def grid37F_69 : Gain.Early.Band := ⟨69,39,4000,4000,17960101⟩
private theorem grid37F_69_ok : Gain.Early.Rows40Advanced.Raised grid37F_69 := by rwk
private theorem band37F_69 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_69 bid37F_lower46_42 37 22575 29475 79 := by rwk
private def grid37F_80 : Gain.Early.Band := ⟨80,39,4880,3279,8399781⟩
private theorem grid37F_80_ok : Gain.Early.Rows40Advanced.Raised grid37F_80 := by rwk
private theorem band37F_80 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_80 bid37F_lower46_42 37 22775 29475 91 := by rwk
private def grid37F_92 : Gain.Early.Band := ⟨92,39,5560,2878,8592148⟩
private theorem grid37F_92_ok : Gain.Early.Rows40Advanced.Raised grid37F_92 := by rwk
private theorem band37F_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_92 bid37F_lower46_42 37 23000 29475 96 := by rwk
private def bid37F_lower48_44 : Gain.Quote := {lower48_44 with k := 38}
private theorem bid37F_lower48_44_ok : Gain.Good bid37F_lower48_44 :=
  limit_quote lower48_44_ok (k:=38) (by decide)
private def grid37F_97 : Gain.Early.Band := ⟨97,39,5688,2813,8126483⟩
private theorem grid37F_97_ok : Gain.Early.Rows40Advanced.Raised grid37F_97 := by rwk
private theorem band37F_97 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_97 bid37F_lower48_44 37 23100 29475 100 := by rwk
private def bid37F_983 : Gain.Quote := {high983 with k := 38}
private theorem bid37F_983_ok : Gain.Good bid37F_983 :=
  limit_quote high983_ok (k:=38) (by decide)
private def grid37F_101 : Gain.Early.Band := ⟨101,39,5787,2765,7790356⟩
private theorem grid37F_101_ok : Gain.Early.Rows40Advanced.Raised grid37F_101 := by rwk
private theorem band37F_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_101 bid37F_983 37 23175 29475 109 := by rwk
private def bid37F_541 : Gain.Quote := {high541 with k := 38}
private theorem bid37F_541_ok : Gain.Good bid37F_541 :=
  limit_quote high541_ok (k:=38) (by decide)
private def grid37F_110 : Gain.Early.Band := ⟨110,39,6011,2662,7161325⟩
private theorem grid37F_110_ok : Gain.Early.Rows40Advanced.Raised grid37F_110 := by rwk
private theorem band37F_110 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_110 bid37F_541 37 23350 29475 137 := by rwk
private def bid37F_650 : Gain.Quote := {high650 with k := 38}
private theorem bid37F_650_ok : Gain.Good bid37F_650 :=
  limit_quote high650_ok (k:=38) (by decide)
private def grid37F_138 : Gain.Early.Band := ⟨138,39,6709,2385,5908429⟩
private theorem grid37F_138_ok : Gain.Early.Rows40Advanced.Raised grid37F_138 := by rwk
private theorem band37F_138 :
    Gain.Rows60Rapid.FirstGrid.Region grid37F_138 bid37F_650 37 23950 29475 163 := by rwk

theorem range37F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 920 ≤ spanGap i j)
    (hk : 37 ≤ k) (hK : k ≤ 38) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 61 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=39) (J:=156) (Z:=61) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 163 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h63 : i-j ≤ 63
  · have hj' := cornerSplitJ (d:=61) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_61_ok bid37F_lower46_42_ok band37F_61 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 61 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := cornerSplitJ (d:=64) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_64_ok bid37F_lower46_42_ok band37F_64 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 64 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h79 : i-j ≤ 79
  · have hj' := cornerSplitJ (d:=69) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_69_ok bid37F_lower46_42_ok band37F_69 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 69 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=80) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_80_ok bid37F_lower46_42_ok band37F_80 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 80 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h96 : i-j ≤ 96
  · have hj' := cornerSplitJ (d:=92) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_92_ok bid37F_lower46_42_ok band37F_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h100 : i-j ≤ 100
  · have hj' := cornerSplitJ (d:=97) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_97_ok bid37F_lower48_44_ok band37F_97 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 97 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=101) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_101_ok bid37F_983_ok band37F_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  by_cases h137 : i-j ≤ 137
  · have hj' := cornerSplitJ (d:=110) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_110_ok bid37F_541_ok band37F_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 110 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
  have hj' := cornerSplitJ (d:=138) (t:=158) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid37F_138_ok bid37F_650_ok band37F_138 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 138 ≤ i-j; omega) (by omega)
      hk hK (by change k < 39; omega) hn
private def bid39F_lower46_42 : Gain.Quote := {lower46_42 with k := 40}
private theorem bid39F_lower46_42_ok : Gain.Good bid39F_lower46_42 :=
  limit_quote lower46_42_ok (k:=40) (by decide)
private theorem band39F_59 :
    Gain.Rows40Harm.HarmBand bid39F_lower46_42 39 22525 29475 1475 1625 1617 := by rwk
private def grid39F_66 : Gain.Early.Band := ⟨66,41,4000,4000,49600101⟩
private theorem grid39F_66_ok : Gain.Early.Rows40Advanced.Raised grid39F_66 := by rwk
private theorem band39F_66 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_66 bid39F_lower46_42 39 22625 29475 71 := by rwk
private def grid39F_72 : Gain.Early.Band := ⟨72,41,4000,4000,26320101⟩
private theorem grid39F_72_ok : Gain.Early.Rows40Advanced.Raised grid39F_72 := by rwk
private theorem band39F_72 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_72 bid39F_lower46_42 39 22725 29475 83 := by rwk
private def grid39F_84 : Gain.Early.Band := ⟨84,41,5231,3059,28467452⟩
private theorem grid39F_84_ok : Gain.Early.Rows40Advanced.Raised grid39F_84 := by rwk
private theorem band39F_84 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_84 bid39F_lower46_42 39 22925 29475 92 := by rwk
private def bid39F_lower48_44 : Gain.Quote := {lower48_44 with k := 40}
private theorem bid39F_lower48_44_ok : Gain.Good bid39F_lower48_44 :=
  limit_quote lower48_44_ok (k:=40) (by decide)
private def grid39F_93 : Gain.Early.Band := ⟨93,41,5575,2870,24811849⟩
private theorem grid39F_93_ok : Gain.Early.Rows40Advanced.Raised grid39F_93 := by rwk
private theorem band39F_93 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_93 bid39F_lower48_44 39 23100 29475 100 := by rwk
private def bid39F_994 : Gain.Quote := {high994 with k := 40}
private theorem bid39F_994_ok : Gain.Good bid39F_994 :=
  limit_quote high994_ok (k:=40) (by decide)
private def grid39F_101 : Gain.Early.Band := ⟨101,41,5777,2770,21736998⟩
private theorem grid39F_101_ok : Gain.Early.Rows40Advanced.Raised grid39F_101 := by rwk
private theorem band39F_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_101 bid39F_994 39 23250 29475 120 := by rwk
private def bid39F_560 : Gain.Quote := {high560 with k := 40}
private theorem bid39F_560_ok : Gain.Good bid39F_560 :=
  limit_quote high560_ok (k:=40) (by decide)
private def grid39F_121 : Gain.Early.Band := ⟨121,41,6270,2552,16816469⟩
private theorem grid39F_121_ok : Gain.Early.Rows40Advanced.Raised grid39F_121 := by rwk
private theorem band39F_121 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_121 bid39F_560 39 23650 29475 150 := by rwk
private def bid39F_lower70_44 : Gain.Quote := {lower70_44 with k := 40}
private theorem bid39F_lower70_44_ok : Gain.Good bid39F_lower70_44 :=
  limit_quote lower70_44_ok (k:=40) (by decide)
private def grid39F_151 : Gain.Early.Band := ⟨151,41,7006,2284,12908472⟩
private theorem grid39F_151_ok : Gain.Early.Rows40Advanced.Raised grid39F_151 := by rwk
private theorem band39F_151 :
    Gain.Rows60Rapid.FirstGrid.Region grid39F_151 bid39F_lower70_44 39 24300 29475 161 := by rwk

theorem range39F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 920 ≤ spanGap i j)
    (hk : 39 ≤ k) (hK : k ≤ 40) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 59 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=41) (J:=158) (Z:=59) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 161 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h65 : i-j ≤ 65
  · have hj' := cornerSplitJ (d:=59) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40Harm.reject hp bid39F_lower46_42_ok band39F_59 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h71 : i-j ≤ 71
  · have hj' := cornerSplitJ (d:=66) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_66_ok bid39F_lower46_42_ok band39F_66 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 66 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h83 : i-j ≤ 83
  · have hj' := cornerSplitJ (d:=72) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_72_ok bid39F_lower46_42_ok band39F_72 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 72 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=84) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_84_ok bid39F_lower46_42_ok band39F_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 84 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h100 : i-j ≤ 100
  · have hj' := cornerSplitJ (d:=93) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_93_ok bid39F_lower48_44_ok band39F_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 93 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=101) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_101_ok bid39F_994_ok band39F_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  by_cases h150 : i-j ≤ 150
  · have hj' := cornerSplitJ (d:=121) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1120 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_121_ok bid39F_560_ok band39F_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 121 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn
  have hj' := cornerSplitJ (d:=151) (t:=172) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid39F_151_ok bid39F_lower70_44_ok band39F_151 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 151 ≤ i-j; omega) (by omega)
      hk hK (by change k < 41; omega) hn

theorem below36 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 36 := by
  by_contra! hk
  have hu := below41 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread36 hp hr hs hS hk hu hn
  by_cases h39 : 39 ≤ k
  · exact range39F hp hs hS hj hJ hg h39 (by omega) hd hc hn
  by_cases h37 : 37 ≤ k
  · exact range37F hp hs hS hj hJ hg h37 (by omega) hd hc hn
  exact range36F hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual36 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.36 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 35 := by
      exact_mod_cast Nat.le_of_lt_succ (below36 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Spread32 -/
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

private theorem press32 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=36 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 36) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower32_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 110) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 92 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h142 : i ≤ 142
  · exact press32 (l:=111) (u:=142) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h177 : i ≤ 177
  · exact press32 (l:=143) (u:=177) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press32 (l:=178) (u:=196) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=197) (u:=201) (A:=34) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_111 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 111 ≤ j) (hJ : j ≤ 114) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=38) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 210 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 97 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h146 : i ≤ 146
  · exact press32 (l:=112) (u:=146) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h182 : i ≤ 182
  · exact press32 (l:=147) (u:=182) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press32 (l:=183) (u:=200) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h206 : i ≤ 206
  · exact press32 (l:=201) (u:=206) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=207) (u:=210) (A:=34) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_115 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 115 ≤ j) (hJ : j ≤ 116) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 211 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 96 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h153 : i ≤ 153
  · exact press32 (l:=116) (u:=153) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press32 (l:=154) (u:=188) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press32 (l:=189) (u:=204) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h209 : i ≤ 209
  · exact press32 (l:=205) (u:=209) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=210) (u:=211) (A:=35) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_117 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 117 ≤ j) (hJ : j ≤ 122) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 212 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h156 : i ≤ 156
  · exact press32 (l:=118) (u:=156) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h190 : i ≤ 190
  · exact press32 (l:=157) (u:=190) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press32 (l:=191) (u:=205) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press32 (l:=206) (u:=210) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press32 (l:=211) (u:=211) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=212) (u:=212) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_123 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 123 ≤ j) (hJ : j ≤ 127) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 213 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 87 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h164 : i ≤ 164
  · exact press32 (l:=124) (u:=164) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press32 (l:=165) (u:=195) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press32 (l:=196) (u:=208) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h212 : i ≤ 212
  · exact press32 (l:=209) (u:=212) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=213) (u:=213) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 128 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 214 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 83 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h170 : i ≤ 170
  · exact press32 (l:=129) (u:=170) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h199 : i ≤ 199
  · exact press32 (l:=171) (u:=199) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press32 (l:=200) (u:=210) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press32 (l:=211) (u:=213) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=214) (u:=214) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 141) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 216 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 76 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h177 : i ≤ 177
  · exact press32 (l:=134) (u:=177) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press32 (l:=178) (u:=204) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press32 (l:=205) (u:=213) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=214) (u:=216) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_142 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 142 ≤ j) (hJ : j ≤ 154) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 218 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h186 : i ≤ 186
  · exact press32 (l:=143) (u:=186) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h209 : i ≤ 209
  · exact press32 (l:=187) (u:=209) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h216 : i ≤ 216
  · exact press32 (l:=210) (u:=216) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=217) (u:=218) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_155 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 155 ≤ j) (hJ : j ≤ 169) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 221 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 53 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h196 : i ≤ 196
  · exact press32 (l:=156) (u:=196) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h215 : i ≤ 215
  · exact press32 (l:=197) (u:=215) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h220 : i ≤ 220
  · exact press32 (l:=216) (u:=220) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=221) (u:=221) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower32_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 170 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 225 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 37 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h207 : i ≤ 207
  · exact press32 (l:=171) (u:=207) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h221 : i ≤ 221
  · exact press32 (l:=208) (u:=221) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press32 (l:=222) (u:=225) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread32 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 32 ≤ k) (hK : k < 36)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 940 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h110 : j ≤ 110
  · exact lower32_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h114 : j ≤ 114
  · exact lower32_111 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h116 : j ≤ 116
  · exact lower32_115 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h122 : j ≤ 122
  · exact lower32_117 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact lower32_123 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower32_128 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h141 : j ≤ 141
  · exact lower32_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h154 : j ≤ 154
  · exact lower32_142 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact lower32_155 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower32_170 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid15_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_35


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_35
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_33


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_33
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_33


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_33
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower47_35 : Quote := ⟨47,35,32,1129863074514710272,265972413944281439,693,353,70,91147274934564028416⟩
theorem lower47_35_ok : Good lower47_35 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower47_35) (h:=650) (by decide +kernel) Acc.Rows40Orders.lower47_35.trialOK_here Acc.Rows40Orders.lower47_35.pricing⟩

def lower47_33 : Quote := ⟨47,33,29,1268213655067532032,261032090402459481,683,359,68,105898025150340399104⟩
theorem lower47_33_ok : Good lower47_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower47_33) (h:=640) (by decide +kernel) Acc.Rows40Orders.lower47_33.trialOK_here Acc.Rows40Orders.lower47_33.pricing⟩

def lower48_33 : Quote := ⟨48,33,28,1337388945343942912,235965111901051328,682,354,68,93454679184974266368⟩
theorem lower48_33_ok : Good lower48_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_33) (h:=640) (by decide +kernel) Acc.Rows40Orders.lower48_33.trialOK_here Acc.Rows40Orders.lower48_33.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper32 -/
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
private def bid32F_lower47_33 : Gain.Quote := {lower47_33 with k := 33}
private theorem bid32F_lower47_33_ok : Gain.Good bid32F_lower47_33 :=
  limit_quote lower47_33_ok (k:=33) (by decide)
private def grid32F_68 : Gain.Early.Band := ⟨68,34,4749,3370,29465⟩
private theorem grid32F_68_ok : Gain.Early.Rows40Advanced.Raised grid32F_68 := by rwk
private theorem band32F_68 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_68 bid32F_lower47_33 32 22525 29475 89 := by rwk
private def grid32F_90 : Gain.Early.Band := ⟨90,34,5575,2870,445⟩
private theorem grid32F_90_ok : Gain.Early.Rows40Advanced.Raised grid32F_90 := by rwk
private theorem band32F_90 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_90 bid32F_lower47_33 32 22750 29475 97 := by rwk
private def grid32F_98 : Gain.Early.Band := ⟨98,34,5777,2770,2060⟩
private theorem grid32F_98_ok : Gain.Early.Rows40Advanced.Raised grid32F_98 := by rwk
private theorem band32F_98 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_98 bid32F_lower47_33 32 22900 29475 99 := by rwk
private def bid32F_lower48_33 : Gain.Quote := {lower48_33 with k := 33}
private theorem bid32F_lower48_33_ok : Gain.Good bid32F_lower48_33 :=
  limit_quote lower48_33_ok (k:=33) (by decide)
private def grid32F_100 : Gain.Early.Band := ⟨100,34,5825,2747,2717⟩
private theorem grid32F_100_ok : Gain.Early.Rows40Advanced.Raised grid32F_100 := by rwk
private theorem band32F_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_100 bid32F_lower48_33 32 22950 29475 103 := by rwk
private def bid32F_lower50_33 : Gain.Quote := {lower50_33 with k := 33}
private theorem bid32F_lower50_33_ok : Gain.Good bid32F_lower50_33 :=
  limit_quote lower50_33_ok (k:=33) (by decide)
private def grid32F_104 : Gain.Early.Band := ⟨104,34,5928,2700,4213⟩
private theorem grid32F_104_ok : Gain.Early.Rows40Advanced.Raised grid32F_104 := by rwk
private theorem band32F_104 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_104 bid32F_lower50_33 32 23025 29475 110 := by rwk
private def bid32F_lower52_33 : Gain.Quote := {lower52_33 with k := 33}
private theorem bid32F_lower52_33_ok : Gain.Good bid32F_lower52_33 :=
  limit_quote lower52_33_ok (k:=33) (by decide)
private def grid32F_111 : Gain.Early.Band := ⟨111,34,6103,2622,7826⟩
private theorem grid32F_111_ok : Gain.Early.Rows40Advanced.Raised grid32F_111 := by rwk
private theorem band32F_111 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_111 bid32F_lower52_33 32 23175 29475 118 := by rwk
private def bid32F_556 : Gain.Quote := {high556 with k := 33}
private theorem bid32F_556_ok : Gain.Good bid32F_556 :=
  limit_quote high556_ok (k:=33) (by decide)
private def grid32F_119 : Gain.Early.Band := ⟨119,34,6299,2541,13353⟩
private theorem grid32F_119_ok : Gain.Early.Rows40Advanced.Raised grid32F_119 := by rwk
private theorem band32F_119 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_119 bid32F_556 32 23350 29475 127 := by rwk
private def bid32F_596 : Gain.Quote := {high596 with k := 33}
private theorem bid32F_596_ok : Gain.Good bid32F_596 :=
  limit_quote high596_ok (k:=33) (by decide)
private def grid32F_128 : Gain.Early.Band := ⟨128,34,6528,2451,21652⟩
private theorem grid32F_128_ok : Gain.Early.Rows40Advanced.Raised grid32F_128 := by rwk
private theorem band32F_128 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_128 bid32F_596 32 23550 29475 143 := by rwk
private def bid32F_646 : Gain.Quote := {high646 with k := 33}
private theorem bid32F_646_ok : Gain.Good bid32F_646 :=
  limit_quote high646_ok (k:=33) (by decide)
private def grid32F_144 : Gain.Early.Band := ⟨144,34,6928,2310,40087⟩
private theorem grid32F_144_ok : Gain.Early.Rows40Advanced.Raised grid32F_144 := by rwk
private theorem band32F_144 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_144 bid32F_646 32 23925 29475 161 := by rwk
private def bid32F_733 : Gain.Quote := {high733 with k := 33}
private theorem bid32F_733_ok : Gain.Good bid32F_733 :=
  limit_quote high733_ok (k:=33) (by decide)
private def grid32F_162 : Gain.Early.Band := ⟨162,34,7378,2169,66374⟩
private theorem grid32F_162_ok : Gain.Early.Rows40Advanced.Raised grid32F_162 := by rwk
private theorem band32F_162 :
    Gain.Rows60Rapid.FirstGrid.Region grid32F_162 bid32F_733 32 24325 29475 169 := by rwk

theorem range32F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 940 ≤ spanGap i j)
    (hk : 32 ≤ k) (hK : k ≤ 33) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 68 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=34) (J:=152) (Z:=68) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 169 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h89 : i-j ≤ 89
  · have hj' := cornerSplitJ (d:=68) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_68_ok bid32F_lower47_33_ok band32F_68 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 68 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h97 : i-j ≤ 97
  · have hj' := cornerSplitJ (d:=90) (t:=110) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_90_ok bid32F_lower47_33_ok band32F_90 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 90 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h99 : i-j ≤ 99
  · have hj' := cornerSplitJ (d:=98) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_98_ok bid32F_lower47_33_ok band32F_98 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 98 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h103 : i-j ≤ 103
  · have hj' := cornerSplitJ (d:=100) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_100_ok bid32F_lower48_33_ok band32F_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := cornerSplitJ (d:=104) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_104_ok bid32F_lower50_33_ok band32F_104 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 104 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h118 : i-j ≤ 118
  · have hj' := cornerSplitJ (d:=111) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_111_ok bid32F_lower52_33_ok band32F_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 111 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := cornerSplitJ (d:=119) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_119_ok bid32F_556_ok band32F_119 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 119 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h143 : i-j ≤ 143
  · have hj' := cornerSplitJ (d:=128) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_128_ok bid32F_596_ok band32F_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 128 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  by_cases h161 : i-j ≤ 161
  · have hj' := cornerSplitJ (d:=144) (t:=157) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_144_ok bid32F_646_ok band32F_144 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 144 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
  have hj' := cornerSplitJ (d:=162) (t:=173) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid32F_162_ok bid32F_733_ok band32F_162 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 162 ≤ i-j; omega) (by omega)
      hk hK (by change k < 34; omega) hn
private def bid34F_lower47_35 : Gain.Quote := {lower47_35 with k := 35}
private theorem bid34F_lower47_35_ok : Gain.Good bid34F_lower47_35 :=
  limit_quote lower47_35_ok (k:=35) (by decide)
private def grid34F_66 : Gain.Early.Band := ⟨66,36,4015,3986,164641⟩
private theorem grid34F_66_ok : Gain.Early.Rows40Advanced.Raised grid34F_66 := by rwk
private theorem band34F_66 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_66 bid34F_lower47_35 34 22525 29475 88 := by rwk
private def grid34F_89 : Gain.Early.Band := ⟨89,36,5520,2899,632197⟩
private theorem grid34F_89_ok : Gain.Early.Rows40Advanced.Raised grid34F_89 := by rwk
private theorem band34F_89 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_89 bid34F_lower47_35 34 22800 29475 102 := by rwk
private def grid34F_103 : Gain.Early.Band := ⟨103,36,5869,2727,662507⟩
private theorem grid34F_103_ok : Gain.Early.Rows40Advanced.Raised grid34F_103 := by rwk
private theorem band34F_103 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_103 bid34F_lower47_35 34 23100 29475 105 := by rwk
private def bid34F_994 : Gain.Quote := {high994 with k := 35}
private theorem bid34F_994_ok : Gain.Good bid34F_994 :=
  limit_quote high994_ok (k:=35) (by decide)
private def grid34F_106 : Gain.Early.Band := ⟨106,36,5946,2691,670989⟩
private theorem grid34F_106_ok : Gain.Early.Rows40Advanced.Raised grid34F_106 := by rwk
private theorem band34F_106 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_106 bid34F_994 34 23150 29475 110 := by rwk
private def bid34F_995 : Gain.Quote := {high995 with k := 35}
private theorem bid34F_995_ok : Gain.Good bid34F_995 :=
  limit_quote high995_ok (k:=35) (by decide)
private def grid34F_111 : Gain.Early.Band := ⟨111,36,6069,2637,682053⟩
private theorem grid34F_111_ok : Gain.Early.Rows40Advanced.Raised grid34F_111 := by rwk
private theorem band34F_111 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_111 bid34F_995 34 23250 29475 123 := by rwk
private def bid34F_596 : Gain.Quote := {high596 with k := 35}
private theorem bid34F_596_ok : Gain.Good bid34F_596 :=
  limit_quote high596_ok (k:=35) (by decide)
private def grid34F_124 : Gain.Early.Band := ⟨124,36,6397,2502,715705⟩
private theorem grid34F_124_ok : Gain.Early.Rows40Advanced.Raised grid34F_124 := by rwk
private theorem band34F_124 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_124 bid34F_596 34 23550 29475 154 := by rwk
private def bid34F_650 : Gain.Quote := {high650 with k := 35}
private theorem bid34F_650_ok : Gain.Good bid34F_650 :=
  limit_quote high650_ok (k:=35) (by decide)
private def grid34F_155 : Gain.Early.Band := ⟨155,36,7173,2231,799780⟩
private theorem grid34F_155_ok : Gain.Early.Rows40Advanced.Raised grid34F_155 := by rwk
private theorem band34F_155 :
    Gain.Rows60Rapid.FirstGrid.Region grid34F_155 bid34F_650 34 24225 29475 167 := by rwk

theorem range34F (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 940 ≤ spanGap i j)
    (hk : 34 ≤ k) (hK : k ≤ 35) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 66 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=36) (J:=154) (Z:=66) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 167 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerSplitJ (d:=66) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_66_ok bid34F_lower47_35_ok band34F_66 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 66 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := cornerSplitJ (d:=89) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_89_ok bid34F_lower47_35_ok band34F_89 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 89 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := cornerSplitJ (d:=103) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_103_ok bid34F_lower47_35_ok band34F_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 103 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := cornerSplitJ (d:=106) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_106_ok bid34F_994_ok band34F_106 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 106 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := cornerSplitJ (d:=111) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_111_ok bid34F_995_ok band34F_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 111 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  by_cases h154 : i-j ≤ 154
  · have hj' := cornerSplitJ (d:=124) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_124_ok bid34F_596_ok band34F_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 124 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn
  have hj' := cornerSplitJ (d:=155) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid34F_155_ok bid34F_650_ok band34F_155 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 155 ≤ i-j; omega) (by omega)
      hk hK (by change k < 36; omega) hn

theorem below32 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 32 := by
  by_contra! hk
  have hu := below36 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread32 hp hr hs hS hk hu hn
  by_cases h34 : 34 ≤ k
  · exact range34F hp hs hS hj hJ hg h34 (by omega) hd hc hn
  exact range32F hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual32 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.32 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 31 := by
      exact_mod_cast Nat.le_of_lt_succ (below32 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
