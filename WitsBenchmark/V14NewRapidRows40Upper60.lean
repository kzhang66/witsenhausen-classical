/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP51Cap
public import WitsBenchmark.V14NewRapidRows40Gap

public import WitsBenchmark.BP_V14CP94Depot033_M
public import WitsBenchmark.V14GainTrace

public import WitsBenchmark.V14NewRapidRows40Upper65_T

/- Source module: V14NewRapidRows40Spread60 -/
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

private theorem press60 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=65 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 65) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower60_123 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 123 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 60 ≤ k)
    (hK : k < 65) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=40) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 181 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 50 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h146 : i ≤ 146
  · exact press60 (l:=124) (u:=146) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h167 : i ≤ 167
  · exact press60 (l:=147) (u:=167) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h180 : i ≤ 180
  · exact press60 (l:=168) (u:=180) (A:=63) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press60 (l:=181) (u:=181) (A:=61) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower60_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 142) (hd : j < i) (_ht : 60 ≤ k)
    (hK : k < 65) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=43) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 192 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 51 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h160 : i ≤ 160
  · exact press60 (l:=134) (u:=160) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h179 : i ≤ 179
  · exact press60 (l:=161) (u:=179) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press60 (l:=180) (u:=188) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h191 : i ≤ 191
  · exact press60 (l:=189) (u:=191) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press60 (l:=192) (u:=192) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower60_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 143 ≤ j) (hJ : j ≤ 155) (hd : j < i) (_ht : 60 ≤ k)
    (hK : k < 65) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 195 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 41 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h169 : i ≤ 169
  · exact press60 (l:=144) (u:=169) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h185 : i ≤ 185
  · exact press60 (l:=170) (u:=185) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h192 : i ≤ 192
  · exact press60 (l:=186) (u:=192) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h194 : i ≤ 194
  · exact press60 (l:=193) (u:=194) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press60 (l:=195) (u:=195) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower60_156 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 156 ≤ j) (hJ : j ≤ 170) (hd : j < i) (_ht : 60 ≤ k)
    (hK : k < 65) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=48) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 198 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 29 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h180 : i ≤ 180
  · exact press60 (l:=157) (u:=180) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h192 : i ≤ 192
  · exact press60 (l:=181) (u:=192) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h197 : i ≤ 197
  · exact press60 (l:=193) (u:=197) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press60 (l:=198) (u:=198) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower60_171 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 171 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 60 ≤ k)
    (hK : k < 65) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=52) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 13 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h191 : i ≤ 191
  · exact press60 (l:=172) (u:=191) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press60 (l:=192) (u:=200) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press60 (l:=201) (u:=201) (A:=65) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread60 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 60 ≤ k) (hK : k < 65)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ 820 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj : 123 ≤ j := by
    by_contra! ht
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hx := Nat.mul_le_mul (show j+1 ≤ 123 by omega) (show j+1 ≤ 123 by omega)
    omega
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h132 : j ≤ 132
  · exact lower60_123 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact lower60_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h155 : j ≤ 155
  · exact lower60_143 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h170 : j ≤ 170
  · exact lower60_156 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower60_171 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid5_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower41_64


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower41_64
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower42_59


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower42_59
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower41_64 : Quote := ⟨41,64,40,1106804644422573312,630604855447301731,779,359,86,105898025150340399104⟩
theorem lower41_64_ok : Good lower41_64 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower41_64) (h:=730) (by decide +kernel) Acc.Rows40Orders.lower41_64.trialOK_here Acc.Rows40Orders.lower41_64.pricing⟩

def lower42_59 : Quote := ⟨42,59,40,1083746214330436352,527679925023355724,773,351,85,86701969880810192896⟩
theorem lower42_59_ok : Good lower42_59 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower42_59) (h:=725) (by decide +kernel) Acc.Rows40Orders.lower42_59.trialOK_here Acc.Rows40Orders.lower42_59.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper60 -/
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
theorem corner60J {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 123 ≤ j) (hc : t ≤ 123 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid60_lower41_64 : Gain.Quote := {lower41_64 with k := 60}
private theorem bid60_lower41_64_ok : Gain.Good bid60_lower41_64 :=
  limit_quote lower41_64_ok (k:=60) (by decide)
private theorem band60_1 :
    Gain.Rows60Rapid.Band bid60_lower41_64 60 23075 29475 25 275 3881 := by rwk
private theorem band60_12 :
    Gain.Rows60Rapid.Band bid60_lower41_64 60 23075 29475 300 550 3617 := by rwk
private theorem band60_23 :
    Gain.Rows60Rapid.Band bid60_lower41_64 60 23125 29475 575 800 3373 := by rwk
private theorem band60_33 :
    Gain.Rows60Rapid.Band bid60_lower41_64 60 23175 29475 825 1000 3167 := by rwk
private theorem band60_41 :
    Gain.Rows60Rapid.Band bid60_lower41_64 60 23225 29475 1025 1175 3013 := by rwk
private theorem band60_48 :
    Gain.Rows60Rapid.Band bid60_lower41_64 60 23300 29475 1200 1325 2886 := by rwk
private theorem band60_54 :
    Gain.Rows60Rapid.Band bid60_lower41_64 60 23350 29475 1350 1425 2782 := by rwk
private theorem band60_58 :
    Gain.Rows60Rapid.Band bid60_lower41_64 60 23400 29475 1450 1500 2716 := by rwk
private def bid60_lower42_69 : Gain.Quote := {lower42_69 with k := 60}
private theorem bid60_lower42_69_ok : Gain.Good bid60_lower42_69 :=
  limit_quote lower42_69_ok (k:=60) (by decide)
private theorem band60_61 :
    Gain.Rows60Rapid.Band bid60_lower42_69 60 23425 29475 1525 1575 2668 := by rwk
private theorem band60_64 :
    Gain.Rows60Rapid.Band bid60_lower42_69 60 23450 29475 1600 1625 2621 := by rwk
private theorem band60_66 :
    Gain.Rows60Rapid.Band bid60_lower42_69 60 23475 29475 1650 1650 2590 := by rwk
private theorem band60_67 :
    Gain.Rows60Rapid.Band bid60_lower42_69 60 23500 29475 1675 1675 2575 := by rwk
private theorem band60_68 :
    Gain.Rows60Rapid.Band bid60_lower42_69 60 23500 29475 1700 1700 2560 := by rwk
private def bid60_451 : Gain.Quote := {high451 with k := 60}
private theorem bid60_451_ok : Gain.Good bid60_451 :=
  limit_quote high451_ok (k:=60) (by decide)
private theorem band60_69 :
    Gain.Rows60Rapid.Band bid60_451 60 23525 29475 1725 1900 2545 := by rwk
private theorem band60_77 :
    Gain.Rows60Rapid.Band bid60_451 60 23625 29475 1925 2025 2429 := by rwk
private def bid60_51 : Gain.Quote := {high51 with k := 60}
private theorem bid60_51_ok : Gain.Good bid60_51 :=
  limit_quote high51_ok (k:=60) (by decide)
private theorem band60_82 :
    Gain.Rows60Rapid.Band bid60_51 60 23700 29475 2050 2700 2361 := by rwk
private def bid60_50 : Gain.Quote := {high50 with k := 60}
private theorem bid60_50_ok : Gain.Good bid60_50 :=
  limit_quote high50_ok (k:=60) (by decide)
private theorem band60_109 :
    Gain.Rows60Rapid.Band bid60_50 60 24100 29475 2725 3300 2037 := by rwk

theorem range60 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 123 ≤ j) (hJ : j ≤ 189) (hg : 820 ≤ spanGap i j)
    (hk : 60 ≤ k) (hK : k ≤ 60) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 132 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h11 : i-j ≤ 11
  · have hj' := corner60J (d:=1) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower41_64_ok band60_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h22 : i-j ≤ 22
  · have hj' := corner60J (d:=12) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower41_64_ok band60_12 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h32 : i-j ≤ 32
  · have hj' := corner60J (d:=23) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower41_64_ok band60_23 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h40 : i-j ≤ 40
  · have hj' := corner60J (d:=33) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower41_64_ok band60_33 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h47 : i-j ≤ 47
  · have hj' := corner60J (d:=41) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower41_64_ok band60_41 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h53 : i-j ≤ 53
  · have hj' := corner60J (d:=48) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower41_64_ok band60_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h57 : i-j ≤ 57
  · have hj' := corner60J (d:=54) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower41_64_ok band60_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h60 : i-j ≤ 60
  · have hj' := corner60J (d:=58) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower41_64_ok band60_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h63 : i-j ≤ 63
  · have hj' := corner60J (d:=61) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower42_69_ok band60_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h65 : i-j ≤ 65
  · have hj' := corner60J (d:=64) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower42_69_ok band60_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h66 : i-j ≤ 66
  · have hj' := corner60J (d:=66) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower42_69_ok band60_66 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := corner60J (d:=67) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower42_69_ok band60_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h68 : i-j ≤ 68
  · have hj' := corner60J (d:=68) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_lower42_69_ok band60_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h76 : i-j ≤ 76
  · have hj' := corner60J (d:=69) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_451_ok band60_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hj' := corner60J (d:=77) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_451_ok band60_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := corner60J (d:=82) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid60_51_ok band60_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner60J (d:=109) (t:=164) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid60_50_ok band60_109 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid61_lower41_64 : Gain.Quote := {lower41_64 with k := 64}
private theorem bid61_lower41_64_ok : Gain.Good bid61_lower41_64 :=
  limit_quote lower41_64_ok (k:=64) (by decide)
private theorem band61_1 :
    Gain.Rows60Rapid.Band bid61_lower41_64 61 23100 29475 25 250 4007 := by rwk
private theorem band61_11 :
    Gain.Rows60Rapid.Band bid61_lower41_64 61 23125 29475 275 500 3766 := by rwk
private theorem band61_21 :
    Gain.Rows60Rapid.Band bid61_lower41_64 61 23150 29475 525 750 3541 := by rwk
private theorem band61_31 :
    Gain.Rows60Rapid.Band bid61_lower41_64 61 23200 29475 775 950 3330 := by rwk
private theorem band61_39 :
    Gain.Rows60Rapid.Band bid61_lower41_64 61 23250 29475 975 1125 3173 := by rwk
private theorem band61_46 :
    Gain.Rows60Rapid.Band bid61_lower41_64 61 23325 29475 1150 1275 3042 := by rwk
private theorem band61_52 :
    Gain.Rows60Rapid.Band bid61_lower41_64 61 23375 29475 1300 1375 2936 := by rwk
private theorem band61_56 :
    Gain.Rows60Rapid.Band bid61_lower41_64 61 23400 29475 1400 1450 2868 := by rwk
private def bid61_lower42_69 : Gain.Quote := {lower42_69 with k := 64}
private theorem bid61_lower42_69_ok : Gain.Good bid61_lower42_69 :=
  limit_quote lower42_69_ok (k:=64) (by decide)
private theorem band61_59 :
    Gain.Rows60Rapid.Band bid61_lower42_69 61 23450 29475 1475 1525 2818 := by rwk
private theorem band61_62 :
    Gain.Rows60Rapid.Band bid61_lower42_69 61 23475 29475 1550 1600 2769 := by rwk
private theorem band61_65 :
    Gain.Rows60Rapid.Band bid61_lower42_69 61 23500 29475 1625 1650 2722 := by rwk
private theorem band61_67 :
    Gain.Rows60Rapid.Band bid61_lower42_69 61 23525 29475 1675 1675 2691 := by rwk
private def bid61_451 : Gain.Quote := {high451 with k := 64}
private theorem bid61_451_ok : Gain.Good bid61_451 :=
  limit_quote high451_ok (k:=64) (by decide)
private theorem band61_68 :
    Gain.Rows60Rapid.Band bid61_451 61 23550 29475 1700 1875 2675 := by rwk
private theorem band61_76 :
    Gain.Rows60Rapid.Band bid61_451 61 23650 29475 1900 2000 2557 := by rwk
private theorem band61_81 :
    Gain.Rows60Rapid.Band bid61_451 61 23700 29475 2025 2075 2487 := by rwk
private def bid61_51 : Gain.Quote := {high51 with k := 64}
private theorem bid61_51_ok : Gain.Good bid61_51 :=
  limit_quote high51_ok (k:=64) (by decide)
private theorem band61_84 :
    Gain.Rows60Rapid.Band bid61_51 61 23750 29475 2100 2725 2446 := by rwk
private def bid61_50 : Gain.Quote := {high50 with k := 64}
private theorem bid61_50_ok : Gain.Good bid61_50 :=
  limit_quote high50_ok (k:=64) (by decide)
private theorem band61_110 :
    Gain.Rows60Rapid.Band bid61_50 61 24150 29475 2750 3275 2130 := by rwk

theorem range61 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 123 ≤ j) (hJ : j ≤ 189) (hg : 820 ≤ spanGap i j)
    (hk : 61 ≤ k) (hK : k ≤ 64) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 131 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h10 : i-j ≤ 10
  · have hj' := corner60J (d:=1) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower41_64_ok band61_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h20 : i-j ≤ 20
  · have hj' := corner60J (d:=11) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower41_64_ok band61_11 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h30 : i-j ≤ 30
  · have hj' := corner60J (d:=21) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower41_64_ok band61_21 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h38 : i-j ≤ 38
  · have hj' := corner60J (d:=31) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower41_64_ok band61_31 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h45 : i-j ≤ 45
  · have hj' := corner60J (d:=39) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower41_64_ok band61_39 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h51 : i-j ≤ 51
  · have hj' := corner60J (d:=46) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower41_64_ok band61_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h55 : i-j ≤ 55
  · have hj' := corner60J (d:=52) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower41_64_ok band61_52 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h58 : i-j ≤ 58
  · have hj' := corner60J (d:=56) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower41_64_ok band61_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h61 : i-j ≤ 61
  · have hj' := corner60J (d:=59) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower42_69_ok band61_59 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h64 : i-j ≤ 64
  · have hj' := corner60J (d:=62) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower42_69_ok band61_62 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h66 : i-j ≤ 66
  · have hj' := corner60J (d:=65) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower42_69_ok band61_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h67 : i-j ≤ 67
  · have hj' := corner60J (d:=67) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_lower42_69_ok band61_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h75 : i-j ≤ 75
  · have hj' := corner60J (d:=68) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_451_ok band61_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h80 : i-j ≤ 80
  · have hj' := corner60J (d:=76) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_451_ok band61_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hj' := corner60J (d:=81) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_451_ok band61_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := corner60J (d:=84) (t:=150) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61_51_ok band61_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := corner60J (d:=110) (t:=166) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid61_50_ok band61_110 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below60 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 60 := by
  by_contra! hk
  have hu := below65 hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread60 hp hr hs hS hk hu hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  by_cases h61 : 61 ≤ k
  · exact range61 hp hs hS hj hJ hg h61 (by omega) hd hc hn
  exact range60 hp hs hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual60 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.60 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 59 := by
      exact_mod_cast Nat.le_of_lt_succ (below60 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
