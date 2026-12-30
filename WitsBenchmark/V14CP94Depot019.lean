/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP94Depot018
@[expose] public section

/- V14NewAtlasEntryGrid10 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}


private theorem p94_328_block10_101 : Rows 16 10 146 0 101 105 :=
  fast_rows [[(66,0,8)],[(66,0,9)],[(66,0,10)],[(66,0,11)],[(66,0,12)]] (by decide +kernel)

private theorem p94_328_block10_106 : Rows 16 10 146 0 106 110 :=
  fast_rows [[(66,0,13)],[(66,0,14)],[(66,0,15)],[(66,0,16)],[(66,0,17)]] (by decide +kernel)

private theorem p94_328_block10_111 : Rows 16 10 146 0 111 115 :=
  fast_rows [[(66,0,18)],[(66,0,19)],[(66,0,20)],[(66,0,21)],[(66,0,22)]] (by decide +kernel)

private theorem p94_328_block10_116 : Rows 16 10 146 0 116 120 :=
  fast_rows [[(66,0,23)],[(66,0,24)],[(66,0,25)],[(66,0,26)],[(66,0,27)]] (by decide +kernel)

private theorem p94_328_block10_121 : Rows 16 10 146 0 121 125 :=
  fast_rows [[(66,0,28)],[(66,0,29)],[(66,0,30)],[(66,0,31)],[(66,0,32)]] (by decide +kernel)

private theorem p94_328_block10_126 : Rows 16 10 146 0 126 130 :=
  fast_rows [[(66,0,33)],[(66,0,34)],[(66,0,35)],[(66,0,36),(136,3,37)],[(66,0,38),(136,3,39)]] (by decide +kernel)

private theorem p94_328_block10_131 : Rows 16 10 146 0 131 135 :=
  fast_rows [[(66,0,40),(137,3,41)],[(66,0,42),(136,3,43)],[(66,0,44),(137,3,45)],[(66,0,46),(136,3,47)],[(66,0,48),(137,3,49)]] (by decide +kernel)

private theorem p94_328_block10_136 : Rows 16 10 146 0 136 140 :=
  fast_rows [[(66,0,50),(136,3,51)],[(66,0,52),(135,3,53)],[(66,0,54),(134,3,55)],[(66,0,56),(134,3,57)],[(66,0,58),(132,3,59)]] (by decide +kernel)

private theorem p94_328_block10_141 : Rows 16 10 146 0 141 145 :=
  fast_rows [[(66,0,60),(131,3,61)],[(66,0,62),(129,3,63)],[(66,0,64),(128,3,65)],[(66,0,66),(125,3,67)],[(66,0,68),(123,3,69)]] (by decide +kernel)

private theorem p94_328_block10_146 : Rows 16 10 146 0 146 150 :=
  fast_rows [[(66,0,70),(121,3,71)],[(69,2,73),(66,0,72)],[(69,2,75),(66,0,74)],[(66,2,77)],[(66,2,79)]] (by decide +kernel)

private theorem p94_328_block10_151 : Rows 16 10 146 0 151 155 :=
  fast_rows [[(66,0,81)],[(66,0,83)],[(66,0,85)],[(66,0,87)],[(66,0,89)]] (by decide +kernel)

private theorem p94_328_block10_156 : Rows 16 10 146 0 156 160 :=
  fast_rows [[(66,0,91)],[(66,0,93)],[(66,0,95)],[(66,0,97)],[(66,0,99)]] (by decide +kernel)

private theorem p94_328_block10_161 : Rows 16 10 146 0 161 165 :=
  fast_rows [[(66,0,101)],[(66,0,103),(140,3,104)],[(66,0,106),(135,3,107)],[(66,0,109),(130,3,110)],[(75,3,113),(66,0,111)]] (by decide +kernel)

private theorem p94_328_block10_166 : Rows 16 10 146 0 166 170 :=
  fast_rows [[(69,2,116),(66,0,114)],[(66,2,119)],[(66,0,122)],[(66,0,125)],[(66,0,128)]] (by decide +kernel)

private theorem p94_328_block10_171 : Rows 16 10 146 0 171 175 :=
  fast_rows [[(66,0,131)],[(66,0,134),(132,3,135)],[(66,0,139)],[(66,0,143)],[(66,0,147),(136,3,148)]] (by decide +kernel)

private theorem p94_328_block10_176 : Rows 16 10 146 0 176 180 :=
  fast_rows [[(66,0,153)],[(66,0,157)],[(66,0,161),(137,3,162)],[(66,0,166)],[(75,3,170),(66,0,167)]] (by decide +kernel)

private theorem p94_328_block10_181 : Rows 16 10 146 0 181 185 :=
  fast_rows [[(66,1,174)],[(80,3,178),(67,0,175)],[(68,0,181)],[(68,0,185),(136,3,186)],[(80,3,191),(69,0,187)]] (by decide +kernel)

private theorem p94_328_block10_186 : Rows 16 10 146 0 186 190 :=
  fast_rows [[(69,2,196)],[(70,0,201),(133,3,202)],[(80,3,207),(71,0,203)],[(71,1,212)],[(80,3,217),(72,0,213)]] (by decide +kernel)

private theorem p94_328_block10_191 : Rows 16 10 146 0 191 195 :=
  fast_rows [[(73,1,221)],[(80,3,226),(73,0,222)],[(80,3,231),(74,0,227)],[(80,3,236),(74,0,232)],[(120,3,241),(75,0,238)]] (by decide +kernel)

private theorem p94_328_block10_196 : Rows 16 10 146 0 196 200 :=
  fast_rows [[(121,0,246),(76,0,243)],[(92,3,251),(76,0,248)],[(123,0,256),(77,0,253)],[(125,3,261),(78,2,260)],[(125,0,266),(78,0,263)]] (by decide +kernel)

private theorem p94_328_block10_201 : Rows 16 10 146 0 201 205 :=
  fast_rows [[(92,3,271),(79,0,268)],[(127,0,276),(79,0,273)],[(128,1,281),(80,0,278)],[(130,3,286),(81,0,283),(129,0,285)],[(130,0,290),(81,0,287)]] (by decide +kernel)

private theorem p94_328_block10_206 : Rows 16 10 146 0 206 210 :=
  fast_rows [[(131,0,295),(82,0,292)],[(82,0,296),(132,0,298),(143,3,299)],[(133,0,303),(83,0,300)],[(134,0,307),(84,0,304)],[(84,0,308),(135,0,311)]] (by decide +kernel)

private theorem p94_328_block10_211 : Rows 16 10 146 0 211 215 :=
  fast_rows [[(85,0,312),(136,0,316)],[(85,0,317),(137,0,321)],[(86,0,322),(138,3,326)],[(87,0,327),(139,1,330),(142,3,331)],[(87,0,332),(140,3,335)]] (by decide +kernel)

private theorem p94_328_block10_216 : Rows 16 10 146 0 216 220 :=
  fast_rows [[(88,0,336),(141,3,340)],[(88,0,341),(142,3,344)],[(89,0,345),(143,3,348)],[(90,0,349)],[(90,0,351)]] (by decide +kernel)

private theorem p94_328_block10_221 : Rows 16 10 146 0 221 224 :=
  fast_rows [[(91,0,354)],[(91,0,357)],[(92,0,359)],[(92,3,362)]] (by decide +kernel)
theorem cover10 : Rows 16 10 146 0 101 224 :=
  (add_rows p94_328_block10_101 (add_rows p94_328_block10_106 (add_rows p94_328_block10_111 (add_rows p94_328_block10_116 (add_rows p94_328_block10_121 (add_rows p94_328_block10_126 (add_rows p94_328_block10_131 (add_rows p94_328_block10_136 (add_rows p94_328_block10_141 (add_rows p94_328_block10_146 (add_rows p94_328_block10_151 (add_rows p94_328_block10_156 (add_rows p94_328_block10_161 (add_rows p94_328_block10_166 (add_rows p94_328_block10_171 (add_rows p94_328_block10_176 (add_rows p94_328_block10_181 (add_rows p94_328_block10_186 (add_rows p94_328_block10_191 (add_rows p94_328_block10_196 (add_rows p94_328_block10_201 (add_rows p94_328_block10_206 (add_rows p94_328_block10_211 (add_rows p94_328_block10_216 p94_328_block10_221))))))))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
end
end

/- V14NewAtlasArrival -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ}
variable {r a q u m L β ξ c y v : ℝ}



def Arrival (r a : ℝ) := 16.25 < a ∨ 14.75 < a ∧ 2.7 < a-r ∨ 14 < a ∧ 3.65 < a-r

def Sector (s : ℕ) (m : ℝ) := 25 ≤ s ∨ 19 ≤ s ∧ 2.7 ≤ m ∨ 16 ≤ s ∧ 3.65 ≤ m

theorem sector_tier (h : Sector s m) : Guard14.Tier s m := by
  rcases h with h | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega,h'⟩)
  exact Or.inr (Or.inr ⟨by omega,h'⟩)

theorem arrival_sector (hz : Arrival r a) (he : a ≤ centerHi s)
    (hb : Bands a (a-r) (centerHi s) m L β ξ c) : Sector s m := by
  unfold centerHi centerLo at he
  by_cases h₁ : 16.25 < a
  · left
    by_contra! h'
    have h₂ : (s:ℝ) ≤ 24 := by exact_mod_cast (show s ≤ 24 by omega)
    linarith only [he,h₁,h₂]
  have h₂ := hb.range.2
  have h₃ : 16 ≤ s := by
    by_contra! h'
    have h₄ : (s:ℝ) ≤ 15 := by exact_mod_cast (show s ≤ 15 by omega)
    rcases hz with h|h|h
    · exact h₁ h
    · linarith only [h.1,he,h₄]
    · linarith only [h.1,he,h₄]
  rcases hb.code with ⟨_,hM,_⟩|⟨hm,hM,_⟩|⟨h₅,_⟩
  · rcases hz with h|h|h
    · exact (h₁ h).elim
    · linarith only [h.2,h₂,hM]
    · linarith only [h.2,h₂,hM]
  · right;left
    refine ⟨?_,hm.ge⟩
    by_contra! h'
    have h₄ : (s:ℝ) ≤ 18 := by exact_mod_cast (show s ≤ 18 by omega)
    rcases hz with h|h|h
    · exact h₁ h
    · linarith only [h.1,he,h₄]
    · linarith only [h.2,h₂,hM]
  rcases h₅ with ⟨hm,_⟩|⟨_,ha⟩
  · exact Or.inr (Or.inr ⟨h₃,hm.ge⟩)
  linarith only [ha,h₁]


theorem sector_position {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : Sector s m) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    j+76 ≤ i ∧ i < j+225 ∧ 93 ≤ j ∧ 900 ≤ spanGap i j := by
  by_cases h : 40 ≤ s
  · obtain ⟨hl,hu,hj',hg,_⟩ := outer_position hp hr h hj hk hn
    exact ⟨by omega,hu,hj',by omega⟩
  obtain ⟨hj',hl⟩ : 93 ≤ j ∧ j+76 ≤ i := by
    unfold Sector at hs
    cases hr with
    | short _ =>
      have he : 25 ≤ s := by
        rcases hs with h|h|h <;> first | omega | norm_num at h
      exact Entry30.accept hp he (by norm_num) (by norm_num) (by norm_num) hj hk Entry30.cover5 hn
    | medium _ =>
      have he : 19 ≤ s := by
        rcases hs with h|h|h <;> first | omega | norm_num at h
      exact Entry30.accept hp he (by norm_num) (by norm_num) (by norm_num) hj hk Entry30.cover7 hn
    | long _ =>
      have he : 16 ≤ s := by rcases hs with h|h|h <;> omega
      exact Entry30.accept hp he (by norm_num) (by norm_num) (by norm_num) hj hk Entry30.cover10 hn
    | middle _ _ => omega
    | late _ => omega
  have hL := Calc.Ray.length_limit hp hr hn
  have hu : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
  refine ⟨hl,by omega,hj',?_⟩
  by_cases he : 26 ≤ s
  · exact le_trans (by decide : 900 ≤ 920) (Guard.angle26 hp hr he (by omega) hl hj' hk hn).1
  exact (Guard14.angle14 hp hr (sector_tier hs) (by omega) hl hj' hk hn).2.1

theorem arrival_cell (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : Arrival r a)
    (hv : R (p.fit T) u < 0.27) :

    ∃ s i j k : ℕ, k < 27 ∧ 93 ≤ j ∧ j+76 ≤ i ∧ 900 ≤ spanGap i j ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      ∃ m L β ξ c y v : ℝ, Sector s m ∧ RowCode s m L β ξ c ∧
        Necessary p true s i j k m L β ξ c y v := by
  have ha' : 10 ≤ a := by
    rcases hz with h|h|h
    · linarith only [h]
    · linarith only [h.1]
    · linarith only [h.1]
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands ha' ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  have hs' := arrival_sector hz he.2 hb
  obtain ⟨hl,hl',hj₁,hg₀⟩ := sector_position hp hr hs' hj' hk' hn
  have hk₂ : p.k^2=0.04 := by rw [hk];norm_num
  have hp' := zoned_data ht hp hk₂ hi ha ho hq hc hh hj₁ hg₀ hl hl' hv
  exact ⟨s,i,j,k,hk',hj₁,hl,hg₀,hh,_,_,_,_,_,_,_,hs',hr,upgrade ht hp hk₂ he hq hc hh hp' hn⟩


theorem geometry_of_arrival (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : Arrival r a)
    (hv : R (p.fit T) u < 0.27) :
    2.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      4.505 ≤ u-leftSignal T (a+q) := by
  obtain ⟨s,i,j,k,_,hj,hl,hg,hh,_,_,_,_,_,_,_,_,hr,hn⟩ :=
    arrival_cell ht hp hk hi ha ho hq hu hc hz hv
  have h₁ := (ho.slab q ⟨by linarith only [hq],le_rfl⟩).2.2.2.1
  rw [sideValue,if_pos rfl] at h₁
  have hy := hh.qCell.1
  have hx := hh.dCell
  unfold floorD node at hx
  unfold node at hy
  have hr' : (j:ℝ)+76 ≤ i := by exact_mod_cast hl
  have hj' : (93:ℝ) ≤ j := by exact_mod_cast hj
  have he : (901:ℝ)+j ≤ 5*i := by
    exact_mod_cast (show 901+j ≤ 5*i by unfold spanGap at hg;omega)
  have hv' : i < j+225 := by
    have hL := Calc.Ray.length_limit hp hr hn
    have hU : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
    omega
  have hi' : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
  exact ⟨by linarith only [hj',hy],⟨by linarith only [hr',hx.1],
    by linarith only [hi',hx.2]⟩,by linarith only [he,h₁,hx.1,hy]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasPrecise -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Precise
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Calc
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j w z A B i l : ℕ} {m : ℝ}

def Certified (i l z : ℕ) : Prop :=
  below (frac (1105^z) (1000^z) * hiM l * hiH i * fall i l) (Calc.k 25)

instance (i l z : ℕ) : Decidable (Certified i l z) := by
  unfold Certified below
  infer_instance

theorem reverse (hp : p.σ=5) (hi : 0 < i) (hl : i ≤ l) (h : Certified i l z) :
    (1.105:ℝ)^z < tail p (pt i) / tail p (pt l) := by
  have hh := below_val h
  rw [val_k,val_times,val_times,val_times,val_frac _ (by positivity),Nat.cast_pow,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat,←div_pow,
    show (1105:ℝ)/1000=1.105 by norm_num] at hh
  have hd : difference l i = -difference i l := by unfold difference;ring
  have h₁ : (1.105:ℝ)^z * (tail p (pt l) / tail p (pt i)) < 1 := by
    rw [ratio_eq hp,hd,←mul_assoc,←mul_assoc,←mul_assoc]
    have H := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (high_mass hp (hi.trans_le hl))
        (by positivity : 0 ≤ (1.105:ℝ)^z)) (high_rate hp hi)
        (positive_rate p _).le (mul_nonneg (by positivity) (nonneg _)))
      (fall_upper hl) (exp_pos _).le
      (mul_nonneg (mul_nonneg (by positivity) (nonneg _)) (nonneg _))
    linarith only [H,hh]
  rw [←mul_div_assoc,div_lt_iff₀ (tpos p _),one_mul] at h₁
  exact (lt_div_iff₀ (tpos p _)).2 h₁

theorem mass (hp : p.σ=5) (hw : w < origin s) (hm : (w:ℝ)/40 ≤ m)
    (hh : Certified (25*(origin s-w)) (25*(origin s+j)) z) :
    Sharp.trialM z ≤ floorProb p s j m := by
  have H := reverse hp (by omega) (by omega) hh
  have h₁ : pt (25*(origin s-w)) = centerLo s - (w:ℝ)/40 := by
    unfold pt centerLo
    rw [Nat.cast_mul,Nat.cast_sub hw.le,origin]
    push_cast
    ring
  have h₂ : pt (25*(origin s+j)) = centerLo s + node j := by
    unfold pt centerLo node origin
    push_cast
    ring
  rw [h₁,h₂] at H
  unfold Sharp.trialM floorProb
  exact sub_le_sub (H.le.trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left hm _)) (tpos p _).le)) le_rfl

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Precise
end
end

/- V14NewAtlasClearance -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b w lo hi : ℕ} {m L β ξ e y v : ℝ}

def Bound (i j k : ℕ) : Prop :=
  93 ≤ j ∧ j+61 ≤ i ∧ 812 ≤ spanGap i j ∧ (k < 22 → j+70 ≤ i ∧ 857 ≤ spanGap i j)

def demand (i j : ℕ) :=
  min (Entry30.ask i j) (if j<93 ∨ i<j+61 ∨ spanGap i j<812 then 27
    else if i<j+70 ∨ spanGap i j<857 then 22 else 0)

theorem small {next : Bool} (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v) (hx : ¬Bound i j k) :
    i ≤ 224 ∧ j ≤ 143 ∧ k < demand i j := by
  have ht := Entry30.upper_index hk hn
  refine ⟨?_,?_⟩
  · by_cases hh : j < 93
    · exact (Entry30.rectangle hj hk hn (by omega)).1
    have hu := signed_gate (d:=70) (g:=856) (h:=143) hn.gate hn.indices.2.1
      hn.indices.2.2.2.2.1 hk (by decide) (by decide) (by decide)
      (fun h => hx (by unfold Bound spanGap;unfold Position at h;omega))
    unfold Bound spanGap at hx
    omega
  constructor
  · by_cases hh : j < 93
    · omega
    exact signed_gate (d:=70) (g:=856) hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
      (by decide) (by decide) (by decide)
      (fun h => hx (by unfold Bound spanGap;unfold Position at h;omega))
  unfold demand
  unfold Bound at hx
  split_ifs <;> omega

theorem paid (hg : priceGate i j k) (hk : k < demand i j) :
    4*j^2 < 2000*demand i j+5*(i-j+(j-i)+1)^2 := by
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  have ha : (k:ℤ)+1 ≤ demand i j := by omega
  have hu : 4*(j:ℤ)^2 < 2000*(demand i j:ℤ)+5*((↑(i-j+(j-i)+1):ℤ))^2 := by
    split_ifs at hh with h
    · rw [show (↑(i-j+(j-i)+1):ℤ) = (i:ℤ)-j+1 by omega]
      linarith only [hh,ha]
    have hw := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)-i)
      (by omega : (j:ℤ)-i ≤ (↑(i-j+(j-i)+1):ℤ)) 2
    linarith only [hh,ha,hw]
  exact_mod_cast hu

structure Mark where
  l : ℕ
  z : ℕ
  f : ℕ

def Valid (b w i : ℕ) (t : Mark) : Prop :=
  w < origin 0 ∧ 0 < t.z ∧
    Precise.Certified (25*(origin 0-w)) (25*(origin 0+t.l)) t.z ∧
    t.f ≤ Aligned.score t.z (i+b)

def Meets (i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ demand i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (b w i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid b w i t) ∧
  ∀ u : Fin 78, let j := 66 + u.val
                0 < demand i j → 4*j^2 < 2000*demand i j+5*(i-j+(j-i)+1)^2 →
                ∃ t ∈ xs, Meets i j t

instance (b w i : ℕ) (t : Mark) : Decidable (Valid b w i t) := by unfold Valid;infer_instance
instance (i j : ℕ) (t : Mark) : Decidable (Meets i j t) := by unfold Meets;infer_instance
instance (b w i : ℕ) (xs : List Mark) : Decidable (Tested b w i xs) := by
  unfold Tested
  infer_instance

def Rows (b w lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested b w i xs

theorem add_rows {x : ℕ} (hl : Rows b w lo x) (hr : Rows b w (x+1) hi) :
    Rows b w lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested b w (lo+u.val) (f (lo+u.val))) :
    Rows b w lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

def demF (i j : Nat) : Nat := BW.force (raw% 5*i-(j+1)) fun s => BW.Tab.mn (BW.Tab.mn 27 (raw% (9199+(j+1)*(j+1)-(i-j)*(i-j))/400))
  (BW.pick (BW.Tab.orb (Nat.ble (Nat.succ j) 93) (BW.Tab.orb (Nat.ble (Nat.succ i) (raw% j+61)) (Nat.ble (Nat.succ s) 812))) 27
    (BW.pick (BW.Tab.orb (Nat.ble (Nat.succ i) (raw% j+70)) (Nat.ble (Nat.succ s) 857)) 22 0))
theorem demF_eq (i j : ℕ) : demF i j = demand i j := by
  unfold demF demand; rw [BW.Debit.fe,BW.Tab.mn_eq,BW.Tab.mn_eq]
  simp only [BW.Tab.pick_if,BW.Tab.orb_iff,BW.ble_iff,Nat.succ_le_iff]
  rfl

/-- the fast test of a row -/
def rowF (b w i : Nat) (ms : List BW.Tab.M) : Bool := BW.both (Nat.ble (Nat.succ w) 400)
  (BW.Tab.cv (fun L z n => BW.Tab.lvP w L z n) BW.Tab.aT 409 (Nat.add i b) (fun fs => BW.all (fun u => BW.force (raw% 66+u) fun j => BW.force (demF i j) fun d => BW.Tab.imp (Nat.ble 1 d) (BW.force (raw% i-j+(j-i)+1) fun e => BW.Tab.imp (Nat.ble (Nat.succ (raw% 4*(j*j))) (raw% 2000*d+5*(e*e))) (BW.Tab.ht i j d fs))) 0 78) ms [])
theorem rowF_ok (b w i : ℕ) (ms : List BW.Tab.M) (hh : rowF b w i ms = true) : ∃ xs, Tested b w i xs := by
  unfold rowF at hh; rw [BW.both_iff,BW.ble_iff] at hh
  obtain ⟨hw,h⟩ := hh
  obtain ⟨Q,hQ,h⟩ := BW.Tab.cv_ok BW.Tab.a_good ms [] (fun _ h => absurd h List.not_mem_nil) h
  refine ⟨Q.map fun t => ⟨t.1,t.2.1,t.2.2.2⟩,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h₁,h₂⟩ := hQ t ht
    obtain ⟨h₁,h₃⟩ := BW.Tab.lvP_ok h₁
    exact ⟨hw,h₁,h₃,h₂⟩
  · intro u
    have h := (BW.all_iff _ _ _).mp h u.val u.isLt
    rw [Nat.zero_add] at h
    rw [BW.Debit.fe,BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,demF_eq] at h
    intro j h₁ h₂
    rw [Nat.pow_two,Nat.pow_two] at h₂
    obtain ⟨t,ht,h₃,h₄⟩ := BW.Tab.ht_ok (h h₁ h₂)
    exact ⟨_,List.mem_map_of_mem ht,h₃,h₄⟩

theorem fast_rows (L : List (List BW.Tab.M)) (hh : BW.Tab.go (rowF b w) hi L lo = true) : Rows b w lo hi :=
  fun i h₁ h₂ => BW.Tab.go_ok (P := fun i => ∃ xs, Tested b w i xs) (rowF_ok b w) L lo hh i h₁ h₂

theorem accept {next : Bool} (hp : p.σ=5)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hj : 66 ≤ j) (hk : k < 27) (hlv : levy i ≤ k) (ht : Rows b w 134 224)
    (hn : Necessary p next s i j k m L β ξ e y v) : Bound i j k := by
  by_contra hx
  obtain ⟨hu,hj',hh⟩ := small hj hk hn hx
  have hi : 134 ≤ i := by
    by_contra! h
    have edge : ∀ x : Fin 134, 27 ≤ levy x.val := by decide +kernel
    have hh' : 27 ≤ levy i := edge ⟨i,h⟩
    omega
  obtain ⟨xs,hr,ht'⟩ := ht i hi hu
  have ht'' := ht' ⟨j-66,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hl,hq⟩ := ht'' (by omega) (paid hn.gate hh)
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (Precise.mass hp hw hm hmass).trans (north hp (Nat.zero_le s) hl hm')
  exact fine hb hM hz le_rfl (hq.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ he))) hh (fromCell hn)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
end
end

/- V14NewAtlasClearanceGrid5 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
set_option maxHeartbeats 920000000
set_option maxRecDepth 48000
set_option Elab.async false

private theorem p94_332_block5_134 : Rows 5 76 134 138 :=
  fast_rows [[(66,0,36)],[(66,0,38)],[(66,0,40)],[(66,0,42)],[(66,0,44)]] (by decide +kernel)

private theorem p94_332_block5_139 : Rows 5 76 139 143 :=
  fast_rows [[(66,0,46)],[(66,0,48)],[(66,0,50)],[(66,0,52)],[(66,0,54)]] (by decide +kernel)

private theorem p94_332_block5_144 : Rows 5 76 144 148 :=
  fast_rows [[(66,0,56)],[(66,0,58)],[(66,0,60)],[(66,0,62)],[(66,0,64)]] (by decide +kernel)

private theorem p94_332_block5_149 : Rows 5 76 149 153 :=
  fast_rows [[(66,0,66)],[(66,0,68)],[(66,0,70)],[(66,0,72)],[(66,0,74)]] (by decide +kernel)

private theorem p94_332_block5_154 : Rows 5 76 154 158 :=
  fast_rows [[(66,0,76)],[(66,0,78)],[(66,0,80)],[(66,0,82)],[(66,0,84)]] (by decide +kernel)

private theorem p94_332_block5_159 : Rows 5 76 159 163 :=
  fast_rows [[(66,0,86),(120,0,87)],[(66,0,88),(116,0,89)],[(66,0,90),(111,0,91)],[(66,0,92),(106,0,93)],[(66,0,94),(101,0,95)]] (by decide +kernel)

private theorem p94_332_block5_164 : Rows 5 76 164 168 :=
  fast_rows [[(90,0,97),(66,0,96)],[(90,0,99),(66,0,98)],[(83,0,101),(66,0,100)],[(83,0,103),(66,0,102)],[(83,0,106),(66,0,105)]] (by decide +kernel)

private theorem p94_332_block5_169 : Rows 5 76 169 173 :=
  fast_rows [[(83,0,109),(66,0,108)],[(83,0,112),(66,0,111)],[(83,0,115),(66,0,114)],[(83,0,118),(66,0,117)],[(83,0,121),(66,0,120)]] (by decide +kernel)

private theorem p94_332_block5_174 : Rows 5 76 174 178 :=
  fast_rows [[(83,0,124),(66,0,123),(125,0,125)],[(83,0,127),(66,0,126),(118,0,128)],[(83,0,130),(111,0,131),(66,0,129)],[(98,0,134),(66,0,132),(89,0,133)],[(90,0,138),(66,0,136),(125,0,139),(88,0,137)]] (by decide +kernel)

private theorem p94_332_block5_179 : Rows 5 76 179 183 :=
  fast_rows [[(90,0,142),(66,0,140),(117,0,143),(88,0,141)],[(105,0,147),(66,0,144),(90,0,146),(88,0,145)],[(98,0,152),(66,0,149),(90,0,151),(88,0,150),(128,0,153)],[(98,0,156),(67,0,154),(121,0,157),(89,0,155)],[(68,0,158),(112,0,161),(88,0,159),(103,0,160)]] (by decide +kernel)

private theorem p94_332_block5_184 : Rows 5 76 184 188 :=
  fast_rows [[(105,0,165),(83,0,164),(68,0,163)],[(90,0,168),(69,0,167),(113,0,169)],[(90,0,172),(69,0,171),(118,0,173)],[(90,0,176),(70,0,175),(123,0,177)],[(90,0,180),(71,0,179),(125,0,181)]] (by decide +kernel)

private theorem p94_332_block5_189 : Rows 5 76 189 193 :=
  fast_rows [[(90,0,183),(71,0,182),(116,0,184),(129,0,185)],[(105,0,189),(72,0,187),(91,0,188),(130,0,190)],[(98,0,194),(73,0,192),(126,0,195),(90,0,193)],[(73,0,197),(112,0,200),(103,0,199),(91,0,198),(132,0,201)],[(108,0,205),(74,0,203),(91,0,204),(133,0,206)]] (by decide +kernel)

private theorem p94_332_block5_194 : Rows 5 76 194 198 :=
  fast_rows [[(74,0,208),(113,0,210),(91,0,209),(134,0,211)],[(75,0,213),(118,0,215),(91,0,214)],[(76,0,218),(123,0,219)],[(76,0,222),(128,0,224),(92,0,223)],[(77,0,227),(129,0,229)]] (by decide +kernel)

private theorem p94_332_block5_199 : Rows 5 76 199 203 :=
  fast_rows [[(78,0,232),(130,0,234)],[(78,0,237)],[(79,0,242)],[(79,0,247)],[(80,0,252)]] (by decide +kernel)

private theorem p94_332_block5_204 : Rows 5 76 204 208 :=
  fast_rows [[(81,0,257)],[(81,0,262)],[(82,0,267)],[(82,0,272)],[(83,0,277)]] (by decide +kernel)

private theorem p94_332_block5_209 : Rows 5 76 209 213 :=
  fast_rows [[(84,0,282)],[(84,0,287)],[(85,0,291)],[(85,0,296)],[(86,0,300)]] (by decide +kernel)

private theorem p94_332_block5_214 : Rows 5 76 214 218 :=
  fast_rows [[(87,0,304)],[(87,0,308)],[(88,0,312)],[(88,0,317)],[(89,0,322)]] (by decide +kernel)

private theorem p94_332_block5_219 : Rows 5 76 219 223 :=
  fast_rows [[(90,0,327)],[(90,0,332)],[(91,0,336)],[(91,0,341)],[(92,0,345)]] (by decide +kernel)

private def p94_332_block5_224_marks (_i : ℕ) : List Mark :=
  [⟨92,20,3503058358741⟩]
private theorem p94_332_block5_224 : Rows 5 76 224 224 :=
  table_rows p94_332_block5_224_marks (by decide +kernel)
theorem cover5 : Rows 5 76 134 224 :=
  (add_rows p94_332_block5_134 (add_rows p94_332_block5_139 (add_rows p94_332_block5_144 (add_rows p94_332_block5_149 (add_rows p94_332_block5_154 (add_rows p94_332_block5_159 (add_rows p94_332_block5_164 (add_rows p94_332_block5_169 (add_rows p94_332_block5_174 (add_rows p94_332_block5_179 (add_rows p94_332_block5_184 (add_rows p94_332_block5_189 (add_rows p94_332_block5_194 (add_rows p94_332_block5_199 (add_rows p94_332_block5_204 (add_rows p94_332_block5_209 (add_rows p94_332_block5_214 (add_rows p94_332_block5_219 p94_332_block5_224))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
end

/- V14NewAtlasClearanceGrid7 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
set_option maxHeartbeats 920000000
set_option maxRecDepth 48000
set_option Elab.async false

private theorem p94_333_block7_134 : Rows 7 108 134 138 :=
  fast_rows [[(66,0,40)],[(66,0,42)],[(66,0,44)],[(66,0,46)],[(66,0,48)]] (by decide +kernel)

private theorem p94_333_block7_139 : Rows 7 108 139 143 :=
  fast_rows [[(66,0,50)],[(66,0,52)],[(66,0,54)],[(66,0,56)],[(66,0,58)]] (by decide +kernel)

private theorem p94_333_block7_144 : Rows 7 108 144 148 :=
  fast_rows [[(66,0,60)],[(66,0,62)],[(66,0,64)],[(66,0,66)],[(66,0,68)]] (by decide +kernel)

private theorem p94_333_block7_149 : Rows 7 108 149 153 :=
  fast_rows [[(66,0,70)],[(66,0,72)],[(66,0,74)],[(66,0,76)],[(66,0,78)]] (by decide +kernel)

private theorem p94_333_block7_154 : Rows 7 108 154 158 :=
  fast_rows [[(66,0,80),(121,0,81)],[(66,0,82),(117,0,83)],[(66,0,84),(114,0,85)],[(66,0,86),(110,0,87)],[(66,0,88),(106,0,89)]] (by decide +kernel)

private theorem p94_333_block7_159 : Rows 7 108 159 163 :=
  fast_rows [[(82,0,91),(66,0,90)],[(82,0,93),(66,0,92)],[(75,0,95),(66,0,94)],[(67,0,97),(66,0,96)],[(67,0,99),(66,0,98)]] (by decide +kernel)

private theorem p94_333_block7_164 : Rows 7 108 164 168 :=
  fast_rows [[(66,0,101)],[(66,0,103)],[(66,0,106)],[(66,0,109)],[(66,0,112)]] (by decide +kernel)

private theorem p94_333_block7_169 : Rows 7 108 169 173 :=
  fast_rows [[(66,0,115)],[(66,0,118)],[(66,0,121),(121,0,122)],[(66,0,124),(115,0,125)],[(66,0,127),(108,0,128)]] (by decide +kernel)

private theorem p94_333_block7_174 : Rows 7 108 174 178 :=
  fast_rows [[(82,0,131),(66,0,129)],[(75,0,134),(66,0,132)],[(67,0,138),(115,0,139),(66,0,136)],[(67,0,142),(107,0,143),(66,0,140)],[(82,0,147),(66,0,144)]] (by decide +kernel)

private theorem p94_333_block7_179 : Rows 7 108 179 183 :=
  fast_rows [[(75,0,152),(118,0,153),(66,0,149)],[(75,0,156),(111,0,157),(66,0,154)],[(89,0,161),(66,0,159)],[(82,0,165),(67,0,163),(121,0,166)],[(89,0,169),(68,0,168)]] (by decide +kernel)

private theorem p94_333_block7_184 : Rows 7 108 184 188 :=
  fast_rows [[(68,0,172),(108,0,173),(129,0,174)],[(69,0,176),(113,0,177)],[(69,0,180),(115,0,181)],[(70,0,183),(106,0,185)],[(82,0,189),(71,0,187),(128,0,190)]] (by decide +kernel)

private theorem p94_333_block7_189 : Rows 7 108 189 193 :=
  fast_rows [[(75,0,194),(116,0,195),(71,0,192)],[(89,0,200),(72,0,197),(130,0,201)],[(82,0,205),(73,0,203),(124,0,206)],[(89,0,210),(73,0,208),(132,0,212)],[(89,0,215),(74,0,213),(133,0,216)]] (by decide +kernel)

private theorem p94_333_block7_194 : Rows 7 108 194 198 :=
  fast_rows [[(74,0,218),(91,0,219),(122,0,220),(134,0,221)],[(75,0,223),(118,0,224)],[(76,0,227),(123,0,229),(91,0,228)],[(76,0,232),(91,0,233),(128,0,234)],[(77,0,237),(129,0,239),(92,0,238)]] (by decide +kernel)

private theorem p94_333_block7_199 : Rows 7 108 199 203 :=
  fast_rows [[(78,0,242),(92,0,243),(130,0,244)],[(78,0,247),(92,0,248)],[(79,0,252)],[(79,0,257),(92,0,258)],[(80,0,262)]] (by decide +kernel)

private theorem p94_333_block7_204 : Rows 7 108 204 208 :=
  fast_rows [[(81,0,267),(92,0,268)],[(81,0,272)],[(82,0,277)],[(82,0,282)],[(83,0,287)]] (by decide +kernel)

private theorem p94_333_block7_209 : Rows 7 108 209 213 :=
  fast_rows [[(84,0,291)],[(84,0,296)],[(85,0,300)],[(85,0,304)],[(86,0,308)]] (by decide +kernel)

private theorem p94_333_block7_214 : Rows 7 108 214 218 :=
  fast_rows [[(87,0,312)],[(87,0,317)],[(88,0,322)],[(88,0,327)],[(89,0,332)]] (by decide +kernel)

private theorem p94_333_block7_219 : Rows 7 108 219 223 :=
  fast_rows [[(90,0,336)],[(90,0,341)],[(91,0,345)],[(91,0,349)],[(92,0,351)]] (by decide +kernel)

private def p94_333_block7_224_marks (_i : ℕ) : List Mark :=
  [⟨92,23,3939275045108⟩]
private theorem p94_333_block7_224 : Rows 7 108 224 224 :=
  table_rows p94_333_block7_224_marks (by decide +kernel)
theorem cover7 : Rows 7 108 134 224 :=
  (add_rows p94_333_block7_134 (add_rows p94_333_block7_139 (add_rows p94_333_block7_144 (add_rows p94_333_block7_149 (add_rows p94_333_block7_154 (add_rows p94_333_block7_159 (add_rows p94_333_block7_164 (add_rows p94_333_block7_169 (add_rows p94_333_block7_174 (add_rows p94_333_block7_179 (add_rows p94_333_block7_184 (add_rows p94_333_block7_189 (add_rows p94_333_block7_194 (add_rows p94_333_block7_199 (add_rows p94_333_block7_204 (add_rows p94_333_block7_209 (add_rows p94_333_block7_214 (add_rows p94_333_block7_219 p94_333_block7_224))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
end

/- V14NewAtlasClearanceGrid10 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
set_option maxHeartbeats 920000000
set_option maxRecDepth 48000
set_option Elab.async false

private theorem p94_334_block10_134 : Rows 10 146 134 138 :=
  fast_rows [[(66,0,46)],[(66,0,48)],[(66,0,50)],[(66,0,52)],[(66,0,54)]] (by decide +kernel)

private theorem p94_334_block10_139 : Rows 10 146 139 143 :=
  fast_rows [[(66,0,56)],[(66,0,58)],[(66,0,60)],[(66,0,62)],[(66,0,64)]] (by decide +kernel)

private theorem p94_334_block10_144 : Rows 10 146 144 148 :=
  fast_rows [[(66,0,66)],[(66,0,68)],[(66,0,70)],[(66,0,72),(119,0,73)],[(66,0,74),(115,0,75)]] (by decide +kernel)

private theorem p94_334_block10_149 : Rows 10 146 149 153 :=
  fast_rows [[(66,0,76),(113,0,77)],[(66,0,78),(109,0,79)],[(66,0,80),(106,0,81)],[(66,0,82),(102,0,83)],[(86,0,85),(66,0,84)]] (by decide +kernel)

private theorem p94_334_block10_154 : Rows 10 146 154 158 :=
  fast_rows [[(71,0,87),(66,0,86)],[(66,0,89)],[(66,0,91)],[(66,0,93)],[(66,0,95)]] (by decide +kernel)

private theorem p94_334_block10_159 : Rows 10 146 159 163 :=
  fast_rows [[(66,0,97)],[(66,0,99)],[(66,0,101)],[(66,0,103)],[(66,0,106)]] (by decide +kernel)

private theorem p94_334_block10_164 : Rows 10 146 164 168 :=
  fast_rows [[(66,0,109)],[(66,0,112),(124,0,113)],[(66,0,115),(119,0,116)],[(66,0,118),(113,0,119)],[(66,0,121),(106,0,122)]] (by decide +kernel)

private theorem p94_334_block10_169 : Rows 10 146 169 173 :=
  fast_rows [[(79,0,125),(66,0,123)],[(66,0,128)],[(66,0,131)],[(66,0,134)],[(79,0,139),(66,0,136)]] (by decide +kernel)

private theorem p94_334_block10_174 : Rows 10 146 174 178 :=
  fast_rows [[(66,0,143)],[(66,0,147)],[(79,0,153),(66,0,149)],[(71,0,157),(66,0,154)],[(66,0,161)]] (by decide +kernel)

private theorem p94_334_block10_179 : Rows 10 146 179 183 :=
  fast_rows [[(66,0,165),(106,0,166)],[(66,0,169),(122,0,170)],[(66,0,173),(114,0,174)],[(71,0,177),(67,0,175),(130,0,178)],[(79,0,181),(68,0,179)]] (by decide +kernel)

private theorem p94_334_block10_184 : Rows 10 146 184 188 :=
  fast_rows [[(79,0,185),(68,0,182)],[(79,0,190),(69,0,187),(128,0,191)],[(79,0,195),(119,0,196),(69,0,192)],[(70,0,200),(123,0,201)],[(86,0,206),(71,0,203),(128,0,207)]] (by decide +kernel)

private theorem p94_334_block10_189 : Rows 10 146 189 193 :=
  fast_rows [[(71,0,210),(126,0,212)],[(72,0,215),(116,0,216),(130,0,217)],[(98,0,220),(73,0,219),(131,0,221)],[(79,0,224),(73,0,222),(132,0,226)],[(79,0,229),(74,0,227),(133,0,231)]] (by decide +kernel)

private theorem p94_334_block10_194 : Rows 10 146 194 198 :=
  fast_rows [[(79,0,234),(74,0,232),(127,0,235),(134,0,236)],[(75,0,238),(118,0,239)],[(76,0,243),(123,0,244)],[(76,0,248),(128,0,249)],[(77,0,252),(90,0,253),(129,0,254)]] (by decide +kernel)

private theorem p94_334_block10_199 : Rows 10 146 199 203 :=
  fast_rows [[(78,0,258),(130,0,259)],[(78,0,262),(90,0,263)],[(79,0,268)],[(79,0,272),(91,0,273)],[(80,0,277),(92,0,278)]] (by decide +kernel)

private theorem p94_334_block10_204 : Rows 10 146 204 208 :=
  fast_rows [[(81,0,282),(92,0,283)],[(81,0,287)],[(82,0,291),(92,0,292)],[(82,0,296)],[(83,0,300)]] (by decide +kernel)

private theorem p94_334_block10_209 : Rows 10 146 209 213 :=
  fast_rows [[(84,0,304)],[(84,0,308)],[(85,0,312)],[(85,0,317)],[(86,0,322)]] (by decide +kernel)

private theorem p94_334_block10_214 : Rows 10 146 214 218 :=
  fast_rows [[(87,0,327)],[(87,0,332)],[(88,0,336)],[(88,0,341)],[(89,0,345)]] (by decide +kernel)

private theorem p94_334_block10_219 : Rows 10 146 219 223 :=
  fast_rows [[(90,0,349)],[(90,0,351)],[(91,0,354)],[(91,0,357)],[(92,0,359)]] (by decide +kernel)

private def p94_334_block10_224_marks (_i : ℕ) : List Mark :=
  [⟨92,26,4172540731124⟩]
private theorem p94_334_block10_224 : Rows 10 146 224 224 :=
  table_rows p94_334_block10_224_marks (by decide +kernel)
theorem cover10 : Rows 10 146 134 224 :=
  (add_rows p94_334_block10_134 (add_rows p94_334_block10_139 (add_rows p94_334_block10_144 (add_rows p94_334_block10_149 (add_rows p94_334_block10_154 (add_rows p94_334_block10_159 (add_rows p94_334_block10_164 (add_rows p94_334_block10_169 (add_rows p94_334_block10_174 (add_rows p94_334_block10_179 (add_rows p94_334_block10_184 (add_rows p94_334_block10_189 (add_rows p94_334_block10_194 (add_rows p94_334_block10_199 (add_rows p94_334_block10_204 (add_rows p94_334_block10_209 (add_rows p94_334_block10_214 (add_rows p94_334_block10_219 p94_334_block10_224))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
end

/- V14NewAtlasClearanceResult -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Clearance
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ}
variable {r a q u m L β ξ c y v : ℝ}

theorem clearance_position {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hj : 66 ≤ j) (hk : k < 27) (hlv : levy i ≤ k)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    Bound i j k ∧ i < j+225 := by
  have hh := Calc.Ray.length_limit hp hr hn
  have hu : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
  refine ⟨?_,by omega⟩
  by_cases h : 40 ≤ s
  · obtain ⟨hl,_,hj',hg,_⟩ := outer_position hp hr h hj hk hn
    unfold Bound
    omega
  cases hr with
  | short _ =>
    exact Clearance.accept hp (by norm_num) (by norm_num) (by norm_num) hj hk hlv cover5 hn
  | medium _ =>
    exact Clearance.accept hp (by norm_num) (by norm_num) (by norm_num) hj hk hlv cover7 hn
  | long _ =>
    exact Clearance.accept hp (by norm_num) (by norm_num) (by norm_num) hj hk hlv cover10 hn
  | middle _ _ => omega
  | late _ => omega

def Fringe (i j k : ℕ) :=
  (j+61 ≤ i ∧ i < j+76 ∧ (k < 22 → j+70 ≤ i)) ∨
  (22 ≤ k ∧ 93 ≤ j ∧ j ≤ 112 ∧ j+76 ≤ i ∧ i ≤ 188 ∧
     50*i ≤ 8400+9*(j+1))

theorem clearance_fringe {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hj : 66 ≤ j) (hk : k < 27) (hlv : levy i ≤ k)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    ¬ TestOne i j k ↔ Fringe i j k := by
  obtain ⟨⟨hj',hl,hg,hL⟩,hu⟩ := clearance_position hp hr hj hk hlv hn
  rw [←first_exact]
  unfold firstOK Fringe
  unfold spanGap at hg hL
  split_ifs <;> omega

theorem clearance_cell (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.27) :
    ∃ s i j k : ℕ, k < 27 ∧ Bound i j k ∧ i < j+225 ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      (¬ TestOne i j k ↔ Fringe i j k) ∧
      ∃ m L β ξ c y v : ℝ, RowCode s m L β ξ c ∧
        Necessary p false s i j k m L β ξ c y v := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  have hlv := levy_required ht hi.risk hq hc hh
  obtain ⟨hb',hu'⟩ := clearance_position hp hr hj' hk' hlv hn
  exact ⟨s,i,j,k,hk',hb',hu',hh,clearance_fringe hp hr hj' hk' hlv hn,_,_,_,_,_,_,_,hr,hn⟩

theorem clearance (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.27) :
    2.325 ≤ q ∧ 12.459 < a+q ∧ u-(a+q) ∈ Ico (1.525:ℝ) 5.625 ∧
      4.065 ≤ u-leftSignal T (a+q) ∧
      (R (p.fit T) u < 0.22 → 1.75 ≤ u-(a+q) ∧ 4.29 ≤ u-leftSignal T (a+q)) := by
  obtain ⟨_,i,j,k,_,⟨hj,hl,hg,hL⟩,hv',hh,_⟩ := clearance_cell ht hp hk hi ha ho hq hu hc hv
  have h₁ := (ho.slab q ⟨by linarith only [hq],le_rfl⟩).2.2.2.1
  rw [sideValue,if_pos rfl] at h₁
  have hy := hh.qCell.1
  have hx := hh.dCell
  unfold floorD node at hx
  unfold node at hy
  have hr' : (j:ℝ)+61 ≤ i := by exact_mod_cast hl
  have hj' : (93:ℝ) ≤ j := by exact_mod_cast hj
  have he : (813:ℝ)+j ≤ 5*i := by
    exact_mod_cast (show 813+j ≤ 5*i by unfold spanGap at hg;omega)
  have hi' : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
  refine ⟨by linarith only [hj',hy],by linarith only [hj',hy,hi.first],
    ⟨by linarith only [hr',hx.1],by linarith only [hi',hx.2]⟩,by linarith only [he,h₁,hx.1,hy],?_⟩
  intro hv₂
  have hk' : k < 22 := by
    have hw := hh.vCell.1
    unfold floorV at hw
    exact_mod_cast (show (k:ℝ) < 22 by linarith only [hw,hv₂])
  obtain ⟨hd,hw⟩ := hL hk'
  have hd' : (j:ℝ)+70 ≤ i := by exact_mod_cast hd
  have hw' : (858:ℝ)+j ≤ 5*i := by
    exact_mod_cast (show 858+j ≤ 5*i by unfold spanGap at hw;omega)
  exact ⟨by linarith only [hd',hx.1],by linarith only [hw',h₁,hx.1,hy]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasCorner -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b w lo hi : ℕ} {m L β ξ e y v : ℝ}

structure Mark where
  l : ℕ
  z : ℕ
  f : ℕ

def Valid (b w i : ℕ) (t : Mark) : Prop :=
  w < origin 0 ∧ 0 < t.z ∧
    Certified (25*(origin 0-w)) (25*(origin 0+t.l)) t.z ∧
    t.f ≤ score t.z (i+b)

def Meets (i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ Entry30.ask i j ≤ narrowSpan i j ^ 2 * t.f / (40000*unit)

def Tested (b w i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid b w i t) ∧
  ∀ u : Fin 20, let j := 93 + u.val
                j+76 ≤ i → 50*i ≤ 8400+9*(j+1) →
                ∃ t ∈ xs, Meets i j t

instance (b w i : ℕ) (t : Mark) : Decidable (Valid b w i t) := by unfold Valid;infer_instance
instance (i j : ℕ) (t : Mark) : Decidable (Meets i j t) := by unfold Meets;infer_instance
instance (b w i : ℕ) (xs : List Mark) : Decidable (Tested b w i xs) := by
  unfold Tested
  infer_instance

def Rows (b w lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested b w i xs

theorem add_rows {x : ℕ} (hl : Rows b w lo x) (hr : Rows b w (x+1) hi) :
    Rows b w lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested b w (lo+u.val) (f (lo+u.val))) :
    Rows b w lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

theorem score_dsum (z l : ℕ) (h : 58 ≤ l) : score z l = BW.Low.dsum z l := by
  unfold score count BW.Low.dsum
  refine BW.Fee.block_congr (fun u => ?_) _
  have e : share z (l-10) (80+u) = BW.Low.shr (fun v => z*v/1000) (ar (BW.Low.ag (5*(l+2)) (80+u))) := by
    unfold share odds BW.Low.shr; rw [BW.Low.tilt_ag h]
  unfold piece ratio
  rw [e]

/-- the fast test of a row -/
def rowF (b w i : Nat) (ms : List BW.Tab.M) : Bool := BW.both (BW.both (Nat.ble (Nat.succ w) 400) (Nat.ble 58 (Nat.add i b)))
  (BW.Tab.cv (fun L z n => BW.Tab.lvD w L z n) BW.Tab.dT 114 (Nat.add i b) (fun fs => BW.all (fun u => BW.force (raw% 93+u) fun j => BW.Tab.imp (Nat.ble (raw% j+76) i) (BW.Tab.imp (Nat.ble (raw% 50*i) (raw% 8400+9*(j+1))) (BW.Tab.ht' i j (BW.Tab.mn 27 (raw% (9199+(j+1)*(j+1)-(i-j)*(i-j))/400)) fs))) 0 20) ms [])
theorem rowF_ok (b w i : ℕ) (ms : List BW.Tab.M) (hh : rowF b w i ms = true) : ∃ xs, Tested b w i xs := by
  unfold rowF at hh; rw [BW.both_iff,BW.both_iff,BW.ble_iff,BW.ble_iff] at hh
  obtain ⟨hw,h⟩ := hh
  have hl := hw.2; have hw := hw.1
  obtain ⟨Q,hQ,h⟩ := BW.Tab.cv_ok BW.Tab.d_good ms [] (fun _ h => absurd h List.not_mem_nil) h
  refine ⟨Q.map fun t => ⟨t.1,t.2.1,t.2.2.2⟩,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h₁,h₂⟩ := hQ t ht
    obtain ⟨h₁,h₃⟩ := BW.Tab.lvD_ok h₁
    exact ⟨hw,h₁,h₃,(score_dsum _ _ hl).symm ▸ h₂⟩
  · intro u
    have h := (BW.all_iff _ _ _).mp h u.val u.isLt
    rw [Nat.zero_add] at h
    rw [BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,BW.Tab.imp_iff,BW.ble_iff,BW.Tab.mn_eq] at h
    intro j h₁ h₂
    obtain ⟨t,ht,h₃,h₄⟩ := BW.Tab.ht_ok' (h h₁ h₂)
    exact ⟨_,List.mem_map_of_mem ht,h₃,h₄⟩

theorem fast_rows (L : List (List BW.Tab.M)) (hh : BW.Tab.go (rowF b w) hi L lo = true) : Rows b w lo hi :=
  fun i h₁ h₂ => BW.Tab.go_ok (P := fun i => ∃ xs, Tested b w i xs) (rowF_ok b w) L lo hh i h₁ h₂


theorem corner {next : Bool} (hp : p.σ=5)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hj : 93 ≤ j) (hu : j ≤ 112) (hi : j+76 ≤ i) (hl : i ≤ 188)
    (hg : 50*i ≤ 8400+9*(j+1)) (hk : k < 27) (ht : Rows b w 169 188)
    (hn : Necessary p next s i j k m L β ξ e y v) : False := by
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) hl
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hi hg
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (mass hp hw hm hmass).trans (north hp (Nat.zero_le s) hj' hm')
  exact reject hb hM hz (by omega) ((Entry30.upper_index hk hn).trans_le
    (hq.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ he)))) hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
end
end

/- V14NewAtlasChart -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Chart
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b w lo hi : ℕ} {m L β ξ e y v : ℝ}

open Dense
variable {h z K : ℕ}
def precise (z i b h : ℕ) := (spanGap i h)^2 * Dense.score z (i+b) / (400*unit)

theorem precise_le (hj : j ≤ h) (hi : 101 ≤ i) (hr : j ≤ 229) :
    floorV (precise z i b h) ≤ (gapFloor i j)^2 * val (Dense.score z (i+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap i h)^2 * Dense.score z (i+b)) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have h₀ : (spanGap i h:ℝ)/200 ≤ (spanGap i j:ℝ)/200 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold spanGap;omega)) (by norm_num)
  have hn := pow_le_pow_left₀ (by positivity) (h₀.trans (span_lower hi hr)) 2
  unfold floorV precise val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (Dense.score z (i+b)))]

theorem fine (hw : β=(b:ℝ)/40) (hm : Dense.trial z ≤ floorProb p s j m) (hz : 0 < z)
    (hj : j ≤ h) (he : K ≤ precise z i b h) (hk : k < K)
    (hn : Pressure p s i j k m β) : False := by
  have hi := hn.start
  have hg := (precise_le (z:=z) (b:=b) hj hi hn.stop).trans
    (mul_le_mul_of_nonneg_left (Dense.price hi hw hz) (sq_nonneg _))
  have hx := hn.bound _ _ hm (Dense.positive hz) (Dense.usable hi hw)
  have hs : (k:ℝ)+1 ≤ precise z i b h := by exact_mod_cast (show k+1 ≤ precise z i b h by omega)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

def ask (i j : ℕ) :=
  if 130 ≤ j ∧ j+74 ≤ i ∧ 880 ≤ spanGap i j then 20 else
  if 128 ≤ j ∧ j+72 ≤ i ∧ 880 ≤ spanGap i j then 21 else
  if 125 ≤ j ∧ j+70 ≤ i ∧ 860 ≤ spanGap i j then 22 else
  if 123 ≤ j ∧ j+68 ≤ i ∧ 860 ≤ spanGap i j then 23 else
  if 120 ≤ j ∧ j+66 ≤ i ∧ 840 ≤ spanGap i j then 24 else
  if 118 ≤ j ∧ j+63 ≤ i ∧ 840 ≤ spanGap i j then 25 else
  if 116 ≤ j ∧ j+61 ≤ i ∧ 820 ≤ spanGap i j then 26 else
  27

theorem paid (hg : priceGate i j k) (hk : k < ask i j) :
    4*j^2 < 2000*ask i j+5*(i-j+(j-i)+1)^2 := by
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  have ha : (k:ℤ)+1 ≤ ask i j := by omega
  have hu : 4*(j:ℤ)^2 < 2000*(ask i j:ℤ)+5*((↑(i-j+(j-i)+1):ℤ))^2 := by
    split_ifs at hh with h
    · rw [show (↑(i-j+(j-i)+1):ℤ) = (i:ℤ)-j+1 by omega]
      linarith only [hh,ha]
    have hw := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)-i)
      (by omega : (j:ℤ)-i ≤ (↑(i-j+(j-i)+1):ℤ)) 2
    linarith only [hh,ha,hw]
  exact_mod_cast hu

def Meets (i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (b w i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Dense.Valid b w i t) ∧
  ∀ u : Fin 51, let j := 93 + u.val
                j+61 ≤ i → i < j+76 → 812 ≤ spanGap i j →
                (ask i j ≤ 22 → j+70 ≤ i ∧ 857 ≤ spanGap i j) →
                4*j^2 < 2000*ask i j+5*(i-j+(j-i)+1)^2 →
                ∃ t ∈ xs, Meets i j t

instance (i j : ℕ) (t : Mark) : Decidable (Meets i j t) := by unfold Meets;infer_instance
instance (b w i : ℕ) (xs : List Mark) : Decidable (Tested b w i xs) := by
  unfold Tested
  infer_instance

def Rows (b w lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested b w i xs

theorem add_rows {x : ℕ} (hl : Rows b w lo x) (hr : Rows b w (x+1) hi) :
    Rows b w lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested b w (lo+u.val) (f (lo+u.val))) :
    Rows b w lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

def askF (i j : Nat) : Nat := BW.force (raw% 5*i-(j+1)) fun s =>
  BW.pick (BW.both (Nat.ble 130 j) (BW.both (Nat.ble (raw% j+74) i) (Nat.ble 880 s))) 20 (
  BW.pick (BW.both (Nat.ble 128 j) (BW.both (Nat.ble (raw% j+72) i) (Nat.ble 880 s))) 21 (
  BW.pick (BW.both (Nat.ble 125 j) (BW.both (Nat.ble (raw% j+70) i) (Nat.ble 860 s))) 22 (
  BW.pick (BW.both (Nat.ble 123 j) (BW.both (Nat.ble (raw% j+68) i) (Nat.ble 860 s))) 23 (
  BW.pick (BW.both (Nat.ble 120 j) (BW.both (Nat.ble (raw% j+66) i) (Nat.ble 840 s))) 24 (
  BW.pick (BW.both (Nat.ble 118 j) (BW.both (Nat.ble (raw% j+63) i) (Nat.ble 840 s))) 25 (
  BW.pick (BW.both (Nat.ble 116 j) (BW.both (Nat.ble (raw% j+61) i) (Nat.ble 820 s))) 26 27))))))
theorem askF_eq (i j : ℕ) : askF i j = ask i j := by
  unfold askF ask spanGap; rw [BW.Debit.fe]
  simp only [BW.Tab.pick_if,BW.both_iff,BW.ble_iff]
  rfl

/-- the fast test of a row -/
def rowF (b w i : Nat) (ms : List BW.Tab.M) : Bool := BW.both (BW.both (Nat.ble (Nat.succ w) 400) (Nat.ble 58 (Nat.add i b)))
  (BW.Tab.cv (fun L z n => BW.Tab.lvD w L z n) BW.Tab.dT 114 (Nat.add i b) (fun fs => BW.all (fun u => BW.force (raw% 93+u) fun j => BW.Tab.imp (BW.both (Nat.ble (raw% j+61) i) (Nat.ble (Nat.succ i) (raw% j+76))) (BW.force (raw% 5*i-(j+1)) fun s => BW.Tab.imp (Nat.ble 812 s) (BW.force (askF i j) fun d => BW.Tab.imp (BW.Tab.imp (Nat.ble d 22) (BW.both (Nat.ble (raw% j+70) i) (Nat.ble 857 s))) (BW.force (raw% i-j+(j-i)+1) fun e => BW.Tab.imp (Nat.ble (Nat.succ (raw% 4*(j*j))) (raw% 2000*d+5*(e*e))) (BW.Tab.ht i j d fs))))) 0 51) ms [])
theorem rowF_ok (b w i : ℕ) (ms : List BW.Tab.M) (hh : rowF b w i ms = true) : ∃ xs, Tested b w i xs := by
  unfold rowF at hh; rw [BW.both_iff,BW.both_iff,BW.ble_iff,BW.ble_iff] at hh
  obtain ⟨hw,h⟩ := hh
  have hl := hw.2; have hw := hw.1
  obtain ⟨Q,hQ,h⟩ := BW.Tab.cv_ok BW.Tab.d_good ms [] (fun _ h => absurd h List.not_mem_nil) h
  refine ⟨Q.map fun t => ⟨t.1,t.2.1,t.2.2.2⟩,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h₁,h₂⟩ := hQ t ht
    obtain ⟨h₁,h₃⟩ := BW.Tab.lvD_ok h₁
    exact ⟨hw,h₁,h₃,(Dense.score_dsum _ _ hl).symm ▸ h₂⟩
  · intro u
    have h := (BW.all_iff _ _ _).mp h u.val u.isLt
    rw [Nat.zero_add] at h
    rw [BW.Debit.fe,BW.Tab.imp_iff,BW.both_iff,BW.ble_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.imp_iff,BW.Tab.imp_iff,
      BW.both_iff,BW.ble_iff,BW.ble_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.imp_iff,BW.ble_iff,askF_eq] at h
    intro j h₁ h₂ h₃ h₄ h₅
    rw [Nat.pow_two,Nat.pow_two] at h₅
    obtain ⟨t,ht,h₆,h₇⟩ := BW.Tab.ht_ok (h ⟨h₁,h₂⟩ h₃ h₄ h₅)
    exact ⟨_,List.mem_map_of_mem ht,h₆,h₇⟩

theorem fast_rows (L : List (List BW.Tab.M)) (hh : BW.Tab.go (rowF b w) hi L lo = true) : Rows b w lo hi :=
  fun i h₁ h₂ => BW.Tab.go_ok (P := fun i => ∃ xs, Tested b w i xs) (rowF_ok b w) L lo hh i h₁ h₂



theorem minimum {next : Bool} (hp : p.σ=5)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hj : 93 ≤ j) (hu : j ≤ 143) (hi : j+61 ≤ i) (hl : i < j+76)
    (hg : 812 ≤ spanGap i j) (hs : k < 22 → j+70 ≤ i ∧ 857 ≤ spanGap i j)
    (ht : Rows b w 154 218)
    (hn : Necessary p next s i j k m L β ξ e y v) : ask i j ≤ k := by
  by_contra! hx
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) (by omega)
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hi hl hg (fun h => hs (by omega)) (paid hn.gate hx)
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (Dense.mass hp hw hm hmass).trans (north hp (Nat.zero_le s) hj' hm')
  exact fine hb hM hz le_rfl (hq.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ he))) hx (fromCell hn)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Chart
end
end

/- V14NewAtlasChartGrid -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Chart
open Dense
set_option maxHeartbeats 900000000
set_option maxRecDepth 48000
set_option Elab.async false

private theorem p94_338_row5_154 : Rows 5 76 154 184 :=
  fast_rows [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)

private theorem p94_338_row5_185 : Rows 5 76 185 199 :=
  fast_rows [[(110,0,23)],[(111,0,25),(113,0,26)],[(112,0,29)],[(113,0,31),(121,0,32)],[(114,0,34),(125,0,35)],[(115,0,37)],[(116,0,40),(127,0,41)],[(117,0,44),(122,0,45)],[(118,0,48),(125,0,49)],[(119,0,53),(129,0,54)],[(120,0,58),(130,0,59)],[(121,0,63),(131,0,64),(134,0,65)],[(122,0,68),(125,0,69),(132,0,70)],[(125,0,72),(123,0,73),(130,0,74),(133,0,75)],[(125,0,77),(124,0,78),(130,0,79)]] (by decide +kernel)

private theorem p94_338_row5_200 : Rows 5 76 200 218 :=
  fast_rows [[(125,0,83),(131,0,84),(133,0,85)],[(126,0,87),(132,0,88)],[(127,0,91),(130,0,92)],[(128,0,95),(132,0,96)],[(129,0,99)],[(130,0,102)],[(131,0,105)],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)

theorem line5 : Rows 5 76 154 218 :=
  add_rows p94_338_row5_154 (add_rows p94_338_row5_185 p94_338_row5_200)

private theorem p94_338_row7_154 : Rows 7 108 154 184 :=
  fast_rows [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)

private theorem p94_338_row7_185 : Rows 7 108 185 199 :=
  fast_rows [[(110,0,29)],[(111,0,32)],[(112,0,34),(113,0,35)],[(116,0,37),(113,0,38)],[(116,0,40),(114,0,41)],[(116,0,45),(115,0,46)],[(116,0,49)],[(117,0,54)],[(120,0,58),(118,0,59),(130,0,60)],[(120,0,63),(119,0,64),(130,0,65)],[(120,0,69),(126,0,70),(133,0,71)],[(121,0,74),(131,0,76)],[(122,0,79),(125,0,80)],[(125,0,83),(123,0,84),(130,0,86)],[(124,0,88),(130,0,89)]] (by decide +kernel)

private theorem p94_338_row7_200 : Rows 7 108 200 218 :=
  fast_rows [[(125,0,92),(129,0,93)],[(126,0,97)],[(127,0,100)],[(128,0,103)],[(129,0,106)],[(130,0,108)],[(131,0,109)],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)

theorem line7 : Rows 7 108 154 218 :=
  add_rows p94_338_row7_154 (add_rows p94_338_row7_185 p94_338_row7_200)

private theorem p94_338_row10_154 : Rows 10 146 154 184 :=
  fast_rows [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)

private theorem p94_338_row10_185 : Rows 10 146 185 199 :=
  fast_rows [[(110,0,38)],[(111,0,41)],[(112,0,46)],[(113,0,50)],[(116,0,54),(114,0,55)],[(115,0,60)],[(116,0,65),(119,0,66)],[(117,0,71)],[(120,0,75),(118,0,76)],[(119,0,80),(131,0,81)],[(120,0,86)],[(121,0,89),(134,0,90)],[(122,0,93),(132,0,94)],[(123,0,97),(130,0,98)],[(124,0,100),(132,0,101)]] (by decide +kernel)

private theorem p94_338_row10_200 : Rows 10 146 200 218 :=
  fast_rows [[(125,0,103),(131,0,104)],[(126,0,106),(132,0,107)],[(127,0,108)],[(128,0,109),(132,0,110)],[(129,0,111)],[(130,0,112)],[(131,0,113)],[],[],[],[],[],[],[],[],[],[],[],[]] (by decide +kernel)

theorem line10 : Rows 10 146 154 218 :=
  add_rows p94_338_row10_154 (add_rows p94_338_row10_185 p94_338_row10_200)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Chart
end

/- V14NewAtlasCornerGrid -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
set_option maxHeartbeats 900000000
set_option maxRecDepth 48000
set_option Elab.async false

theorem rows5 : Rows 5 76 169 188 :=
  fast_rows [[(93,0,0)],[(93,0,1)],[(93,0,2)],[(93,0,3)],[(93,0,4)],[(93,0,5)],[(93,0,6)],[(93,0,7)],[(93,0,8)],[(93,0,9)],[(93,0,10)],[(93,0,11)],[(93,0,12)],[(93,0,14)],[(93,0,16),(107,0,17)],[(93,0,18),(98,0,19)],[(94,0,21),(97,0,22),(105,0,23)],[(99,0,24),(104,0,25)],[(105,0,28)],[(111,0,31)]] (by decide +kernel)

theorem rows7 : Rows 7 108 169 188 :=
  fast_rows [[(93,0,2)],[(93,0,3)],[(93,0,4)],[(93,0,5)],[(93,0,6)],[(93,0,7)],[(93,0,8)],[(93,0,9)],[(93,0,10)],[(93,0,11)],[(93,0,12)],[(93,0,14)],[(93,0,16),(96,0,17)],[(93,0,18),(95,0,19)],[(93,0,21),(96,0,23)],[(93,0,24),(96,0,25)],[(94,0,27),(97,0,28),(109,0,29)],[(99,0,31)],[(105,0,34)],[(111,0,37)]] (by decide +kernel)

theorem rows10 : Rows 10 146 169 188 :=
  fast_rows [[(93,0,5)],[(93,0,6)],[(93,0,7)],[(93,0,8)],[(93,0,9)],[(93,0,10)],[(93,0,11)],[(93,0,12),(98,0,13)],[(93,0,15)],[(93,0,17)],[(93,0,19),(94,0,20)],[(93,0,22),(94,0,23)],[(93,0,24),(94,0,25),(98,0,26)],[(93,0,27),(94,0,28),(95,0,29)],[(93,0,30),(95,0,31),(107,0,32)],[(93,0,33),(94,0,34)],[(94,0,36),(95,0,37),(103,0,38)],[(99,0,41)],[(105,0,45),(110,0,46)],[(111,0,49),(112,0,50)]] (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
end

/- V14NewRapidHighNext87 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_340_line87_194 : Range (Check 87 5450) 194 200 := BW.Ray.check (by decide +kernel)
private theorem p94_340_line87_200 : Range (Check 87 5450) 200 204 := BW.Ray.check (by decide +kernel)
private theorem p94_340_pass87 : Beyond 87 := beyond (b:=204) (by decide) (appendRange p94_340_line87_194 p94_340_line87_200)

private theorem p94_340_line88_194 : Range (Check 88 5450) 194 200 := BW.Ray.check (by decide +kernel)
private theorem p94_340_line88_200 : Range (Check 88 5450) 200 204 := BW.Ray.check (by decide +kernel)
private theorem p94_340_pass88 : Beyond 88 := beyond (b:=204) (by decide) (appendRange p94_340_line88_194 p94_340_line88_200)

private theorem p94_340_line89_194 : Range (Check 89 5450) 194 200 := BW.Ray.check (by decide +kernel)
private theorem p94_340_line89_200 : Range (Check 89 5450) 200 205 := BW.Ray.check (by decide +kernel)
private theorem p94_340_pass89 : Beyond 89 := beyond (b:=205) (by decide) (appendRange p94_340_line89_194 p94_340_line89_200)

private theorem p94_340_line90_194 : Range (Check 90 5450) 194 200 := BW.Ray.check (by decide +kernel)
private theorem p94_340_line90_200 : Range (Check 90 5450) 200 205 := BW.Ray.check (by decide +kernel)
private theorem p94_340_pass90 : Beyond 90 := beyond (b:=205) (by decide) (appendRange p94_340_line90_194 p94_340_line90_200)

private theorem p94_340_line91_194 : Range (Check 91 5450) 194 200 := BW.Ray.check (by decide +kernel)
private theorem p94_340_line91_200 : Range (Check 91 5450) 200 206 := BW.Ray.check (by decide +kernel)
private theorem p94_340_pass91 : Beyond 91 := beyond (b:=206) (by decide) (appendRange p94_340_line91_194 p94_340_line91_200)

private theorem p94_340_line92_194 : Range (Check 92 5450) 194 200 := BW.Ray.check (by decide +kernel)
private theorem p94_340_line92_200 : Range (Check 92 5450) 200 206 := BW.Ray.check (by decide +kernel)
private theorem p94_340_pass92 : Beyond 92 := beyond (b:=206) (by decide) (appendRange p94_340_line92_194 p94_340_line92_200)

theorem adjacent : Range Beyond 87 93 := by
  intro s hs hu
  by_cases h87 : s=87
  · subst s; exact p94_340_pass87
  by_cases h88 : s=88
  · subst s; exact p94_340_pass88
  by_cases h89 : s=89
  · subst s; exact p94_340_pass89
  by_cases h90 : s=90
  · subst s; exact p94_340_pass90
  by_cases h91 : s=91
  · subst s; exact p94_340_pass91
  have h : s=92 := by omega
  subst s; exact p94_340_pass92

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end
