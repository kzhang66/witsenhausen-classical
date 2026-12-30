/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BP_V14CP94Depot007_M
public import WitsBenchmark.V14CP94Depot006
public import WitsBenchmark.V14CP94Depot005
@[expose] public section

/- V14NewRapidSettle -/
section

/-! Eliminate both free real costs from the condition on a surviving
grid cell. Each trial fee gives an upper bound for the same row cost.
Taking the infimum preserves every lower bound in the savings test. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Settle
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 15000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k n : ℕ} {next : Bool}
variable {m L β ξ c M N y w : ℝ}

def eligible (p : Parameters) (s i j : ℕ) (m β M N : ℝ) (n : ℕ) : Prop :=
  M ≤ floorProb p s j m ∧ 0 < M ∧ 1.275-baseP i β ≤ edge (80+n) ∧ 0 < N

def fee (i j k : ℕ) (β M N : ℝ) (n : ℕ) :=
  gapFloor i j^2*feeRows M β N i n-N*(floorV k+0.01)

def meets (p : Parameters) (next : Bool) (s i j k : ℕ) (x : ℝ) : Prop :=
  charge p s i j k ≤ x ∧
  SavingLimit p next (centerLo s+node j) (centerHi s+(node j+0.025))
    (floorD i j) (floorD i j+0.025) (gapFloor i j) (floorV k) (floorV k+0.01) x

structure Checks (p : Parameters) (next : Bool) (s i j k : ℕ) (m L β ξ c : ℝ) : Prop where
  indices : s < 124 ∧ 101 ≤ i ∧ i ≤ 489 ∧ 48 ≤ j ∧ j ≤ 229 ∧ k < 160
  gate : priceGate i j k
  cuts : PrefixOK p s j L ξ c
  early : s < 60 → node j < 5.45
  upper : floorV k+minEffort i j < capRisk s j+0.04*(node j+0.025)^2
  binary : ∀ τ > 0, binaryFloor (capRisk s j) τ i < floorV k+0.01
  total : meets p next s i j k (budget p s j L ξ c)
  rows : ∀ (M N : ℝ) (n : ℕ), eligible p s i j m β M N n →
    gapFloor i j^2*debitRows M β i n < floorV k+0.01 ∧
    meets p next s i j k (budget p s j L ξ c - fee i j k β M N n)

theorem increase (h : meets p next s i j k y) (hw : y ≤ w) :
    meets p next s i j k w := by
  refine ⟨h.1.trans hw,?_⟩
  intro hd hD hV B hB
  have he := h.2 hd hD hV B hB
  exact ⟨he.1.trans hw,he.2⟩

theorem infimum {S : Set ℝ} (hs : S.Nonempty) (h : ∀ x ∈ S, meets p next s i j k x) :
    meets p next s i j k (sInf S) := by
  refine ⟨le_csInf hs fun x hx => (h x hx).1,?_⟩
  intro hd hD hV B hB
  obtain ⟨x,hx⟩ := hs
  refine ⟨le_csInf ⟨x,hx⟩ ?_,((h x hx).2 hd hD hV B hB).2⟩
  exact fun u hu => ((h u hu).2 hd hD hV B hB).1

theorem eliminate (h : Necessary p next s i j k m L β ξ c y w) :
    Checks p next s i j k m L β ξ c := by
  have hc : meets p next s i j k y := ⟨h.cone,h.saving⟩
  have hb : y+w ≤ budget p s j L ξ c := h.trial
  refine ⟨h.indices,h.gate,h.cuts,h.early,h.upper,h.binary,
    increase hc (by linarith only [hb,h.nonneg]),?_⟩
  intro M N n he
  have hf := h.pressure M N n he.1 he.2.1 he.2.2.1 he.2.2.2
  exact ⟨hf.1,increase hc (le_sub_iff_add_le.mpr ((add_le_add le_rfl hf.2).trans hb))⟩

theorem restore (h : Checks p next s i j k m L β ξ c) :
    ∃ y w, Necessary p next s i j k m L β ξ c y w := by
  let A := budget p s j L ξ c
  let S : Set ℝ := {x | x=A ∨ ∃ M N n, eligible p s i j m β M N n ∧ x=A-fee i j k β M N n}
  have hA : A ∈ S := Or.inl rfl
  have he : ∀ x ∈ S, meets p next s i j k x := by
    rintro x (rfl|⟨M,N,n,h₀,rfl⟩)
    · exact h.total
    exact (h.rows M N n h₀).2
  have hb : BddBelow S := ⟨charge p s i j k,fun x hx => (he x hx).1⟩
  have hc := infimum ⟨A,hA⟩ he
  refine ⟨sInf S,A-sInf S,h.indices,h.gate,h.cuts,h.early,h.upper,h.binary,
    sub_nonneg.mpr (csInf_le hb hA),?_,hc.1,?_,hc.2⟩
  · change sInf S + (A-sInf S) ≤ A
    linarith only
  intro M N n hm hm' ha hn
  have h₀ : eligible p s i j m β M N n := ⟨hm,hm',ha,hn⟩
  have hl : A-fee i j k β M N n ∈ S := Or.inr ⟨M,N,n,h₀,rfl⟩
  exact ⟨(h.rows M N n h₀).1,le_sub_comm.mp (csInf_le hb hl)⟩

theorem iff_checks :
    (∃ y w, Necessary p next s i j k m L β ξ c y w) ↔ Checks p next s i j k m L β ξ c :=
  ⟨fun ⟨_,_,h⟩ => eliminate h,restore⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Settle
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate
end
end

/- V14NewAtlasSecond -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Refined
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 7200000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C E : ℕ} {next : Bool}


def splitAt (d : ℕ) := 5*(d/250)
def firstCost (r : ℕ) := thousand (Calc.charge r r)+1
def massBound (r j : ℕ) :=
  Calc.hiM j * Calc.hiH r * Calc.fall r j * Calc.frac 1 25
def momentBound (r j : ℕ) := (Calc.hiH j - Calc.g r)*massBound r j
def lateRate (r d : ℕ) := thousand (momentBound r (r+50*splitAt d))+1

def Strict (q : Quote) (k r d a u h C E : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+8*(a+10)*u+20000*C+400*E+8000) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Hit (q : Quote) (next : Bool) (s i j k a : ℕ) : Prop :=
  let r := radius s j
  let d := width i j
  35 ≤ q.m ∧ 20*q.m ≤ FineGate.Force.spanGap i j ∧ j ≤ i ∧ i ≤ 416 ∧
  k ≤ q.k ∧ next = true ∧ k < 35 ∧
  50 ≤ d+a ∧ d+a ≤ 8000 ∧ 250000*(q.k+1)+25+d^2 ≤ (d+a)^2 ∧
  Strict q k r d a (lateRate r d) (rightRate r) (rightCost r d a) (firstCost r)

instance (q : Quote) (next : Bool) (s i j k a : ℕ) : Decidable (Hit q next s i j k a) := by
  unfold Hit Strict
  infer_instance

theorem scalar (hm : Strict q k r d a u h C E) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-((0.004*pt E+0.00008)+(0.08*(pt a+0.01)*pt u+0.20*pt C)) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]


theorem mass_bound (hp : p.σ=5) (hr : 0 < r) (hj : r ≤ j) :
    tail p (pt j)/tail p (pt r) ≤ (massBound r j).val := by
  rw [Calc.ratio_eq hp,show Calc.difference j r = -Calc.difference r j by unfold Calc.difference;ring]
  rw [massBound,Calc.val_times,Calc.val_times,Calc.val_times,Calc.val_frac _ (by decide),
    Nat.cast_one,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (Calc.high_mass hp (hr.trans_le hj)) (Calc.high_rate hp hr)
      (Calc.positive_rate p _).le (Calc.nonneg _)) (Calc.fall_upper hj) (Real.exp_pos _).le
      (mul_nonneg (Calc.nonneg _) (Calc.nonneg _))) (by norm_num)

theorem late_bound (hp : p.σ=5) (hr : 0 < r) (hj : r ≤ j) :
    late p (pt r) (pt j) ≤ (momentBound r j).val := by
  rw [late,momentBound,Calc.val_times]
  have hs := Calc.val_minus (Calc.hiH j) (Calc.g r)
  rw [Calc.val_g] at hs
  exact mul_le_mul ((sub_le_sub_right (Calc.high_rate hp (hr.trans_le hj)) (pt r)).trans hs)
    (mass_bound hp hr hj) (div_nonneg (tpos p _).le (tpos p _).le) (Calc.nonneg _)

theorem first_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 0 ≤ pt (firstCost r) :=
  (Calc.charge_upper hp hr le_rfl (add_zero (pt r))).trans (round_up _).le

theorem knot_eq (d : ℕ) : Saving.knot (splitAt d) = pt (50*splitAt d) := by
  unfold pt Saving.knot
  push_cast
  ring

theorem split_le (d : ℕ) : Saving.knot (splitAt d) ≤ pt d := by
  rw [knot_eq]
  have hh : 50*splitAt d ≤ d := by
    unfold splitAt
    rw [←mul_assoc,mul_comm]
    exact Nat.div_mul_le_self _ _
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by norm_num)

theorem rate_late (hp : p.σ=5) (hr : 0 < r) (d : ℕ) :
    late p (pt r) (pt r+Saving.knot (splitAt d)) ≤ pt (lateRate r d) := by
  rw [knot_eq,←Calc.sum_val]
  exact (late_bound hp hr (Nat.le_add_right _ _)).trans (round_up _).le

theorem average_bound (hp : p.σ=5) (hr : 0 < r) (hk : k ≤ q.k) (hk' : k < 160)
    (hh : 50 ≤ d+a) (hl : d+a ≤ 8000)
    (he : 250000*(q.k+1)+25+d^2 ≤ (d+a)^2) :
    Saving.Aupper p (pt r) (floorV k+0.01)
      (savedCeil true (floorV k+0.01) (pt d) (costs (floorV k+0.01) (pt d))) ≤
    (0.004*pt (firstCost r)+0.00008) +
      (0.08*(pt a+0.01)*pt (lateRate r d) + 0.20*pt (rightCost r d a)) := by
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hh
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr hl
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hk
  have hv' := Nat.cast_le (α:=ℝ) |>.mpr (show k ≤ 159 by omega)
  push_cast at hh' hl' he' hv'
  have h₁ : pt d+pt a ≤ 8 := by unfold pt;linarith only [hl']
  have h₂ : 0.05 ≤ pt d+pt a := by unfold pt;linarith only [hh']
  have h₃ : floorV k+0.01 ≤ 1.60 := by unfold floorV;linarith only [hv']
  have h₄ : floorV k+0.01+0.000001 ≤ price (pt d) (pt a) := by
    unfold price pt floorV
    linarith only [he',hv]
  have h₅ : pt a ≤ 8 := by linarith only [h₁,show 0 ≤ pt d by unfold pt;positivity]

  have hs : splitAt d ≤ 320 := by unfold splitAt;omega
  exact (average hp (by unfold pt;positivity) h₅ h₁ h₂ h₃ h₄ (pt r) hs (split_le d)).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (first_cost hp hr) (by norm_num)) le_rfl)
      (add_le_add
        (mul_le_mul_of_nonneg_left (rate_late hp hr d) (by unfold pt;positivity))
        (mul_le_mul_of_nonneg_left (tail_price hp hr hh) (by norm_num))))

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Refined

end
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Refined
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a : ℕ} {next : Bool}
variable {m L β ξ c y w : ℝ}

theorem reject (hp : p.σ=5) (hq : Good q) (hh : Hit q next s i j k a) :
    ¬Necessary p next s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hg,hij,hi,hk,rfl,hk',hl,hu,hpr,hfi⟩ := hh
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 1.6 := by
    have hx : (k:ℝ) ≤ 159 := by exact_mod_cast (show k≤159 by omega)
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 := by
    intro _
    have hx : (k:ℝ) ≤ 34 := by exact_mod_cast (show k≤34 from Nat.le_of_lt_succ hk')
    unfold floorV
    linarith only [hx]
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (valid true h₄ _ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := average_bound (p:=p) (r:=radius s j) (d:=width i j) (a:=a) hp
    (by unfold radius;omega) hk hk₀ hl hu hpr
  have hh := mul_le_mul_of_nonneg_left (rate_right hp (radius s j))
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  unfold Calc.rate at hh
  linarith only [hlim,hav,hh,hpay,scalar hfi]


theorem exclude (hp : p.σ=5) (hq : Good q) (hh : Hit q next s i j k a) :
    ¬FineGate.Settle.Checks p next s i j k m L β ξ c := by
  intro hh'
  obtain ⟨y,w,h⟩ := FineGate.Settle.iff_checks.mpr hh'
  exact reject hp hq hh h

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Refined
end
end

/- V14NewAtlasRebate -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {d x V : ℝ} {i j : ℕ}

def cell (d : ℝ) (j : ℕ) :=
  price d (step j) + if j < 194 then -0.00384*(d+0.025)^2 else creditValue 22 j - 0.23

def ledger (d : ℝ) (j : ℕ) : ℤ := ⌊cell d j*10^9⌋

theorem ready (hv : V ≤ 0.23) (d : ℝ) :
    ∀ j < 800, ∃ t > 0, (ledger d j : ℝ)/10^9 ≤ entryFloor true V d (d+0.025) t j := by
  intro j _
  have hb : (ledger d j : ℝ)/10^9 ≤ cell d j :=
    (div_le_iff₀ (by norm_num : (0:ℝ)<10^9)).mpr (Int.floor_le _)
  by_cases h : j < 194
  · refine ⟨1,one_pos,hb.trans ?_⟩
    rw [entryFloor,if_pos rfl]
    apply le_max_of_le_right
    rw [better,if_pos h,cell,if_pos h,Saving.second,price]
    have he := mul_le_mul_of_nonneg_left (Real.cos_le_one (freq*angle (d+0.025) (step j)))
      (show 0 ≤ 0.35-V+0.00384*(d+0.025)^2 by linarith only [hv,sq_nonneg (d+0.025)])
    linarith only [he]
  obtain ⟨t,ht,he⟩ := full_credit (by decide : 22 ≤ 24)
    (financed pay613 le_rfl (by decide) (Nat.le_of_not_lt h))
  refine ⟨t,ht,hb.trans ?_⟩
  rw [entryFloor,if_pos rfl,savedLower]
  apply le_max_of_le_left
  apply le_max_of_le_left
  have hh := div_le_div_of_nonneg_right
    (sub_le_sub_left hv ((step j)^2*shortSum (step (j+1)) t)) ht.le
  rw [cell,if_neg h,price,harmonicCell]
  norm_num at he
  linarith only [hh,hv,he]

theorem credit_bound (hj : 194 ≤ j) (hu : j < 800) :
    (0.04*step j+0.0004-0.0045*1.9)^2 ≤
      0.0445*(0.04*step j^2 + creditValue 22 j - 0.23 + 0.0045*1.9^2 - 0.0008*1.9 - 0.00000001) := by
  have h := distant hj hu
  unfold bound at h
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hh
  unfold step creditValue
  linarith only [hh]

def quadratic (d x : ℝ) := 0.0045*x^2 + 0.04*rightPiece d x

theorem score_le (hd : 1.9 ≤ d) (hx : d ≤ Saving.knot i) (hu : j < 800) :
    (Saving.score (ledger d) i j : ℝ)/10^9 ≤ quadratic d (Saving.knot i) := by
  have he : step (j+1) = step j + 0.01 := by unfold step;push_cast;ring
  have hr : cell d j - 0.00000001 ≤ (ledger d j:ℝ)/10^9 := by
    unfold ledger
    have q := Int.lt_floor_add_one (cell d j*10^9)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^9)]
    rw [sub_mul]
    exact (sub_le_sub_left (by norm_num : (1:ℝ) ≤ 0.00000001*10^9) _).trans (sub_lt_iff_lt_add.mpr q).le
  rw [scale_score,he,quadratic,rightPiece,max_eq_left (sub_nonneg.mpr hx)]
  generalize Saving.knot i = s at *
  unfold cell price at hr
  by_cases hj : j < 194
  · rw [if_pos hj] at hr
    linarith only [hr,sq_nonneg (s-d-step j),sq_nonneg (d-1.9),sq_nonneg (s-d),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hd),hd,hx]
  rw [if_neg hj] at hr
  have hc := credit_bound (Nat.le_of_not_lt hj) hu
  have hs := sq_nonneg (0.0445*(s-d)-(0.04*step j+0.0004-0.0045*1.9))
  linarith only [hr,hc,hs,sq_nonneg (d-1.9),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hd),hd]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
end

/- V14NewAtlasChord -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {d x y V a b u v : ℝ} {i : ℕ}

theorem far_le (hd : 1.9 ≤ d) (hv : V ≤ 0.23) (hx : d ≤ x) :
    Saving.far V d x ≤ quadratic d x := by
  rw [Saving.far,quadratic,rightPiece,max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total x 7.2 with hl|hl
  · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ max (d+8-x) 0 from le_max_of_le_left (by linarith only [hd,hl])) 2
    linarith only [hh,hv,sq_nonneg x]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7.2) hl 2
  linarith only [hh,hv,sq_nonneg (max (d+8-x) 0)]

theorem saved (hd : 1.9 ≤ d) (hv : V ≤ 0.23) (hi : i ≤ 320) :
    savedCeil true V d (ledger d) i ≤ quadratic d (Saving.knot i) := by
  rcases le_total (Saving.knot i) d with hx|hx
  · apply (short_upper (ledger d) V hx).trans
    unfold quadratic rightPiece
    linarith only [sq_nonneg (Saving.knot i),sq_nonneg (max (Saving.knot i-d) 0)]
  have hh : (winningScore (ledger d) i:ℝ)/10^9 ≤ quadratic d (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (by unfold quadratic rightPiece; positivity)
      (score_le hd hx (Nat.lt_succ_of_le (exact_integer (ledger d) hi).1.2.1))
  have he := max_le hh (far_le hd hv hx)
  unfold savedCeil
  dsimp only
  split
  · exact (min_le_left _ _).trans he
  exact he

def envelope (d x : ℝ) :=
   0.0045*rightPiece 0 x + 0.04*rightPiece d x + 0.000112 + 0.2*rightPiece 8 x

theorem hinge (d x y : ℝ) :
    rightPiece d y ≤ rightPiece d x + 2*max (x-d) 0*(y-x) + (y-x)^2 := by
  unfold rightPiece
  rcases le_total d x with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rcases le_total d y with h'|h'
    · rw [max_eq_left (sub_nonneg.mpr h')];exact le_of_eq (by ring)
    rw [max_eq_right (sub_nonpos.mpr h')]
    linarith only [sq_nonneg (y-d)]
  rw [max_eq_right (sub_nonpos.mpr h)]
  rcases le_total d y with h'|h'
  · rw [max_eq_left (sub_nonneg.mpr h')]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h') (sub_le_sub_left h y) 2]
  rw [max_eq_right (sub_nonpos.mpr h')]
  linarith only [sq_nonneg (y-x)]

def tangent (d x : ℝ) := 0.009*x + 0.08*max (x-d) 0

theorem at_edge (hx : 0 ≤ x) (hy : |y-x| ≤ 0.05) :
    quadratic d y ≤ envelope d x + tangent d x*(y-x) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  rw [quadratic,envelope,tangent,show rightPiece 0 x=x^2 by simp [rightPiece,max_eq_left hx]]
  have hr : 0 ≤ rightPiece 8 x := sq_nonneg _
  linarith only [hs,hr,hinge d x y]

theorem interpolate (ha : 0 ≤ a) (hab : a < b) (hs : b ≤ a+0.05)
    (hl : a ≤ x) (hr : x ≤ b) (hu : u ≤ quadratic d a) (hv : v ≤ quadratic d b) :
    Saving.chord a b u v x ≤ envelope d x := by
  have ht := sub_pos.mpr hab
  have h₀ := ha.trans hl
  have hl' := hu.trans (at_edge h₀ (abs_le.mpr ⟨by linarith only [hs,hr],by linarith only [hl]⟩))
  have hr' := hv.trans (at_edge h₀ (abs_le.mpr ⟨by linarith only [hr],by linarith only [hs,hl]⟩))
  unfold Saving.chord
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left hl' (div_nonneg (sub_nonneg.mpr hr) ht.le))
    (mul_le_mul_of_nonneg_left hr' (div_nonneg (sub_nonneg.mpr hl) ht.le))) ?_
  apply le_of_eq
  field_simp
  ring

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
end

/- V14NewAtlasIntegral -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {d x V r : ℝ} {i : ℕ}

theorem integrable (p : Parameters) (r d : ℝ) :
    Integrable (fun x => envelope d (x-r)) p.source :=
  ((((right_integrable p r 0).const_mul _).add
    ((right_integrable p r d).const_mul _)).add (integrable_const _)).add
      ((right_integrable p r 8).const_mul _)

theorem hats_le (hp : p.σ=5) (hd : 1.9 ≤ d) (hv : V ≤ 0.23) (r : ℝ) (hi : i ≤ 320) :
    Saving.hats p r (savedCeil true V d (ledger d)) i +
      (∫ x in Ioi (r+Saving.knot i), envelope d (x-r) ∂p.source) ≤
        ∫ x in Ioi r, envelope d (x-r) ∂p.source := by
  induction i with
  | zero => simp [Saving.hats,Saving.knot]
  | succ i ih =>
    have hh := integrable p r d
    have hl := rise i
    have ht := ih (by omega)
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil true V d (ledger d) i)
      (savedCeil true V d (ledger d) (i+1)) hl.le
    rw [Saving.split_tail hh (show r+Saving.knot i ≤ r+Saving.knot (i+1) by linarith only [hl])] at ht
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ht
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact interpolate (by unfold Saving.knot; positivity) hl (span i)
      (by linarith only [hx.1]) (by linarith only [hx.2]) (saved hd hv (by omega)) (saved hd hv hi)

theorem tail_le (hv : V ≤ 0.23) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope d x := by
  have hh := pow_le_pow_left₀ (show 0 ≤ x/2 by linarith only [hx])
    (show x/2 ≤ max (x-8) 0 from le_max_of_le_left (by linarith only [hx])) 2
  have hp := pow_le_pow_left₀ (by norm_num) hx 2
  unfold envelope rightPiece
  linarith only [hv,hh,hp,sq_nonneg (max (x-0) 0),sq_nonneg (max (x-d) 0)]

theorem effort (hp : p.σ=5) (r : ℝ) (hd : 0 ≤ d) :
    (∫ x in Ioi r, rightPiece d (x-r) ∂p.source)/tail p r = rightEffort p r d := by
  have h := trial_right hp r hd
  rw [conditional_formula] at h
  exact h

theorem mean (hp : p.σ=5) (hd : 1.9 ≤ d) (r : ℝ) :
    (∫ x in Ioi r, envelope d (x-r) ∂p.source)/tail p r =
      0.0045*rightEffort p r 0 + 0.04*rightEffort p r d + 0.000112 + 0.2*rightEffort p r 8 := by
  have h := (right_integrable p r 0).const_mul (0.0045:ℝ)
  have g := (right_integrable p r d).const_mul (0.04:ℝ)
  have l := (right_integrable p r 8).const_mul (0.2:ℝ)
  have t : Integrable (fun _ : ℝ => (0.000112:ℝ)) p.source := integrable_const _
  have hg : Integrable (fun x => 0.0045*rightPiece 0 (x-r) + 0.04*rightPiece d (x-r)) p.source := h.add g
  have hgt : Integrable (fun x => 0.0045*rightPiece 0 (x-r) + 0.04*rightPiece d (x-r) + 0.000112) p.source := hg.add t
  unfold envelope
  rw [integral_add hgt.integrableOn l.integrableOn,
    integral_add hg.integrableOn t.integrableOn,integral_add h.integrableOn g.integrableOn,
    integral_const_mul,integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,
    add_div,add_div,add_div,mul_div_assoc (0.0045:ℝ),mul_div_assoc (0.04:ℝ),mul_div_assoc (0.2:ℝ),
    effort hp r le_rfl,effort hp r (by linarith only [hd] : 0 ≤ d),effort hp r (by norm_num : (0:ℝ) ≤ 8)]
  change _ + tail p r * 0.000112 / tail p r + _ = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hd : 1.9 ≤ d) (hv : V ≤ 0.23) (r : ℝ) :
    Saving.Aupper p r V (savedCeil true V d (ledger d)) ≤
      0.0045*rightEffort p r 0 + 0.04*rightEffort p r d + 0.000112 + 0.2*rightEffort p r 8 := by
  have hh := hats_le hp hd hv r (le_refl 320)
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), envelope d (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (integrable p r d).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_le hv (by linarith only [mem_Ioi.mp hx])
  exact (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans_eq (mean hp hd r)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
end

/- V14NewAtlasExclude -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C E : ℕ} {next : Bool}



def charge (r t : ℕ) := thousand (Calc.charge r (r+t))+1

def Strict (q : Quote) (k r d h E C F : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+450*E+4000*C+11200+20000*F) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Hit (q : Quote) (next : Bool) (s i j k : ℕ) : Prop :=
  let r := radius s j
  let d := width i j
  35 ≤ q.m ∧ 20*q.m ≤ FineGate.Force.spanGap i j ∧ j ≤ i ∧ i ≤ 416 ∧
  k ≤ q.k ∧ next = true ∧ k ≤ 22 ∧ 1900 ≤ d ∧
  Strict q k r d (rightRate r) (charge r 0) (charge r d) (charge r 8000)

instance (q : Quote) (next : Bool) (s i j k : ℕ) : Decidable (Hit q next s i j k) := by
  unfold Hit Strict
  infer_instance

theorem scalar {F : ℕ} (hm : Strict q k r d h E C F) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-(0.0045*pt E+0.04*pt C+0.000112+0.2*pt F) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

theorem charge_le (hp : p.σ=5) (hr : 0 < r) (d : ℕ) :
    rightEffort p (pt r) (pt d) ≤ pt (charge r d) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r d)
    (by unfold pt;push_cast;ring : pt r+pt d=pt (r+d))).trans (round_up _).le

theorem average_bound {V : ℝ} (hp : p.σ=5) (hr : 0 < r) (hd : 1.9 ≤ pt d) (hv : V ≤ 0.23) :
    Saving.Aupper p (pt r) V (savedCeil true V (pt d) (ledger (pt d))) ≤
      0.0045*pt (charge r 0)+0.04*pt (charge r d)+0.000112+0.2*pt (charge r 8000) := by
  have g := charge_le hp hr 0
  have l := charge_le hp hr 8000
  rw [show pt 0 = 0 by norm_num [pt]] at g
  rw [show pt 8000 = 8 by norm_num [pt]] at l
  exact (average hp hd hv (pt r)).trans (by linarith only [g,charge_le hp hr d,l])

variable {m L β ξ c y w : ℝ}

theorem reject (hp : p.σ=5) (hq : Good q) (hh : Hit q next s i j k) :
    ¬Necessary p next s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hg,hij,hi,hk,rfl,hk',hl,hfi⟩ := hh
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 0.23 := by
    have hx : (k:ℝ) ≤ 22 := by exact_mod_cast hk'
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 :=
    fun _ => h₄.trans (by norm_num)
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (ready h₄ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hdc : 1.9 ≤ pt (width i j) := by
    have he : (1900:ℝ) ≤ width i j := by exact_mod_cast hl
    unfold pt
    linarith only [he]
  have hav := average_bound (p:=p) (r:=radius s j) hp
    (by unfold radius;omega) hdc h₄
  have hh := mul_le_mul_of_nonneg_left (rate_right hp (radius s j))
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  unfold Calc.rate at hh
  linarith only [hlim,hav,hh,hpay,scalar hfi]


theorem exclude (hp : p.σ=5) (hq : Good q) (hh : Hit q next s i j k) :
    ¬FineGate.Settle.Checks p next s i j k m L β ξ c := by
  intro hh'
  obtain ⟨y,w,h⟩ := FineGate.Settle.iff_checks.mpr hh'
  exact reject hp hq hh h

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
end

/- V14NewRapidCap -/
section

/-! A single gain comparison spanning a full rectangle of center and
displacement indices. Decrease in the mean excess and the right
quadratic effort permits testing only the endpoints. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
set_option maxHeartbeats 18000000
set_option maxRecDepth 46000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D a : ℕ} {next : Bool}
variable {m L β ξ c y w : ℝ}

theorem mean_order (hp : p.σ=5) {x z : ℝ} (h : x ≤ z) :
    Calc.rate p z - z ≤ Calc.rate p x - x := by
  have hm (u : ℝ) : (∫ t, t-u ∂ProbabilityTheory.cond p.source (Ioi u)) = Calc.rate p u-u := by
    rw [conditional_formula,Second.moment hp]
    unfold Second.late
    rw [div_self (tpos p u).ne',mul_one]
  rw [←hm,←hm]
  exact cond_increase (f:=fun t => t) hp h monotone_id
    ((Second.id_int p).sub (integrable_const x)) ((Second.id_int p).sub (integrable_const z))

theorem price_order (hp : p.σ=5) {x z u v : ℝ} (h : x ≤ z) (hu : 0 ≤ u) (hv : u ≤ v) :
    rightEffort p z v ≤ rightEffort p x u := by
  have hz : (∫ t, rightPiece v (t-z) ∂ProbabilityTheory.cond p.source (Ioi z)) = rightEffort p z v :=
    trial_right hp z (hu.trans hv)
  have hx : (∫ t, rightPiece u (t-x) ∂ProbabilityTheory.cond p.source (Ioi x)) = rightEffort p x u :=
    trial_right hp x hu
  rw [←hz,←hx]
  refine le_trans ?_ (cond_increase hp h (rightUp u)
    (right_integrable p x u) (right_integrable p z u))
  exact cond_le (right_integrable p z v) (right_integrable p z u) fun t =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hv _) le_rfl) 2

private theorem p94_46_pt_le {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

/-- The trial substitute a is in units of one thousandth. -/
def Band (q : Quote) (K r R d D a : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 50 ≤ d+a ∧ D+a ≤ 8000 ∧ 250000*(q.k+1)+25+d^2 ≤ (d+a)^2 ∧
  Strict q K R D a (leftRate r) (rightRate R) (rightCost r d a)

instance (q : Quote) (K r R d D a : ℕ) : Decidable (Band q K r R d D a) := by
  unfold Band Strict
  infer_instance

theorem band_mean (hp : p.σ=5) (h : Band q K r R d D a) {ρ δ : ℕ}
    (hr : r ≤ ρ) (hd : d ≤ δ) (hu : δ ≤ D) (hk : k ≤ q.k) (hk' : k < 160) (next : Bool) :
    Saving.Aupper p (pt ρ) (floorV k+0.01)
      (savedCeil next (floorV k+0.01) (pt δ) (costs (floorV k+0.01) (pt δ))) ≤
    0.08*(pt a+0.01)*pt (leftRate r) + 0.20*pt (rightCost r d a) := by
  obtain ⟨_,hr₀,hl,hD,he,_⟩ := h
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hl
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr (show δ+a ≤ 8000 by omega)
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hk
  have hv' := Nat.cast_le (α:=ℝ) |>.mpr (show k ≤ 159 by omega)
  push_cast at hh' hl' he' hv'
  have h₁ : pt δ+pt a ≤ 8 := by unfold pt;linarith only [hl']
  have h₂ : 0.05 ≤ pt d+pt a := by unfold pt;linarith only [hh']
  have h₃ : floorV k+0.01 ≤ 1.60 := by unfold floorV;linarith only [hv']
  have h₄ : floorV k+0.01+0.000001 ≤ price (pt d) (pt a) := by
    unfold price pt floorV
    linarith only [he',hv]
  have h₅ : pt a ≤ 8 := by linarith only [h₁,show 0 ≤ pt δ by unfold pt;positivity]
  have hd₁ := p94_46_pt_le hd
  have h₂' := h₂.trans (add_le_add hd₁ le_rfl)
  have h₄' : floorV k+0.01+0.000001 ≤ price (pt δ) (pt a) :=
    h₄.trans (mul_le_mul_of_nonneg_left (by linarith only [hd₁]) (by unfold pt;positivity))
  have hy := (mean_order hp (p94_46_pt_le hr)).trans (rate_left hp hr₀)
  have hx := (price_order hp (p94_46_pt_le hr) (sub_nonneg.mpr h₂)
    (by linarith only [hd₁] : pt d+pt a-0.05 ≤ pt δ+pt a-0.05)).trans
    (tail_price hp hr₀ hl)
  exact (average hp (by unfold pt;positivity) h₅ h₁ h₂' h₃ h₄' next (pt ρ)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hy (by unfold pt;positivity))
      (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem exclude (hp : p.σ=5) (hq : Good q) (h : Band q K r R d D a)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : d ≤ width i j) (hhi : width i j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hk' : next → k < 35) :
    ¬Necessary p next s i j k m L β ξ c y w := by
  intro hn
  have hm := h.1
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 1.6 := by
    have hx : (k:ℝ) ≤ 159 := by exact_mod_cast (show k≤159 by omega)
    unfold floorV
    linarith only [hx]
  have h₅ : next → floorV k+0.01 ≤ 0.35 := by
    intro he
    have hx : (k:ℝ) ≤ 34 := by exact_mod_cast (show k≤34 from Nat.le_of_lt_succ (hk' he))
    unfold floorV
    linarith only [hx]
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (valid next h₄ _ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := band_mean hp h hr₁ hlo hhi hk hk₀ next
  have hu := mean_order hp (p94_46_pt_le (Nat.add_le_add_right hr₂ 275))
  have hs := (sub_le_sub_left (rate_right hp R) 0)
  have hd₃ := p94_46_pt_le hhi
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt D+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs]
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar h.2.2.2.2.2]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid

open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end
end

/- V14NewAtlasRegions -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C E : ℕ} {next : Bool}




open Rapid (mean_order price_order)
variable {K R D : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_47_pt_le {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)


def Region (q : Quote) (K r R d D : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 1900 ≤ d ∧
  Strict q K R D (rightRate R) (charge r 0) (charge r d) (charge r 8000)

instance (q : Quote) (K r R d D : ℕ) : Decidable (Region q K r R d D) := by
  unfold Region Strict
  infer_instance

theorem regional_mean (hp : p.σ=5) (h : Region q K r R d D) {ρ δ : ℕ}
    (hr : r ≤ ρ) (hd : d ≤ δ) {V : ℝ} (hv : V ≤ 0.23) :
    Saving.Aupper p (pt ρ) V (savedCeil true V (pt δ) (ledger (pt δ))) ≤
      0.0045*pt (charge r 0)+0.04*pt (charge r d)+0.000112+0.2*pt (charge r 8000) := by
  have h₀ : 1.9 ≤ pt δ := by
    have he : (1900:ℝ) ≤ δ := by exact_mod_cast h.2.2.1.trans hd
    unfold pt
    linarith only [he]
  have hr' := h.2.1
  have g := (price_order hp (p94_47_pt_le hr) (show 0 ≤ pt 0 by unfold pt; positivity) le_rfl).trans
    (charge_le hp hr' 0)
  have l := (price_order hp (p94_47_pt_le hr) (show 0 ≤ pt 8000 by unfold pt; positivity) le_rfl).trans
    (charge_le hp hr' 8000)
  have e := (price_order hp (p94_47_pt_le hr) (show 0 ≤ pt d by unfold pt; positivity) (p94_47_pt_le hd)).trans
    (charge_le hp hr' d)
  rw [show pt 0 = 0 by norm_num [pt]] at g
  rw [show pt 8000 = 8 by norm_num [pt]] at l
  exact (average hp h₀ hv (pt ρ)).trans (by linarith only [g,e,l])

theorem reject_region (hp : p.σ=5) (hq : Good q) (h : Region q K r R d D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : d ≤ width i j) (hhi : width i j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hk' : k ≤ 22) :
    ¬Necessary p true s i j k m L β ξ c y w := by
  intro hn
  have hm := h.1
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 0.23 := by
    have hx : (k:ℝ) ≤ 22 := by exact_mod_cast hk'
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 :=
    fun _ => h₄.trans (by norm_num)
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (ready h₄ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := regional_mean hp h hr₁ hlo h₄
  have hu := mean_order hp (p94_47_pt_le (Nat.add_le_add_right hr₂ 275))
  have hs := (sub_le_sub_left (rate_right hp R) 0)
  have hd₃ := p94_47_pt_le hhi
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt D+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs]
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar h.2.2.2]


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
end

/- V14NewAtlasWitnesses -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_66_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def rock : Quote := ⟨51,21,18,1913849697647365888,130428252005372618,620,370,56,139417998518306209792⟩
theorem rock_ok : Good rock := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_66_use_entries (q:=rock) (h:=580) (by decide +kernel) Acc.Rock.trialOK_here Acc.Rock.pricing⟩


def field : Quote := ⟨52,18,15,2144433998568735488,107085540993477313,599,377,52,166081163262603788288⟩
theorem field_ok : Good field := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_66_use_entries (q:=field) (h:=560) (by decide +kernel) Acc.Field.trialOK_here Acc.Field.pricing⟩


def sand : Quote := ⟨53,16,13,2375018299490104832,79470690156734883,588,374,50,154080717418745757696⟩
theorem sand_ok : Good sand := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_66_use_entries (q:=sand) (h:=550) (by decide +kernel) Acc.Sand.trialOK_here Acc.Sand.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end

/- V14NewAtlasBands -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Rapid (radius width)
set_option maxHeartbeats 36000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ}
variable {m L β ξ c y w : ℝ}

private theorem p94_67_rectangle0 : Region sand 16 21725 22500 2375 2475 := by decide +kernel
private theorem p94_67_rectangle1 : Region field 17 21725 22500 2375 2475 := by decide +kernel
private theorem p94_67_rectangle2 : Region field 17 22500 24000 2400 2475 := by decide +kernel
private theorem p94_67_rectangle3 : Region rock 19 21725 24000 2175 2475 := by decide +kernel
private theorem p94_67_rectangle4 : Region rock 19 24000 28100 2225 2475 := by decide +kernel
private theorem p94_67_rectangle5 : Region rock 20 21725 28100 2050 2475 := by decide +kernel
private theorem p94_67_rectangle6 : Region field 18 21725 24000 2000 2475 := by decide +kernel
private theorem p94_67_rectangle7 : Region field 18 24000 28100 1900 2475 := by decide +kernel

def Covered (r u g k : ℕ) : Prop :=
  (16 ≤ k ∧ k ≤ 16 ∧ 1060 ≤ g ∧ 21725 ≤ r ∧ r ≤ 22500 ∧ 2375 ≤ u) ∨
  (17 ≤ k ∧ k ≤ 18 ∧ 1040 ≤ g ∧ 21725 ≤ r ∧ r ≤ 22500 ∧ 2375 ≤ u) ∨
  (17 ≤ k ∧ k ≤ 18 ∧ 1040 ≤ g ∧ 22500 ≤ r ∧ r ≤ 24000 ∧ 2400 ≤ u) ∨
  (19 ≤ k ∧ k ≤ 21 ∧ 1020 ≤ g ∧ 21725 ≤ r ∧ r ≤ 24000 ∧ 2175 ≤ u) ∨
  (19 ≤ k ∧ k ≤ 21 ∧ 1020 ≤ g ∧ 24000 ≤ r ∧ r ≤ 28100 ∧ 2225 ≤ u) ∨
  (20 ≤ k ∧ k ≤ 21 ∧ 1020 ≤ g ∧ 21725 ≤ r ∧ r ≤ 28100 ∧ 2050 ≤ u) ∨
  (18 ≤ k ∧ k ≤ 18 ∧ 1040 ≤ g ∧ 21725 ≤ r ∧ r ≤ 24000 ∧ 2000 ≤ u) ∨
  (18 ≤ k ∧ k ≤ 18 ∧ 1040 ≤ g ∧ 24000 ≤ r ∧ r ≤ 28100 ∧ 1900 ≤ u)
instance (r u g k : ℕ) : Decidable (Covered r u g k) := by unfold Covered;infer_instance

theorem clear (hp : p.σ=5) (hij : j ≤ i) (hi : i ≤ 416) (hd : i < j+100)
    (hc : Covered (radius s j) (width i j) (FineGate.Force.spanGap i j) k) :
    ¬Necessary p true s i j k m L β ξ c y w := by
  have he : width i j ≤ 2475 := by unfold width;omega
  rcases hc with ⟨hk,hk',hg,hr,hr',hu⟩|⟨hk,hk',hg,hr,hr',hu⟩|⟨hk,hk',hg,hr,hr',hu⟩|⟨hk,hk',hg,hr,hr',hu⟩|⟨hk,hk',hg,hr,hr',hu⟩|⟨hk,hk',hg,hr,hr',hu⟩|⟨hk,hk',hg,hr,hr',hu⟩|⟨hk,hk',hg,hr,hr',hu⟩
  · exact reject_region hp sand_ok p94_67_rectangle0 hg hij hi hr hr' hu he hk hk' (by omega)
  · exact reject_region hp field_ok p94_67_rectangle1 hg hij hi hr hr' hu he hk hk' (by omega)
  · exact reject_region hp field_ok p94_67_rectangle2 hg hij hi hr hr' hu he hk hk' (by omega)
  · exact reject_region hp rock_ok p94_67_rectangle3 hg hij hi hr hr' hu he hk hk' (by omega)
  · exact reject_region hp rock_ok p94_67_rectangle4 hg hij hi hr hr' hu he hk hk' (by omega)
  · exact reject_region hp rock_ok p94_67_rectangle5 hg hij hi hr hr' hu he hk hk' (by omega)
  · exact reject_region hp field_ok p94_67_rectangle6 hg hij hi hr hr' hu he hk hk' (by omega)
  · exact reject_region hp field_ok p94_67_rectangle7 hg hij hi hr hr' hu he hk hk' (by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
