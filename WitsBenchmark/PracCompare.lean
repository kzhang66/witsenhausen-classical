/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBinCost
public import Wits.Benchmark

public import WitsBenchmark.PracMoveCost








/- Source module: PracGuarded -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b c : ℝ}

def restraint (h : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if R h a < 0.16 ∧ |x-a| ≤ 4 ∧
    ((a ≤ x ∧ rightPart h a < 0.0145) ∨ (x ≤ a ∧ leftPart h a < 0.0145)) then
     min 0.45 (0.35+0.04*(5.2-|x-a|)^2)
  else 0.35

theorem restraint_bounds (h : ℝ → ℝ) (a x : ℝ) :
    0.35 ≤ restraint h a x ∧ restraint h a x ≤ 0.45 := by
  unfold restraint
  split
  · exact ⟨le_min (by norm_num) (le_add_of_nonneg_right (by positivity)),min_le_left _ _⟩
  norm_num

theorem near_incident (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hu : 0.35 ≤ R h u) (hd : |u-a| ≤ 4) (x : ℝ) :
    profileAt h a x ≤ R h u+0.04*(x-u)^2 := by
  rw [profileAt,if_pos hr]
  exact (general_rows hc hm hb hg ha hr).1 u x (.inr ⟨hu,hd⟩)

theorem guarded (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a)
    (hu : 0.35 ≤ R h u) (x : ℝ) :
    profileAt h a x ≤ R h u+0.04*(x-u)^2 ∨ restraint h a x ≤ R h u+0.04*(x-u)^2 := by
  unfold restraint
  have h0 := sq_nonneg (x-u)
  split
  next h1 =>
    obtain ⟨hr,hx,ht⟩ := h1
    by_cases hd : |u-a| ≤ 4
    · exact Or.inl (near_incident hc hm hb hg ha hr hu hd x)
    right
    have hh := (general_rows hc hm hb hg ha hr).2
    by_cases hg' : 5.2 ≤ |u-a|
    · apply le_trans (min_le_right _ _)
      have hl : 5.2-|x-a| ≤ |x-u| := by
        linarith only [hg',abs_sub_le u x a,abs_sub_comm u x]
      have hs := pow_le_pow_left₀ (by linarith only [hx]) hl 2
      rw [sq_abs] at hs
      linarith only [hu,hs]
    apply le_trans (min_le_left _ _)
    rw [abs_le] at hd
    rw [not_le,abs_lt] at hg'
    rcases ht with ⟨hx',hR⟩|⟨hx',hL⟩
    · rcases not_and_or.mp hd with h2|h2
      · nlinarith [show 4 ≤ x-u by linarith]
      linarith only [hh.1 hR u ⟨by linarith,by linarith⟩,h0]
    rcases not_and_or.mp hd with h2|h2
    · linarith only [hh.2 hL u ⟨by linarith,by linarith⟩,h0]
    nlinarith [show 4 ≤ u-x by linarith]
  exact Or.inr (by linarith)

theorem nearby_retained (hx : |x| ≤ 20) (hc : |x-c| < 3.45) : |c| ≤ 24 := by
  have ht := abs_sub_le c x 0
  rw [sub_zero,sub_zero,abs_sub_comm c x] at ht
  linarith

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracBids -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem d_bin (hr : 0.16 ≤ r) : 0.16 ≤ bin r := by
  have hi : (16:ℤ) ≤ ⌊100*r⌋ := Int.le_floor.mpr (by norm_num;linarith)
  have hi' : (16:ℝ) ≤ ⌊100*r⌋ := by exact_mod_cast hi
  unfold bin;linarith

theorem d_up (hr : r ≤ 0.35) (hs : 0 ≤ s) (hst : s ≤ t) :
    profileD r s ≤ profileD r t := by
  obtain ⟨d,hd,he⟩ := attained r t
  rw [he]
  have hu := le_min hs hd.1
  have hm := min_le_right s d
  refine (profile_le r s ⟨hu,hm.trans hd.2⟩).trans ?_
  have hc := pow_le_pow_left₀ hu hm 2
  have hv : (s-min s d)^2 ≤ (t-d)^2 := by
    rcases le_total s d with hh|hh
    · rw [min_eq_left hh,sub_self,zero_pow (by decide:2≠0)]
      exact sq_nonneg _
    rw [min_eq_right hh]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hh) (sub_le_sub_right hst _) 2
  unfold quadratic
  rw [div_pow,div_pow]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hc (by norm_num)) (by linarith)))
    (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem d_lower (hr : 0.16 ≤ r) (s : ℝ) :
    0.16+0.033*s^2 ≤ profileD r s := by
  obtain ⟨d,hd,he⟩ := attained r s
  have h1 := mul_nonneg (sub_nonneg.mpr hr)
    (sub_nonneg.mpr (pow_le_pow_left₀ hd.1 hd.2 2))
  rw [he,quadratic,div_pow]
  have hb : 0.16+0.2*d^2 ≤ r+(0.35-r)*(d^2/0.972^2) := by
    norm_num
    linarith only [h1,sq_nonneg d]
  linarith only [hb,sq_nonneg (s-6*d),sq_nonneg s]

theorem d_far (hr : 0.16 ≤ r) (hs : 2.4 ≤ s) : 0.35 < profileD r s := by
  linarith only [d_lower hr s,pow_le_pow_left₀ (by norm_num) hs 2]

theorem d_near (hr : r ≤ 0.34) (hs : 0 ≤ s) (hs' : s ≤ 0.04) :
    profileD r s < 0.35 := by
  apply lt_of_le_of_lt (profile_le r s (show (0:ℝ) ∈ Icc (0:ℝ) 0.972 from ⟨le_rfl,by norm_num⟩))
  unfold quadratic
  linarith only [hr,pow_le_pow_left₀ hs hs' 2]

def rawG (w s : ℝ) := poly w (min s 3.45)

theorem g_up (hw : 0 ≤ w) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 3.49) :
    poly w s < poly w t := by
  have ha : 0 < t^2-s^2 := sub_pos.mpr (pow_lt_pow_left₀ hst hs (by decide : 2 ≠ 0))
  have hb : 0 < 0.003*w + 0.038425-0.000004*(t^2+s^2) := by
    linarith only [hw,pow_le_pow_left₀ hs (hst.le.trans ht) 2,pow_le_pow_left₀ (hs.trans hst.le) ht 2]
  unfold poly
  linarith only [mul_pos ha hb]

theorem raw_up (hw : 0 ≤ w) (hs : 0 ≤ s) (hst : s ≤ t) :
    rawG w s ≤ rawG w t := by
  rcases (min_le_min_right 3.45 hst).eq_or_lt with h|h
  · unfold rawG;rw [h]
  exact (g_up hw (le_min hs (by norm_num)) h ((min_le_right t _).trans (by norm_num))).le

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracPrices -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem raw_cut (hw : 0 ≤ w) (hx : rawG w s ≤ 0.45) : s < 3.45 := by
  by_contra! he
  rw [rawG,min_eq_right he] at hx
  exact not_le_of_gt (endpoint_row hw).1 hx

theorem raw_low (hw : w ≤ 0.16) (ht : s ≤ 3.45) :
    rawG w s ≤ 0.16 + 0.038905*s^2 := by
  rw [rawG,min_eq_left ht,poly]
  linarith only [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 1+0.003*s^2),sq_nonneg (s^2)]

theorem raw_active (hw : w ≤ 0.16) (hs : 0 ≤ s) (ht : s ≤ 2.72) :
    rawG w s < 0.45 := by
  linarith only [raw_low hw (ht.trans (by norm_num)),pow_le_pow_left₀ hs ht 2]

theorem raw_close (hw : w ≤ 0.16) (hs : 0 ≤ s) (ht : s ≤ 1.60) :
    rawG w s < 0.260 := by
  linarith only [raw_low hw (ht.trans (by norm_num)),pow_le_pow_left₀ hs ht 2]

theorem raw_far (hw : 0 ≤ w) (hs : 3 ≤ s) : 0.260 < rawG w s := by
  apply lt_of_lt_of_le _ (raw_up hw (by norm_num) hs)
  rw [rawG,min_eq_left (by norm_num : (3:ℝ) ≤ 3.45),poly]
  linarith

def bid (h : ℝ → ℝ) (a x : ℝ) :=
  if R h a < 0.16 then rawG (balance h a) |x-a| else profileD (bin (R h a)) |x-a|

theorem raw_order (hw : 0 ≤ balance h a) (ha : Center (R h) a) (hx : |x-a| ≤ |y-a|) :
    bid h a x ≤ bid h a y := by
  unfold bid
  split
  · exact raw_up hw (abs_nonneg _) hx
  exact d_up ((bin_lower _).trans ha.1.le) (abs_nonneg _) hx

theorem g_distance (hw : 0 ≤ balance h a) (hG : R h a < 0.16) (hx : bid h a x ≤ 0.45) :
    |x-a| < 3.45 := by
  rw [bid,if_pos hG] at hx
  exact raw_cut hw hx

theorem g_strict (hw : 0 ≤ balance h a) (hG : R h a < 0.16)
    (hx : bid h a x ≤ 0.45) (hy : |y-a| < |x-a|) : bid h a y < bid h a x := by
  have hd := g_distance hw hG hx
  rw [bid,bid,if_pos hG,if_pos hG,rawG,rawG,min_eq_left hd.le,min_eq_left (hy.trans hd).le]
  exact g_up hw (abs_nonneg _) hy (hd.le.trans (by norm_num))

theorem change_price (h : ℝ → ℝ) (a x : ℝ) (hc : c ≤ 0.45) :
    min (profileAt h a x) c = min (bid h a x) c := by
  unfold profileAt bid target rawG
  split
  · rw [min_assoc,min_eq_right ((min_le_right _ _).trans hc)]
  rfl

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracAcross_M -/
@[expose] public section

/-! ### PracAcross -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b c : ℝ}

def profileResidual (h : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if R h a < 0.16 ∧ R h b < 0.16 ∧ b-a ≤ 8 then 0.45
  else max (restraint h a x) (restraint h b x)

def betweenCost (h : ℝ → ℝ) (a b x : ℝ) :=
  min (min (profileAt h a x) (profileAt h b x)) (profileResidual h a b x)

theorem between_cap (h : ℝ → ℝ) (a b x : ℝ) : betweenCost h a b x ≤ 0.45 := by
  refine le_trans (min_le_right _ _) ?_
  unfold profileResidual
  split
  · exact le_rfl
  exact max_le (restraint_bounds _ _ _).2 (restraint_bounds _ _ _).2

theorem between_high (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hb' : Center (R h) b)
    (hx : x ∈ Icc a b) (hu : 0.35 ≤ R h u) :
    betweenCost h a b x ≤ R h u+0.04*(x-u)^2 := by
  have h1 : betweenCost h a b x ≤ profileAt h a x := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : betweenCost h a b x ≤ profileAt h b x := (min_le_left _ _).trans (min_le_right _ _)
  by_cases he : R h a < 0.16 ∧ R h b < 0.16 ∧ b-a ≤ 8
  · by_cases he1 : |u-a| ≤ 4
    · exact h1.trans (near_incident hc hm hb hg ha he.1 hu he1 x)
    by_cases he2 : |u-b| ≤ 4
    · exact h2.trans (near_incident hc hm hb hg hb' he.2.1 hu he2 x)
    have hh : 4 ≤ |x-u| := by
      rw [le_abs]
      rw [abs_le] at he1 he2
      rcases not_and_or.mp he1 with ht|ht
      · exact Or.inl (by linarith [hx.1])
      rcases not_and_or.mp he2 with hl|hl
      · linarith [he.2.2]
      exact Or.inr (by linarith [hx.2])
    have hh' := pow_le_pow_left₀ (by norm_num) hh 2
    rw [sq_abs] at hh'
    exact (between_cap h a b x).trans (by linarith)
  rcases guarded hc hm hb hg ha hu x with h|h
  · exact h1.trans h
  rcases guarded hc hm hb hg hb' hu x with h'|h'
  · exact h2.trans h'
  apply le_trans (min_le_right _ _)
  rw [profileResidual,if_neg he]
  exact max_le h h'

theorem between_all (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hb' : Center (R h) b)
    (hx : x ∈ Icc a b) (hx' : |x| ≤ 20)
    (hadj : ∀ c, Center (R h) c → |c| ≤ 24 → c ∉ Ioo a b) (u : ℝ) :
    betweenCost h a b x ≤ R h u+0.04*(x-u)^2 := by
  rcases lt_or_ge (R h u) 0.35 with hu|hu
  · obtain ⟨c,hh,hv⟩ := (forced hc hm hb hg).owner hu
    by_cases he : c = a
    · subst c
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (incident hc hm hb hg ha hv x))
    by_cases hf : c = b
    · subst c
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (incident hc hm hb hg hb' hv x))
    apply (between_cap h a b x).trans
    apply remote_price hc hm hb hg hh hv
    by_contra! hs
    have h1 := (separation hc hm hb hg ha hh he).1
    have h2 := (separation hc hm hb hg hb' hh hf).1
    apply hadj c hh (nearby_retained hx' hs)
    rw [abs_lt] at hs
    rw [lt_abs] at h1 h2
    exact ⟨by rcases h1 with h|h <;> linarith [hx.1,hs.2],
      by rcases h2 with h|h <;> linarith [hx.2,hs.1]⟩
  exact between_high hc hm hb hg ha hb' hx hu

end Wits.Gaussian.Local.Low
end
end

/-! ### PracOneSide -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem outside_all (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hx : |x| ≤ 20)
    (hr : ∀ c, Center (R h) c → |c| ≤ 24 → |c-a| ≤ |x-c|) (u : ℝ) :
    min (profileAt h a x) (restraint h a x) ≤ R h u+0.04*(x-u)^2 := by
  rcases lt_or_ge (R h u) 0.35 with hu|hu
  · obtain ⟨c,hh,hv⟩ := (forced hc hm hb hg).owner hu
    by_cases he : c = a
    · subst c
      exact (min_le_left _ _).trans (incident hc hm hb hg ha hv x)
    refine (min_le_right _ _).trans ((restraint_bounds h a x).2.trans ?_)
    apply remote_price hc hm hb hg hh hv
    by_contra! hs
    linarith only [hs,hr c hh (nearby_retained hx hs),(separation hc hm hb hg ha hh he).1]
  rcases guarded hc hm hb hg ha hu x with h1|h2
  · exact (min_le_left _ _).trans h1
  exact (min_le_right _ _).trans h2

theorem empty_all (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (hx : |x| ≤ 20)
    (hr : ∀ c, Center (R h) c → ¬ |c| ≤ 24) (u : ℝ) :
    0.35 ≤ R h u+0.04*(x-u)^2 := by
  rcases lt_or_ge (R h u) 0.35 with hu|hu
  · obtain ⟨c,hh,hv⟩ := (forced hc hm hb hg).owner hu
    refine le_trans (by norm_num : (0.35:ℝ) ≤ 0.45) (remote_price hc hm hb hg hh hv ?_)
    exact le_of_not_gt fun h => hr c hh (nearby_retained hx h)
  linarith [sq_nonneg (x-u)]

end Wits.Gaussian.Local.Low
end
end
end

/- Source module: PracCompare -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem g_priority (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (hne : z ≠ a) (hG : R h a < 0.16) (hx : |x-a| ≤ 1.60) :
    bid h a x < 0.260 ∧ 0.260 < bid h z x := by
  have h1 := ((accounted hc hb hg a).2.1.trans hG.le)
  obtain ⟨_,hd,hd'⟩ := separation hc hm hb hg ha hz hne
  have hi := abs_sub_le z x a
  rw [abs_sub_comm z x] at hi
  rw [bid,bid,if_pos hG]
  refine ⟨raw_close h1 (abs_nonneg _) hx,?_⟩
  split
  next hZ => exact raw_far (accounted hc hb hg z).1 (by linarith [hd' hG hZ])
  next hZ =>
    have hh := d_far (d_bin (le_of_not_gt hZ)) (show 2.4 ≤ |x-z| by linarith [hd hG])
    linarith only [hh]

theorem d_priority (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (hne : z ≠ a) (hD : 0.16 ≤ R h a) (hx : |x-a| ≤ 0.04) :
    bid h a x < 0.35 ∧ 0.35 < bid h z x := by
  obtain ⟨hd,hd',_⟩ := separation hc hm hb hg hz ha (Ne.symm hne)
  have hi := abs_sub_le a x z
  rw [abs_sub_comm a x] at hi
  rw [bid,bid,if_neg (not_lt_of_ge hD)]
  refine ⟨d_near (bin_cap ha.1) (abs_nonneg _) hx,?_⟩
  split
  next hZ =>
    have hu : 3.45 ≤ |x-z| := by linarith [hd' hZ]
    rw [rawG,min_eq_right hu]
    exact lt_trans (by norm_num) (endpoint_row (accounted hc hb hg z).1).1
  next hZ => exact d_far (d_bin (le_of_not_gt hZ)) (by linarith)

def spare (h : ℝ → ℝ) (a z x : ℝ) :=
  if R h a < 0.16 ∧ R h z < 0.16 ∧ |z-a| ≤ 8 then (0.45:ℝ)
    else max (restraint h a x) (restraint h z x)

theorem spare_comm (h : ℝ → ℝ) (a z x : ℝ) : spare h a z x = spare h z a x := by
  rw [spare,spare,abs_sub_comm z a,max_comm]
  split_ifs <;> first | rfl | tauto

theorem spare_bounds (h : ℝ → ℝ) (a z x : ℝ) :
    0.35 ≤ spare h a z x ∧ spare h a z x ≤ 0.45 := by
  unfold spare
  split
  · norm_num
  exact ⟨(restraint_bounds _ _ _).1.trans (le_max_left _ _),
    max_le (restraint_bounds _ _ _).2 (restraint_bounds _ _ _).2⟩

theorem spare_agrees (h : ℝ → ℝ) (haz : a ≤ z) (x : ℝ) :
    spare h a z x = profileResidual h a z x := by
  unfold spare profileResidual
  rw [abs_of_nonneg (sub_nonneg.mpr haz)]

end Wits.Gaussian.Local.Sites
end
end
