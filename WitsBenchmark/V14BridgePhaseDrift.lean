/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewGramSums
public import Wits.Variation





public import Wits.FineWeight

public import Wits.FineWeight
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxConclusions
public import Wits.FineWeight
public import Wits.V13FiniteLog
public import Wits.Variation



/- Source module: V14BridgeCoreMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- A uniform density floor covering the middle of all eleven internal cells.
    Only a short interval in each cell will be used. -/
theorem density_floor {x : ℝ} (hx : |x| ≤ 37) : 1e-14 ≤ dens classical x := by
  have h : dens classical 37 ∈ Icc (1e-14:ℝ) 1 := by
    apply density_window 27 0.38 0.38 <;>
      norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  apply h.1.trans
  rw [density_identity,density_identity]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))) (by have := classical.hs; positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2

def middle (a b : ℝ) := Icc ((a+b)/2-0.1) ((a+b)/2+0.1)

theorem mass_middle {a b : ℝ} (hc : |(a+b)/2| ≤ 36.9) :
    2e-15 ≤ classical.source.real (middle a b) := by
  have hm : MeasurableSet (middle a b) := measurableSet_Icc
  have hi : Integrable ((middle a b).indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator hm
  obtain ⟨hf,he⟩ := Gain.to_density (p := classical) hi
  have h : (fun x => dens classical x * (middle a b).indicator (fun _ => (1:ℝ)) x) =
      (middle a b).indicator (dens classical) := by
    funext x;by_cases hh : x ∈ middle a b <;> simp [hh]
  rw [h] at hf he
  rw [integral_indicator hm,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [← he]
  have hk : IntegrableOn (fun _ => (1e-14:ℝ)) (middle a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine le_trans ?_ (setIntegral_mono_on hk ((integrable_indicator_iff hm).mp hf) hm ?_)
  · rw [setIntegral_const,smul_eq_mul,middle,Real.volume_real_Icc,
      max_eq_left (by linarith)]
    linarith
  intro x hx
  apply density_floor
  rw [abs_le] at hc ⊢
  change (a+b)/2-0.1 ≤ x ∧ x ≤ (a+b)/2+0.1 at hx
  constructor <;> linarith

end Wits.Gaussian.V14.Inward.Reach
end
end

/- Source module: V14BridgeCoreProbe_M -/
@[expose] public section

/-! ### V14BridgeCoreProbe -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {a b A : ℝ} {T P : ℝ → ℝ}

def slope (T : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, DifferentiableAt ℝ T x ∧ |deriv T x| ≤ 0.042

theorem slope.diff (h : slope T a b) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    |T x - T y| ≤ 0.042 * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le (f:=T) (C:=0.042)
      (fun z hz => (h z hz).1) (fun z hz => by rw [Real.norm_eq_abs];exact (h z hz).2) hy hx

def cellError (T P : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in Ioc a b, (T x-P x)^2 ∂classical.source

theorem cell_integrable (ht : T ∈ classical.canonical) (hp : Continuous P) :
    IntegrableOn (fun x => (T x-P x)^2) (Ioc a b) classical.source := by
  have hu := (signal_moment classical.source_moment.1 ht.1).1.integrableOn (s:=Ioc a b)
  have hv : IntegrableOn (fun x => P x ^ 2) (Ioc a b) classical.source :=
    (hp.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply ((hu.add hv).const_mul 2).mono' ((ht.1.sig.sub hp.measurable).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply]
  try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  linarith only [sq_nonneg (T x+P x)]

theorem probe (ht : T ∈ classical.canonical) (hp : Continuous P)
    (hw : 0.2 < b-a) (hc : |(a+b)/2| ≤ 36.9)
    (he : cellError T P a b ≤ (3.65e-10:ℝ)^2) :
    ∃ y ∈ middle a b, |T y-P y| < 0.01 := by
  have sub : middle a b ⊆ Ioc a b := by
    intro x hx
    rcases hx with ⟨h,h'⟩
    exact ⟨by linarith, by linarith⟩
  by_contra! hn
  have hi := cell_integrable (a:=a) (b:=b) ht hp
  have h0 : IntegrableOn (fun _ => (0.01:ℝ)^2) (middle a b) classical.source :=
    (integrable_const _).integrableOn
  have h1 := setIntegral_mono_on h0 (hi.mono_set sub) (show MeasurableSet (middle a b) from measurableSet_Icc)
    (fun x hx => by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.01) (hn x hx) 2)
  have h2 := integral_mono_measure (Measure.restrict_mono sub le_rfl)
    (Filter.Eventually.of_forall fun x => sq_nonneg _) hi
  rw [setIntegral_const,smul_eq_mul] at h1
  unfold cellError at he
  linarith only [h1,h2,he,mass_middle hc]

/-- No integration or tabulation of the polynomial on subintervals is
    needed once its envelope, the slope and the one cell norm are known. -/
theorem uniform_interior (ht : T ∈ classical.canonical) (hp : Continuous P)
    (hw : 0.2 < b-a) (hb : b-a ≤ 8.5) (hc : |(a+b)/2| ≤ 36.9)
    (hs : slope T a b) (he : cellError T P a b ≤ (3.65e-10:ℝ)^2)
    (hA : ∀ y ∈ middle a b, |P y-A| ≤ 0.168) :
    ∀ x ∈ Ioo a b, |T x-T ((a+b)/2)| ≤ 0.179 ∧ |T x-A| < 0.361 := by
  obtain ⟨y,hy,hy'⟩ := probe ht hp hw hc he
  have hm : (a+b)/2 ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have hi : y ∈ Ioo a b := ⟨by linarith only [hy.1,hw],by linarith only [hy.2,hw]⟩
  intro x hx
  have hm' : |x-(a+b)/2| ≤ 4.25 := by
    rw [abs_le]; constructor <;> linarith only [hb,hx.1,hx.2]
  have hu : |x-y| ≤ 4.35 := by
    rw [abs_le];constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hb]
  constructor
  · exact (hs.diff hx hm).trans (by linarith only [hm'])
  · apply lt_of_le_of_lt (abs_sub_le _ (T y) _)
    linarith only [hs.diff hx hi,hu,hy',hA y hy,abs_sub_le (T y) (P y) A]

end Wits.Gaussian.V14.Inward.Reach
end
end

/-! ### V14BridgeCoreRatio -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
variable {r m : ℝ}

theorem tail_indicator (r : ℝ) :
    Integrable ((Ici r).indicator (dens classical)) ∧
    (∫ x, (Ici r).indicator (dens classical) x) = classical.source.real (Ici r) := by
  have hi : Integrable ((Ici r).indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator measurableSet_Ici
  obtain ⟨hf,he⟩ := Gain.to_density (p := classical) hi
  have h : (fun x => dens classical x * (Ici r).indicator (fun _ => (1:ℝ)) x) =
      (Ici r).indicator (dens classical) := by
    funext x;by_cases hh : x ∈ Ici r <;> simp [hh]
  rw [h] at hf he
  rw [show (∫ x, (Ici r).indicator (fun _ => (1:ℝ)) x ∂classical.source)
    = classical.source.real (Ici r) by rw [integral_indicator measurableSet_Ici,
      setIntegral_const,smul_eq_mul,mul_one]] at he
  exact ⟨hf,he⟩

/-- Translating the right tail to the left gives a lower bound for the
    mass ratio without evaluating either extreme Gaussian probability. -/
theorem shift_ratio {c : ℝ} (h : c ≤ r) :
    (Real.exp ((r^2-c^2)/50)-1) * classical.source.real (Ici r) ≤
      classical.source.real (Ico c r) := by
  let B := Real.exp ((r^2-c^2)/50)
  have ht : B * classical.source.real (Ici r) ≤ classical.source.real (Ici c) := by
    rw [← (tail_indicator c).2,← (tail_indicator r).2,←integral_const_mul,
      ←integral_add_right_eq_self (fun x => B*(Ici r).indicator (dens classical) x) (r-c)]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg
      (Real.exp_pos _).le (indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg ..) _))
      (tail_indicator c).1 ?_
    filter_upwards with x
    by_cases hx : c ≤ x
    · have hh : x + (r-c) ∈ Ici r := by rw [mem_Ici];linarith
      rw [indicator_of_mem hh,indicator_of_mem (show x ∈ Ici c from hx),
        density_identity,density_identity,show classical.σ = 5 by rfl,mul_left_comm,
        show B = Real.exp ((r^2-c^2)/50) by rfl,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)]
    · have hh : x + (r-c) ∉ Ici r := by rw [mem_Ici];linarith
      rw [indicator_of_notMem hh,indicator_of_notMem (show x ∉ Ici c from hx),mul_zero]
  rw [←Set.Ico_union_Ici_eq_Ici h,measureReal_union (show Disjoint (Ico c r) (Ici r) from disjoint_left.mpr fun _ hx hy =>
    not_le.mpr hx.2 hy) measurableSet_Ici] at ht
  change (B-1)*_ ≤ _
  linarith only [ht]

def Ratio (r : ℝ) (n : ℕ) :=
  (n:ℝ)*classical.source.real (Ici r) ≤ classical.source.real (Ico 40.4 r)

theorem ratio_lo (hr : 48.5 ≤ r) : Ratio r 1750000 := by
  refine le_trans ?_ (shift_ratio (c:=40.4) (by linarith : (40.4:ℝ) ≤ r))
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have h := (exp_window (z:=14.4018) 14 (x:=0.401) (y:=1)
    (by norm_num) le_rfl (by norm_num) (by norm_num)).1
  have e := h.trans (Real.exp_le_exp.mpr (show 14.4018 ≤ (r^2-40.4^2)/50 by
    linarith only [pow_le_pow_left₀ (by norm_num) hr 2]))
  have hb : (1750001:ℝ) ≤ lowExp 14 0.401 := by norm_num [lowExp]
  push_cast; linarith only [hb,e]

theorem ratio_hi (hr : 49.05 ≤ r) : Ratio r 5200000 := by
  refine le_trans ?_ (shift_ratio (c:=40.4) (by linarith : (40.4:ℝ) ≤ r))
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have h := (exp_window (z:=15.47485) 15 (x:=0.474) (y:=1)
    (by norm_num) le_rfl (by norm_num) (by norm_num)).1
  have e := h.trans (Real.exp_le_exp.mpr (show 15.47485 ≤ (r^2-40.4^2)/50 by
    linarith only [pow_le_pow_left₀ (by norm_num) hr 2]))
  have hb : (5200001:ℝ) ≤ lowExp 15 0.474 := by norm_num [lowExp]
  push_cast; linarith only [hb,e]

end Wits.Gaussian.V14.Inward.Reach
end
end
end

/- Source module: V14BridgeV14RowCurvature -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

theorem fit_cont (ht : T ∈ classical.canonical) : Continuous (classical.fit T) := by
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact post_cont _

theorem kernel_abs {D z : ℝ} (h : |D| ≤ 2*|z|+54) :
    |2+4*z*D+(z^2-1)*D^2| ≤ 3134+3252*z^2+112*z^4 := by
  have h1 : |4*z*D| ≤ 108+116*z^2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*|z|)).trans
    linarith only [sq_nonneg (|z|-1),sq_abs z]
  have h2 : |(z^2-1)*D^2| ≤ (z^2+1)*major 54 z := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg D)]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [sq_nonneg z],by linarith⟩)
      (major_bound (by norm_num) h) (sq_nonneg _) (by positivity)
  unfold major at h2
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1],
    by linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2]⟩

/-- Both signs are controlled. The upper estimate alone would suffice. -/
theorem risk_curvature (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) :
    |deriv (deriv (R (classical.fit T))) u| ≤ 6722 := by
  obtain ⟨hi,he⟩ := Central.second_formula (fit_cont ht) (by norm_num : (0:ℝ) ≤ 8)
    (fun y => (posterior ht y).2.2.2) u
  have i2 := (noise_int 2).const_mul (3252:ℝ)
  have i4 := (noise_int 4).const_mul (112:ℝ)
  have ia : Integrable (fun z => 3134+3252*z^2) noise := (integrable_const _).add i2
  rw [he.deriv]
  apply (abs_integral_le_integral_abs ..).trans
  apply (integral_mono hi.abs (ia.add i4) (fun z => ?_)).trans
  · change (∫ z, 3134+3252*z^2+112*z^4 ∂noise) ≤ 6722
    have h2 : (∫ z, z^2 ∂noise) = 1 := unit_second.2
    rw [integral_add ia i4,integral_add (integrable_const _) i2,
        integral_const,probReal_univ,one_smul,integral_const_mul,
        integral_const_mul,h2,noise_four]
    norm_num
  simp only [Pi.add_apply,Central.second,add_sub_cancel_left]
  exact kernel_abs (by linarith only [residual ht u z,hu])

theorem half_bound (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) :
    |classical.k^2 + deriv (deriv (R (classical.fit T))) u / 2| < 4000 := by
  have h := abs_le.mp (risk_curvature ht hu)
  rw [show classical.k^2 = 0.04 by norm_num [classical]]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem upper_row (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) (hy : |T y| ≤ 46) :
    row 0.04 (R (classical.fit T)) y u - row 0.04 (R (classical.fit T)) y (T y)
      ≤ 4000*|u-T y|^2 := by
  let Q := R (classical.fit T)
  let j := fun v => -row 0.04 Q y v
  let g := fun v => -(0.04*(2*(v-y)) + deriv Q v)
  have ha (v) : AnalyticAt ℝ Q v := risk_analytic (fit_cont ht)
    (by norm_num : (0:ℝ) ≤ 8) (fun t => (posterior ht t).2.2.2) v
  have dj (v) : HasDerivAt j (g v) v := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' v).sub_const y).pow 2).const_mul (0.04:ℝ) |>.add
      (ha v).differentiableAt.hasDerivAt).neg) (Eq.symm ?_)
    unfold g;ring
  have eq : deriv j = g := funext (fun v => (dj v).deriv)
  have dg (v) : HasDerivAt (deriv j) (-(0.08+deriv (deriv Q) v)) v := by
    rw [eq]
    convert (((((hasDerivAt_id' v).sub_const y).const_mul 2).const_mul (0.04:ℝ)).add
      (ha v).deriv.differentiableAt.hasDerivAt).neg using 1
    ring
  have hh : Opt 0.04 Q y (T y) := by
    rw [← show classical.k^2 = 0.04 by norm_num [classical]];exact best ht y
  have hd : |deriv j (T y)| ≤ 0 := by
    rw [eq];unfold g
    rw [stationary hh (ha (T y)).differentiableAt.hasDerivAt,neg_zero,abs_zero]
  have h (t) (ht' : t ∈ Icc (0:ℝ) 1) :
      -8000 ≤ deriv (deriv j) (T y+t*(u-T y)) := by
    have h1 := mul_le_mul_of_nonneg_left hu ht'.1
    have h2 := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht'.2)
    have hb : |T y+t*(u-T y)| ≤ 46 := by
      rw [show T y+t*(u-T y) = t*u+(1-t)*T y by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ht'.1,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
      linarith only [h1,h2]
    rw [(dg _).deriv]
    unfold Q
    linarith only [(abs_le.mp (risk_curvature ht hb)).2]
  have hp := Variation.phase (s := u) (c := -8000)
    (fun t ht' => ⟨(dj _).differentiableAt,(dg _).differentiableAt,h t ht'⟩) hd
  unfold j Q at hp
  linarith only [hp]

theorem shifted (ht : T ∈ classical.canonical) (hu : |I94 x| ≤ 46) (hy : |T y| ≤ 46)
    (hs : x ≠ y → |I94 x-T x| ≤ 10) :
    row (classical.k^2) (R (classical.fit T)) x (I94 x) -
      row (classical.k^2) (R (classical.fit T)) x (T x) ≤
      4000*(I94 x-T y)^2 + 0.8*|x-y| := by
  have hm := best ht y
  rw [show classical.k^2 = 0.04 by norm_num [classical]] at hm ⊢
  simpa only [sq_abs] using shifted_row hm (upper_row ht hu hy) hs
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeV14ActionTails -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

theorem integrate {F : ℝ → ℝ} {a b : ℝ} (hf : Integrable F classical.source)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ x, F x ≤ a*x^2+b) :
    (∫ x in outside, F x ∂classical.source) ≤ a*1.6e-19 + b*6e-23 := by
  have h1 := (classical.source_moment.1.const_mul a).integrableOn (s := outside)
  have h2 : IntegrableOn (fun _ => b) outside classical.source := (integrable_const _).integrableOn
  have hm := integral_mono (hf.integrableOn (s := outside)) (h1.add h2) h
  apply hm.trans
  change (∫ x in outside, a*x^2+b ∂classical.source) ≤ _
  rw [integral_add h1 h2,integral_const_mul,setIntegral_const,smul_eq_mul,mul_comm _ b]
  exact add_le_add (mul_le_mul_of_nonneg_left tail_numbers.2.le ha)
    (mul_le_mul_of_nonneg_left tail_numbers.1.le hb)

theorem cross_tail (ht : T ∈ classical.canonical) :
    (∫ x in outside, row (classical.k^2) (R (classical.fit T)) x (I94 x)
      ∂classical.source) < 6e-19 := by
  have hr (x) : R (classical.fit T) (I94 x) ≤ (2+84)^2 := by
    rw [← major_mean]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (major_integrable 84)
    filter_upwards with z
    exact major_bound (by norm_num : (0:ℝ) ≤ 84)
      (show |I94 x-classical.fit T (I94 x+z)| ≤ 2*|z|+84 by
        linarith only [residual ht (I94 x) z,reference_bound x])
  apply lt_of_le_of_lt (integrate (row_int (feasible_cross ht) (classical.k^2))
    (by norm_num : (0:ℝ) ≤ 0.08) (by norm_num : (0:ℝ) ≤ 7900) _) (by norm_num)
  intro x
  have hh := pow_le_pow_left₀ (abs_nonneg _) (reference_bound x) 2
  rw [sq_abs] at hh
  rw [row,show classical.k^2 = 0.04 by norm_num [classical]]
  linarith only [hr x,hh,sq_nonneg (I94 x+x)]

theorem signal_tail (ht : T ∈ classical.canonical) :
    (∫ x in outside, T x^2 ∂classical.source) < (1e-9)^2 :=
  lt_of_le_of_lt (integrate (signal_moment classical.source_moment.1 ht.1).1
    (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 200)
    (fun x => (signal_and_risk ht x).1)) (by norm_num)

theorem bound_mask {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {I : Set Ω} {a : ℝ} (hm : Measurable F) (hi : MeasurableSet I)
    (hf : Integrable (fun x => F x^2) μ)
    (hb : (∫ x in I, F x ^ 2 ∂μ) ≤ a^2) : Bound μ (I.indicator F) a := by
  have he : (fun x => (I.indicator F x)^2) = I.indicator (fun x => F x^2) := by
    funext x;by_cases h : x ∈ I <;> simp [h]
  refine ⟨hm.indicator hi,?_,?_⟩
  · rw [he];exact hf.indicator hi
  rw [he,integral_indicator hi]
  exact hb

theorem first_tail (ht : T ∈ classical.canonical) :
    Bound classical.source (outside.indicator (firstError T)) 1.42e-9 := by
  have hi : MemLp I94 2 classical.source :=
    (memLp_two_iff_integrable_sq reference_meas.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 (reference_feasible classical)).1
  have hj : MemLp T 2 classical.source :=
    (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 ht.1).1
  have hk : Integrable (fun x => (firstError T x)^2) classical.source :=
    (memLp_two_iff_integrable_sq (hi.sub hj).aestronglyMeasurable).mp (hi.sub hj)
  apply bound_mask (reference_meas.sub ht.1.sig) outside_meas hk
  apply le_trans (integrate hk (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) ≤ 11952) _)
    (by norm_num)
  intro x
  have hh := pow_le_pow_left₀ (abs_nonneg _) (reference_bound x) 2
  rw [sq_abs] at hh
  unfold firstError
  linarith only [hh,(signal_and_risk ht x).1,sq_nonneg (I94 x + T x)]

def pairs : Set (ℝ × ℝ) := Prod.fst ⁻¹' outside
def compare (T g : ℝ → ℝ) (w : ℝ × ℝ) :=
  executed T (classical.fit T) w - executed I94 g w

theorem second_moment (ht : T ∈ classical.canonical)
    {g : ℝ → ℝ} (hg : Admissible classical.source I94 g) :
    Integrable (fun w => compare T g w ^ 2) law := by
  have h1 := (classical.energy_integral ht.1).1
  have h2 := (classical.energy_integral hg).1
  apply ((h1.add h2).const_mul (6/classical.k^2+4)).mono'
  · have hs := ht.1.sig
    have hh := ht.1.recv
    have hr := hg.recv
    have hi := hg.sig
    unfold compare executed
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (classical.energy_comparison T
    (classical.fit T) I94 g w)

theorem by_source {F : ℝ × ℝ → ℝ} (hi : Integrable F law) :
    (∫ w in pairs, F w ∂law) =
      ∫ x in outside, (∫ z, F (x,z) ∂noise) ∂classical.source := by
  have hm : MeasurableSet pairs := measurable_fst outside_meas
  rw [← integral_indicator hm,← integral_indicator outside_meas,Reference.law,integral_prod _ (hi.indicator hm)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ outside
  · simp [pairs,h]
  simp [pairs,h]

theorem second_tail {g : ℝ → ℝ} {B a : ℝ} (ht : T ∈ classical.canonical)
    (hg : Admissible classical.source I94 g) (hb : 0 ≤ B)
    (hB : ∀ x z, |g (I94 x+z)| ≤ 2*|z|+B)
    (ha : 16.16*1.6e-19 + (816+2*(2+B)^2)*6e-23 ≤ a^2) :
    Bound law (pairs.indicator (compare T g)) a := by
  have hm : Measurable (compare T g) := by
    have hs := ht.1.sig
    have hh := ht.1.recv
    have hr := hg.recv
    have hi := hg.sig
    unfold compare executed
    fun_prop
  have hi := second_moment ht hg
  apply bound_mask hm (show MeasurableSet pairs from measurable_fst outside_meas) hi
  rw [by_source hi]
  apply le_trans _ ha
  apply integrate hi.integral_prod_left (by norm_num) (by positivity)
  intro x
  have hj : Integrable (fun z => (T x - classical.fit T (T x+z))^2) noise := by
    letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
    exact R_integrable (post_cont _) (by norm_num : (0:ℝ) ≤ 8)
      (fun y => (posterior ht y).2.2.2) _
  have hk : Integrable (major B) noise := major_integrable B
  have hl := ((hj.const_mul (4:ℝ)).add (integrable_const (4*T x^2))).add (hk.const_mul 2)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hl ?_) ?_
  · filter_upwards with z
    change (classical.fit T (T x+z)-g (I94 x+z))^2 ≤
      4*(T x-classical.fit T (T x+z))^2+4*T x^2+2*major B z
    linarith only [major_bound hb (hB x z),sq_nonneg (2*T x-classical.fit T (T x+z)),
      sq_nonneg (classical.fit T (T x+z)+g (I94 x+z))]
  change (∫ z, 4*(T x-classical.fit T (T x+z))^2+4*T x^2+2*major B z ∂noise) ≤ _
  have he : (∫ z, major B z ∂noise) = (2+B)^2 := major_mean B
  have hsum : Integrable (fun z => 4*(T x-classical.fit T (T x+z))^2+4*T x^2) noise :=
    (hj.const_mul _).add (integrable_const _)
  rw [integral_add hsum (hk.const_mul _),
    integral_add (hj.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_const_mul,he]
  change 4*R (classical.fit T) (T x)+4*T x^2+2*(2+B)^2 ≤ _
  linarith only [(signal_and_risk ht x).1,(signal_and_risk ht x).2]

theorem actual_tail (ht : T ∈ classical.canonical) :
    Bound law (pairs.indicator (secondError T (classical.fit T))) 1.86e-9 :=
  second_tail ht (reference_feasible classical) (by norm_num : (0:ℝ) ≤ 76)
    (fun x z => (fitted_bound _).trans (by linarith [abs_nonneg z])) (by norm_num)

theorem moving_tail (ht : T ∈ classical.canonical) :
    Bound law (pairs.indicator (compare T (classical.fit T))) 2.41e-9 := by
  apply second_tail ht (feasible_cross ht) (by norm_num : (0:ℝ) ≤ 160) _ (by norm_num)
  intro x z
  exact (posterior ht _).2.2.2.trans (by linarith only [reference_bound x,abs_add_le (I94 x) z])
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixStripMoments -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

open Central
theorem signs (i : Fin 6) :
    0 < width i ∧ width i < cut i ∧ 0 < highD i := by
  fin_cases i <;> norm_num [cut,width,highD,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]

def bill (d : Fin 6 → ℝ) (j : ℕ) := 2 * ∑ i : Fin 6, d i * (width i)^(j+1)
def rounded (j : ℕ) := bill (fun i => dens classical (cut i - width i)) j
theorem table (j : ℕ) : rounded j ∈ Icc (bill lowD j) (bill highD j) :=
  ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
     mul_le_mul_of_nonneg_right (density_checks i).1 (pow_nonneg (signs i).1.le _))) (by norm_num),
   mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
     mul_le_mul_of_nonneg_right (density_checks i).2 (pow_nonneg (signs i).1.le _))) (by norm_num)⟩

/-- Replacing the unrounded input by the displayed ceilings increases
the three budgets beyond the published intermediate thresholds. -/
theorem audit_widths :
    1.57e-10 < rounded 0 ∧ 1.63e-19 < rounded 1 ∧ 2.01e-27 < rounded 2 ∧
    bill highD 0 < 1.59e-10 ∧ bill highD 1 < 1.67e-19 ∧ bill highD 2 < 2.09e-27 := by
  refine ⟨lt_of_lt_of_le ?_ (table 0).1,lt_of_lt_of_le ?_ (table 1).1,
    lt_of_lt_of_le ?_ (table 2).1,?_,?_,?_⟩ <;>
    norm_num [bill,Fin.sum_univ_succ,width,lowD,highD,Matrix.cons_val]

theorem high_on {i : Fin 6} (h : cut i-width i ≤ |x|) : dens classical x ≤ highD i := by
  apply le_trans _ (density_checks i).2
  rw [Wits.Gaussian.V14.density_identity,Wits.Gaussian.V14.density_identity]
  apply mul_le_mul_of_nonneg_left _ (by have := classical.hs;positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply neg_le_neg
  simpa only [sq_abs] using pow_le_pow_left₀ (sub_nonneg.mpr (signs i).2.1.le) h 2

/-- A cover by the twelve intervals. No disjointness or lower bound on
their lengths is required. The displacement is zero away from this cover. -/
structure Cover (Y : ℝ → ℝ) (D : Bool → Fin 6 → Set ℝ) : Prop where
  meas : Measurable Y
  sets : ∀ s i, MeasurableSet (D s i)
  finite : ∀ s i, volume (D s i) ≠ ⊤
  lengths : ∀ s i, volume.real (D s i) ≤ width i
  location : ∀ s i x, x ∈ D s i → cut i-width i ≤ |x|
  moves : ∀ x, x ≠ Y x → ∃ s i, x ∈ D s i ∧ |x-Y x| ≤ width i

variable {Y : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ}
theorem Cover.cost (H : Cover Y D) (s : Bool) (i : Fin 6) :
    classical.source.real (D s i) ≤ highD i * width i := by
  let S := D s i
  have hf : Integrable (S.indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator (H.sets s i)
  obtain ⟨hi,he⟩ := Gain.to_density (p := classical) hf
  have h : (fun x => dens classical x * S.indicator (fun _ => (1:ℝ)) x) =
      S.indicator (dens classical) := by
    funext x;by_cases h : x ∈ S <;> simp [h]
  rw [h] at hi he
  rw [integral_indicator (H.sets s i),integral_indicator (H.sets s i),
    setIntegral_const,smul_eq_mul,mul_one] at he
  rw [← he]
  have hk : IntegrableOn (fun _ => highD i) S :=
    integrableOn_const (ne_of_lt ((lt_top_iff_ne_top.mpr (H.finite s i))))
  apply (setIntegral_mono_on ((integrable_indicator_iff (H.sets s i)).mp hi) hk
    (H.sets s i) (fun x hx => high_on (H.location s i x hx))).trans
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (H.lengths s i) (signs i).2.2.le

def moved (Y : ℝ → ℝ) := {x | x ≠ Y x}
def power (Y : ℝ → ℝ) (j : ℕ) := (moved Y).indicator (fun x => |x-Y x|^j)
theorem Cover.moved_meas (H : Cover Y D) : MeasurableSet (moved Y) :=
  (measurableSet_eq_fun measurable_id H.meas).compl

theorem Cover.moments (H : Cover Y D) (j : ℕ) :
    Integrable (power Y j) classical.source ∧
    (∫ x, power Y j x ∂classical.source) ≤ bill highD j := by
  let f := fun s i => (D s i).indicator (fun _ => (width i)^j)
  let g := fun s x => ∑ i, f s i x
  have hf (s i) : Integrable (f s i) classical.source :=
    (integrable_const _).indicator (H.sets s i)
  have hg (s) : Integrable (g s) classical.source := integrable_finsetSum _ (fun i _ => hf s i)
  have hn (s i x) : 0 ≤ f s i x := indicator_nonneg (fun _ _ => pow_nonneg (signs i).1.le _) x
  have hg' (s x) : 0 ≤ g s x := Finset.sum_nonneg fun i _ => hn s i x
  have hu (s) : (∫ x, g s x ∂classical.source) ≤ ∑ i, highD i * (width i)^(j+1) := by
    unfold g
    rw [integral_finsetSum _ (fun i _ => hf s i)]
    apply Finset.sum_le_sum
    intro i _
    unfold f
    rw [integral_indicator (H.sets s i),setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (H.cost s i) (pow_nonneg (signs i).1.le j)).trans
      (le_of_eq (by ring))
  have h (x) : power Y j x ≤ g false x + g true x := by
    by_cases h : x ∈ moved Y
    · obtain ⟨s,i,hx,hxi⟩ := H.moves x h
      have hl : power Y j x ≤ g s x := by
        rw [power,indicator_of_mem h]
        apply le_trans _ (Finset.single_le_sum (f := fun i => f s i x)
          (fun i _ => hn s i x) (Finset.mem_univ i))
        change |x-Y x|^j ≤ f s i x
        rw [show f s i x = (width i)^j from indicator_of_mem hx _]
        exact pow_le_pow_left₀ (abs_nonneg _) hxi _
      cases s
      · exact hl.trans (le_add_of_nonneg_right (hg' true x))
      exact hl.trans (le_add_of_nonneg_left (hg' false x))
    rw [power,indicator_of_notMem h]
    exact add_nonneg (hg' _ _) (hg' _ _)
  have hY := H.meas
  have hm : Measurable (power Y j) :=
    ((measurable_id.sub hY).abs.pow_const j).indicator H.moved_meas
  have hp : Integrable (power Y j) classical.source := by
    apply ((hg false).add (hg true)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    have hx : 0 ≤ power Y j x := indicator_nonneg (fun _ _ => by positivity) _
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact h x
  refine ⟨hp,?_⟩
  apply (integral_mono hp ((hg false).add (hg true)) h).trans
  change (∫ x, g false x + g true x ∂classical.source) ≤ _
  rw [integral_add (hg false) (hg true),bill,two_mul]
  exact add_le_add (hu false) (hu true)

theorem Cover.budgets (H : Cover Y D) :
    classical.source.real (moved Y) < 1.59e-10 ∧
    Integrable (fun x => |x-Y x|) classical.source ∧
    (∫ x, |x-Y x| ∂classical.source) < 1.67e-19 ∧
    (∫ x, (x-Y x)^2 ∂classical.source) < 2.09e-27 := by
  obtain ⟨_,_,_,h0,h1,h2⟩ := audit_widths
  have h := (H.moments 0).2.trans_lt h0
  unfold power at h
  simp only [pow_zero,integral_indicator H.moved_meas,setIntegral_const,smul_eq_mul,mul_one] at h
  have h' := H.moments 1
  have h'' := (H.moments 2).2.trans_lt h2
  have he : power Y 1 = (fun x => |x-Y x|) ∧ power Y 2 = (fun x => (x-Y x)^2) := by
    constructor <;> funext x <;> by_cases hx : x ∈ moved Y
    · rw [power,indicator_of_mem hx,pow_one]
    · rw [power,indicator_of_notMem hx,sub_eq_zero.mpr (not_ne_iff.mp hx),abs_zero]
    · rw [power,indicator_of_mem hx,sq_abs]
    · rw [power,indicator_of_notMem hx,sub_eq_zero.mpr (not_ne_iff.mp hx)];norm_num
  rw [he.1] at h'
  rw [he.2] at h''
  exact ⟨h,h'.1,h'.2.trans_lt h1,h''⟩
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixClassicalCenter -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

variable {Y : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ}
def mid := outsideᶜ
def aligned (T Y : ℝ → ℝ) := mid.indicator (fun x => I94 x - T (Y x))

/-- The hypotheses on the central branches. All probability
and moment estimates for the displacement itself follow from 'cover'. -/
structure Center (T Y : ℝ → ℝ) (D : Bool → Fin 6 → Set ℝ) : Prop where
  cover : Cover Y D
  close : rms classical.source (aligned T Y) ≤
    Real.sqrt 2.001*1.47e-9 + 0.04*Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source)
  ranges : ∀ᵐ x ∂classical.source, x ∈ mid →
    |I94 x| ≤ 46 ∧ |T (Y x)| ≤ 46 ∧ (x ≠ Y x →
    |I94 x-T x| ≤ 10 ∧ |T x-T (Y x)| ≤ 10 ∧
    R (classical.fit T) (T x) ≤ 1.5^2 ∧ R (classical.fit T) (T (Y x)) ≤ 1.5^2)

theorem mid_meas : MeasurableSet mid := outside_meas.compl

theorem Center.delta (H : Center T Y D) (ht : T ∈ classical.canonical) :
    Bound classical.source (aligned T Y) 2.1e-9 := by
  have hm : Measurable (aligned T Y) :=
    (reference_meas.sub (ht.1.sig.comp H.cover.meas)).indicator mid_meas
  have hi : Integrable (fun x => aligned T Y x ^ 2) classical.source := by
    apply (integrable_const (92^2:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [H.ranges] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    by_cases h : x ∈ mid
    · rw [aligned,indicator_of_mem h]
      exact (abs_sub _ _).trans (by linarith only [(hx h).1,(hx h).2.1])
    rw [aligned,indicator_of_notMem h,abs_zero];norm_num
  have h0 := H.cover.budgets.2.2.2
  have h1 : Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source) ≤ 4.6e-14 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h0]⟩
  have h2 : Real.sqrt 2.001 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h3 := H.close
  unfold rms at h3
  exact ⟨hm,hi,(Real.sqrt_le_iff.mp (show Real.sqrt
    (∫ x, aligned T Y x ^ 2 ∂classical.source) ≤ 2.1e-9 by linarith only [h1,h2,h3])).2⟩

theorem Center.cost (H : Center T Y D) (ht : T ∈ classical.canonical) :
    classical.cost I94 (classical.fit T)-classical.optimum ≤
      4000*(2.1e-9)^2 + 0.8*1.67e-19 + 6e-19 := by
  let f := fun x => row (classical.k^2) (R (classical.fit T)) x (I94 x)
  let g := fun x => row (classical.k^2) (R (classical.fit T)) x (T x)
  let q := fun x => 4000*aligned T Y x^2+0.8*|x-Y x|
  have hf : Integrable f classical.source := row_int (feasible_cross ht) _
  have hg : Integrable g classical.source := row_int ht.1 _
  have hd := H.delta ht
  obtain ⟨_,hy,h1,_⟩ := H.cover.budgets
  have hq : Integrable q classical.source := (hd.int.const_mul 4000).add (hy.const_mul 0.8)
  have h2 : (∫ x, f x - g x ∂classical.source) ≤
      ∫ x, q x + outside.indicator f x ∂classical.source := by
    apply integral_mono_ae (hf.sub hg) (hq.add (hf.indicator outside_meas))
    filter_upwards [H.ranges] with x hx
    change f x - g x ≤ q x + outside.indicator f x
    by_cases h : x ∈ outside
    · rw [indicator_of_mem h]
      have hg0 : 0 ≤ g x := add_nonneg (mul_nonneg classical.Kpos.le (sq_nonneg _)) (R_nn _ _)
      have hq0 : 0 ≤ q x := by unfold q;positivity
      linarith only [hg0,hq0]
    have hm : x ∈ mid := h
    rw [indicator_of_notMem h,add_zero]
    unfold q aligned
    rw [indicator_of_mem hm]
    exact shifted ht (hx hm).1 (hx hm).2.1 (fun h' => ((hx hm).2.2 h').1)
  have he : (∫ x, f x - g x ∂classical.source) =
      classical.cost I94 (classical.fit T) - classical.optimum := by
    rw [integral_sub hf hg,← ht.2.1,Parameters.cost,J_row (feasible_cross ht),J_row ht.1]
  rw [he,integral_add hq (hf.indicator outside_meas),integral_indicator outside_meas] at h2
  apply h2.trans
  apply add_le_add _ (cross_tail ht).le
  unfold q
  rw [integral_add (hd.int.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [h1,hd.sq]

theorem Center.observation (H : Center T Y D) (ht : T ∈ classical.canonical) :
    Bound Reference.law (obsDiff (classical.fit T)) 1.34e-7 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 := by
  have ha := feasible_cross ht
  have h0 := H.cost ht
  have hs : (∫ w, (obsDiff (classical.fit T) w)^2 ∂Reference.law) =
      classical.cost I94 (classical.fit T)-benchmark :=
    shared_projection classical.source_moment.1 ha _
  have he : (∫ w, (obsDiff (classical.fit T) w)^2 ∂Reference.law) < (1.34e-7)^2 := by
    linarith only [hs,h0,eq_6_4_left]
  have hm : Measurable (obsDiff (classical.fit T)) := by
    have hh := ha.recv
    have hd := (reference_feasible classical).recv
    have hi := ha.sig
    unfold obsDiff executed;fun_prop
  refine ⟨⟨hm,diffSq_int ha (reference_feasible classical),he.le⟩,?_⟩
  exact Real.sqrt_lt' (by norm_num) |>.mpr he

end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixAlignedTransport -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

open Central
variable {Y F : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ}

theorem ratio (hx : x ∈ mid) (hu : |u| ≤ 1.19e-4) :
    dens classical x ≤ 1.001 * dens classical (x+u) := by
  have hx' : |x| ≤ 49.4 := le_of_not_gt hx
  have hp := mul_le_mul hx' hu (abs_nonneg u) (by norm_num)
  rw [← abs_mul] at hp
  have h2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at h2
  have h : -x^2/(2*classical.σ^2) ≤ 0.00024 + -(x+u)^2/(2*classical.σ^2) := by
    rw [show classical.σ = 5 by rfl]
    linarith only [h2,(abs_le.mp hp).2]
  have e : Real.exp 0.00024 ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at he
  rw [Wits.Gaussian.V14.density_identity,Wits.Gaussian.V14.density_identity,mul_left_comm (1.001:ℝ)]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le))
    (by have := classical.hs;positivity)

/-- 'image i' is a destination interval. The inverse translation is
one-to-one on each destination and no two destinations overlap. -/
structure Translations (Y : ℝ → ℝ) (image : Fin 12 → Set ℝ) (step : Fin 12 → ℝ) : Prop where
  meas : ∀ i, MeasurableSet (image i)
  sep : ∀ i j x, x ∈ image i → x ∈ image j → i = j
  small : ∀ i, |step i| ≤ 1.19e-4
  shift : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ mid → x ≠ Y x →
    ∃ i, Y x = x + step i ∧ Y x ∈ image i

variable {image : Fin 12 → Set ℝ} {step : Fin 12 → ℝ}
theorem transfer (H : Translations Y image step)
    (hf : Integrable (fun x => F x ^ 2) classical.source)
    (hg : Integrable (fun x => (mid.indicator (F ∘ Y) x)^2) classical.source) :
    (∫ x, (mid.indicator (F ∘ Y) x)^2 ∂classical.source) ≤
      2.001 * ∫ x, F x ^ 2 ∂classical.source := by
  let f := fun x => dens classical x * F x ^ 2
  let b := fun i => (image i).indicator f
  let c := fun i x => b i (x + step i)
  obtain ⟨hi,he⟩ := Gain.to_density (p := classical) hf
  obtain ⟨hi',he'⟩ := Gain.to_density (p := classical) hg
  have hb (i) : Integrable (b i) := hi.indicator (H.meas i)
  have hc (i) : Integrable (c i) := (hb i).comp_add_right _
  have hf0 (x) : 0 ≤ f x := mul_nonneg (Fine.d_pos ..).le (sq_nonneg _)
  have h0 (i x) : 0 ≤ b i x := indicator_nonneg (fun x _ => hf0 x) _
  have hc0 (i x) : 0 ≤ c i x := h0 i _
  have HS : (∫ x, ∑ i, c i x) ≤ ∫ x, f x := by
    rw [integral_finsetSum _ (fun i _ => hc i)]
    have eq (i) : (∫ x, c i x) = ∫ x, b i x := integral_add_right_eq_self (b i) (step i)
    simp_rw [eq]
    rw [← integral_finsetSum _ (fun i _ => hb i)]
    apply integral_mono (integrable_finsetSum _ fun i _ => hb i) hi
    intro x
    change (∑ i, b i x) ≤ f x
    by_cases h : ∃ i, x ∈ image i
    · obtain ⟨i,h⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
        show b i x = f x from indicator_of_mem h _]
      exact fun j _ hn => indicator_of_notMem (fun hx => hn (H.sep j i x hx h)) _
    rw [Finset.sum_eq_zero (fun i _ => show b i x = 0 from
      indicator_of_notMem (fun hx => h ⟨i,hx⟩) _)]
    exact hf0 _
  rw [← he',← he]
  have hh : Integrable (fun x => ∑ i, c i x) := integrable_finsetSum _ (fun i _ => hc i)
  have hs : Integrable f := hi
  apply le_trans (integral_mono_ae hi' (hs.add (hh.const_mul 1.001)) _) _
  swap
  · change (∫ x, f x+1.001*(∑ i, c i x)) ≤ 2.001*(∫ x, f x)
    rw [integral_add hs (hh.const_mul _),integral_const_mul]
    linarith only [HS]
  filter_upwards [H.shift] with x hx
  change dens classical x * (mid.indicator (F ∘ Y) x)^2 ≤ f x + 1.001*(∑ i, c i x)
  have h0' : 0 ≤ ∑ i, c i x := Finset.sum_nonneg fun i _ => hc0 i x
  by_cases h : x ∈ mid
  · rw [indicator_of_mem h,Function.comp_apply]
    by_cases hn : x = Y x
    · rw [← hn]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨i,hy,hm⟩ := hx h hn
    rw [hy] at hm ⊢
    apply le_add_of_nonneg_of_le (hf0 _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j => c j x) (fun j _ => hc0 j x) (Finset.mem_univ i)) (by norm_num : (0:ℝ) ≤ 1.001))
    change _ ≤ 1.001 * b i (x+step i)
    rw [show b i (x+step i) = f (x+step i) from indicator_of_mem hm _]
    unfold f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratio h (H.small i)) (sq_nonneg _)
  rw [indicator_of_notMem h];simp only [zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact add_nonneg (hf0 _) (by positivity)

theorem rms_triangle {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {a b : ℝ} (hf : Bound μ f a) (hg : Bound μ g b)
    (ha : 0 < a) (hb : 0 ≤ b) :
    rms μ (fun x => f x + g x) ≤ a+b := by
  by_contra! h
  let e := (rms μ (fun x => f x + g x)-(a+b))/2
  have he : 0 < e := half_pos (sub_pos.mpr h)
  have h1 := hf.add (hg.weaken hb (le_add_of_nonneg_right he.le)) ha (by positivity)
  have h2 := h1.rms_le (by positivity)
  unfold e at h2
  linarith

end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixCutStrips -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

namespace Strips
def side (i : Fin 12) : Bool := decide (i.val < 6)
def level (i : Fin 12) : Fin 6 := ⟨i.val%6,Nat.mod_lt _ (by decide)⟩
def key (s : Bool) (i : Fin 6) : Fin 12 :=
  ⟨if s then i.val else i.val+6,by split <;> omega⟩
theorem key_round (i : Fin 12) : key (side i) (level i) = i := by
  fin_cases i <;> rfl
theorem level_key (s : Bool) (i : Fin 6) : level (key s i) = i := by
  cases s <;> fin_cases i <;> rfl
def center (i : Fin 12) := if side i then cut (level i) else -cut (level i)
def narrow (d : Fin 12 → ℝ) := ∀ i, |d i| ≤ width (level i)
def zone (i : Fin 12) := Icc (center i-0.001) (center i+0.001)
def band (d : Fin 12 → ℝ) (i : Fin 12) :=
  Ioo (min (center i) (center i+d i)) (max (center i) (center i+d i))
def patch (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) := band d (key s i)
def align (d : Fin 12 → ℝ) (x : ℝ) :=
  x + ∑ i, (band d i).indicator (fun _ => d i) x

theorem cut_range (i : Fin 6) : 3 < cut i ∧ cut i < 41 ∧ width i ≤ 1.19e-4 := by
  fin_cases i <;> norm_num [cut,width,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]

theorem cut_dist (i j : Fin 6) : i = j ∨ cut i+1 < cut j ∨ cut j+1 < cut i := by
  fin_cases i <;> fin_cases j <;> norm_num [cut,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]

theorem near (i : Fin 12) (hx : x ∈ zone i) :
    (side i = true ∧ 0 < x ∨ side i = false ∧ x < 0) ∧
    |x| ∈ Icc (cut (level i)-0.001) (cut (level i)+0.001) ∧ x ∈ mid := by
  have h := (cut_range (level i))
  rw [zone,mem_Icc,center] at hx
  change _ ∧ _ ∧ ¬ 49.4 < |x|
  cases hs : side i
  · simp only [hs,Bool.false_eq_true,if_false] at hx
    have h₀ : x < 0 := by linarith [hx.2,h.1]
    rw [abs_of_neg h₀]
    exact ⟨Or.inr ⟨rfl,h₀⟩,⟨by linarith [hx.2],by linarith [hx.1]⟩,by linarith [hx.1,h.2.1]⟩
  · simp only [hs,if_true] at hx
    have h₀ : 0 < x := by linarith [hx.1,h.1]
    rw [abs_of_pos h₀]
    exact ⟨Or.inl ⟨rfl,h₀⟩,hx,by linarith [hx.2,h.2.1]⟩

theorem separate (i j : Fin 12) (x : ℝ) (hx : x ∈ zone i) (hy : x ∈ zone j) : i = j := by
  obtain ⟨ha,⟨hb,hc⟩,_⟩ := near i hx
  obtain ⟨hd,⟨he,hf⟩,_⟩ := near j hy
  have hs : side i = side j := by
    rcases ha with ⟨hi,hx⟩|⟨hi,hx⟩ <;> rcases hd with ⟨hj,hy⟩|⟨hj,hy⟩ <;>
      first | exact hi.trans hj.symm | linarith only [hx,hy]
  have hl : level i = level j := by
    rcases cut_dist (level i) (level j) with heq|h|h
    · exact heq
    · linarith
    · linarith
  exact (key_round i).symm.trans ((congrArg₂ key hs hl).trans (key_round j))

variable {d : Fin 12 → ℝ} {k : Fin 12}
theorem band_cases (hx : x ∈ band d k) :
    center k < x ∧ x < center k+d k ∨ center k+d k < x ∧ x < center k := by
  rw [band,mem_Ioo] at hx
  rcases le_total (center k) (center k+d k) with h|h
  · rw [min_eq_left h,max_eq_right h] at hx
    exact Or.inl hx
  rw [min_eq_right h,max_eq_left h] at hx
  exact Or.inr hx

theorem nearby (hd : narrow d) (hx : x ∈ band d k) :
    x ∈ zone k ∧ x+d k ∈ zone k ∧ x+d k ∉ band d k ∧
    (x < center k ∧ x+d k < center k ∨ center k < x ∧ center k < x+d k) := by
  obtain ⟨ha,hb⟩ := abs_le.mp ((hd k).trans (cut_range _).2.2)
  have hn : x+d k ∉ band d k := by
    intro hy
    rcases band_cases hx with ⟨hc,he⟩|⟨hc,he⟩ <;>
      rcases band_cases hy with ⟨hf,hg⟩|⟨hf,hg⟩ <;> linarith
  rcases band_cases hx with ⟨hc,he⟩|⟨hc,he⟩
  · exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,hn,Or.inr ⟨hc,by linarith⟩⟩
  · exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,hn,Or.inl ⟨he,by linarith⟩⟩

end Strips

end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeSixChebControl -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

private theorem sin_factor (n : ℕ) (x : ℝ) : |Real.sin (n*x)| ≤ n*|Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

private theorem cos_pair (x y : ℝ) :
    |Real.cos x - Real.cos y| = 2*|Real.sin ((x+y)/2)| * |Real.sin ((x-y)/2)| := by
  have h : Real.cos x - Real.cos y = -2*Real.sin ((x+y)/2)*Real.sin ((x-y)/2) := by
    have h₁ := Real.cos_add ((x+y)/2) ((x-y)/2)
    have h₂ := Real.cos_sub ((x+y)/2) ((x-y)/2)
    rw [show (x+y)/2+(x-y)/2 = x by ring] at h₁
    rw [show (x+y)/2-(x-y)/2 = y by ring] at h₂
    linarith
  rw [h,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem cheb_basis (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Real.cos (n*Real.arccos x)-Real.cos (n*Real.arccos y)| ≤ (n:ℝ)^2*|x-y| := by
  let u := Real.arccos x
  let v := Real.arccos y
  have he : |x-y| = 2*|Real.sin ((u+v)/2)| * |Real.sin ((u-v)/2)| := by
    simpa only [u,v,Real.cos_arccos hx.1 hx.2,Real.cos_arccos hy.1 hy.2] using cos_pair u v
  change |Real.cos (n*u)-Real.cos (n*v)| ≤ _
  rw [cos_pair,he,← mul_add,← mul_sub,mul_div_assoc,mul_div_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (sin_factor n ((u+v)/2)) (by norm_num : (0:ℝ) ≤ 2))
    (sin_factor n ((u-v)/2)) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

def charge : ℕ → List ℝ → ℝ
| _, [] => 0
| j, a::as => |a| * (j:ℝ)^2 + charge (j+1) as

theorem cheb_change (cs : List ℝ) (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |cheb n cs x-cheb n cs y| ≤ charge n cs * |x-y| := by
  induction cs generalizing n with
  | nil => simp [cheb,charge]
  | cons a cs ih =>
    rw [cheb,cheb,charge,add_mul,add_sub_add_comm,←mul_sub, mul_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (cheb_basis n hx hy) (abs_nonneg _)) (ih _)

def safePiece (c : Piece) :=
  c.1 < c.2.1 ∧ size c.2.2 ≤ 46 ∧ 2*charge 0 c.2.2 ≤ 0.04*(c.2.1-c.1)

theorem branch_change {c : Piece} (hc : safePiece c)
    (hx : x ∈ Icc c.1 c.2.1) (hy : y ∈ Icc c.1 c.2.1) :
    |branch c x - branch c y| ≤ 0.04 * |x-y| := by
  have hp := sub_pos.mpr hc.1
  have hh (w : ℝ) (hw : w ∈ Icc c.1 c.2.1) :
      (2*w-c.1-c.2.1)/(c.2.1-c.1) ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith [hw.1,hw.2]
  apply (cheb_change c.2.2 0 (hh x hx) (hh y hy)).trans
  rw [←sub_div,show 2*x-c.1-c.2.1-(2*y-c.1-c.2.1)=2*(x-y) by ring,
    abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2),←mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hc.2.2 (abs_nonneg (x-y))]

end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgePhaseData_M -/
@[expose] public section

/-! ### V14BridgePhaseData -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000
def arcScale : ℕ := 800000000000000000000

def cutZ : Fin 14 → ℤ := ![
  -39520000000000000000000,
  -32297330490771480672000,
  -25577677512590724224800,
  -19335072991225376508000,
  -13497853696644266336800,
  -7970888244359899940800,
  -2635699698814602672800,
  2635699698814625328000,
  7970888244359954555200,
  13497853696644348471200,
  19335072991225487465600,
  25577677512590866040800,
  32297330490771661380800,
  
 39520000000000000000000]
def cutRef (i : Fin 14) := (cutZ i:ℝ)/arcScale
def arcColumns : Fin 157 → List ℤ := ![
  [-39520000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-32297330547593681305600, 4227594799406632000, -56822203476000, -842249600, -2842400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-25577677563592943206400, 3920141054742445600, -51002222534400, -676849600, -3552800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-19335073035252613120000, 3650912443451008800, -44027238744000, -432780000, -2132000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-13497853731550997708800, 3431429424056016000, -34906729951200, -125150400, 1420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-7970888267984930406400, 3277533175201152000, -23625027623200, 61296000, 2842400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2635699710460605235200, 3199972083443062400, -11645999364800, 52632000, 3197600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2635699698814625328000, 3200000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7970888256052771225600, 3277546106962843200, 11692818091200, -68452000, 1420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [13497853719058264883200, 3431442008830930400, 22413915701600, -334142400, -710400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [19335073021960860467200, 3650925754592810400, 30735367317600, -704664800, -5684000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [25577677549321076736000, 3920155339210644800, 36730201458400, -999271200, -9236800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [32297330532202538598400, 4227610203149683200, 41430864428000, -1212501600, -12789600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [39520000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-35780134814778300825600, 4319989436598840000, -60026665948800, -819036800, -5684000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [108689242504328473600, 69929833548963200, 776544306400, -109266400, -649600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1846266680634803200, -2014370287132800, -184288176000, 28696800, 408800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-12277675668475200, -35764614694400, -17836967200, -2812800, -746400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2496554470245600, 5760552753600, 2275832800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-19202883938400, -1490724800, 48992000, 788000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-5655441328800, -21124230400, -15844800, 220800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [195282767200, 622431200, 852800, -280000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [11717248800, 65153600, -212800, 642400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-942249600, -5292000, -212800, 0, 497600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10509600, 0, 0, -247200, 248800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-28804594965938680627200, 4067040247811138400, -53948676281600, -768597600, -1420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [103891004696443788800, -3000771988432800, 78487333600, 4325600, 1044000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1464237822042103200, 219948267347200, -6549534400, -600800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11656516272260800, 728985381600, 34354400, -1362400, -372800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1667741914436000, -428124775200, 28492800, 0, 248800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2243999604800, 6696011200, -550400, 534400, -240000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-3268595795200, 1164422400, 337600, 192800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [71591218400, -48348000, 0, -466400, -372800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6474284000, -2358400, 337600, -448800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-331032000, 962400, 426400, -394400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-8793600, 463200, -275200, 0, -386400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-22335255277882408960000, 3777870976637116800, -47733406916000, -582629600, -1420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [99387761539240409600, -2419844910571200, 109820830400, 5672000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1132946677232961600, 182721503008000, -5313652000, 342400, -231200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10419327260221600, 662548645600, -64340000, 0, 212800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1098492946428800, -268900917600, 21192000, -250400, 346400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5067818525600, 2665444800, -212800, 0, 390400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1797961647200, 660521600, -390400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [18900076000, -19476800, 0, 469600, -275200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3303396000, -1100800, 0, -497600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-97934400, 216000, 0, 316800, 524000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-4752800, 0, 204000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-16309909721800920268800, 3530690072365242400, -40123111233600, -332359200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [96037364358468940800, -1601068974402400, 142474743200, 2245600, 613600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-854415720719384000, 157846739444800, -2457589600, 1033600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-9909819075635200, -193833431200, -194777600, -317600, -186400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [758540389317600, -150353256000, 14300000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7959278846400, 1266484800, 177600, 412800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-983911999200, 347543200, -355200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-835839200, -6148800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1638181600, -521600, 799200, -722400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-16264000, 0, 0, 239200, 168800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2188800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10649940354937511936000, 3337460611566364000, -30528671501600, -70962400, 2842400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [94163443039579084800, -683704276604000, 127429444800, -5208000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-597796848142958400, 158083160679200, 1999112000, 282400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11413338860300800, -1632675352800, -191713600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [564187058528800, -102340704800, -1288000, 257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10870959896000, 2734978400, 177600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-595434298400, 144155200, 0, 0, -177600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-6360815200, -1805600, 0, 0, -222400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [761065600, -411200, 0, -210400, -200000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10150400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-820000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-5254559182154404659200, 3212474589766377600, -18906687771200, 135481600, 3730400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [93600592896573260800, -85524326540000, 48628961600, -9073600, 164000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-318591346387581600, 182379541875200, 3837121600, -406400, -224000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-14714987801738400, -2003879032800, 132907200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [353672195708000, -169720934400, -15752000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [17304329492800, 4488770400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-387167570400, 156786400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10723396000, -3945600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [377213600, -201600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [14219200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-5769051934400, 3168683053304068000, -5769066457600, 218639200, 2400800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [93583444683164966400, 602391942400, -7720485600, -195200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-360643200, 198927179052800, -360632800, -650400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-16630813475942400, -290273600, 404724000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [433600, -240393915200, 454400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [21908361240000, 412800, -1042400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 285580800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-15734455200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -304000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [16459200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5254559170459113062400, 3212487378771777600, 7211357377600, 35660800, 1776000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [93600592896216256000, 85316306140000, 48271395200, 8688800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [318591345722285600, 182376568304800, -4502412000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-14714987808147200, 2003863173600, 125686400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-353672195167200, -169711152000, 16351200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [17304328215200, -4488928000, -168800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [387167597600, 156772800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10721838400, 4092000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-377247200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [14216800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10649940342786870476800, 3337472883736745600, 18377964394400, -251696800, -1065600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [94163443037086016000, 683697735248000, 124938254400, 4652800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [597796847567372800, 158083169009600, -2575344800, 976000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11413338864225600, 1632690148000, -197779200, -288800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-564187058549600, -102340465600, 1883200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10870957332800, -2734888000, 417600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [595434430400, 144176800, 0, 205600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-6357840000, 1628800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-760717600, -441600, 0, -215200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10063200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [908000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [16309909708946820300800, 3530702949792687200, 27268916369600, -578172000, -4973600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [96037364352637683200, 1601074184203200, 136646455200, -3856800, -330400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [854415720144633600, 157847259899200, 1883453600, 519200, -222400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-9909819072913600, 193835464000, -195505600, 239200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-758540388525600, -150353067200, -13784800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7959274826400, -1267151200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [983912077600, 347481600, -550400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-831464800, 6538400, 0, 0, 710400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1638464000, -782400, 0, 0, 177600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-16134400, -212800, 337600, 390400, -222400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2316800, 359200, -452800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [22335255264128470220800, 3777884743383193600, 33979333124800, -881524000, -9236800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [99387761530429273600, 2419853666482400, 101011113600, -3893600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1132946676567936000, 182722163024000, 4648814400, 668800, -222400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10419327254184800, -662550478400, -61284000, 0, -266400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1098492945894400, -268902345600, -20694400, -172000, -311200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5067814391200, -2665975200, -621600, 268000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1797961734400, 659951200, -355200, 0, 177600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [18906120000, 19035200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-3303314400, -1390400, 0, 217600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-97702400, -392000, 177600, 462400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4640800, -347200, 266400, 205600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [28804594951132027289600, 4067055066669424000, 39141856688800, -1113177600, -12789600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [103891004685511462400, 3000782913070400, 67563177600, -3912800, -793600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1464237821242084000, 219949067952000, 5746940800, -566400, 408800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11656516263059200, -728988049600, 36841600, 0, -212800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1667741913626400, -428126372000, -26308000, 0, -435200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2244006434400, -6697242400, -461600, 0, 497600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3268595935200, 1164326400, 0, 0, -346400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [71598909600, 48565600, 248800, 532800, -301600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-6474060800, -2298400, -728000, 415200, -257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-331334400, -191200, -461600, 261600, -212800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [8996800, 362400, 168800, -416000, 182400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [35780134799050820812800, 4320005176823609600, 44298958812000, -1214811200, -8526400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [108689242758920486400, -69930088381532000, 1031145158400, 104195200, -632800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1846266687970355200, -2014377631546400, 191622576000, 25884800, -284000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-12277675791963200, 35764745525600, -17967280800, 3716000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2496554490672800, 5760574235200, -2297504800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-19202890792000, 1490619200, 47996800, 312800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5655441504800, -21124564800, 15844800, 0, 248800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [195292974400, -621636000, 212800, -231200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11716990400, 65040000, 0, -878400, -550400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-941948800, 4224000, 212800, 607200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10375200, -424000, 0, 530400, 612800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def liftRows : Fin 13 → List ℤ := ![
  [15922016206514394833669442240512, 5266594333007315975967764119552, 5199540456612482192903459831808, 5405998334598265171274843029504, 6171771793173645935391274958848, 5885592557094449221820280209408, 254726280318366891730656034816, 4639444930521463813287444480, 9571777263915618067808256, 1314675592138461020160, 6333207357511470],
  [431624274424173401674350592, 15594107699012717988716193251328, 6045188141307353976627970179072, 6285224107195821216691189186560, 7175542139979006731630113980416, 6842819019797446512727340089344, 296154689420986607546558054400, 5393999279411154745858981888, 11128520854851874881273856, 1528493020792734875648, 7363233411402651],
  [45191862448546442641408, 10895375340505827462363480064, 15414359104099902984567715266560, 7534139443603889087033892667392, 8601369520645059904259617718272, 8202532129836847889940276576256, 355002572528858561387004166144, 6465822385435013432754569216, 13339831085023194729414656, 1832214629235497631744, 8826356281202105],
  [83003654924501385216, 17230271018693336611422208, 144503099720599922175572443136, 16030947417014800508285867786240, 10763246717397592376381586538496, 10264165120323040646148533518336, 444229289797141806334554931200, 8090948935314446759340539904, 16692678159203940035461120, 2292725367321257836544, 11044781885281174],
  [1392975546029422080, 289160112314698226991104, 2105292138407212124223832064, 1151491928558827458947048275968, 19193691153937304258468424712192, 13720882115109239353477708120064, 593834729462482663704721620992, 10815780459436354503633272832, 22314359377792974245068800, 3064858575301781225472, 14764391302998394],
  [136997079887187728, 28438468370734891663360, 207052360749159386691141632, 100358376395936733415090421760, 6050081129979485060201497755648, 23571445040800547265093792956416, 891025737941369523642809974784, 16228654686471949581434224640, 33481821700263245288308736, 4598700174063725182976, 22153390502972292],
  [42073636786637872, 8733834253867842273280, 63588551151233429596536832, 30821400576248565919381454848, 1692232765031933456841298673664, 17596654577234192092801175388160, 1692232765031896865094326288384, 30821400576246195372311969792, 63588551151223576941559808, 8733834253865966370816, 42073636786621104],
  [22153390502981048, 4598700174064697212928, 33481821700268313349718016, 16228654686473143651061989376, 891025737941385708453970837504, 8486074146026364289389600702464, 6050081129979410750807646142464, 100358376395930189121881899008, 207052360749129665517453312, 28438468370729107718144, 136997079887134688],
  [14764391303004106, 3064858575302402506752, 22314359377796161110802432, 10815780459437055992051793920, 593834729462488433941744189440, 5655645319906221461990075793408, 19193691153937585733445135368192, 1151491928558795652274679971840, 2105292138406994146043625472, 289160112314650948796416, 1392975546028938240],
  [11044781885285402, 2292725367321713704960, 16692678159206261465284608, 8090948935314940440061411328, 444229289797144409978089504768, 4230812344169555897029717131264, 10763246717397799541964445581312, 16030947417015097745861274238976, 144503099720591460334085079040, 17230271018691309386858496, 83003654924476350464],
  [8826356281205429, 1832214629235850477568, 13339831085024966403424256, 6465822385435367475498713088, 355002572528858420649515810816, 3381022594779604491028328873984, 8601369520645173620150208823296, 7534139443604167184310882795520, 15414359104100733898698965123072, 10895375340505427240130969600, 45191862448536946737152],
  [7363233411405383, 1528493020793021136896, 11128520854853290072997888, 5393999279411420827672903680, 296154689420984848327953612800, 2820558987360265937342940839936, 7175542139979064152525362954240, 6285224107196019375074793488384, 6045188141308139854762946330624, 15594107699014145629798069698560, 431624274424124267248484352],
  [6333207357513768, 1314675592138696163328, 9571777263916756234141696, 4639444930521653479043235840, 254726280318363302924702973952, 2425997375471242196264872312832, 6171771793173643683591461273600, 5405998334598391272064409403392, 5199540456613114948651105386496, 5266594333008690699754018963456, 15922016206517355950424438341632]]

def atIndex (r : List ℤ) (k : ℕ) := r.getD k 0
def zeroT : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k+2 => -zeroT k
def absRow (r : List ℤ) := ∑ j ∈ Finset.range 21, (atIndex r j).natAbs
def movement (r : List ℤ) := ∑ j ∈ Finset.range 21, (atIndex r j).natAbs*(2*j)
def central (r : List ℤ) := ∑ j ∈ Finset.range 21, atIndex r j*zeroT j
def liftScale : ℕ := 2^105
def liftBound (i : Fin 13) := ∑ j : Fin 11, (atIndex (liftRows i) j.val).natAbs
def initial (i : Fin 14) : Fin 157 := ⟨i.val,by omega⟩
def modeIndex (i : Fin 13) (k : Fin 11) : Fin 157 := ⟨14+11*i.val+k.val,by omega⟩
def coeffRow (i : Fin 13) (k : Fin 11) := arcColumns (modeIndex i k)

def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*cheb (n+1) x-cheb n x

theorem cheb_cont (n : ℕ) : Continuous (cheb n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n ih ik =>
    simp only [show cheb (n+2) = fun x => 2*x*cheb (n+1) x-cheb n x by funext;rw [cheb]]
    fun_prop

theorem recur (n : ℕ) (x : ℝ) :
    cheb (n+2) x = 2*x*cheb (n+1) x-cheb n x := by rw [cheb]


def arcSeries (r : List ℤ) (s : ℝ) :=
  (∑ k ∈ Finset.range 21, (atIndex r k:ℝ)*cheb k s)/(arcScale:ℝ)

theorem zero_value (k : ℕ) : cheb k 0 = (zeroT k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb,zeroT]
  | one => simp [cheb,zeroT]
  | more k ih _ => rw [recur,zeroT,ih];simp

theorem series_zero (r : List ℤ) : arcSeries r 0 = (central r:ℝ)/arcScale := by
  unfold arcSeries central
  simp only [zero_value,Int.cast_sum,Int.cast_mul]


def pinned : ℝ := 3.29462462351828166
def phaseVar (θ : ℝ) := (θ-pinned)/0.004
def phaseCut (θ : ℝ) (i : Fin 14) := arcSeries (arcColumns (initial i)) (phaseVar θ)
def phaseCenter (θ : ℝ) (i : Fin 13) := arcSeries (coeffRow i 0) (phaseVar θ)
def phaseLength (θ : ℝ) (i : Fin 13) := phaseCut θ i.succ - phaseCut θ i.castSucc
def displaced (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 14) := phaseCut θ i + v i



theorem matches_anchor : ∀ i : Fin 14, central (arcColumns (initial i)) = cutZ i := by decide +kernel

theorem switch_zero (i : Fin 14) : phaseCut pinned i = cutRef i := by
  rw [phaseCut,phaseVar,sub_self,zero_div,series_zero,matches_anchor];rfl

theorem arith_scale : 0 < (arcScale:ℝ) := by norm_num [arcScale]

theorem cos_rec (x : ℝ) (n : ℕ) :
    2*Real.cos x * Real.cos (((n+1:ℕ):ℝ)*x) - Real.cos ((n:ℝ)*x) =
      Real.cos (((n+2:ℕ):ℝ)*x) := by
  let a := (((n+1:ℕ):ℝ)*x)
  rw [show (n:ℝ)*x = a-x by unfold a;push_cast;ring,
    show ((n+2:ℕ):ℝ)*x=a+x by unfold a;push_cast;ring, Real.cos_add,Real.cos_sub]
  change 2*Real.cos x*Real.cos a - _ = _
  ring


variable {x : ℝ}
theorem basis (hz : x ∈ Icc (-1:ℝ) 1) (j : ℕ) :
    cheb j x = Real.cos (j*Real.arccos x) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb,Real.cos_arccos hz.1 hz.2]
  | more j h₁ h₂ => rw [recur,h₁,h₂,←cos_rec,Real.cos_arccos hz.1 hz.2]



end Wits.Gaussian.V14.Inward.Arc
end
end

/-! ### V14BridgeSixChebConstants -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}
theorem safe0 : safePiece pc0 := by
  norm_num [safePiece,pc0,size,charge,abs_div]

theorem safe1 : safePiece pc1 := by
  norm_num [safePiece,pc1,size,charge,abs_div]

theorem safe2 : safePiece pc2 := by
  norm_num [safePiece,pc2,size,charge,abs_div]

theorem safe3 : safePiece pc3 := by
  norm_num [safePiece,pc3,size,charge,abs_div]

theorem safe4 : safePiece pc4 := by
  norm_num [safePiece,pc4,size,charge,abs_div]

theorem safe5 : safePiece pc5 := by
  norm_num [safePiece,pc5,size,charge,abs_div]

theorem safe6 : safePiece pc6 := by
  norm_num [safePiece,pc6,size,charge,abs_div]

end Wits.Gaussian.V14.ClassicalBounds
end
end
end

/- Source module: V14BridgePhaseDrift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000
open ClassicalBounds ClassicalBounds.Strips Reference
variable {x : ℝ}
def moment2 (c : List ℤ) : ℕ := ∑ j ∈ Finset.range 21, (atIndex c j).natAbs * j^2
def speedCap : Fin 6 → ℕ := ![100001,102426,107237,114097,122511,132120]
def driftCap : Fin 6 → ℝ := ![1.0201e-9,1.045e-9,1.094e-9,1.164e-9,1.25e-9,3.89e-9]
def slot (k : Fin 12) : Fin 12 :=
  ⟨if side k then 6+(level k).val else 5-(level k).val,by have := (level k).isLt;split <;> omega⟩
def rank (k : Fin 12) : Fin 14 := (slot k).succ.castSucc

set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
theorem speed_data : ∀ k : Fin 12, moment2 (arcColumns (initial (rank k))) * 250 * 100000 ≤
    speedCap (level k) * arcScale := by decide +kernel

theorem slope_estimate (c : List ℤ) (hx : |x| ≤ 1) :
    |arcSeries c x - arcSeries c 0| ≤ ((moment2 c:ℝ)*|x|)/arcScale := by
  rw [arcSeries,arcSeries,←sub_div,abs_div,abs_of_pos arith_scale]
  apply div_le_div_of_nonneg_right _ arith_scale.le
  rw [←Finset.sum_sub_distrib,moment2,Nat.cast_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h₁ := abs_le.mp hx
  have h₂ : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  rw [←mul_sub,abs_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [basis h₁,basis h₂]
  simpa only [sub_zero] using cheb_basis j h₁ h₂

theorem speed_control {θ : ℝ} (ht : |θ-pinned| ≤ 1.02e-9) (k : Fin 12) :
    |phaseCut θ (rank k)-cutRef (rank k)| ≤
    (speedCap (level k):ℝ)/100000*1.02e-9 := by
  let c := arcColumns (initial (rank k))
  have hs : (moment2 c:ℝ)*250*100000 ≤ (speedCap (level k):ℝ)*arcScale := by
    exact_mod_cast speed_data k
  have hp : |phaseVar θ| ≤ 250*1.02e-9 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
    linarith
  rw [←switch_zero,phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  refine (slope_estimate c (hp.trans (by norm_num))).trans ?_
  rw [div_le_iff₀ arith_scale]
  linarith only [hs,mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ moment2 c by positivity)]


set_option maxHeartbeats 24000000
theorem center_data (k : Fin 12) :
    (speedCap (level k):ℝ)/100000*1.02e-9 + |cutRef (rank k)-center k| ≤ driftCap (level k) := by
  fin_cases k
  · change (speedCap ⟨0,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 7 - (pc1.1)| ≤ driftCap ⟨0,by decide⟩
    rw [cutRef,show cutZ 7 = 2635699698814625328000 by decide +kernel]
    norm_num [driftCap,speedCap,pc1,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨1,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 8 - (pc2.1)| ≤ driftCap ⟨1,by decide⟩
    rw [cutRef,show cutZ 8 = 7970888244359954555200 by decide +kernel]
    norm_num [driftCap,speedCap,pc2,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨2,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 9 - (pc3.1)| ≤ driftCap ⟨2,by decide⟩
    rw [cutRef,show cutZ 9 = 13497853696644348471200 by decide +kernel]
    norm_num [driftCap,speedCap,pc3,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨3,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 10 - (pc4.1)| ≤ driftCap ⟨3,by decide⟩
    rw [cutRef,show cutZ 10 = 19335072991225487465600 by decide +kernel]
    norm_num [driftCap,speedCap,pc4,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨4,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 11 - (pc5.1)| ≤ driftCap ⟨4,by decide⟩
    rw [cutRef,show cutZ 11 = 25577677512590866040800 by decide +kernel]
    norm_num [driftCap,speedCap,pc5,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨5,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 12 - (pc6.1)| ≤ driftCap ⟨5,by decide⟩
    rw [cutRef,show cutZ 12 = 32297330490771661380800 by decide +kernel]
    norm_num [driftCap,speedCap,pc6,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨0,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 6 - (-pc1.1)| ≤ driftCap ⟨0,by decide⟩
    rw [cutRef,show cutZ 6 = -2635699698814602672800 by decide +kernel]
    norm_num [driftCap,speedCap,pc1,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨1,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 5 - (-pc2.1)| ≤ driftCap ⟨1,by decide⟩
    rw [cutRef,show cutZ 5 = -7970888244359899940800 by decide +kernel]
    norm_num [driftCap,speedCap,pc2,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨2,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 4 - (-pc3.1)| ≤ driftCap ⟨2,by decide⟩
    rw [cutRef,show cutZ 4 = -13497853696644266336800 by decide +kernel]
    norm_num [driftCap,speedCap,pc3,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨3,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 3 - (-pc4.1)| ≤ driftCap ⟨3,by decide⟩
    rw [cutRef,show cutZ 3 = -19335072991225376508000 by decide +kernel]
    norm_num [driftCap,speedCap,pc4,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨4,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 2 - (-pc5.1)| ≤ driftCap ⟨4,by decide⟩
    rw [cutRef,show cutZ 2 = -25577677512590724224800 by decide +kernel]
    norm_num [driftCap,speedCap,pc5,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨5,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 1 - (-pc6.1)| ≤ driftCap ⟨5,by decide⟩
    rw [cutRef,show cutZ 1 = -32297330490771480672000 by decide +kernel]
    norm_num [driftCap,speedCap,pc6,arcScale,Matrix.cons_val,abs_div]

theorem total_drift {θ : ℝ} (ht : |θ-pinned| ≤ 1.02e-9) (k : Fin 12) :
    |phaseCut θ (rank k)-center k| ≤ driftCap (level k) :=
  (abs_sub_le _ (cutRef (rank k)) _).trans
    ((add_le_add_left (speed_control ht k) _).trans (center_data k))


end Wits.Gaussian.V14.Inward.Arc
end
end
