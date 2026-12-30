/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14AdjacentTrace_M
public import WitsBenchmark.V14GeoExpTail_M


/- Source module: V14GeoLogRatio -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

theorem hazard_ceiling (hp : p.σ=5) (r : ℝ) : deriv (hazard p) r ≤ 1/25 := by
  have hi : 0 ≤ (∫ x, (x-r-(25*hazard p r-r))^2 ∂ProbabilityTheory.cond p.source (Ioi r)) :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [trial_effort hp,add_sub_cancel] at hi
  have hj (w : ℝ) : 25*dens p r*(r-2*w)/tail p r = 25*hazard p r*(r-2*w) := by
    unfold hazard
    ring
  rw [hj] at hi
  rw [(hazard_diff hp r).deriv]
  linarith only [hi]

def logRatio (p : Parameters) (s r : ℝ) := Real.log (dens p (r+s)/tail p r)

theorem ratio_d (hp : p.σ=5) (s x : ℝ) :
    HasDerivAt (logRatio p s) (hazard p x-(x+s)/25) x := by
  have hd (z : ℝ) : 0 < dens p z := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [show logRatio p s = (fun z => Real.log (dens p (z+s))-Real.log (tail p z)) from
    funext fun z => Real.log_div (hd _).ne' (tpos p z).ne']
  have he : HasDerivAt (fun z => dens p (z+s)) (-(x+s)/25*dens p (x+s)) x := by
    simpa only [mul_one,Function.comp_def] using
      (dens_diff hp (x+s)).comp x ((hasDerivAt_id' x).add_const s)
  convert (he.log (hd _).ne').sub (log_diff hp x) using 1
  rw [mul_div_cancel_right₀ _ (hd _).ne']
  ring

theorem ratio_dd (hp : p.σ=5) (s x : ℝ) :
    HasDerivAt (deriv (logRatio p s)) (deriv (hazard p) x-1/25) x := by
  rw [show deriv (logRatio p s) = fun t => hazard p t-(t+s)/25 from
    funext fun t => (ratio_d hp s t).deriv]
  exact (hazard_diff hp x).differentiableAt.hasDerivAt.sub
    (((hasDerivAt_id' x).add_const s).div_const 25)

theorem ratio_concave (hp : p.σ=5) (s : ℝ) :
    ConcaveOn ℝ univ (logRatio p s) := by
  apply concaveOn_of_deriv2_nonpos' convex_univ
    (fun x _ => (ratio_d hp s x).differentiableAt.differentiableWithinAt)
    (fun x _ => (ratio_dd hp s x).differentiableAt.differentiableWithinAt)
  intro x _
  change deriv (deriv (logRatio p s)) x ≤ 0
  rw [(ratio_dd hp s x).deriv]
  exact sub_nonpos.mpr (hazard_ceiling hp x)

theorem mills_convex (hp : p.σ=5) :
    ConvexOn ℝ univ (fun r => Real.log (tail p r/dens p r)) := by
  have he : (fun r => Real.log (tail p r/dens p r)) = -(logRatio p 0) := by
    funext r
    simp only [Pi.neg_apply,logRatio,add_zero,← Real.log_inv,inv_div]
  rw [he]
  exact (ratio_concave hp 0).neg

theorem density_endpoint (hp : p.σ=5) (s : ℝ) (hr : r ∈ Icc a b) :
    min (dens p (a+s)/tail p a) (dens p (b+s)/tail p b) ≤ dens p (r+s)/tail p r := by
  have hb : a ≤ b := hr.1.trans hr.2
  rcases hb.eq_or_lt with he | hu
  · rw [le_antisymm hr.2 (he ▸ hr.1)]
    exact min_le_right _ _
  have hv := sub_pos.mpr hu
  have ht := div_nonneg (sub_nonneg.mpr hr.2) hv.le
  have hw := div_nonneg (sub_nonneg.mpr hr.1) hv.le
  have hw' : (b-r)/(b-a)+(r-a)/(b-a) = 1 := by
    rw [← add_div,show b-r+(r-a) = b-a by ring,div_self hv.ne']
  have hj := (ratio_concave hp s).2 (mem_univ a) (mem_univ b) ht hw hw'
  simp only [smul_eq_mul] at hj
  rw [show (b-r)/(b-a)*a+(r-a)/(b-a)*b = r by field_simp;ring] at hj
  have hd (x : ℝ) : 0 < dens p (x+s)/tail p x :=
    div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (tpos p x)
  rcases le_total (logRatio p s a) (logRatio p s b) with h|h
  · apply le_trans (min_le_left _ _)
    apply (Real.log_le_log_iff (hd a) (hd r)).mp
    change logRatio p s a ≤ logRatio p s r
    linarith only [hj,mul_le_mul_of_nonneg_left h hw,congrArg (fun z => z*logRatio p s a) hw']
  apply le_trans (min_le_right _ _)
  apply (Real.log_le_log_iff (hd b) (hd r)).mp
  change logRatio p s b ≤ logRatio p s r
  linarith only [hj,mul_le_mul_of_nonneg_left h ht,congrArg (fun z => z*logRatio p s b) hw']

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoHat -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def hatPoly (a x : ℝ) := (1-x/0.1)*(1-a*x/25-x^2/50)
def hatMass (p : Parameters) (r d : ℝ) :=
  ∫ x in (0:ℝ)..0.1, (1-x/0.1)*dens p (r+d*x)
def fullWeight : ℝ := 0.1*(1-0.1^2/300)

theorem half_hat_integral (a : ℝ) :
    (∫ x in (0:ℝ)..0.1, hatPoly a x) = 0.1/2*(1-a*0.1/75-0.1^2/300) := by
  let G (x : ℝ) := x-x^2/(2*0.1)-(x^2/2-x^3/(3*0.1))*(a/25)-
    (x^3/3-x^4/(4*0.1))/50
  have he (x : ℝ) : HasDerivAt G (hatPoly a x) x := by
    have h := hasDerivAt_id' x
    unfold G
    convert (((h.sub ((h.pow 2).div_const (2*0.1))).sub
      ((((h.pow 2).div_const 2).sub ((h.pow 3).div_const (3*0.1))).mul_const (a/25))).sub
      ((((h.pow 3).div_const 3).sub ((h.pow 4).div_const (4*0.1))).div_const 50)) using 1
    unfold hatPoly
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    ((show Continuous (hatPoly a) by unfold hatPoly;fun_prop).intervalIntegrable _ _)]
  unfold G
  ring

theorem half_hat (hp : p.σ=5) (r : ℝ) (hd : d^2 = 1) :
    0.1/2*(1-r*d*0.1/75-0.1^2/300)*dens p r ≤ hatMass p r d := by
  rw [← half_hat_integral,← intervalIntegral.integral_mul_const,hatMass]
  have hc : Continuous (dens p) := continuous_iff_continuousAt.mpr
    (fun t => (dens_diff hp t).continuousAt)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((show Continuous (fun x => hatPoly (r*d) x * dens p r) by unfold hatPoly;fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => (1-x/0.1)*dens p (r+d*x)) by fun_prop).intervalIntegrable _ _)
  intro x hx
  rw [hatPoly,mul_assoc,shift_density hp,mul_pow,hd,one_mul]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ) < 0.1)).mpr hx.2))
  rw [mul_comm (dens p r)]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ dens p r from gaussianPDFReal_nonneg ..)
  linarith only [Real.add_one_le_exp (-r*(d*x)/25-x^2/50)]

theorem full_hat (hp : p.σ=5) (r : ℝ) :
    fullWeight*dens p r ≤ hatMass p r (-1)+hatMass p r 1 := by
  unfold fullWeight
  linarith only [half_hat hp r (by norm_num : (-1:ℝ)^2 = 1),half_hat hp r (by norm_num : (1:ℝ)^2=1)]

theorem left_knot (hp : p.σ=5) (hr : r ≤ 11.4+4.2) :
    fullWeight*(0.977/2)*dens p r ≤ hatMass p r 1 := by
  have hh := mul_le_mul_of_nonneg_right (source_hats hr).2.le
    (show 0 ≤ dens p r from gaussianPDFReal_nonneg ..)
  unfold fullWeight
  linarith only [hh,half_hat hp r (by norm_num : (1:ℝ)^2=1),
    show 0 ≤ dens p r from gaussianPDFReal_nonneg ..]

theorem right_knot (hp : p.σ=5) (hr : 0 ≤ r) :
    fullWeight/2*dens p r ≤ hatMass p r (-1) := by
  unfold fullWeight
  linarith only [half_hat hp r (by norm_num : (-1:ℝ)^2=1),
    mul_nonneg hr (show 0 ≤ dens p r from gaussianPDFReal_nonneg ..)]

theorem hat_endpoint (hp : p.σ=5) (hr : r ∈ Icc a b) (s : ℝ) :
    fullWeight*min (dens p (a+s)/tail p a) (dens p (b+s)/tail p b) ≤
      (hatMass p (r+s) (-1)+hatMass p (r+s) 1)/tail p r := by
  apply le_trans (mul_le_mul_of_nonneg_left (density_endpoint hp s hr)
    (by norm_num [fullWeight] : 0 ≤ fullWeight))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (full_hat hp (r+s)) (tpos p _).le

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoHatCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def mix (a L U z : ℝ) := (1-(z-a)/0.1)*L + (z-a)/0.1*U

theorem hat_charge (hp : p.σ=5) (a L U : ℝ) :
    L*hatMass p a 1+U*hatMass p (a+0.1) (-1) =
    ∫ z in a..a+0.1, mix a L U z*dens p z := by
  let f (z : ℝ) := L*((1-(z-a)/0.1)*dens p z)
  let g (z : ℝ) := U*((z-a)/0.1*dens p z)
  have hc : Continuous (dens p) := continuous_iff_continuousAt.mpr fun t => (dens_diff hp t).continuousAt
  have h1 : Continuous f := by unfold f;fun_prop
  have h2 : Continuous g := by unfold g;fun_prop
  have hl : L*hatMass p a 1 = ∫ z in a..a+0.1, f z := by
    have he : (∫ t in (0:ℝ)..0.1, f (a+t)) = ∫ z in a..a+0.1, f z := by
      rw [intervalIntegral.integral_comp_add_left,add_zero]
    rw [← he,hatMass,← intervalIntegral.integral_const_mul]
    simp only [f,add_sub_cancel_left,one_mul]
  have hr : U*hatMass p (a+0.1) (-1) = ∫ z in a..a+0.1, g z := by
    have he : (∫ t in (0:ℝ)..0.1, g (a+0.1-t)) = ∫ z in a..a+0.1, g z := by
      rw [intervalIntegral.integral_comp_sub_left,sub_zero,add_sub_cancel_right]
    rw [← he,hatMass,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g,neg_one_mul,← sub_eq_add_neg]
    ring
  rw [hl,hr,← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  unfold mix f g
  ring

set_option backward.isDefEq.respectTransparency false in
theorem source_integrable (p : Parameters) (hf : Integrable f p.source) :
    Integrable (fun x => f x * dens p x) := by
  rw [source,gaussianReal_of_var_ne_zero _ p.Vpos,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  simpa only [dens,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul,
    mul_comm] using hf

theorem cell_charge (hp : p.σ=5) (hf : Integrable f p.source) (L U : ℝ)
    (hh : ∀ z ∈ Icc a (a+0.1), mix a L U z - 0.0001 ≤ f z) :
    L*hatMass p a 1+U*hatMass p (a+0.1) (-1) ≤
    ∫ z in a..a+0.1, (f z+0.0001)*dens p z := by
  rw [hat_charge hp]
  have h1 : Continuous (dens p) := continuous_iff_continuousAt.mpr fun t => (dens_diff hp t).continuousAt
  have h2 : Continuous (fun z => mix a L U z * dens p z) := by unfold mix;fun_prop
  have h3 := source_integrable p (f:=fun z => f z+0.0001) (hf.add (integrable_const _))
  apply intervalIntegral.integral_mono_on (by linarith) (h2.intervalIntegrable _ _) h3.intervalIntegrable
  intro z hz
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (hh z hz)) (gaussianPDFReal_nonneg ..)

def sourceKnot (r : ℝ) (i : ℕ) := r+(i:ℝ)*0.1

theorem next_knot (r : ℝ) (n : ℕ) : sourceKnot r (n+1) = sourceKnot r n + 0.1 := by
  unfold sourceKnot
  rw [Nat.cast_succ]
  ring

def costs (p : Parameters) (r : ℝ) (q : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (q i*hatMass p (sourceKnot r i) 1 + q (i+1)*hatMass p (sourceKnot r (i+1)) (-1))

def Interpolates (f : ℝ → ℝ) (r : ℝ) (q : ℕ → ℝ) :=
  ∀ i : ℕ, i < 80 → ∀ z ∈ Icc (sourceKnot r i) (sourceKnot r i + 0.1),
    mix (sourceKnot r i) (q i) (q (i+1)) z - 0.0001 ≤ f z

theorem total_cells {q : ℕ → ℝ} (hp : p.σ=5) (hf : Integrable f p.source)
    (hh : Interpolates f r q) {n : ℕ} (hn : n ≤ 80) :
    costs p r q n ≤ ∫ z in r..sourceKnot r n, (f z+0.0001)*dens p z := by
  have hi := source_integrable p (f:=fun z => f z+0.0001) (hf.add (integrable_const _))
  induction n with
  | zero => simp [costs,sourceKnot]
  | succ n ih =>
    rw [costs,Finset.sum_range_succ,next_knot,← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=sourceKnot r n)) hi.intervalIntegrable]
    exact add_le_add (ih (by omega)) (cell_charge hp hf _ _ (hh n hn))

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoAverage -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

theorem zero_knot (r : ℝ) : sourceKnot r 0 = r := by simp [sourceKnot]

theorem last_knot (r : ℝ) : sourceKnot r 80 = r+8 := by
  unfold sourceKnot
  norm_num

theorem source_interval (p : Parameters) (f : ℝ → ℝ) (r : ℝ) :
    (∫ z in r..r+8, f z*dens p z) = ∫ z in Ioc r (r+8), f z ∂p.source := by
  rw [intervalIntegral.integral_of_le (by linarith),← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc,source,integral_gaussianReal_eq_integral_smul p.Vpos]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ioc r (r+8) <;> simp [hz,dens,mul_comm]

variable {q : ℕ → ℝ}

theorem average_bound (hp : p.σ=5) (hf : Integrable f p.source) (h0 : ∀ z, 0 ≤ f z)
    (hh : Interpolates f r q) : costs p r q 80 / tail p r - 0.0001 ≤
      ∫ z, f z ∂ProbabilityTheory.cond p.source (Ioi r) := by
  have h8 := total_cells hp hf hh (n:=80) le_rfl
  rw [last_knot,source_interval p (fun z => f z+0.0001)] at h8
  have hi := hf.add (integrable_const (0.0001:ℝ))
  have ht : (∫ z in Ioc r (r+8), f z+0.0001 ∂p.source) ≤
      ∫ z in Ioi r, f z+0.0001 ∂p.source :=
    setIntegral_mono_set hi.integrableOn (.of_forall fun z => add_nonneg (h0 z) (by norm_num))
      (.of_forall fun _ h => h.1)
  have he := h8.trans ht
  rw [integral_add hf.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at he
  rw [conditional_formula,sub_le_iff_le_add,div_le_iff₀ (tpos p r),add_mul,
    div_mul_cancel₀ _ (tpos p r).ne']
  rw [mul_comm (0.0001:ℝ),tail]
  exact he

def hatBoth (p : Parameters) (z : ℝ) := hatMass p z (-1)+hatMass p z 1

theorem cost_split (p : Parameters) (r : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    costs p r q (n+1) =
      q 0 * hatMass p r 1 +
      (∑ i ∈ Finset.range n, q (i+1) * hatBoth p (sourceKnot r (i+1))) +
      q (n+1) * hatMass p (sourceKnot r (n+1)) (-1) := by
  induction n with
  | zero => simp [costs,zero_knot]
  | succ n ih =>
    rw [costs,Finset.sum_range_succ,← costs,ih,Finset.sum_range_succ]
    unfold hatBoth
    ring

def minRatio (p : Parameters) (a b : ℝ) (n : ℕ) :=
  min (dens p (sourceKnot a n)/tail p a) (dens p (sourceKnot b n)/tail p b)

theorem zero_ratio (hp : p.σ=5) (hr : r ∈ Icc a b) (hu : r ≤ 11.4+4.2) :
    fullWeight*(0.977/2)*minRatio p a b 0 ≤ hatMass p r 1/tail p r := by
  have ht := density_endpoint hp 0 hr
  rw [add_zero,add_zero,add_zero] at ht
  rw [minRatio,zero_knot,zero_knot]
  apply le_trans (mul_le_mul_of_nonneg_left ht
    (by norm_num [fullWeight] : 0 ≤ fullWeight*(0.977/2)))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (left_knot hp hu) (tpos p _).le

theorem last_ratio (hp : p.σ=5) (hr : r ∈ Icc a b) (hl : 0 ≤ r) :
    fullWeight/2*minRatio p a b 80 ≤ hatMass p (sourceKnot r 80) (-1)/tail p r := by
  rw [minRatio,last_knot,last_knot,last_knot]
  apply le_trans (mul_le_mul_of_nonneg_left (density_endpoint hp 8 hr)
    (by norm_num [fullWeight] : 0 ≤ fullWeight/2))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (right_knot hp (by linarith)) (tpos p _).le

def lowerTable (p : Parameters) (a b : ℝ) (q : ℕ → ℝ) :=
  q 0 * (fullWeight*(0.977/2)*minRatio p a b 0) +
    (∑ i ∈ Finset.range 79, q (i+1) * (fullWeight*minRatio p a b (i+1))) +
    q 80 * (fullWeight/2*minRatio p a b 80) - 0.0001

theorem lower_average (hp : p.σ=5) (hf : Integrable f p.source) (h0 : ∀ z, 0 ≤ f z)
    (hr : r ∈ Icc a b) (hd : r ∈ Icc (0:ℝ) (11.4+4.2))
    (hq : ∀ i ≤ 80, 0 ≤ q i) (hh : Interpolates f r q) :
    lowerTable p a b q ≤ ∫ z, f z ∂ProbabilityTheory.cond p.source (Ioi r) := by
  refine le_trans ?_ (average_bound hp hf h0 hh)
  rw [lowerTable,show 80 = 79+1 from rfl,cost_split,add_div,add_div,Finset.sum_div]
  refine sub_le_sub ?_ le_rfl
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (zero_ratio hp hr hd.2) (hq _ (by decide))
  · apply Finset.sum_le_sum
    intro i hi
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hq _ (le_trans (Finset.mem_range.mp hi) (by decide)))
    exact hat_endpoint hp hr (((i+1:ℕ):ℝ)*0.1)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (last_ratio hp hr hd.1) (hq 80 le_rfl)

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoCrossOrder_M -/
@[expose] public section

/-! ### V14GeoCrossOrder -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def excessPdf (p : Parameters) (r z : ℝ) := dens p (r+z)/tail p r
def crossAt (p : Parameters) (a b : ℝ) :=
  (log (hazard p b)-log (hazard p a))*25/(b-a)

theorem excess_log (hp : p.σ=5) (r z : ℝ) :
    log (excessPdf p r z) = log (hazard p r) - r*z/25-z^2/50 := by
  have hh : 0 < hazard p r := div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (tpos p r)
  rw [show excessPdf p r z = hazard p r*exp (-r*z/25-z^2/50) by
    unfold excessPdf hazard
    rw [shift_density hp]
    ring,Real.log_mul hh.ne' (exp_pos _).ne',Real.log_exp]
  ring

theorem post_cross (hp : p.σ=5) (hab : a < b) :
    excessPdf p b z ≤ excessPdf p a z ↔ crossAt p a b ≤ z := by
  have hh (r : ℝ) : 0 < excessPdf p r z :=
    div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (tpos p r)
  rw [← Real.log_le_log_iff (hh b) (hh a),excess_log hp,excess_log hp,crossAt,
    div_le_iff₀ (sub_pos.mpr hab)]
  constructor <;> intro h <;> linarith only [h]

theorem cond_center (p : Parameters) (r : ℝ) (f : ℝ → ℝ) (c : ℝ)
    (hi : Integrable (fun x => f (x-r)) p.source) :
    Integrable (fun z => (f z-c)*excessPdf p r z) ∧
    (∫ z in Ioi (0:ℝ), (f z-c)*excessPdf p r z) =
      (∫ x, f (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)) - c := by
  have hv := source_integrable p (f:=fun x => f (x-r)-c) (hi.sub (integrable_const _))
  have hs := (((measurePreserving_add_left volume r).integrable_comp
    hv.aestronglyMeasurable).mpr hv).div_const (tail p r)
  constructor
  · simpa only [Function.comp_apply,Function.comp_def,add_sub_cancel_left,mul_div_assoc,excessPdf]
      using hs
  have he : (∫ z in Ioi (0:ℝ), (f z-c)*dens p (r+z)) =
      (∫ x in Ioi r, f (x-r)-c ∂p.source) := by
    symm
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,source,
      integral_gaussianReal_eq_integral_smul p.Vpos,← integral_add_left_eq_self _ r]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : 0 < z <;> simp [indicator,hz,dens,mul_comm]
  simp_rw [excessPdf,← mul_div_assoc]
  rw [integral_div,he,integral_sub hi.integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,conditional_formula,sub_div,mul_comm (p.source.real _),
    show p.source.real (Ioi r) = tail p r from rfl,mul_div_cancel_right₀ _ (tpos p r).ne']

theorem cond_increase (hp : p.σ=5) (hab : a ≤ b) (hm : Monotone f)
    (ha : Integrable (fun x => f (x-a)) p.source) (hb : Integrable (fun x => f (x-b)) p.source) :
    (∫ x, f (x-b) ∂ProbabilityTheory.cond p.source (Ioi b)) ≤
      ∫ x, f (x-a) ∂ProbabilityTheory.cond p.source (Ioi a) := by
  rcases hab.eq_or_lt with rfl|hab
  · exact le_rfl
  obtain ⟨ia,ea⟩ := cond_center p a f (f (crossAt p a b)) ha
  obtain ⟨ib,eb⟩ := cond_center p b f (f (crossAt p a b)) hb
  have ht : (∫ z in Ioi (0:ℝ), (f z-f (crossAt p a b))*excessPdf p b z) ≤
      ∫ z in Ioi (0:ℝ), (f z-f (crossAt p a b))*excessPdf p a z := by
    apply integral_mono ib.integrableOn ia.integrableOn
    intro z
    rcases le_or_gt (crossAt p a b) z with h|h
    · exact mul_le_mul_of_nonneg_left ((post_cross hp hab).mpr h) (sub_nonneg.mpr (hm h))
    exact mul_le_mul_of_nonpos_left (le_of_not_ge (mt (post_cross hp hab).mp (not_le.mpr h)))
      (sub_nonpos.mpr (hm h.le))
  rw [ea,eb] at ht
  exact (sub_le_sub_iff_right _).mp ht

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoSourceTable -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

def costAt (p : Parameters) (T : ℝ → ℝ) (z : ℝ) :=
  row 0.04 (R (p.fit T)) z (T z)

theorem cost_interp (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    {q : ℕ → ℝ} (hq : ∀ i ≤ 80, q i ≤ costAt p T (sourceKnot r i)) :
    Interpolates (costAt p T) r q := by
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hl (i : ℕ) (hi : i ≤ 80) (v : ℝ) :
      q i ≤ row 0.04 (R (p.fit T)) (sourceKnot r i) v := (hq i hi).trans (ho _ v)
  intro i hi z hz
  let t := (z-sourceKnot r i)/0.1
  have h1 : t ∈ Icc (0:ℝ) 1 := by
    unfold t
    constructor
    · exact div_nonneg (sub_nonneg.mpr hz.1) (by norm_num)
    rw [div_le_one (by norm_num : (0:ℝ)<0.1)]
    linarith only [hz.2]
  have h2 : sourceKnot r (i+1)-sourceKnot r i ∈ Icc (0:ℝ) 0.1 := by
    rw [next_knot,add_sub_cancel_left]
    norm_num
  have h3 := row_interpolation h1 h2 (hl i hi.le) (hl (i+1) hi) (T z)
  have he : (1-t)*sourceKnot r i+t*sourceKnot r (i+1) = z := by
    rw [next_knot]
    unfold t
    ring
  rw [he] at h3
  exact h3

theorem source_table (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc a b) (hd : r ∈ Icc (0:ℝ) (11.4+4.2))
    {q : ℕ → ℝ} (hq : ∀ i ≤ 80, q i ∈ Icc (0:ℝ) (costAt p T (sourceKnot r i))) :
    lowerTable p a b q ≤
      ∫ z, row 0.04 (R (p.fit T)) z (T z) ∂ProbabilityTheory.cond p.source (Ioi r) :=
  lower_average hp (row_int ht.1 0.04)
    (fun _ => add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _)) hr hd
    (fun _ hi => (hq _ hi).1) (cost_interp ht hk (fun _ hi => (hq _ hi).2))

end Wits.Gaussian.V14.Geo
end
end
end

/- Source module: V14GeoEffortBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def rightPiece (c s : ℝ) := max (s-c) 0 ^2
def leftPiece (c s : ℝ) := max (c-s) 0 ^2

theorem rightUp (c : ℝ) : Monotone (rightPiece c) :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right h _) le_rfl) _

theorem leftDown (c : ℝ) : Antitone (leftPiece c) :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left h _) le_rfl) _

theorem halves (c s : ℝ) : (s-c)^2 = rightPiece c s+leftPiece c s := by
  unfold rightPiece leftPiece
  rcases le_total s c with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
  ring

theorem whole_integrable (p : Parameters) (a c : ℝ) :
    Integrable (fun x => (x-a-c)^2) p.source := by
  have hi : MemLp (fun x : ℝ => x) 2 p.source :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1
  exact ((hi.sub (memLp_const a)).sub (memLp_const c)).integrable_sq

theorem right_integrable (p : Parameters) (a c : ℝ) :
    Integrable (fun x => rightPiece c (x-a)) p.source := by
  apply (whole_integrable p a c).mono'
  · exact (show Continuous _ by unfold rightPiece; fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,halves,abs_of_nonneg (show 0 ≤ rightPiece c (x-a) from sq_nonneg _)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem left_integrable (p : Parameters) (a c : ℝ) :
    Integrable (fun x => leftPiece c (x-a)) p.source := by
  apply (whole_integrable p a c).mono'
  · exact (show Continuous _ by unfold leftPiece; fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,halves,abs_of_nonneg (show 0 ≤ leftPiece c (x-a) from sq_nonneg _)]
  exact le_add_of_nonneg_left (sq_nonneg _)

def rightEffort (p : Parameters) (r c : ℝ) :=
  let w := r+c
  ((25+w^2)*tail p w-25*w*dens p w)/tail p r

def leftEffort (p : Parameters) (r c : ℝ) :=
  let w := r+c
  25+w^2+25*dens p r*(r-2*w)/tail p r - rightEffort p r c

theorem both_halves (p : Parameters) (r c : ℝ) :
    (∫ x, (x-r-c)^2 ∂ProbabilityTheory.cond p.source (Ioi r)) =
      (∫ x, rightPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)) +
      (∫ x, leftPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)) := by
  simp_rw [halves c,conditional_formula]
  rw [integral_add (right_integrable p r c).integrableOn (left_integrable p r c).integrableOn,add_div]

theorem trial_left (hp : p.σ=5) (r : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x, leftPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)) = leftEffort p r c := by
  rw [← add_sub_cancel_left
      (∫ x, rightPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r))
      (∫ x, leftPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)),
    ← both_halves,trial_effort hp]
  unfold rightPiece
  rw [trial_right hp r hc]
  rfl

theorem left_order (hp : p.σ=5) (hab : a ≤ b) (c : ℝ) :
    (∫ x, leftPiece c (x-a) ∂ProbabilityTheory.cond p.source (Ioi a)) ≤
      (∫ x, leftPiece c (x-b) ∂ProbabilityTheory.cond p.source (Ioi b)) := by
  have hm : Monotone (fun s => -leftPiece c s) :=
    fun _ _ h => neg_le_neg (leftDown c h)
  have hh := cond_increase hp hab hm (left_integrable p a c).neg (left_integrable p b c).neg
  rwa [integral_neg,integral_neg,neg_le_neg_iff] at hh

theorem cond_le {F G : ℝ → ℝ} (hi : Integrable F p.source) (hj : Integrable G p.source)
    (hle : ∀ x, F x ≤ G x) :
    (∫ x, F x ∂ProbabilityTheory.cond p.source (Ioi r)) ≤
      ∫ x, G x ∂ProbabilityTheory.cond p.source (Ioi r) := by
  rw [conditional_formula,conditional_formula]
  exact div_le_div_of_nonneg_right (integral_mono hi.integrableOn hj.integrableOn hle) (tpos p _).le

theorem trial_upper (hp : p.σ=5) (hr : r ∈ Icc a b) (hq : q ∈ Icc l u) (hv : u ≤ v) :
    (∫ x, ((r-q)+v-x)^2 ∂ProbabilityTheory.cond p.source (Ioi r)) ≤
    rightEffort p a (v-u)+leftEffort p b (v-l) := by
  have he (x : ℝ) : ((r-q)+v-x)^2 = (x-r-(v-q))^2 := by ring
  simp_rw [he]
  rw [both_halves]
  apply add_le_add
  · apply le_trans (cond_le (r:=r) (right_integrable p r (v-q))
      (right_integrable p r (v-u)) (fun x => pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (by linarith only [hq.2]) le_rfl) _))
    exact le_trans (cond_increase hp hr.1 (rightUp _) (right_integrable p _ _)
      (right_integrable p _ _)) (trial_right hp a (sub_nonneg.mpr hv)).le
  apply le_trans (cond_le (r:=r) (left_integrable p r (v-q))
    (left_integrable p r (v-l)) (fun x => pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (by linarith only [hq.1]) le_rfl) _))
  exact le_trans (left_order hp hr.2 _) (trial_left hp b (by linarith only [hq.1,hq.2,hv])).le

end Wits.Gaussian.V14.Geo
end
end
