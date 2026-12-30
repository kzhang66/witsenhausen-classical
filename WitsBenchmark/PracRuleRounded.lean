/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
import WitsBenchmark.V14Names
public import WitsBenchmark.PracVol


public import WitsBenchmark.PracRulePhysical
public import Wits.Uniform






public import WitsBenchmark.PracBlockJoin


/- Source module: PracRuleTangent -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def ray (x : ℝ) := (Ioi (0:ℝ)).indicator (fun z => exp ((-11/4)*z)) (x-70.5)

theorem ray_pos (x : ℝ) : 0 ≤ ray x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem ray_total :
    Integrable ray ∧ Integrable (fun x => ray (-x)) ∧
      (∫ x, ray x + ray (-x)) = 8/11 := by
  have he : (∫ x, ray x) = 4/11 := by
    unfold ray
    rw [integral_sub_right_eq_self _ 70.5,integral_indicator measurableSet_Ioi,
      integral_exp_mul_Ioi (by norm_num)]
    norm_num
  have hl : (∫ x, ray (-x)) = 4/11 := (integral_neg_eq_self ray volume).trans he
  have hi : Integrable ray := by
    by_contra h
    rw [integral_undef h] at he;norm_num at he
  have hj : Integrable (fun x => ray (-x)) := by
    by_contra h
    rw [integral_undef h] at hl;norm_num at hl
  refine ⟨hi,hj,?_⟩
  rw [integral_add hi hj,he,hl];norm_num

theorem ray_upper (hx : 70.5 < x) :
    exp (-x^2/50)*x^2 ≤ 4970.25*exp (-99.405)*ray x := by
  have h1 : x ≤ 70.5*exp ((x-70.5)*2/141) := by
    linarith only [Real.add_one_le_exp ((x-70.5)*2/141)]
  have h2 := pow_le_pow_left₀ (show 0 ≤ x by linarith) h1 2
  rw [mul_pow,← Real.exp_nat_mul] at h2
  unfold ray
  rw [indicator_of_mem (show x-70.5 ∈ Ioi 0 from sub_pos.mpr hx)]
  apply (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add,mul_assoc (4970.25:ℝ),← Real.exp_add,
    show (70.5:ℝ)^2=4970.25 by norm_num]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  push_cast
  nlinarith [sq_nonneg (x-70.5)]

theorem small_tail_scalar :
    0.08*4.2*(4970.25*exp (-99.405))*(8/11) < 1/10^40 := by
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (by linarith [Real.exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) 99
  have h2 : 1.405 ≤ exp 0.405 := by linarith only [Real.add_one_le_exp 0.405]
  have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add,show (↑(99:ℕ):ℝ)*1 + 0.405 = 99.405 by norm_num] at h3
  rw [Real.exp_neg]
  have hp := Real.exp_pos 99.405
  field_simp
  linarith only [h3]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleRestore -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Central Local.Numbers

def core := Icc (-70.5:ℝ) 70.5
def missing := 0.08*4.2*(4970.25*exp (-99.405))*(8/11)

theorem bound_row (hf : Receiver f) (hx : 70.5 < |x|) :
    row 0.04 (R f) x (I94 x) ≤ 4.2*x^2 := by
  have hr : R f (I94 x) ≤ (141:ℝ)^2 := by
    unfold R
    refine le_trans (b:=∫ _ : ℝ, (141:ℝ)^2 ∂noise) ?_ ?_
    · apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
      refine .of_forall fun z => ?_
      have hh := (abs_sub (I94 x) (f (I94 x+z))).trans
        (add_le_add (reference_bound _) (hf.2 _))
      simpa only [sq_abs,show (76:ℝ)+65=141 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    simp
  have he := pow_le_pow_left₀ (abs_nonneg _) (reference_bound x) 2
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 70.5) hx.le 2
  rw [sq_abs] at he ha
  unfold row
  nlinarith only [hr,he,ha,sq_nonneg (I94 x+x)]

theorem ray_both (hx : x ∈ coreᶜ) :
    exp (-x^2/50)*x^2 ≤ 4970.25*exp (-99.405)*(ray x+ray (-x)) := by
  have ha : x < -70.5 ∨ 70.5 < x := by
    by_contra! hn;exact hx hn
  rcases ha with h|h
  · have hh := ray_upper (show 70.5 < -x by linarith)
    rw [neg_sq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ray_pos _)) (by positivity))
  exact (ray_upper h).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ray_pos _)) (by positivity))

theorem omitted_payment (hf : Receiver f) (hx : x ∈ coreᶜ) :
    payAt I94 f x ≤ 0.08*4.2*(4970.25*exp (-99.405))*(ray x+ray (-x)) := by
  have hu : 70.5 < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
  have hg : dens classical x ≤ 0.08 * exp (-x^2/50) := by
    rw [source_density (by rfl),div_eq_mul_inv,neg_div,Real.exp_neg]
    exact mul_le_mul_of_nonneg_right (by linarith [Local.Low.GridBound.unit_upper])
      (by positivity)
  rw [payAt]
  apply le_trans (mul_le_mul_of_nonneg_left (bound_row hf hu) (gaussianPDFReal_nonneg ..))
  apply le_trans (mul_le_mul_of_nonneg_right hg (by positivity))
  exact le_trans (le_of_eq (by ring :
    0.08*exp (-x^2/50)*(4.2*x^2) = (0.08*4.2)*(exp (-x^2/50)*x^2)))
    ((mul_le_mul_of_nonneg_left (ray_both hx) (by norm_num : (0:ℝ) ≤ 0.08*4.2)).trans_eq
      (mul_assoc _ _ _).symm)

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleClip -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Wits.Uniform

theorem clip_cost (hv : |v| ≤ 65) (z : ℝ) :
    (v-clip 65 z)^2 ≤ (v-z)^2 := by
  have hs := abs_le.mp hv
  unfold clip
  rcases le_total z (-65) with hl|hl
  · rw [min_eq_right (by linarith),max_eq_left hl]
    nlinarith [sq_nonneg (z+65)]
  rcases le_total z 65 with hu|hu
  · rw [min_eq_right hu,max_eq_right hl]
  rw [min_eq_left hu,max_eq_right (by norm_num : (-65:ℝ) ≤ 65)]
  nlinarith [sq_nonneg (z-65)]

def cutRecv (y : ℝ) := clip 65 (recv classical y)

theorem receiver_cont : Continuous (recv classical) := by
  letI : IsProbabilityMeasure (classical.source.map I94) :=
    (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  exact post_cont _

theorem cut_good : Receiver cutRecv := by
  have hc := receiver_cont
  refine ⟨?_,fun _ => clip_bd (by norm_num) _⟩
  apply Continuous.measurable
  unfold cutRecv clip
  fun_prop

theorem clip_lowers (hx : x ∈ Ioo (-70.5:ℝ) 70.5) :
    payAt I94 cutRecv x ≤ payAt I94 (recv classical) x := by
  have hsig : |I94 x| ≤ 65 := by
    by_cases he : x=0
    · rw [I94,odd,if_pos he];norm_num
    exact (reference_inside hx he).le
  have hm := (signal_moment classical.source_moment.1 (reference_feasible classical)).2.1
  letI : IsProbabilityMeasure (classical.source.map I94) :=
    (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  have hg := post_growth hm
  have hi := R_integrable receiver_cont (Real.sqrt_nonneg _) hg (I94 x)
  unfold payAt row
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (gaussianPDFReal_nonneg ..)
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
    (.of_forall fun _ => clip_cost hsig _)

theorem core_le : optimal (aggregate priceCell (doubled pieces)) ≤ benchmark := by
  have h1 := physical_int (bounded_policy reference_meas reference_bound cut_good)
  have h2 := physical_int (reference_feasible classical)
  apply (inf_below (price_nonnegative all_reference.2) cut_good).trans
  rw [reference_integral cut_good,intervalIntegral.integral_of_le (by norm_num),
    benchmark,← h2.2]
  apply le_trans _ (setIntegral_le_integral h2.1 (s:=Ioc (-70.5) 70.5)
    (.of_forall fun _ => mul_nonneg (gaussianPDFReal_nonneg ..)
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _))))
  apply integral_mono_ae h1.1.integrableOn h2.1.integrableOn
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 70.5 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(-70.5:ℝ)) (b:=70.5)),
    ae_restrict_of_ae hne] with x hx hn
  exact clip_lowers ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleGlobal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem total_missing (hf : Receiver f) :
    (∫ x in coreᶜ, payAt I94 f x) ≤ missing := by
  let k := (0.08:ℝ)*4.2*(4970.25*exp (-99.405))
  obtain ⟨hl,hr,he⟩ := ray_total
  have hi : Integrable (fun x => k*(ray x+ray (-x))) := (hl.add hr).const_mul _
  have h : (∫ x, k*(ray x+ray (-x)))=missing := by
    rw [integral_const_mul,he];rfl
  rw [← h]
  apply le_trans _ (setIntegral_le_integral hi (s:=coreᶜ) ?_)
  · apply integral_mono_ae
      (physical_int (bounded_policy reference_meas reference_bound hf)).1.integrableOn
      hi.integrableOn
    filter_upwards [ae_restrict_mem (show MeasurableSet coreᶜ from measurableSet_Icc.compl)]
      with x hx
    exact omitted_payment hf hx
  filter_upwards with x
  exact mul_nonneg (by unfold k;positivity) (add_nonneg (ray_pos _) (ray_pos _))

theorem restore_bound : benchmark ≤ optimal (aggregate priceCell (doubled pieces)) + missing := by
  apply sub_le_iff_le_add.mp
  apply below_inf
  intro f hf
  have ha := bounded_policy reference_meas reference_bound hf
  have ht : benchmark ≤ classical.cost I94 f := refit classical.source_moment.1 ha _
  obtain ⟨hi,he⟩ := physical_int ha
  rw [← he,← integral_add_compl (show MeasurableSet core from measurableSet_Icc) hi] at ht
  rw [reference_integral hf,intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc]
  apply sub_le_iff_le_add.mpr
  exact ht.trans (add_le_add le_rfl (total_missing hf))

def atomOpt := optimal (aggregate estimate (doubled pieces))

theorem full_source_error :
    atomOpt-3/10^41 < benchmark ∧ benchmark < atomOpt+13/10^41 := by
  have hh := abs_lt.mp reference_quadrature
  have ht : missing < 1/10^40 := small_tail_scalar
  unfold atomOpt
  constructor
  · linarith only [hh.2,core_le]
  linarith only [hh.1,ht,restore_bound]

theorem full_source_absolute : |atomOpt-benchmark| < 13/10^41 := by
  rw [abs_lt]
  constructor <;> linarith only [full_source_error.1,full_source_error.2]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleRounded -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem optimized_rounded {cs : List Piece} (hs : Checked cs) :
    |optimal (aggregate fixedCell cs) - optimal (aggregate estimate cs)| ≤ roundCap :=
  inf_difference (unrounded_nonnegative hs.2) fun _ hf => all_rounded hs hf

theorem round_cap : roundCap < 1/10^52 := by norm_num [roundCap,unitErr,S]

def fixedRef := optimal (aggregate fixedCell (doubled pieces))
def fixedAnchor := optimal (aggregate fixedCell cellsD)
def centralOpt := optimal (aggregate priceCell cellsD)

theorem rounded_benchmark : |fixedRef-benchmark| < 2/10^40 := by
  have hb : |fixedRef-atomOpt| < 1/10^52 := lt_of_le_of_lt (optimized_rounded all_reference) round_cap
  have hn := abs_sub_le fixedRef atomOpt benchmark
  linarith only [hn,hb,full_source_absolute]

theorem rounded_anchor : |fixedAnchor-centralOpt| < 2/10^40 := by
  unfold fixedAnchor centralOpt
  have hb := lt_of_le_of_lt (optimized_rounded all_anchor) round_cap
  exact lt_of_le_of_lt (abs_sub_le _ (optimal (aggregate estimate cellsD)) _)
    ((add_lt_add hb anchor_quadrature).trans (by norm_num))

theorem upper_from_fixed (h : fixedRef ≤ 0.1669223101) : classical.optimum < 0.166922311 := by
  linarith only [eq_6_4_left,(abs_lt.mp rounded_benchmark).1,h]

end Wits.Gaussian.Reference.Rule
end
end
