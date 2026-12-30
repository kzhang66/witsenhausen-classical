/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracInStop
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Wits.BoxMoment
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11Growth
public import WitsBenchmark.V14SavingRows
public import WitsBenchmark.V14SavingCone_M
public import WitsBenchmark.V13ActTriangle_T_M
public import WitsBenchmark.V14SavingOuterTiltPrice
public import WitsBenchmark.V14GeoSharp

public import WitsBenchmark.V14GeoEnvelope
public import WitsBenchmark.V14GeoTailBound

public import WitsBenchmark.V14GeoArithmetic_M
public import WitsBenchmark.V14GeoExpTail_M
public import WitsBenchmark.V14SavingNearLimits
public import WitsBenchmark.V14CP61Drop

public import WitsBenchmark.V14GeoEffortBound
public import WitsBenchmark.V14SavingNearInduction



/- Source module: V14SavingNearNoise -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

theorem survival (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (hr : R h u ≤ 0.24) :
    let P := noise.real (Iic (-1.45));
    -4.2/2.30 < -Real.sqrt (0.24/P) ∧ -Real.sqrt (0.24/P) ≤ h (u + -1.45)-u := by
  let S := Iic (-1.45:ℝ)
  let P := noise.real S
  have hp : 0.073 < P := tail_145
  have hp' : 0 < P := by linarith only [hp]
  change -4.2/2.30 < -Real.sqrt (0.24/P) ∧ -Real.sqrt (0.24/P) ≤ _
  constructor
  · have ha := (Real.sqrt_lt' (by norm_num : (0:ℝ)<4.2/2.30)).mpr
      ((div_lt_iff₀ hp').mpr (by linarith only [hp]) : 0.24/P < (4.2/2.30)^2)
    linarith only [ha]
  by_cases hh : 0 ≤ h (u + -1.45)-u
  · exact le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) hh
  let k := (u-h (u + -1.45))^2
  have hi : Integrable (S.indicator (fun _ => k)) noise :=
    (integrable_const k).indicator measurableSet_Iic
  have hu : ∀ z, S.indicator (fun _ => k) z ≤ (u-h (u+z))^2 := by
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hx' : h (u+z) ≤ h (u + -1.45) := hm (add_le_add le_rfl hz)
      exact pow_le_pow_left₀ (by linarith only [hh] : 0 ≤ u-h (u + -1.45))
        (by linarith only [hx']) 2
    rw [indicator_of_notMem hz]
    exact sq_nonneg _
  have he := (integral_mono hi (R_integrable hc hb hg u) hu).trans hr
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_comm] at he
  have hm' := Real.le_sqrt_of_sq_le ((le_div_iff₀ hp').mpr he : (u-h (u + -1.45))^2 ≤ 0.24/P)
  linarith only [hm']

end Near
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingOuterTrace -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


theorem tail_cap : noise.real (Iic (-1.45)) ≤ 0.25 := by
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have he : noise.real (Iic (-1.45)) = TableBound.Q 1.45 := by
    conv_lhs => rw [← hn]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-1.45) = Ici 1.45 by ext;simp]
    rfl
  rw [he,TableBound.Q_area (by norm_num)]
  have hx : 0.9 ≤ unnorm true 1.45 :=
    le_trans (by norm_num [approx,element,baseTerm,Finset.sum_range_succ,Nat.factorial])
      (approx_bounds true 1 (x:=1.45) (by norm_num)).1
  have hy : 0.39 ≤ unitFactor := by
    have h := TableBound.normal_box.1
    norm_num [TableBound.prec,TableBound.cLow] at h
    linarith only [h]
  linarith only [mul_le_mul hy hx (by norm_num) norm_pos.le]

theorem F_control (ht : T ∈ p.canonical) (hj : 4.2 ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ 0.24) :
    Trace.F p.source (Iic r) T (T r) (-1.45) ≤ Real.sqrt (0.24/noise.real (Iic (-1.45))) ∧
    Trace.U p.source (Iic r) T (T r) (-1.45) < 3.3 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h₀ := (Remote.canonical_policy ht).opt r
  have hg : (0:ℝ) < 4.2 := by norm_num
  have hb := (lemma_E14 (Saving.pair ht) h₀ hg hj).1 (-1.45) (by norm_num)
  have hn := Saving.Near.survival (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hr
  let b := Trace.F p.source (Iic r) T (T r) (-1.45)
  let P := noise.real (Iic (-1.45))
  have hP : 0.073 < P := tail_145
  have hn₁ : -4.2/2.30 < -Real.sqrt (0.24/P) := hn.1
  have hn₂ : -Real.sqrt (0.24/P) ≤ p.fit T (T r + -1.45)-T r := hn.2
  have hs : 0 ≤ Real.sqrt (0.24/P) := Real.sqrt_nonneg _
  have he' : 0.7 ≤ Real.sqrt (0.24/P) := by
    have hh : P ≤ 0.25 := tail_cap
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (by linarith)).mpr (by linarith))
  have hf : b ≤ Real.sqrt (0.24/P) := by
    by_cases h : 1 ≤ 1.45*b
    · change barrier b _ ≤ _ at hb
      rw [barrier,max_eq_right (show 1- -(-1.45)*b ≤ 0 by linarith only [h]),
        zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at hb
      exact le_trans (le_max_left _ _) (hb.trans (max_le (by linarith only [hn₂]) hs))
    exact le_trans (by linarith only [h]) he'
  refine ⟨hf,?_⟩
  have h₁ := (switch_order (Saving.pair ht) h₀ hj).1
  have h₂ := (Saving.left_input (p:=p) ht.1.sig h₁).1 (T r + -1.45)
  have h₃ : 0 < prob p.source (Iic r) T (T r) (-1.45) := div_pos
    (P_pos (Saving.split_mass p r).1 (Saving.split_mass p r).2 ht.1.sig _) (phi_pos _ _)
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₃.le
  have h₅ : b < 1.83 := by linarith only [hf,hn₁]
  unfold b Trace.F at h₅
  rw [div_lt_iff₀ (by positivity)] at h₅
  unfold Trace.U at h₅ ⊢
  linarith only [h₄,h₅]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterPoint -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {θ : ℝ}

def budget (θ : ℝ) := factorFee θ 4.2

theorem budget_small (hθ : 0.61 ≤ θ) : 0 ≤ budget θ ∧ 3.3 * budget θ < 0.001 := by
  have he := reserve hθ
  rw [(max_reserve hθ).csSup_eq] at he
  exact ⟨mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (exp_pos _).le,he⟩

theorem term_nonneg (hl : 0 ≤ u-v) : 0 ≤ Trace.term u (-1.45) 0 v := by
  rw [Trace.term_exp,sub_zero]
  exact mul_nonneg hl (exp_pos _).le

theorem prior_likelihood (hy : 1.5 ≤ y) (hz : y ≤ z) (ha : 0 ≤ a-u)
    (hl : 4.2 ≤ u-v) :
    φ v (a+z) ≤ bell y * exp (-(u-v)*1.5-(u-v)^2/2) := by
  have ht : 0 ≤ y+(u-v) := by linarith
  have hu := pow_le_pow_left₀ ht (show y+(u-v) ≤ a+z-v by linarith) 2
  rw [φ,bell,normalize,normalize,mul_assoc]
  unfold W
  rw [← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) norm_pos.le
  have hh := mul_le_mul_of_nonneg_left hy (show 0 ≤ u-v by linarith)
  linarith only [hu,hh]

theorem relative_factor (hθ : 0.61 ≤ θ) (hl : 4.2 ≤ l) :
    (1+(l+0.46)/θ)^2 * exp (-l*1.5-l^2/2) ≤
      budget θ * (l * exp (-l * -1.45-l^2/2)) := by
  have ht : factorFee θ l ≤ budget θ :=
    (max_reserve hθ).2 (mem_image_of_mem _ hl)
  have hp : 0 < l := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht
    (mul_nonneg hp.le (exp_pos _).le))
  unfold factorFee
  rw [show ∀ (A B C : ℝ), A/l*B*(l*C)=A*(B*C) by intros;field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,← exp_add]
  congr 2
  ring

theorem prior_cost (hθ : 0.61 ≤ θ) (hy : 1.5 ≤ y) (hz : y ≤ z)
    (ha : a-u ∈ Icc (0:ℝ) 0.46) (hl : 4.2 ≤ u-v) :
    φ v (a+z) ≤ bell y * budget θ * Trace.term u (-1.45) 0 v ∧
    (a+θ-v)^2 * φ v (a+z) ≤ θ^2 * (bell y * budget θ * Trace.term u (-1.45) 0 v) := by
  let A := 1+((u-v)+0.46)/θ
  have ht : 0 < θ := by linarith
  have hh : 1 ≤ A := le_add_of_nonneg_right (div_nonneg (by linarith) ht.le)
  have hh' : 1 ≤ A^2 := one_le_pow₀ hh
  have h₁ : 0 ≤ bell y := (phi_pos 0 _).le
  have h₂ : 0 < φ v (a+z) := phi_pos _ _
  have hx : A^2 * φ v (a+z) ≤ bell y * budget θ * Trace.term u (-1.45) 0 v := by
    apply le_trans (mul_le_mul_of_nonneg_left (prior_likelihood hy hz ha.1 hl) (sq_nonneg A))
    rw [Trace.term_exp,sub_zero,mul_left_comm,mul_assoc (bell y)]
    exact mul_le_mul_of_nonneg_left (relative_factor hθ hl) h₁
  refine ⟨(le_mul_of_one_le_left h₂.le hh').trans hx,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (sq_nonneg θ))
  rw [← mul_assoc,← mul_pow]
  have he : θ*A = θ + ((u-v)+0.46) := by unfold A;field_simp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [ha.1])
    (by rw [he];linarith only [ha.2]) _) h₂.le


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterPrior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {θ c : ℝ}

theorem raw_integral (ht : Measurable T) (p : Parameters) (r u z : ℝ) :
    (∫ x in Iic r, Trace.term u z 0 (T x) ∂p.source) =
    tail p r * Trace.U p.source (Iic r) T u z := by
  have hh := tpos p r
  rw [Saving.left_formula ht]
  change _ = tail p r * (1/tail p r * _)
  rw [← mul_assoc,mul_one_div_cancel hh.ne',one_mul]
  simp only [Trace.term_exp,sub_zero]

theorem spent (ht : T ∈ p.canonical) (hj : 4.2 ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ 0.24) (hθ : 0.61 ≤ θ) (y : ℝ) :
    let G := fun x => bell y * budget θ * Trace.term (T r) (-1.45) 0 (T x)
    Integrable G p.source ∧ (∫ x in Iic r, G x ∂p.source) ≤ 0.001 * tail p r * bell y := by
  have h := (term_formula (μ:=p.source) ht.1.sig (T r) (-1.45) 0).1
  refine ⟨h.const_mul _,?_⟩
  rw [integral_const_mul,raw_integral ht.1.sig]
  have ht' := (F_control ht hj hr).2
  obtain ⟨h₁,h₂⟩ := budget_small hθ
  have h₃ := mul_le_mul_of_nonneg_left ht'.le h₁
  have h₄ := mul_nonneg (tpos p r).le (show 0 ≤ bell y from (phi_pos 0 _).le)
  linarith only [mul_le_mul_of_nonneg_right h₃ h₄,mul_le_mul_of_nonneg_right h₂.le h₄]

theorem prior_both (ht : T ∈ p.canonical) (hj : 4.2 ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ 0.24) (ha : a-T r ∈ Icc (0:ℝ) 0.46) (hc : r ≤ c)
    (hy : 1.5 ≤ y) (hz : y ≤ z) (hθ : 0.61 ≤ θ) :
    (∫ x in Iic r, piece T c (a+z) x ∂p.source) ≤ 0.001 * tail p r * bell y ∧
    (∫ x in Iic r, fee T c (a+z) (a+θ) x ∂p.source) ≤ θ^2 * (0.001 * tail p r * bell y) := by
  obtain ⟨hi,he⟩ := spent ht hj hr hθ y
  let G := fun x => bell y * budget θ * Trace.term (T r) (-1.45) 0 (T x)
  have hh : ∀ᵐ x ∂p.source.restrict (Iic r),
      piece T c (a+z) x ≤ G x ∧ fee T c (a+z) (a+θ) x ≤ θ^2*G x := by
    filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae (cutoff_ae p r)] with x hx hn
    have hx' := lt_of_le_of_ne (show x ≤ r from hx) hn
    have hv := (switch_order (Saving.pair ht) ((Remote.canonical_policy ht).opt r) hj).1 x hx'
    rw [fee,piece,indicator_of_mem (show x ∈ Iic c from hx'.le.trans hc)]
    exact prior_cost hθ hy hz ha (by linarith only [hv])
  constructor
  · exact le_trans (integral_mono_ae (piece_int ht.1.sig p _ _).integrableOn hi.integrableOn
      (hh.mono fun _ hx => hx.1)) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← integral_const_mul]
  exact integral_mono_ae (fee_int ht _ _ _).integrableOn (hi.const_mul _).integrableOn
    (hh.mono fun _ hx => hx.2)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterSlabs -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A Q L θ : ℝ}

def Active (T : ℝ → ℝ) (a q : ℝ) :=
  ∀ x ∈ Ioo a (a+q), T x-a ∈ Icc 0 (0.20*(x-a))

def joint (Q : ℝ) (i : ℕ) := min (i/4:ℝ) Q

theorem joint_le (hQ : Q ∈ Icc (0:ℝ) 5.75) (i : ℕ) :
    joint Q i ∈ Icc 0 Q ∧ joint Q i ≤ joint Q (i+1) := by
  unfold joint
  exact ⟨⟨le_min (by positivity) hQ.1,min_le_right _ _⟩,min_le_min_right Q (by push_cast;linarith)⟩

def slab (p : Parameters) (A Q y : ℝ) (i : ℕ) :=
  weight p A Q (joint Q i) (joint Q (i+1))*bell (y-0.20 * (joint Q (i+1)))

def envelope (p : Parameters) (A Q L y : ℝ) :=
  ((1.001*tail p (A-L)-tail p A)*bell y +
    ∑ i ∈ Finset.range 23, (tail p (A+joint Q i)-tail p (A+joint Q (i+1)))*
      bell (y-0.20 * (joint Q (i+1))))/tail p (A+Q)

theorem slab_control (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 5.75) (hw : Active T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    (accum p T (a+q) (a+z) (a+Q)-accum p T (a+q) (a+z) a)/tail p (a+q) ≤
      ∑ i ∈ Finset.range 23, slab p A Q y i := by
  let F := fun i => accum p T (a+q) (a+z) (a+joint Q i)/tail p (a+q)
  have h' : F 23-F 0 ≤ ∑ i ∈ Finset.range 23, slab p A Q y i := by
    rw [← Finset.sum_range_sub F 23]
    apply Finset.sum_le_sum
    intro i _
    have hd := (joint_le hQ i).1
    have he := (joint_le hQ (i+1)).1
    have hh : joint Q (i+1) ∈ Icc (0:ℝ) 5.75 := ⟨he.1,he.2.trans hQ.2⟩
    unfold F slab
    rw [← sub_div]
    apply step_upper ht hp ha hq (joint_le hQ i).2 he.2 _ hy
      (by linarith only [hc,hh.2])
    intro x hx hr
    have hv := hw x ⟨by linarith [hx.1,hd.1],hr⟩
    linarith only [hv.2,hx.2]
  have h0 : joint Q 0 = 0 := by simp [joint,hQ.1]
  have h1 : joint Q 23 = Q := by unfold joint;exact min_eq_right (by norm_num; linarith [hQ.2])
  unfold F at h'
  rwa [h1,h0,add_zero,← sub_div] at h'


theorem envelope_sum (p : Parameters) (A Q L y : ℝ) :
    envelope p A Q L y =
      0.001 * (tail p (A-L) / tail p (A+Q)) * bell y + weight p A Q (-L) 0*bell y +
      ∑ i ∈ Finset.range 23, slab p A Q y i := by
  unfold envelope slab weight
  rw [add_div,Finset.sum_div,add_zero,show A+(-L)=A-L by ring]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  ring


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterScale -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A Q L c : ℝ}

theorem shifted_block (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hx : r ≤ a+x) (hx' : x ≤ Q) :
    p.source.real (Ioc r (a+x)) / tail p (a+q) ≤ weight p A Q (-L) x := by
  rw [weight_eq p A Q (by linarith : -L ≤ x)]
  apply le_trans _ (block_mono hp ha hq hx')
  exact div_le_div_of_nonneg_right
    (measureReal_mono (Ioc_subset_Ioc_left (by linarith))) (tpos p _).le

theorem scaled_mass (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hx : r ≤ a+q) :
    tail p r / tail p (a+q) ≤ tail p (A-L) / tail p (A+Q) := by
  have h := shifted_block hp ha hq hr (show r ≤ a+Q by linarith) le_rfl
  rw [weight,span p (by linarith : r ≤ a+Q),show A+ -L=A-L by ring,sub_div,sub_div,
    div_self (tpos p (A+Q)).ne'] at h
  have h₁ : tail p (a+Q) ≤ tail p (a+q) := measureReal_mono (Ioi_subset_Ioi (by linarith))
  linarith only [h, (div_le_one (tpos p (a+q))).mpr h₁]

theorem sum_bound (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q) (hQ : 0 ≤ Q)
    (hr : a-r ≤ L) (hx : r ≤ a) (hc : 0 ≤ c) (hi : Integrable f p.source)
    (h₀ : (∫ x in Iic r, f x ∂p.source) ≤ c * (0.001 * tail p r * bell y))
    (h₁ : ∀ x ∈ Ioc r a, f x ≤ c * bell y)
    (h₂ : (∫ x in Ioi a, f x ∂p.source)/tail p (a+q) ≤
      c * ∑ i ∈ Finset.range 23, slab p A Q y i) (hq' : 0 ≤ q) :
    (∫ x, f x ∂p.source)/tail p (a+q) ≤ c * envelope p A Q L y := by
  have hm := shifted_block hp ha hq hr (show r ≤ a+0 by linarith) hQ
  rw [add_zero] at hm
  have hb : 0 ≤ bell y := (phi_pos 0 y).le
  have h₃ : (∫ x in Ioc r a, f x ∂p.source)/tail p (a+q) ≤
      weight p A Q (-L) 0 * (c*bell y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (mul_nonneg hc hb))
    rw [div_mul_eq_mul_div,mass_const]
    exact div_le_div_of_nonneg_right
      (setIntegral_mono_on hi.integrableOn (integrable_const _) measurableSet_Ioc h₁)
        (tpos p _).le
  have h₄ := mul_le_mul_of_nonneg_right (scaled_mass hp ha hq hr (by linarith))
    (mul_nonneg hc (mul_nonneg (show (0:ℝ) ≤ 0.001 by norm_num) hb))
  have h₅ := div_le_div_of_nonneg_right h₀ (tpos p (a+q)).le
  have hu : Iic a = Iic r ∪ Ioc r a := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · exact fun hz => or_iff_not_imp_left.mpr fun hx' => ⟨lt_of_not_ge hx',hz⟩
    exact fun h => h.elim (fun hx' => hx'.trans hx) And.right
  have hd : Disjoint (Iic r) (Ioc r a) := disjoint_left.mpr fun _ h h' => not_lt.mpr h h'.1
  rw [← integral_add_compl (s:=Iic a) measurableSet_Iic hi,compl_Iic,hu,setIntegral_union
    hd measurableSet_Ioc hi.integrableOn hi.integrableOn,
    add_div,add_div,envelope_sum]
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ h₅ ⊢
  linarith only [h₂,h₃,h₄,h₅]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterRetained -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

theorem retained_mass (hp : p.σ=5) (hr : 11.2 ≤ r) : 0.95 < p.source.real (Iic r) := by
  have h1 : unitFactor ≤ 0.4 := by
    have hu := TableBound.normal_box.2
    norm_num only [TableBound.prec,TableBound.cHigh] at hu
    linarith
  have h2 : 7 ≤ exp (11.2^2/50) := by
    have hh := pow_le_pow_left₀ (by norm_num)
      (Real.add_one_le_exp (11.2^2/50/40)) 40
    rw [← exp_nat_mul,show ((40:ℕ):ℝ)*(11.2^2/50/40)=11.2^2/50 by norm_num] at hh
    exact le_trans (by norm_num) hh
  have h3 := strict_revenue hp 11.2
  have h4 : dens p 11.2 ≤ 0.012 := by
    rw [Numbers.source_density hp,div_le_iff₀ (exp_pos _)]
    linarith only [h1,h2]
  have h5 : tail p r ≤ tail p 11.2 := measureReal_mono (Ioi_subset_Ioi hr)
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]
  change 0.95 < 1-tail p r
  linarith only [h3,h4,h5]

theorem remaining_growth (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 41) (y : ℝ) :
    let μ := kept p.source (Iic r) T
    Real.sqrt (∫ u, (u-a)^2 ∂μ) < 50 ∧
    |Packet.H p.source (Iic r) T (a+y)-a| ≤ 2*|y| + 50 := by
  have hs := ht.1.sig
  letI := cond_isProbabilityMeasure (source_halves p r).1
  let μ := kept p.source (Iic r) T
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  obtain ⟨hi,hn⟩ := conditional_norm ht hk hp hr
  have hv : Integrable (fun u => u) μ :=
    ((memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  constructor
  · apply lt_of_le_of_lt (Real.sqrt_le_sqrt (prior_bound hv hi a))
    rw [Real.sqrt_sq (by positivity)]
    linarith only [norm_number hp,ha,hn]
  have h0 := norm_number hp
  obtain ⟨h1,h2,h3⟩ := posterior_bound hi (a+y)
  have h4 := le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)
  have h5 := abs_add_le (post μ (a+y)-(a+y)) y
  rw [show post μ (a+y)-(a+y)+y = post μ (a+y)-a by ring] at h5
  change |post μ (a+y)-a| ≤ _
  change |post μ (a+y)-(a+y)| ≤ _ at h4
  linarith only [h4,h5,h0,hn,ha,abs_add_le a y]

theorem tail_point (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 41) (hv : v ∈ Icc (5:ℝ) 10)
    (hy : |y| ≤ 18+s) (hl : 0 ≤ l) (hs : 0 ≤ s) (he : |y-v|=l+s) :
    observation_loss p T r a v y ≤ bell l * ((120+2*s)^2*exp (-(l*s))) := by
  have hb := (remaining_growth ht hk hp hr ha y).2
  have h1 := (sum_harm ((density_data ht r).2 (a+y)) (phi_pos (a+v) (a+y)).le).2
  have h2 := h1.trans (projected_decay hl hs he)
  have h3 : |a+v-Packet.H p.source (Iic r) T (a+y)| ≤ 120+2*s := by
    rw [abs_le]
    constructor <;> linarith [hv.1,hv.2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  unfold observation_loss
  rw [← sq_abs,mul_comm _ (exp _),← mul_assoc]
  exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) h3 _) (sq_nonneg _)
    (mul_nonneg (phi_pos 0 _).le (exp_pos _).le)

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterMoment -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


theorem identity (u v x : ℝ) :
    (u-v)*φ v (u+x) = bell x * Trace.term u x 0 v := by
  rw [Trace.term,sub_zero,bell,φ,normalize,normalize]
  have h := (Wpos x 0).ne'
  field_simp

theorem deficit_moment (ht : T ∈ p.canonical) (hr : r ≤ t) (y : ℝ) :
    T r*(∫ x, piece T t (T r+y) x ∂p.source) -
        (∫ x, T x*piece T t (T r+y) x ∂p.source) ≤
      bell y * (tail p r * Trace.U p.source (Iic r) T (T r) y) := by
  have hi := (piece_int ht.1.sig p t (T r+y)).const_mul (T r)
  have hj := weighted_signal ht t (T r+y)
  have hk := ((term_formula (μ:=p.source) ht.1.sig (T r) y 0).1.const_mul
    (bell y)).indicator (measurableSet_Iic (a:=r))
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  rw [← raw_integral ht.1.sig,← integral_const_mul,← integral_const_mul,← integral_sub hi hj,
    ← integral_indicator measurableSet_Iic]
  apply integral_mono (hi.sub hj) hk
  intro x
  rw [Pi.sub_apply,← sub_mul]
  by_cases hx : x ∈ Iic r
  · rw [indicator_of_mem hx,piece,indicator_of_mem (show x ∈ Iic t from le_trans hx hr)]
    exact (identity _ _ _).le
  rw [indicator_of_notMem hx]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm (le_of_lt (not_le.mp hx)))) (piece_nn _ _ _ _)

theorem U_decay (ht : T ∈ p.canonical) (hj : 4.2 ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ 0.24) (hy : 1.5 ≤ y) (hz : y ≤ z) :
    Trace.U p.source (Iic r) T (T r) z ≤ 3.3 * exp (-(4.2*(1.45+y))) := by
  have h₁ := (switch_order (Saving.pair ht) ((Remote.canonical_policy ht).opt r) hj).1
  have h₂ := (Saving.left_input (p:=p) ht.1.sig h₁).2
  obtain ⟨ha,hb⟩ := Saving.split_mass p r
  have hd := Trace.decay ha hb ht.1.sig h₂ (by norm_num)
    (show -1.45 ≤ z by linarith)
  exact hd.trans (mul_le_mul (F_control ht hj hr).2.le (exp_le_exp.mpr (by linarith))
    (exp_pos _).le (by norm_num))


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterEnvelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A Q L θ : ℝ}

structure Frame (p : Parameters) (T : ℝ → ℝ) (r a q : ℝ) : Prop where
  jump : 4.2 ≤ T r-leftSignal T r
  risk : R (p.fit T) (T r) ≤ 0.24
  offset : a-T r ∈ Icc (0:ℝ) 0.46
  before : r ≤ a
  prior : ∀ x ≤ a, T x ≤ a
  nonneg : 0 ≤ q
  live : Active T a q

theorem current_part (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 5.75) (hw : Active T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    (∫ x in Ioi a, piece T (a+q) (a+z) x ∂p.source) / tail p (a+q) ≤
      ∑ i ∈ Finset.range 23, slab p A Q y i := by
  have hi := piece_int ht p (a+q) (a+z)
  have he := integral_add_compl (s:=Iic a) measurableSet_Iic hi
  have hh := slab_control ht hp ha hq hQ hw hy hc
  rw [compl_Iic] at he
  unfold accum at hh
  rwa [piece_whole T p (by linarith : a+q ≤ a+Q),← he,add_sub_cancel_left] at hh

theorem prefix_bound (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hQ : Q ∈ Icc (0:ℝ) 5.75) (hw : Frame p T r a q)
    (hy : y ≤ z) (hc : 1.5 ≤ y) :
    Packet.P p.source (Iic (a+q)) T (a+z) ≤ envelope p A Q L y := by
  have hx := hw.before.trans (le_add_of_nonneg_right hw.nonneg)
  have hh := (prior_both ht hw.jump hw.risk hw.offset hx hc hy (le_refl 0.61)).1
  rw [prefix_integral ht.1.sig,← one_mul (envelope _ _ _ _ _)]
  apply sum_bound hp ha hq hQ.1 hr hw.before (by norm_num) (piece_int ht.1.sig p _ _)
    (by rwa [one_mul]) _ _ hw.nonneg
  · intro x h
    rw [one_mul,piece,indicator_of_mem (show x ∈ Iic (a+q) from
      h.2.trans (le_add_of_nonneg_right hw.nonneg))]
    simpa only [sub_zero] using upper_φ (show T x-a ≤ 0 from sub_nonpos.mpr (hw.prior x h.2))
      hy (by linarith : 0 ≤ y)
  rw [one_mul]
  exact current_part ht.1.sig hp ha hq hQ hw.live hy hc

theorem active_price (ht : T ∈ p.canonical) (hw : Active T a q)
    (hq : q ≤ 5.75) (hθ : 0.61 ≤ θ) (z : ℝ) :
    (∫ x in Ioi a, fee T (a+q) (a+z) (a+θ) x ∂p.source) ≤
      θ^2 * ∫ x in Ioi a, piece T (a+q) (a+z) x ∂p.source := by
  rw [← integral_const_mul]
  apply integral_mono_ae (fee_int ht _ _ _).integrableOn
    ((piece_int ht.1.sig p _ _).const_mul (θ^2)).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (cutoff_ae p (a+q))] with x hx hn
  by_cases hh : x ∈ Iic (a+q)
  · have hxr := lt_of_le_of_ne (show x ≤ a+q from hh) hn
    obtain ⟨h1,h2⟩ := hw x ⟨hx,hxr⟩
    have h₀ : (a+θ-T x)^2 ≤ θ^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
    exact mul_le_mul_of_nonneg_right h₀ (piece_nn T _ _ _)
  simp [fee,piece,hh]

theorem price_bound (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hQ : Q ∈ Icc (0:ℝ) 5.75) (hw : Frame p T r a q)
    (hy : y ≤ z) (hc : 1.5 ≤ y) (hθ : 0.61 ≤ θ) (h₂ : 2 ≤ θ*y) :
    (∫ x, fee T (a+q) (a+z) (a+θ) x ∂p.source) / tail p (a+q) ≤
      θ^2 * envelope p A Q L y := by
  have hx := hw.before.trans (le_add_of_nonneg_right hw.nonneg)
  have hh := (prior_both ht hw.jump hw.risk hw.offset hx hc hy hθ).2
  apply sum_bound hp ha hq hQ.1 hr hw.before (sq_nonneg _) (fee_int ht _ _ _) hh _ _ hw.nonneg
  · intro x h
    rw [fee,piece,indicator_of_mem (show x ∈ Iic (a+q) from
      h.2.trans (le_add_of_nonneg_right hw.nonneg))]
    exact left_fee (by linarith) hc hy h₂ (sub_nonpos.mpr (hw.prior x h.2))
  apply le_trans (div_le_div_of_nonneg_right (active_price ht hw.live (hq.trans hQ.2) hθ z)
    (tpos p _).le)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (current_part ht.1.sig hp ha hq hQ hw.live hy hc) (sq_nonneg _)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterDeficit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


theorem numerator_drop (hp : p.σ=5) (ha : 10 ≤ a) (hq : 1.2 ≤ q) :
    2 * dens p (a+q) < dens p (a-1.9) := by
  rw [dens_exp hp,dens_exp hp,mul_left_comm]
  have hu : 1 ≤ (-(1/50)*(a-1.9)^2) - (-(1/50)*(a+q)^2) := by
    nlinarith only [ha,hq,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hq),
      sq_nonneg (q-1.2)]
  have hh := lt_of_lt_of_le (show 2 < exp 1 by linarith only [Real.exp_one_gt_d9])
    (exp_le_exp.mpr hu)
  rw [exp_sub,lt_div_iff₀ (exp_pos _)] at hh
  exact mul_lt_mul_of_pos_left hh (div_pos norm_pos (by norm_num))

theorem remaining_mass (hp : p.σ=5) (ha : 10 ≤ a) (hr : 1.9 ≤ a-r) (hq : 1.2 ≤ q) :
    0.5 < 1 - tail p (a+q) / tail p r := by
  have hl := hazard_mono hp (show a-1.9 < a+q by linarith only [hq])
  unfold hazard at hl
  rw [div_lt_div_iff₀ (tpos _ _) (tpos _ _)] at hl
  have h₁ := mul_lt_mul_of_pos_right (numerator_drop hp ha hq) (tpos p (a+q))
  have h₂ : 2 * tail p (a+q) < tail p (a-1.9) := by
    have hh : 0 < dens p (a+q) := by rw [dens_exp hp];exact mul_pos (div_pos norm_pos (by norm_num)) (exp_pos _)
    exact lt_of_mul_lt_mul_left (by linarith only [h₁,hl]) hh.le
  have h₃ : tail p (a-1.9) ≤ tail p r := measureReal_mono (Ioi_subset_Ioi (by linarith only [hr]))
  rw [lt_sub_comm,div_lt_iff₀ (tpos _ _)]
  linarith only [h₂,h₃]

theorem final_deficit (hp : p.σ=5) (ha : 10 ≤ a) (hr : 1.9 ≤ a-r) (hq : 1.2 ≤ q)
    (hy : 1.5 ≤ y) : 3.3 * exp (-(4.2*(1.45+y))) / (1-tail p (a+q)/tail p r) < 0.00004 :=
  further_deficit hy (remaining_mass hp ha hr hq)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterPosterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


theorem upper_value (hw : Frame p T r a q) (hq : q ≤ 5.75)
    (hx : x < a+q) : T x ≤ a+1.15 := by
  rcases le_or_gt x a with h|h
  · linarith only [hw.prior x h]
  linarith only [(hw.live x ⟨h,hx⟩).2,hx,hq]

theorem current_lower (ht : T ∈ p.canonical) (hw : Frame p T r a q)
    (hy : 1.5 ≤ y) (hq : q ≤ 5.75) :
    (tail p r - tail p (a+q))*bell (a+y-T r) ≤
      ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have hr := hw.before.trans (le_add_of_nonneg_right hw.nonneg)
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  rw [← span p hr,show a+y-T r=y+(a-T r) by ring]
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc r (a+q))
    (piece_int ht.1.sig p _ _) (.of_forall fun x => piece_nn T _ _ _))
  apply piece_lower ht.1.sig p measurableSet_Ioc (fun x hx => hx.2)
  exact fun x hx h => ⟨by linarith only [hm hx.1.le],by linarith only [upper_value hw hq h,hy]⟩

theorem deficit_scaled (hp : p.σ=5) (ha : 10 ≤ a) (hr : 1.9 ≤ a-r) (hq : 1.2 ≤ q)
    (hy : 1.5 ≤ y) :
    tail p r * (3.3*exp (-(4.2*(1.45+y)))) ≤ 0.00004*(tail p r-tail p (a+q)) := by
  have he := final_deficit hp ha hr hq hy
  rw [div_lt_iff₀ (lt_trans (by norm_num) (remaining_mass hp ha hr hq))] at he
  have hh := mul_le_mul_of_nonneg_left he.le (tpos p r).le
  rw [mul_left_comm (tail p r) 0.00004,mul_sub,mul_one,mul_div_cancel₀ _ (tpos p r).ne'] at hh
  exact hh

theorem posterior_lower (ht : T ∈ p.canonical) (hp : p.σ=5)
    (ha : 10 ≤ a) (hr : 1.9 ≤ a-r) (hq : 1.2 ≤ q) (hq' : q ≤ 5.75)
    (hw : Frame p T r a q) (hy : 1.5 ≤ y) :
    T r-0.00004 ≤ Packet.H p.source (Iic (a+q)) T (a+y) := by
  let w := a+y-T r
  have hr' := hw.before.trans (le_add_of_nonneg_right hw.nonneg)
  have hh := deficit_moment ht hr' w
  rw [show T r+w=a+y by unfold w;ring] at hh
  have hs := U_decay ht hw.jump hw.risk hy (show y ≤ w by unfold w;linarith only [hw.offset.1])
  have he := (mul_le_mul_of_nonneg_left hs (tpos p _).le).trans (deficit_scaled hp ha hr hq hy)
  have hm := hh.trans (mul_le_mul_of_nonneg_left he (show 0 ≤ bell w from (phi_pos 0 _).le))
  have hl := current_lower ht hw hy hq'
  apply le_of_mul_le_mul_left _ ((density_data ht (a+q)).2 (a+y))
  rw [retained_first ht,prefix_integral ht.1.sig,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  unfold w at hm
  linarith only [hm,hl]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterDecay -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def tailCost (l s : ℝ) := (120+2*s)^2*exp (-(l*s))

theorem exp_tail (hl : 0 < l) :
    IntegrableOn (tailCost l) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), tailCost l s) = 14400/l+480/l^2+8/l^3 := by
  let F := fun (k : ℕ) (s : ℝ) => s^k*exp (-(l*s))
  have h0 : IntegrableOn (F 0) (Ioi 0) := expMomentInt hl 0
  have h1 : IntegrableOn (F 1) (Ioi 0) := expMomentInt hl 1
  have h2 : IntegrableOn (F 2) (Ioi 0) := expMomentInt hl 2
  have ht : IntegrableOn (fun s => 14400*F 0 s+480*F 1 s) (Ioi 0) :=
    (h0.const_mul _).add (h1.const_mul _)
  have he : tailCost l = fun s => (14400*F 0 s+480*F 1 s)+4*F 2 s := by
    funext s
    unfold tailCost F
    ring
  rw [he]
  refine ⟨ht.add (h2.const_mul _),?_⟩
  rw [integral_add ht (h2.const_mul _),integral_add (h0.const_mul _) (h1.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  unfold F
  rw [expMoment hl,expMoment hl,expMoment hl]
  norm_num [Nat.factorial]
  ring

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterOmitted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def debit (l : ℝ) := bell l*(14400/l+480/l^2+8/l^3)

theorem below_tail (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 41) (hv : v ∈ Icc (5:ℝ) 10) :
    (∫ y in Iio (1.5:ℝ), observation_loss p T r a v y) ≤ debit (v-1.5) := by
  let F := observation_loss p T r a v
  have he : (∫ y in Iio (1.5:ℝ), F y) = ∫ s in Ioi (0:ℝ), F (1.5-s) := by
    rw [← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi,
      ← integral_sub_left_eq_self _ volume 1.5]
    apply integral_congr_ae
    filter_upwards with s
    simp [indicator]
  obtain ⟨hi,h1⟩ := exp_tail (by linarith [hv.1] : 0 < v-1.5)
  change (∫ y in Iio (1.5:ℝ), F y) ≤ _
  rw [he,debit,← h1,← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun s => loss_nonnegative ht _ _ _ _)
    (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  exact tail_point ht hk hp hr ha hv (abs_le.mpr ⟨by linarith,by linarith⟩)
    (by linarith [hv.1]) hs'.le (by rw [abs_of_nonpos (by linarith [hv.1])];ring)

theorem above_tail (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 41) (hv : v ∈ Icc (5:ℝ) 10) :
    (∫ y in Ioi (18:ℝ), observation_loss p T r a v y) ≤ debit (18-v) := by
  let F := observation_loss p T r a v
  have he : (∫ y in Ioi (18:ℝ), F y) = ∫ s in Ioi (0:ℝ), F (18+s) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self _ (18:ℝ)]
    apply integral_congr_ae
    filter_upwards with s
    simp [indicator]
  obtain ⟨hi,h1⟩ := exp_tail (by linarith [hv.2] : 0 < 18-v)
  change (∫ y in Ioi (18:ℝ), F y) ≤ _
  rw [he,debit,← h1,← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun s => loss_nonnegative ht _ _ _ _)
    (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  exact tail_point ht hk hp hr ha hv (abs_le.mpr ⟨by linarith,by linarith⟩)
    (by linarith [hv.2]) hs'.le (by rw [abs_of_nonneg (by linarith [hv.2])];ring)

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterFrame -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near

theorem min_incoming (hi : IncomingData T f r a) : 1.9 ≤ a-r :=
  (limits a).1.trans hi.length.1

theorem frame_from (ht : T ∈ p.canonical)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q) :
    Frame p T r a q := by
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) ho.lower
  have hk := ho.slab 0 ⟨le_rfl,hq.le⟩
  simp only [sideValue,if_neg hq.ne,add_zero,mul_zero] at hk
  have ha : T a = a := by linarith only [hk.2.1,hk.2.2.2.1]
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  refine ⟨hi.jump.le,hi.traceRisk.le,Ioo_subset_Icc_self hi.offset,by linarith only [min_incoming hi],
    fun x hx => (hm hx).trans_eq ha,hq.le,?_⟩
  intro x hx
  have he : x-a < q := by linarith only [hx.2]
  have hf := ho.slab (x-a) ⟨sub_nonneg.mpr hx.1.le,he.le⟩
  simp only [sideValue,if_neg he.ne,add_sub_cancel] at hf
  exact ⟨hf.2.1,hf.2.2.2.1⟩

theorem displacement (hi : IncomingData T f r a) :
    a-T r < boundSlope a*(a-r) := by
  obtain ⟨β,_,_,_,_,he,hh,_,hs,_⟩ := hi.profile
  have hr : r < a := by linarith only [min_incoming hi]
  let G := inverseBranch f a
  have h1 : ContinuousOn G (Icc r a) := fun x hx => (hs x hx).1.continuousAt.continuousWithinAt
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope G (deriv G) hr h1
    (fun x hx => (hs x (Ioo_subset_Icc_self hx)).1.differentiableAt.hasDerivAt)
  have hb := hd.symm.trans_lt (hs x (Ioo_subset_Icc_self hx)).2.2
  unfold G at hb
  rwa [he,hh,div_lt_iff₀ (sub_pos.mpr hr)] at hb

def RadiusOK (a L d : ℝ) :=
  (a < 20 ∧ L ≤ 2.7 ∧ d=0.26) ∨ (a < 20 ∧ L ≤ 3.65 ∧ d=0.35) ∨ d=0.46

theorem deficit_radius (hi : IncomingData T f r a) (hd : RadiusOK a (a-r) d) :
    a-T r+0.00004 < d := by
  have hb := displacement hi
  have hl := hi.length.2
  have hh := (limits a).2.1
  unfold boundSlope at hb
  rcases hd with ⟨ha,hr,rfl⟩|⟨ha,hr,rfl⟩|rfl
  · rw [if_pos ha] at hb
    linarith
  · rw [if_pos ha] at hb
    linarith
  split at hb
  · rw [maxLength,if_pos (by linarith)] at hl
    linarith
  linarith

theorem lower_radius (ht : T ∈ p.canonical) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hd : RadiusOK a (a-r) d) (hy : 1.5 ≤ y) :
    -d ≤ Packet.H p.source (Iic (a+q)) T (a+y) - a := by
  have hh := posterior_lower ht hp (by linarith only [hi.first] : 10 ≤ a)
    (min_incoming hi) ho.lower ho.upper (frame_from ht hi ho) hy
  linarith only [hh,deficit_radius hi hd]


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterMix -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {A Q L θ U : ℝ}

theorem crude_mix {P H : ℝ} (hp : 0 < P) (hq : 0 < q)
    (ha : P ≤ A) (hb : q ≤ B) (hl : -d ≤ H) (hu : H ≤ v) :
    harm P q*(v-H)^2 ≤ (v+d)^2 * harm A B := by
  have h1 : harm P q ≤ harm A B := by
    apply le_trans (lower_harm hp hq.le ha)
    rw [show harm A q = harm q A by unfold harm;ring,show harm A B = harm B A by unfold harm;ring]
    exact lower_harm hq (hp.le.trans ha) hb
  rw [mul_comm (harm P q)]
  exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) 2)
    h1 (sum_harm hp hq.le).1 (sq_nonneg _)


theorem branch_mix (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hQ : Q ≤ 5.75) (hi : IncomingData T (R (p.fit T)) r a)
    (ho : Reach T (R (p.fit T)) a q) (hd : RadiusOK a (a-r) d)
    (hy : y ≤ z) (hc : 1.5 ≤ y) (hv : 1.15 ≤ v)
    (hU : envelope p A Q L y ≤ U) (hB : φ (a+v) (a+z) ≤ B) :
    let P := Packet.P p.source (Iic (a+q)) T (a+z)
    let H := Packet.H p.source (Iic (a+q)) T (a+z)
    let θ := v*B/(U+B)
    let F := harm P (φ (a+v) (a+z))*(a+v-H)^2
    F ≤ (v+d)^2*harm U B ∧ (max (2/y) 0.61 ≤ θ → F ≤ v^2*harm U B) := by
  have hw := frame_from ht hi ho
  have h2 : Q ∈ Icc (0:ℝ) 5.75 := ⟨hw.nonneg.trans hq,hQ⟩
  have hu := (prefix_bound ht hp ha hq hr h2 hw hy hc).trans hU
  have hP := (density_data ht (a+q)).2 (a+z)
  have hφ := phi_pos (a+v) (a+z)
  have hl := lower_radius ht hp hi ho hd (hc.trans hy)
  have hh := kept_upper (source_halves p (a+q)).1 ht.1.sig (fun x hx => upper_value hw ho.upper hx) (a+z)
  dsimp only
  constructor
  · rw [show a+v-Packet.H p.source (Iic (a+q)) T (a+z) =
      v-(Packet.H p.source (Iic (a+q)) T (a+z)-a) by ring]
    exact crude_mix hP hφ hu hB hl (by linarith only [hh,hv])
  intro h
  have h3 := (le_max_right _ _).trans h
  have h4 := (div_le_iff₀ (by linarith : 0 < y)).mp ((le_max_left _ _).trans h)
  have ht' := price_bound ht hp ha hq hr h2 hw hy hc h3 h4
  exact sharp_mix hP hφ (hP.trans_le hu) hB rfl
    ((conditional_jensen ht _ _ _).trans (ht'.trans (mul_le_mul_of_nonneg_left hU (sq_nonneg _))))


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterObservations -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def obs (n : ℕ) : ℝ := 1.5+(n:ℝ)*0.01

theorem obs_lo (n : ℕ) : 1.5 ≤ obs n := by
  unfold obs
  exact le_add_of_nonneg_right (by positivity)

theorem next_obs (n : ℕ) : obs (n+1) = obs n+0.01 := by
  unfold obs
  rw [Nat.cast_succ]
  ring


open Saving.Near
variable {A Q L U : ℝ}

def coverB (v y : ℝ) := bell (max 0 (max (y-v) (v-(y+0.01))))

def obsCap (d v U B y : ℝ) :=
  if max (2/y) 0.61 < v*B/(U+B) then v^2*harm U B else (v+d)^2*harm U B

def obsTable (d v : ℝ) (U B : ℝ → ℝ) :=
  (∑ i ∈ Finset.range 1650, 0.01*obsCap d v (U (obs i)) (B (obs i)) (obs i)) +
    debit (v-1.5) + debit (18-v)

theorem obs_point (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hQ : Q ≤ 5.75) (hi : IncomingData T (R (p.fit T)) r a)
    (ho : Reach T (R (p.fit T)) a q) (hd : RadiusOK a (a-r) d)
    (hc : 1.5 ≤ y) (hv : 1.15 ≤ v) (hz : z ∈ Icc y (y+0.01))
    (hU : envelope p A Q L y ≤ U) (hB : coverB v y ≤ B) :
    observation_loss p T (a+q) a v z ≤ obsCap d v U B y := by
  have hb := branch_mix ht hp ha hq hr hQ hi ho hd hz.1 hc hv hU
    ((Geo.observation_box hz).trans hB)
  dsimp only [obsCap,observation_loss]
  split
  · exact hb.2 (le_of_lt (by assumption))
  exact hb.1

theorem obs_sum {C : ℝ → ℝ} (hi : Integrable f)
    (hb : ∀ y, 1.5 ≤ y → ∀ z ∈ Icc y (y+0.01), f z ≤ C y) (n : ℕ) :
    (∫ x in (1.5:ℝ)..obs n, f x) ≤ ∑ i ∈ Finset.range n, 0.01*C (obs i) := by
  induction n with
  | zero => simp [obs]
  | succ n ih =>
    rw [next_obs,Finset.sum_range_succ,← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=obs n)) hi.intervalIntegrable]
    refine add_le_add ih ?_
    have hh := intervalIntegral.integral_mono_on (by linarith : obs n ≤ obs n+0.01)
      hi.intervalIntegrable intervalIntegrable_const (hb _ (obs_lo n))
    rwa [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hh

theorem obs_total {C : ℝ → ℝ} (h0 : ∀ z, 0 ≤ f z)
    (hb : ∀ y, 1.5 ≤ y → ∀ z ∈ Icc y (y+0.01), f z ≤ C y)
    (hl : (∫ x in Iio (1.5:ℝ), f x) ≤ l) (hu : (∫ x in Ioi (18:ℝ), f x) ≤ u) :
    (∫ x, f x) ≤ (∑ i ∈ Finset.range 1650, 0.01*C (obs i)) + l + u := by
  by_cases hi : Integrable f
  · have hh := obs_sum hi hb 1650
    rw [show obs 1650=18 by norm_num [obs],intervalIntegral.integral_of_le (by norm_num)] at hh
    have he := integral_add_compl (s:=Iic (1.5:ℝ)) measurableSet_Iic hi
    have hs : Ioi (1.5:ℝ) = Ioc 1.5 18 ∪ Ioi 18 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · intro h
        rcases le_or_gt x 18 with h1|h1
        · exact Or.inl ⟨h,h1⟩
        exact Or.inr h1
      rintro (⟨h,_⟩|h) <;> linarith
    have hd : Disjoint (Ioc (1.5:ℝ) 18) (Ioi 18) :=
      disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
    rw [compl_Iic,integral_Iic_eq_integral_Iio,hs,setIntegral_union hd measurableSet_Ioi
      hi.integrableOn hi.integrableOn] at he
    linarith only [he,hl,hh,hu]
  rw [integral_undef hi]
  have hh : 0 ≤ (∑ i ∈ Finset.range 1650, 0.01*C (obs i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num)
      ((h0 (obs i)).trans (hb _ (obs_lo i) _ ⟨le_rfl,by linarith⟩))
  exact add_nonneg (add_nonneg hh ((integral_nonneg h0).trans hl)) ((integral_nonneg h0).trans hu)


theorem obs_upper {U B : ℝ → ℝ} (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (ha : a ≤ A) (hc : a ≤ 41) (hq : q ≤ Q) (hr : a-r ≤ L) (hQ : Q ≤ 5.75)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hd : RadiusOK a (a-r) d) (hv : v ∈ Icc (5:ℝ) 10)
    (hU : ∀ y, 1.5 ≤ y → envelope p A Q L y ≤ U y) (hB : ∀ y, 1.5 ≤ y → coverB v y ≤ B y) :
    (∫ z, harm (Packet.P p.source (Iic (a+q)) T z) (φ (a+v) z) *
      (a+v-Packet.H p.source (Iic (a+q)) T z)^2) ≤ obsTable d v U B := by
  rw [← integral_add_left_eq_self _ a]
  have h1 : 5.5 ≤ a+q := by linarith only [hi.first,ho.lower]
  have he : |a| ≤ 41 := abs_le.mpr ⟨by linarith only [hi.first],hc⟩
  exact obs_total (C:=fun y => obsCap d v (U y) (B y) y) (loss_nonnegative ht (a+q) a v)
    (fun y h _ hz => obs_point ht hp ha hq hr hQ hi ho hd h (by linarith only [hv.1]) hz
      (hU y h) (hB y h))
    (below_tail ht hk hp h1 he hv) (above_tail ht hk hp h1 he hv)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterCone -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving Saving.Near
variable {c ρ : ℝ}

theorem cost_movement (hc : 0 ≤ c) (h₀ : c ≤ row 0.04 (R h) r v) (hs : 0 ≤ s) :
    cone c s ≤ row 0.04 (R h) (r+s) v := by
  let m := row 0.04 (R h) (r+s) v
  have hn : 0 ≤ m := add_nonneg (by positivity) (R_nn h _)
  have h₂ : 0.2*(v-r-s) ≤ sqrt m := by
    apply Real.le_sqrt_of_sq_le
    unfold m row
    linarith only [R_nn h v]
  have h₃ : sqrt c ≤ sqrt m+0.2*s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hc,add_sq,Real.sq_sqrt hn]
    have h₄ := mul_le_mul_of_nonneg_right h₂ hs
    unfold m row at *
    linarith only [h₀,h₄]
  exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
    (max_le (Real.sqrt_nonneg m) (sub_le_iff_le_add.mpr h₃)) 2) (Real.sq_sqrt hn).le

def coneMean (p : Parameters) (r c : ℝ) :=
  ∫ x, cone c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)

theorem cone_lower (ht : T ∈ p.canonical) (hc : 0 ≤ c)
    (he : ∀ v, c ≤ row 0.04 (R (p.fit T)) r v) :
    coneMean p r c ≤ ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r) := by
  rw [coneMean,conditional_formula,conditional_formula]
  refine div_le_div_of_nonneg_right ?_ (tpos p _).le
  apply integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _)) (row_int ht.1 0.04).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hh := cost_movement hc (he (T x)) (sub_nonneg.mpr (le_of_lt hx))
  rwa [add_sub_cancel] at hh

def baseRisk (a ρ : ℝ) :=
  if 25 ≤ a then (0:ℝ) else if 0.20 ≤ ρ then 0.20 else if 0.16 ≤ ρ then 0.16 else 0

theorem goal_class (hρ : 0 ≤ ρ) :
    0 ≤ baseRisk a ρ ∧ baseRisk a ρ ≤ ρ ∧
    (goal a ρ,baseRisk a ρ) ∈ ({(4.55,0.20),(4.95,0.16),(5.45,0),(5.75,0)} : Set (ℝ × ℝ)) := by
  unfold goal baseRisk
  split_ifs
  · exact ⟨le_rfl,hρ,by simp⟩
  · exact ⟨by norm_num,by assumption,Set.mem_insert _ _⟩
  · exact ⟨by norm_num,by assumption,Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  exact ⟨le_rfl,hρ,by simp⟩

theorem cone_cap (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q) :
    coneMean p (a+q) (baseRisk a (R (p.fit T) a)+0.032*q^2) ≤
      ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q)) := by
  have hm := (Remote.canonical_policy ht).opt
  rw [show p.k^2=0.04 by rw [hk];norm_num] at hm
  have hg := goal_class (a:=a) (R_nn (p.fit T) a)
  apply cone_lower ht (add_nonneg hg.1 (by positivity))
  intro v
  have hh := ho.price q ⟨by linarith only [ho.lower],le_rfl⟩ _ (hm (a+q))
  exact (add_le_add hg.2.1 (le_refl _)).trans (hh.trans (hm _ v))


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterDebit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {A Q L c ξ : ℝ}

def b0 (A Q ξ : ℝ) := 7.26+0.06*(A-10)+0.32*(Q-4)-ξ

theorem b0_bounds (ha : A ∈ Icc (10:ℝ) 41) (hq : Q ∈ Icc (1.2:ℝ) 5.75)
    (hx : ξ ∈ Icc (0:ℝ) 0.25) :
    b0 A Q ξ ∈ Icc (5:ℝ) 10 ∧ Q ≤ b0 A Q ξ := by
  unfold b0
  rcases ha with ⟨_,_⟩
  rcases hq with ⟨_,_⟩
  rcases hx with ⟨_,_⟩
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

def bill (p : Parameters) (l A e Q L ξ d : ℝ) :=
  let v := b0 A Q ξ
  0.04*(rightEffort p (l+e) (v-Q)+leftEffort p (A+Q) (v-e)) +
    obsTable d v (envelope p A Q L) (coverB v)

structure Box (a q r l A e Q L ξ d : ℝ) : Prop where
  aCell : a ∈ Icc l A
  center : A ∈ Icc (10:ℝ) 41
  qCell : q ∈ Icc e Q
  interval : Q ∈ Icc (1.2:ℝ) 5.75
  incoming : a-r ≤ L
  saving : ξ ∈ Icc (0:ℝ) 0.25
  radius : RadiusOK a (a-r) d

theorem trial_bill (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hb : Box a q r l A e Q L ξ d) :
    (∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q))) +
      Packet.L p.source (Iic (a+q)) T (p.fit T) ≤ bill p l A e Q L ξ d := by
  have hv := b0_bounds hb.center hb.interval hb.saving
  have hs := obs_upper ht hk hp hb.aCell.2 (hb.aCell.2.trans hb.center.2) hb.qCell.2
    hb.incoming hb.interval.2 hi ho hb.radius hv.1 (U:=envelope p A Q L) (B:=coverB (b0 A Q ξ))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have he := trial_upper hp (show a+q ∈ Icc (l+e) (A+Q) from
    ⟨add_le_add hb.aCell.1 hb.qCell.1,add_le_add hb.aCell.2 hb.qCell.2⟩) hb.qCell hv.2
  rw [add_sub_cancel_right] at he
  have hc := frame_from ht hi ho
  have hm := lemma_S3_6 p ht.1 ht.2.1 (fun x hx => upper_value hc ho.upper hx)
  dsimp only at hm
  rw [show p.k^2=0.04 by rw [hk];norm_num] at hm
  exact (hm.1 (a+b0 A Q ξ)).trans
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hs)

theorem test_bill (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hb : Box a q r l A e Q L ξ d) :
    coneMean p (a+q) (baseRisk a (R (p.fit T) a)+0.032*q^2) ≤ bill p l A e Q L ξ d := by
  refine (cone_cap ht hk ho).trans ((le_add_of_nonneg_right ?_).trans
    (trial_bill ht hk hp hi ho hb))
  exact integral_nonneg fun y => mul_nonneg ((density_data ht (a+q)).2 y).le (sq_nonneg _)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterTelescoping -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {c : ℝ} {i j n m : ℕ}

def capTail (c : ℝ) := (0.01+1/c)*bell c

theorem positive_bell (x : ℝ) : 0 < bell x := phi_pos 0 x

theorem telescope (hc : 1 ≤ c) (hx : c ≤ x) :
    0.01*bell x ≤ (0.01+1/c)*(bell x-bell (x+0.01)) := by
  have hp : 0 < c := by linarith
  have hh := bell_tangent (x:=x+0.01) (by linarith) (hc.trans hx)
  rw [(bell_diff _).deriv] at hh
  have ht := mul_le_mul_of_nonneg_right (show c ≤ x+0.01 by linarith) (positive_bell (x+0.01)).le
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc c (0.01+1/c), mul_add, mul_one_div_cancel hp.ne']
  linarith only [hh,ht]

theorem obs_mono : Monotone obs := by
  intro i j hij
  unfold obs
  gcongr

def early (v : ℝ) (m i : ℕ) := if i<m then bell (v-obs (i+1)) else 0
def late (d : ℝ) (m i : ℕ) := if i<m then 0 else bell (obs i-d)

theorem early_sum (hm : m ≤ n) (hv : 1 ≤ v-obs m) :
    ∑ i ∈ Finset.range n, 0.01*early v m i ≤ capTail (v-obs m) := by
  let w := 0.01+1/(v-obs m)
  have hw : 0 < w := by
    have hp : 0 < v-obs m := by linarith
    unfold w; positivity
  let F (i : ℕ) := w*bell (v-obs (min i m))
  have he : ∑ i ∈ Finset.range n, 0.01*early v m i ≤ F n - F 0 := by
    rw [←Finset.sum_range_sub F n]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold early F
    split
    next hi =>
      rw [min_eq_left hi,min_eq_left hi.le,←mul_sub]
      have ht := telescope hv (sub_le_sub_left (obs_mono hi) v)
      rw [next_obs,show v-(obs i+0.01)+0.01=v-obs i by ring] at ht
      rwa [next_obs]
    next hi =>
      rw [min_eq_right (show m ≤ i+1 by omega),min_eq_right (not_lt.mp hi)]
      simp
  refine he.trans ((sub_le_self _ (mul_nonneg hw.le (positive_bell _).le)).trans ?_)
  unfold F
  rw [min_eq_right hm]
  exact le_rfl

theorem late_sum (hd : 1 ≤ obs m-d) (n : ℕ) :
    ∑ i ∈ Finset.range n, 0.01*late d m i ≤ capTail (obs m-d) := by
  let w := 0.01+1/(obs m-d)
  have hw : 0 < w := by
    have hp : 0 < obs m-d := by linarith
    unfold w; positivity
  let F (i : ℕ) := -(w*bell (obs (max i m)-d))
  have he : ∑ i ∈ Finset.range n, 0.01*late d m i ≤ F n - F 0 := by
    rw [←Finset.sum_range_sub F n]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold late F
    split
    next hi =>
      rw [max_eq_right hi,max_eq_right hi.le]
      simp
    next hi =>
      rw [max_eq_left (show m ≤ i+1 by omega),max_eq_left (not_lt.mp hi),neg_sub_neg,←mul_sub]
      have ht := telescope hd (sub_le_sub_right (obs_mono (not_lt.mp hi)) d)
      rwa [next_obs,show obs i+0.01-d=obs i-d+0.01 by ring]
  refine he.trans ?_
  unfold F
  rw [max_eq_right (Nat.zero_le m),neg_sub_neg]
  exact sub_le_self _ (mul_nonneg hw.le (positive_bell _).le)


end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterEnvelopeTwo -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A L Q : ℝ}

def firstMass (p : Parameters) (A Q L : ℝ) := 1.001 * tail p (A-L)/tail p (A+Q)
def secondMass (p : Parameters) (A Q : ℝ) := tail p A/tail p (A+Q)

theorem tail_antitone (p : Parameters) : Antitone (tail p) :=
  fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)

theorem envelope_pos (p : Parameters) (A y : ℝ)
    (hQ : Q ∈ Icc (0:ℝ) 5.75) (hl : 0 ≤ L) : 0 < envelope p A Q L y := by
  have hh := tail_antitone p (sub_le_self A hl)
  refine div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hh,tpos p A]) (positive_bell _))
    ?_) (tpos p _)
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (tail_antitone p (add_le_add le_rfl (joint_le hQ i).2)))
      (positive_bell _).le

theorem two_masses (p : Parameters) (A L : ℝ) (hQ : Q ∈ Icc (0:ℝ) 5.75)
    (hy : 1.5 ≤ y) :
    envelope p A Q L y ≤ firstMass p A Q L * bell y + secondMass p A Q * bell (y-0.20*Q) := by
  let g (i : ℕ) := tail p (A+joint Q i)
  have h₁ : ∑ i ∈ Finset.range 23, (g i - g (i+1))*bell (y-0.20*joint Q (i+1)) ≤
      tail p A * bell (y-0.20*Q) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 23, (g i-g (i+1))*bell (y-0.20*Q) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left
        · apply bell_order
          · linarith only [hy,hQ.2]
          linarith only [(joint_le hQ (i+1)).1.2]
        exact sub_nonneg.mpr (tail_antitone p (add_le_add le_rfl (joint_le hQ i).2))
      _ = (g 0 - g 23)*bell (y-0.20*Q) := by
        rw [←Finset.sum_mul,Finset.sum_range_sub']
      _ ≤ _ := by
        have h0 : g 0 = tail p A := by simp [g,joint,min_eq_left hQ.1]
        rw [h0]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le) (positive_bell _).le
  unfold envelope firstMass secondMass
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le) (positive_bell _).le) h₁


end Wits.Gaussian.V14.Geo.OuterTrial
end
end
