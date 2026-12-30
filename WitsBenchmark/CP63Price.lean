/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP51Narrow_T
public import WitsBenchmark.CP48Projection


/- Source module: CP59TerminalFloor -/
@[expose] public section

-- V14OuterE22Centered.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {a b x v w : ℝ} {f : ℝ → ℝ}

def lik (x v : ℝ) := Real.exp (v*x-v^2/2)
def den (p : Parameters) (f : ℝ → ℝ) (a b x : ℝ) :=
  (∫ t in Ioc a b, lik x (fluctuation p f a b t) ∂p.source)/Source.mass p a b
def num (p : Parameters) (f : ℝ → ℝ) (a b x : ℝ) :=
  (∫ t in Ioc a b, fluctuation p f a b t * lik x (fluctuation p f a b t) ∂p.source)/Source.mass p a b

theorem centered_integral (p : Parameters) (hab : a < b) (hf : Branch f a b) (x d : ℝ) :
    (∫ t in Ioc a b, (1+fluctuation p f a b t*x)+d*(fluctuation p f a b t)^2 ∂p.source) /
      Source.mass p a b = 1+d*signalVar p f a b := by
  let F := fluctuation p f a b
  have h₁ : IntegrableOn (fun t => 1+F t*x) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => 1+w*x) (by fun_prop)
  have h₂ : IntegrableOn (fun t => F t^2) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w^2) (by fun_prop)
  have h₃ : IntegrableOn F (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  change (∫ t in Ioc a b, (1+F t*x)+d*(F t)^2 ∂p.source)/_ = _
  rw [integral_add h₁ (h₂.const_mul _),integral_const_mul,
    integral_add (integrable_const _) (h₃.mul_const _),integral_mul_const,
    show (∫ t in Ioc a b, F t ∂p.source) = 0 from fluctuation_zero p hab hf,
    zero_mul,add_zero,setIntegral_const,smul_eq_mul,mul_one,add_div]
  change Source.mass p a b/Source.mass p a b + _ = _
  rw [div_self (Source.pos _ hab).ne',mul_div_assoc]
  rfl

theorem den_lower (p : Parameters) (hab : a < b) (hf : Branch f a b) (x : ℝ) :
    1-signalVar p f a b/2 ≤ den p f a b x := by
  rw [show 1-signalVar p f a b/2 = 1+(-0.5)*signalVar p f a b by ring,
    ←centered_integral p hab hf x]
  refine div_le_div_of_nonneg_right ?_ (Source.pos _ hab).le
  refine integral_mono_ae (ctr_integrable p hf (fun v => 1+v*x+(-0.5)*v^2) (by fun_prop))
    (ctr_integrable p hf (lik x) (by unfold lik;fun_prop)) ?_
  filter_upwards with t
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)

theorem den_upper (p : Parameters) (hab : a < b) (hf : Branch f a b) (hd : b-a ≤ 10)
    (hv : signalVar p f a b ≤ 0.0012) (x : ℝ) : den p f a b x ≤ A |x| := by
  have hc : 0 ≤ coeff x := by
    unfold coeff
    exact div_nonneg (by linarith only [Real.add_one_le_exp (0.42*|x|)]) (sq_nonneg _)
  refine le_trans (b:=1+coeff x*signalVar p f a b) ?_ ?_
  · rw [←centered_integral p hab hf x]
    refine div_le_div_of_nonneg_right ?_ (Source.pos _ hab).le
    refine integral_mono_ae (ctr_integrable p hf (lik x) (by unfold lik;fun_prop))
      (ctr_integrable p hf (fun v => 1+v*x+coeff x*v^2) (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact exponential (fluctuation_bound p hab hf hd (Ioc_subset_Icc_self ht)) x
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hc))
    (le_of_eq (by unfold coeff A;ring))

theorem var_small (hp : p.σ = 5) (ha : 31.90 ≤ a) (hab : a < b) (hf : Branch f a b) :
    signalVar p f a b < 0.0012 := by
  have h₀ : 0 < a := by linarith only [ha]
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) ha)
    (by norm_num : (0:ℝ) ≤ 0.042)
  exact (fluctuation_var hp h₀ hab hf).trans_lt
    ((pow_le_pow_left₀ (by positivity) he 2).trans_lt (by norm_num))
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Tilt.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {a b x v w : ℝ} {f : ℝ → ℝ}

theorem weight_linear (hv : |v| ≤ 0.42) :
    |v*lik 0 v-v| ≤ 0.21*v^2 := by
  have h₀ : 0 ≤ 1-lik 0 v := by
    unfold lik
    rw [mul_zero,zero_sub,sub_nonneg,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have h₁ : 1-lik 0 v ≤ v^2/2 := by
    unfold lik
    linarith only [Real.add_one_le_exp (v*0-v^2/2)]
  rw [show v*lik 0 v-v= -(v*(1-lik 0 v)) by ring,abs_neg,abs_mul,abs_of_nonneg h₀]
  exact (mul_le_mul hv h₁ h₀ (by norm_num)).trans_eq (by ring)

theorem num_bound (p : Parameters) (hab : a < b) (hf : Branch f a b) (hd : b-a ≤ 10) :
    |num p f a b 0| ≤ 0.21*signalVar p f a b := by
  let F := fluctuation p f a b
  have hi : IntegrableOn F (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hq : IntegrableOn (fun t => F t^2) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w^2) (by fun_prop)
  have hl : IntegrableOn (fun t => F t*lik 0 (F t)) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w*lik 0 w) (by unfold lik;fun_prop)
  have hh : |∫ t in Ioc a b, F t*lik 0 (F t)-F t ∂p.source| ≤
      ∫ t in Ioc a b, 0.21*(F t)^2 ∂p.source := by
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hq.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact weight_linear (fluctuation_bound p hab hf hd (Ioc_subset_Icc_self ht))
  rw [integral_sub hl hi,show (∫ t in Ioc a b, F t ∂p.source) = 0 from
    fluctuation_zero p hab hf,sub_zero,integral_const_mul] at hh
  rw [num,abs_div,abs_of_pos (Source.pos p hab),signalVar,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (Source.pos _ hab).le

theorem increasing_num (p : Parameters) (hf : Branch f a b) (hab : a < b)
    (hx : v ≤ w) : num p f a b v ≤ num p f a b w := by
  have hi (x : ℝ) := ctr_integrable p hf (fun t => t*lik x t) (by unfold lik;fun_prop)
  apply div_le_div_of_nonneg_right _ (Source.pos _ hab).le
  apply integral_mono_ae (hi v) (hi w)
  filter_upwards with t
  rcases le_total 0 (fluctuation p f a b t) with h|h
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hx h) _)) h
  exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr
    (sub_le_sub_right (mul_le_mul_of_nonpos_left hx h) _)) h

theorem earlier_mean (hp : p.σ = 5) (ha : 31.90 ≤ a) (hab : a < b)
    (hf : Branch f a b) (hd : b-a ≤ 10) (hx : 0 ≤ x) :
    num p f a b (-x) / den p f a b (-x) ≤ 0.0004 := by
  have hs := var_small hp ha hab hf
  have hh := (abs_le.mp (num_bound p hab hf hd)).2
  have hu := increasing_num p hf hab (neg_nonpos.mpr hx)
  have hl := den_lower p hab hf (-x)
  rw [div_le_iff₀ (by linarith only [hl,hs])]
  linarith only [hs,hh,hu,hl]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Integral.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters Trace
variable {p : Parameters} {T f h : ℝ → ℝ} {a c μ z w : ℝ}

theorem split_int {k : ℝ → ℝ} (hi : Integrable k p.source) (ha : a < c) :
    (∫ x, k x ∂p.source) = (∫ x in Iic a, k x ∂p.source) +
      (∫ x in Ioc a c, k x ∂p.source) + (∫ x in Ioi c, k x ∂p.source) := by
  have hl : Disjoint (Iic a) (Ioc a c) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx hy.1
  have hr : Disjoint (Iic c) (Ioi c) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr (mem_Iic.mp hx) (mem_Ioi.mp hy)
  rw [←setIntegral_union hl measurableSet_Ioc hi.integrableOn hi.integrableOn,
    Iic_union_Ioc_eq_Iic ha.le,
    ←setIntegral_union hr measurableSet_Ioi hi.integrableOn hi.integrableOn,
    show Iic c ∪ Ioi c = univ from eq_univ_iff_forall.mpr (fun x => le_or_gt x c),setIntegral_univ]

theorem weight_eq (μ z w v : ℝ) : term μ z w v = (μ-v-w)*lik z (v-μ) := by
  rw [term_exp,lik]
  congr 1
  · ring
  · congr 1;ring

theorem nonneg_int (ht : Remote.Policy p T h) :
    0 ≤ (∫ x, term μ z w (T x) ∂p.source) ↔ h (μ+z) ≤ μ-w := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  rw [(term_formula ht.adm.sig _ _ _).2,←ht.fit,le_div_iff₀ (Wpos _ _),zero_mul,
    ←zero_mul (Z (p.source.map T) (μ+z)),mul_le_mul_iff_of_pos_right (Zpos _ _),sub_nonneg]

theorem ae_branch (p : Parameters) (he : EqOn T f (Ioo a c)) :
    T =ᵐ[p.source.restrict (Ioc a c)] f := by
  have hn : ∀ᵐ x ∂p.source, x ≠ c := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with x hx hx'
  exact he ⟨hx.1,lt_of_le_of_ne hx.2 hx'⟩

theorem integral_lik (p : Parameters) (ha : a < c) (he : EqOn T f (Ioo a c)) (z : ℝ) :
    (∫ x in Ioc a c, lik z (T x-intervalMean p f a c) ∂p.source) =
      Source.mass p a c * den p f a c z := by
  rw [den,mul_div_cancel₀ _ (Source.pos _ ha).ne']
  apply integral_congr_ae
  filter_upwards [ae_branch p he] with x hx
  rw [hx];rfl

theorem integral_num (p : Parameters) (ha : a < c) (he : EqOn T f (Ioo a c)) (z : ℝ) :
    (∫ x in Ioc a c, (T x-intervalMean p f a c)*lik z (T x-intervalMean p f a c) ∂p.source) =
      Source.mass p a c * num p f a c z := by
  rw [num,mul_div_cancel₀ _ (Source.pos _ ha).ne']
  apply integral_congr_ae
  filter_upwards [ae_branch p he] with x hx
  rw [hx];rfl

theorem lik_integrable (p : Parameters) (ht : Measurable T) (μ z : ℝ) :
    Integrable (fun x => lik z (T x-μ)) p.source := by
  apply ((term_formula ht μ z 0).1.sub (term_formula ht μ z 1).1).congr
  filter_upwards with x
  simp only [Pi.sub_apply,weight_eq]
  ring

theorem moment_integrable (p : Parameters) (ht : Measurable T) (μ z : ℝ) :
    Integrable (fun x => (T x-μ)*lik z (T x-μ)) p.source := by
  apply (term_formula ht μ z 0).1.neg.congr
  filter_upwards with x
  simp only [Pi.neg_apply,weight_eq]
  ring
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

section
/-! The final partially observed branch in the terminal ranking test.
This proof uses only the preceding entire branch and the order of the
subsequent signal. No upper bound on the subsequent branch is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Wits.Gaussian.Trace
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 17000000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {u H a c z v d b : ℝ}

theorem trace_suffix (hv : u ≤ v) (hH : 0 ≤ H) (hzH : 1 ≤ z*H) :
    -H ≤ term u (-z) H v := by
  have hp := mul_le_mul_of_nonneg_right hzH (sub_nonneg.mpr hv)
  have he := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (z*(v-u)+(v-u)^2/2)) hH
  rw [term_exp]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (z*(v-u)+(v-u)^2/2))
  rw [mul_assoc (u-H-v),←Real.exp_add,
    show -(u-v)* -z-(u-v)^2/2+(z*(v-u)+(v-u)^2/2)=0 by ring,Real.exp_zero,mul_one]
  linarith only [he,hp,mul_nonneg hH (sq_nonneg (v-u))]

theorem trace_variance (hp : p.σ=5) (ha : 31.59 ≤ a)
    (hc : a < c) (hf : Branch f a c) : signalVar p f a c < 0.0012 := by
  have h₀ : 0 < a := by linarith only [ha]
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) ha)
    (by norm_num : (0:ℝ) ≤ 0.042)
  exact (fluctuation_var hp h₀ hc hf).trans_lt
    ((pow_le_pow_left₀ (by positivity) he 2).trans_lt (by norm_num))

theorem trace_likelihood (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hd : u-intervalMean p f a c=d) (z : ℝ) :
    0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c ≤
      ∫ x in Ioc a c, lik (-z) (T x-u) ∂p.source := by
  have hD : 0.9994 ≤ den p f a c (d-z) := by
    linarith only [den_lower p hc hf (d-z),trace_variance hp ha hc hf]
  have heq : (fun x => lik (-z) (T x-u)) =
      (fun x => Real.exp (d*z-d^2/2)*lik (d-z) (T x-intervalMean p f a c)) := by
    funext x
    unfold lik
    rw [←Real.exp_add,←hd]
    congr 1
    ring
  rw [heq,integral_const_mul,integral_lik p hc he]
  rw [show 0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c =
      Real.exp (d*z-d^2/2)*(Source.mass p a c*0.9994) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hD (Source.pos p hc).le) (Real.exp_pos _).le

theorem trace_left (ht : Remote.Policy p T h)
    (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) :
    ∀ᵐ x ∂p.source.restrict (Iic c), d-0.42 ≤ u-T x := by
  have hh (x : ℝ) (hx : x ∈ Ioo a c) : d-0.42 ≤ u-T x := by
    have hu := (abs_le.mp (fluctuation_bound p hc hf hw (Ioo_subset_Icc_self hx))).2
    rw [he hx,←hd]
    unfold fluctuation at hu
    linarith only [hu]
  have hn : ∀ᵐ x ∂p.source, x ≠ c := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with x hx hn'
  have hx' : x < c := lt_of_le_of_ne hx hn'
  rcases lt_or_ge a x with hl|hl
  · exact hh x ⟨hl,hx'⟩
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  exact (hh y ⟨hy,hy'⟩).trans (sub_le_sub_left
    (ordered p.Kpos (hl.trans_lt hy) (ht.opt _) (ht.opt _)) _)

theorem trace_terminal_point (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d)
    (ho : Opt (p.k^2) (R h) c u) (hH : 0 ≤ H) (hzH : 1 ≤ z*H) (h₀ : H ≤ d-0.42)
    (hb : H*Q p c ≤ (d-0.42-H)*(0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c)) :
    H ≤ u-h (u-z) := by
  have hi := (term_formula (μ:=p.source) ht.adm.sig u (-z) H).1
  have hl := trace_left ht hc hf he hw hd
  have h₁ : 0 ≤ ∫ x in Iic a, term u (-z) H (T x) ∂p.source := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr hc.le) le_rfl) hl] with x hx
    rw [term_exp]
    exact mul_nonneg (by linarith only [h₀,hx]) (Real.exp_pos _).le
  have h₂ : H*Q p c ≤ ∫ x in Ioc a c, term u (-z) H (T x) ∂p.source := by
    refine hb.trans ((mul_le_mul_of_nonneg_left (trace_likelihood hp ha hc hf he hd z)
      (sub_nonneg.mpr h₀)).trans ?_)
    rw [←integral_const_mul]
    apply integral_mono_ae (((lik_integrable p ht.adm.sig u (-z)).const_mul _).integrableOn)
      hi.integrableOn
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Iic_self le_rfl) hl] with x hx
    rw [weight_eq]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hx _) (Real.exp_pos _).le
  have h₃ : -H*Q p c ≤ ∫ x in Ioi c, term u (-z) H (T x) ∂p.source := by
    rw [mul_comm,Q,←smul_eq_mul,←setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioi
    intro x hx
    exact trace_suffix (ordered p.Kpos (mem_Ioi.mp hx) ho (ht.opt _)) hH hzH
  rw [sub_eq_add_neg u z,le_sub_comm,←nonneg_int ht,split_int hi hc]
  linarith only [h₁,h₂,h₃]

def floorWeight (b d z : ℝ) := 0.99449*b*Real.exp (d*z-d^2/2)
def traceHeight (b d z : ℝ) := (d-0.5)*floorWeight b d z/(1+floorWeight b d z)
def tracePaid (b d z : ℝ) :=
  if 1 ≤ z*traceHeight b d z then traceHeight b d z else 0

theorem trace_height_works (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d)
    (ho : Opt (p.k^2) (R h) c u) (hd' : 0.5 ≤ d) (hb : 0 ≤ b)
    (hb' : b*Q p c ≤ Source.mass p a c) (z : ℝ) :
    (tracePaid b d z)^2 ≤ (u-h (u-z))^2 := by
  have hB : 0 ≤ floorWeight b d z := by unfold floorWeight;positivity
  have hB' : 0 < 1+floorWeight b d z := by positivity
  have hH : 0 ≤ traceHeight b d z :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hd') hB) hB'.le
  have h₀ : traceHeight b d z ≤ d-0.5 := by
    rw [traceHeight,div_le_iff₀ hB',mul_add,mul_one]
    exact le_add_of_nonneg_left (sub_nonneg.mpr hd')
  have h₁ : traceHeight b d z = (d-0.5-traceHeight b d z)*floorWeight b d z := by
    have heq : traceHeight b d z*(1+floorWeight b d z) = (d-0.5)*floorWeight b d z :=
      div_mul_cancel₀ _ hB'.ne'
    linarith only [heq]
  unfold tracePaid
  split
  next hzp =>
    apply pow_le_pow_left₀ hH _ 2
    apply trace_terminal_point ht hp ha hc hf he hw hd ho hH hzp (by linarith only [h₀])
    calc
      _ = (d-0.5-traceHeight b d z)*(floorWeight b d z * Q p c) := by
        rw [←mul_assoc,←h₁]
      _ ≤ _ := by
        refine mul_le_mul (by linarith only) ?_ (mul_nonneg hB (Q_pos _ _).le)
          (by linarith only [h₀])
        unfold floorWeight
        rw [show 0.99449*b*Real.exp (d*z-d^2/2)*Q p c =
          0.99449*Real.exp (d*z-d^2/2)*(b*Q p c) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
          hb' (mul_nonneg hb (Q_pos _ _).le) (by positivity)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _

theorem trace_floor_integral (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d)
    (ho : Opt (p.k^2) (R h) c u) (hd' : 0.5 ≤ d) (hb : 0 ≤ b)
    (hb' : b*Q p c ≤ Source.mass p a c) :
    (∫ z in Icc (-4.5:ℝ) (-1), (tracePaid b d (-z))^2 ∂gaussianReal 0 1) ≤ R h u := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hcont : Continuous h := by rw [ht.fit];exact post_cont _
  have hint := R_integrable hcont (by linarith only [p.hs] : 0 ≤ 2*p.σ) ht.recv u
  refine le_trans ?_ (setIntegral_le_integral (s:=Icc (-4.5:ℝ) (-1))
    hint (.of_forall fun _ => sq_nonneg _))
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hint.integrableOn ?_
  filter_upwards with z
  simpa only [sub_neg_eq_add] using
    trace_height_works ht hp ha hc hf he hw hd ho hd' hb hb' (-z)

end Wits.Gaussian.V14.Outer.Debit.Late

end
end

section
/-! Terminal trace-floor rectangles. The mesh in rank/terminal.hpp uses
spacing 0.01 on [1,4.5] and rounds log b down. Here arbitrary consecutive
subintervals and any certified lower bound for b are allowed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 17000000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {u H a c x z v d b l r L U : ℝ}

def traceEdge (b L U l : ℝ) :=
  0.99449*b*Real.exp (min (L*(l-L/2)) (U*(l-U/2)))

def traceStep (b L U l : ℝ) :=
  let E := traceEdge b L U l
  let w := (L-0.5)*E/(1+E)
  if 1.00001 < l*w then w else 0

def traceBill (b L U l r : ℝ) :=
  (r-l)*((traceStep b L U l)^2*gaussianPDFReal 0 1 r)

theorem traceEdge_le (hb : 0 ≤ b) (hL : 0.5 ≤ L) (hd : d ∈ Icc L U)
    (hz : l ≤ z) : traceEdge b L U l ≤ floorWeight b d z := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 0.99449*b)
  apply Real.exp_le_exp.mpr
  have hs := mul_le_mul_of_nonneg_left hz (by linarith only [hd.1,hL] : 0 ≤ d)
  rcases le_total (L+d) (2*l) with h|h
  · exact (min_le_left _ _).trans (by
      linarith only [hs,mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr h)])
  exact (min_le_right _ _).trans (by
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hd.2)
      (by linarith only [h,hd.1,hd.2] : 0 ≤ U+d-2*l)])

theorem traceStep_le (hb : 0 ≤ b) (hL : 0.5 ≤ L) (hd : d ∈ Icc L U)
    (hl : 0 ≤ l) (hz : l ≤ z) :
    (traceStep b L U l)^2 ≤ (tracePaid b d z)^2 := by
  have hE : 0 ≤ traceEdge b L U l := by unfold traceEdge;positivity
  have hs := traceEdge_le hb hL hd hz
  have hB := hE.trans hs
  let w := (L-0.5)*traceEdge b L U l/(1+traceEdge b L U l)
  have hw : 0 ≤ w :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hL) hE) (by positivity)
  have ht : w ≤ traceHeight b d z := by
    have hj : traceEdge b L U l/(1+traceEdge b L U l) ≤ floorWeight b d z/(1+floorWeight b d z) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hs]
    unfold w traceHeight
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul (sub_le_sub_right hd.1 _) hj (by positivity) (sub_nonneg.mpr (hL.trans hd.1))
  change (if 1.00001 < l*w then w else 0)^2 ≤ _
  split
  next h =>
    have hx : 1 ≤ z*traceHeight b d z :=
      le_trans (by linarith only [h] : 1 ≤ l*w) (mul_le_mul hz ht hw (hl.trans hz))
    rw [tracePaid,if_pos hx]
    exact pow_le_pow_left₀ hw ht 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _

theorem trace_density (hl : 0 ≤ l) (hx : x ∈ Ioc (-r) (-l)) :
    gaussianPDFReal 0 1 r ≤ gaussianPDFReal 0 1 x := by
  rw [normalize,normalize]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  apply Real.exp_le_exp.mpr
  have hh := pow_le_pow_left₀ (by linarith only [hl,hx.2] : 0 ≤ -x)
    (by linarith only [hx.1] : -x ≤ r) 2
  linarith only [hh]

inductive TraceGrid (b L U : ℝ) : ℝ → ℝ → ℝ → Prop
  | one {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) : TraceGrid b L U l r (traceBill b L U l r)
  | join {l r s v w : ℝ} (left : TraceGrid b L U l s v) (right : TraceGrid b L U s r w) :
    TraceGrid b L U l r (v+w)

theorem TraceGrid.ordered (h : TraceGrid b L U l r v) : l ≤ r := by
  induction h with
  | one _ hr => exact hr
  | join _ _ ih jh => exact ih.trans jh

theorem TraceGrid.sound (hg : TraceGrid b L U l r v) (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) (ho : Opt (p.k^2) (R h) c u)
    (hL : 0.5 ≤ L) (hb : 0 ≤ b) (hb' : b*Q p c ≤ Source.mass p a c) (hbox : d ∈ Icc L U) :
    v ≤ R h u := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hcont : Continuous h := by rw [ht.fit];exact post_cont _
  let g := fun z => h (u+z)-u
  have hm : Measurable g := by unfold g;fun_prop
  have hi : Integrable (fun z => (0-g (0+z))^2) noise := by
    simpa [g,noise] using R_integrable hcont (by linarith only [p.hs] : 0 ≤ 2*p.σ) ht.recv u
  have hev : R h u = R g 0 := by simp [R,g]
  rw [hev,translated 0 hm]
  have hint := translated_int 0 hm hi
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc (-r) (-l)) hint
    (.of_forall fun _ => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..)))
  induction hg with
  | @one l r hl hr =>
    rw [traceBill,show r-l=(-l)-(-r) by ring,←Real.volume_real_Ioc_of_le (neg_le_neg hr),
      ←smul_eq_mul,←setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) hint.integrableOn measurableSet_Ioc
    intro x hx
    have hlx : l ≤ -x := by linarith only [hx.2]
    have ht' := trace_height_works ht hp ha hc hf he hw hd ho (hL.trans hbox.1) hb hb' (-x)
    rw [sub_neg_eq_add] at ht'
    rw [show 0-g x = u-h (u+x) by unfold g;ring]
    exact mul_le_mul ((traceStep_le hb hL hbox hl hlx).trans ht') (trace_density hl hx)
      (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  | @join l r s v w left right ih jh =>
    rw [←Ioc_union_Ioc_eq_Ioc (neg_le_neg right.ordered) (neg_le_neg left.ordered),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn,add_comm v w]
    exact add_le_add jh ih

end Wits.Gaussian.V14.Outer.Debit.Late

end
end
end

/- Source module: CP61TailEnvelope_M -/
@[expose] public section

/-! ### CP61TailEnvelope -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Local.Low
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000
set_option Elab.async false
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {v : ℝ → ℝ} {z s a w M K δ D : ℝ}

/-- An auxiliary Wits.Gaussian.Local.Low.likelihood with unit mass under the noise distribution. -/
theorem tail_likelihood (ν : Measure ℝ) [IsFiniteMeasure ν] (hv : Measurable v) (a : ℝ) :
    Integrable (fun z => ∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν) noise ∧
    (∫ z, ∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν ∂noise) = ν.real univ ∧
    ∀ᵐ z ∂noise, Integrable (fun t => Wits.Gaussian.Local.Low.likelihood (v t-a) z) ν := by
  let F := fun e : ℝ × ℝ => Wits.Gaussian.Local.Low.likelihood (v e.1-a) e.2
  have hm : Measurable F := by unfold F Wits.Gaussian.Local.Low.likelihood; fun_prop
  have hl : Integrable F (ν.prod noise) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨.of_forall (fun t => (tilt_total (v t-a)).1),?_⟩
    have he (t z : ℝ) : ‖F (t,z)‖ = Wits.Gaussian.Local.Low.likelihood (v t-a) z :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [he,fun t => (tilt_total (v t-a)).2]
    exact integrable_const _
  refine ⟨hl.integral_prod_right,?_,((integrable_prod_iff' hm.aestronglyMeasurable).mp hl).1⟩
  rw [← integral_integral_swap (f:=fun t z => Wits.Gaussian.Local.Low.likelihood (v t-a) z) hl]
  simp_rw [fun t => (tilt_total (v t-a)).2]
  rw [integral_const,smul_eq_mul,mul_one]

theorem pay_one_shift (hK : 0 < K) (hw : (w-s)^4*Real.exp (a^2-(a-s)*w) ≤ M) (z : ℝ) :
    (w-s)^2 * lik (z+s) w ≤
      (K/2*Wits.Gaussian.Local.Low.likelihood a z)*lik (z+s) w + (M/(2*K))*Wits.Gaussian.Local.Low.likelihood (w-a) z := by
  have ht : (w-s)^4*lik (z+s) w ≤ M*Wits.Gaussian.Local.Low.likelihood (w-a) z*Wits.Gaussian.Local.Low.likelihood a z := by
    have hh := mul_le_mul_of_nonneg_right hw (show 0 ≤ Wits.Gaussian.Local.Low.likelihood (w-a) z*Wits.Gaussian.Local.Low.likelihood a z from
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    unfold Wits.Gaussian.Local.Low.likelihood at hh
    rw [mul_assoc,←Real.exp_add,←Real.exp_add,show
      a^2-(a-s)*w + ((w-a)*z-(w-a)^2/2+(a*z-a^2/2)) = w*(z+s)-w^2/2 by ring] at hh
    unfold Wits.Gaussian.Local.Low.likelihood
    rw [mul_assoc,←Real.exp_add]
    exact hh
  have hs := mul_nonneg (sq_nonneg ((w-s)^2 - K*Wits.Gaussian.Local.Low.likelihood a z)) (show 0 ≤ lik (z+s) w from
    (Real.exp_pos _).le)
  apply le_of_mul_le_mul_left _ (show 0 < 2*K*Wits.Gaussian.Local.Low.likelihood a z from
    mul_pos (by positivity) (Real.exp_pos _))
  rw [mul_add,show 2*K*Wits.Gaussian.Local.Low.likelihood a z*(M/(2*K)*Wits.Gaussian.Local.Low.likelihood (w-a) z) =
    M*Wits.Gaussian.Local.Low.likelihood (w-a) z*Wits.Gaussian.Local.Low.likelihood a z by field_simp]
  linarith only [ht,hs]

/-- The unnormalized contribution is dominated pointwise by a multiple
    of the full posterior denominator. Its integrated coefficient is at most K. -/
theorem tail_envelope (ν : Measure ℝ) [IsFiniteMeasure ν] (hv : Measurable v)
    (hK : 0 < K) (hδ : 0 < δ) (hM : 0 ≤ M)
    (h : M*ν.real univ ≤ K^2*δ)
    (hw : ∀ᵐ t ∂ν, (v t-s)^4*Real.exp (a^2-(a-s)*v t) ≤ M)
    (hi : ∀ z, Integrable (fun t => lik (z+s) (v t)) ν) :
    ∃ b : ℝ → ℝ, Integrable b noise ∧ (∫ z, b z ∂noise) ≤ K ∧
      ∀ᵐ z ∂noise, ∀ D, δ ≤ D → (∫ t, lik (z+s) (v t) ∂ν) ≤ D →
        (∫ t, (v t-s)^2*lik (z+s) (v t) ∂ν) ≤ b z*D := by
  obtain ⟨hi',he,hj⟩ := tail_likelihood ν hv a
  let b := fun z => K/2*Wits.Gaussian.Local.Low.likelihood a z + M/(2*K*δ)*(∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν)
  have h₁ := (tilt_total a).1.const_mul (K/2)
  have h₂ := hi'.const_mul (M/(2*K*δ))
  refine ⟨b,h₁.add h₂,?_,?_⟩
  · change (∫ z, K/2*Wits.Gaussian.Local.Low.likelihood a z + M/(2*K*δ)*(∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν) ∂noise) ≤ K
    rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,he,(tilt_total a).2,mul_one]
    rw [div_mul_eq_mul_div,add_comm,←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith only [h]
  filter_upwards [hj] with z hz
  intro D hd hD
  have hm := (hi z).const_mul (K/2 * Wits.Gaussian.Local.Low.likelihood a z)
  have hn := hz.const_mul (M/(2*K))
  have hh := integral_mono_of_nonneg
    (μ:=ν) (f:=fun t => (v t-s)^2*lik (z+s) (v t))
    (.of_forall fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (hm.add hn) (hw.mono fun t hu => pay_one_shift hK hu z)
  refine hh.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hm hn,integral_const_mul,integral_const_mul]
  unfold b
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hD
    (mul_nonneg (by positivity) (Real.exp_pos _).le)) ?_
  have hp : 0 ≤ ∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν := integral_nonneg fun _ => (Real.exp_pos _).le
  refine le_trans (b:=M/(2*K*δ)*(∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν)*δ) (le_of_eq ?_) ?_
  · field_simp
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end Wits.Gaussian.V14.Outer.Debit.Late
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Wits.Gaussian.Trace
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T h : ℝ → ℝ} {μ z s y r c δ K J u M a A w : ℝ}

def pulseWeight (T : ℝ → ℝ) (μ z t : ℝ) := lik z (T t-μ)
def pulseBill (T : ℝ → ℝ) (μ s z t : ℝ) := (T t-μ-s)^2*pulseWeight T μ z t
def pulseBias (T : ℝ → ℝ) (μ s z t : ℝ) := term μ z (-s) (T t)
def pulseShare (T : ℝ → ℝ) (μ s z y t : ℝ) :=
  2*y*pulseBias T μ s z t-y^2*pulseWeight T μ z t

theorem bill_int (p : Parameters) (ht : Measurable T) (μ s z : ℝ) :
    Integrable (pulseBill T μ s z) p.source := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hm := ((Wits.Gaussian.loss_int (p.source.map T) (μ+z) (μ+s)).div_const (W z 0))
  refine ((integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable).mp hm).congr ?_
  filter_upwards with t
  change (T t-(μ+s))^2*W (μ+z) (T t)/W z 0 = _
  rw [pulseBill,pulseWeight,lik,mul_div_assoc,W,W,← Real.exp_sub]
  congr 2 <;> ring

theorem weight_int (p : Parameters) (ht : Measurable T) (μ z : ℝ) :
    Integrable (pulseWeight T μ z) p.source := lik_integrable p ht μ z

theorem bias_int (p : Parameters) (ht : Measurable T) (μ s z : ℝ) :
    Integrable (pulseBias T μ s z) p.source := (term_formula ht μ z (-s)).1

theorem share_int (p : Parameters) (ht : Measurable T) (μ s z y : ℝ) :
    Integrable (pulseShare T μ s z y) p.source :=
  ((bias_int p ht μ s z).const_mul (2*y)).sub ((weight_int p ht μ z).const_mul (y^2))

theorem share_apply (p : Parameters) (ht : Measurable T) (μ s z y : ℝ) (E : Set ℝ) :
    (∫ t in E, pulseShare T μ s z y t ∂p.source) =
      2*y*(∫ t in E, pulseBias T μ s z t ∂p.source) -
        y^2*(∫ t in E, pulseWeight T μ z t ∂p.source) := by
  unfold pulseShare
  rw [integral_sub ((bias_int p ht μ s z).const_mul _).integrableOn
    ((weight_int p ht μ z).const_mul _).integrableOn,integral_const_mul,integral_const_mul]

theorem share_below (p : Parameters) (ht : Measurable T) (μ s z y : ℝ) (E : Set ℝ) :
    (∫ t in E, pulseShare T μ s z y t ∂p.source) ≤
      ∫ t in E, pulseBill T μ s z t ∂p.source := by
  apply integral_mono (share_int p ht μ s z y).integrableOn (bill_int p ht μ s z).integrableOn
  intro t
  rw [pulseShare,pulseBias,pulseBill,pulseWeight,weight_eq]
  linarith only [mul_nonneg (sq_nonneg (T t-μ-s+y)) (show 0 ≤ lik z (T t-μ) from (Real.exp_pos _).le)]

theorem share_exact (ht : Remote.Policy p T h) (hy : y = μ+s-h (μ+z)) :
    (∫ t, pulseShare T μ s z y t ∂p.source) =
      y^2*(∫ t, pulseWeight T μ z t ∂p.source) := by
  have hb : (∫ t, pulseBias T μ s z t ∂p.source) =
      y*(∫ t, pulseWeight T μ z t ∂p.source) := by
    have hb := (term_formula (μ:=p.source) ht.adm.sig μ z (μ-h (μ+z))).2
    rw [←ht.fit,show μ-(μ-h (μ+z))-h (μ+z) = 0 by ring,zero_mul,zero_div] at hb
    have hx (t : ℝ) : term μ z (μ-h (μ+z)) (T t) =
        pulseBias T μ s z t-y*pulseWeight T μ z t := by
      rw [pulseBias,weight_eq,weight_eq,pulseWeight,hy]
      ring
    simp_rw [hx] at hb
    rw [integral_sub (bias_int p ht.adm.sig μ s z) ((weight_int p ht.adm.sig μ z).const_mul _),
      integral_const_mul,sub_eq_zero] at hb
    exact hb
  have he := share_apply p ht.adm.sig μ s z y univ
  simp only [setIntegral_univ,hb] at he
  rw [he]
  ring

theorem share_interior (p : Parameters) (ht : Measurable T) (E : Set ℝ) (y : ℝ)
    (hh : |∫ t in E, pulseBias T μ s z t ∂p.source| ≤
      u*(∫ t in E, pulseWeight T μ z t ∂p.source)) :
    (∫ t in E, pulseShare T μ s z y t ∂p.source) ≤
      u^2*(∫ t in E, pulseWeight T μ z t ∂p.source) := by
  have hd : 0 ≤ ∫ t in E, pulseWeight T μ z t ∂p.source :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  rw [share_apply p ht]
  rcases le_total 0 y with hy|hy
  · linarith only [mul_nonneg (sq_nonneg (y-u)) hd,mul_le_mul_of_nonneg_left (abs_le.mp hh).2 hy]
  linarith only [mul_nonneg (sq_nonneg (y+u)) hd,mul_le_mul_of_nonpos_left (abs_le.mp hh).1 hy]

end Wits.Gaussian.V14.Outer.Debit.Late
end
end

/-! ### CP62Band -/
section
/-! A positive likelihood bound for the shifted competitor. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 5000000
set_option Elab.async false

def trialOdds (z : ℝ) := 12500*1.165*Real.exp (7.97*(-z-0.15)-7.97^2/2)

def trialBand (z : ℝ) :=
  if z ∈ Icc (-4.5:ℝ) 4.5 then
    if z ≤ -1.5 then 0.2+(8.34-0.2)*(trialOdds z/(1+trialOdds z))
    else 0.157
  else 9

def trialCore (z : ℝ) := 0.2+(8.34-0.2)*(trialOdds z/(1+trialOdds z))

theorem trialOdds_pos (z : ℝ) : 0 < trialOdds z := by unfold trialOdds;positivity

theorem trialCore_cont : Continuous trialCore := by
  have ht : Continuous trialOdds := by unfold trialOdds;fun_prop
  have hp (z : ℝ) : 1+trialOdds z ≠ 0 := by have := trialOdds_pos z;positivity
  exact continuous_const.add
    (continuous_const.mul (ht.div (continuous_const.add ht) hp))

theorem trialCore_box (z : ℝ) : trialCore z ∈ Icc (0:ℝ) 8.34 := by
  have hh := trialOdds_pos z
  have hm : trialOdds z/(1+trialOdds z) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only)
  unfold trialCore
  exact ⟨by linarith only [div_nonneg hh.le (by positivity : 0 ≤ 1+trialOdds z)],by linarith only [hm]⟩

theorem trialBand_box (z : ℝ) : trialBand z ∈ Icc (0:ℝ) 9 := by
  unfold trialBand
  split
  · split
    · exact ⟨(trialCore_box z).1,(trialCore_box z).2.trans (by norm_num)⟩
    norm_num
  norm_num

theorem trialBand_integrable :
    Integrable (fun z => trialBand z ^ 2) (gaussianReal 0 1) := by
  have hm : Measurable trialBand :=
    Measurable.ite measurableSet_Icc (Measurable.ite measurableSet_Iic
      trialCore_cont.measurable measurable_const) measurable_const
  exact (integrable_const (μ:=gaussianReal 0 1) ((9:ℝ)^2)).mono'
    ((hm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (trialBand_box z).1 (trialBand_box z).2 2)

end Wits.Gaussian.V14.Outer.Debit.Late

end
end
end

/- Source module: CP62Trial -/
@[expose] public section

/-! A lower bound on the value of the outgoing trace, compared with
a fixed trial at 0.15 above the preceding conditional mean. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Central Parameters Wits.Gaussian.Trace
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 1400000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {a c u d v z H x : ℝ}

theorem tilt_seven (hv : |v| ≤ 0.42) :
    v*lik 7 v-v ≤ 60*v^2 := by
  rcases le_total 0 v with h|h
  · have h₀ : Real.exp (0.42*|(7:ℝ)|) ≤ 21 := by
      have hi := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
      rw [←Real.exp_nat_mul] at hi
      exact le_trans (Real.exp_le_exp.mpr (by norm_num)) (hi.trans (by norm_num))
    have hc : coeff 7 ≤ 100 := by
      rw [coeff,div_le_iff₀ (by norm_num)]
      norm_num at h₀ ⊢
      linarith only [h₀]
    have he : lik 7 v ≤ 1+v*7+100*v^2 :=
      (exponential hv 7).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))
    linarith only [mul_le_mul_of_nonneg_left he h,
      mul_le_mul_of_nonneg_right (abs_le.mp hv).2 (sq_nonneg v),sq_nonneg v]
  unfold lik
  linarith only [mul_le_mul_of_nonpos_left (Real.add_one_le_exp (v*7-v^2/2)) h,
    mul_le_mul_of_nonneg_right (abs_le.mp hv).1 (sq_nonneg v),sq_nonneg v]

theorem tilt_adv (hp : p.σ=5) (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c)
    (hw : c-a ≤ 10) (hx : x ≤ 7) : num p f a c x ≤ 0.072 := by
  let F := fluctuation p f a c
  have hi : IntegrableOn F (Ioc a c) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hq : IntegrableOn (fun t => F t^2) (Ioc a c) p.source :=
    ctr_integrable p hf (fun w => w^2) (by fun_prop)
  have hl : IntegrableOn (fun t => F t*lik 7 (F t)) (Ioc a c) p.source :=
    ctr_integrable p hf (fun w => w*lik 7 w) (by unfold lik;fun_prop)
  have hh : (∫ t in Ioc a c, F t*lik 7 (F t)-F t ∂p.source) ≤
      ∫ t in Ioc a c, 60*(F t)^2 ∂p.source := by
    apply integral_mono_ae (hl.sub hi) (hq.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact tilt_seven (fluctuation_bound p hc hf hw (Ioc_subset_Icc_self ht))
  rw [integral_sub hl hi,show (∫ t in Ioc a c, F t ∂p.source) = 0 from
    fluctuation_zero p hc hf,sub_zero,integral_const_mul] at hh
  have hm : num p f a c 7 ≤ 60*signalVar p f a c := by
    rw [num,signalVar,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hh (Source.pos _ hc).le
  exact (increasing_num p hf hc hx).trans (hm.trans (by
    linarith only [trace_variance hp ha hc hf]))

theorem trial_branch (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) (hx : d-z ≤ 7)
    (h₀ : H ≤ d-0.1) :
    (d-0.1-H)*(0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c) ≤
      ∫ t in Ioc a c, term u (-z) H (T t) ∂p.source := by
  let m := intervalMean p f a c
  have e : (fun t => term u (-z) H (T t)) = (fun t =>
      Real.exp (d*z-d^2/2)*((d-H)*lik (d-z) (T t-m) -
        (T t-m)*lik (d-z) (T t-m))) := by
    funext t
    have e' : lik (-z) (T t-u) = Real.exp (d*z-d^2/2)*lik (d-z) (T t-m) := by
      unfold m lik
      rw [←Real.exp_add,←hd]
      congr 1
      ring
    rw [weight_eq,e']
    unfold m
    rw [←hd]
    ring
  rw [e,integral_const_mul,integral_sub
      (((lik_integrable p ht.adm.sig m (d-z)).const_mul _).integrableOn)
      (moment_integrable p ht.adm.sig m (d-z)).integrableOn,
    integral_const_mul,integral_lik p hc he,integral_num p hc he]
  have hD : 0.9994 ≤ den p f a c (d-z) := by
    linarith only [den_lower p hc hf (d-z),trace_variance hp ha hc hf]
  have hm : (d-0.1-H)*0.9994 ≤ (d-H)*den p f a c (d-z)-num p f a c (d-z) := by
    linarith only [mul_le_mul_of_nonneg_left hD (by linarith only [h₀] : 0 ≤ d-H),
      tilt_adv hp ha hc hf hw hx]
  linarith only [mul_le_mul_of_nonneg_left hm
    (mul_nonneg (Real.exp_pos (d*z-d^2/2)).le (Source.pos p hc).le)]

theorem trial_point (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) (hx : d-z ≤ 7)
    (ho : Opt (p.k^2) (R h) c u) (hH : 0 ≤ H) (hzH : 1 ≤ z*H) (h₀ : H ≤ d-0.1)
    (hb : H*Q p c ≤ (d-0.1-H)*(0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c)) :
    H ≤ u-h (u-z) := by
  have hi := (term_formula (μ:=p.source) ht.adm.sig u (-z) H).1
  have h₁ : 0 ≤ ∫ x in Iic a, term u (-z) H (T x) ∂p.source := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx'
    have hxv : T x ≤ intervalMean p f a c := by
      refine mean_lower hc (hf.integrable p) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_branch p he] with y hy hy'
      rw [←hy']
      exact ordered p.Kpos ((mem_Iic.mp hx').trans_lt hy.1) (ht.opt _) (ht.opt _)
    rw [term_exp]
    exact mul_nonneg (by linarith only [h₀,hxv,hd]) (Real.exp_pos _).le
  have h₂ := hb.trans (trial_branch ht hp ha hc hf he hw hd hx h₀)
  have h₃ : -H*Q p c ≤ ∫ x in Ioi c, term u (-z) H (T x) ∂p.source := by
    rw [mul_comm,Q,←smul_eq_mul,←setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioi
    intro x hx'
    exact trace_suffix (ordered p.Kpos (mem_Ioi.mp hx') ho (ht.opt _)) hH hzH
  rw [sub_eq_add_neg u z,le_sub_comm,←nonneg_int ht,split_int hi hc]
  linarith only [h₁,h₂,h₃]

open Gap
variable {g G b : ℕ} {B : ℝ}

theorem trial_integer (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) (ho : Opt (p.k^2) (R h) c u)
    (hmin : 4.6 ≤ d) (hmax : d ≤ tick G) (hu : tick G ≤ 8.8)
    (hg : 0 < tick g) (hl : tick g ≤ d-0.1)
    (hb : (b:ℝ)*tick G ≤ tick g*(0.9994*B)) (hB : B*Q p c ≤ Source.mass p a c) :
    val (Gap.total g G b) ≤ R h u := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hcont : Continuous h := by rw [ht.fit];exact post_cont _
  have hi : Integrable (fun z => (u-h (u+z))^2) (gaussianReal 0 1) :=
    R_integrable hcont (by linarith only [p.hs] : 0 ≤ 2*p.σ) ht.recv u
  unfold Gap.total
  refine le_trans (Gap.sum_lower hcont (v:=u) (g:=g) (G:=G) (b:=b) (n:=245) ?_) ?_
  · intro j hj hj' t htz hact
    have hlo : 1.8 ≤ tick j := by
      unfold tick
      linarith only [show (180:ℝ) ≤ j by exact_mod_cast hj]
    have hhi : tick (j+1) ≤ 4.25 := by
      unfold tick
      linarith only [show ((j+1:ℕ):ℝ) ≤ 425 by exact_mod_cast hj']
    obtain ⟨h₁,h₂⟩ := trace_bound (G:=G) (b:=b) hg htz.1
    have h₃ : Gap.likelihood (tick G) t ≤ Real.exp (d*t-d^2/2) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_nonneg (sub_nonneg.mpr hmax)
        (by linarith only [hmin,hmax,hhi,htz.2] : 0 ≤ tick G+d-2*t)]
    have h₄ : (b:ℝ)*Gap.gain (tick G) t*Q p c ≤
        tick g*(0.9994*Real.exp (d*t-d^2/2)*Source.mass p a c) := by
      have hm : (b:ℝ)*tick G*Q p c ≤ tick g*0.9994*Source.mass p a c := by
        linarith only [mul_le_mul_of_nonneg_right hb (Q_pos p c).le,
          mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ tick g*0.9994)]
      unfold Gap.gain
      linarith only [mul_le_mul hm h₃ (Real.exp_pos _).le
        (mul_nonneg (by positivity) (Source.pos p hc).le)]
    apply trial_point ht hp ha hc hf he hw hd
      (by linarith only [hmin,hlo,htz.1,hmax,hu]) ho (val_nonneg _) hact (h₁.trans hl)
    apply le_of_mul_le_mul_left _ hg
    have hn : 0 ≤ tick g*(0.9994*Real.exp (d*t-d^2/2)*Source.mass p a c) :=
      mul_nonneg hg.le (mul_nonneg (by positivity) (Source.pos p hc).le)
    linarith only [mul_le_mul_of_nonneg_right h₂ (Q_pos p c).le,
      mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr h₁),mul_le_mul_of_nonneg_right hl hn]
  apply le_trans _ (setIntegral_le_integral hi (s:=Ioc (-tick (180+245)) (-tick 180))
    (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (by norm_num [tick]),
    ←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [Gap.integrand,smul_eq_mul,indicator]
  split <;> simp

theorem trial_ratio (hp : p.σ=5) (ha : 31.59 ≤ a) (hc : a < c) (hhi : c ≤ 40.99)
    {k X : ℝ} (h₁ : k*(a+0.8) ≤ 0.99999*c)
    (h₂ : 1 ≤ X) (h₃ : X ≤ Real.exp ((2*a*(c-a)+(c-a)^2)/50))
    (h₄ : B ≤ k*(X-1)) :
    B*Q p c ≤ Source.mass p a c := by
  have ha' : 0 < a := by linarith only [ha]
  have hmid : 25*(dens p a-dens p c) ≤ (a+0.8)*Source.mass p a c := by
    have he := gaussian_excess hp ha' hc.le
    have hi : Integrable (fun t : ℝ => t) (p.source.restrict (Ioc a c)) :=
      ((show Continuous (fun t : ℝ => t) by fun_prop).integrableOn_Icc
        (μ:=p.source)).mono_set Ioc_subset_Icc_self
    have hd (t : ℝ) : HasDerivAt (fun y => (-25)*dens p y) (t*dens p t) t := by
      convert (source_d hp t).const_mul (-25) using 1
      ring
    have hcont := continuous_dens hp
    have hint : IntervalIntegrable (fun t => t*dens p t) volume a c :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [integral_sub hi (integrable_const _),setIntegral_const,smul_eq_mul,
      integrate_density p _ hc.le,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        hint] at he
    have hv : 25/a ≤ 0.8 := (div_le_iff₀ ha').mpr (by linarith only [ha])
    unfold Source.mass
    linarith only [he,mul_le_mul_of_nonneg_left hv (measureReal_nonneg (μ:=p.source)
      (s:=Ioc a c))]
  have htail : 0.99999*c*Q p c ≤ 25*dens p c := by
    have hT := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
    have hq : Q p 40.99 ≤ Q p c := measureReal_mono (Ioi_subset_Ioi hhi)
    have hh : 0.99999*Q p c ≤ Q p c-Q p 49.4 := by linarith only [hT,hq]
    linarith only [mul_le_mul_of_nonneg_left hh (ha'.le.trans hc.le),
      Debit.mills hp (by linarith only [hhi] : c ≤ 49.4)]
  have he : X*dens p c ≤ dens p a := by
    have hd := dens_change hp a (c-a)
    rw [show a+(c-a)=c by ring,neg_div,Real.exp_neg] at hd
    refine (mul_le_mul_of_nonneg_right h₃ (show 0 ≤ dens p c from gaussianPDFReal_nonneg ..)).trans_eq ?_
    rw [hd,←mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a+0.8)
  have hQ := (Q_pos p c).le
  have hX := sub_nonneg.mpr h₂
  linarith only [mul_le_mul_of_nonneg_right h₄
      (mul_nonneg (by positivity : 0 ≤ a+0.8) hQ),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg hX hQ),
    mul_le_mul_of_nonneg_left htail hX,he,hmid]

/-- The trial value enters only through comparison at one action. -/
structure TrialData (p : Parameters) (T f h : ℝ → ℝ) (a c u d : ℝ) : Prop where
  policy : Remote.Policy p T h
  sigma : p.σ=5
  cost : p.k^2=0.04
  loc : a ∈ Icc (31.59:ℝ) 32.36
  length : c-a ∈ Ioc (5.8:ℝ) 8.06
  branch : Branch f a c
  same : EqOn T f (Ioo a c)
  mean : 3.819 ≤ intervalMean p f a c - a
  offset : u-intervalMean p f a c=d
  jump : 4.6 ≤ d
  trace : Opt (p.k^2) (R h) c u
  risk : R h u < 0.22


def balance (d H : ℝ) := 0.04*(d-0.15)*(d+0.15-2*H)

theorem TrialData.debit (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    {l H : ℝ} (h₁ : l ≤ d) (h₂ : 4.6 ≤ l) (h₃ : c-a-3.819 ≤ H)
    (h₄ : H ≤ 4.241) : R h u + balance l H ≤ 0.13 := by
  let m := intervalMean p f a c
  have hm : c-m ≤ H := by unfold m;linarith only [w.mean,h₃]
  have hopt := w.trace (m+0.15)
  rw [row,row,w.cost] at hopt
  have hv : u-m = d := w.offset
  have hr : R h (m+0.15) ≤ 0.13 := ht
  rw [←hv] at h₁
  unfold balance
  linarith only [hopt,hr,mul_nonneg (by linarith only [h₁,h₂] : 0 ≤ u-m-0.15)
    (sub_nonneg.mpr hm),mul_nonneg (sub_nonneg.mpr h₁)
      (by linarith only [h₁,h₂,h₄] : 0 ≤ l+(u-m)-2*H)]

theorem TrialData.reject (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    {l H : ℝ} (h₁ : l ≤ d) (h₂ : 4.6 ≤ l) (h₃ : c-a-3.819 ≤ H)
    (h₄ : H ≤ 4.241) (h₅ : 0.13 < balance l H) : False := by
  have hr : 0 ≤ R h u := integral_nonneg fun _ => sq_nonneg _
  linarith only [w.debit ht h₁ h₂ h₃ h₄,h₅,hr]

theorem TrialData.above (w : TrialData p T f h a c u d)
    (hB : B*Q p c ≤ Source.mass p a c)
    (g G b M : ℕ) (hm : M ≤ Gap.total g G b)
    (hargs : 0 < tick g ∧ tick g ≤ d-0.1 ∧ tick G ≤ 8.8 ∧
      (b:ℝ)*tick G ≤ tick g*(0.9994*B))
    (hm' : 0.22 ≤ val M) : tick G ≤ d := by
  by_contra! hh
  have hpos : a < c := by linarith only [w.length.1]
  have hr := trial_integer w.policy w.sigma w.loc.1 hpos w.branch w.same
    (by linarith only [w.length.2]) w.offset w.trace w.jump hh.le
    hargs.2.2.1 hargs.1 hargs.2.1 hargs.2.2.2 hB
  have hprice : val M ≤ R h u :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) unit_pos.le).trans hr
  exact (not_le_of_gt w.risk) (hm'.trans hprice)

theorem TrialData.advance (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    {l H : ℝ} (hB : B*Q p c ≤ Source.mass p a c)
    (h₁ : l ≤ d) (h₂ : 4.6 ≤ l) (h₃ : c-a-3.819 ≤ H) (h₄ : H ≤ 4.241)
    (g G b M : ℕ) (hm : M ≤ Gap.total g G b)
    (hargs : 0 < tick g ∧ tick g ≤ l-0.1 ∧ tick G ≤ 8.8 ∧
      (b:ℝ)*tick G ≤ tick g*(0.9994*B))
    (hm' : 0.22 ≤ val M ∨ 0.13 < val M + balance l H) :
    tick G ≤ d := by
  by_contra! hh
  have hpos : a < c := by linarith only [w.length.1]
  have hr := trial_integer w.policy w.sigma w.loc.1 hpos w.branch w.same
    (by linarith only [w.length.2]) w.offset w.trace w.jump hh.le
    hargs.2.2.1 hargs.1 (hargs.2.1.trans (sub_le_sub_right h₁ _)) hargs.2.2.2 hB
  have hprice : val M ≤ R h u :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) unit_pos.le).trans hr
  rcases hm' with h'|h'
  · exact (not_le_of_gt w.risk) (h'.trans hprice)
  exact (not_le_of_gt h') ((add_le_add hprice le_rfl).trans (w.debit ht h₁ h₂ h₃ h₄))


/-- A fourth moment times the shifted likelihood decays beyond its
stationary point. Both discarded pieces of the comparison use this. -/
theorem tilt_four {r k L M Y : ℝ} (hl : L ≤ x) (hr : r ≤ L)
    (hm : 4 ≤ k*(L-r)) (hv : (L-r)^4 ≤ Y*Real.exp (k*L-M)) :
    (x-r)^4*Real.exp (M-k*x) ≤ Y := by
  have he : x-r ≤ (L-r)*Real.exp (k*(x-L)/4) := by
    linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k*(x-L)/4)) (sub_nonneg.mpr hr)]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (hr.trans hl)) he 4
  rw [mul_pow,←Real.exp_nat_mul] at hh
  apply le_trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [mul_assoc,←Real.exp_add,show (↑(4:ℕ):ℝ)*(k*(x-L)/4)+(M-k*x) = -(k*L-M) by push_cast;ring,
    Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact hv

theorem trial_C {w : ℝ} (hw : w ≤ -14.70) :
    (w-0.15)^4*Real.exp ((-7)^2-(-7-0.15)*w) ≤ 1e-19 := by
  have he := exp_floor 112210000 1000000000000000000000000000000000000000 (by decide +kernel)
  norm_num at he
  rw [show (w-0.15)^4 = (-w- -0.15)^4 by ring,
    show (-7)^2-(-7-0.15)*w = 49-7.15*(-w) by ring]
  refine tilt_four (L:=14.70) (by linarith only [hw]) (by norm_num) (by norm_num) ?_
  norm_num
  linarith only [he]

theorem trial_D {w : ℝ} (hw : 6.9 ≤ w) :
    (w-0.15)^4*Real.exp (3.45^2-(3.45-0.15)*w) ≤ 0.04 := by
  have he := exp_floor 21735000 52000000000000000000 (by decide +kernel)
  norm_num at he
  refine tilt_four hw (by norm_num) (by norm_num) ?_
  norm_num
  linarith only [he]

end Wits.Gaussian.V14.Outer.Debit.Late

end
end

/- Source module: CP62Main -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Wits.Gaussian.Trace
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T h : ℝ → ℝ} {μ z s y r c δ K J u M a A w : ℝ}

def Paid (p : Parameters) (T : ℝ → ℝ) (μ s δ K : ℝ) (E : Set ℝ) :=
  ∃ b : ℝ → ℝ, Integrable b noise ∧ (∫ z, b z ∂noise) ≤ K ∧
    ∀ᵐ z ∂noise, ∀ D, δ ≤ D → (∫ t in E, pulseWeight T μ (z+s) t ∂p.source) ≤ D →
      (∫ t in E, pulseBill T μ s (z+s) t ∂p.source) ≤ b z*D

theorem charge (E : Set ℝ) (ht : Measurable T) (hδ : 0 < δ) (hK : 0 < K) (hM : 0 ≤ M)
    (h : M*(p.source.restrict E).real univ ≤ K^2*δ)
    (hw : ∀ᵐ t ∂p.source.restrict E, (T t-μ-s)^4*Real.exp (a^2-(a-s)*(T t-μ)) ≤ M) :
    Paid p T μ s δ K E :=
  tail_envelope (v:=fun t => T t-μ) (p.source.restrict E) (ht.sub measurable_const)
    hK hδ hM h hw (fun z => (weight_int p ht μ (z+s)).integrableOn)

theorem risk_from_shares (ht : Remote.Policy p T h) (hr : r<c) (hδ : 0<δ)
    (hL : Paid p T μ s δ K (Iic r)) (hR : Paid p T μ s δ J (Ioi c))
    {b : ℝ → ℝ} (hb : Integrable (fun z => b z ^ 2) noise)
    (hinner : ∀ z,
      δ ≤ (∫ t in Ioc r c, pulseWeight T μ (z+s) t ∂p.source) ∧
      |∫ t in Ioc r c, pulseBias T μ s (z+s) t ∂p.source| ≤
        b z*(∫ t in Ioc r c, pulseWeight T μ (z+s) t ∂p.source)) :
    R h (μ+s) ≤ K+(∫ z, b z ^ 2 ∂noise)+J := by
  obtain ⟨bL,hiL,hkL,heL⟩ := hL
  obtain ⟨bR,hiR,hkR,heR⟩ := hR
  calc R h (μ+s)
    _ ≤ ∫ z, bL z + b z ^ 2 + bR z ∂noise := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((hiL.add hb).add hiR)
      filter_upwards [heL,heR] with z hzL hzR
      obtain ⟨hd,hw⟩ := hinner z
      let y := μ+s-h (μ+(z+s))
      let D := ∫ t, pulseWeight T μ (z+s) t ∂p.source
      have hbound (E : Set ℝ) :
          (∫ t in E, pulseWeight T μ (z+s) t ∂p.source) ≤ D :=
        setIntegral_le_integral (weight_int p ht.adm.sig μ (z+s)) (.of_forall fun _ => (Real.exp_pos _).le)
      have hlow := hd.trans (hbound _)
      have h1 := (share_below p ht.adm.sig μ s (z+s) y (Iic r)).trans
        (hzL D hlow (hbound _))
      have h2 := (share_interior p ht.adm.sig _ y hw).trans
        (mul_le_mul_of_nonneg_left (hbound _) (sq_nonneg _))
      have h3 := (share_below p ht.adm.sig μ s (z+s) y (Ioi c)).trans
        (hzR D hlow (hbound _))
      have he := share_exact (μ:=μ) (s:=s) (z:=z+s) (y:=y) ht rfl
      rw [split_int (share_int p ht.adm.sig μ s (z+s) y) hr] at he
      change (μ+s-h (μ+s+z))^2 ≤ bL z+b z^2+bR z
      rw [show μ+s+z=μ+(z+s) by ring]
      apply le_of_mul_le_mul_right _ (hδ.trans_le hlow)
      rw [add_mul,add_mul]
      exact he.ge.trans (add_le_add (add_le_add h1 h2) h3)
    _ ≤ _ := by
      have hi : Integrable (fun z => bL z + b z ^ 2) noise := hiL.add hb
      rw [integral_add hi hiR,integral_add hiL hb]
      exact add_le_add (add_le_add hkL le_rfl) hkR

end Wits.Gaussian.V14.Outer.Debit.Late
end
/-! Uniform estimates for the bias and denominator on two successive branches. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {μ z s y r c δ K J u M a A w x v b : ℝ}

theorem exp_below_nat {n : ℕ} (hx : x ≤ n)
    (hb : (2.7182818286:ℝ)^n ≤ b*(n-x+1)) : Real.exp x ≤ b := by
  apply le_of_mul_le_mul_right _ (by linarith only [hx] : 0 < (n:ℝ)-x+1)
  have hi := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n
  rw [←Real.exp_nat_mul,mul_one] at hi
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((n:ℝ)-x)) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,show x+((n:ℝ)-x) = n by ring]
  exact hi.trans hb

theorem pulse_small_coeff (hx : |x| ≤ 1.35) : coeff x ≤ 6 := by
  have hp := abs_nonneg x
  have he : Real.exp (0.42*|x|) ≤ 2 := exp_below_nat (n:=1)
    (by norm_num; linarith only [hx]) (by norm_num; linarith only [hx])
  rw [coeff,div_le_iff₀ (by norm_num)]
  linarith only [he,hp]

theorem pulse_mid_coeff (hx : |x| ≤ 4.65) : coeff x ≤ 40 := by
  have hp := abs_nonneg x
  have he : Real.exp (0.42*|x|) ≤ 8 := exp_below_nat (n:=2)
    (by norm_num; linarith only [hx]) (by norm_num; linarith only [hx])
  rw [coeff,div_le_iff₀ (by norm_num)]
  linarith only [he,hp]

theorem pulse_far_coeff (hx : |x| ≤ 6.83) : coeff x ≤ 81 := by
  have hp := abs_nonneg x
  have he : Real.exp (0.42*|x|) ≤ 15.28+0.42*|x| := by
    apply exp_below_nat (n:=3)
    · norm_num; linarith only [hx]
    norm_num
    linarith only [mul_nonneg (sub_nonneg.mpr hx) hp,hx]
  rw [coeff,div_le_iff₀ (by norm_num)]
  linarith only [he]

theorem pulse_expansion (hv : |v| ≤ 0.42) (hx : |x| ≤ A)
    (hc : coeff x ≤ K) (hk : 0 ≤ K) :
    |v*lik x v-v| ≤ (A+0.21+0.42*K)*v^2 := by
  have hp := (abs_le.mp hv)
  have hq := (abs_le.mp hx)
  have hu : lik x v ≤ 1+v*x+K*v^2 :=
    (exponential hv x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))
  have hl : v*x-v^2/2+1 ≤ lik x v := Real.add_one_le_exp _
  have ht := mul_le_mul_of_nonneg_right hq.2 (sq_nonneg v)
  have hs := mul_le_mul_of_nonneg_right hq.1 (sq_nonneg v)
  have hn := mul_nonneg hk (sq_nonneg v)
  apply abs_le.mpr
  rcases le_total 0 v with h|h
  · constructor
    · linarith only [mul_le_mul_of_nonneg_left hl h,hs,
        mul_le_mul_of_nonneg_right hp.2 (sq_nonneg v),hn]
    linarith only [mul_le_mul_of_nonneg_left hu h,ht,
      mul_le_mul_of_nonneg_right hp.2 hn,sq_nonneg v]
  constructor
  · linarith only [mul_le_mul_of_nonpos_left hu h,hs,
      mul_le_mul_of_nonneg_right hp.1 hn,sq_nonneg v]
  linarith only [mul_le_mul_of_nonpos_left hl h,ht,
    mul_le_mul_of_nonneg_right hp.1 (sq_nonneg v),hn]

theorem pulse_num (p : Parameters) (hab : a < b) (hf : Branch f a b) (hd : b-a ≤ 10)
    (hx : |x| ≤ A) (hc : coeff x ≤ K) (hk : 0 ≤ K) :
    |num p f a b x| ≤ (A+0.21+0.42*K)*signalVar p f a b := by
  let F := fluctuation p f a b
  have hi : IntegrableOn F (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hq : IntegrableOn (fun t => F t^2) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w^2) (by fun_prop)
  have hl : IntegrableOn (fun t => F t*lik x (F t)) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w*lik x w) (by unfold lik;fun_prop)
  have hh : |∫ t in Ioc a b, F t*lik x (F t)-F t ∂p.source| ≤
      ∫ t in Ioc a b, (A+0.21+0.42*K)*(F t)^2 ∂p.source := by
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hq.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact pulse_expansion (fluctuation_bound p hab hf hd (Ioc_subset_Icc_self ht)) hx hc hk
  rw [integral_sub hl hi,show (∫ t in Ioc a b, F t ∂p.source) = 0 from
    fluctuation_zero p hab hf,sub_zero,integral_const_mul] at hh
  rw [num,abs_div,abs_of_pos (Source.pos p hab),signalVar,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (Source.pos _ hab).le

theorem pulse_den (p : Parameters) (hab : a < b) (hf : Branch f a b) (hd : b-a ≤ 10)
    (hv : signalVar p f a b ≤ 0.002) (hx : |x| ≤ 6.83) : den p f a b x ≤ 1.162 := by
  refine le_trans (b:=1+81*signalVar p f a b) ?_ (by linarith only [hv])
  rw [←centered_integral p hab hf x]
  refine div_le_div_of_nonneg_right ?_ (Source.pos _ hab).le
  refine integral_mono_ae (ctr_integrable p hf (lik x) (by unfold lik;fun_prop))
    (ctr_integrable p hf (fun v => 1+v*x+81*v^2) (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (exponential (fluctuation_bound p hab hf hd (Ioc_subset_Icc_self ht)) x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pulse_far_coeff hx) (sq_nonneg _)))

theorem pulse_var (hp : p.σ = 5) (ha : 23.55 ≤ a) (hab : a < b) (hf : Branch f a b) :
    signalVar p f a b ≤ 0.002 := by
  have h₀ : 0 < a := by linarith only [ha]
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) ha)
    (by norm_num : (0:ℝ) ≤ 0.042)
  exact (fluctuation_var hp h₀ hab hf).trans
    ((pow_le_pow_left₀ (by positivity) he 2).trans (by norm_num))

end Wits.Gaussian.V14.Outer.Debit.Late
end
/-! Gaussian mass estimates for the shifted query. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Central
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {r a c : ℝ}

theorem query_density (hp : p.σ=5) (ha : a ∈ Icc (31.59:ℝ) 32.36) :
    5e-11 ≤ dens p a := by
  have he := exp_floor (-42000000) 720000 (by decide +kernel)
  have hq : (0.00000000072:ℝ) ≤ Real.exp (-(a^2)/50) := by
    refine le_trans ?_ (he.trans (Real.exp_le_exp.mpr ?_))
    · norm_num
    push_cast
    linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 32.36+a by linarith only [ha.1])]
  rw [dens_eq hp]
  exact le_trans (by norm_num) (mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le
    (by norm_num)) hq (by norm_num) (by positivity))

theorem query_mills (hp : p.σ=5) (ha : 31.59 ≤ a) (hw : 5.8 ≤ c-a) :
    24.99*dens p a ≤ (a+0.8)*Source.mass p a c := by
  have hc : a<c := by linarith only [hw]
  have ha' : 0<a := by linarith only [ha]
  have he := gaussian_excess hp ha' hc.le
  have hi : Integrable (fun t : ℝ => t) (p.source.restrict (Ioc a c)) :=
    ((show Continuous (fun t : ℝ => t) by fun_prop).integrableOn_Icc
      (μ:=p.source)).mono_set Ioc_subset_Icc_self
  have hd (t : ℝ) : HasDerivAt (fun y => (-25)*dens p y) (t*dens p t) t := by
    convert (source_d hp t).const_mul (-25) using 1
    ring
  have hcont := continuous_dens hp
  have hint : IntervalIntegrable (fun t => t*dens p t) volume a c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [integral_sub hi (integrable_const _),setIntegral_const,smul_eq_mul,
    integrate_density p _ hc.le,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      hint] at he
  have hv : 25/a ≤ 0.8 := (div_le_iff₀ ha').mpr (by linarith only [ha])
  have hlow : 2500 ≤ Real.exp ((2*a*(c-a)+(c-a)^2)/50) := by
    have hu := exp_floor 16000000 2900000000000000000 (by decide +kernel)
    refine le_trans ?_ (hu.trans (Real.exp_le_exp.mpr ?_))
    · norm_num
    push_cast
    linarith only [mul_le_mul ha hw (by norm_num) ha'.le,
      pow_le_pow_left₀ (by norm_num) hw 2]
  have hdens := dens_change hp a (c-a)
  rw [show a+(c-a)=c by ring,neg_div,Real.exp_neg] at hdens
  have hfinal : 2500*dens p c ≤ dens p a := by
    refine (mul_le_mul_of_nonneg_right hlow (show 0 ≤ dens p c from gaussianPDFReal_nonneg ..)).trans_eq ?_
    rw [hdens,←mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
  unfold Source.mass
  linarith only [he,mul_le_mul_of_nonneg_left hv (measureReal_nonneg (μ:=p.source)
    (s:=Ioc a c)),hfinal]

theorem query_mass (hp : p.σ=5) (ha : a ∈ Icc (31.59:ℝ) 32.36) (hw : 5.8 ≤ c-a) :
    3e-11 ≤ Source.mass p a c := by
  have hc : a<c := by linarith only [hw]
  linarith only [query_density hp ha,query_mills hp ha.1 hw,
    mul_le_mul_of_nonneg_right ha.2 (Source.pos p hc).le]

theorem previous_density (hp : p.σ=5) (ha : a ≤ 32.36) (hr : r<a)
    (hw : a-r ≤ 8.04) : dens p r ≤ 9083*dens p a := by
  have h0 : (0:ℝ) ≤ dens p r := gaussianPDFReal_nonneg ..
  have hi : -(9.114144:ℝ) ≤ -(2*r*(a-r)+(a-r)^2)/50 := by
    have h2 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hr.le)
    have h3 := mul_nonneg (sub_nonneg.mpr hw)
      (show 0 ≤ (64.72-8.04)-(a-r) by linarith only [hw])
    linarith only [h2,h3]
  have hL : (0.000110096:ℝ) ≤ Real.exp (-(2*r*(a-r)+(a-r)^2)/50) := by
    refine le_trans ?_ ((exp_floor (-18228288) 110096000000 (by decide +kernel)).trans
      (Real.exp_le_exp.mpr (le_trans ?_ hi))) <;> norm_num
  have hd := dens_change hp r (a-r)
  rw [show r+(a-r)=a by ring] at hd
  linarith only [hd,h0,mul_le_mul_of_nonneg_right hL h0]

theorem previous_ratio (hp : p.σ=5) (ha : a ∈ Icc (31.59:ℝ) 32.36)
    (hr : r<a) (hw : a-r ≤ 8.04) (hu : 5.8 ≤ c-a) :
    Source.mass p r a ≤ 12500*Source.mass p a c := by
  have hc : a<c := by linarith only [hu]
  have h0 : 0<r := by linarith only [ha.1,hw]
  have h1 : a ≤ 49.4 := by linarith only [ha.2]
  have he : Source.mass p r a = Q p r-Q p a := by
    rw [Source.mass,←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr.le) measurableSet_Ioi]
    rfl
  have hm : Q p 49.4 ≤ Q p a := measureReal_mono (Ioi_subset_Ioi h1)
  have ht : r*Source.mass p r a ≤ 25*dens p r := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) h0.le).trans (mills hp (hr.le.trans h1))
  have hq : (25*9083)*(a+0.8) ≤ 12500*24.99*r := by linarith only [ha.1,hw]
  apply le_of_mul_le_mul_left _ h0
  linarith only [ht,previous_density hp ha.2 hr hw,query_mills hp ha.1 hu,
    mul_le_mul_of_nonneg_right hq (Source.pos p hc).le]

end Wits.Gaussian.V14.Outer.Debit.Late
end
/-! Exact transfer of branch-centered means to a common posterior query. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Central
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {μ z y r c a w x b d : ℝ}

def coreWeight (p : Parameters) (T : ℝ → ℝ) (μ a b z : ℝ) :=
  ∫ t in Ioc a b, pulseWeight T μ (z+0.15) t ∂p.source
def coreBias (p : Parameters) (T : ℝ → ℝ) (μ a b z : ℝ) :=
  ∫ t in Ioc a b, pulseBias T μ 0.15 (z+0.15) t ∂p.source

theorem core_nonneg (p : Parameters) (T : ℝ → ℝ) (μ a b z : ℝ) :
    0 ≤ coreWeight p T μ a b z := integral_nonneg fun _ => (Real.exp_pos _).le

theorem joint_weight (p : Parameters) (ht : Measurable T) (ha : a<b)
    (he : EqOn T f (Ioo a b)) (hd : μ-intervalMean p f a b=d) (z : ℝ) :
    coreWeight p T μ a b z =
      (lik (z+0.15) (-d)*Source.mass p a b)*den p f a b (z+0.15+d) ∧
    coreBias p T μ a b z = (lik (z+0.15) (-d)*Source.mass p a b)*
      ((0.15+d)*den p f a b (z+0.15+d)-num p f a b (z+0.15+d)) := by
  let m := intervalMean p f a b
  let v := z+0.15+d
  let w := lik (z+0.15) (-d)
  have hw (t : ℝ) : pulseWeight T μ (z+0.15) t = w * lik v (T t-m) := by
    unfold pulseWeight w v m lik
    rw [←Real.exp_add,←hd]
    congr 1
    ring
  have hx (t : ℝ) : pulseBias T μ 0.15 (z+0.15) t =
      w*((0.15+d)*lik v (T t-m)-(T t-m)*lik v (T t-m)) := by
    rw [pulseBias,weight_eq,←pulseWeight,hw]
    have hm : m=μ-d := by unfold m;linarith only [hd]
    rw [hm]
    ring
  constructor
  · unfold coreWeight
    simp_rw [hw]
    rw [integral_const_mul]
    unfold m v w
    rw [integral_lik p ha he]
    ring
  unfold coreBias
  simp_rw [hx]
  rw [integral_const_mul,integral_sub ((lik_integrable p ht m v).const_mul _).integrableOn
    (moment_integrable p ht m v).integrableOn,integral_const_mul]
  unfold m v w
  rw [integral_lik p ha he,integral_num p ha he]
  ring

theorem joint_bounded (p : Parameters) (ht : Measurable T) (ha : a<b)
    (he : EqOn T f (Ioo a b)) (hd : μ-intervalMean p f a b=d)
    (hw : |(0.15+d)*den p f a b (z+0.15+d)-num p f a b (z+0.15+d)| ≤
      w*den p f a b (z+0.15+d)) :
    |coreBias p T μ a b z| ≤ w*coreWeight p T μ a b z := by
  obtain ⟨hu,hv⟩ := joint_weight p ht ha he hd z
  have h0 : 0 ≤ lik (z+0.15) (-d)*Source.mass p a b :=
    mul_nonneg (Real.exp_pos _).le (Source.pos p ha).le
  rw [hu,hv,abs_mul,abs_of_nonneg h0,mul_left_comm w]
  exact mul_le_mul_of_nonneg_left hw h0

theorem joint_rough (p : Parameters) (ht : Measurable T) (ha : a<b) (hf : Branch f a b)
    (he : EqOn T f (Ioo a b)) (hd : μ-intervalMean p f a b ∈ Icc (0:ℝ) 8.18)
    (hw : b-a ≤ 10) (z : ℝ) :
    |coreBias p T μ a b z| ≤ 9*coreWeight p T μ a b z := by
  unfold coreBias coreWeight
  rw [←Real.norm_eq_abs,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((weight_int p ht μ (z+0.15)).const_mul _).integrableOn
  filter_upwards [ae_branch p he,ae_restrict_mem measurableSet_Ioc] with t ht' ht''
  have hx := abs_le.mp (fluctuation_bound p ha hf hw (Ioc_subset_Icc_self ht''))
  unfold fluctuation at hx
  rw [Real.norm_eq_abs,pulseBias,weight_eq,pulseWeight,ht',abs_mul,
    abs_of_pos (show 0 < lik (z+0.15) (f t-μ) from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hx.2,hd.1],
    by linarith only [hx.1,hd.2]⟩) (Real.exp_pos _).le

theorem primary_floor (hp : p.σ=5) (ht : Measurable T) (hl : 31.59 ≤ a)
    (hc : a<c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (z : ℝ) :
    0.9994*Source.mass p a c ≤ coreWeight p T (intervalMean p f a c) a c z := by
  have hi := (joint_weight p ht hc he (sub_self _) z).1
  rw [hi,neg_zero,show lik (z+0.15) 0=1 by simp [lik],one_mul,mul_comm (Source.mass p a c)]
  refine mul_le_mul_of_nonneg_right ?_ (Source.pos p hc).le
  linarith only [den_lower p hc hf (z+0.15+0), trace_variance hp hl hc hf]

theorem primary_max (hp : p.σ=5) (ht : Measurable T) (hl : 31.59 ≤ a)
    (hc : a<c) (hf : Branch f a c) (he : EqOn T f (Ioo a c)) (hd : c-a ≤ 10)
    (hz : z ∈ Icc (-4.5:ℝ) 4.5) :
    |coreBias p T (intervalMean p f a c) a c z| ≤
      0.2*coreWeight p T (intervalMean p f a c) a c z := by
  apply joint_bounded p ht hc he (sub_self _)
  have hv : |z+0.15+0| ≤ 4.65 := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hn := abs_le.mp (pulse_num p hc hf hd hv (pulse_mid_coeff hv) (by norm_num))
  have hs := trace_variance hp hl hc hf
  have hu := den_lower p hc hf (z+0.15+0)
  exact abs_le.mpr ⟨by linarith only [hu,hs,hn.2],by linarith only [hu,hs,hn.1]⟩

theorem primary_close (hp : p.σ=5) (ht : Measurable T) (hl : 31.59 ≤ a)
    (hc : a<c) (hf : Branch f a c) (he : EqOn T f (Ioo a c)) (hd : c-a ≤ 10)
    (hz : z ∈ Icc (-1.5:ℝ) 4.5) :
    |coreBias p T (intervalMean p f a c) a c z| ≤
      0.155*coreWeight p T (intervalMean p f a c) a c z := by
  apply joint_bounded p ht hc he (sub_self _)
  have hv : |z+0.15+0| ≤ 4.65 := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hn := abs_le.mp (pulse_num p hc hf hd hv (pulse_mid_coeff hv) (by norm_num))
  have hw : |(-1.35:ℝ)| ≤ 1.35 := abs_le.mpr ⟨by norm_num,by norm_num⟩
  have hb := abs_le.mp (pulse_num p hc hf hd hw (pulse_small_coeff hw) (by norm_num))
  have hj := increasing_num p hf hc (show -1.35 ≤ z+0.15+0 by linarith only [hz.1])
  have hs := trace_variance hp hl hc hf
  have hu := den_lower p hc hf (z+0.15+0)
  exact abs_le.mpr ⟨by linarith only [hu,hs,hn.2],by linarith only [hu,hs,hb.1,hj]⟩

theorem previous_max (hp : p.σ=5) (ht : Measurable T) (hl : 23.55 ≤ r)
    (hr : r<a) (hg : Branch g r a) (he : EqOn T g (Ioo r a)) (hw : a-r ≤ 10)
    (hd : μ-intervalMean p g r a=d) (hb : d ∈ Icc (7.97:ℝ) 8.18)
    (hz : -4.5 ≤ z) :
    |coreBias p T μ r a z| ≤ 8.34*coreWeight p T μ r a z := by
  have hn : 0 ≤ coreBias p T μ r a z := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_branch p he,ae_restrict_mem measurableSet_Ioc] with t ht' ht''
    have hh := abs_le.mp (fluctuation_bound p hr hg hw (Ioc_subset_Icc_self ht''))
    unfold fluctuation at hh
    rw [pulseBias,weight_eq,ht']
    exact mul_nonneg (by linarith only [hd,hb.1,hh.2]) (Real.exp_pos _).le
  rw [abs_of_nonneg hn]
  obtain ⟨hu,hv⟩ := joint_weight p ht hr he hd z
  rw [hu,hv,mul_left_comm (8.34:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (Source.pos p hr).le)
  have hv' := pulse_var hp hl hr hg
  have hb' := (abs_le.mp (num_bound p hr hg hw)).1
  have hl' := increasing_num p hg hr (show 0 ≤ z+0.15+d by linarith only [hz,hb.1])
  have he' := den_lower p hr hg (z+0.15+d)
  have h0 : 0 ≤ den p g r a (z+0.15+d) := by linarith only [hv',he']
  linarith only [mul_le_mul_of_nonneg_right hb.2 h0,hb',hl',he',hv']

theorem previous_small (hp : p.σ=5) (ht : Measurable T) (hl : 23.55 ≤ r)
    (hr : r<a) (hg : Branch g r a) (he : EqOn T g (Ioo r a)) (hw : a-r ≤ 10)
    (hd : μ-intervalMean p g r a=d) (hb : d ∈ Icc (7.97:ℝ) 8.18)
    (hz : z ∈ Icc (-4.5:ℝ) (-1.5)) :
    coreWeight p T μ r a z ≤
      (Real.exp (7.97*(-z-0.15)-7.97^2/2)*Source.mass p r a)*1.162 := by
  have hev : lik (z+0.15) (-d) ≤ Real.exp (7.97*(-z-0.15)-7.97^2/2) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hb.1)
      (show 0 ≤ z+0.15+(d+7.97)/2 by linarith only [hz.1,hb.1])]
  have hz' : |z+0.15+d| ≤ 6.83 := abs_le.mpr
    ⟨by linarith only [hz.1,hb.1],by linarith only [hz.2,hb.2]⟩
  have hvar := pulse_var hp hl hr hg
  have hu := pulse_den p hr hg hw hvar hz'
  rw [(joint_weight p ht hr he hd z).1]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (Real.exp_pos _).le
    (Source.pos p hr).le)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hev (Source.pos p hr).le) (by norm_num))

theorem previous_decrease (p : Parameters) (ht : Measurable T)
    (hr : r<a) (hg : Branch g r a) (he : EqOn T g (Ioo r a)) (hw : a-r ≤ 10)
    (hd : 7.97 ≤ μ-intervalMean p g r a) (hz : y ≤ z) :
    coreWeight p T μ r a z ≤ coreWeight p T μ r a y := by
  apply integral_mono_ae (weight_int p ht μ (z+0.15)).integrableOn
    (weight_int p ht μ (y+0.15)).integrableOn
  filter_upwards [ae_branch p he,ae_restrict_mem measurableSet_Ioc] with t ht' ht''
  have hh := abs_le.mp (fluctuation_bound p hr hg hw (Ioc_subset_Icc_self ht''))
  unfold fluctuation at hh
  rw [pulseWeight,pulseWeight,ht']
  exact Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonpos_left
    (add_le_add hz le_rfl) (by linarith only [hd,hh.2] : g t-μ ≤ 0)) _)

theorem core_split (p : Parameters) (ht : Measurable T) (hr : r<a) (ha : a<c)
    (μ z : ℝ) :
    coreWeight p T μ r c z = coreWeight p T μ r a z+coreWeight p T μ a c z ∧
    coreBias p T μ r c z = coreBias p T μ r a z+coreBias p T μ a c z := by
  have hd : Disjoint (Ioc r a) (Ioc a c) := disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
  have hu : Ioc r a ∪ Ioc a c = Ioc r c := Ioc_union_Ioc_eq_Ioc hr.le ha.le
  unfold coreWeight coreBias
  rw [←setIntegral_union hd measurableSet_Ioc (weight_int p ht μ (z+0.15)).integrableOn
    (weight_int p ht μ (z+0.15)).integrableOn,
    ←setIntegral_union hd measurableSet_Ioc (bias_int p ht μ 0.15 (z+0.15)).integrableOn
    (bias_int p ht μ 0.15 (z+0.15)).integrableOn,hu]
  exact ⟨rfl,rfl⟩

end Wits.Gaussian.V14.Outer.Debit.Late
end
/-! Posterior odds and the two central branch bounds at every noise value. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Central
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {μ z y r c a w x b d : ℝ}

theorem core_lift (h : y ≤ trialOdds z*x) :
    8.34*y+0.2*x ≤ trialCore z*(y+x) := by
  have hp := trialOdds_pos z
  apply le_of_mul_le_mul_right _ (show 0<1+trialOdds z by positivity)
  rw [trialCore,show (0.2+(8.34-0.2)*(trialOdds z/(1+trialOdds z)))*(y+x)*(1+trialOdds z) =
    (0.2+8.34*trialOdds z)*(y+x) by
      rw [mul_right_comm _ (y+x)]
      congr 1
      field_simp
      ring]
  linarith only [h]

theorem core_small : trialOdds (-1.5) ≤ 0.0002 := by
  have he := exp_floor 40000000 100000000000000000000000 (by decide +kernel)
  have hh : 1e8 ≤ Real.exp (-(7.97*(-(-1.5:ℝ)-0.15)-7.97^2/2)) := by
    exact (le_trans (by norm_num) he).trans (Real.exp_le_exp.mpr (by norm_num))
  unfold trialOdds
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at hh
  linarith only [hh]

structure PairData (p : Parameters) (T f g : ℝ → ℝ) (r a c : ℝ) : Prop where
  sig : p.σ=5
  mt : Measurable T
  place : a ∈ Icc (31.59:ℝ) 32.36
  len : c-a ∈ Ioc (5.8:ℝ) 8.06
  prior : r<a
  width : a-r ≤ 8.04
  first : Branch f a c
  inner : EqOn T f (Ioo a c)
  second : Branch g r a
  other : EqOn T g (Ioo r a)
  gap : intervalMean p f a c-intervalMean p g r a ∈ Icc (7.97:ℝ) 8.18

theorem PairData.next (h : PairData p T f g r a c) : a<c := by linarith only [h.len.1]
theorem PairData.low (h : PairData p T f g r a c) : 23.55 ≤ r := by linarith only [h.place.1,h.width]
theorem PairData.front (h : PairData p T f g r a c) : c-a ≤ 10 := by linarith only [h.len.2]
theorem PairData.back (h : PairData p T f g r a c) : a-r ≤ 10 := by linarith only [h.width]

theorem PairData.odds (h : PairData p T f g r a c) (hz : z ∈ Icc (-4.5:ℝ) (-1.5)) :
    coreWeight p T (intervalMean p f a c) r a z ≤
      trialOdds z*coreWeight p T (intervalMean p f a c) a c z := by
  refine (previous_small h.sig h.mt h.low h.prior h.second h.other h.back rfl h.gap hz).trans ?_
  have h₁ := previous_ratio h.sig h.place h.prior h.width h.len.1.le
  have h₂ := primary_floor h.sig h.mt h.place.1 h.next h.first h.inner z
  have h₃ : 0<Source.mass p a c := Source.pos p h.next
  have h₄ := Real.exp_pos (7.97*(-z-0.15)-7.97^2/2)
  unfold trialOdds
  linarith only [mul_le_mul_of_nonneg_left h₁ h₄.le,mul_le_mul_of_nonneg_left h₂ h₄.le,
    mul_pos h₃ h₄]

theorem PairData.control (h : PairData p T f g r a c) (z : ℝ) :
    0.9994*Source.mass p a c ≤ coreWeight p T (intervalMean p f a c) r c z ∧
    |coreBias p T (intervalMean p f a c) r c z| ≤
      trialBand z*coreWeight p T (intervalMean p f a c) r c z := by
  let μ := intervalMean p f a c
  obtain ⟨hu,hv⟩ := core_split p h.mt h.prior h.next μ z
  have h₀ := core_nonneg p T μ a c z
  have h₁ := core_nonneg p T μ r a z
  change 0.9994*Source.mass p a c ≤ coreWeight p T μ r c z ∧
    |coreBias p T μ r c z| ≤ trialBand z*coreWeight p T μ r c z
  rw [hu,hv]
  refine ⟨(primary_floor h.sig h.mt h.place.1 h.next h.first h.inner z).trans
    (le_add_of_nonneg_left h₁), (abs_add_le _ _).trans ?_⟩
  unfold trialBand
  split
  next hz =>
    have hb := previous_max h.sig h.mt h.low h.prior h.second h.other h.back
      (μ:=μ) rfl h.gap hz.1
    split
    next hl =>
      exact (add_le_add hb (primary_max h.sig h.mt h.place.1 h.next h.first h.inner
        h.front hz)).trans (core_lift (h.odds ⟨hz.1,hl⟩))
    next hl =>
      have hl' := (not_le.mp hl).le
      have h₃ := primary_close h.sig h.mt h.place.1 h.next h.first h.inner h.front
        ⟨hl',hz.2⟩
      have hv' := (previous_small h.sig h.mt h.low h.prior h.second h.other h.back
        (μ:=μ) rfl h.gap (show (-1.5:ℝ) ∈ Icc (-4.5:ℝ) (-1.5) by norm_num))
      have hm := previous_ratio h.sig h.place h.prior h.width h.len.1.le
      have hn := primary_floor h.sig h.mt h.place.1 h.next h.first h.inner z
      have he := Real.exp_pos (7.97*(-(-1.5:ℝ)-0.15)-7.97^2/2)
      have hc : coreWeight p T μ r a z ≤ trialOdds (-1.5)*coreWeight p T μ a c z := by
        refine ((previous_decrease p h.mt h.prior h.second h.other h.back
          (μ:=μ) h.gap.1 hl').trans hv').trans ?_
        unfold trialOdds μ
        linarith only [mul_le_mul_of_nonneg_left hm he.le,mul_le_mul_of_nonneg_left hn he.le,
          mul_pos (Source.pos p h.next) he]
      have hk := hc.trans (mul_le_mul_of_nonneg_right core_small h₀)
      refine (add_le_add hb h₃).trans ?_
      linarith only [hk,h₀,h₁]
  next hz =>
    have hs : μ-intervalMean p g r a ∈ Icc (0:ℝ) 8.18 :=
      ⟨(by norm_num : (0:ℝ) ≤ 7.97).trans h.gap.1,h.gap.2⟩
    have hs' : μ-intervalMean p f a c ∈ Icc (0:ℝ) 8.18 := by unfold μ;norm_num
    rw [mul_add]
    exact add_le_add (joint_rough p h.mt h.prior h.second h.other hs h.back _)
      (joint_rough p h.mt h.next h.first h.inner hs' h.front _)

end Wits.Gaussian.V14.Outer.Debit.Late
end
end

/- Source module: CP63Price -/
@[expose] public section

/-! Terminal-price subdivisions. The cuts are unrestricted within
the respective length bands. Integer tests use 245 noise intervals each. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Central Parameters Gap
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 40000000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {a c u d : ℝ}

theorem TrialData.ratio0 (w : TrialData p T f h a c u d)
    (hl : 5.8 ≤ c-a) : 3401*Q p c ≤ Source.mass p a c := by
  have he := exp_floor 16003360 2985964479272917495 (by decide +kernel)
  refine trial_ratio (k:=1.14) (X:=(2985964479272917495:ℝ)/1000000000000000)
    w.sigma w.loc.1 (by linarith only [hl]) (by linarith only [w.length.2,w.loc.2])
    (by linarith only [hl,w.loc.2]) (by norm_num) ?_ (by norm_num)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith only [w.loc.1] : 0 ≤ a)
  have h₂ := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [h₁,h₂,w.loc.1]

theorem TrialData.separated (w : TrialData p T f h a c u d) : 7.28 ≤ d := by
  have hb := w.ratio0 w.length.1.le
  have h460 := w.jump
  have h677 := w.above hb 450 677 2259 220000000000000 (by decide +kernel)
    (by norm_num [tick] at h460 ⊢; linarith only [h460])
    (by norm_num [val,unit])
  have h721 := w.above hb 667 721 3144 220000000000000 (by decide +kernel)
    (by norm_num [tick] at h677 ⊢; linarith only [h677])
    (by norm_num [val,unit])
  have h728 := w.above hb 711 728 3319 220000000000000 (by decide +kernel)
    (by norm_num [tick] at h721 ⊢; linarith only [h721])
    (by norm_num [val,unit])
  norm_num [tick] at h728 ⊢
  linarith only [h728]

theorem TrialData.band0 (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    (hl : 5.8 ≤ c-a) (hr : c-a ≤ 7.4) : False := by
  have hB := w.ratio0 hl
  have hH : c-a-3.819 ≤ 3.581 := by linarith only [hr]
  have h728 := w.separated
  have h801 := w.advance ht hB h728 (by norm_num [tick]) hH (by norm_num)
    718 801 3046 53669900000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  exact w.reject ht h801 (by norm_num [tick]) hH (by norm_num) (by norm_num [tick,balance])

theorem TrialData.ratio1 (w : TrialData p T f h a c u d)
    (hl : 7.4 ≤ c-a) : 40934*Q p c ≤ Source.mass p a c := by
  have he := exp_floor 20891680 34400856047662934012 (by decide +kernel)
  refine trial_ratio (k:=1.19) (X:=(34400856047662934012:ℝ)/1000000000000000)
    w.sigma w.loc.1 (by linarith only [hl]) (by linarith only [w.length.2,w.loc.2])
    (by linarith only [hl,w.loc.2]) (by norm_num) ?_ (by norm_num)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith only [w.loc.1] : 0 ≤ a)
  have h₂ := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [h₁,h₂,w.loc.1]

theorem TrialData.band1 (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    (hl : 7.4 ≤ c-a) (hr : c-a ≤ 7.9) : False := by
  have hB := w.ratio1 hl
  have hH : c-a-3.819 ≤ 4.081 := by linarith only [hr]
  have h460 := w.jump
  have h729 := w.advance ht hB h460 (by norm_num [tick]) hH (by norm_num)
    450 729 25252 221306100000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h779 := w.advance ht hB h729 (by norm_num [tick]) hH (by norm_num)
    719 779 37758 223172900000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h792 := w.advance ht hB h779 (by norm_num [tick]) hH (by norm_num)
    769 792 39721 197951000000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h804 := w.advance ht hB h792 (by norm_num [tick]) hH (by norm_num)
    782 804 39790 161111200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h819 := w.advance ht hB h804 (by norm_num [tick]) hH (by norm_num)
    794 819 39660 122386300000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h845 := w.advance ht hB h819 (by norm_num [tick]) hH (by norm_num)
    809 845 39166 73637500000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  exact w.reject ht h845 (by norm_num [tick]) hH (by norm_num) (by norm_num [tick,balance])

theorem TrialData.ratio2 (w : TrialData p T f h a c u d)
    (hl : 7.9 ≤ c-a) : 91238*Q p c ≤ Source.mass p a c := by
  have he := exp_floor 22461280 75405554886353917950 (by decide +kernel)
  refine trial_ratio (k:=1.21) (X:=(75405554886353917950:ℝ)/1000000000000000)
    w.sigma w.loc.1 (by linarith only [hl]) (by linarith only [w.length.2,w.loc.2])
    (by linarith only [hl,w.loc.2]) (by norm_num) ?_ (by norm_num)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith only [w.loc.1] : 0 ≤ a)
  have h₂ := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [h₁,h₂,w.loc.1]

theorem TrialData.band2 (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    (hl : 7.9 ≤ c-a) (hr : c-a ≤ 8.03) : False := by
  have hB := w.ratio2 hl
  have hH : c-a-3.819 ≤ 4.211 := by linarith only [hr]
  have h460 := w.jump
  have h745 := w.advance ht hB h460 (by norm_num [tick]) hH (by norm_num)
    450 745 55077 220021200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h797 := w.advance ht hB h745 (by norm_num [tick]) hH (by norm_num)
    735 797 84089 220495900000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h804 := w.advance ht hB h797 (by norm_num [tick]) hH (by norm_num)
    787 804 89255 220236200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h808 := w.advance ht hB h804 (by norm_num [tick]) hH (by norm_num)
    794 808 89603 206970200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h812 := w.advance ht hB h808 (by norm_num [tick]) hH (by norm_num)
    798 812 89611 192925800000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h816 := w.advance ht hB h812 (by norm_num [tick]) hH (by norm_num)
    802 816 89618 179786300000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h820 := w.advance ht hB h816 (by norm_num [tick]) hH (by norm_num)
    806 820 89626 167408700000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h824 := w.advance ht hB h820 (by norm_num [tick]) hH (by norm_num)
    810 824 89634 155799600000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h829 := w.advance ht hB h824 (by norm_num [tick]) hH (by norm_num)
    814 829 89533 141985200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h836 := w.advance ht hB h829 (by norm_num [tick]) hH (by norm_num)
    819 836 89329 124299800000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h846 := w.advance ht hB h836 (by norm_num [tick]) hH (by norm_num)
    826 846 89027 102497800000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h866 := w.advance ht hB h846 (by norm_num [tick]) hH (by norm_num)
    836 866 88024 68333400000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  exact w.reject ht h866 (by norm_num [tick]) hH (by norm_num) (by norm_num [tick,balance])

theorem TrialData.ratio3 (w : TrialData p T f h a c u d)
    (hl : 8.03 ≤ c-a) : 112075*Q p c ≤ Source.mass p a c := by
  have he := exp_floor 22872652 92625714748067427169 (by decide +kernel)
  refine trial_ratio (k:=1.21) (X:=(92625714748067427169:ℝ)/1000000000000000)
    w.sigma w.loc.1 (by linarith only [hl]) (by linarith only [w.length.2,w.loc.2])
    (by linarith only [hl,w.loc.2]) (by norm_num) ?_ (by norm_num)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith only [w.loc.1] : 0 ≤ a)
  have h₂ := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [h₁,h₂,w.loc.1]

theorem TrialData.band3 (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    (hl : 8.03 ≤ c-a) (hr : c-a ≤ 8.06) : False := by
  have hB := w.ratio3 hl
  have hH : c-a-3.819 ≤ 4.241 := by linarith only [hr]
  have h460 := w.jump
  have h748 := w.advance ht hB h460 (by norm_num [tick]) hH (by norm_num)
    450 748 67384 223711100000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h801 := w.advance ht hB h748 (by norm_num [tick]) hH (by norm_num)
    738 801 103198 221503900000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h808 := w.advance ht hB h801 (by norm_num [tick]) hH (by norm_num)
    791 808 109651 221537400000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h811 := w.advance ht hB h808 (by norm_num [tick]) hH (by norm_num)
    798 811 110212 212361400000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h814 := w.advance ht hB h811 (by norm_num [tick]) hH (by norm_num)
    801 814 110218 201461100000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h816 := w.advance ht hB h814 (by norm_num [tick]) hH (by norm_num)
    804 816 110360 194977400000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h818 := w.advance ht hB h816 (by norm_num [tick]) hH (by norm_num)
    806 818 110364 188205600000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h820 := w.advance ht hB h818 (by norm_num [tick]) hH (by norm_num)
    808 820 110368 181597000000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h822 := w.advance ht hB h820 (by norm_num [tick]) hH (by norm_num)
    810 822 110372 175243700000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h824 := w.advance ht hB h822 (by norm_num [tick]) hH (by norm_num)
    812 824 110376 169089200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h827 := w.advance ht hB h824 (by norm_num [tick]) hH (by norm_num)
    814 827 110247 159806800000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h830 := w.advance ht hB h827 (by norm_num [tick]) hH (by norm_num)
    817 830 110253 151360500000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h833 := w.advance ht hB h830 (by norm_num [tick]) hH (by norm_num)
    820 833 110259 143317300000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h837 := w.advance ht hB h833 (by norm_num [tick]) hH (by norm_num)
    823 837 110134 132857300000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h843 := w.advance ht hB h837 (by norm_num [tick]) hH (by norm_num)
    827 843 109881 118336500000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h852 := w.advance ht hB h843 (by norm_num [tick]) hH (by norm_num)
    833 852 109509 99258200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h871 := w.advance ht hB h852 (by norm_num [tick]) hH (by norm_num)
    842 871 108278 67302600000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h880 := w.advance ht hB h871 (by norm_num [tick]) hH (by norm_num)
    861 880 109589 57706100000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  exact w.reject ht h880 (by norm_num [tick]) hH (by norm_num) (by norm_num [tick,balance])

theorem TrialData.price (w : TrialData p T f h a c u d) :
    0.13 < R h (intervalMean p f a c+0.15) := by
  by_contra! ht
  rcases le_total (c-a) 7.4 with h₁|h₁
  · exact w.band0 ht w.length.1.le h₁
  rcases le_total (c-a) 7.9 with h₂|h₂
  · exact w.band1 ht h₁ h₂
  rcases le_total (c-a) 8.03 with h₃|h₃
  · exact w.band2 ht h₂ h₃
  exact w.band3 ht h₃ w.length.2

end Wits.Gaussian.V14.Outer.Debit.Late

end
end
