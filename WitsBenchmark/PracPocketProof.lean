/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRiseTravel
public import WitsBenchmark.PracWayTransport

public import WitsBenchmark.PracRisePade

public import WitsBenchmark.PracDefect_M
public import WitsBenchmark.PracParts


public import WitsBenchmark.PracPocketRaw_M
public import WitsBenchmark.PracRebase
public import WitsBenchmark.PracInPoly

/- Source module: PracRiseShift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

open Central
def kernel (a s : ℝ) := exp (-(s*(2*a+s))/50)

def factor (p : Parameters) (r a y : ℝ) := dens p r * exp (-(r-a)*y/25)

theorem factor_nonneg (p : Parameters) (r a y : ℝ) : 0 ≤ factor p r a y :=
  mul_nonneg (gaussianPDFReal_nonneg ..) (Real.exp_pos _).le

theorem factor_drop (ha : a ≤ r) (hs : s ≤ t) :
    factor p r a t ≤ factor p r a s := by
  unfold factor
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha)])

theorem kernel_pos (a s : ℝ) : 0 < kernel a s := Real.exp_pos _

theorem kernel_drop (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : s ≤ t) :
    kernel a t ≤ kernel a s := by
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ht ha, pow_le_pow_left₀ hs ht 2])

theorem density_factor (hp : p.σ=5) (a r s : ℝ) :
    dens p (r+s) = factor p r a s * kernel a s := by
  rw [add_comm r,source_slide hp,factor,kernel,mul_comm _ (dens p r),mul_assoc (dens p r),← Real.exp_add]
  congr 2
  ring

theorem use_cover (hp : p.σ=5) (ha : a ≤ r) (hk : 0 < K) (hc : 0.06 ≤ c) (hs : s ≤ t)
    (hv : allowed K L J s v) (hb : cover K L J z c t b) :
    dens p (r+s) * heightScore c z v ≤ factor p r a (cut K L J c) * (kernel a s*b) := by
  have h1 : heightScore c z v ≤ b := by
    apply hb
    refine ⟨hv.1,?_⟩
    rcases hv.2 with h|h|h
    · exact .inl (h.trans (max_le_max le_rfl (div_le_div_of_nonneg_right hs hk.le)))
    · exact .inr (.inl ⟨h.1.trans hs,h.2⟩)
    exact .inr (.inr (h.trans hs))
  have h2 := (kernel_pos a s).le
  rw [density_factor hp a,mul_assoc]
  rcases lt_or_ge s (cut K L J c) with h|h
  · exact le_trans (mul_le_mul_of_nonpos_right (factor_drop ha h.le)
      (mul_nonpos_of_nonneg_of_nonpos h2 (before_cut hk hc h hv)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) (factor_nonneg ..))
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) (factor_nonneg ..))
    (mul_le_mul_of_nonneg_right (factor_drop ha h)
      (mul_nonneg h2 (cover_nonneg hk (by linarith only [hc]) (h.trans hs) hb)))

end Wits.Gaussian.Local.Low.Rise
end
end

/- Source module: PracRiseRound_M -/
@[expose] public section

/-! ### PracRiseRound -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {m₀ d₀ q : ℤ}
theorem round_le {a b : ℤ} (hb : 0 < (b:ℝ)) :
    (a:ℝ) / b ≤ ((-(-a / b):ℤ):ℝ) := by
  have hh : 0 < b := by exact_mod_cast hb
  have h : ((-a / b:ℤ):ℝ)*b ≤ -(a:ℝ) := by exact_mod_cast Int.ediv_mul_le (-a) hh.ne'
  rw [div_le_iff₀ hb,Int.cast_neg]
  linarith only [h]

theorem round_upper (hd : 0 < d₀) (hx : point q ≤ 12) :
    (m₀:ℝ)/d₀ * exp (point q) ≤ val (roundTop m₀ d₀ q) := by
  have hp : (0:ℝ) < d₀ := by exact_mod_cast hd
  have hn := ratio_pos q
  unfold roundTop val
  rw [le_div_iff₀ (by norm_num)]
  split
  next hm =>
    rw [show ∀ m a b : ℤ, -m*scale*a/b = - (m*scale*a)/b from fun _ _ _ => by rw [neg_mul,neg_mul]]
    apply le_trans _ (round_le (by rw [Int.cast_mul,Int.cast_pow];positivity))
    rw [le_div_iff₀ (by rw [Int.cast_mul,Int.cast_pow];positivity)]
    simp only [scale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    have h : (m₀:ℝ) < 0 := by exact_mod_cast hm
    have he := mul_le_mul_of_nonpos_left (exp_lower q) h.le
    rw [show (m₀:ℝ)/d₀*exp (point q)*1000000000*(d₀*(Q q:ℝ)^4) =
      1000000000*((m₀:ℝ)*(exp (point q)*(Q q:ℝ)^4)) by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring]
    linarith only [he]
  next hm =>
    have hb := num_pos (q:=-q) (by rw [show point (-q) = -point q by simp [point,neg_div]];linarith only [hx])
    rw [show ∀ m a b : ℤ, -m*scale*a/b = - (m*scale*a)/b from fun _ _ _ => by rw [neg_mul,neg_mul]]
    apply le_trans _ (round_le (by rw [Int.cast_mul,Int.cast_pow];positivity))
    rw [le_div_iff₀ (by rw [Int.cast_mul,Int.cast_pow];positivity)]
    simp only [scale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    have h : (0:ℝ) ≤ m₀ := by exact_mod_cast (le_of_not_gt hm)
    have he := mul_le_mul_of_nonneg_left (exp_higher hx) h
    rw [show (m₀:ℝ)/d₀*exp (point q)*1000000000*(d₀*(P (-q):ℝ)^4) =
      1000000000*((m₀:ℝ)*(exp (point q)*(P (-q):ℝ)^4)) by field_simp]
    linarith only [he]

end Wits.Gaussian.Local.Low.Rise
end
end

/-! ### PracRiseRules -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {a₁ a₂ a₃ a₄ a₅ a₆ : ℤ} {U : Band} {W : Attempt}

theorem read_le : read a₁ ≤ read a₂ ↔ a₁ ≤ a₂ := by
  rw [read,read,div_le_div_iff_of_pos_right (by norm_num)]
  exact Int.cast_le

theorem read_lt : read a₁ < read a₂ ↔ a₁ < a₂ := by
  rw [read,read,div_lt_div_iff_of_pos_right (by norm_num)]
  exact Int.cast_lt

theorem read_pos : 0 < read a₁ ↔ 0 < a₁ := by
  rw [read,lt_div_iff₀ (by norm_num),zero_mul]
  exact Int.cast_pos

theorem val_max (a₁ a₂ : ℤ) : val (max a₁ a₂) = max (val a₁) (val a₂) := by
  unfold val
  rw [Int.cast_max,max_div_div_right (by norm_num)]

theorem arg_eq (a₁ a₂ a₃ : ℤ) :
    point (arg a₁ a₂ a₃) = read a₃*read a₁-(read a₃)^2/2 := by
  unfold point read arg
  push_cast;ring

theorem peak_eq (a₁ a₂ a₃ a₄ : ℤ) :
    let x := max (read a₄) (read a₁+read a₃)
    point (peak a₁ a₂ a₃ a₄) = x*read a₁-x^2/2+read a₃*(x-read a₂)-1 := by
  have he : read (max a₄ (a₁+a₃)) = max (read a₄) (read a₁+read a₃) := by
    unfold read
    rw [Int.cast_max,Int.cast_add,← max_div_div_right (by norm_num),add_div]
  dsimp only
  rw [← he]
  unfold point peak liftArg arg den read
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat];ring

theorem point_sub (a₁ a₂ : ℤ) : point (a₁-a₂) = point a₁-point a₂ := by
  simp [point,sub_div]

theorem exp_offset (U : Band) (a₁ : ℤ) :
    exp (-point (offset U a₁)) = kernel (read U.base) (read a₁) := by
  unfold point read kernel offset
  congr 1
  push_cast;ring

theorem offset_pos (h : 0 < U.base) (hx : 0 ≤ a₁) : 0 ≤ point (offset U a₁) := by
  unfold point offset;positivity

theorem kernel_bound {a₁ : ℤ} (h : 0 < U.base) (hx : 0 ≤ a₁) (hs : read a₁ ≤ s) :
    kernel (read U.base) s ≤ exp (-point (offset U a₁)) := by
  rw [exp_offset]
  exact kernel_drop (read_pos.mpr h).le (by unfold read;positivity) hs

theorem roof_pos (U : Band) (a₁ : ℤ) : 0 < read (roof U a₁) :=
  read_pos.mpr (lt_of_lt_of_le (by decide : (0:ℤ)<600) (le_max_left ..))

theorem roof_ge (h : 0 < U.k) (a₁ : ℤ) :
    max 0.06 (read a₁ / read U.k) ≤ read (roof U a₁) := by
  refine max_le (le_trans (by norm_num [read] : (0.06:ℝ) ≤ read 600)
    (read_le.mpr (le_max_left ..))) ?_
  apply le_trans _ (read_le.mpr (le_max_right ..))
  have ho := Int.lt_ediv_add_one_mul_self (10000*a₁) h
  have he : (10000:ℝ)*a₁ < (((10000*a₁)/U.k:ℤ)+1:ℤ)* (U.k:ℝ) := by exact_mod_cast ho
  rw [div_le_iff₀ (read_pos.mpr h)]
  unfold read
  push_cast at he ⊢
  linarith only [he]

end Wits.Gaussian.Local.Low.Rise
end
end
end

/- Source module: PracDrift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low

def C (z : ℝ) := (z^2-1)/2
def core (f : ℝ → ℝ) (z : ℝ) := 2*f z-z/2*(f z)^2-f z*deriv f z
def coreRate (f : ℝ → ℝ) (z : ℝ) :=
  2*deriv f z-((f z)^2/2+z*f z*deriv f z)-
    ((deriv f z)^2+f z*deriv (deriv f) z)
def tail (h f : ℝ → ℝ) (z : ℝ) := C z*(h z-f z)
def tailRate (h f : ℝ → ℝ) (z : ℝ) :=
  z*(h z-f z)+C z*(deriv h z-deriv f z)

theorem C_deriv (z : ℝ) : HasDerivAt C z z := by
  convert (((hasDerivAt_id' z).pow 2).sub_const 1).div_const 2 using 1
  · rfl
  ring

theorem C_nice : Nice C := (nice_id.sq.sub (nice_const _)).half

theorem core_deriv (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) (z : ℝ) :
    HasDerivAt (core f) (coreRate f z) z := by
  have hd := (hf z).hasDerivAt
  convert ((hd.const_mul 2).sub (((hasDerivAt_id' z).div_const 2).mul
    (hd.pow 2))).sub (hd.mul (hf' z).hasDerivAt) using 1
  · rfl
  unfold coreRate
  simp only [Pi.pow_apply]
  ring

theorem tail_deriv (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (z : ℝ) :
    HasDerivAt (tail h f) (tailRate h f z) z := by
  convert (C_deriv z).mul ((hh z).hasDerivAt.sub (hf z).hasDerivAt) using 1
  · rfl
  · rfl

theorem Band.core_zero (hs : Band ν w b) :
    Avg (fluxD (core (post ν)) (coreRate (post ν))) 0 := by
  have h1 : Nice (post ν) := (nice_const (2*w)).le (post_cont ν).measurable hs.abs_mean
  have h2 : Nice (deriv (post ν)) := by
    apply (nice_const (w^2)).le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (hs.var_bounds _).1]
    exact (hs.var_bounds _).2.2
  have h3 : Nice (deriv (deriv (post ν))) := by
    apply ((nice_const (2*w)).mul h2).le (measurable_deriv _)
    exact hs.third_bounds
  have hh : Nice (core (post ν)) :=
    (((nice_const 2).mul h1).sub (nice_id.half.mul h1.sq)).sub (h1.mul h2)
  have hr : Nice (coreRate (post ν)) :=
    (((nice_const 2).mul h2).sub (h1.sq.half.add ((nice_id.mul h1).mul h2))).sub
      (h2.sq.add (h1.mul h3))
  exact avg_flux hh hr (core_deriv (fun z => (posterior_variance ν z).differentiableAt)
    (fun z => (hs.post_second z).differentiableAt))

theorem Band.core_lower (hs : Band ν w b) (z : ℝ) :
    1-2*w^2+fluxD (core (post ν)) (coreRate (post ν)) z ≤ bend z (post ν z) := by
  unfold fluxD core coreRate bend
  linarith only [hs.inner z]

variable {p q : Side}
theorem Population.tail_zero (h : Population μ ν σ τ a m n w b p q) :
    Avg (edgeD (tail (post μ) (post ν)) (tailRate (post μ) (post ν))) 0 := by
  have h1 : Nice (post ν) := (nice_const (2*w)).le (post_cont ν).measurable h.inside.abs_mean
  have h2 : Nice (deriv (post ν)) := by
    apply (nice_const (w^2)).le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (h.inside.var_bounds _).1]
    exact (h.inside.var_bounds _).2.2
  have h3 : Nice (post μ) := (((nice_const 2).mul nice_id.abs).add (nice_const 4)).le
    (post_cont μ).measurable (fun z => (h.growth z).1)
  have h4 : Nice (deriv (post μ)) := by
    apply (nice_id.abs.add (nice_const 4)).sq.le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (h.growth _).2.1]
    exact (h.growth _).2.2
  exact avg_edge (C_nice.mul (h3.sub h1))
    ((nice_id.mul (h3.sub h1)).add (C_nice.mul (h4.sub h2)))
    (tail_deriv (fun z => (posterior_variance ν z).differentiableAt)
      (fun z => (posterior_variance μ z).differentiableAt))
    (by norm_num [tail,C]) (by norm_num [tail,C])

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracEnvelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

variable {p q : Side} {P Q : ℝ}

def fee (w z t : ℝ) := (2*z+2*|C z| *(2*w))*t+|C z| *t^2
def facing (s : Side) (w z : ℝ) :=
  max (z-C z*(s.dist-s.back-w^2/(s.dist-2*w)-z)) 0 * L s w z
def sideLoss (p q : Side) (w z : ℝ) :=
  if z < 1 then fee w z (L p w z)+fee w z (N q w z) else facing p w z
def ell (s : Side) (w z : ℝ) := sideLoss s s w z
def debit (p q : Side) (w z : ℝ) :=
  if 0 ≤ z then sideLoss p q w |z| else sideLoss q p w |z|

theorem fee_mono (hw : 0 ≤ w) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : x ≤ y) :
    fee w z x ≤ fee w z y :=
  add_le_add (mul_le_mul_of_nonneg_left hy (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 2) (abs_nonneg _))

theorem fee_sum (hp : 0 ≤ P) (hq : 0 ≤ Q) (he : d=P-Q)
    (hz : 0 ≤ z) (ht : |t| ≤ 2*w) :
    0 ≤ C z*(d^2+2*t*d)-2*z*d+(fee w z P+fee w z Q) := by
  have hw : 0 ≤ w := by linarith [abs_nonneg t]
  have hd : |d| ≤ P+Q := abs_le.mpr ⟨by linarith,by linarith⟩
  have hs : d^2 ≤ P^2+Q^2 := by rw [he]; nlinarith
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul ht hd (abs_nonneg _) (by positivity)) (abs_nonneg (C z))
  have hu := neg_le_abs (C z*(t*d))
  simp only [abs_mul] at hu
  unfold fee
  linarith only [hh,hu,mul_le_mul_of_nonneg_left (hd.trans' (le_abs_self _)) hz,
    mul_le_mul_of_nonneg_right (neg_le_abs (C z)) (sq_nonneg d),
    mul_le_mul_of_nonneg_left hs (abs_nonneg (C z))]

theorem Side.cost (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    w^2/(s.dist-2*w) ≤ 1 := by
  rw [div_le_iff₀ (by linarith [s.far] : 0 < s.dist-2*w)]
  nlinarith [s.far]

theorem facing_sum (hw : 0 < w) (hc : w ≤ 0.52) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : d=P-Q) (hz : 1 ≤ z) (ht : |t| ≤ 2*w) (hb : -p.back ≤ t)
    (hl : P ≤ L p w z)
    (hv : extCoeff p w t*P+extCoeff q w (-t)*Q ≤ d^2+r) :
    0 ≤ C z*(d^2+2*t*d)-2*z*d+(z*d+C z*r-z*C z*d)+facing p w z := by
  have hC : 0 ≤ C z := by unfold C; nlinarith
  have hQ : 0 ≤ (C z*(q.dist-t-w^2/(q.dist-2*w)+z)+z)*Q := by
    have hc' : 0 ≤ q.dist-t-w^2/(q.dist-2*w)+z := by
      linarith only [q.far,hz,hc,q.cost hw hc,(le_abs_self t).trans ht]
    have h0 : 0 ≤ z := by linarith
    positivity
  have hP := mul_le_mul (le_max_left (z-C z*(p.dist-p.back-w^2/(p.dist-2*w)-z)) 0)
    hl hp (le_max_right _ _)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) hp
  have hv' := mul_le_mul_of_nonneg_left hv hC
  unfold extCoeff at hv'
  unfold facing
  subst d
  linarith only [hh,hQ,hP,hv']

theorem oriented (hw : 0 < w) (hc : w ≤ 0.52) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : d=P-Q) (hz : 0 ≤ z) (ht : |t| ≤ 2*w) (hb : -p.back ≤ t)
    (hl : P ≤ L p w z ∧ Q ≤ N q w z)
    (hv : extCoeff p w t*P+extCoeff q w (-t)*Q ≤ d^2+r) :
    0 ≤ C z*(d^2+2*t*d)-2*z*d+
      (if z<1 then 0 else z*d+C z*r-z*C z*d)+sideLoss p q w z := by
  unfold sideLoss
  split
  · linarith only [fee_sum hp hq he hz ht,fee_mono hw.le hz hp hl.1,fee_mono hw.le hz hq hl.2]
  exact facing_sum hw hc hp hq he (by linarith) ht hb hl.1 hv

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracCharges -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low

theorem Nice.cases {s : ℝ → Prop} [DecidablePred s] (hs : MeasurableSet {x | s x})
    (hf : Nice f) (hh : Nice h) : Nice (fun z => if s z then f z else h z) := by
  apply (hf.abs.add hh.abs).le (Measurable.ite hs hf.1 hh.1)
  intro z
  split
  · exact le_add_of_nonneg_right (abs_nonneg _)
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem Nice.positive (hf : Nice f) : Nice (fun z => max (f z) 0) := by
  apply hf.abs.le (hf.1.max measurable_const)
  intro z
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem forward_nice (s : Side) (hw : 0 < w) : Nice (fun z => L s w |z|) := by
  have h0 : 0 < s.dist := by linarith [s.far]
  have h1 := s.mass
  apply (((nice_const 2).mul nice_id.abs).add (nice_const 6)).le
  · unfold L;fun_prop
  intro z
  unfold L
  rw [abs_of_nonneg (by positivity)]
  exact min_le_left _ _

theorem backward_nice (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    Nice (fun z => N s w |z|) := by
  have h0 : 0 < s.dist := by linarith [s.far]
  have h1 := s.mass
  apply (nice_const ((s.dist+2*w)*s.ratio)).le
  · unfold N;fun_prop
  intro z
  unfold N
  rw [abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ |z|+2*w)
    (by linarith [s.far] : |z|+2*w ≤ s.dist+|z|) 2
  linarith

theorem abs_C_nice : Nice (fun z => C |z|) :=
  (nice_id.abs.sq.sub (nice_const _)).half

theorem fee_nice (w : ℝ) (hf : Nice f) : Nice (fun z => fee w |z| (f z)) := by
  exact ((((nice_const 2).mul nice_id.abs).add (((nice_const 2).mul
    abs_C_nice.abs).mul (nice_const (2*w)))).mul hf).add (abs_C_nice.abs.mul hf.sq)

theorem charge_nice (p q : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    Nice (fun z => sideLoss p q w |z|) := by
  have hl := forward_nice p hw
  have hn := backward_nice q hw hc
  have hd := nice_const (p.dist-p.back-w^2/(p.dist-2*w))
  exact Nice.cases (s := fun z => |z| < 1)
    (measurableSet_lt measurable_id.abs measurable_const)
    ((fee_nice w hl).add (fee_nice w hn))
    ((nice_id.abs.sub (abs_C_nice.mul (hd.sub nice_id.abs))).positive.mul hl)

theorem debit_nice (p q : Side) (hw : 0 < w) (hc : w ≤ 0.52) : Nice (debit p q w) :=
  Nice.cases (s := fun z => 0 ≤ z) measurableSet_Ici (charge_nice p q hw hc) (charge_nice q p hw hc)

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracPairCharge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low

theorem debit_pair (p q : Side) (w : ℝ) (hz : 0 < z) :
    debit p q w (-z)+debit p q w z = ell p w z+ell q w z := by
  rw [debit,debit,if_neg (by linarith : ¬ 0 ≤ -z),if_pos hz.le,abs_neg,abs_of_pos hz]
  unfold ell sideLoss
  split <;> ring

theorem ell_int (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    IntegrableOn (ell s w) (Ioi 0) noise := by
  apply (charge_nice s s hw hc).int.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [abs_of_pos (mem_Ioi.mp hz)]
  rfl

def budget (s : Side) (w : ℝ) := ∫ z in Ioi 0, ell s w z ∂noise

theorem avg_debit (p q : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    Avg (debit p q w) (budget p w+budget q w) := by
  have hd := debit_nice p q hw hc
  obtain ⟨hi,he⟩ := reflection hd.1 hd.int
  refine ⟨hd.int,?_⟩
  rw [he,← integral_add hi.integrableOn hd.int.integrableOn,budget,budget,
      ← integral_add (ell_int p hw hc) (ell_int q hw hc)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hz => debit_pair p q w (mem_Ioi.mp hz))

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracPocketValues -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

def mm (a : ℤ) := (a:ℝ)/1000
def micro (a : ℤ) := (a:ℝ)/1000000
def unit (a : ℤ) := (a:ℝ)/(2*10^24)
def mass (a : ℤ) := (a:ℝ)/(2*10^33)
def result (a : ℤ) := (a:ℝ)/(2*10^35)

structure Fits (f : Spec) (s : Side) (w : ℝ) : Prop where
  width : mm f.rad = w
  gap : mm f.gap = s.dist
  ratio : mm f.mult = s.ratio
  back : mm f.back = s.back

theorem near_id (f : Spec) (j : ℤ) :
    Rise.point (nearArg f j) = ((mm j+2*mm f.rad)^2-(max (mm f.gap-mm j) 0)^2)/2 := by
  unfold nearArg Rise.point mm
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_max,Int.cast_zero,Int.cast_ofNat,Int.cast_pow]
  rw [← sub_div,show max (((f.gap:ℝ)-j)/1000) 0 = max ((f.gap:ℝ)-j) 0/1000 by
    rw [← max_div_div_right (by norm_num : (0:ℝ) ≤ 1000),zero_div]]
  ring

theorem away_id (f : Spec) (i j : ℤ) :
    Rise.point (awayArg f i j) = ((mm j+2*mm f.rad)^2-(mm f.gap+mm i)^2)/2 := by
  unfold awayArg Rise.point mm;push_cast;ring

theorem L_factor (f : Spec) (j : ℤ) :
    (((max f.gap (j+1000)+2*f.rad)*f.mult:ℤ):ℝ)/((1000000:ℤ):ℝ) =
      (max (mm f.gap) (mm j+1)+2*mm f.rad)*mm f.mult := by
  unfold mm
  simp only [Int.cast_mul,Int.cast_add,Int.cast_max,Int.cast_ofNat]
  rw [show (j:ℝ)/1000+1=((j:ℝ)+1000)/1000 by ring,
    max_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
  ring

theorem N_factor (f : Spec) :
    (((f.gap+2*f.rad)*f.mult:ℤ):ℝ)/((1000000:ℤ):ℝ) =
      (mm f.gap+2*mm f.rad)*mm f.mult := by
  unfold mm;push_cast;ring

theorem lower_id (hf : Fits f s w) (hw : w ≤ 0.52) (j : ℤ) :
    micro (lowerArg f j) ≤ s.dist-s.back-w^2/(s.dist-2*w)-mm j := by
  have hs : 0 < ((f.gap-2*f.rad:ℤ):ℝ) := by
    have h1 := hf.width
    have h2 := hf.gap
    unfold mm at h1 h2
    push_cast
    linarith only [h1,h2,hw,s.far]
  have he := quotient_above (N:=1000*f.rad^2) hs
  unfold lowerArg micro
  rw [← hf.width,← hf.gap,← hf.back]
  unfold mm
  rw [Int.cast_sub,Int.cast_mul,Int.cast_sub,Int.cast_sub,Int.cast_ofNat]
  have hh : ((f.rad:ℝ)/1000)^2/((f.gap:ℝ)/1000-2*((f.rad:ℝ)/1000)) =
      (((1000*f.rad^2:ℤ):ℝ)/((f.gap-2*f.rad:ℤ):ℝ))/1000000 := by
    have hp : (f.gap:ℝ)-2*f.rad ≠ 0 := by push_cast at hs;linarith only [hs]
    push_cast
    rw [show (f.gap:ℝ)/1000-2*((f.rad:ℝ)/1000)=((f.gap:ℝ)-2*f.rad)/1000 by ring]
    field_simp;ring
  rw [hh]
  linarith only [he]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketDebit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

def innerBound (w a b x y : ℝ) :=
  (2*b+2*(-C a)*(2*w))*(x+y)+(-C a)*(x^2+y^2)
def outerBound (a b d x : ℝ) :=
  max (b-min (C a*d) (C b*d)) 0 * x

theorem fee_scale (f : Spec) (i j l n : ℤ) :
    unit (feeInt f i j l n) =
      innerBound (mm f.rad) (mm i) (mm j) (val l) (val n) := by
  unfold unit feeInt innerBound C mm val
  push_cast;ring

theorem face_scale (f : Spec) (i j l : ℤ) :
    unit (faceInt f i j l) =
      outerBound (mm i) (mm j) (micro (lowerArg f j)) (val l) := by
  let s := lowerArg f j
  have h1 (u : ℤ) : C (mm u)*micro s =
      (((u^2-1000000)*s:ℤ):ℝ)/2000000000000 := by
    unfold C mm micro;push_cast;ring
  change unit (max (2*j*1000000000-min ((i^2-1000000)*s) ((j^2-1000000)*s)) 0*l*1000) =
    outerBound (mm i) (mm j) (micro s) (val l)
  rw [outerBound,h1,h1,min_div_div_right (by norm_num : (0:ℝ) ≤ 2000000000000),
    show mm j = ((2*j*1000000000:ℤ):ℝ)/2000000000000 by unfold mm;push_cast;ring,
    ← sub_div,← Int.cast_min,← Int.cast_sub]
  generalize (2*j*1000000000-min ((i^2-1000000)*s) ((j^2-1000000)*s)) = e
  have he : max ((e:ℝ)/2000000000000) 0 = ((max e 0:ℤ):ℝ)/2000000000000 := by
    rw [Int.cast_max,Int.cast_zero,← max_div_div_right (by norm_num),zero_div]
  rw [he]
  unfold val unit;push_cast;ring

theorem C_le (ha : 0 ≤ a) (hb : a ≤ b) : C a ≤ C b := by
  unfold C;linarith only [pow_le_pow_left₀ ha hb 2]

theorem inner_fee (hw : 0 ≤ w) (ha : 0 ≤ a) (hz : a ≤ z) (hz' : z ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ X) (hY : y ≤ Y) :
    fee w z x + fee w z y ≤ innerBound w a b X Y := by
  have hz0 := ha.trans hz
  have hx0 := hx.trans hX
  have hy0 := hy.trans hY
  have h1 : |C z| ≤ -C a := by
    have hl : C z ≤ 0 := (C_le hz0 (hz'.trans hb)).trans (by norm_num [C])
    rw [abs_of_nonpos hl]
    exact neg_le_neg (C_le ha hz)
  have h2 : 2*z+2*|C z| *(2*w) ≤ 2*b+2*(-C a)*(2*w) := by
    exact add_le_add (mul_le_mul_of_nonneg_left hz' (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity))
  apply le_trans (add_le_add (fee_mono hw hz0 hx hX) (fee_mono hw hz0 hy hY))
  unfold fee innerBound
  linarith only [mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg X) (sq_nonneg Y)),
    mul_le_mul_of_nonneg_right h2 (add_nonneg hx0 hy0)]

theorem outer_fee (ha : 1 ≤ a) (hz : a ≤ z) (hz' : z ≤ b) (hd : d ≤ D)
    (hx : 0 ≤ x) (hy : x ≤ X) :
    max (z-C z*D) 0*x ≤ outerBound a b d X := by
  have h0 : 0 ≤ C z := le_trans (by norm_num [C] : 0 ≤ C 1) (C_le zero_le_one (ha.trans hz))
  apply mul_le_mul _ hy hx (le_max_right _ _)
  have hm : min (C a*d) (C b*d) ≤ C z*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hd h0)
    rcases le_total 0 d with h|h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right (C_le (zero_le_one.trans ha) hz) h)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_right
      (C_le (zero_le_one.trans (ha.trans hz)) hz') h)
  exact max_le_max (sub_le_sub hz' hm) le_rfl

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketBracket -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open TableBound hiding val point
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

theorem L_nonnegative (s : Side) (hw : 0 ≤ w) (hz : 0 ≤ z) : 0 ≤ L s w z := by
  have h := s.mass
  have hh : 0 < s.dist := by linarith only [s.far]
  unfold L;positivity

theorem N_nonnegative (s : Side) (hw : 0 ≤ w) (z : ℝ) : 0 ≤ N s w z := by
  have h := s.mass
  have hh : 0 < s.dist := by linarith only [s.far]
  unfold N;positivity

theorem top_L (hf : Fits f s w) (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hz' : z ≤ mm q) :
    L s w z ≤ val (ceilingL f q) := by
  have hc : L s w z ≤ val ((2*q+6000)*1000000) := by
    apply (min_le_left _ _).trans
    unfold val;push_cast
    unfold mm at hz'
    linarith only [hz']
  unfold ceilingL;dsimp only
  split
  · exact hc
  next h =>
    have h1 := round_upper (m₀:=(max f.gap (q+1000)+2*f.rad)*f.mult) (d₀:=1000000)
      (q:=nearArg f q) (by norm_num) (by
        have ha : (nearArg f q:ℝ) ≤ 60000000000 := by exact_mod_cast le_of_not_gt h
        unfold Rise.point;linarith only [ha])
    rw [L_factor,near_id,hf.width,hf.gap,hf.ratio] at h1
    have hp : 0 < s.dist := by linarith only [s.far]
    have hm := s.mass
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ z+2*w) (add_le_add hz' (le_refl (2*w))) 2
    have h3 := pow_le_pow_left₀ (le_max_right (s.dist-mm q) 0)
      (max_le_max (sub_le_sub_left hz' _) le_rfl) 2
    unfold val
    rw [Int.cast_min,← min_div_div_right (by norm_num)]
    refine le_min hc (le_trans (min_le_right _ _) (le_trans ?_ h1))
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith only [h2,h3])) (Real.exp_pos _).le ?_
    · apply mul_le_mul_of_nonneg_right _ hm
      exact add_le_add (max_le_max le_rfl (add_le_add hz' le_rfl)) le_rfl
    positivity

theorem top_N (hf : Fits f s w) (hw : 0 ≤ w) (hc : w ≤ 0.52)
    (hh : 0 ≤ mm h) (hz : mm h ≤ z) (hz' : z ≤ mm q) (hq : mm q ≤ 1) :
    N s w z ≤ val (ceilingN f h q) := by
  have hp : 0 < s.dist := by linarith only [s.far]
  have hm := s.mass
  have hz0 := hh.trans hz
  have h1 : Rise.point (awayArg f h q) ≤ 12 := by
    rw [away_id,hf.width,hf.gap]
    have hh' := hz0.trans hz'
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ mm q+2*w)
      (by linarith only [hq,hc] : mm q+2*w ≤ 3) 2
    linarith only [he,sq_nonneg (s.dist+mm h)]
  have hb := round_upper (m₀:=(f.gap+2*f.rad)*f.mult) (d₀:=1000000) (by norm_num) h1
  rw [N_factor,away_id,hf.width,hf.gap,hf.ratio] at hb
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ z+2*w) (add_le_add hz' (le_refl (2*w))) 2
  have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ s.dist+mm h) (add_le_add le_rfl hz) 2
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [h2,h3] : ((z+2*w)^2-(s.dist+z)^2)/2 ≤ ((mm q+2*w)^2-(s.dist+mm h)^2)/2))
    (by positivity : 0 ≤ (s.dist+2*w)*s.ratio)) hb

theorem top_bell (hh : 0 ≤ mm h) (hz : mm h ≤ z) :
    bell z ≤ val (roundTop 39895 100000 (-2500*h^2)) := by
  have hh' : Rise.point (-2500*h^2) = -(mm h^2/2) := by unfold mm Rise.point;push_cast;ring
  have he := round_upper (m₀:=39895) (d₀:=100000) (q:=-2500*h^2)
    (by norm_num) (by rw [hh'];linarith only [sq_nonneg (mm h)])
  rw [hh',Int.cast_ofNat,Int.cast_ofNat] at he
  rw [bell_eq,Quad.shape]
  exact le_trans (mul_le_mul (show unitFactor ≤ 39895/100000 by linarith only [factor_both.2])
    (Real.exp_le_exp.mpr (show -(z^2/2) ≤ -(mm h^2/2) by linarith only [pow_le_pow_left₀ hh hz 2])) (Real.exp_pos _).le
    (by norm_num)) he

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open TableBound hiding val point
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

theorem ell_nn (s : Side) (hw : 0 ≤ w) (hz : 0 ≤ z) : 0 ≤ ell s w z := by
  have h1 := L_nonnegative s hw hz
  have h2 := N_nonnegative s hw z
  unfold ell sideLoss
  split
  · unfold fee;positivity
  exact mul_nonneg (le_max_right _ _) h1

theorem loss_cover (hf : Fits f s w) (hw : 0 ≤ w) (hc : w ≤ 0.52)
    (hh : 0 ≤ mm h) (hz : mm h ≤ z) (hz' : z < mm q)
    (hstep : h < 1000 → mm q ≤ 1) :
    ell s w z ≤ unit (lossInt f h q) := by
  have hz0 := hh.trans hz
  have hl := top_L hf hw hz0 hz'.le
  have hl' := L_nonnegative s hw hz0
  unfold lossInt ell sideLoss
  by_cases h' : h < 1000
  · have h1 := hstep h'
    rw [if_pos h',if_pos (hz'.trans_le h1),fee_scale,hf.width]
    exact inner_fee hw hh hz hz'.le h1 hl' (N_nonnegative s hw _) hl
      (top_N hf hw hc hh hz hz'.le h1)
  have h0 : 1 ≤ mm h := by
    have he : (1000:ℝ) ≤ h := by exact_mod_cast le_of_not_gt h'
    unfold mm;linarith only [he]
  rw [if_neg h',if_neg (not_lt.mpr (h0.trans hz)),face_scale]
  exact outer_fee h0 hz hz'.le
    ((lower_id hf hc q).trans (sub_le_sub_left hz'.le _)) hl' hl

def atGrid (i : ℕ) := mm (10*(i:ℤ))

theorem grid_next (i : ℕ) : atGrid (i+1)=atGrid i+0.01 := by
  unfold atGrid mm;push_cast;ring

theorem cell_cover (hf : Fits f s w) (hw : 0 ≤ w) (hc : w ≤ 0.52)
    (hz : z ∈ Ioo (atGrid i) (atGrid (i+1))) :
    ell s w z * bell z ≤ mass (chargeCell f i) := by
  have hh : 0 ≤ mm (10*(i:ℤ)) := by unfold mm;positivity
  have hz' : z < mm (10*(i:ℤ)+10) := by
    have he := hz.2
    simp only [atGrid,Int.natCast_add,Int.natCast_one,mul_add,mul_one] at he
    exact he
  have h0 := loss_cover hf hw hc hh hz.1.le hz' (fun h => by
    have h' : (10:ℝ)*i+10 ≤ 1000 := by exact_mod_cast (show 10*(i:ℤ)+10 ≤ 1000 by omega)
    unfold mm;push_cast;linarith only [h'])
  have h1 := top_bell hh hz.1.le
  refine (mul_le_mul h0 h1 (gaussianPDFReal_nonneg ..)
    ((ell_nn s hw (hh.trans hz.1.le)).trans h0)).trans (le_of_eq ?_)
  unfold mass chargeCell unit val
  rw [Int.cast_mul]
  ring

theorem cell_estimate (hf : Fits f s w) (hw : 0 < w) (hc : w ≤ 0.52) (i : ℕ) :
    (∫ z in Ioo (atGrid i) (atGrid (i+1)), ell s w z * bell z) ≤ result (chargeCell f i) := by
  have hi : IntegrableOn (fun z => ell s w z * bell z) (Ioi (0:ℝ)) := by
    have he := (ell_int s hw hc).integrable_indicator measurableSet_Ioi
    have hh := (Resolution.unit_pdf _).1.mp he
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hh.congr ?_
    filter_upwards with z
    by_cases hz : 0 < z <;> simp [hz]
  have hd : atGrid i ≤ atGrid (i+1) := by rw [grid_next];linarith
  have hz : 0 ≤ atGrid i := by unfold atGrid mm;positivity
  have hl : IntegrableOn (fun _ : ℝ => mass (chargeCell f i)) (Ioo (atGrid i) (atGrid (i+1))) :=
    (continuous_const.integrableOn_Icc (μ:=volume)).mono_set Ioo_subset_Icc_self
  refine le_trans (setIntegral_mono_on (hi.mono_set
    (show Ioo (atGrid i) (atGrid (i+1)) ⊆ Ioi (0:ℝ) from
      fun z h => mem_Ioi.mpr (lt_of_le_of_lt hz h.1))) hl measurableSet_Ioo
    (fun _ h => cell_cover hf hw.le hc h)) (le_of_eq ?_)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_const,smul_eq_mul,grid_next]
  unfold mass result;ring

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketTail -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open TableBound hiding val point
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

theorem tail_shape (hw : 0 ≤ w) (hc : w ≤ 0.52)
    (hb : s.back ≤ 2*w) (hz : 8 ≤ z) :
    ell s w z ≤ 3*z^4 := by
  have hz0 : 0 ≤ z := by linarith only [hz]
  have hp : 0 < s.dist-2*w := by linarith only [s.far,hc]
  have h1 : 0 ≤ s.dist-s.back-w^2/(s.dist-2*w) := by
    rw [sub_nonneg,div_le_iff₀ hp]
    have h2 : w ≤ s.dist-2*w := by linarith only [hc,s.far]
    rw [sq]
    exact mul_le_mul (by linarith only [hb,h2]) h2 hw (by linarith only [hb,hp])
  have hh : 0 ≤ C z := le_trans (by norm_num [C] : 0 ≤ C 1)
    (C_le zero_le_one (by linarith only [hz]))
  have h2 : z-C z*(s.dist-s.back-w^2/(s.dist-2*w)-z) ≤ z^3 := by
    have ha := mul_nonneg hh h1
    unfold C at ha ⊢
    linarith only [ha,mul_nonneg hz0 (sub_nonneg.mpr
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hz 2)),hz]
  rw [ell,sideLoss,if_neg (by linarith only [hz] : ¬z < 1),facing]
  refine le_trans (mul_le_mul (max_le h2 (by positivity))
    (show L s w z ≤ 3*z from (min_le_left _ _).trans (by linarith only [hz]))
    (L_nonnegative s hw hz0) (by positivity)) (le_of_eq ?_)
  ring

theorem tail_const : 3*8^4*(0.4:ℝ) ≤ 0.000001*exp 32 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 32
  rw [← Real.exp_nat_mul] at h
  norm_num at h;linarith only [h]

theorem tail_gauss (hz : 8 ≤ z) :
    3*z^4*bell z ≤ 0.000001*exp (8-z) := by
  have h0 : 0 ≤ z := by linarith only [hz]
  have hx : z^4 ≤ 8^4*exp (4*(z-8)) := by
    have h : z ≤ 8*exp (z-8) := by linarith only [hz,Real.add_one_le_exp (z-8)]
    have hp := pow_le_pow_left₀ h0 h 4
    rw [mul_pow,← Real.exp_nat_mul] at hp
    norm_num at hp ⊢;exact hp
  have he : bell z ≤ 0.4*exp (-(z^2/2)) := by
    rw [bell_eq,Quad.shape]
    exact mul_le_mul_of_nonneg_right (by linarith only [factor_both.2]) (Real.exp_pos _).le
  calc
    3*z^4*bell z ≤ 3*(8^4*exp (4*(z-8)))*(0.4*exp (-(z^2/2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) he (gaussianPDFReal_nonneg ..) (by positivity)
    _ = 3*8^4*0.4*exp (4*(z-8))*exp (-(z^2/2)) := by ring
    _ ≤ 0.000001*exp 32*exp (4*(z-8))*exp (-(z^2/2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tail_const (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ ≤ 0.000001*exp (8-z) := by
      rw [mul_assoc 0.000001,← Real.exp_add,mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith only [hz,sq_nonneg (z-8)])) (by norm_num)

def expense (s : Side) (w z : ℝ) := (Ioi (0:ℝ)).indicator (ell s w) z * bell z

theorem expense_int (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) : Integrable (expense s w) :=
  (Resolution.unit_pdf _).1.mp ((ell_int s hw hc).integrable_indicator measurableSet_Ioi)

theorem tail_integral (hw : 0 < w) (hc : w ≤ 0.52) (hb : s.back ≤ 2*w) :
    (∫ z in Ioi (8:ℝ), expense s w z) ≤ 0.000001 := by
  have he : (∫ z in Ioi (8:ℝ), expense s w z) ≤ ∫ z in Ioi (8:ℝ), 0.000001*exp 8*exp (-z) := by
    apply setIntegral_mono_on (expense_int s hw hc).integrableOn
      ((integrableOn_exp_neg_Ioi _).const_mul _) measurableSet_Ioi
    intro z hz
    have h0 := (mem_Ioi.mp hz).le
    rw [expense,indicator_of_mem (show z ∈ Ioi (0:ℝ) by
      rw [mem_Ioi];linarith only [h0]),mul_assoc 0.000001,← Real.exp_add,← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_right (tail_shape hw.le hc hb h0)
      (show 0 ≤ bell z from gaussianPDFReal_nonneg ..)).trans (tail_gauss h0)
  rw [integral_const_mul,integral_exp_neg_Ioi,mul_assoc,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,mul_one] at he
  exact he

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketProof -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

theorem register (hf : Fits f s w) (hw : 0 < w) (hc : w ≤ 0.52) (i : ℕ) :
    (∫ z in (0:ℝ)..atGrid i, expense s w z) ≤ result (tile (chargeCell f) 0 i) := by
  have hi := expense_int s hw hc
  induction i with
  | zero => simp [atGrid,mm,result,tile]
  | succ i ih =>
    have hs : tile (chargeCell f) 0 (i+1) =
        tile (chargeCell f) 0 i + chargeCell f i := by simp [tile,List.range_succ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=atGrid i)) hi.intervalIntegrable,hs,
      show ∀ x y, result (x+y) = result x+result y by
        intro x y;unfold result;rw [Int.cast_add,add_div]]
    apply add_le_add ih
    rw [intervalIntegral.integral_of_le (by rw [grid_next];linarith),integral_Ioc_eq_integral_Ioo]
    refine le_trans (le_of_eq ?_) (cell_estimate hf hw hc i)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have hp : 0 ≤ atGrid i := by unfold atGrid mm;positivity
    rw [expense,indicator_of_mem (show z ∈ Ioi (0:ℝ) from lt_of_le_of_lt hp hz.1)]

theorem budget_split (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    budget s w = (∫ z in (0:ℝ)..8, expense s w z)+(∫ z in Ioi (8:ℝ), expense s w z) := by
  have he : budget s w = ∫ z, expense s w z := by
    rw [budget,← integral_indicator measurableSet_Ioi,(Resolution.unit_pdf _).2]
    rfl
  have hi := expense_int s hw hc
  rw [he,← integral_add_compl (measurableSet_Iic (a:=(8:ℝ))) hi,compl_Iic]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num)]
  have he' : Iic (8:ℝ) = Iic 0 ∪ Ioc 0 8 := by
    ext t
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · intro h;rcases le_or_gt t 0 with h0|h0
      · exact Or.inl h0
      exact Or.inr ⟨h0,h⟩
    rintro (h|h)
    · linarith only [h]
    exact h.2
  have hd : Disjoint (Iic (0:ℝ)) (Ioc 0 8) :=
    disjoint_left.mpr (fun _ hx hy => not_lt_of_ge (mem_Iic.mp hx) hy.1)
  have hz : (∫ z in Iic (0:ℝ), expense s w z) = 0 := by
    suffices (∫ z in Iic (0:ℝ), expense s w z) = ∫ _z in Iic (0:ℝ), (0:ℝ) by simpa using this
    apply setIntegral_congr_fun measurableSet_Iic
    intro z h
    rw [expense,indicator_of_notMem (show z ∉ Ioi (0:ℝ) from not_lt_of_ge (mem_Iic.mp h)),zero_mul]
  rw [he',setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn,hz,zero_add]

theorem certified (hf : Fits f s w) (hw : 0 < w) (hc : w ≤ 0.52)
    (hb : s.back ≤ 2*w) (hr : receipt f q = true) : budget s w ≤ micro q := by
  have hh := register hf hw hc 800
  rw [show atGrid 800=8 by norm_num [atGrid,mm]] at hh
  rw [budget_split s hw hc]
  apply le_trans (add_le_add hh (tail_integral hw hc hb))
  simp only [receipt,decide_eq_true_eq] at hr
  have he := (Int.cast_le (R:=ℝ)).mpr hr
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat] at he
  unfold result micro;linarith only [he]

end Wits.Gaussian.Local.Scatter.Narrow
end
end
