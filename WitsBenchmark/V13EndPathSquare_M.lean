/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Wits.Benchmark
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Moments
public import Wits.Smoothing
public import Wits.Uniform
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.PracVol
public import WitsBenchmark.V14PhaseEllipseTail


/- Source module: V13EndPathLaw -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

structure Data (μ : Measure Ω) (U V : Ω → ℝ) (M : ℝ) : Prop where
  nonzero : μ ≠ 0
  size : 1 ≤ M
  first : Measurable U
  second : Measurable V
  bounds : ∀ᵐ x ∂μ, |U x| ≤ M ∧ |V x| ≤ M

def position (U V : Ω → ℝ) (x : Ω) := (U x,V x)
def squareBox (M : ℝ) := Icc (-M) M ×ˢ Icc (-M) M

omit [IsFiniteMeasure μ] in
theorem data_ae (h : Data μ U V M) : ∀ᵐ x ∂μ, position U V x ∈ squareBox M := by
  filter_upwards [h.bounds] with x hx using ⟨abs_le.mp hx.1,abs_le.mp hx.2⟩

theorem average_integrable (h : Data μ U V M) {F : ℝ × ℝ → ℝ} (hf : Continuous F) :
    Integrable (fun x => F (position U V x)) μ := by
  have hc : IsCompact (squareBox M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have he : Measurable (position U V) := h.first.prodMk h.second
  exact (integrable_const B).mono' (hf.measurable.comp he).aestronglyMeasurable
    ((data_ae h).mono fun x hx => hB _ hx)

theorem average_diff (h : Data μ U V M) {F G : ℝ → ℝ × ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ r p, HasDerivAt (fun t => F t p) (G r p) r) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, F t (position U V x) ∂μ) (∫ x, G a (position U V x) ∂μ) a := by
  have hc : IsCompact (Metric.closedBall a 1 ×ˢ squareBox M) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hi (r : ℝ) := average_integrable h (F:=F r)
    (hf.comp (continuous_const.prodMk continuous_id))
  have hj := average_integrable h (F:=G a) (hg.comp (continuous_const.prodMk continuous_id))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound:=fun _ => B) (F:=fun r x => F r (position U V x))
    (F':=fun r x => G r (position U V x)) (x₀:=a) (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun r => (hi r).aestronglyMeasurable) (hi a) hj.aestronglyMeasurable
    ((data_ae h).mono fun x hx r hr => hB (r,position U V x)
      ⟨Metric.ball_subset_closedBall hr,hx⟩) (integrable_const B)
    (.of_forall fun x r _ => hd r (position U V x))).2

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathMoment -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def atTime (t : ℝ) (p : ℝ × ℝ) := p.1+t*p.2
def bell (y t : ℝ) (p : ℝ × ℝ) := gauss (y-atTime t p)
def l0 (y t : ℝ) (p : ℝ × ℝ) := p.2*(y-atTime t p)*bell y t p
def factor (y b t : ℝ) (p : ℝ × ℝ) := (atTime t p-b)*bell y t p
def l1 (y b t : ℝ) (p : ℝ × ℝ) := p.2*D b y (atTime t p)
def cost (y b t : ℝ) (p : ℝ × ℝ) := (atTime t p-b)^2*bell y t p
def change (y b t : ℝ) (p : ℝ × ℝ) :=
  p.2*(atTime t p-b)*(2+(atTime t p-b)*(y-atTime t p))*bell y t p
def diag (y b t : ℝ) (p : ℝ × ℝ) :=
  p.2^2 * (2+4*(atTime t p-b)*(y-atTime t p)+
    (atTime t p-b)^2*((y-atTime t p)^2-1))*bell y t p

def avg (μ : Measure Ω) (U V : Ω → ℝ) (F : ℝ × ℝ → ℝ) :=
  ∫ x, F (position U V x) ∂μ
def mass (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) := avg μ U V (bell y t)
def post (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) :=
  avg μ U V (factor y 0 t) / mass μ U V t y
def postD (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) :=
  avg μ U V (l1 y (post μ U V t y) t) / mass μ U V t y

theorem bell_pos (y t : ℝ) (p : ℝ × ℝ) : 0 < bell y t p :=
  mul_pos norm_pos (Real.exp_pos _)

theorem mass_pos (h : Data μ U V M) (a y : ℝ) : 0 < mass μ U V a y := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have he : Function.support (fun x => bell y a (position U V x)) = univ :=
    eq_univ_of_forall fun x => (bell_pos _ _ _).ne'
  exact (integral_pos_iff_support_of_nonneg (fun x => (bell_pos _ _ _).le) hi).mpr
    (by rw [he];exact Measure.measure_univ_pos.mpr h.nonzero)

theorem time_deriv (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun a => atTime a p) p.2 t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const p.2).const_add p.1)

theorem bell_deriv (p : ℝ × ℝ) (y t : ℝ) :
    HasDerivAt (fun a => bell y a p) (l0 y t p) t := by
  refine HasDerivAt.congr_deriv ((gauss_deriv (y-atTime t p)).comp t ((time_deriv p t).const_sub y)) ?_
  unfold l0 bell
  ring

theorem moment_diff (h : Data μ U V M) (a b y : ℝ) :
    HasDerivAt (fun t => mass μ U V t y) (avg μ U V (l0 y a)) a ∧
    HasDerivAt (fun t => avg μ U V (factor y b t)) (avg μ U V (l1 y b a)) a ∧
    HasDerivAt (fun t => avg μ U V (cost y b t)) (avg μ U V (change y b a)) a ∧
    HasDerivAt (fun t => avg μ U V (change y b t)) (avg μ U V (diag y b a)) a := by
  refine ⟨average_diff h (F:=bell y) (G:=l0 y) ?_ ?_ (fun t p => bell_deriv p y t) a,
    average_diff h (F:=factor y b) (G:=l1 y b) ?_ ?_ ?_ a,
    average_diff h (F:=cost y b) (G:=change y b) ?_ ?_ ?_ a,
    average_diff h (F:=change y b) (G:=diag y b) ?_ ?_ ?_ a⟩
  · unfold Function.uncurry bell gauss atTime; fun_prop
  · unfold Function.uncurry l0 bell gauss atTime; fun_prop
  · unfold Function.uncurry factor bell gauss atTime; fun_prop
  · unfold Function.uncurry l1 Flow.D gauss atTime; fun_prop
  · intro t p
    refine HasDerivAt.congr_deriv (by simpa only [] using! ((time_deriv p t).sub_const b).fun_mul (bell_deriv p y t)) ?_
    unfold l1 Flow.D l0 bell
    ring
  · unfold Function.uncurry cost bell gauss atTime; fun_prop
  · unfold Function.uncurry change bell gauss atTime; fun_prop
  · intro t p
    refine HasDerivAt.congr_deriv (by simpa only [] using! (((time_deriv p t).sub_const b).fun_pow 2).fun_mul (bell_deriv p y t)) ?_
    unfold change l0 bell
    ring
  · unfold Function.uncurry change bell gauss atTime; fun_prop
  · unfold Function.uncurry diag bell gauss atTime; fun_prop
  · intro t p
    have he := (time_deriv p t).sub_const b
    have hz := (time_deriv p t).const_sub y
    refine HasDerivAt.congr_deriv ((((he.const_mul p.2).fun_mul ((he.fun_mul hz).const_add 2)).fun_mul
      (bell_deriv p y t))) ?_
    unfold diag l0 bell
    ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathCompact_M -/
@[expose] public section

/-! ### V13EndPathCompact -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def scaled (p : ℝ × ℝ × ℝ × ℝ) :=
  let w := p.1
  let e := p.2.1
  let z := p.2.2.1
  let s := p.2.2.2
  |e^2*s^2| + |w*e*(2*s^2+e*z*s)| + |w*(s+e*z)| +
    |w^2*(2*s^2+4*e*z*s+e^2*(z^2-s^2))|

theorem poly_bound {R : ℝ} (hr : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w u b y : ℝ, |w| ≤ R → |u| ≤ R → |b| ≤ R →
      |(u-b)^2| ≤ B*(1+|y|)^2 ∧
      |w*(u-b)*(2+(u-b)*(y-u))| ≤ B*(1+|y|)^2 ∧
      |w*(1+(u-b)*(y-u))| ≤ B*(1+|y|) ∧
      |w^2*(2+4*(u-b)*(y-u)+(u-b)^2*((y-u)^2-1))| ≤ B*(1+|y|)^2 := by
  let S := Icc (-(2*R)) (2*R)
  have hc : IsCompact S := isCompact_Icc
  have ht : Continuous scaled := by unfold scaled;dsimp;fun_prop
  obtain ⟨M,hM⟩ := (hc.prod (hc.prod (hc.prod hc))).exists_bound_of_continuousOn ht.continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro w u b y hw hu hb
  let e := u-b
  let z := y-u
  let T := 1+|y|
  have h₁ : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : 0 < T := zero_lt_one.trans_le h₁
  have h₃ : |e| ≤ 2*R := (abs_sub u b).trans (by linarith only [hu,hb])
  have h₄ : |z/T| ≤ 2*R := by
    rw [abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
    refine (abs_sub y u).trans ?_
    unfold T
    linarith only [hu,hr,mul_le_mul_of_nonneg_right hr (abs_nonneg y),abs_nonneg y]
  have h₅ : |1/T| ≤ 2*R := by
    rw [abs_of_pos (by positivity : 0 < 1/T)]
    exact (one_div_le_one_div_of_le zero_lt_one h₁).trans (by linarith)
  have hh := hM (w,e,z/T,1/T) ⟨abs_le.mp (hw.trans (by linarith)),abs_le.mp h₃,
    abs_le.mp h₄,abs_le.mp h₅⟩
  rw [Real.norm_eq_abs] at hh
  have he := (le_abs_self _).trans (hh.trans (le_abs_self M))
  simp only [scaled] at he
  have hl (x : ℝ) : |x| ≤ |M| * T^2 ↔ |x/T^2| ≤ |M| := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos h₂),div_le_iff₀ (sq_pos_of_pos h₂)]
  change |e^2| ≤ |M| * T^2 ∧ |w*e*(2+e*z)| ≤ |M| * T^2 ∧
    |w*(1+e*z)| ≤ |M| * T ∧ |w^2*(2+4*e*z+e^2*(z^2-1))| ≤ |M| * T^2
  have hi (x : ℝ) : |x| ≤ |M| * T ↔ |x/T| ≤ |M| := by
    rw [abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
  rw [hl,hl,hl,hi]
  have hA := abs_nonneg (e^2*(1/T)^2)
  have hB := abs_nonneg (w*e*(2*(1/T)^2+e*(z/T)*(1/T)))
  have hC := abs_nonneg (w*(1/T+e*(z/T)))
  have hD := abs_nonneg (w^2*(2*(1/T)^2+4*e*(z/T)*(1/T)+e^2*((z/T)^2-(1/T)^2)))
  rw [show e^2/T^2 = e^2*(1/T)^2 by field_simp,
      show w*e*(2+e*z)/T^2 = w*e*(2*(1/T)^2+e*(z/T)*(1/T)) by field_simp; try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
      show w*(1+e*z)/T = w*(1/T+e*(z/T)) by field_simp,
      show w^2*(2+4*e*z+e^2*(z^2-1))/T^2 =
        w^2*(2*(1/T)^2+4*e*(z/T)*(1/T)+e^2*((z/T)^2-(1/T)^2)) by field_simp]
  exact ⟨by linarith only [he,hB,hC,hD],by linarith only [he,hA,hC,hD],
    by linarith only [he,hA,hB,hD],by linarith only [he,hA,hB,hC]⟩

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathGauss -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def tail (R y : ℝ) := unitFactor * Real.exp (R^2/2)*Real.exp (-(y^2)/4)
def weighted (R y : ℝ) := (1+|y|)^2*tail R y

theorem tail_le {R u : ℝ} (hu : |u| ≤ R) (y : ℝ) : gauss (y-u) ≤ tail R y := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at he
  rw [tail,mul_assoc,←Real.exp_add,gauss]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  rw [Real.exp_le_exp]
  nlinarith [sq_nonneg (y-2*u)]

theorem weighted_int (R : ℝ) : Integrable (weighted R) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h₂ : Integrable (fun y : ℝ => y^2*Real.exp (-(1/4)*y^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
        (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  have hc : Continuous (weighted R) := by unfold weighted tail;fun_prop
  refine ((h₀.add h₂).const_mul (2*(unitFactor*Real.exp (R^2/2)))).mono'
    hc.aestronglyMeasurable (.of_forall fun y => ?_)
  have hi : 0 < tail R y := by have := norm_pos;unfold tail;positivity
  rw [Real.norm_eq_abs,weighted,abs_of_nonneg (by positivity)]
  have he : (1+|y|)^2 ≤ 2*(1+y^2) := by nlinarith [sq_nonneg (1-|y|),sq_abs y]
  refine (mul_le_mul_of_nonneg_right he hi.le).trans_eq ?_
  simp only [Pi.add_apply,tail,show -(y^2)/4 = -(1/4)*y^2 by ring]
  ring

omit [IsFiniteMeasure μ] in
theorem radius (h : Data μ U V M) (a : ℝ) :
    ∃ R, 1 ≤ R ∧ M ≤ R ∧ ∀ r ∈ Metric.ball a 1, ∀ p ∈ squareBox M, |atTime r p| ≤ R := by
  have hm : 0 < M := zero_lt_one.trans_le h.size
  have hi : M ≤ M+(1+|a|)*M := le_add_of_nonneg_right (by positivity)
  refine ⟨_,h.size.trans hi,hi,?_⟩
  intro r hr p hp
  rw [Metric.mem_ball,Real.dist_eq] at hr
  have hu : |r| ≤ 1+|a| := by
    simpa using (abs_add_le (r-a) a).trans (add_le_add hr.le le_rfl)
  refine (abs_add_le p.1 (r*p.2)).trans (add_le_add (abs_le.mpr hp.1) ?_)
  rw [abs_mul]
  exact mul_le_mul hu (abs_le.mpr hp.2) (abs_nonneg _) (by positivity)

theorem upper_mass (h : Data μ U V M) {R : ℝ}
    (hu : ∀ p ∈ squareBox M, |atTime a p| ≤ R) (y : ℝ) :
    mass μ U V a y ≤ μ.real univ * tail R y := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  rw [←smul_eq_mul,←integral_const]
  exact integral_mono_ae hi (integrable_const _)
    ((data_ae h).mono fun x hx => tail_le (hu _ hx) y)

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathExpect -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def raw (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) (F : ℝ × ℝ → ℝ) :=
  avg μ U V (fun p => F (y-atTime t p,p.2)*bell y t p)
def expect (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) (F : ℝ × ℝ → ℝ) :=
  raw μ U V t y F / mass μ U V t y

structure Law (L : (ℝ × ℝ → ℝ) → ℝ) : Prop where
  one : L (fun _ => 1) = 1
  add : ∀ F G, Continuous F → Continuous G →
    L (fun p => F p+G p) = L F + L G
  scale : ∀ c : ℝ, ∀ F : ℝ × ℝ → ℝ, L (fun p => c*F p) = c*L F

theorem raw_int (h : Data μ U V M) (a y : ℝ) {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun x => F (y-atTime a (position U V x),(position U V x).2)*bell y a (position U V x)) μ :=
  average_integrable h (F:=fun p => F (y-atTime a p,p.2)*bell y a p)
    (by unfold bell gauss atTime;fun_prop)

theorem law (h : Data μ U V M) (a y : ℝ) : Law (expect μ U V a y) := by
  constructor
  · have hh := mass_pos h a y
    unfold expect raw
    simp only [one_mul]
    exact div_self hh.ne'
  · intro F G hF hG
    simp only [expect,raw,avg,add_mul]
    rw [integral_add (raw_int h a y hF) (raw_int h a y hG),add_div]
  · intro r F
    simp only [expect,raw,avg,mul_assoc,integral_const_mul,mul_div_assoc]

theorem Law.const (h : Law L) (c : ℝ) : L (fun _ => c) = c := by
  simpa only [h.one,mul_one] using h.scale c (fun _ => 1)

theorem Law.sub (h : Law L) (F G : ℝ × ℝ → ℝ) (hf : Continuous F) (hg : Continuous G) :
    L (fun p => F p-G p) = L F-L G := by
  have he := h.add F (fun p => (-1)*G p) hf (continuous_const.mul hg)
  rw [h.scale] at he
  simpa only [neg_one_mul,sub_eq_add_neg] using he

def mon (i j : ℕ) (p : ℝ × ℝ) := p.1^i*p.2^j
def mom (L : (ℝ × ℝ → ℝ) → ℝ) (i j : ℕ) := L (mon i j)
def triple (L : (ℝ × ℝ → ℝ) → ℝ) (F : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ) :=
  L fun x => L fun y => L (F x y)

theorem mon_cont (i j : ℕ) : Continuous (mon i j) := by unfold mon;fun_prop

theorem mom_one (h : Law L) : mom L 0 0 = 1 := by
  rw [mom,show mon 0 0 = fun _ => 1 by funext p;simp [mon],h.one]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathSquare_M -/
@[expose] public section

/-! ### V13EndPathSquare -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem shift_first (h : Data μ U V M) (y t b : ℝ) :
    avg μ U V (factor y b t) =
      avg μ U V (factor y 0 t) - b*mass μ U V t y := by
  have h₀ := average_integrable h (F:=factor y 0 t)
    (by unfold factor bell gauss atTime;fun_prop)
  have h₁ := average_integrable h (F:=bell y t) (by unfold bell gauss atTime;fun_prop)
  simp only [mass,avg]
  rw [←integral_const_mul,←integral_sub h₀ (h₁.const_mul b)]
  exact integral_congr_ae (.of_forall fun x => by simp only [factor];ring)

theorem derivative_mean (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (fun t => post μ U V t y) (postD μ U V a y) a := by
  let b := post μ U V a y
  have hd := (moment_diff h a b y)
  have h₁ : HasDerivAt (fun t => avg μ U V (factor y 0 t) - b*mass μ U V t y)
      (0*mass μ U V a y+avg μ U V (l1 y b a)) a := by
    rw [zero_mul,zero_add]
    exact hd.2.1.congr_of_eventuallyEq (.of_forall fun t => (shift_first h y t b).symm)
  have hd' := quotient_derivative (P:=fun t => mass μ U V t y)
    (N:=fun t => avg μ U V (factor y 0 t)) hd.1.differentiableAt
    (mass_pos h a y).ne' (b:=b) rfl h₁
  simp only [mul_zero,sub_zero] at hd'
  exact hd'

theorem quad (h : Data μ U V M) {A B C E' : ℝ × ℝ → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (z : ℝ) (he : ∀ p, E' p = A p - 2*z*B p + z^2*C p) :
    avg μ U V E' = avg μ U V A - 2*z*avg μ U V B + z^2*avg μ U V C := by
  have hi := average_integrable h ha
  have hj := (average_integrable h hb).const_mul (2*z)
  have hk := (average_integrable h hc).const_mul (z^2)
  unfold avg
  rw [←integral_const_mul,←integral_const_mul,←integral_sub hi hj,←integral_add (hi.sub' hj) hk]
  exact integral_congr_ae (.of_forall fun _ => he _)

theorem shift_cost (h : Data μ U V M) (y t b d : ℝ) :
    avg μ U V (cost y d t) =
      avg μ U V (cost y b t)-2*(d-b)*avg μ U V (factor y b t)+(d-b)^2*mass μ U V t y := by
  apply quad h (C:=bell y t)
  · unfold cost bell gauss atTime;fun_prop
  · unfold factor bell gauss atTime;fun_prop
  · unfold bell gauss atTime;fun_prop
  · intro p;unfold cost factor;ring

theorem shift_change (h : Data μ U V M) (y t b d : ℝ) :
    avg μ U V (change y d t) =
      avg μ U V (change y b t)-2*(d-b)*avg μ U V (l1 y b t)+(d-b)^2*avg μ U V (l0 y t) := by
  apply quad h
  · unfold change bell gauss atTime;fun_prop
  · unfold l1 Flow.D gauss atTime;fun_prop
  · unfold l0 bell gauss atTime;fun_prop
  · intro p;unfold change l1 Flow.D l0 bell;ring

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V14OuterCheb -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*cheb (n+1) x-cheb n x
theorem recur (n : ℕ) (x : ℝ) :
    cheb (n+2) x = 2*x*cheb (n+1) x-cheb n x := by rw [cheb]

theorem cheb_mirror (n : ℕ) (x : ℝ) : cheb n (-x) = (-1:ℝ)^n*cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ik =>
    rw [recur,recur,ih,ik,pow_succ,pow_succ];ring

theorem cheb_one (n : ℕ) : cheb n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ik => rw [cheb,ih,ik];ring

theorem cheb_energy (n : ℕ) (x : ℝ) :
    cheb n x^2+cheb (n+1) x^2-2*x*cheb n x*cheb (n+1) x = 1-x^2 := by
  induction n with
  | zero => rw [cheb,cheb];ring
  | succ n ih =>
    rw [recur n x]
    linarith only [ih]

theorem cheb_bounded (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cheb n x| ≤ 1 := by
  rcases hx.eq_or_lt with h|h
  · rcases le_total 0 x with he|he
    · rw [abs_of_nonneg he] at h
      rw [h,cheb_one,abs_one]
    · rw [abs_of_nonpos he] at h
      rw [show x = -1 by linarith,cheb_mirror,cheb_one,mul_one,abs_pow,abs_neg,abs_one,one_pow]
  have hi : 0 < 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have he : (1-x^2)*cheb n x^2 ≤ (1-x^2)*1^2 := by
    linarith only [cheb_energy n x,sq_nonneg (cheb (n+1) x - x*cheb n x)]
  exact (sq_le_sq.mp ((mul_le_mul_iff_of_pos_left hi).mp he)).trans_eq abs_one


theorem cheb_progress {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ cheb n x ∧ cheb n x ≤ cheb (n+1) x := by
  induction n with
  | zero => exact ⟨le_rfl,hx⟩
  | succ n ih =>
    have h := ih.1.trans ih.2
    refine ⟨h,?_⟩
    rw [recur]
    nlinarith only [ih.2,mul_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans h)]

theorem cheb_up {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (n : ℕ) :
    cheb n x ≤ cheb n y ∧ cheb (n+1) x - cheb n x ≤ cheb (n+1) y - cheb n y := by
  induction n with
  | zero => exact ⟨le_rfl,sub_le_sub_right hy _⟩
  | succ n ih =>
    have h : cheb (n+1) x ≤ cheb (n+1) y := by linarith [ih.1,ih.2]
    refine ⟨h,?_⟩
    rw [recur,recur]
    have hi := mul_le_mul (sub_le_sub_right hy 1) h
      (zero_le_one.trans (cheb_progress hx _).1) (sub_nonneg.mpr (hx.trans hy))
    linarith only [ih.2,hi]

theorem cheb_majorant {x y : ℝ} (hy : 1 ≤ y) (hx : |x| ≤ y) (n : ℕ) :
    |cheb n x| ≤ cheb n y := by
  rcases le_total |x| 1 with h|h
  · exact (cheb_bounded _ h).trans (cheb_progress hy _).1
  have hh := (cheb_up h hx n).1
  have hm : |cheb n x| = |cheb n (|x|)| := by
    rcases le_total 0 x with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha,cheb_mirror,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [hm,abs_of_nonneg (zero_le_one.trans (cheb_progress h n).1)]
  exact hh

theorem ellipse {r : ℝ} (hr : 0 < r) (n : ℕ) :
    cheb n ((r+r⁻¹)/2) = (r^n+(r^n)⁻¹)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [cheb]
  | one => simp [cheb]
  | more n h₀ h₁ =>
    rw [recur,h₀,h₁,pow_succ,pow_succ]
    field_simp
    ring

theorem phase_weight {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 3.356) (n : ℕ) :
    |cheb n (2*θ/3.29462462351828166-1)| ≤ (1.35^n+(1.35^n)⁻¹)/2 := by
  rw [←ellipse (by norm_num : (0:ℝ) < 1.35)]
  apply cheb_majorant (by norm_num)
  rw [abs_le]
  constructor <;> norm_num <;> linarith

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterLift -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Lift

/- phase/lift13.txt read by folded.cpp at double precision, in units of 2^(-105). -/
def matrix : Fin 13 → Fin 11 → ℤ := ![
  ![15922016206514394833669442240512, 5266594333007315975967764119552, 5199540456612482192903459831808, 5405998334598265171274843029504, 6171771793173645935391274958848, 5885592557094449221820280209408, 254726280318366891730656034816, 4639444930521463813287444480, 9571777263915618067808256, 1314675592138461020160, 6333207357511470],
  ![431624274424173401674350592, 15594107699012717988716193251328, 6045188141307353976627970179072, 6285224107195821216691189186560, 7175542139979006731630113980416, 6842819019797446512727340089344, 296154689420986607546558054400, 5393999279411154745858981888, 11128520854851874881273856, 1528493020792734875648, 7363233411402651],
  ![45191862448546442641408, 10895375340505827462363480064, 15414359104099902984567715266560, 7534139443603889087033892667392, 8601369520645059904259617718272, 8202532129836847889940276576256, 355002572528858561387004166144, 6465822385435013432754569216, 13339831085023194729414656, 1832214629235497631744, 8826356281202105],
  ![83003654924501385216, 17230271018693336611422208, 144503099720599922175572443136, 16030947417014800508285867786240, 10763246717397592376381586538496, 10264165120323040646148533518336, 444229289797141806334554931200, 8090948935314446759340539904, 16692678159203940035461120, 2292725367321257836544, 11044781885281174],
  ![1392975546029422080, 289160112314698226991104, 2105292138407212124223832064, 1151491928558827458947048275968, 19193691153937304258468424712192, 13720882115109239353477708120064, 593834729462482663704721620992, 10815780459436354503633272832, 22314359377792974245068800, 3064858575301781225472, 14764391302998394],
  ![136997079887187728, 28438468370734891663360, 207052360749159386691141632, 100358376395936733415090421760, 6050081129979485060201497755648, 23571445040800547265093792956416, 891025737941369523642809974784, 16228654686471949581434224640, 33481821700263245288308736, 4598700174063725182976, 22153390502972292],
  ![42073636786637872, 8733834253867842273280, 63588551151233429596536832, 30821400576248565919381454848, 1692232765031933456841298673664, 17596654577234192092801175388160, 1692232765031896865094326288384, 30821400576246195372311969792, 63588551151223576941559808, 8733834253865966370816, 42073636786621104],
  ![22153390502981048, 4598700174064697212928, 33481821700268313349718016, 16228654686473143651061989376, 891025737941385708453970837504, 8486074146026364289389600702464, 6050081129979410750807646142464, 100358376395930189121881899008, 207052360749129665517453312, 28438468370729107718144, 136997079887134688],
  ![14764391303004106, 3064858575302402506752, 22314359377796161110802432, 10815780459437055992051793920, 593834729462488433941744189440, 5655645319906221461990075793408, 19193691153937585733445135368192, 1151491928558795652274679971840, 2105292138406994146043625472, 289160112314650948796416, 1392975546028938240],
  ![11044781885285402, 2292725367321713704960, 16692678159206261465284608, 8090948935314940440061411328, 444229289797144409978089504768, 4230812344169555897029717131264, 10763246717397799541964445581312, 16030947417015097745861274238976, 144503099720591460334085079040, 17230271018691309386858496, 83003654924476350464],
  ![8826356281205429, 1832214629235850477568, 13339831085024966403424256, 6465822385435367475498713088, 355002572528858420649515810816, 3381022594779604491028328873984, 8601369520645173620150208823296, 7534139443604167184310882795520, 15414359104100733898698965123072, 10895375340505427240130969600, 45191862448536946737152],
  ![7363233411405383, 1528493020793021136896, 11128520854853290072997888, 5393999279411420827672903680, 296154689420984848327953612800, 2820558987360265937342940839936, 7175542139979064152525362954240, 6285224107196019375074793488384, 6045188141308139854762946330624, 15594107699014145629798069698560, 431624274424124267248484352],
  ![6333207357513768, 1314675592138696163328, 9571777263916756234141696, 4639444930521653479043235840, 254726280318363302924702973952, 2425997375471242196264872312832, 6171771793173643683591461273600, 5405998334598391272064409403392, 5199540456613114948651105386496, 5266594333008690699754018963456, 15922016206517355950424438341632]]

def cap : Fin 11 → ℕ := ![45,35,16,16,16,16,16,16,16,35,45]
def shift (v : Fin 11 → ℝ) (i : Fin 13) := ∑ j, (matrix i j:ℝ)*v j/(2:ℝ)^105

def total (i : Fin 12) :=
  ∑ j, (matrix i.succ j - matrix i.castSucc j).natAbs * cap j

theorem check : ∀ i, total i < 29*2^105 := by decide +kernel

theorem shift_diff {v : Fin 11 → ℝ} (hv : ∀ j, |v j| ≤ (cap j:ℝ)/100) (i : Fin 12) :
    |shift v i.succ - shift v i.castSucc| < 0.29 := by
  rw [shift,shift,←Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (b:=((total i:ℕ):ℝ)/(100*2^105)) ?_ ?_
  · rw [total,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^105),
      Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    have hi := mul_le_mul_of_nonneg_left (hv j)
      (abs_nonneg ((matrix i.succ j:ℝ) - matrix i.castSucc j))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 100*2^105)]
  · have hc : (total i:ℝ) < 29*2^105 := by exact_mod_cast check i
    rw [div_lt_iff₀ (by positivity)]
    linarith

end Lift

end Wits.Gaussian.V14.Outer
end
end
end
