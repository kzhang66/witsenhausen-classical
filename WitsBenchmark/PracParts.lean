/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxPrice
public import Wits.CentralCurvature
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
public import Wits.ResolutionScale
public import Wits.StateModulus
public import Wits.TraceRisk
import WitsBenchmark.V14Names


public import WitsBenchmark.PracAvg

/- Source module: PracNice -/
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

def Nice (f : ℝ → ℝ) := Measurable f ∧ ∀ n : ℕ, Integrable (fun z => |f z|^n) noise

theorem Nice.int (hf : Nice f) : Integrable f noise := by
  apply (hf.2 1).mono' hf.1.aestronglyMeasurable
  exact .of_forall fun z => by simp

theorem nice_const (x : ℝ) : Nice (fun _ => x) :=
  ⟨measurable_const,fun _ => integrable_const _⟩

theorem nice_id : Nice (fun x => x) := by
  refine ⟨measurable_id,fun n => ?_⟩
  simpa only [← abs_pow] using (Transfer.noise_int n).abs

theorem Nice.abs (hf : Nice f) : Nice (fun z => |f z|) :=
  ⟨hf.1.abs,fun n => by simpa only [abs_abs] using hf.2 n⟩

theorem Nice.le (hf : Nice f) (hh : Measurable h) (hle : ∀ z, |h z| ≤ f z) : Nice h := by
  refine ⟨hh,fun n => (hf.2 n).mono' (hh.abs.pow_const _).aestronglyMeasurable ?_⟩
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |h z|^n)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hle z).trans (le_abs_self _)) n

theorem Nice.add (hf : Nice f) (hh : Nice h) : Nice (fun z => f z+h z) := by
  refine ⟨hf.1.add hh.1,fun n => ?_⟩
  have hi := ((hf.2 n).add (hh.2 n)).const_mul ((2:ℝ)^n)
  apply hi.mono' (((hf.1.add hh.1).abs.pow_const _).aestronglyMeasurable)
  filter_upwards with z
  simp only [Real.norm_eq_abs,Pi.add_apply,abs_pow,abs_abs]
  have ht := abs_add_le (f z) (h z)
  rcases le_total |f z| |h z| with h1|h1
  · have h2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith : |f z+h z| ≤ 2*|h z|) n
    rw [mul_pow] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith : |f z+h z| ≤ 2*|f z|) n
  rw [mul_pow] at h2
  exact le_trans h2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

theorem Nice.mul (hf : Nice f) (hh : Nice h) : Nice (fun z => f z*h z) := by
  refine ⟨hf.1.fun_mul hh.1,fun n => ?_⟩
  apply ((hf.2 (n*2)).add (hh.2 (n*2))).mono'
    (((hf.1.fun_mul hh.1).abs.pow_const _).aestronglyMeasurable)
  filter_upwards with z
  simp only [Real.norm_eq_abs,Pi.add_apply,abs_pow,abs_abs,abs_mul,mul_pow,pow_mul]
  linarith only [sq_nonneg (|f z|^n-|h z|^n),sq_nonneg (|f z|^n),sq_nonneg (|h z|^n)]

theorem Nice.sub (hf : Nice f) (hh : Nice h) : Nice (fun z => f z-h z) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using hf.add ((nice_const (-1)).mul hh)

theorem Nice.sq (hf : Nice f) : Nice (fun z => f z^2) := by
  simpa only [pow_two] using hf.mul hf

theorem Nice.half (hf : Nice f) : Nice (fun z => f z/2) := by
  simpa only [div_eq_mul_inv] using hf.mul (nice_const (2⁻¹))

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracParts -/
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

open Low TableBound

def fluxD (f g : ℝ → ℝ) (z : ℝ) := g z-z*f z
def edgeD (f g : ℝ → ℝ) (z : ℝ) :=
  fluxD f g z-(Ioo (-1) 1).indicator (fluxD f g) z

theorem flux_derivative {g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (fun z => f z*bell z) (fluxD f g x * bell x) x := by
  have hx : bell = fun t => unitFactor * Gaussian.W t 0 := funext (normalize 0)
  rw [hx]
  convert (hd x).mul ((WD x 0).const_mul unitFactor) using 1
  unfold fluxD
  ring

theorem avg_flux {g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (hd : ∀ x, HasDerivAt f (g x) x) :
    Avg (fluxD f g) 0 := by
  have hi : Integrable (fluxD f g) noise := (hg.sub (nice_id.mul hf)).int
  refine ⟨hi,?_⟩
  rw [(Resolution.unit_pdf _).2]
  exact integral_eq_zero_of_hasDerivAt_of_integrable (flux_derivative hd)
    ((Resolution.unit_pdf _).1.mp hi) ((Resolution.unit_pdf _).1.mp hf.int)

theorem avg_edge {g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (hd : ∀ x, HasDerivAt f (g x) x)
    (hl : f (-1)=0) (hr : f 1=0) : Avg (edgeD f g) 0 := by
  have hi := avg_flux hf hg hd
  have hu : Avg ((Ioo (-1) 1).indicator (fluxD f g)) 0 := by
    refine ⟨hi.1.indicator measurableSet_Ioo,?_⟩
    have hx := (Resolution.unit_pdf _).1.mp hi.1
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
      (fun x _ => flux_derivative hd x) (hx.intervalIntegrable)
    rw [hl,hr,zero_mul,zero_mul,sub_zero,intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo,← integral_indicator measurableSet_Ioo] at ht
    rw [(Resolution.unit_pdf _).2]
    refine Eq.trans ?_ ht
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z ∈ Ioo (-1:ℝ) 1 <;> simp [h]
  exact (hi.minus hu).congr (fun _ => rfl) (sub_zero _)

theorem edge_inside {g : ℝ → ℝ} (hz : |z| < 1) : edgeD f g z = 0 := by
  rw [edgeD,indicator_of_mem (show z ∈ Ioo (-1:ℝ) 1 from abs_lt.mp hz),sub_self]

theorem edge_outside {g : ℝ → ℝ} (hz : 1 ≤ |z|) : edgeD f g z = g z-z*f z := by
  rw [edgeD,indicator_of_notMem (show z ∉ Ioo (-1:ℝ) 1 from fun h =>
    (not_lt.mpr hz) (abs_lt.mpr h)),sub_zero,fluxD]

end Wits.Gaussian.Local.Scatter
end
end
