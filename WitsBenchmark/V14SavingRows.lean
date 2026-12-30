/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracVol
public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.V11SwapAverage



public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.V11SwapAverage



public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.V11SwapAverage




/- Source module: V14SavingExpEstimate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

def approxE (n u e : ℕ) := 
  (u:ℝ) ≤ Q*exp (-(n:ℝ)/2000000) ∧
  (Q:ℝ)*exp (-(n:ℝ)/2000000) ≤ u+(e:ℝ)

theorem atom_close : approxE 1 atom 1 := by
  have h := Real.exp_bound (show |(-1:ℝ)/2000000| ≤ 1 by norm_num [abs_div]) (n:=6) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_le,abs_div] at h
  norm_num [approxE,Q,atom]
  constructor <;> linarith only [h.1,h.2]

theorem times_bounds (u v : ℕ) :
    (timesQ u v:ℝ)*Q ≤ (u:ℝ)*v ∧ (u:ℝ)*v ≤ ((timesQ u v:ℝ)+1)*Q := by
  have hl : timesQ u v * Q ≤ u*v := Nat.div_mul_le_self _ _
  have hu : u*v < (timesQ u v+1)*Q := by
    rw [mul_comm _ Q]
    exact Nat.lt_mul_div_succ _ (by decide : 0<Q)
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu.le⟩

theorem approx_join {m n u v r s : ℕ} (h : approxE m u r) (h' : approxE n v s) :
    approxE (m+n) (timesQ u v) (r+s+1) := by
  have hQ : 0 < (Q:ℝ) := by norm_num [Q]
  let A := exp (-(m:ℝ)/2000000)
  let B := exp (-(n:ℝ)/2000000)
  have hp : 0 < A := Real.exp_pos _
  have hA : A ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hB : B ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hv : (v:ℝ) ≤ Q := h'.1.trans (mul_le_of_le_one_right hQ.le hB)
  have hl := (times_bounds u v).1.trans (mul_le_mul h.1 h'.1 (Nat.cast_nonneg _) (mul_pos hQ hp).le)
  have hm := mul_le_mul_of_nonneg_right h'.2 (mul_pos hQ hp).le
  have hn := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α:=ℝ) v)
  unfold approxE
  rw [Nat.cast_add,neg_add,add_div,Real.exp_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  change _ ≤ (Q:ℝ)*(A*B) ∧ (Q:ℝ)*(A*B) ≤ _
  constructor
  · apply le_of_mul_le_mul_right _ hQ
    linarith only [hl]
  · apply le_of_mul_le_mul_right _ hQ
    linarith only [hm,hn,(times_bounds u v).2,
      mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hQ.le hA) (Nat.cast_nonneg (α:=ℝ) s)]

theorem squared (n : ℕ) : approxE (2^n) (squareN n) (2*2^n-1) := by
  induction n with
  | zero => exact atom_close
  | succ n ih =>
    have hp : 0 < 2^n := by positivity
    have hh := approx_join ih ih
    rw [squareN,pow_succ]
    convert hh using 1 <;> omega

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingExpFull -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem digit_bound (j i : ℕ) (hj : j < 4) (hi : i < 256) :
    approxE (i*(2^(8*j))) (slot j i) (2*i*(2^(8*j))) := by
  induction i with
  | zero => simp [init_digit j hj,approxE]
  | succ i ih =>
    have hh := approx_join (ih (by omega)) (squared (8*j))
    rw [digit_step j i hj hi,Nat.succ_mul,mul_add,mul_one,add_mul]
    have hh' : 0 < 2^(8*j) := by positivity
    convert hh using 1
    omega

theorem partial_bound {n : ℕ} (h : n < 4294967296) :
    approxE n (partialE n) (2*n+3) := by
  have ha := digit_bound 0 (n%256) (by decide) (by omega)
  have hb := digit_bound 1 (n/256%256) (by decide) (by omega)
  have hc := digit_bound 2 (n/65536%256) (by decide) (by omega)
  have hd := digit_bound 3 (n/16777216) (by decide) (by omega)
  have hh := approx_join (approx_join ha hb) (approx_join hc hd)
  norm_num at hh
  unfold partialE
  convert hh using 1 <;> omega

def readQ (u : ℕ) := (u:ℝ)/Q
theorem qpos : 0 < (Q:ℝ) := by norm_num [Q]
theorem exp_bounds (n : ℕ) :
    readQ (loE n) ≤ exp (-(n:ℝ)/2000000) ∧ exp (-(n:ℝ)/2000000) ≤ readQ (hiE n) := by
  unfold loE hiE readQ
  split
  next h =>
    have hh := partial_bound h
    have hl : (((2*n+3):ℕ):ℝ) ≤ error := by
      exact_mod_cast (show 2*n+3 ≤ error by unfold error;omega)
    rw [div_le_iff₀ qpos,le_div_iff₀ qpos,Nat.cast_add,mul_comm _ (Q:ℝ)]
    exact ⟨hh.1,hh.2.trans (add_le_add_right hl _)⟩
  next =>
    rw [Nat.cast_zero,zero_div,div_self qpos.ne']
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingLeft -/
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

theorem split_mass (p : Parameters) (r : ℝ) :
    p.source (Iic r) ≠ 0 ∧ p.source (Iic r)ᶜ ≠ 0 := by
  constructor
  · intro hh
    have h₁ := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h₁
  · rw [compl_Iic]
    intro hh
    have h₁ := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
    simp at h₁

theorem mass_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : (∫ y, density μ y) = 1 := by
  have hp : Integrable (Function.uncurry (fun x y => gaussianPDFReal x 1 y))
      (μ.prod (volume : Measure ℝ)) := by
    apply (integrable_prod_iff (by
      apply Measurable.aestronglyMeasurable; unfold Function.uncurry gaussianPDFReal; fun_prop)).mpr
    refine ⟨.of_forall fun x => integrable_gaussianPDFReal x 1,?_⟩
    have ha (x y : ℝ) : 0 < gaussianPDFReal x 1 y := phi_pos x y
    simp only [Function.uncurry,Real.norm_eq_abs,abs_of_pos (ha _ _),
      integral_gaussianPDFReal_eq_one _ one_ne_zero]
    exact integrable_const (μ:=μ) (1:ℝ)
  unfold density
  rw [← integral_integral_swap hp]
  simp [integral_gaussianPDFReal_eq_one _ one_ne_zero]

theorem normalization (ht : Measurable T) (r : ℝ) :
    (∫ y, Packet.P p.source (Iic r) T y) =
      (1-p.source.real (Ioi r))/p.source.real (Ioi r) := by
  letI := cond_isProbabilityMeasure (split_mass p r).1
  letI : IsProbabilityMeasure (kept p.source (Iic r) T) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have h₁ := measureReal_compl (μ:=p.source) (measurableSet_Ioi (a:=r))
  rw [compl_Ioi,probReal_univ] at h₁
  simp only [Packet.P,integral_const_mul,mass_one,mul_one,mass,compl_Iic,h₁]

theorem left_input (ht : Measurable T) (hl : ∀ x < r, T x ≤ u-g) :
    (∀ y, g ≤ u-H p.source (Iic r) T y) ∧
    (∀ᵐ x ∂ProbabilityTheory.cond p.source (Iic r), g ≤ u-T x) := by
  constructor
  · intro y
    linarith only [kept_upper (split_mass p r).1 ht hl y]
  · have he : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
    filter_upwards [ae_cond_mem measurableSet_Iic,he.filter_mono cond_absolutelyContinuous.ae_le]
      with x hxx hne
    linarith only [hl x (lt_of_le_of_ne hxx hne)]

theorem left_formula (ht : Measurable T) (r u z : ℝ) :
    U p.source (Iic r) T u z = (1/p.source.real (Ioi r))*
      ∫ x in Iic r, (u-T x)*exp (-(u-T x)*z-(u-T x)^2/2) ∂p.source := by
  have ha := (split_mass p r).1
  have h₀ := left_equation ha ht u z 0
  simp only [mul_zero,sub_zero,term_exp] at h₀
  rw [← h₀,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  have hn : p.source.real (Iic r) ≠ 0 :=
    (ENNReal.toReal_pos ha (measure_ne_top _ _)).ne'
  unfold mass
  rw [compl_Iic]
  change _ / _ * ((p.source.real (Iic r))⁻¹ * _) = _
  have hm : p.source.real (Ioi r) ≠ 0 := (ENNReal.toReal_pos (by simpa only [compl_Iic] using (split_mass p r).2) (measure_ne_top _ _)).ne'
  field_simp [hn,hm]

theorem U_anti (ht : Measurable T) (hl : ∀ x < r, T x ≤ u-g) (hg : 0 < g) :
    (∀ z, 0 < U p.source (Iic r) T u z) ∧ Antitone (U p.source (Iic r) T u) := by
  obtain ⟨ha,hb⟩ := split_mass p r
  obtain ⟨hh,hx⟩ := left_input (p:=p) ht hl
  have h₀ (z : ℝ) : 0 < U p.source (Iic r) T u z :=
    mul_pos (div_pos (P_pos ha hb ht _) (phi_pos _ _)) (hg.trans_le (hh _))
  refine ⟨h₀,fun a b hab => (decay ha hb ht hx hg hab).trans ?_⟩
  exact mul_le_of_le_one_right (h₀ _).le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hab)))

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingPayment -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

def asDyadic (y : ℕ) := (y:ℝ)/4611686018427387904
def payment (n : ℕ) :=
  let h := (choice n:ℝ)/40
  (1-asDyadic (L n))*((V (row n):ℝ)/100) - asDyadic (P n)
    - 0.08*h*(((D (row n):ℝ)+1)/40-asDyadic (M n))
    - 0.04*h^2 - asDyadic (B n)

theorem final_operands (n : ℕ) (h : Sound n) :
    0.0012439 < asDyadic (floorVal n) ∧ asDyadic (floorVal n) ≤ payment n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hp,hm⟩ := h
  constructor
  · have hh : (5736532113618879:ℝ) ≤ floorVal n := by exact_mod_cast hm
    unfold asDyadic
    linarith only [hh]
  · have he : 400*(L n:ℝ)*V (row n)+40000*((P n:ℝ)+B n)+
         2*(choice n:ℝ)*((D (row n):ℝ)+1)*(scale:ℝ)+
         choice n*(choice n:ℝ)*scale+40000*floorVal n ≤
        400*(scale:ℝ)*V (row n)+80*(choice n:ℝ)*M n := by exact_mod_cast hp
    unfold payment asDyadic
    norm_num [scale] at he
    dsimp only
    linarith only [he]

theorem minimum_value :
    asDyadic (floorVal 1) = (5736532113618879:ℝ)/4611686018427387904 ∧
    0.001243912116023690 < asDyadic (floorVal 1) ∧
    asDyadic (floorVal 1) < 0.001243912116023691 := by
  rw [attained]
  norm_num [asDyadic]

theorem lower_found (n : ℕ) (h : Sound n) :
    asDyadic (floorVal 1) ≤ asDyadic (floorVal n) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hm⟩ := h
  rw [attained]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by norm_num)

end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingRows -/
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

def C (f : ℝ → ℝ) (r u e : ℝ) := f (u+e)-f u+0.04*e*(2*(u-r)+e)
def A (f T : ℝ → ℝ) (r u s : ℝ) :=
  f u+0.04*(u-r-s)^2-Wits.row 0.04 f (r+s) (T (r+s))

theorem C_sign (hu : Wits.Opt 0.04 f r u) (e : ℝ) : 0 ≤ C f r u e := by
  have h := hu (u+e)
  unfold Wits.row at h
  unfold C
  linarith only [h]

theorem lower (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (e : ℝ) :
    0.08*s*e-C f r u e ≤ A f T r u s := by
  have h := ht (r+s) (u+e)
  unfold Wits.row at h
  unfold C A Wits.row
  linarith only [h]

theorem origin (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u) :
    A f T r u 0 = 0 := by
  have hh := (ht r u).antisymm (hu (T r))
  unfold A
  rw [add_zero,sub_zero,hh,Wits.row]
  ring

theorem nonnegative (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (r u s : ℝ) :
    0 ≤ A f T r u s := by simpa [C] using lower (r:=r) (u:=u) (s:=s) ht 0

theorem realization (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u)
    (hs : 0 ≤ s) :
    ∃ e : ℝ, 0 ≤ e ∧ A f T r u s = 0.08*s*e-C f r u e := by
  rcases eq_or_lt_of_le hs with h|h
  · subst s
    exact ⟨0,le_rfl,by rw [origin ht hu];simp [C]⟩
  have hh := Wits.ordered (by norm_num) (lt_add_of_pos_right r h) hu (ht _)
  refine ⟨_,sub_nonneg.mpr hh,?_⟩
  unfold A C Wits.row
  rw [add_sub_cancel]
  ring

theorem supremum (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u)
    (hs : 0 ≤ s) :
    A f T r u s = sSup ((fun e => 0.08*s*e-C f r u e) '' Ici 0) := by
  obtain ⟨e,he,hh⟩ := realization ht hu hs
  have hmax : IsGreatest ((fun e => 0.08*s*e-C f r u e) '' Ici 0) (A f T r u s) :=
    ⟨⟨e,he,hh.symm⟩,by rintro _ ⟨i,_,rfl⟩; exact lower ht i⟩
  exact hmax.csSup_eq.symm

theorem increasing (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u) :
    MonotoneOn (A f T r u) (Ici 0) := by
  intro s hs t _ hst
  obtain ⟨e,he,hh⟩ := realization ht hu hs
  rw [hh]
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst (by norm_num : (0:ℝ) ≤ 0.08)) he) le_rfl) (lower ht e)

theorem convex (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u) :
    ConvexOn ℝ (Ici 0) (A f T r u) := by
  refine ⟨convex_Ici 0,?_⟩
  intro s hs t ht' a b ha hb hab
  simp only [smul_eq_mul]
  have hn : 0 ≤ a*s+b*t := add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht')
  obtain ⟨e,_,he⟩ := realization ht hu hn
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (lower (s:=s) (r:=r) (u:=u) ht e) ha,
    mul_le_mul_of_nonneg_left (lower (s:=t) (r:=r) (u:=u) ht e) hb,
    congrArg (fun x => x*C f r u e) hab]

end Wits.Gaussian.V14.Saving
end
end
