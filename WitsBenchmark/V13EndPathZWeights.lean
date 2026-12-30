/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathZDerivative





/- Source module: V13EndPathKEnvelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

def allowance (θ : ℝ) (v : Fin 14 → ℝ) (L : Fin 13 → ℝ) (i : Fin 13) :=
  |phaseCenter θ i| + |L i| + |displaced θ v i.castSucc| + |displaced θ v i.succ|
def commonBound (θ : ℝ) (v : Fin 14 → ℝ) (L : Fin 13 → ℝ) :=
  1+∑ i, allowance θ v L i

theorem common_pos (θ : ℝ) (v : Fin 14 → ℝ) (L : Fin 13 → ℝ) :
    1 ≤ commonBound θ v L := le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => by unfold allowance;positivity)

theorem current_ranges (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) (i : Fin 13) :
    ∀ᵐ p ∂indexed θ v i,
      |realStart θ v p| ≤ commonBound θ v L ∧
      |realStart θ v p - p.2| ≤ commonBound θ v L ∧
      |direction θ v T p| ≤ commonBound θ v L := by
  filter_upwards [label_values hm ha i] with p hp
  obtain ⟨hi,hx,hl,_⟩ := hp
  have hu : |realStart θ v p-phaseCenter θ i| < 0.20 := by
    rw [realStart,hi]
    exact (raised_band ht hv (Ioc_subset_Icc_self hx)).2
  have he : |realStart θ v p| ≤ 0.2+|phaseCenter θ i| := by
    linarith only [hu,abs_sub_abs_le_abs_sub (realStart θ v p) (phaseCenter θ i)]
  have hf : |T p.2| ≤ 0.33+|L i| := by
    linarith only [hl,abs_sub_abs_le_abs_sub (T p.2) (L i)]
  have hh : |p.2| ≤ |displaced θ v i.castSucc|+|displaced θ v i.succ| := by
    rw [abs_le]
    constructor
    · linarith [hx.1,neg_le_abs (displaced θ v i.castSucc),abs_nonneg (displaced θ v i.succ)]
    · linarith [hx.2,le_abs_self (displaced θ v i.succ),abs_nonneg (displaced θ v i.castSucc)]
  have hb : allowance θ v L i ≤ ∑ j, allowance θ v L j :=
    Finset.single_le_sum (f:=allowance θ v L) (fun _ _ => by unfold allowance;positivity)
      (Finset.mem_univ i)
  unfold commonBound
  unfold allowance at hb ⊢
  refine ⟨?_,(abs_sub _ _).trans ?_,(abs_sub _ _).trans ?_⟩ <;>
    linarith [abs_nonneg (L i),abs_nonneg (displaced θ v i.castSucc),
      abs_nonneg (displaced θ v i.succ)]

theorem path_data (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    Data (combined θ v) (realStart θ v) (direction θ v T) (commonBound θ v L) ∧
    Data (combined θ v) (fun p => realStart θ v p-p.2) (direction θ v T) (commonBound θ v L) := by
  have he := (start_continuous θ v).measurable
  have hd := direction_measurable θ v hm
  refine ⟨⟨combined_pos ht hv,common_pos _ _ _,he,hd,?_⟩,
    ⟨combined_pos ht hv,common_pos _ _ _,he.sub measurable_snd,hd,?_⟩⟩
  · rw [combined,←Measure.sum_fintype,Measure.ae_sum_iff]
    exact fun i => (current_ranges ht hv hm ha i).mono fun _ hx => ⟨hx.1,hx.2.2⟩
  · rw [combined,←Measure.sum_fintype,Measure.ae_sum_iff]
    exact fun i => (current_ranges ht hv hm ha i).mono fun _ hx => hx.2

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKFinalCurve -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

theorem actual_trial (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    Trial (combined θ v) (indexed θ v) (realStart θ v) (direction θ v T)
      (commonBound θ v L) (phaseCenter θ) centerRef L := by
  refine ⟨rfl,?_,fun j => (center_drift ht j).trans (by norm_num),center_sorted,
    fun j k h => (separated j k h).le,?_⟩
  · intro i
    exact ⟨indexed_pos ht hv i,common_pos _ _ _,(start_continuous θ v).measurable,
      direction_measurable θ v hm,
      (current_ranges ht hv hm ha i).mono fun _ hx => ⟨hx.1,hx.2.2⟩⟩
  intro i
  filter_upwards [label_values hm ha i] with p hp
  obtain ⟨hi,hx,hl,hr⟩ := hp
  rw [direction,add_sub_cancel,realStart,hi]
  exact ⟨(raised_band ht hv (Ioc_subset_Icc_self hx)).2.le,hl,hr⟩

def fixedF (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :=
  paymentCost (combined θ v) Prod.snd (realStart θ v) (direction θ v T) 0.04

def travelSq (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :=
  ∫ p, direction θ v T p^2 ∂combined θ v

theorem all_profile_curvature (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    ∀ a ∈ Icc (0:ℝ) 1, 0.08 * travelSq θ v T ≤ deriv (deriv (fixedF θ v T)) a := by
  obtain ⟨h,h'⟩ := path_data ht hv hm ha
  have hn : 0 ≤ travelSq θ v T := integral_nonneg fun x => sq_nonneg _
  have he := with_real_masses (X:=Prod.snd) (W:=Real.sqrt (travelSq θ v T))
    h h' (Real.sq_sqrt hn) (actual_trial ht hv hm ha)
    (t:=displaced θ v) (fun j => (cut_displacement ht hv j).trans (by norm_num))
    (mass_from_labels ht hv)
  rw [Real.sq_sqrt hn] at he
  exact he

theorem fixed_second_exists (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) (a : ℝ) :
    DifferentiableAt ℝ (fixedF θ v T) a ∧ DifferentiableAt ℝ (deriv (fixedF θ v T)) a := by
  obtain ⟨h,h'⟩ := path_data ht hv hm ha
  have he := segment_cost (X:=Prod.snd) h h' 0.04 a
  exact ⟨he.1.differentiableAt,he.2.differentiableAt⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathKLiteral -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

def whole (θ : ℝ) (v : Fin 14 → ℝ) (g : Fin 13 → ℝ → ℝ) :=
  ∑ i, ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, sourcePdf x*g i x
def onPath (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (a : ℝ) (i : Fin 13) (x : ℝ) :=
  raised θ v i x + a*(T x-raised θ v i x)
def weightedReceiver (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (a y : ℝ) :=
  whole θ v (fun i x => onPath θ v T a i x*gauss (y-onPath θ v T a i x)) /
    whole θ v (fun i x => gauss (y-onPath θ v T a i x))

def physicalF (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (a : ℝ) :=
  whole θ v (fun i x => 0.04*(onPath θ v T a i x-x)^2) +
    ∫ y, whole θ v (fun i x =>
      (onPath θ v T a i x-weightedReceiver θ v T a y)^2*gauss (y-onPath θ v T a i x))

theorem integral_labels (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {g : Label → ℝ} (hg : Integrable g (combined θ v)) (hm : Measurable g) :
    (∫ p, g p ∂combined θ v) = whole θ v (fun i x => g (i,x)) := by
  unfold combined at hg ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hg),whole]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [local_integral θ v i _ hm,intervalIntegral.integral_of_le (proper_interval ht hv i).le]
    rfl)

theorem test_labels {P Q : Label → ℝ} {R : ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h : Data (combined θ v) P Q R) {F : ℝ × ℝ → ℝ} (hf : Continuous F) :
    avg (combined θ v) P Q F =
    whole θ v (fun i x => F (position P Q (i,x))) :=
  integral_labels ht hv (average_integrable h hf) (hf.measurable.comp (h.first.prodMk h.second))

theorem receiver_formula (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) (a y : ℝ) :
    post (combined θ v) (realStart θ v) (direction θ v T) a y = weightedReceiver θ v T a y := by
  have h := (path_data ht hv hm ha).1
  rw [post,mass,test_labels ht hv h (F:=factor y 0 a) (by unfold factor bell atTime gauss;fun_prop),
    test_labels ht hv h (F:=bell y a) (by unfold bell atTime gauss;fun_prop)]
  simp only [factor,sub_zero,bell]
  rfl

theorem cost_formula (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    fixedF θ v T = physicalF θ v T := by
  obtain ⟨h,h'⟩ := path_data ht hv hm ha
  funext a
  unfold fixedF paymentCost penalty mmse physicalF
  congr 1
  · rw [test_labels ht hv h' (by unfold atTime;fun_prop)]
    congr 1
    funext i x
    simp only [atTime,position,direction,realStart,onPath]
    ring
  · apply integral_congr_ae
    filter_upwards with y
    rw [fit,receiver_formula ht hv hm ha,test_labels ht hv h
      (by unfold cost bell atTime gauss;fun_prop)]
    rfl

theorem v13_fixed_curvature (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) (a : ℝ) (ha' : a ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℝ (physicalF θ v T) a ∧ DifferentiableAt ℝ (deriv (physicalF θ v T)) a ∧
      0.08 * whole θ v (fun i x => (T x-raised θ v i x)^2) ≤
        deriv (deriv (physicalF θ v T)) a := by
  rw [←cost_formula ht hv hm ha]
  obtain ⟨h₁,h₂⟩ := fixed_second_exists ht hv hm ha a
  refine ⟨h₁,h₂,?_⟩
  have hh := all_profile_curvature ht hv hm ha a ha'
  have hi := test_labels ht hv (path_data ht hv hm ha).1
    (F:=fun p => p.2^2) (by fun_prop)
  change travelSq θ v T = _ at hi
  rw [hi] at hh
  exact hh

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def slopeZ (θ : ℝ) (i : Fin 13) (z : ℝ) :=
  ∑ k : Fin 11, arcSeries (coeffRow i k) (phaseVar θ)*((k.val:ℝ)*auxT k.val z)

theorem slope_derivative (θ : ℝ) (i : Fin 13) (z : ℝ) :
    HasDerivAt (cellSeries θ i) (slopeZ θ i z) z :=
  HasDerivAt.sum (u:=Finset.univ)
    (A:=fun k : Fin 11 => fun t => arcSeries (coeffRow i k) (phaseVar θ)*cheb k.val t)
    (fun k _ => (derivative_cheb k.val z).const_mul _)

theorem physical_slope (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (realSignal θ i) (slopeZ θ i (localZ θ i x)*(2/phaseLength θ i)) x := by
  have hd : HasDerivAt (localZ θ i) (2/phaseLength θ i) x := by
    simpa only [mul_one] using! (((((hasDerivAt_id' x).sub_const (phaseCut θ i.castSucc)).const_mul 2).div_const (phaseLength θ i)).sub_const 1)
  exact (slope_derivative θ i (localZ θ i x)).comp x hd

theorem estimate_mode (i : Fin 13) (k : Fin 11) {R z : ℝ} (hr : 1 ≤ R)
    (hb : ∀ j, j ≤ k.val → |cheb j z| ≤ R) (hs : |phaseVar θ| ≤ 1) :
    |arcSeries (coeffRow i k) (phaseVar θ)*((k.val:ℝ)*auxT k.val z)| ≤
      ((absRow (coeffRow i k):ℝ)*k.val^2)/arcScale*R := by
  rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ k.val from Nat.cast_nonneg _)]
  refine (mul_le_mul (real_coeff _ hs)
    (mul_le_mul_of_nonneg_left (aux_bound k.val hr hb) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (div_nonneg (Nat.cast_nonneg _) arith_scale.le)).trans_eq ?_
  ring

theorem extension_slope (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hx : x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ)) :
    |deriv (realSignal θ i) x| < 0.065 := by
  let z := localZ θ i x
  have hh : |z| ≤ 1.001 := (extension_size ht hv hx).trans (by norm_num)
  have hl := (lengths ht i).1
  have hl' : 0 < phaseLength θ i := by linarith
  have ha : |slopeZ θ i z| ≤ (oscillation i:ℝ)/arcScale*1.2 := by
    rw [slopeZ,Fin.sum_univ_succ,oscillation,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,mul_zero,zero_add]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 10 =>
      arcSeries (coeffRow i k.succ) (phaseVar θ)*((k.succ.val:ℝ)*auxT k.succ.val z))) ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact estimate_mode _ k.succ (by norm_num) (fun j hj => extended_range hh j (by omega))
      ((normalized_phase ht).trans (by norm_num))
  have he : (oscillation i:ℝ)*100 ≤ 15*arcScale := by exact_mod_cast (row_file i).2.1
  have hw : (oscillation i:ℝ)/arcScale ≤ 0.15 :=
    (div_le_iff₀ arith_scale).mpr (by linarith)
  rw [(physical_slope θ i x).deriv,abs_mul,abs_div,abs_of_pos hl',abs_of_pos (by norm_num : (0:ℝ)<2),
    ←mul_div_assoc,div_lt_iff₀ hl']
  unfold z at ha
  linarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZBounds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def coeff1 (θ : ℝ) (i : Fin 13) := arcSeries (coeffRow i 1) (phaseVar θ)

theorem coeff1_close (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |coeff1 θ i - (linearZ i:ℝ)/arcScale| ≤ 0.00000011 := by
  have he := arc_drift _ (normalized_phase ht) (linear_check i).1
  rw [series_zero] at he
  exact he

theorem coeff1_bounds (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    0.115 ≤ coeff1 θ i ∧ coeff1 θ i ≤ 0.137 := by
  have he : 116*(arcScale:ℝ) ≤ (linearZ i:ℝ)*1000 ∧
      (linearZ i:ℝ)*1000 ≤ 136*arcScale := by
    exact_mod_cast And.intro (linear_check i).2.1 (linear_check i).2.2.1
  have hlu : 0.116 ≤ (linearZ i:ℝ)/arcScale ∧ (linearZ i:ℝ)/arcScale ≤ 0.136 := by
    rw [le_div_iff₀ arith_scale,div_le_iff₀ arith_scale]
    constructor <;> linarith
  obtain ⟨ha,hb⟩ := abs_le.mp (coeff1_close ht i)
  constructor <;> linarith

theorem slope_rest (θ : ℝ) (i : Fin 13) (z : ℝ) :
    slopeZ θ i z-coeff1 θ i =
      ∑ k : Fin 9, arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*
        ((k.succ.succ.val:ℝ)*auxT k.succ.succ.val z) := by
  rw [slopeZ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.zero_add,Nat.cast_zero,Nat.cast_one,
    auxT,zero_mul,mul_zero,mul_one,zero_add]
  unfold coeff1
  rw [show (0:Fin 10).succ = 1 by rfl,add_sub_cancel_left]

theorem positive_slope (ht : |θ-pinned| ≤ 0.000000035) {z : ℝ} (hz : |z| ≤ 1) (i : Fin 13) :
    0.105 ≤ slopeZ θ i z ∧ slopeZ θ i z ≤ 0.147 := by
  have hp := arith_scale
  have hx : (quadratic i:ℝ)*100 ≤ arcScale := by exact_mod_cast (linear_check i).2.2.2.1
  have hh : (quadratic i:ℝ)/arcScale*1 ≤ 0.01 := by
    rw [mul_one,div_le_iff₀ hp];linarith
  have ha : |slopeZ θ i z-coeff1 θ i| ≤ (quadratic i:ℝ)/arcScale*1 := by
    rw [slope_rest,quadratic,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 9 =>
      arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*((k.succ.succ.val:ℝ)*auxT k.succ.succ.val z))) ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact estimate_mode _ k.succ.succ le_rfl (fun j _ => cheb_bounded j hz)
      ((normalized_phase ht).trans (by norm_num))
  obtain ⟨hl,hu⟩ := abs_le.mp (ha.trans hh)
  constructor <;> linarith [coeff1_bounds ht i]

theorem on_original (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    |localZ θ i x| ≤ 1 := by
  have hp : 0 < phaseLength θ i := (by norm_num : (0:ℝ)<6.58).trans (lengths ht i).1
  rw [localZ,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  unfold phaseLength
  constructor <;> linarith [hx.1,hx.2]

theorem slope_band (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    0.010 < deriv (realSignal θ i) x ∧ deriv (realSignal θ i) x < 0.060 := by
  have hh := positive_slope ht (on_original ht hx) i
  have hl := lengths ht i
  have hp : 0 < phaseLength θ i := by linarith
  rw [(physical_slope θ i x).deriv,←mul_div_assoc,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZAnchors_M -/
@[expose] public section

/-! ### V13EndPathZAnchors -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def anchored (j : Fin 14) (a b : ℤ) :=
  atIndex (arcColumns (initial j)) 0 = a ∧ atIndex (arcColumns (initial j)) 1 = b ∧
  ∀ k : Fin 19, atIndex (arcColumns (initial j)) (k.val+2) = 0

theorem anchor_rows :
    anchored 0 (-39520000000000000000000) 0 ∧
    anchored 7 2635699698814625328000 3200000000000000000 ∧
    anchored 13 39520000000000000000000 0 := by
  unfold anchored
  decide +kernel

theorem affine_cut {j : Fin 14} {a b : ℤ} (ha : anchored j a b) (θ : ℝ) :
    phaseCut θ j = ((a:ℝ) + b*phaseVar θ)/arcScale := by
  rw [phaseCut,arcSeries,Finset.sum_range_succ',Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun k hk => show
    (atIndex (arcColumns (initial j)) (k+1+1):ℝ)*cheb (k+1+1) (phaseVar θ) = 0 by
      rw [ha.2.2 ⟨k,Finset.mem_range.mp hk⟩,Int.cast_zero,zero_mul])]
  rw [ha.1,ha.2.1,cheb,cheb,mul_one,zero_add,add_comm]

theorem anchored_switches (θ : ℝ) :
    phaseCut θ 0 = -49.4 ∧ phaseCut θ 13 = 49.4 ∧ phaseCut θ 7 = θ := by
  rw [affine_cut anchor_rows.1,affine_cut anchor_rows.2.2,affine_cut anchor_rows.2.1]
  norm_num [arcScale,phaseVar,pinned]
  ring

theorem cut_radius (j : Fin 14) : |cutRef j| ≤ 49.4 := by
  have hn : ∀ k : Fin 14, |cutZ k| * 10 ≤ 494*(arcScale:ℤ) := by decide +kernel
  have hh : |(cutZ j:ℝ)| *10 ≤ 494*(arcScale:ℝ) := by exact_mod_cast hn j
  rw [cutRef,abs_div,abs_of_pos arith_scale,div_le_iff₀ arith_scale]
  linarith

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathZDeviation -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


theorem higher_residual (θ : ℝ) (i : Fin 13) (z : ℝ) :
    cellSeries θ i z-phaseCenter θ i-coeff1 θ i*z =
    ∑ k : Fin 9, arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*cheb k.succ.succ.val z := by
  rw [residual,Fin.sum_univ_succ,show (0:Fin 10).succ = 1 by rfl,
    show cheb (1:Fin 11).val z = z by rfl,coeff1,add_sub_cancel_left]

theorem residual_estimate (ht : |θ-pinned| ≤ 0.000000035) {z : ℝ} (hz : |z| ≤ 1) (i : Fin 13) :
    |cellSeries θ i z-phaseCenter θ i-coeff1 θ i*z| ≤ 0.003 := by
  have he : 1000*(restZ i:ℝ) ≤ 3*arcScale := by exact_mod_cast (linear_check i).2.2.2.2
  refine le_trans ?_ (show (restZ i:ℝ)/arcScale ≤ 0.003 by
    rw [div_le_iff₀ arith_scale];linarith)
  rw [higher_residual,restZ,Nat.cast_sum,Finset.sum_div]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 9 =>
    arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*cheb k.succ.succ.val z)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cheb_bounded _ hz)).trans
    (real_coeff _ ((normalized_phase ht).trans (by norm_num)))

def shift0 (θ : ℝ) (i : Fin 13) :=
  phaseCenter θ i-(phaseCut θ i.succ+phaseCut θ i.castSucc)/2
def shift1 (θ : ℝ) (i : Fin 13) := coeff1 θ i-phaseLength θ i/2

theorem departure_center (i : Fin 13) :
    |shift0 pinned i| + |shift1 pinned i| ≤ 4.54 := by
  have he : (|2*(central (coeffRow i 0):ℝ)-((cutZ i.succ:ℝ)+cutZ i.castSucc)|+
      |2*(linearZ i:ℝ)-((cutZ i.succ:ℝ)-cutZ i.castSucc)|)*1000 ≤ 9080*(arcScale:ℝ) := by
    exact_mod_cast displacement_check i
  have hp := arith_scale
  have hs : phaseVar pinned = 0 := by simp [phaseVar]
  have h0 : shift0 pinned i =
      (2*(central (coeffRow i 0):ℝ)-((cutZ i.succ:ℝ)+cutZ i.castSucc))/(2*arcScale) := by
    rw [shift0,phaseCenter,hs,series_zero,switch_zero,switch_zero,cutRef,cutRef]
    field_simp
    skip
  have h1 : shift1 pinned i =
      (2*(linearZ i:ℝ)-((cutZ i.succ:ℝ)-cutZ i.castSucc))/(2*arcScale) := by
    rw [shift1,coeff1,hs,series_zero,phaseLength,switch_zero,switch_zero,cutRef,cutRef,linearZ]
    field_simp
  rw [h0,h1,abs_div,abs_div,←add_div,abs_of_pos (by positivity : (0:ℝ)<2*arcScale),
    div_le_iff₀ (by positivity)]
  linarith

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathZExpansion -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {f : ℝ → ℝ} {B r : ℝ} {F : ℂ → ℂ}

theorem DiskBound.sum_series (h : DiskBound f F B) (hx : |x| ≤ 1.001) :
    HasSum (fun k => x^k*tcoeff F k) (f x) := by
  let R : NNReal := ⟨3.5,by norm_num⟩
  have hR : 0 < R := show (0:ℝ)<3.5 by norm_num
  have hp := DifferentiableOn.hasFPowerSeriesOnBall (R := R) h.diff hR
  have hx' : (x:ℂ) ∈ Metric.eball 0 (R:ENNReal) := by
    rw [Metric.mem_eball,edist_dist,ENNReal.ofReal_lt_coe_iff dist_nonneg,dist_zero_right,
      Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans_lt (by change (1.001:ℝ)<3.5;norm_num)
  have hs := Complex.hasSum_re (hp.hasSum hx')
  rw [zero_add,h.agrees x hx] at hs
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,
    ←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,tcoeff,R] using! hs


end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZWeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

def majT (r k : ℕ) := (2*r+1)^k
def majD (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => 2*majT r (k+1)+2*r*majD r (k+1)+majD r k
def majS (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => 4*majD r (k+1)+2*r*majS r (k+1)+majS r k

theorem T_major (hr : ‖z‖ ≤ r) (k : ℕ) : ‖Tdisk k z‖ ≤ (majT r k:ℝ) := by
  unfold majT
  push_cast
  apply Tweight (by simp)
  nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) r)]

theorem plus_norm {a b c : ℂ} {A B C : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hc : ‖c‖ ≤ C) : ‖a+b-c‖ ≤ A+B+C :=
  (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

theorem D_major (hr : ‖z‖ ≤ r) (k : ℕ) : ‖Ddisk k z‖ ≤ (majD r k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Ddisk,majD]
  | one => simp [Ddisk,majD]
  | more n ha hb =>
    rw [Ddisk,majD]
    push_cast
    refine plus_norm ?_ ?_ ha
    · rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (T_major hr _) (by norm_num)
    · rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hb
        (norm_nonneg _) (by positivity)

theorem S_major (hr : ‖z‖ ≤ r) (k : ℕ) : ‖Sdisk k z‖ ≤ (majS r k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Sdisk,majS]
  | one => simp [Sdisk,majS]
  | more n ha hb =>
    rw [Sdisk,majS]
    push_cast
    refine plus_norm ?_ ?_ ha
    · rw [norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (D_major hr _) (by norm_num)
    · rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hb
        (norm_nonneg _) (by positivity)

end Wits.Gaussian.V13.FixedPath
end
end
