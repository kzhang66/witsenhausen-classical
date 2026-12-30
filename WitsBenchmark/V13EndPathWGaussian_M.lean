/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathZWeights



public import WitsBenchmark.V13EndPathWGrid
public import WitsBenchmark.V13EndPathZEntireWidth
public import WitsBenchmark.V13EndPathZProfileBounds


/- Source module: V13EndPathZPhysical -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


theorem physical_coordinate (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (x : ℝ) :
    x = (phaseCut θ i.succ+phaseCut θ i.castSucc)/2 + phaseLength θ i/2*localZ θ i x := by
  have hp : 0 < phaseLength θ i := (by norm_num : (0:ℝ)<6.58).trans (lengths ht i).1
  rw [localZ]
  field_simp
  unfold phaseLength
  ring

theorem shift_drift (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |shift0 θ i-shift0 pinned i| ≤ 0.00000022 ∧
    |shift1 θ i-shift1 pinned i| ≤ 0.00000022 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (cut_drift ht i.succ)
  obtain ⟨hl',hu'⟩ := abs_le.mp (cut_drift ht i.castSucc)
  obtain ⟨ha,hb⟩ := abs_le.mp (center_drift ht i)
  obtain ⟨hc,hd⟩ := abs_le.mp (coeff1_close ht i)
  have hh : coeff1 pinned i = (linearZ i:ℝ)/arcScale := by
    rw [coeff1,phaseVar,sub_self,zero_div,series_zero];rfl
  unfold shift0 shift1 phaseLength
  rw [abs_le,abs_le,hh,center_zero,switch_zero,switch_zero]
  constructor <;> constructor <;> linarith

theorem shift_estimate (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |shift0 θ i| + |shift1 θ i| ≤ 4.541 := by
  obtain ⟨ha,hb⟩ := shift_drift ht i
  linarith [departure_center i,(abs_sub_abs_le_abs_sub (shift0 θ i) (shift0 pinned i)).trans ha,
    (abs_sub_abs_le_abs_sub (shift1 θ i) (shift1 pinned i)).trans hb]

theorem displacement (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    |realSignal θ i x-x| < 4.55 := by
  have hz := on_original ht hx
  have he : realSignal θ i x-x =
      (cellSeries θ i (localZ θ i x)-phaseCenter θ i-coeff1 θ i*localZ θ i x)+
      (shift0 θ i+shift1 θ i*localZ θ i x) := by
    unfold realSignal shift0 shift1
    linear_combination -(physical_coordinate ht i x)
  rw [he]
  refine (abs_add_le _ _).trans_lt ((add_le_add (residual_estimate ht hz i)
    (abs_add_le _ _)).trans_lt ?_)
  rw [abs_mul]
  linarith [shift_estimate ht i,mul_le_of_le_one_right (abs_nonneg (shift1 θ i)) hz]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZAmplitude -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


theorem amplitude_start (i : Fin 13) :
    |phaseCenter pinned i| ≤ 44.73 ∧ phaseCenter pinned 0 ≤ -44.72 ∧
    44.72 ≤ phaseCenter pinned 12 := by
  have h : |(central (coeffRow i 0):ℝ)| *100 ≤ 4473*(arcScale:ℝ) ∧
      4472*(arcScale:ℝ) ≤ -(central (coeffRow 0 0):ℝ)*100 ∧
      4472*(arcScale:ℝ) ≤ (central (coeffRow 12 0):ℝ)*100 := by
    exact_mod_cast And.intro (amplitude_check.1 i) amplitude_check.2
  unfold phaseCenter
  simp only [show phaseVar pinned = 0 by simp [phaseVar],series_zero,abs_div,
    abs_of_pos arith_scale,div_le_iff₀ arith_scale,le_div_iff₀ arith_scale]
  refine ⟨?_,?_,?_⟩ <;> linarith

def in_range (i : Fin 13) (u : ℝ) :=
  |u| < 44.99 ∧ (i = 0 → u < -44.01) ∧ (i = 12 → 44.01 < u)

theorem real_limits {u : ℝ} (ht : |θ-pinned| ≤ 0.000000035)
    (hu : |u-phaseCenter θ i| < 0.20) : in_range i u := by
  have hd := center_drift ht i
  rw [←center_zero] at hd
  have hd' := abs_le.mp hd
  have hu' := abs_lt.mp hu
  have hh := abs_le.mp (amplitude_start i).1
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,?_,?_⟩
  · linarith
  · linarith
  · intro h;subst i;linarith [(amplitude_start 0).2.1]
  · intro h;subst i;linarith [(amplitude_start 12).2.2]

theorem original_geometry (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    (6.58 < phaseLength θ i ∧ phaseLength θ i < 9.04) ∧
    in_range i (realSignal θ i x) ∧ |realSignal θ i x-x| < 4.55 ∧
    |realSignal θ i x-phaseCenter θ i| < 0.195 ∧
    0.010 < deriv (realSignal θ i) x ∧ deriv (realSignal θ i) x < 0.060 := by
  have hh : |realSignal θ i x-phaseCenter θ i| ≤ 0.168 :=
    profile_deviation ht ((on_original ht hx).trans (by norm_num)) i
  exact ⟨lengths ht i,real_limits ht (hh.trans_lt (by norm_num)),displacement ht hx,
    hh.trans_lt (by norm_num),slope_band ht hx⟩

theorem displaced_geometry (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hx : x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ)) :
    in_range i (realSignal θ i x) ∧ in_range i (raised θ v i x) :=
  ⟨real_limits ht ((raised_band ht hv hx).1.trans (by norm_num)),
    real_limits ht (raised_band ht hv hx).2⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWGaussian_M -/
@[expose] public section

/-! ### V13EndPathWGaussian -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {z τ : ℂ} {r : ℕ}

def complexPhi (z : ℂ) := (unitFactor:ℂ)*Complex.exp (-(z^2/2))

theorem exact_envelope (z : ℂ) :
    ‖complexPhi z‖ = gauss z.re * Real.exp (z.im^2/2) := by
  rw [complexPhi,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos norm_pos,
    Complex.norm_exp,gauss,mul_assoc,←Real.exp_add]
  have he : (-(z^2/2)).re = -(z.re^2/2)+z.im^2/2 := by
    rw [Complex.neg_re,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      pow_two,Complex.mul_re]
    ring
  rw [he]

theorem envelope_scale {d : ℝ} (hd : |d| ≤ 1.8) : Real.exp (d^2/2) < 5.2 := by
  have hh : d^2 ≤ 1.8^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<1.8)];exact hd)
  have he := Real.exp_le_exp.mpr (show d^2/2 ≤ 1+(100:ℕ)*0.0062 by
    push_cast;linarith)
  rw [Real.exp_add,Real.exp_nat_mul] at he
  refine he.trans_lt ((mul_le_mul Real.exp_one_lt_d9.le
    (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 100)
    (by positivity) (by norm_num)).trans_lt ?_)
  norm_num

theorem disk_signal (ht : |θ-pinned| ≤ 0.000000035) (hz : ‖z‖ ≤ 3.5) (i : Fin 13) :
    ‖signalDisk i θ z‖ ≤ 47 ∧ |(signalDisk i θ z).im| ≤ 1.8 := by
  have hh := (analytic_cell (disk_real (ht.trans (by norm_num))) hz i).1
  rw [indexU,original_extension] at hh
  change ‖signalDisk i θ z-(phaseCenter θ i:ℂ)‖ < 1.8 at hh
  have ha := center_drift ht i
  rw [←center_zero] at ha
  have hb : |phaseCenter θ i| ≤ 45 := by
    linarith [(abs_sub_abs_le_abs_sub (phaseCenter θ i) (phaseCenter pinned i)).trans ha,
      (amplitude_start i).1]
  constructor
  · have hd := norm_add_le (signalDisk i θ z-(phaseCenter θ i:ℂ)) (phaseCenter θ i:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hd
    linarith
  · have hd := (Complex.abs_im_le_norm _).trans hh.le
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hd

theorem phi_bound (hz : |z.im| ≤ 1.8) :
    ‖complexPhi z‖ ≤ gauss z.re*Real.exp (1.8^2/2) ∧ ‖complexPhi z‖ < 2.1 := by
  rw [exact_envelope]
  have hp : 0 < gauss z.re := mul_pos norm_pos (Real.exp_pos _)
  have hs : z.im^2 ≤ 1.8^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<1.8)];exact hz)
  have hh : gauss z.re ≤ 0.4 :=
    (mul_le_of_le_one_right norm_pos.le (Real.exp_le_one_iff.mpr
      (by exact neg_nonpos.mpr (by positivity)))).trans density_limit
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le,
    (mul_le_mul hh (envelope_scale hz).le (Real.exp_pos _).le (by norm_num)).trans_lt (by norm_num)⟩

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathWNearest -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


theorem near_node (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    x ∈ phaseCell θ i ∧ ∃ j, |x-nodePoint θ i j| ≤ 0.00904 := by
  have hw := (lengths ht i).2
  have hp := width_pos ht i
  have hh : phaseCut θ i.castSucc < phaseCut θ i.succ := sub_pos.mp hp
  have hm (j) := phase_point ht i (nodes_checked j).2.le
  rcases he with rfl | rfl
  · refine ⟨⟨le_rfl,hh.le⟩,0,?_⟩
    rw [nodePoint,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hm 0).1),(point_identity _ _ _).1]
    have hn := extreme_nodes.1
    rw [sub_neg_eq_add] at hn
    have hb := mul_le_mul_of_nonneg_left hn.le hp.le
    linarith
  · refine ⟨⟨hh.le,le_rfl⟩,47,?_⟩
    rw [nodePoint,abs_of_nonneg (sub_nonneg.mpr (hm 47).2),(point_identity _ _ _).2]
    have hb := mul_le_mul_of_nonneg_left extreme_nodes.2.le hp.le
    linarith

theorem same_cell_lip (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ phaseCell θ i) (hc : c ∈ phaseCell θ i) :
    |realSignal θ i x-realSignal θ i c| ≤ 0.060*|x-c| := by
  have hh (a) (ha : a ∈ phaseCell θ i) : ‖deriv (realSignal θ i) a‖ ≤ 0.060 := by
    have hg := slope_band ht ha
    rw [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < deriv (realSignal θ i) a)]
    exact hg.2.le
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun a _ => (physical_slope θ i a).differentiableAt) hh (convex_Icc _ _) hc hx

theorem cut_to_grid (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    ∃ j, |x-nodePoint θ i j| ≤ 0.00904 ∧
      |realSignal θ i x-nodeSignal θ i j| < 0.0006 ∧
      0.00658 < ruleCoeff j*(phaseLength θ i/2) := by
  obtain ⟨hx,j,hj⟩ := near_node ht i he
  refine ⟨j,hj,?_,grid_weight ht i j⟩
  unfold nodeSignal
  have hu : nodePoint θ i j ∈ phaseCell θ i := phase_point ht i (nodes_checked j).2.le
  exact (same_cell_lip ht hx hu).trans_lt (by linarith)

theorem cell_radius (ht : |θ-pinned| ≤ 0.000000035) (hx : x ∈ phaseCell θ i) : |x| < 50 := by
  have he (k) : |phaseCut θ k| < 50 := by
    linarith [(abs_sub_abs_le_abs_sub (phaseCut θ k) (cutRef k)).trans (cut_drift ht k),cut_radius k]
  exact abs_lt.mpr ⟨(abs_lt.mp (he _)).1.trans_le hx.1, hx.2.trans_lt (abs_lt.mp (he _)).2⟩

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathWRetain -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


theorem retain_one (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) (i : Fin 13) (j : Fin 48) :
    singleDensity θ y i j ≤ gridDensity θ y := by
  have hs := single_pos ht y
  exact le_trans (Finset.single_le_sum (f:=singleDensity θ y i) (fun k _ => (hs i k).le)
    (Finset.mem_univ j))
    (Finset.single_le_sum (f:=fun l => ∑ k, singleDensity θ y l k)
      (fun l _ => Finset.sum_nonneg fun k _ => (hs l k).le)
      (Finset.mem_univ i))

theorem grid_pos (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) : 0 < gridDensity θ y :=
  (single_pos ht y 0 0).trans_le (retain_one ht y 0 0)

theorem grid_amplitude (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    |nodeSignal θ i j| < 45 :=
  (original_geometry ht (phase_point ht i (nodes_checked j).2.le)).2.1.1.trans (by norm_num)

theorem grid_fit_range (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    |gridFit θ y| ≤ 45 := by
  rw [gridFit,abs_div,abs_of_pos (grid_pos ht y),div_le_iff₀ (grid_pos ht y)]
  rw [gridDensity,Finset.mul_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => ∑ j, singleDensity θ y i j*nodeSignal θ i j)) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => singleDensity θ y i j*nodeSignal θ i j)) ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_pos (single_pos ht y i j),mul_comm]
  exact mul_le_mul_of_nonneg_right (grid_amplitude ht i j).le (single_pos ht y i j).le

theorem factor_exponents {d a : ℝ} (hx : |x| ≤ 50) (hc : |c| ≤ 50)
    (h₁ : |x-c| ≤ 0.00904) (hu : |u| ≤ 45) (ha : |a| ≤ 45)
    (h₂ : |u-a| ≤ 0.0006) (hy : |y| ≤ 60) (hd : d = (c^2-x^2)/50+((y-a)^2-(y-u)^2)/2) :
    d ≤ 0.1 := by
  have he : |c+x| ≤ 100 := (abs_add_le _ _).trans ((add_le_add hc hx).trans (by norm_num))
  have hw : |y-a+(y-u)| ≤ 210 := (abs_add_le _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add hy ha))
      ((abs_sub _ _).trans (add_le_add hy hu))).trans (by norm_num))
  have h₃ : |(x-c)*(c+x)| ≤ 0.00904*100 := by
    rw [abs_mul];exact mul_le_mul h₁ he (abs_nonneg _) (by norm_num)
  have h₄ : |(u-a)*(y-a+(y-u))| ≤ 0.0006*210 := by
    rw [abs_mul];exact mul_le_mul h₂ hw (abs_nonneg _) (by norm_num)
  linarith only [hd,(abs_le.mp h₃).1,(abs_le.mp h₄).2]

end Wits.Gaussian.V13.FixedPath
end
end
end
