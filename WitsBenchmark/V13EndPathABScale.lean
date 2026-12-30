/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast
public import WitsBenchmark.V13EndPathZRemainder











public import WitsBenchmark.V13EndPathAASample_T

/- Source module: V13EndPathABValues_M -/
@[expose] public section

/-! ### V13EndPathABValues -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def phaseZoom : ℝ := 0.000030625
def phaseRatio : ℝ := 0.00000875
def Taylor7c (F : ℂ → ℂ) (n : ℕ) := phaseZoom^n*tcoeff F n
def Tvalue (F : ℂ → ℂ) (n : ℕ) (r : ℝ) := Taylor7c F n*r^n
def Trate (F : ℂ → ℂ) (n : ℕ) (r : ℝ) := Taylor7c F n*(n*r^(n-1))
def fineRow (f : ℝ → ℝ) (r : ℝ) := f (phaseZoom*r)

theorem bound_Tc (h : DiskBound f F (10^8)) (n : ℕ) :
    |Taylor7c F n| ≤ 10^8*phaseRatio^n := by
  rw [Taylor7c,abs_mul,abs_pow,abs_of_pos (by norm_num [phaseZoom] : 0 < phaseZoom)]
  refine (mul_le_mul_of_nonneg_left (h.coefficient n) (by unfold phaseZoom;positivity)).trans ?_
  rw [mul_left_comm,←mul_pow,show phaseZoom*(3.5:ℝ)⁻¹ = phaseRatio by norm_num [phaseZoom,phaseRatio]]

theorem phase_series (h : DiskBound f F (10^8)) (hr : |r| ≤ 2) :
    HasSum (fun n => Tvalue F n r) (fineRow f r) := by
  have hx : |phaseZoom*r| ≤ 1.001 := by
    rw [phaseZoom,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.000030625)]
    linarith
  have hh := h.sum_series hx
  have he : (fun n => Tvalue F n r) = fun n => (phaseZoom*r)^n*tcoeff F n := by
    funext n
    rw [Tvalue,Taylor7c,mul_pow]
    ring
  rw [he];exact hh

theorem fine_value_tail (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    |fineRow f r-∑ n ∈ Finset.range 7, Tvalue F n r| < 1/10^26 := by
  have hx : |phaseZoom*r| ≤ phaseZoom := by
    rw [abs_mul,abs_of_pos (by norm_num [phaseZoom] : 0 < phaseZoom)]
    exact mul_le_of_le_one_right (by norm_num [phaseZoom]) hr
  have he : ∑ n ∈ Finset.range 7, Tvalue F n r = truncW F 7 (phaseZoom*r) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Tvalue,Taylor7c,mul_pow]
    ring
  rw [he,fineRow]
  exact (series_tail h hx (by norm_num [phaseZoom]) 7).trans_lt (by norm_num [phaseZoom])

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathABVandermonde -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def inverse80 : Fin 7 → Fin 7 → ℤ := ![
  ![0, 0, 0, 80, 0, 0, 0],
  ![-4, 36, -180, 0, 180, -36, 4],
  ![4, -54, 540, -980, 540, -54, 4],
  ![45, -360, 585, 0, -585, 360, -45],
  ![-45, 540, -1755, 2520, -1755, 540, -45],
  ![-81, 324, -405, 0, 405, -324, 81],
  ![81, -486, 1215, -1620, 1215, -486, 81]]
def sample7 (i : Fin 7) : ℝ := ((i.val:ℝ)-3)/3
def inverse7 (i j : Fin 7) : ℝ := (inverse80 i j:ℝ)/80
def poly7 (p : Fin 7 → ℝ) (r : ℝ) : ℝ := ∑ j, p j*r^j.val
def solve7 (y : Fin 7 → ℝ) (i : Fin 7) := ∑ k, inverse7 i k*y k

theorem inverse_all : (∀ i j : Fin 7, (∑ k : Fin 7,
    inverse80 i k*((k.val:ℤ)-3)^j.val) = if i=j then (80:ℤ)*3^j.val else 0) ∧
    (∀ i : Fin 7, (∑ k : Fin 7, |inverse80 i k|) ≤ 80*90) := by
  decide +kernel

theorem sample_radius (i : Fin 7) : |sample7 i| ≤ 1 := by
  have h : (i.val:ℝ) ≤ 6 := by exact_mod_cast (show i.val ≤ 6 by omega)
  rw [sample7,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

theorem inverse_formula (i j : Fin 7) :
    ∑ k, inverse7 i k*(sample7 k)^j.val = if i=j then 1 else 0 := by
  have h : (∑ k : Fin 7, (inverse80 i k:ℝ)*((k.val:ℝ)-3)^j.val) =
      if i=j then (80:ℝ)*3^j.val else 0 := by exact_mod_cast inverse_all.1 i j
  simp only [inverse7,sample7,div_pow,div_mul_div_comm,←Finset.sum_div,h]
  split
  · exact div_self (by positivity)
  exact zero_div _

theorem inverse_bound (i : Fin 7) : ∑ j, |inverse7 i j| < 150 := by
  have h : ∑ k, |(inverse80 i k:ℝ)| ≤ 80*90 := by exact_mod_cast inverse_all.2 i
  simp only [inverse7,abs_div,abs_of_pos (by norm_num : (0:ℝ)<80),←Finset.sum_div]
  linarith only [h]

theorem retrieve7 (p : Fin 7 → ℝ) : solve7 (fun i => poly7 p (sample7 i)) = p := by
  funext i
  simp only [solve7,poly7,Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ j, p j*(∑ k, inverse7 i k*sample7 k^j.val)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp [inverse_formula]

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathABInterpolation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def V7 : Matrix (Fin 7) (Fin 7) ℝ := fun i j => sample7 i^j.val
def W7 : Matrix (Fin 7) (Fin 7) ℝ := inverse7

theorem seven_inverse : W7*V7 = 1 ∧ V7*W7 = 1 := by
  have hh : W7*V7 = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact inverse_formula _ _
  exact ⟨hh,mul_eq_one_comm.mp hh⟩

theorem exact_interpolation (y : Fin 7 → ℝ) (i : Fin 7) :
    poly7 (solve7 y) (sample7 i) = y i := by
  have hh : V7.mulVec (W7.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec,seven_inverse.2,Matrix.one_mulVec]
  refine Eq.trans ?_ (congrFun hh i)
  change (∑ j, solve7 y j * (sample7 i)^j.val) = ∑ j, (sample7 i)^j.val * solve7 y j
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

theorem solve7_stability (he : 0 ≤ e) (hy : ∀ j, |y j-poly7 p (sample7 j)| ≤ e)
    (i : Fin 7) : |solve7 y i-p i| ≤ 150*e := by
  have hh := congrFun (retrieve7 p) i
  change solve7 _ i = p i at hh
  rw [←hh,solve7,solve7,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (inverse_bound i).le he)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hy _) (abs_nonneg _)

theorem poly7_control (hp : ∀ j, |p j-q j| ≤ e) (hr : |r| ≤ 1) :
    |poly7 p r-poly7 q r| ≤ 7*e := by
  rw [poly7,poly7,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _ : Fin 7, e) ?_ (by simp))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←sub_mul,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)).trans (hp _)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABRemainder -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

theorem Tvalue_diff (F : ℂ → ℂ) (n : ℕ) (r : ℝ) : HasDerivAt (Tvalue F n) (Trate F n r) r := by
  simpa only [mul_one] using! (((hasDerivAt_id' r).pow n).const_mul (Taylor7c F n))

theorem dyadic_count (k : ℕ) : ((k:ℝ)+7) ≤ 7*2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,Nat.cast_nonneg (α:=ℝ) k]

theorem tail_major (h : DiskBound f F (10^8)) (k : ℕ) (hr : |r| ≤ 2) :
    ‖Trate F (k+7) r‖ ≤ (10^8*phaseRatio^7*7*2^6)*(4*phaseRatio)^k := by
  have hb := bound_Tc h (k+7)
  have hn : ((k+7:ℕ):ℝ) ≤ 7*2^k := by simpa using dyadic_count k
  rw [Trate,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k+7))]
  have hp : 0 < phaseRatio := by norm_num [phaseRatio]
  refine (mul_le_mul hb (mul_le_mul hn (pow_le_pow_left₀ (abs_nonneg _) hr _)
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [show k+7-1=k+6 by omega,pow_add,pow_add,mul_pow]
  exact le_of_eq (by rw [show (4:ℝ)^k = 2^k*2^k by rw [←mul_pow];norm_num];ring)

theorem fine_major (h : DiskBound f F (10^8)) (k : ℕ) (hr : |r| ≤ 1) :
    ‖Trate F (k+7) r‖ ≤ (10^8*phaseRatio^7*7)*(2*phaseRatio)^k := by
  have hb := bound_Tc h (k+7)
  have hn : ((k+7:ℕ):ℝ) ≤ 7*2^k := by simpa using dyadic_count k
  rw [Trate,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k+7))]
  have hp : 0 < phaseRatio := by norm_num [phaseRatio]
  refine (mul_le_mul hb ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hr)).trans hn)
    (by positivity) (by positivity)).trans ?_
  rw [pow_add,mul_pow]
  exact le_of_eq (by ring)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABDerivative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def tailRate (F : ℂ → ℂ) (r : ℝ) := ∑' k, Trate F (k+7) r
def coef7 (F : ℂ → ℂ) (j : Fin 7) := Taylor7c F j.val
def dpoly7 (p : Fin 7 → ℝ) (r : ℝ) := ∑ j, p j*((j.val:ℝ)*r^(j.val-1))

theorem phase_tail_rate (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    HasDerivAt (fun x => fineRow f x-poly7 (coef7 F) x) (tailRate F r) r := by
  let g := fun k => Tvalue F (k+7)
  let dg := fun k => Trate F (k+7)
  have ht : r ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [(abs_le.mp hr).1],by linarith [(abs_le.mp hr).2]⟩
  have hd (x) (hx : x ∈ Ioo (-2:ℝ) 2) : |x| ≤ 2 := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
  have hs (x) (hx : x ∈ Ioo (-2:ℝ) 2) :
      HasSum (fun k => g k x) (fineRow f x-poly7 (coef7 F) x) := by
    have hh := (hasSum_nat_add_iff' 7).mpr (phase_series h (hd x hx))
    rw [←Fin.sum_univ_eq_sum_range] at hh
    exact hh
  have hm := (hasSum_geometric_of_lt_one (by norm_num [phaseRatio] : 0 ≤ 4*phaseRatio)
    (by norm_num [phaseRatio])).mul_left (10^8*phaseRatio^7*7*2^6)
  have he := hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=dg) hm.summable
    isOpen_Ioo isPreconnected_Ioo (fun k y _ => Tvalue_diff F (k+7) y)
    (fun k y hy => tail_major h k (hd y hy)) ht (hs r ht).summable ht
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact (hs x hx).tsum_eq.symm

theorem rate_size (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    |tailRate F r| < 1/10^25 := by
  have hm := (hasSum_geometric_of_lt_one (by norm_num [phaseRatio] : 0 ≤ 2*phaseRatio)
    (by norm_num [phaseRatio])).mul_left (10^8*phaseRatio^7*7)
  have hs := Summable.of_norm_bounded hm.summable (fun k => fine_major h k hr)
  rw [←Real.norm_eq_abs]
  exact (hs.hasSum.norm_le_of_bounded hm (fun k => fine_major h k hr)).trans_lt
    (by norm_num [phaseRatio])

theorem poly7_diff (p : Fin 7 → ℝ) (r : ℝ) : HasDerivAt (poly7 p) (dpoly7 p r) r := by
  refine HasDerivAt.fun_sum (A:=fun j : Fin 7 => fun t : ℝ => p j*t^j.val) fun j _ => ?_
  simpa only [mul_one] using (((hasDerivAt_id' r).fun_pow j.val).const_mul (p j))

theorem fine_deriv_tail (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    |deriv (fineRow f) r-dpoly7 (coef7 F) r| < 1/10^25 := by
  have hh := (phase_tail_rate h hr).fun_add (poly7_diff (coef7 F) r)
  simp only [sub_add_cancel] at hh
  rw [hh.deriv,add_sub_cancel_right]
  exact rate_size h hr

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABStability -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def sampleError7 (f : ℝ → ℝ) (y : Fin 7 → ℝ) (e : ℝ) : Prop :=
  ∀ j, |y j-fineRow f (sample7 j)| ≤ e

theorem value_at_r (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    |fineRow f r-poly7 (coef7 F) r| < 1/10^26 := by
  have hh := fine_value_tail h hr
  rw [←Fin.sum_univ_eq_sum_range] at hh
  exact hh

theorem derivative_control (hp : ∀ j, |p j-q j| ≤ e) (hr : |r| ≤ 1) :
    |dpoly7 p r-dpoly7 q r| ≤ 7*(6*e) := by
  rw [dpoly7,dpoly7,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _ : Fin 7, 6*e) ?_ (by simp))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←sub_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j.val),abs_pow,mul_comm (6:ℝ)]
  have hn : (j.val:ℝ) ≤ 6 := by exact_mod_cast (show j.val ≤ 6 by omega)
  exact mul_le_mul (hp j) ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hr)).trans hn) (by positivity) ((abs_nonneg _).trans (hp j))

theorem solved_coeff (h : DiskBound f F (10^8)) (hy : sampleError7 f y e) (i : Fin 7) :
    |solve7 y i-coef7 F i| ≤ 150*(e+1/10^26) := by
  have he := (abs_nonneg _).trans (hy 0)
  exact solve7_stability (by positivity) (fun j =>
    (abs_sub_le _ (fineRow f (sample7 j)) _).trans
      (add_le_add (hy j) (value_at_r h (sample_radius j)).le)) i

theorem row_allowance (h : DiskBound f F (10^8)) (hy : sampleError7 f y (1/10^24))
    (hr : |r| ≤ 1) : |fineRow f r-poly7 (solve7 y) r| < 4/10^20 := by
  have hh := poly7_control (solved_coeff h hy) hr
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ (poly7 (coef7 F) r) _).trans_lt
    ((add_le_add (value_at_r h hr).le hh).trans_lt (by norm_num))

theorem force_allowance (h : DiskBound f F (10^8)) (hy : sampleError7 f y (1/10^21))
    (hr : |r| ≤ 1) : |deriv (fineRow f) r-dpoly7 (solve7 y) r| < 1/10^16 := by
  have hh := derivative_control (solved_coeff h hy) hr
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ (dpoly7 (coef7 F) r) _).trans_lt
    ((add_le_add (fine_deriv_tail h hr).le hh).trans_lt (by norm_num))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathABScale -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def sweep (r : ℝ) := pinned+0.000000035*r
def unscale (θ : ℝ) := (θ-pinned)/0.000000035
def centerRow (g : ℝ → ℝ) (x : ℝ) := g (pinned+(0.004/3.5)*x)
def PhaseDisk (g : ℝ → ℝ) := ∃ F, DiskBound (centerRow g) F (10^8)
def amplitude7 (p : Fin 7 → ℝ) := (∑ j, |p j|)+4/10^20
def phaseSamples (g : ℝ → ℤ) (j : Fin 7) := val430 (g (sweep (sample7 j)))
def phaseCap (g : ℝ → ℤ) := amplitude7 (solve7 (phaseSamples g))

theorem sweep_center (g : ℝ → ℝ) : fineRow (centerRow g) = fun r => g (sweep r) := by
  funext r
  rw [fineRow,centerRow,sweep,phaseZoom]
  congr 1
  ring

theorem sweep_range (hr : |r| ≤ 1) : |sweep r-pinned| ≤ 0.000000035 := by
  rw [sweep,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.000000035)]
  exact mul_le_of_le_one_right (by norm_num) hr

theorem sweep_back (ht : |θ-pinned| ≤ 0.000000035) :
    |unscale θ| ≤ 1 ∧ sweep (unscale θ) = θ := by
  rw [unscale,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.000000035),div_le_one (by norm_num),sweep]
  exact ⟨ht,by ring⟩

theorem phaseCap_pos (g : ℝ → ℤ) : 0 ≤ phaseCap g := by
  unfold phaseCap amplitude7
  positivity

theorem cap_valid {g : ℝ → ℝ} {w : ℝ → ℤ}
    (h : PhaseDisk g) (ha : ∀ θ, |θ-pinned| ≤ 0.000000035 → |val430 (w θ)-g θ| < 1/10^24)
    (ht : |θ-pinned| ≤ 0.000000035) : |g θ| ≤ phaseCap w := by
  obtain ⟨F,hF⟩ := h
  have hy : sampleError7 (centerRow g) (phaseSamples w) (1/10^24) := by
    intro j
    rw [sweep_center]
    exact (ha _ (sweep_range (sample_radius j))).le
  obtain ⟨hr,he⟩ := sweep_back ht
  have he' := row_allowance hF hy hr
  simp only [sweep_center,he] at he'
  have hh : |poly7 (solve7 (phaseSamples w)) (unscale θ)| ≤ ∑ j, |solve7 (phaseSamples w) j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)
  unfold phaseCap amplitude7
  linarith only [he',hh,abs_sub_abs_le_abs_sub (g θ)
    (poly7 (solve7 (phaseSamples w)) (unscale θ))]

end Wits.Gaussian.V13.FixedPath
end
end
