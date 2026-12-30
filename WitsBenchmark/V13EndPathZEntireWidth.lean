/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathWGrid

public import WitsBenchmark.V13EndPathZConstants
public import WitsBenchmark.V13EndPathZDerivative

public import WitsBenchmark.V13EndPathZRemainder

/- Source module: V13EndPathZFactors -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def sourceW (t : Fin 14 → ℝ) (i : Fin 13) (z : ℝ) :=
  spanW t i/2*(unitFactor/5*sourceShape (pointW t i z))

theorem exponent_motion {a b : ℝ} (ha : |a| ≤ 49.4) (hb : |b-a| ≤ 0.00200011) :
    |-(b^2/50)- -(a^2/50)| ≤ 50*0.00200011/25 := by
  have hh : |b+a| ≤ 100 := by
    rw [show b+a = (b-a)+(a+a) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hb ((abs_add_le a a).trans
      (add_le_add ha ha))).trans (by norm_num))
  rw [show -(b^2/50)- -(a^2/50) = -((b-a)*(b+a))/50 by ring,abs_div,abs_neg,abs_mul]
  norm_num
  linarith only [mul_le_mul hb hh (abs_nonneg _) (by norm_num)]

theorem ratio_numeric {a b d : ℝ} (ha : 6.58 < a) (hb : |b-a| ≤ 2*0.00200011)
    (hd : |d| ≤ 50*0.00200011/25) :
    0.9953 < b/a*Real.exp d ∧ b/a*Real.exp d < 1.0047 := by
  have hp : (0:ℝ) < a := by linarith
  have hl : 1-2*0.00200011/6.58 ≤ b/a := by
    rw [le_div_iff₀ hp];linarith [(abs_le.mp hb).1]
  have hu : b/a ≤ 1+2*0.00200011/6.58 := by
    rw [div_le_iff₀ hp];linarith [(abs_le.mp hb).2]
  have hx : 1-50*0.00200011/25 ≤ Real.exp d := by
    linarith [(abs_le.mp hd).1,Real.add_one_le_exp d]
  have hy : Real.exp d ≤ 1/(1-50*0.00200011/25) :=
    (Real.exp_le_exp.mpr (abs_le.mp hd).2).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  exact ⟨lt_of_lt_of_le (by norm_num) (mul_le_mul hl hx (by norm_num)
    (le_trans (by norm_num) hl)),
    lt_of_le_of_lt (mul_le_mul hu hy (Real.exp_pos d).le (by norm_num)) (by norm_num)⟩

theorem exact_factor {t : Fin 14 → ℝ} (i : Fin 13) (z : ℝ) :
    sourceW t i z/sourceW cutRef i z = spanW t i/spanW cutRef i *
      Real.exp (-(pointW t i z^2/50)- -(pointW cutRef i z^2/50)) := by
  have hp := norm_pos
  have hl : 0 < spanW cutRef i := (by norm_num : (0:ℝ)<6.581).trans_le (width_center i).1
  unfold sourceW sourceShape
  rw [Real.exp_sub]
  field_simp

theorem source_ratio (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {z : ℝ} (hz : |z| ≤ 1) (i : Fin 13) :
    0.9953 < sourceW (displaced θ v) i z/sourceW cutRef i z ∧
    sourceW (displaced θ v) i z/sourceW cutRef i z < 1.0047 := by
  obtain ⟨h₁,h₂⟩ := lifted_motion ht hv hz i
  rw [exact_factor]
  exact ratio_numeric (lt_of_lt_of_le (by norm_num : (6.58:ℝ)<6.581)
    (width_center i).1) h₂ (exponent_motion (point_radius hz i) h₁)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZAnalyticSource -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def complexNode (t : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  ((spanW t i/2:ℝ):ℂ)*z+(((t i.succ+t i.castSucc)/2:ℝ):ℂ)
def complexSource (t : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  ((spanW t i/2*(unitFactor/5):ℝ):ℂ)*Complex.exp (-(complexNode t i z^2/50))

variable {t : Fin 14 → ℝ} {z : ℂ}

theorem node_imaginary (hl : 0 < spanW t i) (hu : spanW t i < 9.04) (hz : ‖z‖ ≤ 3.5) :
    |(complexNode t i z).im| ≤ 15.82 := by
  simp only [complexNode,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos (by positivity : 0<spanW t i/2)]
  exact (mul_le_mul (div_le_div_of_nonneg_right hu.le (by norm_num))
    ((Complex.abs_im_le_norm _).trans hz) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem complex_exponent (z : ℂ) (hz : |z.im| ≤ 15.82) :
    (-(z^2/50)).re ≤ 15.82^2/50 := by
  have hh := sq_le_sq.mpr (show |z.im| ≤ |(15.82:ℝ)| by
    rw [abs_of_pos (by norm_num : (0:ℝ)<15.82)];exact hz)
  rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    pow_two,Complex.mul_re]
  nlinarith only [hh,sq_nonneg z.re]

theorem source_on_disk (hl : 0 < spanW t i) (hu : spanW t i < 9.04) (hz : ‖z‖ ≤ 3.5) :
    ‖complexSource t i z‖ < 60 := by
  have hp := norm_pos
  rw [complexSource,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_exp]
  have hx := envelope_exp (complex_exponent _ (node_imaginary hl hu hz))
  exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hu.le (by norm_num))
    (div_le_div_of_nonneg_right density_limit (by norm_num)) (by positivity) (by norm_num))
    hx.le (by positivity) (by norm_num)).trans_lt (by norm_num)

theorem source_disk (hl : 0 < spanW t i) (hu : spanW t i < 9.04) :
    DiskBound (sourceW t i) (complexSource t i) 60 where
  diff := by
    unfold complexSource complexNode
    fun_prop
  bound := fun _ h => (source_on_disk hl hu h).le
  agrees := by
    intro x _
    have hh : complexNode t i x = ((pointW t i x:ℝ):ℂ) := by
      simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
    have hc : complexSource t i x = ((sourceW t i x:ℝ):ℂ) := by
      rw [complexSource,hh,sourceW,sourceShape,←mul_assoc]
      push_cast
      rfl
    rw [hc,Complex.ofReal_re]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZEntireWidth -/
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

def widthRest (i : Fin 13) := ∑ k ∈ Finset.range 20, (intervalRow i (k+1)).natAbs

theorem interval_origin :
    ∀ i, 658*(arcScale:ℤ) < 100*(intervalRow i 0-widthRest i) ∧
      100*(intervalRow i 0+widthRest i) < 904*(arcScale:ℤ) := by decide +kernel

theorem interval_formula (θ : ℝ) (i : Fin 13) : phaseLength θ i =
    (∑ j ∈ Finset.range 21, (intervalRow i j:ℝ)*cheb j (phaseVar θ))/arcScale := by
  simp only [phaseLength,phaseCut,arcSeries,intervalRow,indexCut,Int.cast_sub,
    sub_mul,Finset.sum_sub_distrib,sub_div]

theorem length_full (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    6.58 < phaseLength θ i ∧ phaseLength θ i < 9.04 := by
  have hs : |phaseVar θ| ≤ 1 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
    exact (div_le_one (by norm_num : (0:ℝ)<0.004)).mpr ht
  have he : |∑ j ∈ Finset.range 20, (intervalRow i (j+1):ℝ)*cheb (j+1) (phaseVar θ)| ≤
      (widthRest i:ℝ) := by
    rw [widthRest,Nat.cast_sum]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 20) (fun k => (intervalRow i (k+1):ℝ)*cheb (k+1) (phaseVar θ))) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (cheb_bounded _ hs)
  have hh : 658*(arcScale:ℝ) < 100*((intervalRow i 0:ℝ)-widthRest i) ∧
      100*((intervalRow i 0:ℝ)+widthRest i) < 904*(arcScale:ℝ) := by
    exact_mod_cast interval_origin i
  rw [interval_formula,Finset.sum_range_succ',cheb,mul_one,lt_div_iff₀ arith_scale,
    div_lt_iff₀ arith_scale]
  constructor <;> linarith [abs_le.mp he]

theorem disk_real (ht : |θ-pinned| ≤ 0.004) : ‖(θ:ℂ)-(pinned:ℂ)‖ ≤ 0.004 := by
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact ht

theorem physical_disk (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    DiskBound (sourceW (phaseCut θ) i) (complexSource (phaseCut θ) i) 60 :=
  source_disk ((by norm_num : (0:ℝ)<6.58).trans (length_full ht i).1) (length_full ht i).2

end Wits.Gaussian.V13.FixedPath
end
end
