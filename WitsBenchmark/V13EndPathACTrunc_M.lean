/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathWRefit
public import WitsBenchmark.V13EndPathWBody
public import Wits.Central

public import WitsBenchmark.V14PhaseMovedNodes


public import Wits.Central
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast
public import WitsBenchmark.V13EndPathWEnvelope

public import WitsBenchmark.V13EndPathABScale
public import WitsBenchmark.V13EndPathABBand
public import WitsBenchmark.V13EndPathWTotals

/- Source module: V13EndPathWDerivatives_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


def velX (θ : ℝ) (i : Fin 13) (x : ℝ) := (nodeRate i θ x).re
def velL (θ : ℝ) (i : Fin 13) := (lengthRate i θ).re
def velU (θ : ℝ) (i : Fin 13) (x : ℝ) := (velocityDisk i θ x).re

theorem dx_phase (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => pointW (phaseCut t) i x) (velX θ i x) θ := by
  have hn := (disk_derivatives i θ x).2.2.1.real_of_complex
  have he (t : ℝ) : diskNode i t x = ((pointW (phaseCut t) i x:ℝ):ℂ) := by
    rw [diskNode,node_extension]
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  simpa only [he,Complex.ofReal_re,velX] using hn

theorem dl_phase (θ : ℝ) (i : Fin 13) :
    HasDerivAt (fun t => phaseLength t i) (velL θ i) θ := by
  have hn := (disk_derivatives i θ 0).1.real_of_complex
  simpa only [diskLength,length_extension,Complex.ofReal_re,velL] using hn

theorem du_phase (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => cellSeries t i x) (velU θ i x) θ := by
  have hn := (signal_calculus i θ x).1.real_of_complex
  simpa only [profile_extension,Complex.ofReal_re,velU] using hn

theorem velocity_limits (ht : |θ-pinned| ≤ 0.000000035) (hx : |x| ≤ 1) (i : Fin 13) :
    |velX θ i x| < 1.34 ∧ |velL θ i| < 1.34 ∧ |velU θ i x| < 1.39 := by
  have hh := disk_real (ht.trans (by norm_num))
  exact ⟨(Complex.abs_re_le_norm _).trans_lt (node_real_bound (g:=phaseD θ)
    (fun j => (switch_control hh j).1) hx i),
    (Complex.abs_re_le_norm _).trans_lt (span_control hh i).1,
    (Complex.abs_re_le_norm _).trans_lt (analytic_velocity hh hx i).1⟩

theorem node_velocity (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    HasDerivAt (fun t => nodeSignal t i j) (velU θ i (ruleNode j)) θ := by
  refine (du_phase θ i (ruleNode j)).congr_of_eventuallyEq ?_
  have hi : ∀ᶠ t in 𝓝 θ, 0 < phaseLength t i :=
    (dl_phase θ i).continuousAt.eventually (lt_mem_nhds (width_pos ht i))
  filter_upwards [hi] with t hh
  rw [nodeSignal,nodePoint,realSignal,localZ,(point_identity t i _).1]
  congr 1
  field_simp; ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACBounds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def phaseOk (τ : ℂ) := ‖τ-(pinned:ℂ)‖ ≤ 0.004

theorem phase_origin : |pinned-pinned| ≤ 0.000000035 := by norm_num

theorem diskNode_real (i : Fin 13) (θ x : ℝ) :
    diskNode i θ x = ((pointW (phaseCut θ) i x:ℝ):ℂ) := by
  rw [diskNode,node_extension]
  simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]

theorem small_motion {a : ℝ} (ha : ‖Z-(a:ℂ)‖ ≤ b) (hh : |a| ≤ r) :
    ‖Z‖ ≤ b+r ∧ |Z.re| ≤ b+r ∧ |Z.im| ≤ b := by
  have hz := (norm_sub_norm_le Z (a:ℂ)).trans ha
  rw [Complex.norm_real,Real.norm_eq_abs] at hz
  have hZ : ‖Z‖ ≤ b+r := by linarith only [hz,hh]
  have hi := (Complex.abs_im_le_norm (Z-a)).trans ha
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  exact ⟨hZ,(Complex.abs_re_le_norm Z).trans hZ,hi⟩

theorem phase_node_bounds (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖diskNode i τ x‖ ≤ 50 ∧ |(diskNode i τ x).im| ≤ 0.00536 ∧
    ‖signalDisk i τ x‖ ≤ 45 ∧ |(signalDisk i τ x).im| ≤ 0.00556 ∧
    ‖diskLength i τ-(phaseLength pinned i:ℂ)‖ ≤ 0.00536 := by
  obtain ⟨hn,hl,hs⟩ := phase_changes ht hx i
  rw [diskNode_real,funext switch_zero] at hn
  have hh := phase_point phase_origin i hx
  have hg := (original_geometry phase_origin hh).2.1.1
  rw [from_cell phase_origin] at hg
  rw [profile_extension] at hs
  have h1 := small_motion hn (point_radius hx i)
  have h2 := small_motion hs hg.le
  unfold phaseOk at ht
  have he : diskLength i pinned = (phaseLength pinned i:ℂ) := length_extension _ _
  rw [he] at hl
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [ht,h1.1,h1.2.2,h2.1,h2.2.2,hl]

theorem length_disk_bound (ht : phaseOk τ) (i : Fin 13) :
    6.57 ≤ ‖diskLength i τ‖ ∧ ‖diskLength i τ‖ ≤ 9.05 := by
  have h := (phase_node_bounds ht (by norm_num : |(0:ℝ)| ≤ 1) i).2.2.2.2
  have hb := (abs_norm_sub_norm_le _ _).trans h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (width_pos phase_origin i)] at hb
  constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (lengths phase_origin i).1,(lengths phase_origin i).2]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACAngle -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def cExponent (X U : ℂ) (y : ℝ) :=
  -(X^2/50) + -(((y:ℂ)-U)^2/2)

theorem im_exponent (X U : ℂ) (y : ℝ) :
    (cExponent X U y).im = -(X.re*X.im)/25 + (y-U.re)*U.im := by
  rw [cExponent,Complex.add_im,Complex.neg_im,Complex.neg_im,
    show (50:ℂ)=((50:ℝ):ℂ) by norm_num,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
    Complex.div_ofReal_im,Complex.div_ofReal_im,pow_two,pow_two,Complex.mul_im,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem phase_im (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    |(cExponent (diskNode i τ x) (signalDisk i τ x) y).im| ≤ 0.595 := by
  obtain ⟨h1,h2,h3,h4,_⟩ := phase_node_bounds ht hx i
  rw [im_exponent]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25)]
  have hb := mul_le_mul ((Complex.abs_re_le_norm _).trans h1) h2 (abs_nonneg _) (by norm_num)
  have hd := mul_le_mul ((abs_sub y _).trans (add_le_add hy ((Complex.abs_re_le_norm _).trans h3)))
    h4 (abs_nonneg _) (by norm_num)
  linarith only [hb,hd]

theorem cos_ceiling : Real.cos 0.61 < 0.8205 := by
  have hh := (abs_le.mp (Real.sin_bound (show |(0.305:ℝ)| ≤ 1 by
    rw [abs_of_pos (by norm_num : (0:ℝ)<0.305)];norm_num))).1
  rw [abs_of_pos (by norm_num : (0:ℝ)<0.305)] at hh
  rw [show (0.61:ℝ)=2*0.305 by norm_num,Real.cos_two_mul]
  have hs := Real.sin_sq_add_cos_sq 0.305
  nlinarith only [hh,hs]

theorem arg_sufficient (h : 0.8205*‖Z‖ ≤ Z.re) : |Z.arg| < 0.61 := by
  by_cases hz : Z = 0
  · rw [hz,Complex.arg_zero,abs_zero];norm_num
  have hp := norm_pos_iff.mpr hz
  have hh : 0.8205 ≤ Real.cos |Z.arg| := by
    rw [Real.cos_abs,Complex.cos_arg hz]
    exact (le_div_iff₀ hp).mpr h
  by_contra! hn
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤0.61)
    (Complex.abs_arg_le_pi Z) hn
  linarith only [hh,he,cos_ceiling]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADJets -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def argX (θ : ℝ) (i : Fin 13) := pointW (phaseCut θ) i
def argV (θ : ℝ) (i : Fin 13) (x : ℝ) := (nodeRate i θ x).re
def argD (θ : ℝ) (i : Fin 13) (x : ℝ) := (velocityDisk i θ x).re
def argZ (θ : ℝ) (i : Fin 13) (x : ℝ) := (slopeDisk i θ x).re
def argL (θ : ℝ) (i : Fin 13) := (lengthRate i θ).re
def argB (θ : ℝ) (j : Fin 14) := (phaseOp (indexCut j) (phaseD θ)).re
def argE (θ : ℝ) (i : Fin 13) (x : ℝ) := (ell i θ x).re
def argW (θ : ℝ) (i : Fin 13) := sourceW (phaseCut θ) i

theorem argU_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => cellSeries t i x) (argD θ i x) θ := by
  simpa only [profile_extension,Complex.ofReal_re,argD] using
    (signal_calculus i θ x).1.real_of_complex

theorem argZ_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (cellSeries θ i) (argZ θ i x) x := by
  simpa only [profile_extension,Complex.ofReal_re,argZ] using
    (signal_calculus i θ x).2.2.1.real_of_complex

theorem argX_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argX t i x) (argV θ i x) θ := by
  simpa only [diskNode_real,Complex.ofReal_re,argX,argV] using
    (disk_derivatives i θ x).2.2.1.real_of_complex

theorem argL_diff (θ : ℝ) (i : Fin 13) :
    HasDerivAt (fun t => phaseLength t i) (argL θ i) θ := by
  simpa only [diskLength,length_extension,Complex.ofReal_re,argL] using
    (disk_derivatives i θ 0).1.real_of_complex

theorem argB_diff (θ : ℝ) (j : Fin 14) :
    HasDerivAt (fun t => phaseCut t j) (argB θ j) θ := by
  simpa only [phaseCut,indexCut,original_extension,Complex.ofReal_re,argB] using
    (phaseOp_diff (g:=phaseT) (indexCut j) (ph_first θ)).real_of_complex

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACSector -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def coherent (Z : ℂ) : Prop := 0.8205*‖Z‖ ≤ Z.re

theorem coherent_mul (ha : 0 ≤ a) (h : coherent Z) : coherent (a*Z) := by
  rw [coherent,norm_mul,Complex.norm_of_nonneg ha,Complex.re_ofReal_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h ha

theorem exp_direction (hz : |Z.im| ≤ 0.595) :
    0.8229*‖Complex.exp Z‖ ≤ (Complex.exp Z).re := by
  rw [Complex.exp_re,Complex.norm_exp,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at h
  linarith only [h,Real.one_sub_sq_div_two_le_cos (x:=Z.im)]

theorem sector_gain (ha : 6.58 ≤ a) (hl : ‖L-(a:ℂ)‖ ≤ 0.00536) (hz : |Z.im| ≤ 0.595) :
    coherent (L*Complex.exp Z) := by
  let w := Complex.exp Z
  have hh : 0.8229*‖w‖ ≤ w.re := exp_direction hz
  have hp : 0 ≤ a := by linarith only [ha]
  have hn : ‖L‖ ≤ 1.001*a := by
    have ht := (norm_sub_norm_le L (a:ℂ)).trans hl
    rw [Complex.norm_of_nonneg hp] at ht
    linarith only [ht,ha]
  have hd : |(L*w).re-a*w.re| ≤ 0.001*a*‖w‖ := by
    rw [←Complex.re_ofReal_mul,←Complex.sub_re,←sub_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,ha]) (norm_nonneg _)
  change 0.8205*‖L*w‖ ≤ (L*w).re
  rw [norm_mul]
  linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hh hp,
    mul_le_mul_of_nonneg_right hn (norm_nonneg w),mul_nonneg hp (norm_nonneg w)]

def phaseSource (i : Fin 13) (τ : ℂ) (x : ℝ) :=
  diskLength i τ/2*((unitFactor:ℂ)/5*Complex.exp (-(diskNode i τ x^2/50)))
def phaseKernel (i : Fin 13) (τ : ℂ) (y x : ℝ) :=
  phaseSource i τ x*complexPhi ((y:ℂ)-signalDisk i τ x)

theorem phaseKernel_split (i : Fin 13) (τ : ℂ) (y x : ℝ) :
    phaseKernel i τ y x =
    ((unitFactor^2/10:ℝ):ℂ)*(diskLength i τ *
      Complex.exp (cExponent (diskNode i τ x) (signalDisk i τ x) y)) := by
  rw [phaseKernel,phaseSource,complexPhi,cExponent,Complex.exp_add]
  push_cast
  ring

theorem phaseKernel_cone (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    coherent (phaseKernel i τ y x) := by
  rw [phaseKernel_split]
  exact coherent_mul (by positivity) (sector_gain (lengths phase_origin i).1.le
    (phase_node_bounds ht hx i).2.2.2.2 (phase_im ht hx hy i))

theorem phaseKernel_arg (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    |(phaseKernel i τ y x).arg| < 0.61 := arg_sufficient (phaseKernel_cone ht hx hy i)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACJoint -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

variable {A : Type} [TopologicalSpace A] {T S : A → ℂ} {Y X₀ : A → ℝ}

theorem joint_op (hT : Continuous T) (l : ℕ → ℤ) :
    Continuous (fun p => phaseOp l (phaseT (T p))) :=
  (show Continuous (fun z => phaseOp l (phaseT z)) from
    continuous_iff_continuousAt.mpr fun z =>
      (phaseOp_diff (g:=phaseT) l (ph_first z)).continuousAt).comp hT

theorem joint_node (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => diskNode i (T p) (S p)) :=
  (((joint_op hT _).div_const _).mul hs).add (((joint_op hT _).add (joint_op hT _)).div_const _)

theorem joint_signal (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => signalDisk i (T p) (S p)) := by
  unfold signalDisk doubleOp
  apply continuous_finsetSum
  intro k _
  have hr : Continuous (fun z => rowT z k.val) := continuous_iff_continuousAt.mpr
    fun z => (first_T k.val z).continuousAt
  exact (joint_op hT _).mul (hr.comp hs)

theorem joint_source (hT : Continuous T) (hx : Continuous X₀) (i : Fin 13) :
    Continuous (fun p => phaseSource i (T p) (X₀ p)) := by
  have hl := joint_op hT (intervalRow i)
  have hn := joint_node hT (Complex.continuous_ofReal.comp hx) i
  unfold phaseSource diskLength
  exact (hl.div_const _).mul (continuous_const.mul
    (Complex.continuous_exp.comp (((hn.pow 2).div_const _).neg)))

theorem joint_kernel (hT : Continuous T) (hy : Continuous Y) (hx : Continuous X₀) (i : Fin 13) :
    Continuous (fun p => phaseKernel i (T p) (Y p) (X₀ p)) := by
  have hs := joint_signal hT (Complex.continuous_ofReal.comp hx) i
  have hu := (Complex.continuous_ofReal.comp hy).sub hs
  exact (joint_source hT hx i).mul (continuous_const.mul
    (Complex.continuous_exp.comp (((hu.pow 2).div_const _).neg)))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACPair -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

structure phasePair (c Z : ℂ) : Prop where
  pos : 0 < c.re
  cone : coherent c
  mean : ‖Z‖ ≤ 55*c.re

theorem phasePair.ne (h : phasePair c Z) : c ≠ 0 := by
  have hp := h.pos
  intro hz
  rw [hz,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem phasePair.ratio (h : phasePair c Z) : ‖Z/c‖ < 57 := by
  have hp := norm_pos_iff.mpr h.ne
  rw [norm_div,div_lt_iff₀ hp]
  linarith only [hp,h.mean,Complex.re_le_norm c]

theorem phasePair.scale (h : phasePair c Z) (ha : 0 < a) : phasePair (a*c) (a*Z) := by
  refine ⟨?_,coherent_mul ha.le h.cone,?_⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_pos ha h.pos
  rw [norm_mul,Complex.norm_of_nonneg ha.le,Complex.re_ofReal_mul,mul_left_comm (55:ℝ)]
  exact mul_le_mul_of_nonneg_left h.mean ha.le

theorem phasePair.sum {ι : Type} [Fintype ι] [Nonempty ι] {g f : ι → ℂ}
    (h : ∀ i, phasePair (g i) (f i)) : phasePair (∑ i, g i) (∑ i, f i) := by
  refine ⟨?_,?_,?_⟩
  · rw [Complex.re_sum]
    exact Finset.sum_pos (fun i _ => (h i).pos) Finset.univ_nonempty
  · rw [coherent,Complex.re_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ)≤0.8205)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).cone
  rw [Complex.re_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).mean)

theorem phase_weight_ne (ht : phaseOk τ) (i : Fin 13) (y x : ℝ) :
    phaseKernel i τ y x ≠ 0 := by
  have he : diskLength i τ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le
    (by norm_num) (length_disk_bound ht i).1)
  rw [phaseKernel_split]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by have := norm_pos;positivity))
    (mul_ne_zero he (Complex.exp_ne_zero _))

theorem phase_weight_pair (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    phasePair (phaseKernel i τ y x) (phaseKernel i τ y x * signalDisk i τ x) := by
  have hh := phaseKernel_cone ht hx hy i
  have hp := norm_pos_iff.mpr (phase_weight_ne ht i y x)
  refine ⟨(mul_pos (by norm_num) hp).trans_le hh,hh,?_⟩
  rw [norm_mul]
  unfold coherent at hh
  linarith only [hh,hp,mul_le_mul_of_nonneg_left (phase_node_bounds ht hx i).2.2.1 hp.le]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACVelocity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem length_nonzero (ht : phaseOk τ) (i : Fin 13) : diskLength i τ ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ)<6.57).trans_le (length_disk_bound ht i).1)

theorem phase_ell_bound (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖ell i τ x‖ < 4 := by
  have hz : ‖(x:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hx]
  obtain ⟨_,hv,hs,_⟩ := analytic_cell ht hz i
  have hn : ‖nodeRate i τ x‖ < 3.7 := node_complex_bound ht hz i
  have hl := (length_disk_bound ht i).1
  rw [ell]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have h₀ : ‖nodeRate i τ x‖*‖slopeDisk i τ x‖*2/‖diskLength i τ‖ ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < ‖diskLength i τ‖)]
    linarith [mul_le_mul hn.le hs.le (norm_nonneg _) (by norm_num)]
  linarith

theorem phase_ell_diff (hl : diskLength i τ ≠ 0) (x : ℝ) :
    DifferentiableAt ℂ (fun z => ell i z x) τ := by
  have hs := signal_calculus i τ x
  have hd := disk_derivatives i τ x
  exact hs.2.1.differentiableAt.sub
    ((((hd.2.2.2.differentiableAt.mul hs.2.2.2.2.differentiableAt).mul_const _)).div
      hd.1.differentiableAt hl)

theorem phase_source_diff (i : Fin 13) (τ : ℂ) (x : ℝ) :
    DifferentiableAt ℂ (fun z => phaseSource i z x) τ := by
  have hn := (disk_derivatives i τ x).2.2.1.differentiableAt
  exact ((disk_derivatives i τ x).1.differentiableAt.div_const _).mul
    ((((hn.pow 2).div_const _).neg.cexp).const_mul _)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathADReal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem Ddisk_real (n : ℕ) (x : ℝ) : (Ddisk n x).im = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Ddisk]
  | one => simp [Ddisk]
  | more n h₁ h₂ =>
    rw [Ddisk,Treal]
    simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.im_ofNat,Complex.ofReal_im,
      h₁,h₂,zero_mul,mul_zero,add_zero,sub_zero]

theorem slopeDisk_real (θ : ℝ) (i : Fin 13) (x : ℝ) : (slopeDisk i θ x).im = 0 := by
  simp only [slopeDisk,doubleOp,indexU,rowD,original_extension,Complex.im_sum,
    Complex.mul_im,Complex.ofReal_im,Ddisk_real,mul_zero,zero_mul,add_zero,Finset.sum_const_zero]

theorem ell_formula (θ : ℝ) (i : Fin 13) (x : ℝ) :
    argE θ i x = argD θ i x - argV θ i x*argZ θ i x*2/phaseLength θ i := by
  rw [argE,ell,Complex.sub_re,diskLength,length_extension,Complex.div_ofReal_re,
    Complex.mul_re,Complex.im_ofNat,Complex.re_ofNat,Complex.mul_re,slopeDisk_real]
  simp only [argD,argV,argZ,mul_zero,sub_zero]

theorem argX_space (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (argX θ i) (phaseLength θ i/2) x := by
  simpa only [mul_one,argX,pointW,phaseLength,spanW] using!
    (((hasDerivAt_id' x).const_mul (phaseLength θ i/2)).add_const
      ((phaseCut θ i.succ+phaseCut θ i.castSucc)/2))

theorem argV_affine (θ : ℝ) (i : Fin 13) (x : ℝ) :
    argV θ i x = argL θ i/2*x+(argB θ i.succ+argB θ i.castSucc)/2 :=
  (argX_diff θ i x).unique ((((argL_diff θ i).div_const 2).mul_const x).add
    (((argB_diff θ i.succ).add (argB_diff θ i.castSucc)).div_const 2))

theorem argV_space (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (argV θ i) (argL θ i/2) x := by
  rw [funext (argV_affine θ i)]
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (argL θ i/2)).add_const
    ((argB θ i.succ+argB θ i.castSucc)/2))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACIntegrate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def phaseMass (d : Bool) (f : ℝ → ℝ) :=
  if d then ∑ j, ruleCoeff j*f (ruleNode j) else ∫ x in (-1:ℝ)..1, f x

def phaseBlend (d : Bool) (f : ℝ → ℂ) :=
  if d then ∑ j, (ruleCoeff j:ℂ)*f (ruleNode j) else ∫ x in (-1:ℝ)..1, f x

theorem phase_re {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ x in (-1:ℝ)..1, f x).re = ∫ x in (-1:ℝ)..1, (f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm

theorem phasePair.integrate {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x| ≤ 1 → phasePair (f x) (g x)) :
    phasePair (∫ x in (-1:ℝ)..1, f x) (∫ x in (-1:ℝ)..1, g x) := by
  have hr : Continuous (fun x => (f x).re) := Complex.continuous_re.comp hf
  have hab : (-1:ℝ) < 1 := by norm_num
  refine ⟨?_,?_,?_⟩
  · rw [phase_re hf]
    exact intervalIntegral.integral_pos hab hr.continuousOn
      (fun x hx => (h x (abs_le.mpr ⟨hx.1.le,hx.2⟩)).pos.le)
      ⟨0,by norm_num,(h 0 (by norm_num)).pos⟩
  · rw [coherent,phase_re hf]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab.le)
      (by norm_num : (0:ℝ) ≤ 0.8205)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab.le
      ((continuous_const.mul hf.norm).intervalIntegrable _ _) (hr.intervalIntegrable _ _)
      fun x hx => (h x (abs_le.mpr hx)).cone
  rw [phase_re hf,← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
    (intervalIntegral.integral_mono_on hab.le (hg.norm.intervalIntegrable _ _)
      ((continuous_const.mul hr).intervalIntegrable _ _) fun x hx => (h x (abs_le.mpr hx)).mean)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACBlend -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem phasePair.blend {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x| ≤ 1 → phasePair (f x) (g x)) (d : Bool) :
    phasePair (phaseBlend d f) (phaseBlend d g) := by
  cases d
  · exact phasePair.integrate hf hg h
  exact phasePair.sum (g:=fun j => (ruleCoeff j:ℂ)*f (ruleNode j))
    (f:=fun j => (ruleCoeff j:ℂ)*g (ruleNode j)) fun j =>
      (h _ (nodes_checked j).2.le).scale (lt_trans (by norm_num) (nodes_checked j).1)

theorem phase_mass_lower {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ x, |x| ≤ 1 → coherent (f x)) (d : Bool) :
    0.8205*phaseMass d (fun x => ‖f x‖) ≤ (phaseBlend d f).re := by
  cases d <;> simp only [phaseMass,phaseBlend,Bool.false_eq_true,if_false,if_true]
  · rw [phase_re hf,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul hf.norm).intervalIntegrable _ _)
      ((Complex.continuous_re.comp hf).intervalIntegrable _ _)
      fun x hx => h x (abs_le.mpr hx)
  rw [Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.re_ofReal_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ (nodes_checked j).2.le)
    (le_trans (by norm_num) (nodes_checked j).1.le)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACRatio -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def phaseDen (d : Bool) (τ : ℂ) (y : ℝ) := ∑ i, phaseBlend d (phaseKernel i τ y)
def phaseNum (d : Bool) (τ : ℂ) (y : ℝ) :=
  ∑ i, phaseBlend d (fun x => phaseKernel i τ y x * signalDisk i τ x)
def phaseReceiver (d : Bool) (τ : ℂ) (y : ℝ) := phaseNum d τ y/phaseDen d τ y

theorem phase_signal_cont (i : Fin 13) (τ : ℂ) : Continuous (fun x : ℝ => signalDisk i τ x) :=
  (show Continuous (signalDisk i τ) from continuous_iff_continuousAt.mpr
    fun x => (signal_calculus i τ x).2.2.1.continuousAt).comp Complex.continuous_ofReal

theorem phase_kernel_cont (i : Fin 13) (τ : ℂ) (y : ℝ) : Continuous (phaseKernel i τ y) := by
  have hs := phase_signal_cont i τ
  unfold phaseKernel phaseSource complexPhi diskNode nodeOp
  fun_prop

theorem phase_moment_bounds (ht : phaseOk τ) (hy : |y| ≤ 60) (d : Bool) :
    phasePair (phaseDen d τ y) (phaseNum d τ y) := by
  apply phasePair.sum
  intro i
  exact phasePair.blend (phase_kernel_cont i τ y)
    ((phase_kernel_cont i τ y).mul (phase_signal_cont i τ))
    (fun x hx => phase_weight_pair ht hx hy i) d

theorem phase_mean_bound (ht : phaseOk τ) (hy : |y| ≤ 60) (d : Bool) :
    phaseDen d τ y ≠ 0 ∧
    0.8205*(∑ i, phaseMass d (fun x => ‖phaseKernel i τ y x‖)) ≤ ‖phaseDen d τ y‖ ∧
    ‖phaseReceiver d τ y‖ < 57 := by
  have h := phase_moment_bounds ht hy d
  refine ⟨h.ne,le_trans ?_ (Complex.re_le_norm _),h.ratio⟩
  rw [phaseDen,Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => phase_mass_lower (phase_kernel_cont i τ y)
    (fun x hx => phaseKernel_cone ht hx hy i) d

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACMoments -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

theorem phase_blend_cont {A : Type} [TopologicalSpace A] {g : A → ℝ → ℂ}
    (d : Bool) (h : Continuous (Function.uncurry g)) :
    Continuous (fun p => phaseBlend d (g p)) := by
  cases d
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h (-1) 1
  simp only [phaseBlend,if_true]
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (h.comp (continuous_id.prodMk (continuous_const (y:=ruleNode j))))

theorem phase_den_cont (d : Bool) : Continuous (Function.uncurry (phaseDen d)) := by
  unfold Function.uncurry phaseDen
  refine continuous_finsetSum _ fun i _ => phase_blend_cont (g:=fun p : ℂ × ℝ =>
    phaseKernel i p.1 p.2) d ?_
  exact joint_kernel (continuous_fst.fst) (continuous_fst.snd) continuous_snd i

theorem phase_num_cont (d : Bool) : Continuous (Function.uncurry (phaseNum d)) := by
  unfold Function.uncurry phaseNum
  refine continuous_finsetSum _ fun i _ => phase_blend_cont (g:=fun (p : ℂ × ℝ) x =>
    phaseKernel i p.1 p.2 x * signalDisk i p.1 x) d ?_
  exact (joint_kernel continuous_fst.fst continuous_fst.snd continuous_snd i).mul
    (joint_signal continuous_fst.fst (Complex.continuous_ofReal.comp continuous_snd) i)

theorem phase_kernel_diff (i : Fin 13) (τ : ℂ) (x y : ℝ) :
    DifferentiableAt ℂ (fun t => phaseKernel i t y x) τ := by
  have hs := (signal_calculus i τ x).1.differentiableAt
  have hn := (disk_derivatives i τ x).2.2.1.differentiableAt
  have hl := (disk_derivatives i τ x).1.differentiableAt
  unfold phaseKernel phaseSource complexPhi
  exact ((hl.div_const _).mul (differentiableAt_const _ |>.mul
    (((hn.pow 2).div_const _).neg.cexp))).mul
      ((differentiableAt_const _).mul
        (((((differentiableAt_const _).sub hs).pow 2).div_const _).neg.cexp))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACDerivative_M -/
@[expose] public section

/-! ### V13EndPathACDerivative -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

theorem phase_deriv_estimate {g : ℂ → ℂ} (hr : 0 < R)
    (hd : DifferentiableOn ℂ g (closedBall c R)) (hb : ∀ z ∈ closedBall c R, ‖g z‖ ≤ M) :
    ‖deriv g c‖ ≤ M*R⁻¹ := by
  let p := cauchyPowerSeries g c R
  have hh : ‖deriv g c‖ ≤ ‖p 1‖ := by
    have hp := DifferentiableOn.hasFPowerSeriesOnBall (R:=⟨R,hr.le⟩) hd hr
    rw [hp.hasFPowerSeriesAt.deriv]
    have h₀ := (p 1).le_opNorm (fun _ => (1:ℂ))
    simp only [norm_one,Finset.prod_const_one,mul_one] at h₀
    exact h₀
  have hI : (∫ θ : ℝ in (0)..2*Real.pi, ‖g (circleMap c R θ)‖) ≤ M*(2*Real.pi) := by
    have ha := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*Real.pi)
      (C:=M) (f:=fun θ => ‖g (circleMap c R θ)‖) (by
        intro θ _
        rw [norm_norm]
        apply hb
        rw [mem_closedBall,dist_eq_norm,circleMap,add_sub_cancel_left,norm_mul]
        simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr])
    rw [sub_zero,abs_of_pos Real.two_pi_pos,Real.norm_eq_abs] at ha
    exact (le_abs_self _).trans ha
  have hm := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [mul_left_comm,inv_mul_cancel₀ Real.two_pi_pos.ne',mul_one] at hm
  refine hh.trans ((norm_cauchyPowerSeries_le g c R 1).trans ?_)
  rw [abs_of_pos hr,pow_one]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACLimits -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

theorem phase_deriv_meas (hR : 0 < R)
    (hc : ∀ z ∈ closedBall τ R, ContinuousOn (f z) (Icc a b))
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℂ (fun z => f z x) τ) :
    AEStronglyMeasurable (fun x => deriv (fun z => f z x) τ) (volume.restrict (Ioc a b)) := by
  let g (w : ℂ) (x : ℝ) := if ‖w‖ < R then w⁻¹ • (f (τ+w) x-f τ x) else (0:ℂ)
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ)) (f:=g)
  · intro w
    by_cases hw : ‖w‖ < R
    · simp only [g,if_pos hw]
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
      have h₁ := hc (τ+w) (by simpa [mem_closedBall,dist_eq_norm] using hw.le)
      exact (((h₁.sub (hc τ (mem_closedBall_self hR.le))).fun_const_smul _).mono Ioc_subset_Icc_self)
    simp only [g,if_neg hw]
    exact aestronglyMeasurable_const
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  apply ((hd _ (Ioc_subset_Icc_self hx)).hasDerivAt.tendsto_slope_zero).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR)] with w hw
  simp only [mem_ball,dist_zero_right] at hw
  simp only [g,if_pos hw]

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathACHolomorphic -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

theorem phase_diff_integral (hab : a ≤ b) (hr : 0 < R)
    (hc : ContinuousOn (Function.uncurry f) (closedBall τ R ×ˢ Icc a b))
    (hd : ∀ z ∈ closedBall τ R, ∀ x ∈ Icc a b, DifferentiableAt ℂ (fun t => f t x) z) :
    DifferentiableAt ℂ (fun z => ∫ x in a..b, f z x) τ := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall τ R).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hR : 0 < R/2 := by positivity
  have hsub (z : ℂ) (hz : z ∈ ball τ (R/2)) : closedBall z (R/2) ⊆ closedBall τ R := by
    intro w hw
    rw [mem_closedBall] at hw ⊢
    rw [mem_ball] at hz
    linarith only [dist_triangle w z τ,hw,hz]
  have hsm (z : ℂ) (hz : z ∈ ball τ (R/2)) := hsub z hz (mem_closedBall_self hR.le)
  have hsec (z : ℂ) (hz : z ∈ closedBall τ R) : ContinuousOn (f z) (Icc a b) :=
    hc.comp (f:=fun x => (z,x)) (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨hz,hx⟩
  have hf := hsec τ (mem_closedBall_self hr.le)
  let D (z : ℂ) (x : ℝ) := deriv (fun t => f t x) z
  simp only [intervalIntegral.integral_of_le hab]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioc a b)) (F:=f) (F':=D) (bound:=fun _ => B*(R/2)⁻¹) (Metric.ball_mem_nhds _ hR) ?_
    (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (phase_deriv_meas hr hsec (hd τ (mem_closedBall_self hr.le))) ?_
    (integrable_const _) ?_).2.differentiableAt
  · filter_upwards [ball_mem_nhds τ hR] with z hz
    exact ((hsec z (hsm z hz)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx z hz
    exact phase_deriv_estimate (g:=fun t => f t x) hR (fun w hw =>
      (hd w (hsub z hz hw) x (Ioc_subset_Icc_self hx)).differentiableWithinAt)
      fun w hw => hB (w,x) ⟨hsub z hz hw,Ioc_subset_Icc_self hx⟩
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx z hz
  exact (hd z (hsm z hz) x (Ioc_subset_Icc_self hx)).hasDerivAt

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACMixing_M -/
@[expose] public section

/-! ### V13EndPathACMixing -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

theorem phase_blend_diff (hc : Continuous (Function.uncurry f))
    (hd : ∀ z x, DifferentiableAt ℂ (fun t => f t x) z) (d : Bool) (τ : ℂ) :
    DifferentiableAt ℂ (fun z => phaseBlend d (f z)) τ := by
  cases d
  · exact phase_diff_integral (f:=f) (a:=-1) (b:=1) (R:=1) (by norm_num) (by norm_num)
      hc.continuousOn fun z _ x _ => hd z x
  simp only [phaseBlend,if_true]
  exact DifferentiableAt.fun_sum fun j _ => (hd τ (ruleNode j)).const_mul _

theorem phase_den_diff (d : Bool) (τ : ℂ) (y : ℝ) :
    DifferentiableAt ℂ (fun z => phaseDen d z y) τ := by
  unfold phaseDen
  refine DifferentiableAt.fun_sum fun i _ =>
    phase_blend_diff (f:=fun z => phaseKernel i z y) ?_ (fun z x => phase_kernel_diff i z x y) d τ
  exact joint_kernel continuous_fst continuous_const continuous_snd i

theorem phase_num_diff (d : Bool) (τ : ℂ) (y : ℝ) :
    DifferentiableAt ℂ (fun z => phaseNum d z y) τ := by
  unfold phaseNum
  refine DifferentiableAt.fun_sum fun i _ => phase_blend_diff
    (f:=fun z x => phaseKernel i z y x * signalDisk i z x) ?_ ?_ d τ
  · exact (joint_kernel continuous_fst continuous_const continuous_snd i).mul
      (joint_signal continuous_fst (Complex.continuous_ofReal.comp continuous_snd) i)
  exact fun z x => (phase_kernel_diff i z x y).mul (signal_calculus i z x).1.differentiableAt

theorem phase_receiver_diff (d : Bool) (hne : phaseDen d τ y ≠ 0) :
    DifferentiableAt ℂ (fun z => phaseReceiver d z y) τ :=
  (phase_num_diff d τ y).div (phase_den_diff d τ y) hne

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACTube -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def regularPhase (d : Bool) (z : ℂ) := ∀ y : ℝ, |y| ≤ 60 → phaseDen d z y ≠ 0

theorem phase_regular (ht : phaseOk τ) (d : Bool) : regularPhase d τ :=
  fun _ hy => (phase_mean_bound ht hy d).1

theorem phase_tube {d : Bool} (ht : regularPhase d τ) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ closedBall τ R, regularPhase d w := by
  let S := {p : ℂ × ℝ | Function.uncurry (phaseDen d) p ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun (phase_den_cont d) continuous_const
  have hsub : {τ} ×ˢ Icc (-60:ℝ) 60 ⊆ S := by
    rintro ⟨t,y⟩ ⟨ht',hy⟩
    change t = τ at ht'
    subst t
    exact ht y (abs_le.mpr hy)
  obtain ⟨u,v,hu,_,h₁,h₂,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (h₁ (mem_singleton τ)))
  exact ⟨R,hR,fun w hw y hy => hs (a:=(w,y)) ⟨hb hw,h₂ (abs_le.mp hy)⟩⟩

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathACReal_M -/
@[expose] public section

/-! ### V13EndPathACReal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem phase_cell_value (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    realSignal θ i (pointW (phaseCut θ) i x) = cellSeries θ i x := by
  have hp := (by norm_num : (0:ℝ) < 6.58).trans (length_full ht i).1
  rw [realSignal,localZ,(point_identity θ i x).1]
  congr 1
  field_simp; ring

theorem real_phase_source (i : Fin 13) (θ x : ℝ) :
    phaseSource i θ x = (sourceW (phaseCut θ) i x:ℂ) := by
  rw [phaseSource,diskNode_real,diskLength,length_extension,sourceW,sourceShape]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  rfl

theorem real_phase_kernel (i : Fin 13) (θ y x : ℝ) :
    phaseKernel i θ y x = (rowMass θ y i x:ℂ) := by
  rw [phaseKernel,real_phase_source,profile_extension,←Complex.ofReal_sub,real_phi,
    rowMass,Complex.ofReal_mul]

theorem real_posterior (θ y : ℝ) :
    phaseReceiver false θ y = (fitted0 θ y:ℂ) := by
  simp only [phaseReceiver,phaseDen,phaseNum,phaseBlend,Bool.false_eq_true,if_false,
    real_phase_kernel,profile_extension,←Complex.ofReal_mul,intervalIntegral.integral_ofReal,
    fitted0,density0,moment0,referenceW,Complex.ofReal_div,Complex.ofReal_sum]

theorem real_grid_mass (ht : |θ-pinned| ≤ 0.004) (y : ℝ) (i : Fin 13) (j : Fin 48) :
    ruleCoeff j * rowMass θ y i (ruleNode j) = singleDensity θ y i j := by
  rw [singleDensity,nodeSignal,nodePoint,phase_cell_value ht]
  unfold rowMass sourceW nodeWeight sourcePdf nodePoint
  simp only [spanW,phaseLength,mul_assoc]

theorem real_discrete_posterior (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    phaseReceiver true θ y = (gridFit θ y:ℂ) := by
  have eq (i : Fin 13) (j : Fin 48) : cellSeries θ i (ruleNode j) = nodeSignal θ i j :=
    (phase_cell_value ht i _).symm
  simp only [phaseReceiver,phaseDen,phaseNum,phaseBlend,if_true,real_phase_kernel,
    profile_extension,←Complex.ofReal_mul,←mul_assoc,real_grid_mass ht,eq,
    gridFit,gridDensity,Complex.ofReal_div,Complex.ofReal_sum]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACRows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def cRowPoint (q : Bool) (U H : ℂ) (y : ℝ) :=
  integrandFactor q (U-H) (y-U)*complexPhi (y-U)
def cPart (d q : Bool) (i : Fin 13) (t : ℂ) (x y : ℝ) :=
  cRowPoint q (signalDisk i t x) (phaseReceiver d t y) y
def cRow (d q : Bool) (i : Fin 13) (t : ℂ) (x : ℝ) :=
  let w := signalDisk i t x - diskNode i t x
  0.04*(if q then w else w^2) + ∫ y in (-60:ℝ)..60, cPart d q i t x y
def cJump (d : Bool) (k : Fin 12) (t : ℂ) :=
  cRow d false k.castSucc t 1 - cRow d false k.succ t (-1)

theorem cRowPoint_cont (q : Bool) :
    Continuous (fun p : ℂ × ℂ × ℝ => cRowPoint q p.1 p.2.1 p.2.2) := by
  cases q <;> simp only [cRowPoint,integrandFactor,Bool.false_eq_true,if_true,if_false,complexPhi] <;>
    fun_prop

theorem cPart_diff (d q : Bool) (i : Fin 13) (x : ℝ) (hne : phaseDen d τ y ≠ 0) :
    DifferentiableAt ℂ (fun t => cPart d q i t x y) τ := by
  have hu := (signal_calculus i τ x).1.differentiableAt
  have hh := phase_receiver_diff d hne
  cases q <;> simp only [cPart,cRowPoint,integrandFactor,Bool.false_eq_true,if_true,if_false,
    complexPhi] <;> fun_prop

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathACScale -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def argumentDisk (z : ℂ) := (pinned:ℂ)+0.004/3.5*z

theorem argumentDisk_bound (hz : ‖Z‖ ≤ 3.5) : phaseOk (argumentDisk Z) := by
  rw [phaseOk,argumentDisk,add_sub_cancel_left,norm_mul,
    show ‖(0.004:ℂ)/3.5‖ = (0.004:ℝ)/3.5 by rw [norm_div];norm_num]
  linarith only [hz]

theorem disk_rescale {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hd : ∀ z, phaseOk z → DifferentiableAt ℂ G z)
    (hb : ∀ z, phaseOk z → ‖G z‖ ≤ 10^8)
    (he : ∀ θ : ℝ, |θ-pinned| ≤ 0.004 → (G θ).re = g θ) : PhaseDisk g := by
  refine ⟨G ∘ argumentDisk,?_,fun z hz => hb _ (argumentDisk_bound hz),?_⟩
  · intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact ((hd _ (argumentDisk_bound hz)).comp z (by unfold argumentDisk;fun_prop)).differentiableWithinAt
  intro x hx
  have hz : |pinned+0.004/3.5*x-pinned| ≤ 0.004 := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.004/3.5)]
    linarith only [hx]
  rw [Function.comp_apply,argumentDisk,centerRow,
    show (pinned:ℂ)+0.004/3.5*(x:ℂ) = ((pinned+0.004/3.5*x:ℝ):ℂ) by push_cast;norm_num]
  exact he _ hz

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACMajor_M -/
@[expose] public section

/-! ### V13EndPathACMajor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem cRowPoint_dominance (q : Bool) (hu : ‖U‖ ≤ 45) (hi : |U.im| ≤ 0.00556)
    (hh : ‖Z‖ ≤ 57) (y : ℝ) : ‖cRowPoint q U Z y‖ ≤ polyMajor U.re y := by
  have he : ‖U-Z‖ ≤ 102 := (norm_sub_le _ _).trans ((add_le_add hu hh).trans (by norm_num))
  have ht := (displacement_complex (z:=U) y).trans (add_le_add (le_refl _) hi)
  have h₁ : 2*|y-U.re| ≤ 1+(y-U.re)^2 := by
    nlinarith only [sq_nonneg (|y-U.re|-1),sq_abs (y-U.re)]
  have hb : ‖integrandFactor q (U-Z) (y-U)‖*1.005 ≤ 60000+(y-U.re)^2*20000 := by
    linarith only [factor_estimate q he ht,h₁,sq_nonneg (y-U.re)]
  have hp : 0 < gauss (y-U.re) := bell_positive _
  have hc : ‖complexPhi (y-U)‖ ≤ gauss (y-U.re)*1.005 := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    exact mul_le_mul_of_nonneg_left (gaussian_scale (hi.trans (by norm_num))) hp.le
  rw [cRowPoint,norm_mul]
  refine (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ?_
  unfold polyMajor
  linarith only [mul_le_mul_of_nonneg_left hb hp.le]

theorem cPart_integral_bound (ht : phaseOk τ) (hx : |x| ≤ 1) (d q : Bool) (i : Fin 13) :
    ‖∫ y in (-60:ℝ)..60, cPart d q i τ x y‖ ≤ 80000 := by
  let u := signalDisk i τ x
  have ⟨_,_,hu,hi,_⟩ := phase_node_bounds ht hx i
  obtain ⟨hm,he⟩ := major_integral u.re
  rw [intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)]
  refine (norm_integral_le_of_norm_le hm.integrableOn ?_).trans
    ((setIntegral_le_integral hm ?_).trans_eq he)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    exact cRowPoint_dominance q hu hi
      (phase_mean_bound ht (abs_le.mpr ⟨hy.1.le,hy.2⟩) d).2.2.le y
  exact .of_forall fun y => by
    unfold polyMajor
    have := bell_positive (y-u.re)
    positivity

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACSmooth -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

variable {A : Type} [TopologicalSpace A] {S : Set A}
    {T : A → ℂ} {Y X₀ : A → ℝ} {d : Bool}

theorem cPart_cont (q : Bool) (i : Fin 13) (ht : ContinuousOn T S) (hx : ContinuousOn X₀ S)
    (hy : ContinuousOn Y S) (he : ∀ p ∈ S, phaseDen d (T p) (Y p) ≠ 0) :
    ContinuousOn (fun p => cPart d q i (T p) (X₀ p) (Y p)) S := by
  have hu := (joint_signal (T:=fun p : ℂ × ℝ => p.1) continuous_fst
      (Complex.continuous_ofReal.comp continuous_snd) i).comp_continuousOn (ht.prodMk hx)
  have hm := (phase_num_cont d).comp_continuousOn (ht.prodMk hy)
  have hn := (phase_den_cont d).comp_continuousOn (ht.prodMk hy)
  have hf := (cRowPoint_cont q).comp_continuousOn (hu.prodMk ((hm.div hn he).prodMk hy))
  simp only [Function.comp_def,Function.uncurry] at hf
  exact hf

theorem cRow_diff (h : regularPhase d τ) (q : Bool) (i : Fin 13) (x : ℝ) :
    DifferentiableAt ℂ (fun z => cRow d q i z x) τ := by
  obtain ⟨R,hR,hb⟩ := phase_tube h
  have hi : DifferentiableAt ℂ (fun z => ∫ y in (-60:ℝ)..60, cPart d q i z x y) τ := by
    refine phase_diff_integral (f:=fun z => cPart d q i z x) (by norm_num) hR ?_
      (fun z hz y hy => cPart_diff d q i x (hb z hz y (abs_le.mpr hy)))
    exact cPart_cont (d:=d) (X₀:=fun _ => x) q i continuous_fst.continuousOn
      continuousOn_const continuous_snd.continuousOn fun p hp => hb _ hp.1 _ (abs_le.mpr hp.2)
  have hn := (disk_derivatives i τ x).2.2.1.differentiableAt
  have hs := (signal_calculus i τ x).1.differentiableAt
  cases q
  · exact ((hs.sub hn).pow 2 |>.const_mul _).add hi
  · exact ((hs.sub hn).const_mul _).add hi

theorem cJump_diff (h : regularPhase d τ) (k : Fin 12) :
    DifferentiableAt ℂ (cJump d k) τ :=
  (cRow_diff h false k.castSucc 1).sub (cRow_diff h false k.succ (-1))

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathACModulus -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem cRow_bound (ht : phaseOk τ) (hx : |x| ≤ 1) (d q : Bool) (i : Fin 13) :
    ‖cRow d q i τ x‖ < 81000 := by
  obtain ⟨hn,_,hs,_⟩ := phase_node_bounds ht hx i
  let w := signalDisk i τ x-diskNode i τ x
  have hw : ‖w‖ ≤ 95 := (norm_sub_le _ _).trans ((add_le_add hs hn).trans (by norm_num))
  have hm : ‖if q then w else w^2‖ ≤ 95^2 := by
    split
    · exact hw.trans (by norm_num)
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hw _
  unfold cRow
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
    (cPart_integral_bound ht hx d q i)).trans_lt (by norm_num)

theorem cJump_bound (ht : phaseOk τ) (d : Bool) (k : Fin 12) :
    ‖cJump d k τ‖ < 162000 := by
  rw [cJump]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add
    (cRow_bound ht (by norm_num : |(1:ℝ)| ≤ 1) d false k.castSucc)
    (cRow_bound ht (by norm_num : |(-1:ℝ)| ≤ 1) d false k.succ)).trans_le (by norm_num))

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACRegular -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

variable {A : Type} [TopologicalSpace A] {T : A → ℂ} {X₀ : A → ℝ} {d : Bool}

def clip60 (y : ℝ) := max (-60) (min y 60)

theorem clip60_range (y : ℝ) : |clip60 y| ≤ 60 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clip60_eq (hy : |y| ≤ 60) : clip60 y = y := by
  rw [clip60,min_eq_left (abs_le.mp hy).2,max_eq_right (abs_le.mp hy).1]

theorem cRow_cont_param (ht : Continuous T) (hx : Continuous X₀) (hr : ∀ p, regularPhase d (T p))
    (q : Bool) (i : Fin 13) : Continuous (fun p => cRow d q i (T p) (X₀ p)) := by
  let g (p : A) (y : ℝ) := cPart d q i (T p) (X₀ p) (clip60 y)
  have hg : Continuous (Function.uncurry g) := by
    apply continuousOn_univ.mp
    have hh : Continuous (fun p : A × ℝ => clip60 p.2) := by unfold clip60;fun_prop
    exact cPart_cont (d:=d) q i (ht.comp continuous_fst).continuousOn
      (hx.comp continuous_fst).continuousOn hh.continuousOn
      fun p _ => hr p.1 _ (clip60_range p.2)
  have hi : Continuous (fun p => ∫ y in (-60:ℝ)..60, cPart d q i (T p) (X₀ p) y) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg (-60) 60).congr
      (fun p => intervalIntegral.integral_congr ?_)
    intro y hy
    rw [uIcc_of_le (by norm_num : (-60:ℝ) ≤ 60)] at hy
    simp only [g,clip60_eq (abs_le.mpr hy)]
  have hn := joint_node ht (Complex.continuous_ofReal.comp hx) i
  have hu := joint_signal ht (Complex.continuous_ofReal.comp hx) i
  cases q
  · exact (continuous_const.mul ((hu.sub hn).pow 2)).add hi
  exact (continuous_const.mul (hu.sub hn)).add hi

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACJointJet_M -/
@[expose] public section

/-! ### V13EndPathACJointJet -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

variable {A : Type} [TopologicalSpace A] {T S : A → ℂ}

theorem joint_rate (hT : Continuous T) (l : ℕ → ℤ) :
    Continuous (fun p => phaseOp l (phaseD (T p))) :=
  (show Continuous (fun z => phaseOp l (phaseD z)) from
    continuous_iff_continuousAt.mpr fun z =>
      (phaseOp_diff (g:=phaseD) l (ph_second z)).continuousAt).comp hT

theorem joint_nodeRate (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => nodeRate i (T p) (S p)) :=
  (((joint_rate hT _).div_const _).mul hs).add
    (((joint_rate hT _).add (joint_rate hT _)).div_const _)

theorem joint_velocity (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => velocityDisk i (T p) (S p)) := by
  unfold velocityDisk doubleOp
  apply continuous_finsetSum
  intro k _
  have hr : Continuous (fun z => rowT z k.val) := continuous_iff_continuousAt.mpr
    fun z => (first_T k.val z).continuousAt
  exact (joint_rate hT _).mul (hr.comp hs)

theorem joint_slope (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => slopeDisk i (T p) (S p)) := by
  unfold slopeDisk doubleOp
  apply continuous_finsetSum
  intro k _
  have hr : Continuous (fun z => rowD z k.val) := continuous_iff_continuousAt.mpr
    fun z => (second_T k.val z).continuousAt
  exact (joint_op hT _).mul (hr.comp hs)

theorem joint_ell (hT : Continuous T) (hs : Continuous S)
    (hl : ∀ p, diskLength i (T p) ≠ 0) :
    Continuous (fun p => ell i (T p) (S p)) :=
  (joint_velocity hT hs i).sub ((((joint_nodeRate hT hs i).mul
    (joint_slope hT hs i)).mul continuous_const).div (joint_op hT (intervalRow i)) hl)

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACSource -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def cPdf (z : ℂ) := (unitFactor:ℂ)/5 * Complex.exp (-(z^2/50))

theorem cPdf_bound (hi : |Z.im| ≤ 0.00536) : ‖cPdf Z‖ ≤ 0.081 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h
  have he : (-(Z^2/50)).re ≤ 0.004 := by
    rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      pow_two,Complex.mul_re]
    nlinarith only [h,sq_nonneg Z.re]
  have hm := (Real.exp_le_exp.mpr he).trans (Real.exp_bound_div_one_sub_of_interval
    (by norm_num) (by norm_num))
  rw [cPdf,norm_mul,norm_div,Complex.norm_of_nonneg norm_pos.le,Complex.norm_ofNat,Complex.norm_exp]
  exact (mul_le_mul (div_le_div_of_nonneg_right density_limit (by norm_num))
    hm (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem cPdf_real (x : ℝ) : cPdf x = (sourcePdf x:ℂ) := by
  simp only [sourcePdf,sourceShape,cPdf,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem phase_source_bound (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖phaseSource i τ x‖ ≤ 0.37 := by
  change ‖diskLength i τ/2*cPdf (diskNode i τ x)‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_ofNat]
  exact (mul_le_mul (div_le_div_of_nonneg_right (length_disk_bound ht i).2 (by norm_num))
    (cPdf_bound (phase_node_bounds ht hx i).2.1) (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathACBody -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def cBodyRow (i : Fin 13) (τ : ℂ) (x : ℝ) :=
  phaseSource i τ x*(2*cRow false true i τ x * ell i τ x)
def cBody (i : Fin 13) (τ : ℂ) := ∫ x in (-1:ℝ)..1, cBodyRow i τ x

theorem cBodyRow_cont {S : Set (ℂ × ℝ)} (hr : ∀ p ∈ S, regularPhase false p.1)
    (hl : ∀ p ∈ S, diskLength i p.1 ≠ 0) :
    ContinuousOn (Function.uncurry (cBodyRow i)) S := by
  let T : S → ℂ := fun p => p.val.1
  let X₀ : S → ℝ := fun p => p.val.2
  have ht : Continuous T := continuous_subtype_val.fst
  have hx : Continuous X₀ := continuous_subtype_val.snd
  have hs := joint_source ht hx i
  have hu := cRow_cont_param ht hx (fun p => hr p.val p.property) true i
  have he := joint_ell ht (Complex.continuous_ofReal.comp hx) (fun p => hl p.val p.property)
  apply continuousOn_iff_continuous_restrict.mpr
  exact hs.mul ((continuous_const.mul hu).mul he)

theorem cBodyRow_diff (hr : regularPhase false τ) (hl : diskLength i τ ≠ 0) (x : ℝ) :
    DifferentiableAt ℂ (fun z => cBodyRow i z x) τ :=
  (phase_source_diff i τ x).mul
    (((cRow_diff hr true i x).const_mul _).mul (phase_ell_diff hl x))

theorem cBody_diff (ht : phaseOk τ) (i : Fin 13) : DifferentiableAt ℂ (cBody i) τ := by
  obtain ⟨r,hr,hb⟩ := phase_tube (phase_regular ht false)
  have he := (disk_derivatives i τ 0).1.continuousAt.eventually_ne (length_nonzero ht i)
  obtain ⟨R,hR,ha⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds τ hr) he)
  exact phase_diff_integral (f:=cBodyRow i) (by norm_num) hR
    (cBodyRow_cont (fun _ hp => hb _ (ha hp.1).1) (fun _ hp => (ha hp.1).2))
    fun z hz x _ => cBodyRow_diff (hb _ (ha hz).1) (ha hz).2 x

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACSeam -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def cSeam (k : Fin 12) (τ : ℂ) :=
  cPdf (diskNode k.castSucc τ 1)*(phaseOp (indexCut k.succ.castSucc) (phaseD τ)*cJump false k τ)

def cForce (τ : ℂ) := (∑ i, cBody i τ) + ∑ k, cSeam k τ

theorem cSeam_diff (ht : phaseOk τ) (k : Fin 12) : DifferentiableAt ℂ (cSeam k) τ := by
  have hn := (disk_derivatives k.castSucc τ 1).2.2.1.differentiableAt
  have hs := (phaseOp_diff (g:=phaseD) (indexCut k.succ.castSucc) (ph_second τ)).differentiableAt
  exact ((((hn.pow 2).div_const _).neg.cexp).const_mul _).mul
    (hs.mul (cJump_diff (phase_regular ht false) k))

theorem cForce_diff (ht : phaseOk τ) : DifferentiableAt ℂ cForce τ := by
  unfold cForce
  exact (DifferentiableAt.fun_sum fun i _ => cBody_diff ht i).add
    (DifferentiableAt.fun_sum fun k _ => cSeam_diff ht k)

theorem cSeam_bound (ht : phaseOk τ) (k : Fin 12) :
    ‖cSeam k τ‖ ≤ 18000 := by
  have h := (phase_node_bounds ht (by norm_num : |(1:ℝ)|≤1) k.castSucc).2.1
  rw [Complex.ofReal_one] at h
  rw [cSeam,norm_mul,norm_mul]
  exact (mul_le_mul (cPdf_bound h)
    (mul_le_mul (switch_control ht _).1.le (cJump_bound ht false k).le
      (norm_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)

theorem cBody_bound (ht : phaseOk τ) (i : Fin 13) : ‖cBody i τ‖ ≤ 480000 := by
  have hm (x : ℝ) (hx : |x| ≤ 1) : ‖cBodyRow i τ x‖ ≤ 240000 := by
    rw [cBodyRow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul (phase_source_bound ht hx i)
      (mul_le_mul (mul_le_mul_of_nonneg_left (cRow_bound ht hx false true i).le (by norm_num))
        (phase_ell_bound ht hx i).le (norm_nonneg _) (by norm_num))
      (by positivity) (by norm_num)).trans (by norm_num)
  unfold cBody
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=240000) ?_).trans (by norm_num)
  intro x hx
  rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
  exact hm x (abs_le.mpr ⟨hx.1.le,hx.2⟩)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACForce -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def truncForce (θ : ℝ) := (cForce θ).re

theorem cForce_bound (ht : phaseOk τ) : ‖cForce τ‖ ≤ 6456000 := by
  rw [cForce]
  have hb := (norm_sum_le Finset.univ (fun i => cBody i τ)).trans
    (Finset.sum_le_sum fun i _ => cBody_bound ht i)
  have hs := (norm_sum_le Finset.univ (fun k => cSeam k τ)).trans
    (Finset.sum_le_sum fun k _ => cSeam_bound ht k)
  refine (norm_add_le _ _).trans ((add_le_add hb hs).trans ?_)
  norm_num

theorem truncForce_disk : PhaseDisk truncForce :=
  disk_rescale (G:=cForce) (fun _ ht => cForce_diff ht)
    (fun _ ht => (cForce_bound ht).trans (by norm_num)) fun _ _ => rfl

theorem phase_analytic_at {g : ℂ → ℂ} (hd : ∀ z, regularPhase true z → DifferentiableAt ℂ g z)
    (ht : phaseOk τ) : AnalyticAt ℂ g τ := by
  obtain ⟨r,hr,hb⟩ := phase_tube (phase_regular ht true)
  exact DifferentiableOn.analyticAt (s:=ball τ r)
    (fun z hz => (hd z (hb z (ball_subset_closedBall hz))).differentiableWithinAt)
    (ball_mem_nhds _ hr)

theorem cForce_analytic (ht : phaseOk τ) : AnalyticAt ℂ cForce τ := by
  have hd : ∀ z : ℂ, regularPhase false z → (∀ i, diskLength i z ≠ 0) →
      DifferentiableAt ℂ cForce z := by
    intro z hr hl
    have hb (i : Fin 13) : DifferentiableAt ℂ (cBody i) z := by
      obtain ⟨r,hr',hb⟩ := phase_tube hr
      have he := (disk_derivatives i z 0).1.continuousAt.eventually_ne (hl i)
      obtain ⟨R,hR,ha⟩ := nhds_basis_closedBall.mem_iff.mp
        (inter_mem (closedBall_mem_nhds z hr') he)
      exact phase_diff_integral (f:=cBodyRow i) (by norm_num) hR
        (cBodyRow_cont (fun _ hp => hb _ (ha hp.1).1) (fun _ hp => (ha hp.1).2))
        fun s hs x _ => cBodyRow_diff (hb _ (ha hs).1) (ha hs).2 x
    have hs (k : Fin 12) : DifferentiableAt ℂ (cSeam k) z := by
      have hn := (disk_derivatives k.castSucc z 1).2.2.1.differentiableAt
      have hv := (phaseOp_diff (g:=phaseD) (indexCut k.succ.castSucc) (ph_second z)).differentiableAt
      exact ((((hn.pow 2).div_const _).neg.cexp).const_mul _).mul (hv.mul (cJump_diff hr k))
    unfold cForce
    exact (DifferentiableAt.fun_sum fun i _ => hb i).add (DifferentiableAt.fun_sum fun k _ => hs k)
  obtain ⟨r,hr,hb⟩ := phase_tube (phase_regular ht false)
  have he : ∀ᶠ z in 𝓝 τ, ∀ i, diskLength i z ≠ 0 :=
    eventually_all.mpr fun i => (disk_derivatives i τ 0).1.continuousAt.eventually_ne
      (length_nonzero ht i)
  exact DifferentiableOn.analyticAt
    (s:=closedBall τ r ∩ {z | ∀ i, diskLength i z ≠ 0})
    (fun z hz => (hd z (hb z hz.1) hz.2).differentiableWithinAt)
    (inter_mem (closedBall_mem_nhds τ hr) he)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACAgreement -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def phaseFit (d : Bool) (θ : ℝ) := if d then gridFit θ else fitted0 θ

theorem phase_real_row (ht : |θ-pinned| ≤ 0.004) (d q : Bool) (i : Fin 13) (x : ℝ) :
    cRow d q i θ x =
    (shortRow q (phaseFit d θ) (pointW (phaseCut θ) i x) (cellSeries θ i x):ℂ) := by
  have he (y : ℝ) : phaseReceiver d θ y = (phaseFit d θ y:ℂ) := by
    cases d
    · exact real_posterior θ y
    exact real_discrete_posterior ht y
  have hp (y : ℝ) : cPart d q i θ x y = (rowPart q (phaseFit d θ) (cellSeries θ i x) y:ℂ) := by
    rw [part_cast,cPart,profile_extension,he]
    rfl
  cases q <;> simp only [cRow,hp,intervalIntegral.integral_ofReal,profile_extension,
    diskNode_real,shortRow,Bool.false_eq_true,if_true,if_false] <;> push_cast <;> norm_num

theorem cRow_meshG (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    cRow true true i θ (ruleNode j) = (meshG θ i j:ℂ) := by
  rw [phase_real_row ht,meshG,nodeSignal,nodePoint,phase_cell_value ht]
  rfl

theorem phase_endpoints (θ : ℝ) (i : Fin 13) :
    pointW (phaseCut θ) i 1 = phaseCut θ i.succ ∧
    pointW (phaseCut θ) i (-1) = phaseCut θ i.castSucc := by
  constructor
  · linarith only [(point_identity θ i 1).2]
  linarith only [(point_identity θ i (-1)).1]

theorem cJump_agree (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    cJump true k θ = (costJump true θ k:ℂ) := by
  rw [cJump,phase_real_row ht,phase_real_row ht,←phase_cell_value ht,←phase_cell_value ht,
    (phase_endpoints θ k.castSucc).1,(phase_endpoints θ k.succ).2,costJump,Complex.ofReal_sub]
  rfl

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathACTrunc_M -/
@[expose] public section

/-! ### V13EndPathACTrunc -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def cutRow60 (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  shortRow false (fitted0 θ) x (realSignal θ i x)
def jump60 (θ : ℝ) (k : Fin 12) :=
  cutRow60 θ k.castSucc (seam θ k)-cutRow60 θ k.succ (seam θ k)
def seam60 (θ : ℝ) (k : Fin 12) :=
  sourcePdf (seam θ k)*(cutSpeed θ k*jump60 θ k)
def body60 (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  sourceW (phaseCut θ) i x*(2*shortRow true (fitted0 θ)
    (pointW (phaseCut θ) i x) (cellSeries θ i x)*(ell i θ x).re)

theorem cJump_real (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    cJump false k θ = (jump60 θ k:ℂ) := by
  rw [cJump,phase_real_row ht,phase_real_row ht,←phase_cell_value ht,←phase_cell_value ht,
    (phase_endpoints θ k.castSucc).1,(phase_endpoints θ k.succ).2,jump60,Complex.ofReal_sub]
  rfl

theorem cSeam_real (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    (cSeam k θ).re = seam60 θ k := by
  have hn : diskNode k.castSucc θ 1 = (seam θ k:ℂ) := by
    simpa only [Complex.ofReal_one,(phase_endpoints θ k.castSucc).1] using!
      diskNode_real k.castSucc θ 1
  rw [cSeam,hn,cPdf_real,cJump_real ht,Complex.re_ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

theorem cBodyRow_real (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    (cBodyRow i θ x).re = body60 θ i x := by
  simp only [cBodyRow,real_phase_source,phase_real_row ht,Complex.re_ofReal_mul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,mul_zero,add_zero,sub_zero]
  rfl

theorem cBodyRow_continuous (ht : phaseOk τ) (i : Fin 13) : Continuous (cBodyRow i τ) := by
  have hs := joint_source (continuous_const (y:=τ)) (continuous_id (X:=ℝ)) i
  have hu := cRow_cont_param (continuous_const (y:=τ)) (continuous_id (X:=ℝ))
    (fun _ => phase_regular ht false) true i
  have he := joint_ell (continuous_const (y:=τ)) Complex.continuous_ofReal
    (fun _ => length_nonzero ht i)
  exact hs.mul ((continuous_const.mul hu).mul he)

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V14BridgeWideTaylor -/
section
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Wide
open V13.FixedPath
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

def poly (p : Fin 29 → ℝ) (r : ℝ) := ∑ j, p j*r^j.val

theorem taylor :
    ∃ p : Fin 29 → ℝ, (∀ j, |p j| ≤ 10^8) ∧ ∀ r : ℝ, |r| ≤ 1 →
      |truncForce (pinned+0.00026*r) - poly p r| ≤ 5e-27 := by
  obtain ⟨F,h⟩ := truncForce_disk
  let p : Fin 29 → ℝ := fun j => (0.2275:ℝ)^j.val * tcoeff F j.val
  refine ⟨p,?_,?_⟩
  · intro j
    dsimp [p]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (0.2275:ℝ)^j.val)]
    have ha : (0.2275:ℝ)^j.val ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.2275) (by norm_num)
    have hb : (3.5:ℝ)⁻¹^j.val ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3.5⁻¹) (by norm_num)
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans
      ((h.coefficient j.val).trans (mul_le_of_le_one_right (by positivity) hb))
  intro r hr
  have he : poly p r = truncW F 29 (0.2275*r) := by
    rw [poly,truncW,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p]
    rw [mul_pow]
    ring
  have ht := series_tail h (x:=0.2275*r) (r:=0.2275) (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.2275)]
    exact mul_le_of_le_one_right (by norm_num) hr) (by norm_num) 29
  rw [centerRow,show (0.004:ℝ)/3.5*(0.2275*r) = 0.00026*r by ring] at ht
  rw [he]
  exact ht.trans (by norm_num)

theorem powers {r : ℝ} (hr : |r| ≤ 1) (n : ℕ) :
    |r^n - (0:ℝ)^n| ≤ |r| := by
  cases n with
  | zero => simp
  | succ n =>
    rw [zero_pow (by omega : n+1 ≠ 0),sub_zero,pow_succ,abs_mul,abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)

theorem sum29 {a : Fin 29 → ℝ} {e : ℝ} (h : ∀ i, |a i| ≤ e) :
    |∑ i, a i| ≤ 29*e := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i

def slope (i : Fin 29) : ℝ := if i=1 then 5.5316e-11 else 0

theorem linearize {p : Fin 29 → ℝ} (hc : ∀ j, |p j - slope j| ≤ 2e-14)
    {r : ℝ} (hr : |r| ≤ 1) :
    |poly p r - poly p 0 - 5.5316e-11*r| ≤ 5.8e-13*|r| := by
  let a (j : Fin 29) := (p j-slope j)*(r^j.val-(0:ℝ)^j.val)
  have hs : ∑ j, a j = poly p r - poly p 0 - 5.5316e-11*r := by
    simp only [a,sub_mul,mul_sub,Finset.sum_sub_distrib,poly]
    simp [slope,ite_mul]
    ring
  rw [←hs]
  refine (sum29 (e:=2e-14*|r|) ?_).trans (by linarith)
  intro i
  dsimp [a]
  rw [abs_mul]
  exact mul_le_mul (hc i) (powers hr _) (abs_nonneg _) (by norm_num)
end Wits.Gaussian.V14.Inward.Reach.Joint.Wide
end
end
end
