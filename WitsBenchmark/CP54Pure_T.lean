/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP52Receiver
public import WitsBenchmark.CP52Strip


/- Source module: CP52Finite_T_M -/
@[expose] public section

/-! ### CP52Finite_T -/
section
set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x u w : ℝ}

def energy430 (θ : ℝ) : ℤ :=
  ∑ i : Cell, ∑ j : Fin 48, (sf430 (nodeWeight θ i j)+1)*g430 θ i j^2

def boundary430 (θ : ℝ) (i : Cell) (x : ℝ) : ℤ :=
  row430 false θ x (realSignal θ i x)

def edge430 (θ : ℝ) (k : Fin 11) : ℤ :=
  boundary430 θ (leftCell k) (phaseCut θ (free k)) -
  boundary430 θ (rightCell k) (phaseCut θ (free k))

def jumps430 (θ : ℝ) : ℤ :=
  ∑ k : Fin 11, (sf430 (sourcePdf (phaseCut θ (free k)))+1)*edge430 θ k^2

def strip430 (θ : ℝ) (i : Cell) (z : ℝ) : ℤ :=
  row430 true θ 0 (cellSeries θ i z)-sf430 (0.04*pointW (phaseCut θ) i z)

/-- Exact integer targets, with the phase nodes and signal arguments still
    defined as real expressions inside the floor operations. -/
structure IntegerSamples : Prop where
  energy : ∀ j : ℕ, j ≤ 70 →
    10^35*energy430 (phasePoint (node 70 j)) ≤ 299899*(d430:ℤ)^3
  jumps : ∀ j : ℕ, j ≤ 70 →
    10^36*jumps430 (phasePoint (node 70 j)) ≤ 149749*(d430:ℤ)^3
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    10^15*|strip430 (phasePoint (node 70 j)) i (1.15*Real.cos (node 24 k))| ≤ 1149*(d430:ℤ)

theorem rounded_weight (x : ℝ) : x ≤ val430 (sf430 x+1) := by
  rw [phase_add,show val430 1 = eps430 by norm_num [val430,eps430]]
  linarith only [(abs_le.mp (phase_width x)).1]

theorem small_square (h : |u-w| ≤ 1e-24) : w^2 ≤ 1.000001*u^2 + 1.01e-42 := by
  have hs : (u-w)^2 ≤ (1e-24:ℝ)^2 := by
    rw [←sq_abs (u-w)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  linarith only [sq_nonneg (u+1000000*(u-w)),hs]

theorem cert_weighted_square (n : ℤ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : |val430 n-w| ≤ 1e-24) :
    x*w^2 ≤ 1.000001*((↑(((sf430 x+1)*n^2):ℤ):ℝ)/(d430:ℝ)^3) + 1.01e-42 := by
  have he : (↑(((sf430 x+1)*n^2):ℤ):ℝ)/(d430:ℝ)^3 = val430 (sf430 x+1)*val430 n^2 := by
    simp only [val430,Int.cast_mul,Int.cast_pow,div_pow,div_mul_div_comm]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (small_square h) hx).trans ?_
  rw [mul_add,mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (rounded_weight x) (sq_nonneg _)) (by norm_num))
      (mul_le_of_le_one_left (by norm_num) hu)

theorem energy430_bound (ht : |θ-phase| ≤ 0.004) :
    meshEnergy θ ≤ 1.000001*((energy430 θ:ℝ)/(d430:ℝ)^3) + 624*1.01e-42 := by
  unfold meshEnergy energy430
  have he : 624*(1.01e-42:ℝ) = ∑ _ : Cell, ∑ _ : Fin 48, (1.01e-42:ℝ) := by norm_num
  rw [he]
  simp only [Int.cast_sum,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  obtain ⟨hm,hh⟩ := wide_small_weight ht i j
  exact cert_weighted_square _ hm.le hh
    ((wide_g430_short ht (full_phase_grid_exact ht) i j).trans (by norm_num))

theorem edge430_error (ht : |θ-phase| ≤ 0.004) (k : Fin 11) :
    |val430 (edge430 θ k)-edgeGap boundaryMesh θ k| ≤ 1e-24 := by
  let x := phaseCut θ (free k)
  have hl : x = phaseCut θ (leftCell k).castSucc ∨ x = phaseCut θ (leftCell k).succ :=
    Or.inr (congrArg (phaseCut θ) (at_cut k).1.symm)
  have hr : x = phaseCut θ (rightCell k).castSucc ∨ x = phaseCut θ (rightCell k).succ :=
    Or.inl (congrArg (phaseCut θ) (at_cut k).2.symm)
  obtain ⟨hx,hu⟩ := wide_at_seam430 ht _ hl
  have hw := (wide_at_seam430 ht _ hr).2
  rw [edge430,edgeGap,phase_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (full_row430 ht false hx hu)
    (full_row430 ht false hx hw)).trans (by norm_num))

theorem jumps430_bound (ht : |θ-phase| ≤ 0.004) :
    meshJump θ ≤ 1.000001*((jumps430 θ:ℝ)/(d430:ℝ)^3) + 11*1.01e-42 := by
  unfold meshJump jumps430
  have he : 11*(1.01e-42:ℝ) = ∑ _ : Fin 11, (1.01e-42:ℝ) := by norm_num
  rw [he]
  simp only [Int.cast_sum,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  exact cert_weighted_square _ (sourcePdf_pos _).le ((source_upper _).trans (by norm_num))
    (edge430_error ht k)

theorem strip430_error (ht : |θ-phase| ≤ 0.004) (i : Cell) (hz : |x| ≤ 1.15) :
    |val430 (strip430 θ i x)-stripMesh θ i x| ≤ 1e-24 := by
  rw [strip430,phase_sub]
  have hu := (extended_node_near ht i hz).1
  refine (abs_sub_le _ _ _).trans ((add_le_add le_rfl (full_slope430 ht
    (pointW (phaseCut θ) i x) hu)).trans ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (add_le_add (phase_width _) le_rfl).trans (by linarith only [eps430_tiny])

theorem samples_phase (j : ℕ) : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

theorem IntegerSamples.mesh (h : IntegerSamples) : MeshSamples where
  energy := by
    intro j hj
    let θ := phasePoint (node 70 j)
    have hu : 10^35*(energy430 θ:ℝ) ≤ 299899*(d430:ℝ)^3 := by exact_mod_cast h.energy j hj
    have he : (energy430 θ:ℝ)/(d430:ℝ)^3 ≤ 2.99899e-30 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    exact (energy430_bound (samples_phase j)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl).trans (by norm_num))
  jumps := by
    intro j hj
    let θ := phasePoint (node 70 j)
    have hu : 10^36*(jumps430 θ:ℝ) ≤ 149749*(d430:ℝ)^3 := by exact_mod_cast h.jumps j hj
    have he : (jumps430 θ:ℝ)/(d430:ℝ)^3 ≤ 1.49749e-31 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    exact (jumps430_bound (samples_phase j)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl).trans (by norm_num))
  strips := by
    intro i k hk j hj
    let θ := phasePoint (node 70 j)
    let z := 1.15*Real.cos (node 24 k)
    have hz : |z| ≤ 1.15 := by
      unfold z
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1.15)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
    have hu : 10^15*|(strip430 θ i z:ℝ)| ≤ 1149*(d430:ℝ) := by exact_mod_cast h.strips i k hk j hj
    have he : |val430 (strip430 θ i z)| ≤ 1.149e-12 := by
      rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
      linarith only [hu]
    have hh := strip430_error (samples_phase j) i hz
    rw [abs_sub_comm] at hh
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hh)).trans
      ((add_le_add le_rfl he).trans (by norm_num))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

open V13.FixedPath.WideSample

end Wits.Gaussian.V14.Inward.Jumps
end
end

/-! ### CP53Local -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow
set_option maxRecDepth 44000
set_option maxHeartbeats 270000000
set_option autoImplicit false
set_option Elab.async false
variable {τ : ℂ} {x : ℝ}

/-- The ellipse with parameter 5 lies inside the smaller disk of radius .0104. -/
def phaseLarge (τ : ℂ) := ‖τ-(pinned:ℂ)‖ ≤ 0.0105

def dlarge (k : ℕ) := majD 3 k*250
def offUnit (k : ℕ) := if k = 0 then 0 else 1
def relativeSignal (i : Fin 13) (k : ℕ) : ℤ :=
  indexU i 0 k - (if k=1 then 3200000000000000000 else 0)

theorem large_cut_table : ∀ j, 100*scaleVal dlarge (indexCut j) < 134*arcScale := by decide +kernel

theorem large_cell_table : ∀ i, 100*scaleVal dlarge (intervalRow i) < 134*arcScale ∧
    100*(scaleVal dlarge (relativeSignal i)+scaleU dlarge offUnit i) < 39*arcScale ∧
    100*scaleU dlarge (majT 2) i < 150*arcScale ∧
    100*scaleU (majT 3) oneT i < 4500*arcScale ∧
    100*scaleU (majT 3) (majT 2) i < 4600*arcScale := by decide +kernel

theorem large_controls (ht : phaseLarge τ) :
    boundedZ (phaseT τ) (majT 3) ∧ boundedZ (phaseD τ) dlarge := by
  have hh : ‖sArg τ‖ ≤ (↑(3:ℕ):ℝ) := by
    rw [sArg,norm_div,show ‖(0.004:ℂ)‖ = (0.004:ℝ) by norm_num]
    exact (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 0.004)).trans (by norm_num)
  refine ⟨T_major hh,fun k => ?_⟩
  rw [phaseD,dlarge,norm_mul,show ‖(250:ℂ)‖ = (250:ℝ) by norm_num]
  push_cast
  exact mul_le_mul_of_nonneg_right (D_major hh k) (by norm_num)

theorem large_relative (i : Fin 13) (τ : ℂ) :
    phaseOp (relativeSignal i) (phaseD τ) = phaseOp (indexU i 0) (phaseD τ) - 1 := by
  simp only [phaseOp,relativeSignal,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,sub_div]
  congr 1
  simp [apply_ite,ite_mul,phaseD,Ddisk,arcScale]
  norm_num

theorem large_velocity (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖velocityDisk i τ x-1‖ ≤ 0.39 := by
  have hh : boundedZ (offT x) offUnit := by
    intro k
    by_cases h : k = 0
    · simp [offT,offUnit,h]
    simpa only [offT,offUnit,oneT,h,if_false] using real_control hx k
  have hd := (large_controls ht).2
  have he : velocityDisk i τ x-1 = phaseOp (relativeSignal i) (phaseD τ) +
      doubleOp i (phaseD τ) (offT x) := by
    rw [large_relative,←off_constant,velocityDisk]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hb := add_le_add (norm_phaseOp (relativeSignal i) hd) (norm_doubleOp i hd hh)
  rw [←add_div,←Nat.cast_add] at hb
  exact (numerical_limit hb (large_cell_table i).2.1).le.trans (by norm_num)

theorem large_spatial (hx : |x| ≤ 1.15) : boundedZ (rowT x) (majT 2) := by
  have he : ‖(x:ℂ)‖ ≤ (↑(2:ℕ):ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans (by norm_num)
  exact T_major he

theorem large_profile (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖signalDisk i τ x‖ ≤ 45 :=
  (numerical_limit (norm_doubleOp i (large_controls ht).1 (real_control hx))
    (large_cell_table i).2.2.2.1).le.trans (by norm_num)

theorem large_displacement {F : ℂ → ℂ} {K : ℝ} (hd : Differentiable ℂ F)
    (hb : ∀ z, phaseLarge z → ‖deriv F z‖ ≤ K)
    (ht : phaseLarge τ) : ‖F τ-F pinned‖ ≤ K*‖τ-(pinned:ℂ)‖ :=
  Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hd z)
    (fun z hz => hb z (by rw [Metric.mem_closedBall,dist_eq_norm] at hz;exact hz))
    (convex_closedBall (pinned:ℂ) 0.0105) (Metric.mem_closedBall_self (by norm_num))
    (by rw [Metric.mem_closedBall,dist_eq_norm];exact ht)

theorem large_span (ht : phaseLarge τ) (i : Fin 13) :
    ‖diskLength i τ-(phaseLength pinned i:ℂ)‖ ≤ 0.0141 := by
  have hh := large_displacement (F:=diskLength i) (K:=1.34)
    (fun z => (disk_derivatives i z 0).1.differentiableAt)
    (fun z hz => by
      rw [(disk_derivatives i z 0).1.deriv]
      exact (numerical_limit (norm_phaseOp _ (large_controls hz).2)
        (large_cell_table i).1).le.trans (by norm_num)) ht
  rw [show diskLength i pinned = (phaseLength pinned i:ℂ) from length_extension i pinned] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 1.34)).trans (by norm_num))

theorem large_node (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖diskNode i τ x‖ ≤ 50 ∧ |(diskNode i τ x).im| ≤ 0.0141 := by
  have hh := large_displacement (F:=fun a => diskNode i a x) (K:=1.34)
    (fun z => (disk_derivatives i z x).2.2.1.differentiableAt)
    (fun z hz => by
      rw [(disk_derivatives i z x).2.2.1.deriv]
      exact (node_real_bound (g:=phaseD z) (fun j =>
        (numerical_limit (norm_phaseOp _ (large_controls hz).2)
          (large_cut_table j)).trans_le (by norm_num)) hx i).le) ht
  try dsimp only at hh
  rw [diskNode_real,funext switch_zero] at hh
  obtain ⟨ha,_,hb⟩ := small_motion hh (point_radius hx i)
  unfold phaseLarge at ht
  exact ⟨by linarith only [ha,ht],by linarith only [hb,ht]⟩

theorem large_imag (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Fin 13) :
    |(signalDisk i τ x).im-τ.im| ≤ 0.0041 ∧ |(signalDisk i τ x).im| ≤ 0.0146 := by
  have hd (z : ℂ) : HasDerivAt (fun a => signalDisk i a x-a) (velocityDisk i z x-1) z :=
    (signal_calculus i z x).1.sub (hasDerivAt_id' z)
  have hh := large_displacement (F:=fun a => signalDisk i a x-a) (K:=0.39)
    (fun z => (hd z).differentiableAt)
    (fun z hz => by rw [(hd z).deriv];exact large_velocity hz hx i) ht
  have hi := (Complex.abs_im_le_norm _).trans hh
  try dsimp only at hi
  rw [profile_extension,Complex.sub_im,Complex.sub_im,Complex.sub_im,Complex.ofReal_im,
    Complex.ofReal_im,sub_zero,sub_zero] at hi
  have hτ := (Complex.abs_im_le_norm _).trans ht
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hτ
  unfold phaseLarge at ht
  exact ⟨by linarith only [hi,ht],by linarith only [(abs_sub_abs_le_abs_sub _ _).trans hi,hτ,ht]⟩

theorem large_extended (ht : phaseLarge τ) (hx : |x| ≤ 1.15) (i : Fin 13) :
    ‖signalDisk i τ x‖ ≤ 46 ∧ |(signalDisk i τ x).im| ≤ 0.016 ∧ ‖diskNode i τ x‖ ≤ 56 := by
  refine ⟨(numerical_limit (norm_doubleOp i (large_controls ht).1 (large_spatial hx))
    (large_cell_table i).2.2.2.2).le.trans (by norm_num),?_,?_⟩
  · have hh := large_displacement (F:=fun a => signalDisk i a x) (K:=1.5)
      (fun z => (signal_calculus i z x).1.differentiableAt)
      (fun z hz => by
        rw [(signal_calculus i z x).1.deriv]
        exact (numerical_limit (norm_doubleOp i (large_controls hz).2 (large_spatial hx))
          (large_cell_table i).2.2.1).le.trans (by norm_num)) ht
    have hi := (Complex.abs_im_le_norm _).trans hh
    try dsimp only at hi
    rw [profile_extension,Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 1.5)).trans (by norm_num))
  have hl := (norm_sub_norm_le _ _).trans (large_span ht i)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wide_width_positive (by norm_num) i)] at hl
  have hm := (large_node ht (by norm_num : |(0:ℝ)| ≤ 1) i).1
  have he : diskNode i τ x = diskLength i τ/2*(x:ℂ)+diskNode i τ 0 := by
    rw [diskNode,diskNode,nodeOp,nodeOp,diskLength,mul_zero,zero_add]
  rw [Complex.ofReal_zero] at hm
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ?_ hm).trans (by norm_num : (6:ℝ)+50 ≤ 56))
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have hu : ‖diskLength i τ‖/2 ≤ 4.6 := by linarith only [hl,(length_full (by norm_num : |pinned-pinned| ≤ 0.004) i).2]
  exact (mul_le_mul hu hx (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath.WideSample
end
end
end

/- Source module: CP53Rotate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow
open Complex (I)
set_option maxRecDepth 36000
set_option maxHeartbeats 26000000
set_option autoImplicit false
set_option Elab.async false
variable {τ Z L : ℂ} {x y a : ℝ}

def rotateAt (τ : ℂ) (y : ℝ) := Complex.exp (-((y*τ.im:ℝ):ℂ)*I)

theorem rotate_norm (τ : ℂ) (y : ℝ) : ‖rotateAt τ y‖ = 1 := by
  simp [rotateAt,Complex.norm_exp,Complex.mul_re]

theorem large_exponent (ht : phaseLarge τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    |(-((y*τ.im:ℝ):ℂ)*I + cExponent (diskNode i τ x) (signalDisk i τ x) y).im| ≤ 0.94 := by
  obtain ⟨h₁,h₂⟩ := large_node ht hx i
  obtain ⟨h₃,h₄⟩ := large_imag ht hx i
  have hv := (Complex.abs_re_le_norm _).trans (large_profile ht hx i)
  have hh : |(diskNode i τ x).re*(diskNode i τ x).im| ≤ 50*0.0141 := by
    rw [abs_mul];exact mul_le_mul ((Complex.abs_re_le_norm _).trans h₁) h₂ (abs_nonneg _) (by norm_num)
  have hu : |(signalDisk i τ x).re*(signalDisk i τ x).im| ≤ 45*0.0146 := by
    rw [abs_mul];exact mul_le_mul hv h₄ (abs_nonneg _) (by norm_num)
  have hw : |y*((signalDisk i τ x).im-τ.im)| ≤ 60*0.0041 := by
    rw [abs_mul];exact mul_le_mul hy h₃ (abs_nonneg _) (by norm_num)
  rw [Complex.add_im,Complex.mul_im,Complex.neg_re,Complex.ofReal_re,Complex.I_re,
    Complex.I_im,mul_zero,add_zero,mul_one,im_exponent,abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hu).1,
    (abs_le.mp hu).2,(abs_le.mp hw).1,(abs_le.mp hw).2]

theorem rotated_sector (ha : 6.58 ≤ a) (hl : ‖L-(a:ℂ)‖ ≤ 0.0141) (hz : |Z.im| ≤ 0.94) :
    0.5*‖L*Complex.exp Z‖ ≤ (L*Complex.exp Z).re := by
  let w := Complex.exp Z
  have hh : 0.55*‖w‖ ≤ w.re := by
    unfold w
    rw [Complex.exp_re,Complex.norm_exp,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at h
    linarith only [h,Real.one_sub_sq_div_two_le_cos (x:=Z.im)]
  have hp : 0 ≤ a := by linarith only [ha]
  have hn : ‖L‖ ≤ 1.003*a := by
    have ht := (norm_sub_norm_le L (a:ℂ)).trans hl
    rw [Complex.norm_of_nonneg hp] at ht
    linarith only [ht,ha]
  have hd : |(L*w).re-a*w.re| ≤ 0.003*a*‖w‖ := by
    rw [←Complex.re_ofReal_mul,←Complex.sub_re,←sub_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,ha]) (norm_nonneg _)
  change 0.5*‖L*w‖ ≤ (L*w).re
  rw [norm_mul]
  linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hh hp,
    mul_le_mul_of_nonneg_right hn (norm_nonneg w),mul_nonneg hp (norm_nonneg w)]

theorem rotated_kernel (ht : phaseLarge τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    0.5*‖phaseKernel i τ y x‖ ≤ (rotateAt τ y*phaseKernel i τ y x).re ∧
      0 < ‖phaseKernel i τ y x‖ := by
  have hl := large_span ht i
  have hp := (lengths phase_origin i).1
  have hg : diskLength i τ ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,Complex.norm_of_nonneg (by linarith only [hp] : 0 ≤ phaseLength pinned i)] at hl
    linarith only [hl,hp]
  constructor
  · have hh := rotated_sector hp.le hl (large_exponent ht hx hy i)
    rw [Complex.exp_add,mul_left_comm] at hh
    have hw := rotate_norm τ y
    rw [phaseKernel_split,mul_left_comm (rotateAt τ y),Complex.re_ofReal_mul,norm_mul,
      Complex.norm_of_nonneg (by positivity : (0:ℝ) ≤ unitFactor^2/10),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 0.5*‖rotateAt τ y*_‖ ≤ (rotateAt τ y*_).re at hh
    rw [norm_mul (rotateAt τ y),hw,one_mul] at hh
    exact hh
  rw [phaseKernel_split]
  exact norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (by have := norm_pos; positivity)) (mul_ne_zero hg (Complex.exp_ne_zero _)))

theorem rotated_cell (ht : phaseLarge τ) (hy : |y| ≤ 60) (i : Fin 13) :
    0 < (rotateAt τ y * phaseBlend false (phaseKernel i τ y)).re ∧
    ‖phaseBlend false (fun x => phaseKernel i τ y x * signalDisk i τ x)‖ ≤
      90*(rotateAt τ y * phaseBlend false (phaseKernel i τ y)).re := by
  have hf := phase_kernel_cont i τ y
  have hg := hf.fun_mul (phase_signal_cont i τ)
  have hk := (continuous_const (y:=rotateAt τ y)).fun_mul hf
  have hr := Complex.continuous_re.comp hk
  have hab : (-1:ℝ) < 1 := by norm_num
  have hp (x : ℝ) (hx : |x| ≤ 1) : 0 < (rotateAt τ y*phaseKernel i τ y x).re :=
    (mul_pos (by norm_num : (0:ℝ) < 0.5) (rotated_kernel ht hx hy i).2).trans_le
      (rotated_kernel ht hx hy i).1
  simp only [phaseBlend,Bool.false_eq_true,if_false]
  rw [←intervalIntegral.integral_const_mul,phase_re hk]
  constructor
  · exact intervalIntegral.integral_pos hab hr.continuousOn
      (fun x hx => (hp x (abs_le.mpr ⟨hx.1.le,hx.2⟩)).le) ⟨0,by norm_num,hp 0 (by norm_num)⟩
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
    (intervalIntegral.integral_mono_on hab.le (hg.norm.intervalIntegrable _ _)
      ((continuous_const.fun_mul hr).intervalIntegrable _ _) ?_)
  intro x hx
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (large_profile ht (abs_le.mpr hx) i) (norm_nonneg _)).trans ?_
  linarith only [(rotated_kernel ht (abs_le.mpr hx) hy i).1]

theorem rotated_receiver (ht : phaseLarge τ) (hy : |y| ≤ 60) :
    phaseDen false τ y ≠ 0 ∧ ‖phaseReceiver false τ y‖ ≤ 90 := by
  have hp : 0 < (rotateAt τ y*phaseDen false τ y).re := by
    rw [phaseDen,Finset.mul_sum,Complex.re_sum]
    exact Finset.sum_pos (fun i _ => (rotated_cell ht hy i).1) Finset.univ_nonempty
  have hn : phaseDen false τ y ≠ 0 := by
    intro h;rw [h,mul_zero,Complex.zero_re] at hp;exact lt_irrefl _ hp
  refine ⟨hn,?_⟩
  rw [phaseReceiver,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  have he : (rotateAt τ y*phaseDen false τ y).re ≤ ‖phaseDen false τ y‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,rotate_norm,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [phaseNum,phaseDen,Finset.mul_sum,Complex.re_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (rotated_cell ht hy i).2)

theorem large_regular (ht : phaseLarge τ) : regularPhase false τ :=
  fun _ hy => (rotated_receiver ht hy).1

end Wits.Gaussian.V13.FixedPath.WideSample
end
end

/- Source module: CP53Actual_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
set_option maxRecDepth 26000
set_option maxHeartbeats 11000000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem large_point_dominance (q : Bool) (hu : ‖U‖ ≤ 46) (hi : |U.im| ≤ 0.016)
    (hh : ‖Z‖ ≤ 90) (y : ℝ) : ‖cRowPoint q U Z y‖ ≤ polyMajor U.re y := by
  have he : ‖U-Z‖ ≤ 136 := (norm_sub_le _ _).trans ((add_le_add hu hh).trans (by norm_num))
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

theorem large_integral_bound (ht : phaseLarge τ) (hx : |x| ≤ 1.15) (q : Bool) (i : Fin 13) :
    ‖∫ y in (-60:ℝ)..60, cPart false q i τ x y‖ ≤ 80000 := by
  let u := signalDisk i τ x
  have ⟨hu,hi,_⟩ := large_extended ht hx i
  obtain ⟨hm,he⟩ := major_integral u.re
  rw [intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)]
  refine (norm_integral_le_of_norm_le hm.integrableOn ?_).trans
    ((setIntegral_le_integral hm ?_).trans_eq he)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    exact large_point_dominance q hu hi
      (rotated_receiver ht (abs_le.mpr ⟨hy.1.le,hy.2⟩)).2 y
  exact .of_forall fun y => by
    unfold polyMajor
    have := bell_positive (y-u.re)
    positivity

theorem large_row_bound (ht : phaseLarge τ) (hx : |x| ≤ 1.15) (q : Bool) (i : Fin 13) :
    ‖cRow false q i τ x‖ < 81000 := by
  obtain ⟨hs,_,hn⟩ := large_extended ht hx i
  let w := signalDisk i τ x-diskNode i τ x
  have hw : ‖w‖ ≤ 102 := (norm_sub_le _ _).trans ((add_le_add hs hn).trans (by norm_num))
  have hm : ‖if q then w else w^2‖ ≤ 102^2 := by
    split
    · exact hw.trans (by norm_num)
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hw _
  unfold cRow
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
    (large_integral_bound ht hx q i)).trans_lt (by norm_num)

theorem large_pdf_bound (hi : |Z.im| ≤ 0.0141) : ‖cPdf Z‖ ≤ 0.081 := by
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

end Wits.Gaussian.V13.FixedPath.WideSample
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {τ : ℂ} {θ x M ε : ℝ}

def complexEnergy (τ : ℂ) :=
  ∑ i : Cell, ∑ j : Fin 48, (ruleCoeff j:ℂ) *
    phaseSource i τ (ruleNode j) * cRow false true i τ (ruleNode j)^2

def complexEdge (k : Fin 11) (τ : ℂ) :=
  cRow false false (leftCell k) τ 1 - cRow false false (rightCell k) τ (-1)

def complexJumps (τ : ℂ) :=
  ∑ k : Fin 11, cPdf (diskNode (leftCell k) τ 1) * complexEdge k τ ^ 2

theorem complex_energy_diff (ht : phaseLarge τ) :
    DifferentiableAt ℂ complexEnergy τ := by
  unfold complexEnergy
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  exact ((phase_source_diff _ _ _).const_mul _).mul
    ((cRow_diff (large_regular ht) true _ _).pow 2)

theorem complex_jumps_diff (ht : phaseLarge τ) :
    DifferentiableAt ℂ complexJumps τ := by
  unfold complexJumps
  refine DifferentiableAt.fun_sum fun k _ => ?_
  have hn := (disk_derivatives (leftCell k) τ 1).2.2.1.differentiableAt
  have hd : DifferentiableAt ℂ (complexEdge k) τ :=
    (cRow_diff (large_regular ht) false _ 1).sub (cRow_diff (large_regular ht) false _ (-1))
  exact ((((hn.pow 2).div_const _).neg.cexp).const_mul _).mul (hd.pow 2)

theorem large_source (ht : phaseLarge τ) (hx : |x| ≤ 1) (i : Cell) :
    ‖phaseSource i τ x‖ ≤ 0.4 := by
  have hl := (norm_sub_norm_le _ _).trans (large_span ht i)
  have hp := (lengths phase_origin i)
  rw [Complex.norm_of_nonneg (by linarith only [hp.1] : 0 ≤ phaseLength pinned i)] at hl
  have hg : ‖diskLength i τ‖ ≤ 9.1 := by linarith only [hl,hp.2]
  change ‖diskLength i τ/2*cPdf (diskNode i τ x)‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_ofNat]
  exact (mul_le_mul (div_le_div_of_nonneg_right hg (by norm_num))
    (large_pdf_bound (large_node ht hx i).2) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem complex_energy_bound (ht : phaseLarge τ) :
    ‖complexEnergy τ‖ ≤ 1e15 := by
  unfold complexEnergy
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ : Cell, ∑ _ : Fin 48, (1e10:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hj := (nodes_checked j).2.le
  have hw : |ruleCoeff j| ≤ 2.01 :=
    (Finset.single_le_sum (f:=fun k => |ruleCoeff k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ j)).trans weights_norm
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul hw (large_source ht hj i) (norm_nonneg _) (by norm_num))
    (pow_le_pow_left₀ (norm_nonneg _) (large_row_bound ht (hj.trans (by norm_num)) true i).le 2)
    (sq_nonneg _) (by norm_num)).trans (by norm_num)

theorem complex_jumps_bound (ht : phaseLarge τ) : ‖complexJumps τ‖ ≤ 1e15 := by
  unfold complexJumps
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ : Fin 11, (1e10:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun k _ => ?_
  have hu := (large_node ht (by norm_num : |(1:ℝ)| ≤ 1) (leftCell k)).2
  rw [Complex.ofReal_one] at hu
  have he : ‖complexEdge k τ‖ ≤ 162000 := by
    unfold complexEdge
    exact (norm_sub_le _ _).trans ((add_le_add
      (large_row_bound ht (by norm_num) false _).le
      (large_row_bound ht (by norm_num) false _).le).trans (by norm_num))
  rw [norm_mul,norm_pow]
  exact (mul_le_mul (large_pdf_bound hu) (pow_le_pow_left₀ (norm_nonneg _) he _)
    (sq_nonneg _) (by norm_num)).trans (by norm_num)

def diskChart (z : ℂ) := (pinned:ℂ) + 0.004*z

theorem phase_ellipse (z : ℂ) (hz : ‖z‖ ∈ Icc 1 5) : phaseLarge (diskChart (jouk z)) := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
  have h : ‖z‖+‖z‖⁻¹ ≤ 5.2 := by
    rw [←one_div,←le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2),hz.2]
  have hb : ‖jouk z‖ ≤ 2.6 := by
    rw [jouk,norm_div]
    have hs := norm_add_le z z⁻¹
    rw [norm_inv] at hs
    norm_num
    linarith only [hs,h]
  rw [phaseLarge,diskChart,add_sub_cancel_left,norm_mul,show ‖(0.004:ℂ)‖ = (0.004:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.004)).trans (by norm_num)

theorem physical_ellipse {a : ℝ → ℝ} {F : ℂ → ℂ}
    (hd : ∀ τ, phaseLarge τ → DifferentiableAt ℂ F τ)
    (hm : ∀ τ, phaseLarge τ → ‖F τ‖ ≤ M)
    (ha : ∀ θ : ℝ, |θ-phase| ≤ 0.004 → |a θ-(F θ).re| ≤ ε) :
    PhaseApprox a M ε := by
  refine ⟨fun z => F (diskChart z),⟨by norm_num,?_,?_⟩,?_⟩
  · intro z hz
    exact (hd _ (phase_ellipse z hz)).comp (jouk z)
      (show DifferentiableAt ℂ diskChart (jouk z) by unfold diskChart;fun_prop)
  · intro z hz
    exact hm _ (phase_ellipse z ⟨by rw [hz];norm_num,hz.le⟩)
  intro t _
  have he : diskChart (Real.cos t) = ((phasePoint t:ℝ):ℂ) := by
    unfold diskChart phasePoint
    push_cast
    norm_num
    rfl
  dsimp only
  rw [he]
  apply ha
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x u w t : ℝ}

def truncatedSlope (θ : ℝ) (i : Cell) (j : Fin 48) :=
  shortRow true (fitted0 θ) (nodePoint θ i j) (nodeSignal θ i j)

theorem value_energy (ht : |θ-phase| ≤ 0.004) :
    (complexEnergy θ).re =
      ∑ i : Cell, ∑ j : Fin 48, nodeWeight θ i j*truncatedSlope θ i j^2 := by
  have eq : complexEnergy θ =
      ((∑ i : Cell, ∑ j : Fin 48, nodeWeight θ i j*truncatedSlope θ i j^2:ℝ):ℂ) := by
    unfold complexEnergy
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hw : ruleCoeff j*sourceW (phaseCut θ) i (ruleNode j) = nodeWeight θ i j := by
      rw [sourceW,nodeWeight,mul_assoc]
      rfl
    rw [real_phase_source,phase_real_row ht,←Complex.ofReal_mul,hw,
      truncatedSlope,nodeSignal,nodePoint,wide_from_cell ht,Complex.ofReal_mul,Complex.ofReal_pow]
    rfl
  rw [eq,Complex.ofReal_re]

theorem square_transfer (hp : 0 ≤ t) (ht : t ≤ 1) (hu : |u| ≤ 20000) (hw : |w| ≤ 20000)
    (hd : |u-w| ≤ 2/10^42) : |t*u^2-t*w^2| ≤ 8e-38 := by
  rw [←mul_sub,abs_mul,abs_of_nonneg hp]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans ?_
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hu hw)) hd (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem error_energy (ht : |θ-phase| ≤ 0.004) :
    |originalEnergy classical θ-(complexEnergy θ).re| ≤ 1e-33 := by
  have he := (source_energy_error ht).le
  rw [abs_sub_comm] at he
  refine (abs_sub_le _ (sourceEnergy θ) _).trans
    ((add_le_add he ?_).trans (by norm_num : (3:ℝ)/10^39 + 624*8e-38 ≤ 1e-33))
  rw [source_grid ht,value_energy ht,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _ : Cell, ∑ _ : Fin 48, (8e-38:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨hm,hh⟩ := wide_small_weight ht i j
  have hx : |nodePoint θ i j| ≤ 50 :=
    (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have hu := (wide_grid_amplitude ht i j).le
  have hr := wide_fitted_range ht
  exact square_transfer hm.le hh ((real_row_range hr hu hx true).trans (by norm_num))
    ((short_range (measurable_fit θ) hr hu hx true).le.trans (by norm_num))
    ((real_trunc (measurable_fit θ) hr hu true _).le.trans (by norm_num))

theorem edge_real (ht : |θ-phase| ≤ 0.004) (k : Fin 11) :
    complexEdge k θ = (edgeGap cutRow60 θ k:ℂ) := by
  rw [complexEdge,phase_real_row ht,phase_real_row ht,←phase_cell_value ht,←phase_cell_value ht,
    (phase_endpoints θ (leftCell k)).1,(phase_endpoints θ (rightCell k)).2,edgeGap,
    (at_cut k).1,(at_cut k).2,Complex.ofReal_sub]
  rfl

theorem value_jumps (ht : |θ-phase| ≤ 0.004) :
    (complexJumps θ).re =
      ∑ k : Fin 11, sourcePdf (phaseCut θ (free k))*edgeGap cutRow60 θ k^2 := by
  have he (k : Fin 11) : diskNode (leftCell k) θ 1 = (phaseCut θ (free k):ℂ) := by
    simpa only [Complex.ofReal_one,(phase_endpoints θ (leftCell k)).1,(at_cut k).1] using
      diskNode_real (leftCell k) θ 1
  simp only [complexJumps,he,cPdf_real,edge_real ht,←Complex.ofReal_pow,←Complex.ofReal_mul,
    Complex.re_sum,Complex.ofReal_re]

theorem edge_truncation (ht : |θ-phase| ≤ 0.004) (i : Cell)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    |boundaryActual θ i x| ≤ 10000 ∧ |cutRow60 θ i x| ≤ 10000 ∧
      |boundaryActual θ i x-cutRow60 θ i x| ≤ 1/10^42 := by
  have hu := wide_cell_signal ht (wide_near_node ht i he).1
  have hx := (wide_cell_radius ht (wide_near_node ht i he).1).le
  have hr := wide_fitted_range ht
  exact ⟨(real_row_range hr hu hx false).trans (by norm_num),
    (short_range (measurable_fit θ) hr hu hx false).le.trans (by norm_num),
    (real_trunc (measurable_fit θ) hr hu false _).le⟩

theorem error_jumps (ht : |θ-phase| ≤ 0.004) :
    |jumpEnergy classical θ-(complexJumps θ).re| ≤ 1e-33 := by
  have he : jumpEnergy classical θ =
      ∑ k : Fin 11, sourcePdf (phaseCut θ (free k)) * edgeGap boundaryActual θ k ^ 2 := by
    unfold jumpEnergy Weighted.normSq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gap_actual ht,nodal,Inward.Reach.Joint.cuts_eq,Inward.Reach.density_same]
  rw [he,value_jumps ht,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _ : Fin 11, (8e-38:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun k _ => ?_
  let x := phaseCut θ (free k)
  have hl : x = phaseCut θ (leftCell k).castSucc ∨ x = phaseCut θ (leftCell k).succ :=
    Or.inr (congrArg (phaseCut θ) (at_cut k).1.symm)
  have hr : x = phaseCut θ (rightCell k).castSucc ∨ x = phaseCut θ (rightCell k).succ :=
    Or.inl (congrArg (phaseCut θ) (at_cut k).2.symm)
  obtain ⟨a,b,c⟩ := edge_truncation ht _ hl
  obtain ⟨d,e,f⟩ := edge_truncation ht _ hr
  unfold edgeGap
  refine square_transfer (sourcePdf_pos _).le ((source_upper _).trans (by norm_num))
    ((abs_sub _ _).trans ((add_le_add a d).trans (by norm_num)))
    ((abs_sub _ _).trans ((add_le_add b e).trans (by norm_num))) ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add c f).trans (by norm_num))

theorem true_strips (i : Cell) (z : ℝ) :
    PhaseApprox (fun u => onCell classical i u z) 1e5 1e-30 := by
  let x := 1.15*Real.cos z
  have hx : |x| ≤ 1.15 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  refine physical_ellipse (F:=fun t => cRow false true i t x)
    (fun _ ht => cRow_diff (large_regular ht) true i x)
    (fun _ ht => (large_row_bound ht hx true i).le.trans (by norm_num)) ?_
  intro θ ht
  have hi : inCell i 1.15 θ z = pointW (phaseCut θ) i x := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    unfold x
    ring
  try dsimp only
  rw [onCell,hi,physical_source_row classical ht,actual_fitted ht,phase_real_row ht,Complex.ofReal_re]
  exact (real_trunc (measurable_fit θ) (wide_fitted_range ht) (extended_node_near ht i hx).1
    true (pointW (phaseCut θ) i x)).le.trans (by norm_num)

theorem actual_approximations : PhaseApproximations classical where
  energy := physical_ellipse (F:=complexEnergy) (fun _ ht => complex_energy_diff ht)
    (fun _ ht => complex_energy_bound ht) (fun _ ht => error_energy ht)
  jumps := physical_ellipse (F:=complexJumps) (fun _ ht => complex_jumps_diff ht)
    (fun _ ht => complex_jumps_bound ht) (fun _ ht => error_jumps ht)
  strips := fun i k _ => true_strips i (node 24 k)

theorem nominal_from_integers (h : IntegerSamples) (ht : |θ-phase| ≤ 0.002) :
    NominalTests classical θ := nominal_from_mesh actual_approximations h.mesh.rows ht

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
open V13.FixedPath.WideSample
end Wits.Gaussian.V14.Inward.Jumps
end
end

/- Source module: CP54Rounded_T -/
@[expose] public section

set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Bernstein.Round
set_option autoImplicit false
set_option maxHeartbeats 38000000
set_option maxRecDepth 40000
set_option Elab.async false
variable {θ ϕ x y : ℝ}

def decimalPi : ℝ := 3.141592653589793238462643383279502884197169399375105820974944

theorem decimal_pi_cos : |Real.cos (decimalPi/2)| ≤ 1e-56 := by
  have h₁ := cosine_remainder 26 (decimalPi/2) (by norm_num [decimalPi])
  have h₂ : Bernstein.Round.term (2*26) (decimalPi/2) ≤ 4e-57 := by norm_num [decimalPi,Bernstein.Round.term,Nat.factorial]
  have h₃ : |Csum 26 (decimalPi/2)| ≤ 4e-57 := by
    rw [abs_le]
    norm_num [Csum,decimalPi,Bernstein.Round.term,Finset.sum_range_succ,Nat.factorial]
  exact (transport (h₁.trans h₂) h₃).trans (by norm_num)

theorem decimal_pi : |decimalPi-Real.pi| ≤ 4e-56 := by
  let t := decimalPi/2-Real.pi/2
  have ht : |t| ≤ Real.pi/2 := by
    unfold t decimalPi
    exact abs_le.mpr (by constructor <;> linarith only [Real.pi_gt_three])
  have ha : |Real.sin t| ≤ 1e-56 := by
    unfold t
    rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_sub,abs_neg]
    exact decimal_pi_cos
  have b := (Real.mul_abs_le_abs_sin ht).trans ha
  have e : decimalPi-Real.pi = 2*t := by unfold t;ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at b
  linarith only [b,Real.pi_lt_four]

theorem cos_difference (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((x+y)/2))
    (by norm_num : (0:ℝ) ≤ 2)) (show |Real.sin ((x-y)/2)| ≤ |(x-y)/2| from Real.abs_sin_le_abs)
    (abs_nonneg _) (by norm_num)
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
  exact h.trans_eq (by ring)

def roundedCos (n j : ℕ) :=
  max (-1:ℝ) (min 1 (⌊Csum 34 (decimalPi*j/n)*10^55⌋/10^55:ℝ))

theorem rounded_bound (n j : ℕ) : |roundedCos n j| ≤ 1 := by
  rw [abs_le,roundedCos]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem rounded_error {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    |roundedCos n j-Real.cos (node n j)| ≤ 2e-55 := by
  let t : ℝ := decimalPi*j/n
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have ht : 0 ≤ t := by unfold t decimalPi;positivity
  have hu : t ≤ 4 := by
    unfold t
    rw [div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left hj' (by norm_num [decimalPi] : 0 ≤ decimalPi)).trans
      (mul_le_mul_of_nonneg_right (by norm_num [decimalPi]) hp.le)
  have he : |t-node n j| ≤ 4e-56 := by
    rw [show t-node n j = (decimalPi-Real.pi)*(j/n) by unfold node t;ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/n)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hp).mpr hj')).trans decimal_pi
  have hr : Bernstein.Round.term (2*34) t ≤ 4e-56 := by
    unfold Bernstein.Round.term
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hu _)
      (Nat.cast_nonneg _)).trans (by norm_num [Nat.factorial])
  have hc := (cosine_remainder 34 t ht).trans hr
  have hs := (cos_difference t (node n j)).trans he
  let u := Csum 34 t
  have hf : |(⌊u*10^55⌋/10^55:ℝ)-u| ≤ 1e-55 := by
    have hd : (0:ℝ)<10^55 := by positivity
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hd,div_le_iff₀ hd]
    constructor
    · rw [add_mul,show -1e-55*(10^55:ℝ)=-1 by norm_num,add_comm,←sub_eq_add_neg]
      exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)).le
    · rw [add_mul]
      exact (Int.floor_le _).trans (le_add_of_nonneg_left (by positivity))
  have h := Real.abs_cos_le_one (node n j)
  change |max (-1:ℝ) (min 1 (⌊u*10^55⌋/10^55:ℝ))-Real.cos (node n j)| ≤ _
  have hh : |(⌊u*10^55⌋/10^55:ℝ)-Real.cos (node n j)| ≤ 2e-55 := by
    rw [abs_sub_comm] at hc
    exact (abs_sub_le _ u _).trans
      ((add_le_add hf ((abs_sub_le _ (Real.cos t) _).trans (add_le_add hc hs))).trans (by norm_num))
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  have hh' := abs_le.mp hh
  have h' := abs_le.mp h
  exact ⟨le_trans (le_min (by linarith only [h'.2]) (by linarith only [hh'.1]))
      (le_max_right _ _),max_le (by linarith only [h'.1]) ((min_le_right _ _).trans
      (by linarith only [hh'.2]))⟩

def roundedPhase (j : ℕ) := phase+0.004*roundedCos 70 j
def roundedCell (k : ℕ) := 1.15*roundedCos 24 k

theorem rounded_phase (j : ℕ) : |roundedPhase j-phase| ≤ 0.004 := by
  rw [roundedPhase,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
  exact mul_le_of_le_one_right (by norm_num) (rounded_bound _ _)

theorem rounded_cell (k : ℕ) : |roundedCell k| ≤ 1.15 := by
  rw [roundedCell,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
  exact mul_le_of_le_one_right (by norm_num) (rounded_bound _ _)

theorem phase_difference {j : ℕ} (hj : j ≤ 70) :
    |phasePoint (node 70 j)-roundedPhase j| ≤ 8e-58 := by
  rw [phasePoint,roundedPhase,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ)<0.004)]
  exact (mul_le_mul_of_nonneg_left (rounded_error (by decide) hj) (by norm_num)).trans (by norm_num)

theorem position_difference {k : ℕ} (hk : k ≤ 24) :
    |1.15*Real.cos (node 24 k)-roundedCell k| ≤ 2.3e-55 := by
  rw [roundedCell,←mul_sub,abs_mul,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
  exact (mul_le_mul_of_nonneg_left (rounded_error (by decide) hk) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Metric
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {θ ϕ x y : ℝ} {F : ℂ → ℂ}

/-- A uniform Cauchy estimate on a smaller concentric closed disk. -/
theorem disk_lip {r M : ℝ} {c : ℂ}
    (hd : ∀ z ∈ closedBall c (r+0.005), DifferentiableAt ℂ F z)
    (hb : ∀ z ∈ closedBall c (r+0.005), ‖F z‖ ≤ M)
    (hx : (x:ℂ) ∈ closedBall c r) (hy : (y:ℂ) ∈ closedBall c r) :
    |(F x).re-(F y).re| ≤ M*0.005⁻¹*|x-y| := by
  have hh (z : ℂ) (hz : z ∈ closedBall c r) :
      closedBall z 0.005 ⊆ closedBall c (r+0.005) := by
    intro u hu
    rw [mem_closedBall] at hz hu ⊢
    exact (dist_triangle u z c).trans ((add_le_add hu hz).trans_eq (add_comm _ _))
  have h₁ (z : ℂ) (hz : z ∈ closedBall c r) : DifferentiableAt ℂ F z :=
    hd z (hh z hz (mem_closedBall_self (by norm_num)))
  have h₂ (z : ℂ) (hz : z ∈ closedBall c r) : ‖deriv F z‖ ≤ M*0.005⁻¹ :=
    phase_deriv_estimate (by norm_num : (0:ℝ)<0.005)
      (fun u hu => (hd u (hh z hz hu)).differentiableWithinAt) (fun u hu => hb u (hh z hz hu))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le h₁ h₂ (convex_closedBall c r) hy hx
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  rw [←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

theorem rounded_phase_lip {j : ℕ} (hj : j ≤ 70)
    (hd : ∀ z, phaseLarge z → DifferentiableAt ℂ F z)
    (hb : ∀ z, phaseLarge z → ‖F z‖ ≤ 1e15) :
    |(F (phasePoint (node 70 j))).re-(F (roundedPhase j)).re| ≤ 2e-40 := by
  have hs (z : ℂ) (hz : z ∈ closedBall (pinned:ℂ) (0.004+0.005)) : phaseLarge z := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hz.trans (by norm_num)
  have he := disk_lip (F:=F) (r:=0.004) (c:=(pinned:ℂ)) (M:=1e15)
    (x:=phasePoint (node 70 j)) (y:=roundedPhase j)
    (fun z hz => hd z (hs z hz)) (fun z hz => hb z (hs z hz))
    (by rw [mem_closedBall,dist_eq_norm];exact disk_real (samples_phase j))
    (by rw [mem_closedBall,dist_eq_norm];exact disk_real (rounded_phase j))
  exact he.trans ((mul_le_mul_of_nonneg_left (phase_difference hj)
    (by norm_num : (0:ℝ) ≤ 1e15*0.005⁻¹)).trans (by norm_num))

theorem rounded_energy_diff {j : ℕ} (hj : j ≤ 70) :
    |originalEnergy classical (phasePoint (node 70 j))-meshEnergy (roundedPhase j)| ≤ 3.1e-33 := by
  have hh := rounded_phase_lip (F:=complexEnergy) hj (fun _ => complex_energy_diff)
    (fun _ => complex_energy_bound)
  have hs := abs_sub_le (originalEnergy classical (phasePoint (node 70 j)))
    (complexEnergy (phasePoint (node 70 j))).re (complexEnergy (roundedPhase j)).re
  have ht := error_energy (rounded_phase j)
  rw [abs_sub_comm] at ht
  have hm := mesh_energy_error (rounded_phase j)
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hs.trans (add_le_add (error_energy (samples_phase j)) hh))
    ((abs_sub_le _ _ _).trans (add_le_add ht hm.le))).trans (by norm_num))

theorem rounded_jump_diff {j : ℕ} (hj : j ≤ 70) :
    |jumpEnergy classical (phasePoint (node 70 j))-meshJump (roundedPhase j)| ≤ 2.3e-33 := by
  have hh := rounded_phase_lip (F:=complexJumps) hj (fun _ => complex_jumps_diff)
    (fun _ => complex_jumps_bound)
  have hs := abs_sub_le (jumpEnergy classical (phasePoint (node 70 j)))
    (complexJumps (phasePoint (node 70 j))).re (complexJumps (roundedPhase j)).re
  have ht := error_jumps (rounded_phase j)
  rw [abs_sub_comm] at ht
  have hm := mesh_jump_error (rounded_phase j)
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hs.trans (add_le_add (error_jumps (samples_phase j)) hh))
    ((abs_sub_le _ _ _).trans (add_le_add ht hm.le))).trans (by norm_num))

theorem slope_approx (ht : |θ-phase| ≤ 0.004) (i : Cell) (hx : |x| ≤ 1.15) :
    |rowG (fitted0 θ) θ i x - (cRow false true i θ x).re| ≤ 1e-42 := by
  rw [phase_real_row ht,Complex.ofReal_re]
  exact (real_trunc (measurable_fit θ) (wide_fitted_range ht) (extended_node_near ht i hx).1
    true (pointW (phaseCut θ) i x)).le.trans (by norm_num)

theorem rounded_slope_phase {j : ℕ} (hj : j ≤ 70) (i : Cell) (hx : |x| ≤ 1.15) :
    |rowG (fitted0 (phasePoint (node 70 j))) (phasePoint (node 70 j)) i x -
      rowG (fitted0 (roundedPhase j)) (roundedPhase j) i x| ≤ 3e-40 := by
  have hh := rounded_phase_lip (F:=fun z => cRow false true i z x) hj
    (fun _ ht => cRow_diff (large_regular ht) true i x)
    (fun _ ht => (large_row_bound ht hx true i).le.trans (by norm_num))
  have ht := slope_approx (rounded_phase j) i hx
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ _ _).trans ((add_le_add (slope_approx (samples_phase j) i hx)
    ((abs_sub_le _ _ _).trans (add_le_add hh ht))).trans (by norm_num))

theorem rounded_slope_cell (ht : |θ-phase| ≤ 0.004) {k : ℕ} (hk : k ≤ 24) (i : Cell) :
    |rowG (fitted0 θ) θ i (1.15*Real.cos (node 24 k)) -
      rowG (fitted0 θ) θ i (roundedCell k)| ≤ 5e-48 := by
  let f := functionRow true (fitted0 θ) θ i
  have h := wide_fitted_range ht
  have hb (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (1.15+0.005)) : ‖f z‖ ≤ 1e5 := by
    rw [mem_closedBall,dist_zero_right] at hz
    exact (wide_complex_row_limit ht h (hz.trans (by norm_num)) i true).le.trans (by norm_num)
  have he := disk_lip (F:=f) (x:=1.15*Real.cos (node 24 k)) (y:=roundedCell k)
    (fun z _ => function_row_diff true (measurable_fit θ) h θ i z) hb
    (by rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_mul,
          abs_of_pos (by norm_num : (0:ℝ) < 1.15)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _))
    (by rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs];exact rounded_cell k)
  unfold f at he
  rw [real_G,real_G,Complex.ofReal_re,Complex.ofReal_re] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (position_difference hk)
    (by norm_num : (0:ℝ) ≤ 1e5*0.005⁻¹)).trans (by norm_num))

theorem rounded_strip_diff {j k : ℕ} (hj : j ≤ 70) (hk : k ≤ 24) (i : Cell) :
    |onCell classical i (phasePoint (node 70 j)) (node 24 k) -
      val430 (strip430 (roundedPhase j) i (roundedCell k))| ≤ 5.1e-14 := by
  let x := 1.15*Real.cos (node 24 k)
  let θ := phasePoint (node 70 j)
  have hx : |x| ≤ 1.15 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1.15)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hi : inCell i 1.15 θ (node 24 k) = pointW (phaseCut θ) i x := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    unfold x
    ring
  have h₀ := rounded_slope_phase hj i hx
  have h₁ := rounded_slope_cell (rounded_phase j) hk i
  have h₂ := strip_error (rounded_phase j) i (rounded_cell k)
  have h₃ := strip430_error (rounded_phase j) i (rounded_cell k)
  rw [abs_sub_comm] at h₃
  change |onCell classical i θ _ - _| ≤ _
  rw [onCell,hi,physical_source_row classical (samples_phase j),actual_fitted (samples_phase j)]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₀ ((abs_sub_le _ _ _).trans
    (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))))).trans (by norm_num))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x w : ℝ}

def weightedEnergy (θ : ℝ) : ℤ :=
  ∑ i : Cell, ∑ j : Fin 48, (weight430 θ i j+10261)*g430 θ i j^2

def weightedJumps (θ : ℝ) : ℤ :=
  ∑ k : Fin 11, (source430 (phaseCut θ (free k))+1026)*edge430 θ k^2

/-- Phase, position, density and likelihood inputs use rational operations
    and integer floors. The inequalities themselves are over integers. -/
structure RationalSamples : Prop where
  energy : ∀ j : ℕ, j ≤ 70 → 10^32*weightedEnergy (roundedPhase j) ≤ 299*(d430:ℤ)^3
  jumps : ∀ j : ℕ, j ≤ 70 → 10^33*weightedJumps (roundedPhase j) ≤ 147*(d430:ℤ)^3
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    10^14*|strip430 (roundedPhase j) i (roundedCell k)| ≤ 114*(d430:ℤ)

theorem rounded_square (m n : ℤ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hm : x ≤ val430 m) (h : |val430 n-w| ≤ 1e-24) :
    x*w^2 ≤ 1.000001*((↑((m*n^2):ℤ):ℝ)/(d430:ℝ)^3) + 1.01e-42 := by
  have he : (↑((m*n^2):ℤ):ℝ)/(d430:ℝ)^3 = val430 m*val430 n^2 := by
    simp only [val430,Int.cast_mul,Int.cast_pow,div_pow,div_mul_div_comm]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (small_square h) hx).trans ?_
  rw [mul_add,mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (by norm_num))
      (mul_le_of_le_one_left (by norm_num) hu)

theorem energy_enclosure (ht : |θ-phase| ≤ 0.004) :
    meshEnergy θ ≤ 1.000001*((weightedEnergy θ:ℝ)/(d430:ℝ)^3) + 624*1.01e-42 := by
  unfold meshEnergy weightedEnergy
  have he : 624*(1.01e-42:ℝ) = ∑ _ : Cell, ∑ _ : Fin 48, (1.01e-42:ℝ) := by norm_num
  rw [he]
  simp only [Int.cast_sum,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  obtain ⟨hm,hh⟩ := wide_small_weight ht i j
  have hw : nodeWeight θ i j ≤ val430 (weight430 θ i j+10261) := by
    have h₀ : val430 10261 = 10261*eps430 := by
      rw [val430,eps430,mul_one_div]
      norm_num
    rw [phase_add,h₀]
    linarith only [(abs_le.mp (wide_node_weight_error ht i j)).1]
  exact rounded_square _ _ hm.le hh hw
    ((wide_g430_short ht (full_phase_grid_exact ht) i j).trans (by norm_num))

theorem jumps_enclosure (ht : |θ-phase| ≤ 0.004) :
    meshJump θ ≤ 1.000001*((weightedJumps θ:ℝ)/(d430:ℝ)^3) + 11*1.01e-42 := by
  unfold meshJump weightedJumps
  have he : 11*(1.01e-42:ℝ) = ∑ _ : Fin 11, (1.01e-42:ℝ) := by norm_num
  rw [he]
  simp only [Int.cast_sum,Finset.sum_div,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let x := phaseCut θ (free k)
  have hx : |x| ≤ 50 :=
    (wide_at_seam430 ht (leftCell k)
      (Or.inr (congrArg (phaseCut θ) (at_cut k).1.symm))).1
  have hw : sourcePdf x ≤ val430 (source430 x+1026) := by
    have h₀ : val430 1026 = 1026*eps430 := by
      rw [val430,eps430,mul_one_div]
      norm_num
    rw [phase_add,h₀]
    linarith only [(abs_le.mp (phase_source hx)).1]
  exact rounded_square _ _ (sourcePdf_pos _).le ((source_upper _).trans (by norm_num))
    hw (edge430_error ht k)

theorem RationalSamples.physical (h : RationalSamples) : PhysicalNodes classical where
  energy := by
    intro j hj
    let θ := roundedPhase j
    have hu : 10^32*(weightedEnergy θ:ℝ) ≤ 299*(d430:ℝ)^3 := by exact_mod_cast h.energy j hj
    have he : (weightedEnergy θ:ℝ)/(d430:ℝ)^3 ≤ 2.99e-30 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    have hh := energy_enclosure (rounded_phase j)
    linarith only [(abs_le.mp (rounded_energy_diff hj)).2,he,hh]
  jumps := by
    intro j hj
    let θ := roundedPhase j
    have hu : 10^33*(weightedJumps θ:ℝ) ≤ 147*(d430:ℝ)^3 := by exact_mod_cast h.jumps j hj
    have he : (weightedJumps θ:ℝ)/(d430:ℝ)^3 ≤ 1.47e-31 := by
      rw [div_le_iff₀ (pow_pos d430_pos _)]
      linarith only [hu]
    have hh := jumps_enclosure (rounded_phase j)
    linarith only [(abs_le.mp (rounded_jump_diff hj)).2,he,hh]
  strips := by
    intro i k hk j hj
    let θ := roundedPhase j
    let z := roundedCell k
    have hu : 10^14*|(strip430 θ i z:ℝ)| ≤ 114*(d430:ℝ) := by exact_mod_cast h.strips i k hk j hj
    have he : |val430 (strip430 θ i z)| ≤ 1.14e-12 := by
      rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
      linarith only [hu]
    linarith only [he,(abs_sub_abs_le_abs_sub _ _).trans (rounded_strip_diff hj hk i)]

theorem nominal_from_rational (h : RationalSamples) (ht : |θ-phase| ≤ 0.002) :
    NominalTests classical θ :=
  nominal_from_nodes actual_approximations h.physical ht (full_cell_error classical (ht.trans (by norm_num)))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

open V13.FixedPath.WideSample

end Wits.Gaussian.V14.Inward.Jumps
end
end

/- Source module: CP55Even_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ t u v : ℝ}

theorem norm35 (ht : t ∈ Icc (0:ℝ) Real.pi) : lebesgue 35 t < 3.4 := by
  refine norm_bound (by decide) ht (by norm_num) ?_
  apply Interpolation.numerical (m:=4146807)
  · decide +kernel
  all_goals norm_num

def lob35 (t : ℝ) (j : ℕ) := |Interpolation.cardinal 35 j t|

theorem lob35_sum (ht : t ∈ Icc (0:ℝ) Real.pi) :
    ∑ j ∈ Finset.range 36, lob35 t j ≤ 3.4 := by
  simp only [lob35,magnitude]
  exact (norm35 ht).le

theorem interp35_sq (ht : t ∈ Icc (0:ℝ) Real.pi) (f : ℝ → ℝ) :
    interp 35 f t ^ 2 ≤
      3.4*∑ j ∈ Finset.range 36, lob35 t j * f (node 35 j)^2 := by
  let a (j : ℕ) := Real.sqrt (lob35 t j)
  have ha (j : ℕ) : a j ^ 2 = lob35 t j := Real.sq_sqrt (abs_nonneg _)
  have hx := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 36) a
    (fun j => a j*|f (node 35 j)|)
  have hs : ∑ j ∈ Finset.range 36, a j*(a j*|f (node 35 j)|) =
      ∑ j ∈ Finset.range 36, lob35 t j*|f (node 35 j)| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←mul_assoc,←sq,ha]
  rw [hs] at hx
  simp only [mul_pow,ha,sq_abs] at hx
  have he : |interp 35 f t| ≤ ∑ j ∈ Finset.range 36, lob35 t j*|f (node 35 j)| := by
    unfold interp
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => (abs_mul _ _).le
  rw [←sq_abs (interp 35 f t)]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (hx.trans
    (mul_le_mul_of_nonneg_right (lob35_sum ht)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))

theorem expand35 {a : ℝ → ℝ} (hp : PhaseApprox a 2e5 0)
    (ht : t ∈ Icc (0:ℝ) Real.pi) :
    |a (phasePoint t) - interp 35 (fun x => a (phasePoint x)) t| ≤ 1e-18 := by
  obtain ⟨F,hf,h⟩ := hp
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) Real.pi) :
      a (phasePoint x) = (F (Real.cos x)).re :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (h x hx))
  have h₀ : Expansion 2e5 5 (fun x => a (phasePoint x)) := by
    obtain ⟨g,hg,hs⟩ := hf.expands
    refine ⟨g,hg,fun x hx => ?_⟩
    dsimp only
    rw [he x hx]
    exact hs x hx
  refine (error_from_modes (by decide) ht (by norm_num) (by norm_num) h₀).trans ?_
  rw [value_eq (by norm_num : (1:ℝ)<5)]
  norm_num

theorem smooth35 (h : |u-v| ≤ 1e-18) : u^2 ≤ 1.1*v^2+1.1e-35 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  nlinarith only [he,sq_nonneg (10*(u-v)-v)]

def sample35 (j : ℕ) := phasePoint (node 35 j)

theorem slot35 (j : ℕ) : sample35 j = phasePoint (node 70 (↑(2*j:ℕ))) := by
  unfold sample35
  congr 1
  unfold node
  push_cast
  ring

theorem range35 (s : ℝ) : |phasePoint s-phase| ≤ 0.004 := by
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

theorem row35 {w f : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hp : PhaseApprox f 2e5 0)
    (hw : 0 ≤ w (phasePoint t)) (hu : w (phasePoint t) ≤ 1)
    (hr : ∀ j, w (phasePoint t) ≤ 2*w (sample35 j)) :
    w (phasePoint t) * f (phasePoint t)^2 ≤
      7.48 * ∑ j ∈ Finset.range 36, lob35 t j*(w (sample35 j)*f (sample35 j)^2) + 1.1e-35 := by
  let F (s : ℝ) := f (phasePoint s)
  have hh := (smooth35 (expand35 hp ht)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (interp35_sq ht F) (by norm_num : (0:ℝ) ≤ 1.1)) le_rfl)
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (by norm_num) hu)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (hr j)
    (mul_nonneg (show 0 ≤ 3.74*lob35 t j from mul_nonneg (by norm_num) (abs_nonneg _))
      (sq_nonneg (f (sample35 j))))
  unfold sample35 at h ⊢
  unfold F
  linarith only [h]

theorem energy35 {ι : Type} [Fintype ι] (hn : Fintype.card ι ≤ 624)
    {w f : ℝ → ι → ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hp : ∀ i, PhaseApprox (fun x => f x i) 2e5 0)
    (hw : ∀ i, 0 ≤ w (phasePoint t) i) (hu : ∀ i, w (phasePoint t) i ≤ 1)
    (hr : ∀ i j, w (phasePoint t) i ≤ 2*w (sample35 j) i)
    (hs : ∀ j : ℕ, j ≤ 35 → ∑ i, w (sample35 j) i * f (sample35 j) i ^ 2 ≤ 3.01e-30) :
    ∑ i, w (phasePoint t) i * f (phasePoint t) i ^ 2 ≤ 8e-29 := by
  refine (Finset.sum_le_sum fun i _ => row35 (w:=fun x => w x i) ht (hp i) (hw i) (hu i) (hr i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm]
  have he : ∑ _ : ι, (1.1e-35:ℝ) ≤ 624*1.1e-35 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by norm_num)
  apply le_trans _ (show (7.48:ℝ)*(3.4*3.01e-30)+624*1.1e-35 ≤ 8e-29 by norm_num)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) he
  apply le_trans _ (mul_le_mul_of_nonneg_right (lob35_sum ht) (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (abs_nonneg _)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ ϕ t : ℝ}

theorem source35 (ht : |θ-phase| ≤ 0.004) (hs : |ϕ-phase| ≤ 0.004)
    (i : Cell) {x : ℝ} (hx : |x| ≤ 1) :
    sourcePdf (pointW (phaseCut θ) i x) ≤ 1.21*sourcePdf (pointW (phaseCut ϕ) i x) := by
  have hm (r : ℝ) (hr : |r-phase| ≤ 0.004) :
      |pointW (phaseCut r) i x-pointW (phaseCut pinned) i x| ≤ 0.00536 := by
    have hh := (phase_changes (disk_real hr) hx i).1
    rw [diskNode_real,diskNode_real,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
    linarith only [hh,disk_real hr]
  have hu (r : ℝ) (hr : |r-phase| ≤ 0.004) :
      |pointW (phaseCut r) i x| ≤ 50 := (wide_cell_radius hr (wide_phase_point hr i hx)).le
  have h₀ := hu pinned (by change |phase-phase| ≤ _;norm_num)
  have ha := source_ratio_small (hu θ ht) h₀ (hm θ ht)
  have hb := source_ratio_small h₀ (hu ϕ hs) ((abs_sub_comm _ _).le.trans (hm ϕ hs))
  linarith only [ha,hb]

theorem weight35 (ht : |θ-phase| ≤ 0.004) (hs : |ϕ-phase| ≤ 0.004) (i : Cell) (j : Fin 48) :
    nodeWeight θ i j ≤ 2*nodeWeight ϕ i j := by
  have he := source35 ht hs i (nodes_checked j).2.le
  have hc : 0 ≤ ruleCoeff j := (by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le
  have hg := mul_le_mul_of_nonneg_left he (le_trans (by norm_num) (wide_grid_weight ht i j).le)
  refine hg.trans ?_
  rw [nodeWeight,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sourcePdf_pos _).le
  rw [mul_assoc,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [(length_full ht i).2,(length_full hs i).1]

theorem seam35 (ht : |θ-phase| ≤ 0.004) (hs : |ϕ-phase| ≤ 0.004) (k : Fin 11) :
    sourcePdf (phaseCut θ (free k)) ≤ 2*sourcePdf (phaseCut ϕ (free k)) := by
  have he := source35 ht hs (leftCell k) (by norm_num : |(1:ℝ)| ≤ 1)
  rw [(phase_endpoints _ _).1,(phase_endpoints _ _).1,(at_cut k).1] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (sourcePdf_pos _).le)

theorem slope35 (i : Cell) (j : Fin 48) :
    PhaseApprox (fun s => truncatedSlope s i j) 2e5 0 := by
  refine physical_ellipse (F:=fun z => cRow false true i z (ruleNode j))
    (fun _ ht => cRow_diff (large_regular ht) true i _)
    (fun _ ht => (large_row_bound ht ((nodes_checked j).2.le.trans (by norm_num)) true i).le.trans
      (by norm_num)) ?_
  intro s hs
  try dsimp only
  rw [phase_real_row hs,Complex.ofReal_re,truncatedSlope,nodeSignal,nodePoint,wide_from_cell hs,
    show fitted0 s = phaseFit false s from rfl,sub_self,abs_zero]

theorem edge35 (k : Fin 11) :
    PhaseApprox (fun s => edgeGap cutRow60 s k) 2e5 0 := by
  refine physical_ellipse (F:=complexEdge k)
    (fun _ ht => (cRow_diff (large_regular ht) false _ 1).sub
      (cRow_diff (large_regular ht) false _ (-1))) ?_ ?_
  · intro z hz
    unfold complexEdge
    exact (norm_sub_le _ _).trans ((add_le_add (large_row_bound hz (by norm_num) false _).le
      (large_row_bound hz (by norm_num) false _).le).trans (by norm_num))
  intro s hs
  rw [edge_real hs,Complex.ofReal_re,sub_self,abs_zero]

structure Sample35 (j : ℕ) : Prop where
  energy : originalEnergy classical (sample35 j) ≤ 3e-30
  jumps : jumpEnergy classical (sample35 j) ≤ 1.5e-31
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → |onCell classical i (sample35 j) (node 24 k)| ≤ 1.2e-12

def Samples35 := ∀ j : ℕ, j ≤ 35 → Sample35 j

theorem original35 (h : Samples35) (ht : t ∈ Icc (0:ℝ) Real.pi) :
    originalEnergy classical (phasePoint t) < (1e-14:ℝ)^2 := by
  let w (s : ℝ) (a : Cell × Fin 48) := nodeWeight s a.1 a.2
  let f (s : ℝ) (a : Cell × Fin 48) := truncatedSlope s a.1 a.2
  have he (s : ℝ) (hs : |s-phase| ≤ 0.004) :
      (complexEnergy s).re = ∑ i, w s i * f s i ^ 2 := by
    rw [value_energy hs,Fintype.sum_prod_type]
  have hh : (complexEnergy (phasePoint t)).re ≤ 8e-29 := by
    rw [he _ (range35 _)]
    refine energy35 (w:=w) (f:=f) (by norm_num) ht (fun a => slope35 a.1 a.2)
      (fun a => (wide_small_weight (range35 _) _ _).1.le)
      (fun a => (wide_small_weight (range35 _) _ _).2)
      (fun a j => weight35 (range35 _) (range35 _) a.1 a.2) ?_
    intro j hj
    have hj' : |sample35 j-phase| ≤ 0.004 := range35 _
    rw [←he _ hj']
    linarith only [(abs_le.mp (error_energy hj')).1,(h j hj).energy]
  linarith only [(abs_le.mp (error_energy (range35 t))).2,hh]

theorem jumps35 (h : Samples35) (ht : t ∈ Icc (0:ℝ) Real.pi) :
    jumpEnergy classical (phasePoint t) < (1e-14:ℝ)^2 := by
  let w (s : ℝ) (k : Fin 11) := sourcePdf (phaseCut s (free k))
  have hh : (complexJumps (phasePoint t)).re ≤ 8e-29 := by
    rw [value_jumps (range35 _)]
    refine energy35 (w:=w) (f:=edgeGap cutRow60) (by norm_num) ht edge35
      (fun _ => (sourcePdf_pos _).le) (fun _ => (source_upper _).trans (by norm_num))
      (fun k j => seam35 (range35 _) (range35 _) k) ?_
    intro j hj
    have hj' : |sample35 j-phase| ≤ 0.004 := range35 _
    unfold w
    rw [←value_jumps hj']
    linarith only [(abs_le.mp (error_jumps hj')).1,(h j hj).jumps]
  linarith only [(abs_le.mp (error_jumps (range35 t))).2,hh]

theorem strip35 (h : Samples35) (ht : |θ-phase| ≤ 0.002)
    (i : Cell) (k : ℕ) (hk : k ≤ 24) :
    |onCell classical i θ (node 24 k)| ≤ 5e-12 := by
  obtain ⟨t,hπ,rfl⟩ := phase_coordinate ht
  obtain ⟨F,hF,he⟩ := true_strips i (node 24 k)
  let f (u : ℝ) := (F (Real.cos u)).re
  have hm (j : ℕ) (hj : j ≤ 35) : |f (node 35 j)| ≤ 1.2e-12 + 1e-30 := by
    have hu : |onCell classical i (sample35 j) (node 24 k)-f (node 35 j)| ≤ 1e-30 :=
      he _ (node_angle (by decide) hj)
    rw [abs_sub_comm] at hu
    exact (abs_le.mpr (by
      obtain ⟨l,r⟩ := abs_le.mp ((h j hj).strips i k hk)
      obtain ⟨a,b⟩ := abs_le.mp hu
      constructor <;> linarith only [a,b,l,r]))
  have hv : valueTail 1e5 5 35 ≤ 1e-13 := by rw [value_eq (by norm_num : (1:ℝ)<5)];norm_num
  have hv' := transfer (norm35 hπ) (by norm_num) hm
    ((error_from_modes (by decide : 0<35) hπ (by norm_num) (by norm_num) hF.expands).trans hv)
    (he t hπ)
  exact hv'.trans (by norm_num)

theorem nominal35 (h : Samples35) (ht : |θ-phase| ≤ 0.002) : NominalTests classical θ := by
  obtain ⟨t,hπ,he⟩ := phase_coordinate ht
  refine ⟨he.symm ▸ original35 h hπ,?_,?_⟩
  · change jumpEnergy classical θ < _
    rw [he]
    exact jumps35 h hπ
  intro i x hx
  obtain ⟨z,hz,rfl⟩ := cell_coordinate ht (q:=1.15) (by norm_num) i x hx
  have hc := full_cell_error classical (ht.trans (by norm_num))
  exact (transfer (f:=onCell classical i θ) (norm24 hz) (by norm_num : (0:ℝ) ≤ 5e-12)
    (strip35 h ht i) (hc i z hz)
    (show |onCell classical i θ z - onCell classical i θ z| ≤ 0 by simp)).trans_lt (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
open V13.FixedPath.WideSample
end Wits.Gaussian.V14.Inward.Jumps
end
end

/- Source module: CP54Pure_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Bernstein.Round
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false

def piDigits : ℤ := 3141592653589793238462643383279502884197169399375105820974944
def cosScale : ℤ := 10^55

def cosTotal (a b : ℤ) : ℤ :=
  ((List.range 34).map fun k => (-1:ℤ)^k * a^(2*k) * b^(68-2*k) *
    (Nat.factorial 68/Nat.factorial (2*k):ℕ)).sum

def cosUnit (b : ℤ) := b^68*(Nat.factorial 68:ℤ)

theorem cosTotal_real (a b : ℤ) (hb : 0 < b) :
    Csum 34 (a/(b:ℝ)) = (cosTotal a b:ℝ)/cosUnit b := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hf : (0:ℝ)<(Nat.factorial 68:ℝ) := by exact_mod_cast Nat.factorial_pos 68
  rw [cosTotal,V14.Phase.range_sum,cosUnit,Csum]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sum,Int.cast_natCast]
  rw [eq_div_iff (mul_pos (pow_pos hb' _) hf).ne',Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 2*k ≤ 68 := by have := Finset.mem_range.mp hk;omega
  have hd : ((↑(Nat.factorial 68/Nat.factorial (2*k):ℕ)):ℝ)*(Nat.factorial (2*k):ℝ) =
      (Nat.factorial 68:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk')
  have hg : (0:ℝ)<(Nat.factorial (2*k):ℝ) := by exact_mod_cast Nat.factorial_pos (2*k)
  rw [Bernstein.Round.term,div_pow,show (b:ℝ)^68 = (b:ℝ)^(2*k)*b^(68-2*k) by
    rw [←pow_add,Nat.add_sub_of_le hk'],←hd]
  field_simp

def cosDigit (n j : ℕ) : ℤ :=
  max (-cosScale) (min cosScale (cosTotal (piDigits*j) (10^60*n)*cosScale/cosUnit (10^60*n)))

theorem cosDigit_real (n j : ℕ) (hn : 0<n) :
    roundedCos n j = (cosDigit n j:ℝ)/cosScale := by
  have hb : (0:ℤ)<10^60*n := by positivity
  have hp : (0:ℤ)<cosUnit (10^60*n) := mul_pos (pow_pos hb _)
    (by exact_mod_cast Nat.factorial_pos _)
  have he : decimalPi*j/n = ((piDigits*j:ℤ):ℝ)/((10^60*n:ℤ):ℝ) := by
    push_cast
    norm_num [piDigits,decimalPi]
    ring
  have hs : (cosScale:ℝ)=10^55 := by norm_num [cosScale]
  rw [roundedCos,he,cosTotal_real _ _ hb,div_mul_eq_mul_div,←hs,
    ←Int.cast_mul,Rule.floor_divided hp,cosDigit]
  have hu : (0:ℝ)<cosScale := by rw [hs];positivity
  rw [Int.cast_max,Int.cast_neg,Int.cast_min,←max_div_div_right hu.le,←min_div_div_right hu.le,
    neg_div,div_self hu.ne']

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

def nominal_ax7 (n : Fin 71) : ℤ := cosDigit 70 n.val
def nominal_den7 : ℤ := cosScale
def nominal_scale7 : ℤ := nominal_den7^4*arcScale
theorem nominal_den7_pos : 0 < nominal_den7 := by decide +kernel
theorem nominal_scale7_pos : 0 < nominal_scale7 := by decide +kernel

theorem nominal_index7 (n : Fin 71) : phaseVar (roundedPhase n) = (nominal_ax7 n:ℝ)/nominal_den7 := by
  rw [phaseVar,roundedPhase,show phase = pinned from rfl,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (by norm_num : (0.004:ℝ) ≠ 0)]
  exact cosDigit_real _ _ (by norm_num)

theorem nominal_within7 (n : Fin 71) : |roundedPhase n-pinned| ≤ 0.004 := rounded_phase n

def nominal_blend (i : Fin 157) (v : ℕ → ℤ) : ℤ :=
  ((List.range 5).map fun k => atIndex (arcColumns i) k * v k * nominal_den7^(4-k)).sum
def nominal_value7 (n : Fin 71) (i : Fin 157) := nominal_blend i (ct (nominal_ax7 n) nominal_den7)

theorem nominal_blend_eq (i : Fin 157) (v : ℕ → ℤ) :
    nominal_blend i v = ∑ k ∈ Finset.range 5, atIndex (arcColumns i) k * v k * nominal_den7^(4-k) :=
  range_sum _ _

theorem nominal_value_cast (n : Fin 71) (i : Fin 157) :
    arcSeries (arcColumns i) (phaseVar (roundedPhase n)) = (nominal_value7 n i:ℝ)/nominal_scale7 := by
  rw [arcSeries,take5 i,nominal_value7,nominal_blend_eq,nominal_index7,nominal_scale7]
  push_cast
  have hs : 0 < (nominal_den7:ℝ) := by exact_mod_cast nominal_den7_pos
  rw [div_mul_eq_div_div,eq_div_iff (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    div_mul_cancel₀ _ (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    eq_div_iff (by positivity),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [ct_eq _ _ nominal_den7_pos]
  rw [show (nominal_den7:ℝ)^4 = (nominal_den7:ℝ)^k*nominal_den7^(4-k) by
    rw [← pow_add,show k+(4-k) = 4 by omega]]
  ring


def nominal_cellD (d : ℤ) := d^10*nominal_scale7
def nominal_signal7 (n : Fin 71) (i : Fin 13) (x d : ℤ) :=
  sum11 i (nominal_value7 n) (ct x d) d

theorem nominal_double_cast (i : Fin 13) {w : Fin 157 → ℤ} {v : ℕ → ℤ}
    {g h : ℕ → ℂ} {d : ℤ} (hd : 0 < d)
    (hw : ∀ b, phaseOp (atIndex (arcColumns b)) g = (w b:ℂ)/nominal_scale7)
    (hv : ∀ k, (v k:ℂ) = h k * (d:ℂ)^k) :
    doubleOp i g h = (sum11 i w v d:ℂ)/nominal_cellD d := by
  have hs : (nominal_scale7:ℂ) ≠ 0 := by exact_mod_cast nominal_scale7_pos.ne'
  have ha : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [doubleOp,sum11,List.sum_ofFn,nominal_cellD]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,indexU,coeffRow,hw,hv]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ ha) hs),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (d:ℂ)^10 = (d:ℂ)^k.val*d^(10-k.val) by
    rw [← pow_add,show k.val+(10-k.val) = 10 by omega]]
  field_simp

theorem nominal_phase_value7 (n : Fin 71) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseT (roundedPhase n)) = (nominal_value7 n b:ℂ)/nominal_scale7 := by
  rw [V13.FixedPath.original_extension,nominal_value_cast]
  push_cast
  rfl


theorem nominal_series_cast (n : Fin 71) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    cellSeries (roundedPhase n) i (x/(d:ℝ)) = (nominal_signal7 n i x d:ℝ)/nominal_cellD d := by
  apply Complex.ofReal_injective
  rw [← profile_extension]
  rw [signalDisk,nominal_double_cast i hd (nominal_phase_value7 n) (real_ct x d hd),
      Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_intCast]
  rfl


def nominal_end7 (n : Fin 71) (b : Fin 14) := nominal_value7 n (V13.FixedPath.initial b)

def nominal_span7 (n : Fin 71) (i : Fin 13) := nominal_end7 n i.succ - nominal_end7 n i.castSucc

theorem nominal_end_eq (n : Fin 71) (b : Fin 14) :
    phaseCut (roundedPhase n) b = (nominal_end7 n b:ℝ)/nominal_scale7 := nominal_value_cast n _


theorem nominal_span_eq (n : Fin 71) (i : Fin 13) :
    phaseLength (roundedPhase n) i = (nominal_span7 n i:ℝ)/nominal_scale7 := by
  rw [phaseLength,nominal_end_eq,nominal_end_eq,← sub_div,nominal_span7,Int.cast_sub]


theorem nominal_point_eq (n : Fin 71) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    pointW (phaseCut (roundedPhase n)) i (x/(d:ℝ)) =
    (coord7 i (nominal_end7 n) x d:ℝ)/(2*nominal_scale7*d) := by
  have hs : (0:ℝ) < nominal_scale7 := by exact_mod_cast nominal_scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  simp only [pointW,spanW,nominal_end_eq,coord7]
  push_cast
  field_simp


def nominal_nodeD7 : ℤ := 2*nominal_scale7*meshScale
def nominal_nodeX7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  coord7 i (nominal_end7 n) (rootW j) meshScale
def nominal_source7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  rawSource (nominal_nodeX7 n i j) nominal_nodeD7
def nominal_mass7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  nominal_source7 n i j * nominal_span7 n i * weightW j / nominal_nodeD7

def nominal_nodeS7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  nominal_signal7 n i (rootW j) meshScale * (d430:ℤ) / nominal_cellD meshScale
def nominal_nodeA7 (n : Fin 71) (i : Fin 13) (j : Fin 48) :=
  nominal_nodeX7 n i j * (d430:ℤ) / nominal_nodeD7

theorem nominal_nodeD_pos : 0 < nominal_nodeD7 := by decide +kernel
theorem nominal_site7_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    nodePoint (roundedPhase n) i j = (nominal_nodeX7 n i j:ℝ)/nominal_nodeD7 := by
  rw [nodePoint,ruleNode,nominal_point_eq _ _ _ _ mesh_pos,nominal_nodeX7,nominal_nodeD7]
  push_cast
  rfl

theorem nominal_nodeA_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    sf430 (nodePoint (roundedPhase n) i j) = nominal_nodeA7 n i j := by
  rw [nominal_site7_eq,V14.Phase.scaled _ _ nominal_nodeD_pos,nominal_nodeA7]

theorem nominal_nodeS_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeSignal (roundedPhase n) i j) = nominal_nodeS7 n i j := by
  rw [nodeSignal,nodePoint,phase_cell_value (nominal_within7 n),ruleNode,
    nominal_series_cast _ _ _ _ mesh_pos,V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD meshScale),nominal_nodeS7]


theorem nominal_mass7_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    weight430 (roundedPhase n) i j = nominal_mass7 n i j := by
  rw [weight430,nominal_mass7,nominal_source7,nominal_site7_eq,raw_source _ _ nominal_nodeD_pos,
    ← Reference.Rule.floor_divided nominal_nodeD_pos]
  congr 1
  have ha : 0 < (nominal_scale7:ℝ) := by exact_mod_cast nominal_scale7_pos
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  rw [nominal_span_eq,ruleCoeff,show (nominal_nodeD7:ℝ) = 2*(nominal_scale7:ℝ)*meshScale by simp [nominal_nodeD7]]
  push_cast
  ring_nf

def nominal_entry7 (n : Fin 71) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  mesh7 (nominal_nodeS7 n i j) k * nominal_mass7 n i j

def nominal_density7 (n : Fin 71) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn (nominal_entry7 n k i)).sum).sum

def nominal_moment7 (n : Fin 71) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j => nominal_entry7 n k i j * nominal_nodeS7 n i j).sum).sum

def nominal_fit7 (n : Fin 71) (k : ℤ) := nominal_moment7 n k / nominal_density7 n k

theorem nominal_entry7_eq (n : Fin 71) (k : ℤ) (i : Fin 13) (j : Fin 48) :
    entry430 (roundedPhase n) k i j = nominal_entry7 n k i j := by
  rw [entry430,nominal_entry7,nominal_nodeS_eq,nominal_mass7_eq,mesh7_eq]

theorem nominal_density7_eq (n : Fin 71) (k : ℤ) : mass430 (roundedPhase n) k = nominal_density7 n k := by
  simp only [mass430,nominal_density7,List.sum_ofFn,nominal_entry7_eq]

theorem nominal_moment7_eq (n : Fin 71) (k : ℤ) : mean430 (roundedPhase n) k = nominal_moment7 n k := by
  simp only [mean430,nominal_moment7,List.sum_ofFn,nominal_entry7_eq,nominal_nodeS_eq]

theorem nominal_fit7_eq (n : Fin 71) : fit430 (roundedPhase n) = nominal_fit7 n := by
  funext k
  rw [fit430,nominal_fit7,nominal_density7_eq,nominal_moment7_eq]

def nominal_g7 (n : Fin 71) (h : ℤ → ℤ) (i : Fin 13) (j : Fin 48) :=
  row7 true h (nominal_nodeA7 n i j) (nominal_nodeS7 n i j)


def nominal_edgeU7 (n : Fin 71) (i : Fin 13) (v : ℤ) :=
  nominal_signal7 n i v 1 * (d430:ℤ) / nominal_cellD 1


theorem nominal_edgeU_eq (n : Fin 71) (i : Fin 13) (v : ℤ) :
    sf430 (realSignal (roundedPhase n) i (pointW (phaseCut (roundedPhase n)) i v)) = nominal_edgeU7 n i v := by
  have h := nominal_series_cast n i v 1 (by norm_num)
  rw [Int.cast_one,div_one] at h
  rw [phase_cell_value (nominal_within7 n),h,V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD 1),nominal_edgeU7]


theorem nominal_g7_eq (n : Fin 71) (i : Fin 13) (j : Fin 48) :
    g430 (roundedPhase n) i j = nominal_g7 n (nominal_fit7 n) i j := by
  rw [g430,nominal_g7,row7_eq,nominal_fit7_eq,nominal_nodeA_eq,nominal_nodeS_eq]


end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath V13.FixedPath.WideSample Reference V14.Phase
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false
set_option exponentiation.threshold 3200

def nominal_edge (n : Fin 71) (h : ℤ → ℤ) (k : Fin 11) :=
  let v := nominal_end7 n (free k)*(d430:ℤ)/nominal_scale7
  row7 false h v (nominal_edgeU7 n (leftCell k) 1) -
  row7 false h v (nominal_edgeU7 n (rightCell k) (-1))

def nominal_energy (n : Fin 71) (h : ℤ → ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j =>
    (nominal_mass7 n i j+10261)*nominal_g7 n h i j^2).sum).sum

def nominal_jumps (n : Fin 71) (h : ℤ → ℤ) :=
  (List.ofFn fun k =>
    (rawSource (nominal_end7 n (free k)) nominal_scale7+1026)*nominal_edge n h k^2).sum

theorem nominal_edge_eq (n : Fin 71) (k : Fin 11) :
    edge430 (roundedPhase n) k = nominal_edge n (nominal_fit7 n) k := by
  have hl := nominal_edgeU_eq n (leftCell k) 1
  have hr := nominal_edgeU_eq n (rightCell k) (-1)
  rw [Int.cast_one,(phase_endpoints _ _).1,(at_cut k).1] at hl
  rw [Int.cast_neg,Int.cast_one,(phase_endpoints _ _).2,(at_cut k).2] at hr
  have hx := congrArg sf430 (nominal_end_eq n (free k))
  rw [V14.Phase.scaled _ _ nominal_scale7_pos] at hx
  rw [edge430,boundary430,boundary430,row7_eq,row7_eq,nominal_fit7_eq,hx,hl,hr]
  rfl

theorem nominal_energy_eq (n : Fin 71) :
    weightedEnergy (roundedPhase n) = nominal_energy n (nominal_fit7 n) := by
  simp only [weightedEnergy,nominal_energy,List.sum_ofFn,nominal_mass7_eq,nominal_g7_eq]

theorem nominal_jumps_eq (n : Fin 71) :
    weightedJumps (roundedPhase n) = nominal_jumps n (nominal_fit7 n) := by
  simp only [weightedJumps,nominal_jumps,List.sum_ofFn,nominal_edge_eq,
    nominal_end_eq,raw_source _ _ nominal_scale7_pos]

def nominal_pos (k : Fin 25) := 23*cosDigit 24 k
def nominal_div : ℤ := 20*cosScale
def nominal_coordD := 25*(2*nominal_scale7*nominal_div)
def nominal_strip (n : Fin 71) (h : ℤ → ℤ) (i : Cell) (k : Fin 25) :=
  row7 true h 0 (nominal_signal7 n i (nominal_pos k) nominal_div * (d430:ℤ)/nominal_cellD nominal_div)
    - coord7 i (nominal_end7 n) (nominal_pos k) nominal_div * (d430:ℤ)/nominal_coordD

theorem nominal_div_pos : 0 < nominal_div := by decide +kernel

theorem nominal_pos_eq (k : Fin 25) :
    roundedCell k = (nominal_pos k:ℝ)/nominal_div := by
  rw [roundedCell,cosDigit_real _ _ (by decide),nominal_pos,nominal_div]
  push_cast
  ring

theorem nominal_coord_eq (n : Fin 71) (i : Cell) (k : Fin 25) :
    0.04*pointW (phaseCut (roundedPhase n)) i (roundedCell k) =
      (coord7 i (nominal_end7 n) (nominal_pos k) nominal_div:ℝ)/nominal_coordD := by
  rw [nominal_pos_eq,nominal_point_eq _ _ _ _ nominal_div_pos,nominal_coordD]
  push_cast
  ring

theorem nominal_strip_eq (n : Fin 71) (i : Cell) (k : Fin 25) :
    strip430 (roundedPhase n) i (roundedCell k) = nominal_strip n (nominal_fit7 n) i k := by
  rw [strip430,row7_eq,nominal_fit7_eq,nominal_coord_eq,
    V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_coordD),
    nominal_pos_eq,nominal_series_cast _ _ _ _ nominal_div_pos,
    V14.Phase.scaled _ _ (by decide +kernel : 0 < nominal_cellD nominal_div),
    show sf430 0 = 0 by norm_num [sf430],nominal_strip]

/-- Only natural/integer arithmetic, finite indexing and finite lists occur
    in the three tests. The fitted receiver can be shared across all rows. -/
structure PureSamples : Prop where
  energy : ∀ j : Fin 71, 10^32*nominal_energy j (nominal_fit7 j) ≤ 299*(d430:ℤ)^3
  jumps : ∀ j : Fin 71, 10^33*nominal_jumps j (nominal_fit7 j) ≤ 147*(d430:ℤ)^3
  strips : ∀ j : Fin 71, ∀ i : Cell, ∀ k : Fin 25,
    10^14*|nominal_strip j (nominal_fit7 j) i k| ≤ 114*(d430:ℤ)

theorem PureSamples.rational (h : PureSamples) : RationalSamples where
  energy j hj := by
    rw [nominal_energy_eq ⟨j,by omega⟩]
    exact h.energy _
  jumps j hj := by
    rw [nominal_jumps_eq ⟨j,by omega⟩]
    exact h.jumps _
  strips i k hk j hj := by
    rw [nominal_strip_eq ⟨j,by omega⟩ i ⟨k,by omega⟩]
    exact h.strips _ _ _

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
open V13.FixedPath.WideSample
end Wits.Gaussian.V14.Inward.Jumps
end
end
