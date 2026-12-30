/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathZProfileBounds
public import WitsBenchmark.V13EndPathZEntireWidth


public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathZConstants

public import WitsBenchmark.V13EndPathWMeasures

public import WitsBenchmark.V13EndPathWResponse
public import WitsBenchmark.V13EndPathAASample_T
public import WitsBenchmark.V13EndPathWRefit



public import WitsBenchmark.V13EndPathZQuadrature


/- Source module: V13EndPathZNodeDisk -/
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

def nodeOp (i : Fin 13) (g : ℕ → ℂ) (z : ℂ) :=
  phaseOp (intervalRow i) g/2*z+
    (phaseOp (indexCut i.succ) g+phaseOp (indexCut i.castSucc) g)/2

theorem interval_op (i : Fin 13) (g : ℕ → ℂ) :
    phaseOp (intervalRow i) g =
      phaseOp (indexCut i.succ) g-phaseOp (indexCut i.castSucc) g := by
  simp only [phaseOp,intervalRow,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,sub_div]

theorem length_extension (i : Fin 13) (θ : ℝ) :
    phaseOp (intervalRow i) (phaseT θ) = (phaseLength θ i:ℂ) := by
  rw [interval_op,indexCut,indexCut,original_extension,original_extension,phaseLength,Complex.ofReal_sub]
  rfl

theorem node_extension (i : Fin 13) (θ : ℝ) (z : ℂ) :
    nodeOp i (phaseT θ) z = complexNode (phaseCut θ) i z := by
  rw [nodeOp,length_extension,indexCut,indexCut,original_extension,original_extension]
  unfold complexNode phaseCut phaseLength spanW
  push_cast
  rfl

theorem node_diff {g : ℂ → ℕ → ℂ} {dg : ℕ → ℂ}
    (hg : ∀ k, HasDerivAt (fun t => g t k) (dg k) τ) (i : Fin 13) (z : ℂ) :
    HasDerivAt (fun a => nodeOp i (g a) z) (nodeOp i dg z) τ := by
  have ha := phaseOp_diff (g:=g) (indexCut i.succ) hg
  have hb := phaseOp_diff (g:=g) (indexCut i.castSucc) hg
  have hc := phaseOp_diff (g:=g) (intervalRow i) hg
  exact ((hc.div_const 2).mul_const z).add ((ha.add hb).div_const 2)

theorem node_real_bound {g : ℕ → ℂ} {a : ℝ}
    (hg : ∀ j, ‖phaseOp (indexCut j) g‖ < a) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖nodeOp i g x‖ < a := by
  have h₁ : 0 ≤ (1+x)/2 := by linarith [(abs_le.mp hx).1]
  have h₂ : 0 ≤ (1-x)/2 := by linarith [(abs_le.mp hx).2]
  have he : nodeOp i g x = phaseOp (indexCut i.succ) g*(((1+x)/2:ℝ):ℂ)+
      phaseOp (indexCut i.castSucc) g*(((1-x)/2:ℝ):ℂ) := by
    rw [nodeOp,interval_op];push_cast;ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg h₁,abs_of_nonneg h₂]
  let m := max ‖phaseOp (indexCut i.succ) g‖ ‖phaseOp (indexCut i.castSucc) g‖
  have hm : m < a := max_lt (hg _) (hg _)
  exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h₂)).trans_lt
    (show m*((1+x)/2)+m*((1-x)/2) < a by linarith)

theorem node_complex_bound (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004)
    (hz : ‖z‖ ≤ 3.5) (i : Fin 13) : ‖nodeOp i (phaseD τ) z‖ < 3.7 := by
  rw [nodeOp]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,norm_div,norm_div,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have he := mul_le_mul (div_le_div_of_nonneg_right (span_control ht i).1.le
    (by norm_num : (0:ℝ) ≤ 2)) hz (norm_nonneg _) (by norm_num)
  have hh := (norm_add_le _ _).trans (add_le_add (switch_control ht i.succ).1.le
    (switch_control ht i.castSucc).1.le)
  linarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZJet -/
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

def diskLength (i : Fin 13) (τ : ℂ) := phaseOp (intervalRow i) (phaseT τ)
def lengthRate (i : Fin 13) (τ : ℂ) := phaseOp (intervalRow i) (phaseD τ)
def diskNode (i : Fin 13) (τ z : ℂ) := nodeOp i (phaseT τ) z
def nodeRate (i : Fin 13) (τ z : ℂ) := nodeOp i (phaseD τ) z
def ell (i : Fin 13) (τ z : ℂ) :=
  velocityDisk i τ z-nodeRate i τ z*slopeDisk i τ z*2/diskLength i τ

theorem disk_derivatives (i : Fin 13) (τ z : ℂ) :
    HasDerivAt (diskLength i) (lengthRate i τ) τ ∧
    HasDerivAt (lengthRate i) (phaseOp (intervalRow i) (phaseS τ)) τ ∧
    HasDerivAt (fun a => diskNode i a z) (nodeRate i τ z) τ ∧
    HasDerivAt (fun a => nodeRate i a z) (nodeOp i (phaseS τ) z) τ :=
  ⟨phaseOp_diff (g:=phaseT) _ (ph_first τ),phaseOp_diff (g:=phaseD) _ (ph_second τ),
    node_diff (g:=phaseT) (ph_first τ) _ _,node_diff (g:=phaseD) (ph_second τ) _ _⟩

theorem phase_disk_geometry (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (hx : |x| ≤ 1)
    (i : Fin 13) :
    ‖deriv (fun a => diskNode i a x) τ‖ < 1.34 ∧
    ‖deriv (diskLength i) τ‖ < 1.34 ∧
    ‖deriv (fun a => signalDisk i a x) τ‖ < 1.39 ∧
    ‖deriv (deriv (fun a => diskNode i a x)) τ‖ < 0.02 ∧
    ‖deriv (deriv (diskLength i)) τ‖ < 0.02 ∧
    ‖deriv (deriv (fun a => signalDisk i a x)) τ‖ < 0.02 := by
  have hn : deriv (fun a => diskNode i a x) = (fun a => nodeRate i a x) :=
    funext fun a => (disk_derivatives i a x).2.2.1.deriv
  have hl : deriv (diskLength i) = lengthRate i :=
    funext fun a => (disk_derivatives i a x).1.deriv
  have hs : deriv (fun a => signalDisk i a x) = (fun a => velocityDisk i a x) :=
    funext fun a => (signal_calculus i a x).1.deriv
  rw [hn,hl,hs,(disk_derivatives i τ x).2.2.2.deriv,(disk_derivatives i τ x).2.1.deriv,
    (signal_calculus i τ x).2.1.deriv]
  exact ⟨node_real_bound (g:=phaseD τ) (fun j => (switch_control ht j).1) hx i,
    (span_control ht i).1,(analytic_velocity ht hx i).1,
    node_real_bound (g:=phaseS τ) (fun j => (switch_control ht j).2) hx i,
    (span_control ht i).2,(analytic_velocity ht hx i).2⟩

theorem norm_length (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    6.58 < ‖diskLength i θ‖ ∧ ‖diskLength i θ‖ < 9.04 := by
  have hh := length_full ht i
  rw [diskLength,length_extension,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < phaseLength θ i)]
  exact hh

theorem ell_limit (ht : |θ-pinned| ≤ 0.004) (hz : ‖z‖ ≤ 3.5) (i : Fin 13) :
    ‖ell i θ z‖ < 4 := by
  obtain ⟨_,hv,hs,_⟩ := analytic_cell (disk_real ht) hz i
  have hn : ‖nodeRate i θ z‖ < 3.7 := node_complex_bound (disk_real ht) hz i
  have hl := (norm_length ht i).1
  rw [ell]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have h₀ : ‖nodeRate i θ z‖*‖slopeDisk i θ z‖*2/‖diskLength i θ‖ ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < ‖diskLength i θ‖)]
    linarith [mul_le_mul hn.le hs.le (norm_nonneg _) (by norm_num)]
  linarith

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWNoiseTail -/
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


def outside60 (y : ℝ) := (Ici (0:ℝ)).indicator (fun t => Real.exp (-(12*t))) (y-60)
def twoSided60 (y : ℝ) := outside60 y+outside60 (-y)

theorem outside_integral : Integrable outside60 ∧ (∫ y, outside60 y) = 1/12 := by
  have he : (∫ y, outside60 y) = 1/12 := by
    unfold outside60
    rw [integral_sub_right_eq_self _ 60,integral_indicator measurableSet_Ici,
      ←Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<(↑(0:ℕ)+1) by norm_num)
      (show (0:ℝ)<12 by norm_num)
    rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right] at hh
    norm_num [Nat.factorial] at hh
    simpa only [neg_mul] using hh
  refine ⟨?_,he⟩
  by_contra h
  linarith [integral_undef h]

theorem both_tails :
    Integrable twoSided60 ∧ (∫ y, twoSided60 y) = 1/6 := by
  obtain ⟨hi,he⟩ := outside_integral
  refine ⟨hi.add hi.comp_neg,?_⟩
  unfold twoSided60
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self,he]
  norm_num

theorem outside_nonnegative (y : ℝ) : 0 ≤ outside60 y :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem full_decay (hy : 60 ≤ |y|) :
    Real.exp (-(12*(|y|-60))) ≤ twoSided60 y := by
  have he : outside60 |y| = Real.exp (-(12*(|y|-60))) :=
    indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr hy)) _
  rw [←he,twoSided60]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (outside_nonnegative _)
  · rw [abs_of_nonpos h];exact le_add_of_nonneg_left (outside_nonnegative _)

theorem exp_tail15 : Real.exp (-112) ≤ 1/10^48 := by
  rw [Real.exp_neg,show (112:ℝ)=(112:ℕ)*1 by norm_num,Real.exp_nat_mul,one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    ((by norm_num : (10:ℝ)^48 ≤ 2.7182818283^112).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _))

theorem decay15 (hy : 60 ≤ |y|) (hu : |u| ≤ 45) :
    gauss (y-u)*Real.exp (3*(|y|-60)) ≤ (0.4/10^48)*twoSided60 y := by
  have hh : |y|-45 ≤ |y-u| := by linarith [abs_sub_abs_le_abs_sub y u]
  have hw := pow_le_pow_left₀ (by linarith : 0 ≤ |y|-45) hh 2
  rw [sq_abs] at hw
  have he : -( (y-u)^2/2)+3*(|y|-60) ≤ -112 + -(12*(|y|-60)) := by
    nlinarith only [hw,sq_nonneg (|y|-60)]
  rw [gauss,mul_assoc,←Real.exp_add]
  refine (mul_le_mul density_limit (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
    (by norm_num)).trans ?_
  rw [Real.exp_add,show (0.4:ℝ)/10^48=0.4*(1/10^48) by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul exp_tail15 (full_decay hy)
    (Real.exp_pos _).le (by norm_num)) (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWTruncate -/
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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem decay_positive (y : ℝ) : 0 ≤ twoSided60 y :=
  add_nonneg (outside_nonnegative _) (outside_nonnegative _)

theorem row_decay (hy : 60 ≤ |y|) (hu : |u| ≤ 45) (hh : |h y| ≤ 45) (force : Bool) :
    ‖integrandC force h u y‖ ≤ (500000*(0.4/10^48))*twoSided60 y := by
  have he : ‖(u:ℂ)-h y‖ ≤ 90 := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add hu hh).trans (by norm_num))
  have ht : ‖(y:ℂ)-u‖ ≤ |y|+45 := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add le_rfl hu)
  have ha : ‖integrandFactor force (u-h y) (y-u)‖ ≤ 500000*Real.exp (3*(|y|-60)) := by
    refine (factor_estimate force he ht).trans ?_
    linarith [Real.add_one_le_exp (3*(|y|-60))]
  rw [integrandC,norm_mul,←Complex.ofReal_sub y u,real_phi,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (bell_positive (y-u))]
  rw [←Complex.ofReal_sub y u] at ha
  refine (mul_le_mul_of_nonneg_right ha (bell_positive _).le).trans ?_
  rw [mul_assoc,mul_comm (Real.exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay15 hy hu) (by norm_num)

theorem truncation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {A : ℝ} (hp : 0 ≤ A) (hi : Integrable f)
    (hb : ∀ y, 60 ≤ |y| → ‖f y‖ ≤ A*twoSided60 y) :
    ‖(∫ y, f y)-(∫ y in (-60:ℝ)..60, f y)‖ ≤ A*(1/6) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-60:ℝ)≤60),
    ←integral_indicator measurableSet_Ioc,←integral_sub hi (hi.indicator measurableSet_Ioc),
    ←both_tails.2,←integral_const_mul]
  refine norm_integral_le_of_norm_le (both_tails.1.const_mul A) (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Ioc (-60:ℝ) 60
  · rw [indicator_of_mem hy,sub_self,norm_zero]
    exact mul_nonneg hp (decay_positive y)
  rw [indicator_of_notMem hy,sub_zero]
  apply hb
  by_contra! h
  exact hy ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

theorem row_truncation (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (force : Bool) :
    ‖(∫ y, integrandC force h u y)-(∫ y in (-60:ℝ)..60, integrandC force h u y)‖ <
      1/10^42 := by
  have hi : Integrable (integrandC force h u) := by
    refine (circleCap_int ‖(u:ℂ)‖).mono' ?_
      (ae_of_all _ fun y => (local_cap force (hh y) le_rfl).1)
    apply Measurable.aestronglyMeasurable
    unfold integrandC
    cases force <;> simp only [integrandFactor,complexPhi,Bool.false_eq_true,
      if_false,if_true] <;> fun_prop
  exact (truncation (by norm_num) hi (fun y hy => row_decay hy hu (hh y) force)).trans_lt
    (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWRefitRows -/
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


theorem source_upper (x : ℝ) : sourcePdf x ≤ 0.08 := by
  rw [sourcePdf,sourceShape]
  have he : Real.exp (-(x^2/50)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))
  exact (mul_le_of_le_one_right (div_nonneg norm_pos.le (by norm_num)) he).trans
    (by linarith [density_limit])

theorem small_weight (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    0 < nodeWeight θ i j ∧ nodeWeight θ i j ≤ 1 := by
  have hw := (grid_weight ht i j)
  have hh : ruleCoeff j ≤ 2.01 :=
    (le_abs_self _).trans ((Finset.single_le_sum (f:=fun k => |ruleCoeff k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)).trans weights_norm)
  have hp := width_pos ht i
  exact ⟨mul_pos (lt_trans (by norm_num) hw) (sourcePdf_pos _),
    (mul_le_mul (mul_le_mul hh (div_le_div_of_nonneg_right (lengths ht i).2.le (by norm_num))
      (by positivity) (by norm_num)) (source_upper _) (sourcePdf_pos _).le
      (by norm_num)).trans (by norm_num)⟩

def factorGap (force : Bool) (θ u y : ℝ) :=
  rowPart force (fitted0 θ) u y-rowPart force (gridFit θ) u y

theorem part_gap (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (hy : |y| ≤ 60) (force : Bool) :
    |factorGap force θ u y| ≤ gauss (y-u)*
      ((if force then 10^4 else 200)*|gridFit θ y-fitted0 θ y|) := by
  have he := factor_lipschitz hu hy (grid_fit_range ht y) (fitted_range ht y)
  rw [factorGap,abs_sub_comm,rowPart,rowPart,←sub_mul,abs_mul,abs_of_pos (bell_positive _),
    mul_comm]
  apply mul_le_mul_of_nonneg_left _ (bell_positive _).le
  cases force
  · exact he.2
  · exact he.1

theorem node_gap (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48)
    (hy : |y| ≤ 60) :
    nodeWeight θ i j * |factorGap true θ (nodeSignal θ i j) y| ≤ 10^4*(6/10^47) := by
  have hh := mul_le_mul_of_nonneg_left (part_gap ht (grid_amplitude ht i j).le hy true)
    (small_weight ht i j).1.le
  rw [←mul_assoc] at hh
  refine hh.trans ?_
  change singleDensity θ y i j*(10^4*|gridFit θ y-fitted0 θ y|) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (retain_one ht y i j) (abs_nonneg _)).trans
      (refit_bound ht y).le) (by norm_num)

theorem cut_gap (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (hy : |y| ≤ 60) :
    sourcePdf x*|factorGap false θ (realSignal θ i x) y| ≤ 200^2*(5.5/10^47) := by
  have hu : |realSignal θ i x| ≤ 45 :=
    (original_geometry ht (near_node ht i he).1).2.1.1.le.trans (by norm_num)
  have hh := mul_le_mul_of_nonneg_left (part_gap ht hu hy false) (sourcePdf_pos x).le
  rw [←mul_assoc] at hh
  refine hh.trans ?_
  simp only [Bool.false_eq_true,if_false]
  rw [mul_left_comm,pow_two,mul_assoc (200:ℝ) 200]
  exact mul_le_mul_of_nonneg_left (refit_cut ht i he hy).le (by norm_num : (0:ℝ) ≤ 200)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWIndividual -/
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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem row_integrable (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (force : Bool) : Integrable (rowPart force h u) := by
  refine (real_base_integral u).1.mono' ?_ (ae_of_all _ fun y => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold rowPart
    cases force <;> simp only [gauss,forceFactor,lossFactor,Bool.false_eq_true,
      if_false,if_true] <;> fun_prop
  · rw [Real.norm_eq_abs];exact real_major force (hh y) hu

theorem real_trunc (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (force : Bool) (x : ℝ) :
    |row0 force h x u-shortRow force h x u| < 1/10^42 := by
  rw [real_row,shortRow,add_sub_add_left_eq_sub,←Real.norm_eq_abs]
  have hb (y : ℝ) (hy : 60 ≤ |y|) := row_decay hy hu (hh y) force
  simp only [←part_cast,Complex.norm_real] at hb
  exact (truncation (by norm_num) (row_integrable hm hh hu force) hb).trans_lt (by norm_num)

theorem real_row_range (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (hx : |x| ≤ 50) (force : Bool) :
    |row0 force h x u| ≤ 9700 := by
  have hd : |u-x| ≤ 95 := (abs_sub _ _).trans ((add_le_add hu hx).trans (by norm_num))
  have ha : |if force then u-x else (u-x)^2| ≤ (95:ℝ)^2 := by
    split
    · exact hd.trans (by norm_num)
    · rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have hi : |∫ y, rowPart force h u y| ≤ 9250 := by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (real_base_integral u).1
      (ae_of_all _ fun y => ?_)).trans_eq (real_base_integral u).2
    rw [Real.norm_eq_abs];exact real_major force (hh y) hu
  rw [real_row]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith

theorem short_range (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (hx : |x| ≤ 50) (force : Bool) :
    |shortRow force h x u| < 10^4 := by
  have he := real_trunc hm hh hu force x
  rw [abs_sub_comm] at he
  linarith [real_row_range hh hu hx force,
    (abs_sub_abs_le_abs_sub (shortRow force h x u) (row0 force h x u)).trans_lt he]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWErrorRows -/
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


theorem combined_error {A m : ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (hm : 0 < m) (hm' : m ≤ 1) (force : Bool) (x : ℝ)
    (he : ∀ y : ℝ, |y| ≤ 60 → m*|factorGap force θ u y| ≤ A) :
    m*|row0 force (fitted0 θ) x u-shortRow force (gridFit θ) x u| ≤ 1/10^42+A*120 := by
  have ha := real_trunc (measurable_fit θ) (fitted_range ht) hu force x
  have hi := (row_integrable (measurable_fit θ) (fitted_range ht) hu force).intervalIntegrable
    (a:=(-60:ℝ)) (b:=60)
  have hj := (row_integrable (measurable_grid θ) (grid_fit_range ht) hu force).intervalIntegrable
    (a:=(-60:ℝ)) (b:=60)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (shortRow force (fitted0 θ) x u) _)
    hm.le).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hm').trans ha.le) ?_
  rw [shortRow,shortRow,add_sub_add_left_eq_sub,←intervalIntegral.integral_sub hi hj,
    ←abs_of_pos hm,←abs_mul,←intervalIntegral.integral_const_mul,←Real.norm_eq_abs,
    show (120:ℝ) = |(60:ℝ)- -60| by norm_num]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro y hy
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hm]
  exact he y (abs_le.mpr (by
    rw [uIoc_of_le (by norm_num : (-60:ℝ)≤60)] at hy
    exact ⟨hy.1.le,hy.2⟩))

def fullG (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  row0 true (fitted0 θ) (nodePoint θ i j) (nodeSignal θ i j)
def meshG (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  shortRow true (gridFit θ) (nodePoint θ i j) (nodeSignal θ i j)

theorem grid_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j*|fullG θ i j-meshG θ i j| ≤ 73/10^42 := by
  exact (combined_error ht (grid_amplitude ht i j).le (small_weight ht i j).1
    (small_weight ht i j).2 true _ (fun _ => node_gap ht i j)).trans (by norm_num)

theorem cut_row_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    sourcePdf x*|row0 false (fitted0 θ) x (realSignal θ i x)-
      shortRow false (gridFit θ) x (realSignal θ i x)| ≤ 288/10^42 := by
  have hu : |realSignal θ i x| ≤ 45 :=
    (original_geometry ht (near_node ht i he).1).2.1.1.le.trans (by norm_num)
  exact (combined_error ht hu (sourcePdf_pos x) ((source_upper x).trans (by norm_num))
    false x (fun _ => cut_gap ht i he)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWApplications -/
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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

def sourceTest (sq : Bool) (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  sourceW (phaseCut θ) i x*(if sq then (rowG h θ i x)^2
    else 2*rowG h θ i x*(ell i θ x).re)
def analyticTest (sq : Bool) (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (z : ℂ) :=
  complexSource (phaseCut θ) i z*(if sq then (functionRow true h θ i z)^2
    else 2*functionRow true h θ i z*ell i θ z)

theorem slope_analytic (τ : ℂ) (i : Fin 13) : Differentiable ℂ (slopeDisk i τ) :=
  fun z => (signal_calculus i τ z).2.2.2.1.differentiableAt

theorem ell_analytic (τ : ℂ) (i : Fin 13) : Differentiable ℂ (ell i τ) := by
  have hv : Differentiable ℂ (velocityDisk i τ) := fun z =>
    (row_diff (h:=rowT) (phaseD τ) (dh:=rowD z) (fun k => first_T k z) i).differentiableAt
  have hn : Differentiable ℂ (nodeRate i τ) := by
    unfold nodeRate nodeOp;fun_prop
  have hs := slope_analytic τ i
  unfold ell
  fun_prop

theorem source_disk_test (ht : |θ-pinned| ≤ 0.000000035) (hm : Measurable h)
    (hh : ∀ y, |h y| ≤ 45) (sq : Bool) (i : Fin 13) :
    DiskBound (sourceTest sq h θ i) (analyticTest sq h θ i) 600000000000 where
  diff := by
    have hr : Differentiable ℂ (complexSource (phaseCut θ) i) := by
      unfold complexSource complexNode;fun_prop
    have hg := function_row_diff true hm hh θ i
    have he := ell_analytic θ i
    unfold analyticTest
    cases sq <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  bound := by
    intro z hz
    have hg : ‖functionRow true h θ i z‖ < 10^5 := complex_row_limit ht hh hz i true
    have hr := (physical_disk (ht.trans (by norm_num)) i).bound z hz
    have he := ell_limit (ht.trans (by norm_num)) hz i
    rw [analyticTest,norm_mul]
    refine le_trans (mul_le_mul hr ?_ (norm_nonneg _) (by norm_num)) (by norm_num :
      (60:ℝ)*(10^5)^2 ≤ 600000000000)
    split
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hg.le _
    · rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hg.le (by norm_num : (0:ℝ) ≤ 2))
        he.le (norm_nonneg _) (by norm_num)).trans (by norm_num)
  agrees := by
    intro x _
    unfold analyticTest sourceTest
    rw [real_source,real_G]
    cases sq <;> simp [Complex.mul_re,Complex.mul_im,pow_two]

theorem quadrature_rows (ht : |θ-pinned| ≤ 0.000000035) (hm : Measurable h)
    (hh : ∀ y, |h y| ≤ 45) (sq : Bool) :
    ∑ i, |discreteW (sourceTest sq h θ i)-referenceW (sourceTest sq h θ i)| < 3/10^39 := by
  have hr := all_cells (source_disk_test ht hm hh sq) (by norm_num)
  exact (hr.1.trans_lt hr.2).trans (by norm_num)

theorem both_receivers (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    (∑ i, |discreteW (sourceTest sq (fitted0 θ) θ i)-
       referenceW (sourceTest sq (fitted0 θ) θ i)|) < 3/10^39 ∧
    (∑ i, |discreteW (sourceTest sq (gridFit θ) θ i)-
       referenceW (sourceTest sq (gridFit θ) θ i)|) < 3/10^39 :=
  ⟨quadrature_rows ht (measurable_fit θ) (fitted_range ht) sq,
    quadrature_rows ht (measurable_grid θ) (grid_fit_range ht) sq⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathWBody -/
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


def evalG (short : Bool) (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  if short then meshG θ i j else fullG θ i j
def nodeEll (θ : ℝ) (i : Fin 13) (j : Fin 48) := (ell i θ (ruleNode j)).re
def bodyTerm (sq short : Bool) (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  nodeWeight θ i j*(if sq then (evalG short θ i j)^2
    else 2*evalG short θ i j*nodeEll θ i j)
def totalBody (sq short : Bool) (θ : ℝ) := ∑ i, ∑ j, bodyTerm sq short θ i j
def exactBody (sq : Bool) (θ : ℝ) :=
  ∑ i, referenceW (sourceTest sq (fitted0 θ) θ i)

theorem full_factor (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    fullG θ i j = rowG (fitted0 θ) θ i (ruleNode j) := by
  rw [fullG,nodeSignal,nodePoint,from_cell ht]
  rfl

theorem body_identity (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    totalBody sq false θ = ∑ i, discreteW (sourceTest sq (fitted0 θ) θ i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bodyTerm,evalG,Bool.false_eq_true,if_false,full_factor ht,nodeWeight,
    sourceTest,sourceW,phaseLength,spanW,sourcePdf,nodePoint,nodeEll,mul_assoc]

theorem body_quad (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    |totalBody sq false θ-exactBody sq θ| < 3/10^39 := by
  rw [body_identity ht,exactBody,←Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ (both_receivers ht sq).1
  simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i =>
    discreteW (sourceTest sq (fitted0 θ) θ i)-referenceW (sourceTest sq (fitted0 θ) θ i))

theorem body_jump (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) (sq : Bool) :
    |bodyTerm sq false θ i j-bodyTerm sq true θ i j| ≤
      (if sq then 20000 else 8)*(73/10^42) := by
  have hu := (grid_amplitude ht i j).le
  have hx : |nodePoint θ i j| ≤ 50 := (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
  have ha : |fullG θ i j| ≤ 9700 := real_row_range (fitted_range ht) hu hx true
  have hb : |meshG θ i j| < 10^4 :=
    short_range (measurable_grid θ) (grid_fit_range ht) hu hx true
  have hz : ‖(ruleNode j:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (nodes_checked j).2.le.trans (by norm_num)
  have hl : |nodeEll θ i j| < 4 := (Complex.abs_re_le_norm _).trans_lt
    (ell_limit (ht.trans (by norm_num)) hz i)
  rw [bodyTerm,bodyTerm,←mul_sub,abs_mul,abs_of_pos (small_weight ht i j).1]
  have he := grid_error ht i j
  cases sq
  · simp only [evalG,Bool.false_eq_true,if_false,if_true,←sub_mul,←mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    convert mul_le_mul (show 2*|nodeEll θ i j| ≤ 8 by linarith) he
      (mul_nonneg (small_weight ht i j).1.le (abs_nonneg _)) (by norm_num) using 1
    ring
  · simp only [evalG,Bool.false_eq_true,if_false,if_true,sq_sub_sq,abs_mul]
    rw [mul_left_comm]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith : |fullG θ i j|+|meshG θ i j| ≤ 20000))
      he (mul_nonneg (small_weight ht i j).1.le (abs_nonneg _)) (by norm_num)

theorem total_body_error (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    |exactBody sq θ-totalBody sq true θ| ≤
    3/10^39 + (13*48)*((if sq then 20000 else 8)*(73/10^42)) := by
  refine (abs_sub_le _ (totalBody sq false θ) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm];exact (body_quad ht sq).le
  rw [totalBody,totalBody,←Finset.sum_sub_distrib,mul_assoc]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => (∑ j, bodyTerm sq false θ i j)-(∑ j, bodyTerm sq true θ i j))) ?_
  rw [show (13:ℝ)=↑(Finset.univ : Finset (Fin 13)).card by simp,←nsmul_eq_mul,
    ←Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_sub_distrib,show (48:ℝ)=↑(Finset.univ : Finset (Fin 48)).card by simp,
    ←nsmul_eq_mul,←Finset.sum_const]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => bodyTerm sq false θ i j-bodyTerm sq true θ i j)) ?_
  exact Finset.sum_le_sum fun j _ => body_jump ht i j sq

end Wits.Gaussian.V13.FixedPath
end
end
