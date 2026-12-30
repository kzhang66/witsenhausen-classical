/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathYTight
public import WitsBenchmark.V13EndPathZEntireWidth

public import WitsBenchmark.V14PhaseEllipseTail

public import WitsBenchmark.V13EndPathXFamily

/- Source module: V13EndPathYRatios -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem density_perturbation {c y : ℝ} (hc : |c| ≤ 49.4) (hy : |y-c| ≤ 0.00200011) :
    0.9959*sourcePdf c ≤ sourcePdf y ∧ sourcePdf y ≤ 1.0041*sourcePdf c := by
  have hd := exponent_motion hc hy
  let d := -(y^2/50)- -(c^2/50)
  have he : sourcePdf y = Real.exp d * sourcePdf c := by
    unfold d sourcePdf sourceShape
    rw [Real.exp_sub]
    field_simp
  have h₁ : 0.9959 ≤ Real.exp d := by
    unfold d
    linarith only [(abs_le.mp hd).1,Real.add_one_le_exp (-(y^2/50)- -(c^2/50))]
  have h₂ : Real.exp d ≤ 1.0041 := by
    refine (Real.exp_le_exp.mpr (abs_le.mp hd).2).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right h₁ (sourcePdf_pos _).le,
    mul_le_mul_of_nonneg_right h₂ (sourcePdf_pos _).le⟩

theorem lam_moved (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) (k : Fin 11) :
    0.9958*lam k^2 ≤ sourcePdf (displaced θ v (freeIndex k)) ∧
    sourcePdf (displaced θ v (freeIndex k)) ≤ 1.0042*lam k^2 := by
  obtain ⟨ha,hb⟩ := density_perturbation (cut_radius _) (cut_displacement ht hv (freeIndex k))
  obtain ⟨hc,hd⟩ := lam_center k
  constructor <;> linarith only [ha,hb,hc,hd,sq_nonneg (lam k)]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndFlowLift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem gram_lift (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) {B e : ℝ}
    (hb : ∀ θ ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) θ, B ≤ gram C f K θ a)
    (he : ∀ θ ∈ Icc (0:ℝ) 1, -e ≤ trial C f K θ 0) :
    B-e ≤ fitted C f K 1-fitted C f K 0 := by
  refine lift (H:=fun r => trial C f K r r)
    (fun r hr => diagonal h hf hp (hs r hr) K) ?_
  intro r hr
  have hu := slope_gives_increment hr.1
    (G:=fun a => 2*gram C f K r a) (m:=2*B)
    (fun a ha => derivative_trial h hf hp (hs a ⟨ha.1,ha.2.trans hr.2⟩) hc K r)
    (fun a ha => mul_le_mul_of_nonneg_left (hb r hr a ha) (by norm_num))
  linarith [he r hr]

theorem two_time_bound {U : ℝ → ℝ → ℝ} {B : ℝ}
    (hi : ∀ θ ∈ Icc (0:ℝ) 1, IntervalIntegrable (U θ) volume 0 θ)
    (hi' : IntervalIntegrable (fun θ => ∫ a in (0:ℝ)..θ, U θ a) volume 0 1)
    (hb : ∀ θ ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) θ, B ≤ U θ a) :
    B ≤ 2*(∫ θ in (0:ℝ)..1, ∫ a in (0:ℝ)..θ, U θ a) := by
  have hn (θ) (hθ : θ ∈ Icc (0:ℝ) 1) : θ*B ≤ ∫ a in (0:ℝ)..θ, U θ a := by
    have he := intervalIntegral.integral_mono_on hθ.1 intervalIntegrable_const
      (hi θ hθ) (hb θ hθ)
    simpa using he
  have hd (x : ℝ) : HasDerivAt (fun r => r^2*B/2) (x*B) x := by
    convert (((hasDerivAt_id' x).pow 2).mul_const B).div_const 2 using 1
    ring
  have hh : IntervalIntegrable (fun θ => θ*B) volume (0:ℝ) 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have h₀ := intervalIntegral.integral_mono_on zero_le_one hh hi' hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hh] at h₀
  linarith

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndFlowWeight -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def velSq (C : Fin (n+1) → Cell) (w : Fin n → ℝ) :=
  ∑ k, w k*(C k.succ).vl^2

def switchWeight (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (θ : ℝ) (k : Fin n) :=
  f (left (C k.succ) θ)

theorem vel_compare (C : Fin (n+1) → Cell) {u w : Fin n → ℝ} {r : ℝ}
    (h : ∀ k, (C k.succ).vl ≠ 0 → u k ≤ r*w k) :
    velSq C u ≤ r*velSq C w := by
  rw [velSq,velSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases he : (C k.succ).vl = 0
  · simp [he]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h k he) (sq_nonneg _)

theorem weight_bound (C : Fin (n+1) → Cell) (hp : ∀ x, 0 < f x)
    (K θ : ℝ) (w : Fin n → ℝ) {V₀ ζ : ℝ} (hv : 0 ≤ V₀) (hz : 0 ≤ ζ)
    (hv₀ : velSq C w = V₀^2)
    (hl : ∀ k, (C k.succ).vl ≠ 0 →
      0.99*w k ≤ switchWeight C f 0 k)
    (hu : ∀ k, (C k.succ).vl ≠ 0 →
      switchWeight C f θ k ≤ 1.01*w k)
    (hj : (∑ k : Fin n, if (C k.succ).vl = 0 then (0:ℝ) else
      switchWeight C f 0 k*jump C f K 0 k^2) ≤ ζ^2) :
    -(1.02*ζ*V₀) ≤ ∑ k : Fin n, atCut C f θ k * jump C f K 0 k := by
  let U := fun k : Fin n => atCut C f θ k/Real.sqrt (switchWeight C f 0 k)
  let J := fun k : Fin n => Real.sqrt (switchWeight C f 0 k)*jump C f K 0 k
  let T := fun k : Fin n => if (C k.succ).vl = 0 then (0:ℝ) else J k
  have h₀ (k : Fin n) : 0 < switchWeight C f 0 k := hp _
  have hi : (∑ k, T k^2) ≤ ζ^2 := by
    refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) hj
    by_cases he : (C k.succ).vl = 0
    · simp [T,he]
    · simp only [T,if_neg he,J,mul_pow,Real.sq_sqrt (h₀ k).le,le_refl]
  have hw : (∑ k, U k^2) ≤ 1.02^2*V₀^2 := by
    rw [←hv₀,velSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases he : (C k.succ).vl = 0
    · simp [U,atCut,he]
    have hk := h₀ k
    have hr : 0 < switchWeight C f θ k := hp _
    have h₁ : switchWeight C f θ k ^2 ≤ (1.01*w k)^2 :=
      pow_le_pow_left₀ hr.le (hu k he) 2
    have h₂ : 0 < w k := by linarith [hu k he]
    have h₃ : switchWeight C f θ k ^2/switchWeight C f 0 k ≤ 1.02^2*w k := by
      rw [div_le_iff₀ hk]
      linarith only [h₁,mul_le_mul_of_nonneg_right (hl k he) h₂.le,sq_nonneg (w k)]
    unfold U atCut
    rw [div_pow,Real.sq_sqrt hk.le,mul_pow,mul_div_right_comm,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
  have he : (∑ k, U k*T k) = ∑ k, atCut C f θ k * jump C f K 0 k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : (C k.succ).vl = 0
    · simp [T,h,atCut]
    · simp only [T,if_neg h,U,J,←mul_assoc,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 (h₀ k)).ne']
  have hb := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ U T).trans
    (mul_le_mul hw hi (by positivity) (by positivity))
  rw [he] at hb
  exact (abs_le.mp (le_of_sq_le_sq (by rw [sq_abs];linarith only [hb])
    (by positivity : 0 ≤ 1.02*ζ*V₀))).1

end Wits.Gaussian.V13.Flow
end
end

/- Source module: V13EndPathYSeamMap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def keyFree (k : Fin 12) : Fin 11 :=
  ⟨if k.val < 6 then k.val else k.val-1, by split <;> omega⟩
def weights12 (k : Fin 12) : ℝ :=
  if k = 6 then 0 else lam (keyFree k)^2
def scaledVel (v : Fin 14 → ℝ) (k : Fin 11) := lam k*v (freeIndex k)
def speedZero (v : Fin 14 → ℝ) := Real.sqrt (∑ k, scaledVel v k^2)

theorem free_keys : ∀ k : Fin 12, k ≠ 6 → freeIndex (keyFree k) = k.succ.castSucc := by
  decide +kernel

theorem free_cover : ∀ j : Fin 11,
    (6:Fin (11+1)).succAbove j ≠ 6 ∧ keyFree ((6:Fin (11+1)).succAbove j) = j ∧
    ((6:Fin (11+1)).succAbove j).succ.castSucc = freeIndex j := by decide +kernel

theorem speed_square (v : Fin 14 → ℝ) :
    (∑ k, scaledVel v k^2) = speedZero v^2 := by
  rw [speedZero,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

theorem speed_insert (θ : ℝ) (v : Fin 14 → ℝ) :
    velSq (trialCells θ v) weights12 = speedZero v^2 := by
  rw [velSq,Fin.sum_univ_succAbove _ (6:Fin (11+1)),←speed_square]
  have hp : weights12 6 = 0 := if_pos rfl
  rw [hp,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h₀,h₁,h₂⟩ := free_cover j
  simp only [weights12,if_neg h₀,h₁,trialCells,h₂,scaledVel,mul_pow]

theorem real_density_ratio (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (h₇ : v 7 = 0)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (k : Fin 12) (hk : (trialCells θ v k.succ).vl ≠ 0) :
    0.99*weights12 k ≤ switchWeight (trialCells θ v) sourcePdf x k ∧
    switchWeight (trialCells θ v) sourcePdf x k ≤ 1.01*weights12 k := by
  have he : k ≠ 6 := by
    intro h
    subst k
    exact hk h₇
  have hh := lam_moved ht (v:=fun j => x*v j) (small_part hv hx) (keyFree k)
  rw [free_keys k he] at hh
  rw [weights12,if_neg he]
  change 0.99*_ ≤ sourcePdf (displaced θ (fun j => x*v j) k.succ.castSucc) ∧
    sourcePdf (displaced θ (fun j => x*v j) k.succ.castSucc) ≤ 1.01*_
  constructor <;> linarith only [hh.1,hh.2,sq_nonneg (lam (keyFree k))]

end Wits.Gaussian.V13.FixedPath
end
end
