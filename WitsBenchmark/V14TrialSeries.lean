/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Central
public import Wits.TraceRisk
import WitsBenchmark.V14Names

public import Wits.CentralDensity

public import Wits.BoxConclusions
public import Wits.V11SwapAverage

public import Wits.BoxTail


/- Source module: Switches -/
@[expose] public section

/- The comparisons in S6-S11. External enclosures for the panels and
   rectangles are hypotheses. All decimals below are exact rationals. -/
open Set
noncomputable section
namespace Wits.Switches
open Wits.Variation
set_option maxHeartbeats 1200000

theorem offset {x l r rl rr bl br : ℝ}
    (he : 0.04*(x-l)^2+rl-bl = 0.04*(x-r)^2+rr-br) :
    0.08*(r-l)*(x-(l+r)/2) = rr-rl+bl-br := by linarith

theorem central_offset {l e : ℝ} (hl : 6.193 ≤ l) (hu : l ≤ 7.222)
    (he : |e| ≤ l/2)
    (hc : 0.958*(l/2+|e|)^2-0.979*(l/2-|e|)^2 ≤ 4) :
    |e| < 0.36 := by
  by_contra! ht
  have hs := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hq := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 1.937*l-0.021*(|e|+0.36) by linarith)
  linarith

theorem phase_twelve {I j c t : ℝ}
    (hc : 2*t^2/(3.29462462351828166^2) ≤ 1+c)
    (hj : I+1.17127e-16+2.05e-7*(1+c)-2.602e-16*t ≤ j) :
    I+1.1e-16+2e-7*(1+c) ≤ j := by
  rw [div_le_iff₀ (by norm_num)] at hc
  linarith [sq_nonneg (t-1.5e-7),sq_nonneg t]

theorem phase_thirteen {I s d : ℝ} {j : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ j (d+t*(s-d)) ∧
      DifferentiableAt ℝ (deriv j) (d+t*(s-d)) ∧ 2.0375e-7 ≤ deriv (deriv j) (d+t*(s-d)))
    (he : |deriv j d| ≤ 1e-24) (hi : I-j d ≤ 4.32113e-23) :
    I-4.324e-23+1e-7*(s-d)^2 ≤ j s := by
  have h := phase hd he
  rw [← sq_abs (s-d)]
  linarith [sq_nonneg (|s-d|-1e-24/3.75e-9)]

theorem curvature_from_pairs {F m : ℝ → ℝ} {w : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ (deriv F) t ∧
      deriv (deriv F) t = 0.08*w^2 + deriv (deriv m) t)
    (hpair : ∀ t ∈ Icc (0:ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      deriv (deriv m) t / 2 = a/4+b/12) :
    ∀ t ∈ Icc (0:ℝ) 1, 0.04*w^2 ≤ deriv (deriv F) t/2 := by
  intro t ht
  linarith [(curved_fit hd hpair t ht).2.2]

def energy (u v w : ℝ) := 0.017*u^2+0.060*v^2+0.007*w^2
theorem residual {J I D j u v w V A z dc ε δ : ℝ}
    (he : V^2 = u^2+v^2)
    (hl : j+0.020*u^2+0.063*v^2+0.008*w^2-5.6*A*V-2*A*w-dc*z*V ≤ D)
    (hu : D ≤ J+δ) (hε : 4920*A^2+(dc*z)^2/0.004 ≤ ε) :
    I-J+energy u v w ≤ I-j+ε+δ := by
  ring_nf at hε
  unfold energy
  linarith [sq_nonneg (0.002*V-2.8*A),sq_nonneg (0.001*w-A),sq_nonneg (0.002*V-dc*z)]

theorem phase_budget :
    (4920:ℝ)*(1e-12)^2+(11316*(5e-11)^2+1.35*1e-11)^2/0.004 ≤ 6e-20 ∧
    (4920:ℝ)*(3e-12)^2+(11316*(5e-11)^2+1.5*3e-12)^2/0.004 ≤ 6e-20 ∧
    (4920:ℝ)*(1e-14)^2+(11316*(5e-11)^2+1.5*1e-14)^2/0.004 ≤ 7e-25 := by
  exact ⟨by norm_num,by norm_num,by norm_num⟩

theorem transfer_end {t u v w : ℝ}
    (hb : 1e-7*t^2+energy u v w ≤ 1.18e-22) :
    |t| < 3.45e-8 ∧ |w| < 1.30e-10 ∧ Real.sqrt (u^2+v^2) < 8.35e-11 ∧
      |w|+2.8*Real.sqrt (u^2+v^2) < 3.65e-10 := by
  unfold energy at hb
  have hs := Real.sq_sqrt (show 0 ≤ u^2+v^2 by positivity)
  have h₁ : |t| < 3.45e-8 := by
    by_contra! h
    linarith [sq_abs t,sq_nonneg u,sq_nonneg v,sq_nonneg w,
      pow_le_pow_left₀ (by norm_num) h 2]
  have h₂ : |w| < 1.30e-10 := by
    by_contra! h
    linarith [sq_abs w,sq_nonneg u,sq_nonneg v,sq_nonneg t,
      pow_le_pow_left₀ (by norm_num) h 2]
  have h₃ : Real.sqrt (u^2+v^2) < 8.35e-11 := by
    by_contra! h
    linarith [sq_nonneg v,sq_nonneg w,sq_nonneg t,pow_le_pow_left₀ (by norm_num) h 2]
  exact ⟨h₁,h₂,h₃,by linarith⟩

theorem terminal_transfer {u e : ℝ}
    (h₁ : 44.5916-1.39*3.45e-8-0.045*0.00189-0.03-0.074*0.5 ≤ u)
    (h₂ : u ≤ 44.5918+1.39*3.45e-8+0.045*(0.5+0.00189)+0.03)
    (h₃ : 0 ≤ e-u) (h₄ : e-u < 0.50) :
    44.49 < u ∧ u < 44.66 ∧ 44.49 < e ∧ e < 45.20 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem no_seventh {r D cost : ℝ} (hr : 48.5 ≤ r) (hs : r ≤ 49.4)
    (hd : 3.195 ≤ D) (hu : D ≤ 4.9)
    (incumbent : cost < 0.9408-0.04*((49.4-44.864)^2-(r-44.864)^2))
    (a : r ≤ 49.25 → 0.895 ≤ cost)
    (b : 49.25 ≤ r → r ≤ 49.35 → 0.927 ≤ cost)
    (c : 49.35 ≤ r → 3.195 ≤ D → D ≤ 4.15 → 0.944 ≤ cost)
    (d : 49.35 ≤ r → 4.15 ≤ D → D ≤ 4.9 → 0.9419-0.0003 ≤ cost) : False := by
  have hx : 0 ≤ r-44.864 := by linarith
  by_cases h : r ≤ 49.25
  · linarith [a h,pow_le_pow_left₀ hx (show r-44.864 ≤ 49.25-44.864 by linarith) 2]
  by_cases ht : r ≤ 49.35
  · linarith [b (by linarith) ht,pow_le_pow_left₀ hx (show r-44.864 ≤ 49.35-44.864 by linarith) 2]
  have hcost : cost < 0.9408 := by
    linarith [pow_le_pow_left₀ hx (show r-44.864 ≤ 49.4-44.864 by linarith) 2]
  rcases le_total D 4.15 with h₁|h₂
  · linarith [c (by linarith) hd h₁]
  · linarith [d (by linarith) h₂ hu]

end Wits.Switches
end
end

/- Source module: V14NewPhasePrices -/
@[expose] public section

/-! E.18, conversion of the last-column and endpoint tests into prices.
Only derivatives and the anchor tests are inputs. There is no input
inequality for the prices away from the central phase. -/
open Set Real
noncomputable section
namespace Wits.Gaussian.V14.PhasePrices
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option Elab.async false

def d : ℝ := 3.29462462351828166
def ω : ℝ := π/d
variable {j : ℝ → ℝ} {x a b I R : ℝ}

theorem d_pos : 0 < d := by norm_num [d]
theorem omega_d : ω*d = π := div_mul_cancel₀ _ d_pos.ne'
theorem omega_bound : 0.953 ≤ ω ∧ ω ≤ 0.954 := by
  unfold ω
  rw [le_div_iff₀ d_pos,div_le_iff₀ d_pos]
  unfold d
  constructor <;> linarith only [Real.pi_lt_d4,Real.pi_gt_d4]
theorem omega_pos : 0 < ω := by linarith only [omega_bound.1]

private theorem ends {f g : ℝ → ℝ} (h : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hp : ∀ t ∈ Icc a b, 0 ≤ g t) :
    f a ≤ f b := by
  have hh : MonotoneOn f (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hp t (interior_subset ht))
  exact hh (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

/-- Both thirteen-cell intervals, retaining extra latitude in the anchor
derivative test. In particular the manuscript's 10⁻²⁴ is sufficient. -/
theorem thirteen (ht : |x-d| ≤ R) (hi : I-j d ≤ 4.32113e-23)
    (he : |deriv j d| ≤ 1.4e-17)
    (hd : ∀ t, |t-d| ≤ R → DifferentiableAt ℝ j t ∧
      DifferentiableAt ℝ (deriv j) t ∧ |deriv (deriv j) t - 2.1275e-7| ≤ 9e-9) :
    I-4.324e-23+1e-7*(x-d)^2 ≤ j x := by
  refine le_trans ?_ (Variation.phase (c:=2.0375e-7) (s:=x) ?_ he)
  · rw [←sq_abs (x-d)]
    linarith only [hi,sq_nonneg (|x-d|-1.4e-17/3.75e-9)]
  intro t ht'
  have hx : |d+t*(x-d)-d| ≤ R := by
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht'.2).trans ht
  obtain ⟨h₁,h₂,h₃⟩ := hd _ hx
  exact ⟨h₁,h₂,by linarith only [(abs_le.mp h₃).1]⟩

theorem jordan (hx : x ∈ Icc (0:ℝ) (d/2)) :
    x ≤ d/2 * sin (ω*x) := by
  have ht : ω*x ≤ π/2 := by
    rw [←omega_d]
    linarith only [mul_le_mul_of_nonneg_left hx.2 omega_pos.le]
  have hh := Real.mul_le_sin (mul_nonneg omega_pos.le hx.1) ht
  have he : d/2 * (2/π*(ω*x)) = x := by
    unfold ω
    field_simp [Real.pi_pos.ne',d_pos.ne']
  exact he.ge.trans (mul_le_mul_of_nonneg_left hh (by linarith only [d_pos]))

theorem cosine_floor (hx : x ∈ Icc (0:ℝ) d) :
    2*(d-x)^2/d^2 ≤ 1+cos (ω*x) := by
  let y := (d-x)/2
  have hy : y ∈ Icc (0:ℝ) (d/2) :=
    ⟨by unfold y;linarith only [hx.2],by unfold y;linarith only [hx.1]⟩
  have h : y^2 ≤ (d/2 * sin (ω*y))^2 := pow_le_pow_left₀ hy.1 (jordan hy) 2
  have he : ω*x = π-2*(ω*y) := by unfold y;linarith only [omega_d]
  rw [he,Real.cos_pi_sub,Real.cos_two_mul',div_le_iff₀ (sq_pos_of_pos d_pos)]
  rw [mul_pow] at h
  have hh : d^2*(sin (ω*y)^2+cos (ω*y)^2) = d^2 := by
    rw [Real.sin_sq_add_cos_sq,mul_one]
  have hs : 4*y^2 = (d-x)^2 := by unfold y;ring
  linarith only [hh,hs,h]

def Test (j : ℝ → ℝ) (t r : ℝ) : Prop :=
  DifferentiableAt ℝ j t ∧ DifferentiableAt ℝ (deriv j) t ∧
  |deriv (deriv j) t+2.24e-7*cos (ω*t)*ω| ≤ r

private theorem freq_deriv (t : ℝ) : HasDerivAt (fun z : ℝ => ω*z) ω t := by
  simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω

theorem original_slope (hx : x ∈ Icc (0:ℝ) d)
    (h : ∀ t ∈ Icc (0:ℝ) d, Test j t 1.7e-8)
    (h₀ : deriv j 0 = 0) (h₁ : deriv j d ≤ 2.602e-16) :
    2.05e-7*ω*sin (ω*x)-2.602e-16 ≤ -deriv j x := by
  let f : ℝ → ℝ := fun t => deriv j t + 2.24e-7*sin (ω*t)
  let g : ℝ → ℝ := fun t => deriv (deriv j) t + 2.24e-7*(cos (ω*t)*ω)
  have hd (t) (ht : t ∈ Icc (0:ℝ) d) : HasDerivAt f (g t) t :=
    (h t ht).2.1.hasDerivAt.add ((freq_deriv t).sin.const_mul _)
  have he (t) (ht : t ∈ Icc (0:ℝ) d) : |g t| ≤ 1.7e-8 := by
    dsimp only [g];rw [←mul_assoc];exact (h t ht).2.2
  have hb : ∃ a, 0 ≤ a ∧ a ≤ d/2*sin (ω*x) ∧ f x ≤ 1.7e-8*a+2.602e-16 := by
    rcases le_total x (d/2) with hh|hh
    · refine ⟨x,hx.1,jordan ⟨hx.1,hh⟩,?_⟩
      have hsub : Icc (0:ℝ) x ⊆ Icc (0:ℝ) d := Icc_subset_Icc_right hx.2
      have hl := ends (f:=fun t => 1.7e-8*t-f t) (g:=fun t => 1.7e-8*1-g t) hx.1
        (fun t ht => ((hasDerivAt_id' t).const_mul _).sub (hd t (hsub ht)))
        (fun t ht => by linarith only [(abs_le.mp (he t (hsub ht))).2])
      have hf₀ : f 0 = 0 := by simp [f,h₀]
      simp only [hf₀] at hl
      linarith only [hl]
    have ha : d-x ∈ Icc (0:ℝ) (d/2) :=
      ⟨sub_nonneg.mpr hx.2,by linarith only [hh]⟩
    have hsub : Icc x d ⊆ Icc (0:ℝ) d := Icc_subset_Icc_left hx.1
    have hl := ends (f:=fun t => 1.7e-8*t+f t) (g:=fun t => 1.7e-8*1+g t) hx.2
      (fun t ht => ((hasDerivAt_id' t).const_mul _).add (hd t (hsub ht)))
      (fun t ht => by linarith only [(abs_le.mp (he t (hsub ht))).1])
    have hj := jordan ha
    rw [mul_sub,omega_d,Real.sin_pi_sub] at hj
    have hf₁ : f d = deriv j d := by simp [f,omega_d]
    simp only [hf₁] at hl
    exact ⟨d-x,ha.1,hj,by linarith only [hl,h₁]⟩
  obtain ⟨a,_,h₂,h₃⟩ := hb
  have hs : 0 ≤ sin (ω*x) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg omega_pos.le hx.1)
    ((mul_le_mul_of_nonneg_left hx.2 omega_pos.le).trans_eq omega_d)
  have hw : 2.05e-7*ω ≤ 2.24e-7-1.7e-8*d/2 := by
    unfold d
    linarith only [omega_bound.2]
  dsimp only [f] at h₃
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hw hs]

theorem original (hx : x ∈ Icc (0:ℝ) d)
    (h : ∀ t ∈ Icc (0:ℝ) d, Test j t 1.7e-8)
    (hi : 1.17127e-16 ≤ j d-I)
    (h₀ : deriv j 0 = 0) (h₁ : deriv j d ≤ 2.602e-16) :
    I+1.1e-16+2e-7*(1+cos (ω*x)) ≤ j x := by
  have hsub : Icc x d ⊆ Icc (0:ℝ) d := Icc_subset_Icc_left hx.1
  have hl := ends (f:=fun t => 2.05e-7*cos (ω*t)+2.602e-16*t-j t)
    (g:=fun t => 2.05e-7*(-sin (ω*t)*ω)+2.602e-16*1-deriv j t) hx.2
    (fun t ht => (((freq_deriv t).cos.const_mul _).add
      ((hasDerivAt_id' t).const_mul _)).sub (h t (hsub ht)).1.hasDerivAt)
    (fun t ht => by linarith only [original_slope (hsub ht) h h₀ h₁])
  simp only [omega_d,Real.cos_pi] at hl
  exact Switches.phase_twelve (cosine_floor hx) (by linarith only [hi,hl])

theorem continued_curvature (hx : x ∈ Icc d (d+0.070))
    (h : Test j x 2.8e-8) :
    0 < deriv (deriv j) x + 2e-7*ω*(cos (ω*x)*ω) := by
  have h₀ : 0 ≤ ω*x-π := by linarith only [omega_d, mul_le_mul_of_nonneg_left hx.1 omega_pos.le]
  have h₁ : ω*x-π ≤ 0.07 := by linarith only [omega_d, mul_le_mul_of_nonneg_left hx.2 omega_pos.le,omega_bound.2]
  have hc := Real.one_sub_sq_div_two_le_cos (x:=ω*x-π)
  rw [Real.cos_sub_pi] at hc
  have hn : 0.997 ≤ -cos (ω*x) := by
    linarith only [hc,pow_le_pow_left₀ h₀ h₁ 2]
  have hp : 3e-8 ≤ 2.24e-7*ω-2e-7*ω^2 := by
    linarith only [omega_bound.1,pow_le_pow_left₀ omega_pos.le omega_bound.2 2]
  have hb := mul_le_mul hp hn (by norm_num) (le_trans (by norm_num) hp)
  linarith only [hb,(abs_le.mp h.2.2).1]

theorem continued (hx : x ∈ Icc d (d+0.070))
    (h : ∀ t ∈ Icc d (d+0.070), Test j t 2.8e-8)
    (hi : 1.17127e-16 ≤ j d-I) (h₁ : 0 ≤ deriv j d) :
    I+1.1e-16+2e-7*(1+cos (ω*x)) ≤ j x := by
  have hs (a : ℝ) (ha : a ∈ Icc d (d+0.070)) :
      0 ≤ deriv j a + 2e-7*ω*sin (ω*a) := by
    have hsub : Icc d a ⊆ Icc d (d+0.070) := Icc_subset_Icc_right ha.2
    have hz := ends (f:=fun t => deriv j t + 2e-7*ω*sin (ω*t))
      (g:=fun t => deriv (deriv j) t+2e-7*ω*(cos (ω*t)*ω)) ha.1
      (fun t ht => (h t (hsub ht)).2.1.hasDerivAt.add ((freq_deriv t).sin.const_mul _))
      (fun t ht => (continued_curvature (hsub ht) (h t (hsub ht))).le)
    simp only [omega_d,Real.sin_pi] at hz
    linarith only [hz,h₁]
  have hsub : Icc d x ⊆ Icc d (d+0.070) := Icc_subset_Icc_right hx.2
  have hl := ends (f:=fun t => j t-2e-7*cos (ω*t))
    (g:=fun t => deriv j t-2e-7*(-sin (ω*t)*ω)) hx.1
    (fun t ht => (h t (hsub ht)).1.hasDerivAt.sub ((freq_deriv t).cos.const_mul _))
    (fun t ht => by linarith only [hs t (hsub ht)])
  simp only [omega_d,Real.cos_pi] at hl
  linarith only [hl,hi]

theorem twelve
    (h₀ : ∀ t ∈ Icc (0:ℝ) d, Test j t 1.7e-8)
    (h₁ : ∀ t ∈ Icc d (d+0.070), Test j t 2.8e-8)
    (hi : 1.17127e-16 ≤ j d-I) (hz : deriv j 0 = 0)
    (he : deriv j d ∈ Icc (2.60e-16:ℝ) 2.602e-16)
    (hx : x ∈ Icc (0:ℝ) (d+0.070)) :
    I+1.1e-16+2e-7*(1+cos (ω*x)) ≤ j x := by
  rcases le_total x d with h|h
  · exact original ⟨hx.1,h⟩ h₀ hi hz he.2
  exact continued ⟨h,hx.2⟩ h₁ hi (le_trans (by norm_num) he.1)

end Wits.Gaussian.V14.PhasePrices
end
end

/- Source module: V14OuterTail -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

open Parameters Central
variable {p : Parameters}

def Q (p : Parameters) (x : ℝ) := p.source.real (Ioi x)

theorem Q_pos (p : Parameters) (x : ℝ) : 0 < Q p x := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at h'

theorem Q_eq (p : Parameters) (r : ℝ) : Q p r = ∫ x in Ioi r, dens p x := by
  have he : Q p r = ∫ x in Ioi r, (1:ℝ) ∂p.source := by
    rw [setIntegral_const,smul_eq_mul,mul_one];rfl
  rw [he,←integral_indicator measurableSet_Ioi,source,
    integral_gaussianReal_eq_integral_smul p.Vpos,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,dens,indicator]
  split <;> simp

theorem Q_shift (p : Parameters) (r d : ℝ) : Q p (r+d) = ∫ x in Ioi r, dens p (x+d) := by
  rw [Q_eq,←integral_indicator measurableSet_Ioi,←integral_add_right_eq_self _ d,
    ←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator,mem_Ioi]

theorem dens_change (hp : p.σ = 5) (x d : ℝ) :
    dens p (x+d) = Real.exp (-(2*x*d+d^2)/50)*dens p x := by
  have hc : ∀ z, dens p z = (Real.sqrt (2*Real.pi*p.σ^2))⁻¹*Real.exp (-(z-0)^2/(2*p.σ^2)) := fun _ => rfl
  rw [hc,hc,hp]
  simp only [sub_zero]
  rw [mul_left_comm (Real.exp _),←Real.exp_add]
  congr 2
  ring

theorem Q_small (hp : p.σ = 5) :
    Q p 49.4 / Q p 40.99 < 0.00001 := by
  have he : Real.exp (-12) < 0.00001 := by
    have hz : (2.7:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hn := pow_le_pow_left₀ (by norm_num) hz 12
    rw [←Real.exp_nat_mul,mul_one] at hn
    norm_num at hn
    rw [Real.exp_neg,inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith
  apply lt_of_le_of_lt _ he
  rw [div_le_iff₀ (Q_pos _ _),show (49.4:ℝ) = 40.99+8.41 by norm_num,
    Q_shift,Q_eq,←integral_const_mul]
  have hi : Integrable (dens p) := integrable_gaussianPDFReal _ _
  apply integral_mono_of_nonneg (.of_forall fun _ => gaussianPDFReal_nonneg ..)
    ((hi.const_mul _).integrableOn)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change dens p (x+8.41) ≤ _
  rw [dens_change hp]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  apply Real.exp_le_exp.mpr
  rw [mem_Ioi] at hx
  linarith

theorem improved_ratio (hp : p.σ = 5) {r m : ℝ} (hr : r ≤ 40.99)
    (hb : m / Q p r < 280000) :
    m / p.source.real (Ioc r 49.4) < 280100 := by
  have h₁ := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have h₂ := (div_lt_iff₀ (Q_pos _ _)).mp hb
  have h₃ : Q p 40.99 ≤ Q p r := measureReal_mono (Ioi_subset_Ioi hr)
  have h₄ := Q_pos p r
  have hs : p.source.real (Ioc r 49.4) = Q p r - Q p 49.4 := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi (by linarith)) measurableSet_Ioi]
    rfl
  rw [hs,div_lt_iff₀ (by linarith : 0 < Q p r - Q p 49.4)]
  linarith

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14TrialFloat -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters


/- Finite binary64 computations represented by signed counts of 2^(-1074).
   Ratio inputs are in these same units. Each operation rounds at its own
   binade and halfway cases select the even mantissa. -/
def one64 : ℕ := 2^1074
def exponent64 (q : ℕ) : ℕ → ℕ → ℕ
  | 0,k => k
  | l+1,k => exponent64 q l (if 2^(k+2^l) ≤ q then k+2^l else k)
def spacing64 (n d : ℕ) : ℕ := 2 ^ (exponent64 (n/d) 11 0-52)
def tie64 (n d : ℕ) : ℕ :=
  let q := n/d
  let r := n%d
  if 2*r < d ∨ (2*r = d ∧ q%2 = 0) then q else q+1
def round64 (x : ℤ) (d : ℕ) : ℤ :=
  let b := spacing64 x.natAbs d
  let a := b*tie64 x.natAbs (d*b)
  if x < 0 then -(a : ℤ) else (a : ℤ)
def mul64 (x y : ℤ) := round64 (x*y) one64
def add64 (x y : ℤ) := round64 (x+y) 1
def eeStage (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (add64 (one64:ℤ) a,a)
  | k+1 =>
    let c := eeStage a k
    let t := mul64 c.2 (round64 a (k+2))
    (add64 c.1 t,t)
def repeat64 : ℕ → ℤ → ℤ
  | 0,x => x
  | k+1,x => repeat64 k (mul64 x x)
def literal025 := round64 (one64:ℤ) 40
def literal301 := round64 (301*(one64:ℤ)) 100
def eeInput (j : ℤ) := round64 (literal025*j) 1
def ee64 (j : ℤ) :=
  let a := round64 (eeInput j) 2048
  repeat64 11 (eeStage a 15).1

theorem literals64 :
    literal025 = 7205759403792794 * ((2^1016:ℕ):ℤ) ∧
    literal301 = 6777917439192596 * ((2^1023:ℕ):ℤ) ∧
    100*literal301 < 301*(one64:ℤ) := by decide +kernel

end Wits.Gaussian.V14
end
end

/- Source module: V14TrialSeries -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Trial
open TableBound Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

def prec : ℕ := 10^40
def lowC : ℕ := 3989422804014326779 * 10^21
def highC : ℕ := 3989422804014326780 * 10^21
def denom (source : Bool) : ℕ := if source then 2501 else 100000
def den (a : Bool) (j : ℕ) := (2*(denom a)^2)^j*j.factorial
def root (a : Bool) := den a 201 * (403:ℕ).factorial
def num (a d : Bool) (x j : ℕ) :=
  (root a/(den a j * factor d j)) * x^(2*j) * (if d then x else denom a)
def scale (a : Bool) := root a * denom a
def point (a : Bool) (x : ℕ) := (x:ℝ)/denom a

theorem normalizer :
    (lowC:ℝ) ≤ prec*unitFactor ∧ (prec:ℝ)*unitFactor ≤ highC := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  rw [unitFactor,← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hp]
    norm_num only [prec,lowC]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,hs]
    linarith only [Real.pi_lt_d20]
  rw [div_le_iff₀ hp]
  norm_num only [prec,highC]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs]
  linarith only [Real.pi_gt_d20]

theorem denom_pos (a : Bool) : 0 < denom a := by cases a <;> decide
theorem prec_pos : 0 < prec := by decide
theorem den_pos (a : Bool) (i : ℕ) : 0 < den a i := by
  have := denom_pos a
  unfold den
  positivity
theorem root_pos (a : Bool) : 0 < root a := Nat.mul_pos (den_pos _ _) (Nat.factorial_pos _)
theorem scale_pos (a : Bool) : 0 < scale a := Nat.mul_pos (root_pos a) (denom_pos a)
theorem point_nn (a : Bool) (x : ℕ) : 0 ≤ point a x := by unfold point; positivity

theorem clears (a d : Bool) {i : ℕ} (hi : i ≤ 201) : den a i * factor d i ∣ root a := by
  apply Nat.mul_dvd_mul
  · exact Nat.mul_dvd_mul (pow_dvd_pow _ hi) (Nat.factorial_dvd_factorial hi)
  cases d
  · exact one_dvd _
  exact Nat.dvd_factorial (by omega : 0 < 2*i+1) (by omega : 2*i+1 ≤ 403)

theorem num_eq (a d : Bool) (x : ℕ) {i : ℕ} (hi : i ≤ 201) :
    (num a d x i:ℝ) = scale a * element d i (point a x) := by
  let u := root a/(den a i * factor d i)
  have he : (root a:ℝ) = (u:ℝ) * den a i * factor d i := by
    exact_mod_cast (by rw [mul_assoc];exact (Nat.div_mul_cancel (clears a d hi)).symm :
      root a = u * den a i * factor d i)
  have hu : 0 < (denom a:ℝ) := by exact_mod_cast denom_pos a
  have hd : (num a d x i:ℝ) =
      (u:ℝ) * (x:ℝ)^(2*i) * (if d then (x:ℝ) else (denom a:ℝ)) := by
    unfold num
    simp only [u,Nat.cast_mul,Nat.cast_pow,apply_ite Nat.cast]
  rw [hd,scale,Nat.cast_mul,he]
  cases d <;> simp only [factor,element,point,baseTerm,den,Bool.false_eq_true,if_true,if_false,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,mul_pow,div_pow,← pow_mul] <;>
    field_simp <;> ring

def positiveSum (a d : Bool) (x : ℕ) := accum (fun i => num a d x (2*i)) 101
def negativeSum (a d : Bool) (x n : ℕ) := accum (fun i => num a d x (2*i+1)) n
def down (a d : Bool) (x : ℕ) := positiveSum a d x - negativeSum a d x 101
def up (a d : Bool) (x : ℕ) := positiveSum a d x - negativeSum a d x 100

theorem lower_taylor (a d : Bool) (x : ℕ) :
    (positiveSum a d x:ℝ) - negativeSum a d x 101 = scale a*approx d 101 (point a x) := by
  rw [positiveSum,negativeSum,accum_eq,accum_eq,approx,mul_sub,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => num_eq a d x (by have := mem_range.mp hi;omega)
  exact Finset.sum_congr rfl fun i hi => num_eq a d x (by have := mem_range.mp hi;omega)

theorem int_bounds (a d : Bool) (x : ℕ) :
    (down a d x:ℝ) ≤ scale a*unnorm d (point a x) ∧
    scale a*unnorm d (point a x) ≤ up a d x := by
  have hp : 0 ≤ (scale a:ℝ) := by positivity
  have hl := (approx_bounds d 101 (point_nn a x)).1
  have hh := (approx_bounds d 100 (point_nn a x)).2
  constructor
  · rcases le_total (negativeSum a d x 101) (positiveSum a d x) with h|h
    · rw [down,Nat.cast_sub h,lower_taylor]
      exact mul_le_mul_of_nonneg_left hl hp
    rw [down,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg hp (unnorm_nn d (point_nn a x))
  have hs : (positiveSum a d x:ℝ)-negativeSum a d x 100 ≤ (up a d x:ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show positiveSum a d x ≤ up a d x + negativeSum a d x 100 by unfold up;omega)
  have he := lower_taylor a d x
  rw [show 101=100+1 by decide, approx_step] at he
  have hn : negativeSum a d x 101 = negativeSum a d x 100 + num a d x 201 := by
    rw [negativeSum,negativeSum,show 101=100+1 by decide,accum]
  rw [hn, Nat.cast_add, num_eq a d x (by decide)] at he
  apply (mul_le_mul_of_nonneg_left hh hp).trans
  linarith only [he,hs]

def lower (a d : Bool) (x : ℕ) := lowC*down a d x/scale a
def upper (a d : Bool) (x : ℕ) := highC*up a d x/scale a + 1

theorem rounded (a d : Bool) (x : ℕ) :
    (lower a d x:ℝ) ≤ (prec:ℝ)*(unitFactor*unnorm d (point a x)) ∧
    (prec:ℝ)*(unitFactor*unnorm d (point a x)) ≤ (upper a d x:ℝ) := by
  have hn := unnorm_nn d (point_nn a x)
  have hs : 0 < (scale a:ℝ) := by exact_mod_cast scale_pos a
  have hp : 0 ≤ (prec:ℝ)*unitFactor := mul_nonneg (by positivity) norm_pos.le
  obtain ⟨h1,h2⟩ := int_bounds a d x
  constructor
  · have hl : (scale a:ℝ)*(lower a d x:ℝ) ≤ lowC*(down a d x:ℝ) := by
      exact_mod_cast Nat.mul_div_le (lowC*down a d x) (scale a)
    apply le_of_mul_le_mul_left _ hs
    apply hl.trans
    exact (mul_le_mul normalizer.1 h1 (by positivity) hp).trans (le_of_eq (by ring))
  have hu : (highC:ℝ)*(up a d x:ℝ) < (upper a d x:ℝ)*scale a := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (scale_pos a)).mp
      (Nat.lt_succ_self (highC*up a d x/scale a))
  apply le_of_mul_le_mul_right _ hs
  exact le_trans (le_of_eq (by ring : (prec:ℝ)*(unitFactor*unnorm d (point a x))*scale a =
    ((prec:ℝ)*unitFactor)*(scale a*unnorm d (point a x))))
    ((mul_le_mul normalizer.2 h2 (mul_nonneg hs.le hn) (by positivity)).trans hu.le)

end Wits.Gaussian.Trial
end
end
