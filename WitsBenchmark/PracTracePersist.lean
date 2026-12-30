/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Wits.Suffix
public import Wits.TraceCheck
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBridge_M
public import Wits.Suffix
public import Wits.TraceCheck

public import WitsBenchmark.PracEvery



public import WitsBenchmark.PracIncoming

/- Source module: PracTraceSine -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open scoped Real
theorem small_support (hz : 0 ≤ z) (hz' : z ≤ 0.41) : 0.96*z ≤ sin z := by
  have he := Real.sin_bound (x:=z) (by rw [abs_of_nonneg hz];linarith)
  rw [abs_of_nonneg hz] at he
  have h2 := pow_le_pow_left₀ hz hz' 2
  have h3 := pow_le_pow_left₀ hz hz' 4
  linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_left h2 hz,
    mul_le_mul_of_nonneg_left h3 hz,hz]

theorem start_sine (hf : Forced f) (ha : Center f a) (hr : f a ≤ 0.22)
    (hd : 0 ≤ d) (hd' : d ≤ reach) : 0.326*min d 0.25 ≤ deriv f (a+d) := by
  have h0 := (hf.cosine ha.2 (by norm_num : (1:ℝ)^2=1) hd hd').2
  rw [one_mul,one_mul] at h0
  let v := min d 0.25
  have hv : 0 ≤ v := le_min hd (by norm_num)
  have hs : 0 ≤ freq*v := mul_nonneg freq_pos.le hv
  have h1 : freq*v ≤ 0.41 := by
    have ht : v ≤ 0.25 := min_le_right _ _
    linarith only [freq_limits.2,mul_le_mul_of_nonneg_left ht freq_pos.le]
  have h2 : freq*d ≤ π/2 := (mul_le_mul_of_nonneg_left hd' freq_pos.le).trans_eq reach_eq
  have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hs,Real.pi_pos] : -(π/2) ≤ freq*v) h2
    (mul_le_mul_of_nonneg_left (min_le_left d 0.25) freq_pos.le)
  have h4 : 0.13*freq ≤ freq*(0.35-f a) := by
    linarith only [mul_le_mul_of_nonneg_left hr freq_pos.le]
  have h5 := mul_le_mul h4 ((small_support hs h1).trans h3)
    (show 0 ≤ 0.96*(freq*v) by positivity) (by linarith only [h4,freq_pos])
  change 0.326*v ≤ _
  linarith only [h0,h5,hv,congrArg (fun w : ℝ => w*v) freq_sq]

theorem start_displacement (hf : Forced f) (ha : Center f a) (hr : f a ≤ 0.22)
    (ho : Opt 0.04 f (a+x) (a+d)) (hd : 0 ≤ d) (hd' : d ≤ reach) (hx : x ≤ 1.21) :
    d ≤ 0.20*x := by
  have h1 := start_sine hf ha hr hd hd'
  have h2 := Wits.stationary ho (hf.diff _).hasDerivAt
  rcases le_total d 0.25 with h|h
  · rw [min_eq_left h] at h1
    linarith only [hd,h1,h2]
  rw [min_eq_right h] at h1
  linarith only [h1,h2,hx,h]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracTracePrice_M -/
@[expose] public section

/-! ### PracTracePrice -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def Remains (f : ℝ → ℝ) (a x : ℝ) :=
  ∀ y ∈ Icc 0 x, ∃ u, Opt 0.04 f (a+y) u ∧ u-a ≤ 0.20*y

theorem near_price (h : Remains f a x) (hx : 0 ≤ x) (ho : Opt 0.04 f a a)
    (hu : Opt 0.04 f (a+x) u) :
    f a+0.032*x^2 ≤ row 0.04 f (a+x) u := by
  have estimate (n : ℕ) : ∀ y z v w : ℝ, 0 ≤ y → y ≤ z → z ≤ x →
      Opt 0.04 f (a+y) v → Opt 0.04 f (a+z) w →
      row 0.04 f (a+y) v+0.032*(z^2-y^2) ≤
        row 0.04 f (a+z) w+0.008*(1/2)^n*(z-y)^2 := by
    induction n with
    | zero =>
      intro y z v w hy hyz hz hv hw
      obtain ⟨j,hj,hnear⟩ := h z ⟨hy.trans hyz,hz⟩
      have h1 := hv j
      have h2 := hj w
      unfold row at h1 h2 ⊢
      rw [pow_zero]
      linarith only [h1,h2,mul_le_mul_of_nonneg_right hnear (sub_nonneg.mpr hyz)]
    | succ n ih =>
      intro y z v w hy hyz hz hv hw
      let m := (y+z)/2
      have hl : y ≤ m := by unfold m;linarith
      have hr : m ≤ z := by unfold m;linarith
      obtain ⟨j,hj,_⟩ := h m ⟨hy.trans hl,hr.trans hz⟩
      have h1 := ih y m v j hy hl (hr.trans hz) hv hj
      have h2 := ih m z j w (hy.trans hl) hr hz hj hw
      rw [pow_succ (1/2:ℝ) n]
      unfold m at h1 h2
      linarith only [h1,h2]
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (0.008:ℝ)
  have he' := (he.mul_const ((x-0)^2)).const_add (row 0.04 f (a+x) u)
  have hle := ge_of_tendsto he' (show ∀ᶠ n : ℕ in atTop,
    row 0.04 f (a+0) a+0.032*(x^2-0^2) ≤ row 0.04 f (a+x) u+0.008*(1/2)^n*(x-0)^2
      from .of_forall (fun n => estimate n 0 x a u le_rfl hx le_rfl (by rwa [add_zero]) hu))
  simpa [row] using hle

end Wits.Gaussian.Local.Low
end
end

/-! ### PracTraceStart -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem trace_start (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : Center (R h) a) (hr : R h a ≤ 0.22) (hx : |x-a| ≤ 1.21)
    (ho : Opt 0.04 (R h) x u) :
    u ∈ basin (R h) a ∧ |u-a| < 0.66 ∧ R h u ≤ 0.278564 := by
  have hf := forced hc hm hb hg
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,sub_sq_comm] at hs
  have high : row 0.04 (R h) x u ≤ 0.278564 := by
    apply (ho a).trans
    unfold row
    linarith only [hr,hs]
  have hu : R h u ≤ 0.278564 := le_trans (le_add_of_nonneg_left (by positivity)) high
  obtain ⟨c,hc',hv⟩ := hf.owner (hu.trans_lt (by norm_num : (0.278564:ℝ)<0.35))
  have he : c=a := by
    by_contra hn
    have hh := separation hc hm hb hg hc' ha (Ne.symm hn)
    have hv' := abs_sub_le a x c
    rw [abs_sub_comm a x] at hv'
    rcases lt_or_ge (R h c) 0.16 with h1|h1
    · have h2 : 2.79 ≤ |x-c| := by linarith only [hv',hx,hh.2.1 h1]
      have h3 := pow_le_pow_left₀ (by norm_num) h2 2
      rw [sq_abs] at h3
      have h4 := (full_coarse hf hc' hv (R_nn h c) x).trans high
      norm_num at h4
      linarith only [h3,h4]
    have h2 : 2.34 ≤ |x-c| := by linarith only [hv',hx,hh.1]
    have h3 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [sq_abs] at h3
    linarith only [h3,(coarse_D hf hc' hv h1 x).trans high]
  subst c
  refine ⟨hv,?_,hu⟩
  have hr' : 0.13 ≤ 0.35-R h a := by linarith
  have hlow := hf.increase ha hv
  have h0 := ho a
  unfold row at h0
  by_contra! hbad
  have hsq := pow_le_pow_left₀ (by norm_num) hbad 2
  have h5 := mul_le_mul_of_nonneg_right hr' (sq_nonneg (|u-a|/0.972))
  norm_num at hlow h5
  linarith only [h0,hlow,h5,sq_nonneg (u-x),hsq,hs]

end Wits.Gaussian.Local.Low
end
end
end

/- Source module: PracTracePersist -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Trace
theorem basic_center (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a) :
    Opt 0.04 (R (p.fit T)) a a := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨v,hv⟩ := last_exists (by norm_num : (0:ℝ) < 0.04) (actual ht).diff.continuous
    (R_nn (p.fit T)) a
  exact wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha hv.1 ▸ hv.1

theorem start_analytic (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hx : x ∈ Icc (0:ℝ) 1.21) :
    let f := R (p.fit T)
    let F := inverseBranch f a
    OneSide f a (a+x) ∧ Opt 0.04 f (a+x) (F (a+x)) ∧
      AnalyticAt ℝ F (a+x) ∧ 0 < deriv F (a+x) ∧ deriv F (a+x) < 0.30 ∧
      ∀ u, Opt 0.04 f (a+x) u → 0 ≤ u-a ∧ u-a ≤ 0.20*x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := actual ht
  have hdist : |a+x-a| ≤ 1.21 := by rw [add_sub_cancel_left,abs_of_nonneg hx.1];exact hx.2
  have hv (u : ℝ) (ho : Opt 0.04 (R (p.fit T)) (a+x) u) :=
    trace_start (post_cont _) (post_mono _) (by have := p.hs;positivity)
      (Remote.canonical_policy ht).recv ha hr hdist ho
  obtain ⟨v,hv'⟩ := last_exists (by norm_num : (0:ℝ) < 0.04) hf.diff.continuous
    (R_nn (p.fit T)) (a+x)
  have ho := hv'.1
  obtain ⟨h0,han,hp,he⟩ := physical_branch ht (hv v ho).1 ho
  refine ⟨one_of_all hf ⟨v,ho⟩ (fun w hw => (hv w hw).1),by rwa [h0],han,hp,?_,?_⟩
  · have hd := hf.force v
    rw [freq_sq] at hd
    norm_num at hd
    have hq : R (p.fit T) v ≤ 0.278564 := (hv v ho).2.2
    have hh : 0.1867 < deriv (deriv (R (p.fit T))) v := by
      linarith only [hd,hq]
    linarith only [hp,he,mul_lt_mul_of_pos_right hh hp]
  intro u hu
  have h1 : 0 ≤ u-a := by
    rcases hx.1.eq_or_lt with hx0|hx0
    · rw [← hx0,add_zero] at hu
      have hh := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
        (Remote.canonical_policy ht).recv ha hu
      exact sub_nonneg.mpr hh.ge
    exact sub_nonneg.mpr (ordered (by norm_num) (lt_add_of_pos_right _ hx0) (basic_center ht ha) hu)
  have hd := hf.radius ha (hv u hu).1
  rw [abs_of_nonneg h1] at hd
  exact ⟨h1,start_displacement hf ha hr (by rwa [add_sub_cancel]) h1 hd.le hx.2⟩

end Wits.Gaussian.Local.Low
end
end
