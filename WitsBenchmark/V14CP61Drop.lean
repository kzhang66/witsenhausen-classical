/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Tactic.Linarith
public import Wits.Benchmark
public import Wits.TracePosterior
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracTracePersist
public import WitsBenchmark.PracTraceShift_M
public import WitsBenchmark.PracVol
public import WitsBenchmark.PracBoundCover
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.V11SwapAverage


/- Source module: V14SavingNearComparison -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

theorem displacement (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hx : 0 ≤ x) (ho : Opt 0.04 (R (p.fit T)) (a+x) (a+e)) :
    0 ≤ e ∧ R (p.fit T) (a+e) ≤ R (p.fit T) a + 0.04*e*(2*x-e) ∧
    deriv (R (p.fit T)) (a+e) = 0.08*(x-e) := by
  refine ⟨?_,?_,root_opt (actual ht) ho⟩
  · rcases hx.eq_or_lt with h|h
    · subst x
      rw [add_zero] at ho
      have hm := start_analytic ht ha hr (x:=0) ⟨le_rfl,by norm_num⟩
      have h₀ := hm.2.2.2.2.2 (a+e) (by rwa [add_zero])
      linarith only [h₀.1]
    · linarith only [ordered (by norm_num : (0:ℝ)<0.04) (by linarith : a < a+x) (basic_center ht ha) ho]
  · have hb := ho a
    unfold row at hb
    linarith only [hb]

theorem combined (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hx : 0 ≤ x) (ho : Opt 0.04 (R (p.fit T)) (a+x) (a+e))
    (hm : m ∈ Icc (0:ℝ) 1) (he : 0 < e) (hk : k = (1-m)/e) :
    m * deriv (R (p.fit T)) (a+e) + k * R (p.fit T) (a+e) ≤
       0.08*(x-e*(m+(1-m)/2)) + k * R (p.fit T) a := by
  obtain ⟨_,hv,hd⟩ := displacement ht ha hr hx ho
  have hke : k*e = 1-m := (eq_div_iff he.ne').mp hk
  have hn : 0 ≤ k := hk ▸ div_nonneg (sub_nonneg.mpr hm.2) he.le
  rw [hd]
  linarith only [mul_le_mul_of_nonneg_left hv hn,congrArg (·*x) hke,congrArg (·*e) hke]

theorem comparison_costs (hx : x ∈ Icc (0:ℝ) 1.2) :
    0.22+0.04*x^2 ≤ 0.22+0.04*1.2^2 ∧ 0.22+0.04*1.2^2 < (0.35:ℝ) ∧
    0.22+0.04*1.2^2 < 0.036*(4-x)^2 ∧ 0.22+0.04*1.2^2 < 0.16+0.033*(3.55-x)^2 := by
  rcases hx with ⟨h₁,h₂⟩
  refine ⟨?_,by norm_num,?_,?_⟩ <;> nlinarith [sq_nonneg (x-1.2)]

end Near
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingNearWindow -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def sideValue (T : ℝ → ℝ) (a q x : ℝ) :=
  if x = q then leftSignal T (a+q) else T (a+x)

def rate (q : ℝ) := if q ≤ 3 then (0.18:ℝ) else 0.20

structure Reach (T f : ℝ → ℝ) (a q : ℝ) : Prop where
  lower : 1.2 ≤ q
  upper : q ≤ 5.75
  slab : ∀ x ∈ Icc 0 q,
    let u := sideValue T a q x
    Opt 0.04 f (a+x) u ∧ 0 ≤ u-a ∧ u-a < 0.90 ∧ u-a ≤ 0.20*x ∧
      (x ∈ Icc (1.2:ℝ) 3 → u-a ≤ 0.18*x)
  price : ∀ x ∈ Icc 0 q, ∀ u, Opt 0.04 f (a+x) u →
    f a+0.032*x^2 ≤ row 0.04 f (a+x) u
  regular : ∀ x ∈ Icc 0 q, NearChart f a q x (sideValue T a q x)
  unique : ∀ x ∈ Ico 0 q, ∀ u, Opt 0.04 f (a+x) u → u=T (a+x)

theorem same_small (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (h : NearConclusion (R (p.fit T)) a L)
    (hx : x ∈ Icc 0 L)
    (hu : Opt 0.04 (R (p.fit T)) (a+x) u) (hv : Opt 0.04 (R (p.fit T)) (a+x) v)
    (hs : u-a < 0.90) (hg : v-a < 0.90) : u = v := by
  have aux (w : ℝ) (ho : Opt 0.04 (R (p.fit T)) (a+x) w) :
      0 ≤ w-a ∧ RootAt (R (p.fit T)) a x (w-a) := by
    have ho' : Opt 0.04 (R (p.fit T)) (a+x) (a+(w-a)) := by rwa [add_sub_cancel]
    exact ⟨(displacement ht ha hr hx.1 ho').1,root_opt (actual ht) ho'⟩
  obtain ⟨hu',hu''⟩ := aux _ hu
  obtain ⟨hv',hv''⟩ := aux _ hv
  linarith only [h.2.2.1 x hx _ ⟨hu',hs⟩ _ ⟨hv',hg⟩ hu'' hv'']

theorem keep (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (h : NearConclusion (R (p.fit T)) a L)
    (hq : 1.2 ≤ q) (hL : L ≤ 5.75) (hqL : q ≤ L)
    (hb : ∀ x ∈ Ico 0 q, ∀ u, Opt 0.04 (R (p.fit T)) (a+x) u → u-a < 0.90)
    (hs : leftSignal T (a+q)-a < 0.90) :
    Reach T (R (p.fit T)) a q := by
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hl : Opt 0.04 (R (p.fit T)) (a+q) (leftSignal T (a+q)) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      ((mono_choice (by norm_num : (0:ℝ)<0.04) ho).tendsto_nhdsLT (a+q)) (.of_forall ho)
  have he (x : ℝ) (hx : x ∈ Icc 0 q) :
      Opt 0.04 (R (p.fit T)) (a+x) (sideValue T a q x) ∧ sideValue T a q x-a < 0.90 := by
    unfold sideValue
    split
    · subst x
      exact ⟨hl,hs⟩
    · rename_i hn
      exact ⟨ho _,hb x ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩ _ (ho _)⟩
  have hc (x : ℝ) (hx : x ∈ Icc 0 q) : x ∈ Icc 0 L := ⟨hx.1,hx.2.trans hqL⟩
  refine ⟨hq,hqL.trans hL,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨ht',hv'⟩ := he x hx
    exact ⟨ht',(near_coords ht ha hr ⟨hx.1,(hc x hx).2.trans hL⟩ ht').1,hv',
      h.2.1 x (hc x hx) _ ht' hv'⟩
  · intro x hx u hu
    refine near_price ?_ hx.1 (basic_center ht ha) hu
    intro y hy
    have hy' : y ∈ Icc 0 q := ⟨hy.1,hy.2.trans hx.2⟩
    obtain ⟨ht',hv'⟩ := he y hy'
    exact ⟨_,ht',(h.2.1 y (hc y hy') _ ht' hv').1⟩
  · intro x hx
    obtain ⟨ht',hv'⟩ := he x hx
    obtain ⟨F,hf,hg,hw,hd,hm⟩ := h.2.2.2.1 x (hc x hx) _ ht' hv'
    refine ⟨F,hf,hg,hw,hd,?_⟩
    filter_upwards [hm] with y hy
    exact fun hy' => hy (hc _ hy')
  · intro x hx u hu
    exact same_small ht ha hr h (hc x (Ico_subset_Icc_self hx)) hu (ho _) (hb x hx _ hu)
      (hb x hx _ (ho _))

end Near
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14CP61Drop -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving.Near
open Parameters Local Local.Low Trace Packet
set_option maxHeartbeats 14000000
set_option maxRecDepth 40000
set_option Elab.async false
variable {T f : ℝ → ℝ} {a q x t u : ℝ}

/-- There is no exceptional last point. The chart follows the left signal at the cut. -/
theorem slope_to_trace (h : Reach T f a q) (hx : x ∈ Icc 0 q) :
    leftSignal T (a+q) - sideValue T a q x ≤ 0.57*(q-x) := by
  let F (y : ℝ) := sideValue T a q (y-a)
  let I := Icc a (a+q)
  have mem (y : ℝ) (hy : y ∈ I) : y-a ∈ Icc 0 q := by
    constructor <;> linarith only [hy.1,hy.2]
  have H : ∀ y ∈ I, ∃ d : ℝ, HasDerivWithinAt (fun z => 0.57*z - F z) d I y ∧ 0 ≤ d := by
    intro y hy
    obtain ⟨G,hG,he,_,hd,hs⟩ := h.regular (y-a) (mem y hy)
    rw [add_sub_cancel] at hG he hd hs
    have hg : F =ᶠ[𝓝[I] y] G := by
      filter_upwards [self_mem_nhdsWithin,hs.filter_mono nhdsWithin_le_nhds] with z hz hsz
      have hl := h.slab (z-a) (mem z hz)
      dsimp only at hl
      rw [add_sub_cancel] at hl
      exact (hsz (mem z hz) (F z) hl.1 hl.2.2.1).symm
    have hG' : HasDerivWithinAt G (deriv G y) I y :=
      hG.differentiableAt.hasDerivAt.hasDerivWithinAt
    have hF : HasDerivWithinAt F (deriv G y) I y :=
      hG'.congr_of_eventuallyEq hg he.symm
    exact ⟨_,(((hasDerivAt_id' y).const_mul (0.57:ℝ)).hasDerivWithinAt.sub hF),
      by linarith only [hd]⟩
  choose! d hd hp using H
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a (a+q))
    (fun y hy => (hd y hy).continuousWithinAt) (fun y hy => (hd y (interior_subset hy)).mono interior_subset)
    (fun y hy => hp y (interior_subset hy))
  have h₀ := hm (show a+x ∈ I from ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
    (show a+q ∈ I from ⟨by linarith only [h.lower],le_rfl⟩) (by linarith only [hx.2])
  have h₁ : F (a+q)=leftSignal T (a+q) := by simp [F,sideValue]
  have h₂ : F (a+x)=sideValue T a q x := by simp [F]
  change 0.57*(a+x)-F (a+x) ≤ 0.57*(a+q)-F (a+q) at h₀
  rw [h₁,h₂] at h₀
  linarith only [h₀]

/-- Sharp decrease against staying at the old center given only the slope bound.
Approximate the integral by dyadic lower sums, preserving optimality at each knot. -/
theorem trace_credit (h : Reach T f a q) (hu : Opt 0.04 f (a+q) u)
    (ht : t ∈ Icc 0 q) :
    row 0.04 f (a+q) u + 0.08*t*(leftSignal T (a+q)-a) - 0.0228*t^2 ≤
      f a + 0.04*q^2 := by
  let F (x : ℝ) := sideValue T a q x
  let c (x : ℝ) := 0.08*x*(leftSignal T (a+q)-a) + 0.0228*(q-x)^2
  have estimate (n : ℕ) : ∀ y z : ℝ, 0 ≤ y → y ≤ z → z ≤ q →
      row 0.04 f (a+z) (F z) - 0.04*z^2 + c z ≤
      row 0.04 f (a+y) (F y) - 0.04*y^2 + c y + 0.0228*(1/2)^n*(z-y)^2 := by
    induction n with
    | zero =>
      intro y z hy hyz hz
      have h₁ : row 0.04 f (a+z) (F z) ≤ row 0.04 f (a+z) (F y) :=
        (h.slab z ⟨hy.trans hyz,hz⟩).1 (F y)
      have h₂ : leftSignal T (a+q)-F y ≤ 0.57*(q-y) :=
        slope_to_trace h ⟨hy,hyz.trans hz⟩
      unfold row at h₁ ⊢
      unfold c
      rw [pow_zero]
      linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hyz)]
    | succ n ih =>
      intro y z hy hyz hz
      have hl : y ≤ (y+z)/2 := by linarith only [hyz]
      have hr : (y+z)/2 ≤ z := by linarith only [hyz]
      have h₁ := ih _ _ hy hl (hr.trans hz)
      have h₂ := ih _ _ (hy.trans hl) hr hz
      rw [pow_succ (1/2:ℝ) n]
      linarith only [h₁,h₂]
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (0.0228:ℝ)
  have he' := (he.mul_const ((q-(q-t))^2)).const_add
    (row 0.04 f (a+(q-t)) (F (q-t)) - 0.04*(q-t)^2 + c (q-t))
  have hm := ge_of_tendsto he' (show ∀ᶠ n : ℕ in atTop,
    row 0.04 f (a+q) (F q) - 0.04*q^2 + c q ≤
      row 0.04 f (a+(q-t)) (F (q-t)) - 0.04*(q-t)^2 + c (q-t) +
        0.0228*(1/2)^n*(q-(q-t))^2 from
    .of_forall (fun n => estimate n _ _ (by linarith only [ht.2]) (by linarith only [ht.1]) le_rfl))
  have h₁ := hu (F q)
  have h₂ : row 0.04 f (a+(q-t)) (F (q-t)) ≤ row 0.04 f (a+(q-t)) a :=
    (h.slab (q-t) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩).1 a
  unfold c at hm
  unfold row at hm h₁ h₂ ⊢
  linarith only [hm,h₁,h₂]

theorem trace_square (h : Reach T f a q) (hu : Opt 0.04 f (a+q) u) :
    f u + 0.04*(u-(a+q))^2 + 4/57*(leftSignal T (a+q)-a)^2 ≤
      f a + 0.04*q^2 := by
  have hw := h.slab q ⟨by linarith only [h.lower],le_rfl⟩
  simp only [sideValue,if_true] at hw
  have h₀ : 100*(leftSignal T (a+q)-a)/57 ∈ Icc 0 q := by
    constructor <;> linarith only [hw.2.1,hw.2.2.2.1,h.lower]
  have h₁ := trace_credit h hu h₀
  unfold row at h₁
  linarith only [h₁]
end Wits.Gaussian.V14.Saving.Near
end
end
