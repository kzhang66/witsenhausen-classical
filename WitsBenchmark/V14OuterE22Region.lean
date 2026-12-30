/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterExcessDebit
public import Wits.GaussianRisk

public import WitsBenchmark.V14OuterSegment
public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterPressure
public import WitsBenchmark.V14OuterGapCheck
public import WitsBenchmark.V14OuterGapSwitch
public import Wits.BoxConclusions
public import Wits.Central
public import Wits.Projection
public import WitsBenchmark.V14OuterTangent
public import WitsBenchmark.V14OuterSelected

public import WitsBenchmark.V14OuterE22Restriction

/- Source module: V14OuterE22Stopped -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Remote Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {z x a : ℝ}

def stopped (T : ℝ → ℝ) (z x : ℝ) :=
  if z < x then Trace.leftSignal T z else
  if z < -x then -Trace.leftSignal (flipLaw T) z else T x

def overrun (p : Parameters) (T h : ℝ → ℝ) (z : ℝ) :=
  (Ioc z 49.4).indicator (extra p h (Trace.leftSignal T z))

theorem stop_measurable (ht : Measurable T) (z : ℝ) : Measurable (stopped T z) := by
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const measurable_neg) measurable_const ht

theorem extra_cont (ht : Policy p T h) (a : ℝ) : Continuous (extra p h a) := by
  have he : extra p h a = fun x => row (p.k^2) (R h) x a - Remote.score p T h x := by
    funext x
    rw [extra,minimum_achieved (ht.opt x)]
    rfl
  rw [he]
  apply Continuous.sub _ (Remote.score_cont ht)
  unfold row
  fun_prop

theorem overrun_measurable (ht : Policy p T h) (z : ℝ) :
    Measurable (overrun p T h z) := (extra_cont ht _).measurable.indicator measurableSet_Ioc

theorem overrun_integrable (ht : Policy p T h) (z : ℝ) :
    Integrable (overrun p T h z) p.source := by
  rw [overrun,integrable_indicator_iff measurableSet_Ioc]
  exact (extra_cont ht _).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem overrun_nonneg (ht : Policy p T h) (z x : ℝ) : 0 ≤ overrun p T h z x := by
  apply indicator_nonneg
  intro y _
  rw [extra,minimum_achieved (ht.opt y)]
  exact sub_nonneg.mpr (ht.opt _ _)

theorem reflected_min (ht : Policy p T h) (x : ℝ) :
    minimum (p.k^2) (R (flipLaw h)) (-x) = Remote.score p T h x := by
  rw [minimum_achieved ((reflect_policy ht).opt (-x)),row,reflect_risk ht.adm.recv]
  simp only [flipLaw,neg_neg,Remote.score,row]
  ring

theorem stop_score (ht : Policy p T h) (hz : 0 ≤ z) (hx : x ∈ Icc (-49.4) 49.4) :
    Remote.score p (stopped T z) h x = Remote.score p T h x + overrun p T h z x +
      overrun p (flipLaw T) (flipLaw h) z (-x) := by
  unfold overrun
  by_cases h₁ : z < x
  · rw [indicator_of_mem (show x ∈ Ioc z 49.4 from ⟨h₁,hx.2⟩),
      indicator_of_notMem (show -x ∉ Ioc z 49.4 from fun h => by linarith only [h.1,hz,h₁]),
      extra,minimum_achieved (ht.opt x)]
    unfold Remote.score stopped
    rw [if_pos h₁]
    ring
  rw [indicator_of_notMem (show x ∉ Ioc z 49.4 from fun h => h₁ h.1)]
  by_cases h₂ : z < -x
  · rw [indicator_of_mem (show -x ∈ Ioc z 49.4 from ⟨h₂,by linarith only [hx.1]⟩),
      extra,reflected_min ht,row,reflect_risk ht.adm.recv]
    unfold Remote.score stopped row
    rw [if_neg h₁,if_pos h₂]
    ring
  rw [indicator_of_notMem (show -x ∉ Ioc z 49.4 from fun h => h₂ h.1)]
  unfold Remote.score stopped
  rw [if_neg h₁,if_neg h₂,add_zero,add_zero]
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r a v : ℝ} {T f h : ℝ → ℝ}

theorem lower_price (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (ha : a ∈ Ioo s r) (hc : f a = a) :
    0.03832*(r-a)^2 ≤ minimum (p.k^2) (R h) r := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hh : Continuous h := by rw [ht.fit]; exact post_cont _
  have hr := R_cont hh (show 0 ≤ 2*p.σ by linarith [p.hs]) ht.recv
  let m := minimum (p.k^2) (R h)
  let G := fun x => m x - 0.03832*(x-a)^2
  let F := fun x => 2*p.k^2*(x-f x) - 2*0.03832*(x-a)
  have hg : ContinuousOn G (Icc a r) := by
    have he : ContinuousOn m (Icc s r) := by
      apply ContinuousOn.congr (f:=fun x => row (p.k^2) (R h) x (f x))
      · have hh' := hf.continuous
        unfold row
        fun_prop
      · exact fun x hx => minimum_achieved (ho x hx)
    exact (he.mono (Icc_subset_Icc ha.1.le le_rfl)).sub (by fun_prop)
  have hd (x : ℝ) (hx : x ∈ Ioo a r) : HasDerivAt G (F x) x := by
    let U := fun y => if y ∈ Icc s r then f y else T y
    have hu (y : ℝ) : Opt (p.k^2) (R h) y (U y) := by
      unfold U
      split
      · exact ho y (by assumption)
      · exact ht.opt _
    have hi : x ∈ Ioo s r := ⟨ha.1.trans hx.1,hx.2⟩
    have he : U =ᶠ[𝓝 x] f := by
      filter_upwards [Ioo_mem_nhds hi.1 hi.2] with y hy using if_pos (Ioo_subset_Icc_self hy)
    have hs := minimum_derivative hu (((hf.derivs _ hi).1.continuousAt).congr he.symm)
    rw [he.eq_of_nhds] at hs
    convert hs.sub ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul 0.03832) using 1
    unfold F;ring
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope G F ha.2 hg hd
  have hn : 0 ≤ F z := by
    have hh' := (hf.difference ha.1.le hz.2.le hz.1.le).2
    unfold F
    rw [hc] at hh'
    rw [hk]
    linarith only [hh']
  have hm : m a ≥ 0 := by
    unfold m
    rw [minimum_achieved (ho a ⟨ha.1.le,ha.2.le⟩),row,hc,sub_self]
    simpa using R_nn h a
  have hfg := (eq_div_iff (sub_pos.mpr ha.2).ne').mp he
  unfold G at hfg
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hfg
  change _ ≤ m r
  have hinc : 0 ≤ F z*(r-a) := mul_nonneg hn (sub_nonneg.mpr ha.2.le)
  rw [hfg] at hinc
  exact sub_nonneg.mp (le_trans hm (sub_nonneg.mp hinc))

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapDisplacement -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r v a : ℝ} {T f h : ℝ → ℝ}

theorem displacement (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (ha : a ∈ Ioo s r) (hc : f a = a)
    (hv : Opt (p.k^2) (R h) r v) (hd : 4.2 ≤ v - f r) (hu : R h v < 0.22)
    (hl : 1.9 ≤ v-r) :
    3.25 < v-r ∧ Rows.Thirteen.TailGap p s r (v-f r) := by
  have hj := jump hp ht hs hr hf ho hv hd hu
  refine ⟨price _ _ (minimum (p.k^2) (R h) r) hl hj.1 ?_ ?_,hj⟩
  · have hh := hf.difference ha.1.le le_rfl ha.2.le
    rw [hc] at hh
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [hh.2,ha.2]) (by linarith only [hh.1] :
        v-f r-(v-r) ≤ r-a) 2) (by norm_num)) (lower_price hk ht hf ho ha hc)
  · rw [minimum_achieved (T:=fun _ => v) hv,row,hk];linarith only [hu]

theorem competition (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hu : R h v < 0.22) (r t : ℝ) :
    R h (T (r+t)) < 0.22+0.04*(T (r+t)-v)*(2*(t-(v-r))-(T (r+t)-v)) := by
  have hh := ht.opt (r+t) v
  rw [row,row,hk] at hh
  linarith only [hu,hh]

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapForce -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r u a : ℝ} {T f h : ℝ → ℝ}

theorem force (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (ha : a ∈ Ioo s r) (hc : f a = a)
    (hv : Opt (p.k^2) (R h) r u) (hd : 4.2 ≤ u - f r) (hu : R h u < 0.22) :
    3.25 < u-r ∧ Rows.Thirteen.TailGap p s r (u-f r) := by
  apply displacement hp hk ht hs hr hf ho ha hc hv hd hu
  have hj := (jump hp ht hs hr hf ho hv hd hu).1
  have hh := (hf.difference ha.1.le le_rfl ha.2.le).1
  rw [hc] at hh
  by_contra! hh'
  have h₁ : (u-r)^2 ≤ 2.12^2 := by
    rw [←sq_abs (u-r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [ha.1,hh,hj,hs.1,hr.2],
      by linarith only [hh']⟩) 2
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5.5)
    (by linarith only [hh,hj,hh'] : 5.5 ≤ r-a) 2
  have h₃ := lower_price hk ht hf ho ha hc
  rw [minimum_achieved (T:=fun _ => u) hv,row,hk] at h₃
  linarith only [h₁,h₂,h₃,hu]

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Active -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Remote Parameters Rows Rows.Thirteen
variable {p : Parameters} {T h : ℝ → ℝ} {x a s r A u z d U : ℝ}

structure Active (p : Parameters) (T h : ℝ → ℝ) (a s r A u : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  first : a < s
  second : s ∈ Icc (31.90:ℝ) 32.04
  endcut : r ∈ Ioc (39.93:ℝ) 40.81
  length : s-a ≤ 8.35
  inward : Branch f a s
  outward : Branch g s r
  gap : retainedLower s ≤ intervalMean p g s r - intervalMean p f a s
  offset : intervalMean p g s r-s ≤ 4.15
  near : ∀ y ∈ Ioo a s, |T y-A| ≤ 0.57
  keep : EqOn T f (Ioo a s)
  full : EqOn T g (Ioo s r)
  center : ∃ b ∈ Ioo s r, g b = b
  optimal : Opt (p.k^2) (R h) r u
  jump : 4.2 ≤ u-g r
  risk : R h u < 0.22
  incoming : 3.25 < u-r → ∀ x ∈ Ioc r (r+3.25), T x ≤ u+0.074*(x-r)

namespace Active
variable (b : Active p T h a s r A u)
include b

theorem start (ht : Policy p T h) (hp : p.σ = 5) (hk : p.k^2 = 0.04) :
    Gap.Lift.Initial p T h r u ∧ 3.25 < u-r ∧ 43.18 < u := by
  have ho := (Gap.traces ht (by linarith only [b.second.2,b.endcut.1]) b.outward b.full).2
  obtain ⟨x,hx,hg⟩ := b.center
  have hh := (Gap.force hp hk ht
    ⟨by linarith only [b.second.1],by linarith only [b.second.2]⟩
    ⟨by linarith only [b.endcut.1],by linarith only [b.endcut.2]⟩
    b.outward ho hx hg b.optimal b.jump b.risk).1
  exact ⟨⟨ht,hp,by linarith only [b.endcut.1],b.optimal,b.risk,b.incoming hh⟩,
    hh,by linarith only [hh,b.endcut.1]⟩

theorem diameter : b.g r-b.g s ≤ 0.42 := by
  have hr : s ≤ r := by linarith only [b.second.2,b.endcut.1]
  linarith only [b.second.1,b.endcut.2,(b.outward.difference le_rfl le_rfl hr).2]

theorem selected {P : ℝ → ℝ} (ht : Policy p T h)
    (he : EqOn P T (Ioo a r)) (hb : InBand P r 49.4 u (u+0.52)) (U : ℝ) :
    ∃ q : Ray p P a s r A, q.Last13 U 49.4 := by
  have hr : s < r := by linarith only [b.second.2,b.endcut.1]
  have ha (x : ℝ) (hx : x ∈ Ioo a s) : P x = T x := he ⟨hx.1,hx.2.trans hr⟩
  let q : Ray p P a s r A :=
    ⟨b.f,b.g,r,r,b.first,hr,b.length,⟨hr.le,le_rfl⟩,le_rfl,b.inward,b.outward,b.gap,b.offset,
      fun y hy => by rw [ha _ hy];exact b.near _ hy,
      b.diameter,fun x hx => (ha x hx).trans (b.keep hx),
      fun x hx => by rw [he ⟨b.first.trans hx.1,hx.2⟩,b.full hx,min_eq_left hx.2.le]⟩
  exact ⟨q,Or.inr ⟨rfl,rfl,T,h,u,ht,b.full,b.optimal,b.jump,b.risk,hb⟩⟩

theorem loss (ht : Policy p T h) (hp : p.σ = 5) (hk : p.k^2 = 0.04) (hz : 47 ≤ z)
    (hw : T z-u < 0.5)
    (hs : (z = 47 ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u ∧ d = 11.2)) :
    (∫ x, overrun p T h z x ∂p.source) ≤ charge p z d := by
  have hh := b.start ht hp hk
  rw [overrun,integral_indicator measurableSet_Ioc]
  apply integrated_loss hh.1 hk (by linarith only [b.endcut.2,hz]) hw
  exact hs.imp (fun h => ⟨h.1,hh.2.2.le,h.2⟩) id

end Active
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Select -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Remote Parameters Rows Rows.Thirteen
variable {p : Parameters} {T h : ℝ → ℝ} {x a s r A u z d U : ℝ} {c : Cut → ℝ}

theorem stop_kept (T : ℝ → ℝ) (hx : x ∈ Icc (-z) z) : stopped T z x = T x := by
  rw [stopped,if_neg (not_lt.mpr hx.2),if_neg (not_lt.mpr (by linarith only [hx.1]))]

theorem oriented_stop (T : ℝ → ℝ) (z : ℝ) (alt : Bool) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    orient alt (stopped T z) x =
    if z < x then Trace.leftSignal (orient alt T) z else orient alt T x := by
  cases alt
  · change -stopped T z (-x) = if z < x then Trace.leftSignal (flipLaw T) z else -T (-x)
    rw [stopped,if_neg (not_lt.mpr (by linarith only [hx,hz])),neg_neg]
    split <;> simp
  change stopped T z x = if z < x then Trace.leftSignal T z else T x
  rw [stopped,if_neg (show ¬z < -x by linarith only [hx,hz])]

theorem terminal_kept (T : ℝ → ℝ) (alt : Bool) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    EqOn (orient alt (stopped T z)) (orient alt T) (Ioc r z) := by
  intro x hx
  rw [oriented_stop T z alt (hr.trans hx.1.le) hz,if_neg (not_lt.mpr hx.2)]

theorem stop_core {i : Cell} (hc : Cuts c) (hz : 47 ≤ z)
    (hl : 3 ≤ i.val) (hr : i.val ≤ 9) (h : Core (laws p c i) T A) :
    Core (laws p c i) (stopped T z) A := by
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith [cell_length hc j]
  have h₀ := second_coordinates hc
  have he : stopped T z =ᵐ[laws p c i] T := by
    filter_upwards [cell_ae p (c i.castSucc) (c i.succ)] with y hy
    have h₁ := hm (show (2:Cut) ≤ i.castSucc from show 2 ≤ i.val by omega)
    have h₂ := hm (show i.succ ≤ (11:Cut) from show i.val+1 ≤ 11 by omega)
    exact stop_kept _ ⟨by linarith only [h₁,h₀.1.2,hz,hy.1],
      by linarith only [h₂,h₀.2.2,hz,hy.2]⟩
  obtain ⟨hh,E,hd,hg⟩ := h
  refine ⟨?_,E,hd,?_⟩
  · filter_upwards [he,hh] with y hy hy' using hy.symm ▸ hy'
  filter_upwards [he,hg] with y hy hy' using hy.symm ▸ hy'

theorem select_active (alt : Bool) (b : Active p (orient alt T) h a s r A u)
    (ht : Policy p (orient alt T) h) (hp : p.σ = 5) (hk : p.k^2 = 0.04)
    (hz : 47 ≤ z) (hw : orient alt T z-u < 0.5) (U : ℝ) :
    ∃ q : Ray p (orient alt (stopped T z)) a s r A, q.Last13 U 49.4 := by
  have hi := (b.start ht hp hk).1
  apply b.selected ht
  · intro x hx
    rw [oriented_stop T z alt (by linarith only [b.length,b.second.1,hx.1])
      (by linarith only [hz]),if_neg (by linarith only [b.endcut.2,hx.2,hz])]
  intro x hx
  rw [oriented_stop T z alt (by linarith only [b.endcut.1,hx.1]) (by linarith only [hz])]
  have h₀ := (at_stop hi hk (by linarith only [b.endcut.2,hz]) hw).2.1
  split
  · exact ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩
  rename_i hn
  exact ⟨ordered p.Kpos hx.1 b.optimal (ht.opt x),
    (mono_choice p.Kpos ht.opt (not_lt.mp hn)).trans (by linarith only [hw])⟩
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Receiver -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Remote Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {z x d : ℝ}

theorem finite_J_row {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ}
    (ha : Admissible μ S h) (K : ℝ) :
    J μ K S h = ∫ x, row K (R h) x (S x) ∂μ := by
  unfold J row
  have hi : Integrable (fun x => R h (S x)) μ := ha.est.integral_prod_left
  rw [integral_add (ha.effort.const_mul _) hi,integral_const_mul,integral_prod _ ha.est]
  rfl

theorem stop_receiver (ht : Policy p T h) (hk : p.k^2 = 0.04) (hz : 0 ≤ z)
    (h₁ : (∫ x, overrun p T h z x ∂p.source) ≤ charge p z d)
    (h₂ : (∫ x, overrun p (flipLaw T) (flipLaw h) z x ∂p.source) ≤ charge p z d) :
    Admissible (p.source.restrict (Icc (-49.4) 49.4)) (stopped T z) h ∧
    J (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (stopped T z) h ≤ p.optimum+2*charge p z d := by
  let μ := p.source
  let X := Remote.score p T h
  let A := overrun p T h z
  let B := fun x => overrun p (flipLaw T) (flipLaw h) z (-x)
  have hi : Integrable X μ := (ht.adm.effort.const_mul _).add ht.adm.est.integral_prod_left
  have ha : Integrable A μ := overrun_integrable ht z
  have hb : Integrable B μ := by
    have hh : Integrable (overrun p (flipLaw T) (flipLaw h) z) (μ.map (fun x => -x)) := by
      rw [show μ.map (fun x => -x) = μ from reflect_map _]
      exact overrun_integrable (reflect_policy ht) z
    exact hh.comp_measurable measurable_neg
  have he : Remote.score p (stopped T z) h =ᵐ[μ.restrict (Icc (-49.4) 49.4)] fun x => X x + A x + B x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact stop_score ht hz hx
  have hc : Continuous h := by
    letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
    rw [ht.fit]
    exact post_cont _
  have hh : Admissible (μ.restrict (Icc (-49.4) 49.4)) (stopped T z) h :=
    admissible_of_row p.Kpos (stop_measurable ht.adm.sig z) hc
      (by have := p.hs;positivity) ht.recv (((hi.add ha).add hb).integrableOn.congr he.symm)
  refine ⟨hh,?_⟩
  rw [←hk,finite_J_row hh]
  exact le_trans (integral_congr_ae he).le (le_trans
    (setIntegral_le_integral ((hi.add ha).add hb)
      (.of_forall fun x => add_nonneg (add_nonneg
        (add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn h (T x)))
        (overrun_nonneg ht z x)) (overrun_nonneg (reflect_policy ht) z (-x)))) (by
    have hu : (∫ x, X x ∂μ) = p.optimum := by
      rw [←ht.best,cost,J_row ht.adm]
      rfl
    have hv : (∫ x, B x ∂μ) ≤ charge p z d :=
      (reflect_int _ (overrun_measurable (reflect_policy ht) z)).le.trans h₂
    have hw : (∫ x, A x ∂μ) ≤ charge p z d := h₁
    have hii : Integrable (fun x => X x+A x) μ := hi.add ha
    rw [integral_add hii hb,integral_add hi ha,hu]
    linarith only [hv,hw]))
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Region -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {T h : ℝ → ℝ} {θ I z d : ℝ} {c : Cut → ℝ} {u : Bool → ℝ}

def previous (alt : Bool) (c : Cut → ℝ) := if alt then c 11 else -c 2
def fourth (alt : Bool) (c : Cut → ℝ) := if alt then c 10 else -c 3
def fixedCenter (θ : ℝ) := centers cells (argument θ)
def outgoing (alt : Bool) (θ : ℝ) := if alt then fixedCenter θ 10 else -fixedCenter θ 2
def rowValue (p : Parameters) (θ : ℝ) :=
  fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (anchorSignal θ (refcut θ))
def rowError (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) (z : ℝ) :=
  norm p 49.4 (anchorSignal θ c) (stopped T z)
def gramBound (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) (z : ℝ) :=
  ∃ A, A^2 = (1e-14)^2+2.3*(5e-11)^2*V p θ c ∧
    Gram p 49.4 (anchorSignal θ c) (stopped T z) (rowValue p θ)
      (part p θ c false) (part p θ c true) (V p θ c) A 1.5 1e-14

structure Region (p : Parameters) (T h : ℝ → ℝ) (θ I : ℝ) (c : Cut → ℝ) (u : Bool → ℝ) where
  policy : Remote.Policy p T h
  scale : p.σ = 5
  cost : p.k^2 = 0.04
  phaseBound : |θ-phase| ≤ 0.00026
  moved : Moved c (refcut θ)
  interior : ∀ i : Cell, 3 ≤ i.val → i.val ≤ 9 → Core (laws p c i) T (fixedCenter θ i)
  side : ∀ alt, Active p (orient alt T) (orient alt h) (fourth alt c) (previous alt c)
    (position alt c) (outgoing alt θ) (u alt)
  baseline : p.optimum ≤ I
  phasePrice : I-4.324e-23+1e-7*(θ-phase)^2 ≤ rowValue p θ

namespace Region
variable (b : Region p T h θ I c u)
include b

theorem ray (alt : Bool) : Remote.Policy p (orient alt T) (orient alt h) := by
  cases alt
  · exact Remote.reflect_policy b.policy
  exact b.policy

theorem terminal (alt : Bool) :
    Gap.Lift.Initial p (orient alt T) (orient alt h) (position alt c) (u alt) ∧
      3.25 < u alt-position alt c ∧ 43.18 < u alt :=
  (b.side alt).start (b.ray alt) b.scale b.cost

theorem stops (hz : 47 ≤ z) (hw : ∀ alt, orient alt T z-u alt < 0.5) :
    Eligible p c (fixedCenter θ) (stopped T z) := by
  have hc : Cuts c := (family (small_argument (b.phaseBound.trans (by norm_num)))).cuts c b.moved
  obtain ⟨l,hl⟩ := select_active false (b.side false) (b.ray false) b.scale b.cost hz
    (hw false) (-fixedCenter θ 0)
  obtain ⟨r,hr⟩ := select_active true (b.side true) (b.ray true) b.scale b.cost hz
    (hw true) (fixedCenter θ 12)
  refine ⟨stop_measurable b.policy.adm.sig _,fun i hi hj =>
    stop_core hc hz hi hj (b.interior i hi hj),l,r,?_,?_⟩
  · rw [b.moved.1,neg_neg]
    exact hl
  rw [b.moved.2.1]
  exact hr

theorem acquires (hz : 47 ≤ z) (hw : ∀ alt, orient alt T z-u alt < 0.5)
    (hs : ∀ alt, (z = 47 ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u alt ∧ d = 11.2))
    (hg : gramBound p T θ c z) :
    Costs p 49.4 (anchorSignal θ c) (stopped T z) (rowValue p θ)
      (part p θ c false) (part p θ c true) 1.5 1e-14 1e-14 (2*charge p z d) :=
  ⟨hg,h,stop_receiver b.policy b.cost (by linarith only [hz])
    ((b.side true).loss (b.ray true) b.scale b.cost hz (hw true) (hs true))
    ((b.side false).loss (b.ray false) b.scale b.cost hz (hw false) (hs false))⟩

theorem end_budget (hz : 47 ≤ z) (hw : ∀ alt, orient alt T z-u alt < 0.5)
    (hs : ∀ alt, (z = 47 ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u alt ∧ d = 11.2))
    (hg : gramBound p T θ c z) :
    I-p.optimum+total p θ c (rowError p T θ c z) ≤ 2*charge p z d + 4.394e-23 ∧
    Admissible (p.source.restrict (Icc (-49.4) 49.4)) (stopped T z) h := by
  refine ⟨budget b.scale b.phaseBound b.moved (b.stops hz hw) (b.acquires hz hw hs hg)
    b.phasePrice,?_⟩
  exact (stop_receiver b.policy b.cost (by linarith only [hz])
    ((b.side true).loss (b.ray true) b.scale b.cost hz (hw true) (hs true))
    ((b.side false).loss (b.ray false) b.scale b.cost hz (hw false) (hs false))).1
end Region
end Debit

end Wits.Gaussian.V14.Outer
end
end
