/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracMove
public import WitsBenchmark.PracShort
public import WitsBenchmark.PracEvery
public import Wits.TraceCheck


public import WitsBenchmark.PracSpan
public import WitsBenchmark.PracSwitch



/- Source module: PracStart -/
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

theorem occupied (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hx : |x-a| ≤ 1.5) (ho : Opt 0.04 (R h) x u) : u ∈ basin (R h) a := by
  have hf := forced hc hm hb hg
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx'
  have hh : row 0.04 (R h) x u < 0.25 := by
    refine lt_of_le_of_lt (ho a) ?_
    unfold row
    linarith only [hx',hr]
  have hu : R h u < 0.35 := by
    unfold row at hh
    linarith only [hh,sq_nonneg (u-x)]
  obtain ⟨b,hb',hv⟩ := hf.owner hu
  by_cases he : b=a
  · rwa [he] at hv
  have ht := abs_sub_le b x a
  rw [abs_sub_comm b x] at ht
  have hs := separation hc hm hb hg ha hb' he
  rcases lt_or_ge (R h b) 0.16 with hn|hn
  · have h1 : 3.1 < |x-b| := by linarith only [hs.2.2 hr hn,hx,ht]
    have h2 := pow_le_pow_left₀ (by norm_num) h1.le 2
    rw [sq_abs] at h2
    linarith only [hh,h2,coarse_row hf hb' hv x]
  have h1 : 2.5 < |x-b| := by linarith only [hs.2.1 hr,hx,ht]
  have h2 := pow_le_pow_left₀ (by norm_num) h1.le 2
  rw [sq_abs] at h2
  linarith only [hh,h2,coarse_D hf hb' hv hn x]

theorem ray_min (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hx : x ∈ Icc a (a+4.2)) (ho : Opt 0.04 (R h) x u) :
    a ≤ u ∧ R h u ≤ 0.16+0.04*(u-a)*(8.4-(u-a)) ∧
    deriv (R h) u = 0.08*((x-a)-(u-a)) ∧
    (u-a ≤ 3.2 → u ∈ basin (R h) a ∧ u-a ≤ gamma (x-a) ∧ u-a ≤ 0.72) := by
  have hf := forced hc hm hb hg
  have hl : a ≤ u := by
    rcases hx.1.eq_or_lt with e|h1
    · subst x;exact (own_row hc hm hb hg ha hr ho).ge
    exact ordered (by norm_num) h1 (wins hc hm hb hg ha hr) ho
  have hu := sub_nonneg.mpr hl
  have h1 : R h u ≤ 0.16+0.04*(u-a)*(8.4-(u-a)) := by
    have ht := ho a
    unfold row at ht
    linarith only [ht,hr,mul_le_mul_of_nonneg_left hx.2 hu]
  have h2 : deriv (R h) u = 0.08*((x-a)-(u-a)) := by
    linarith only [Wits.stationary ho (hf.diff u).hasDerivAt]
  refine ⟨hl,h1,h2,fun hs => ?_⟩
  have hh : a+1*(u-a)=u := by ring
  have hv := (short_general hc hm hb hg ha hr (by norm_num : |(1:ℝ)|=1) hu hs
    (by rwa [hh]) (by rw [hh];intro _ _;linarith [hx.2])).1
  have ht := hf.gamma_bound ha hr (by norm_num : |(1:ℝ)|=1)
    (show x-a ∈ Icc (0:ℝ) 4.2 from ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩)
    hu hv (by rw [hh,one_mul,h2])
  exact ⟨hh ▸ hv,ht⟩

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracLimit -/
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

variable {b t : ℝ}

theorem final_inside (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16) :
    ∃ r ∈ Icc (a+1.5) (a+4.2), ∃ u ∈ basin (R h) a, Opt 0.04 (R h) r u ∧
      (∀ x ∈ Ico a r, OneSide (R h) a x) ∧
      (∀ y ∈ Ioc r (a+4.2), ∀ v, Opt 0.04 (R h) y v → 3.2 < v-a) := by
  have hf := forced hc hm hb hg
  let S := sideRows (R h) a (a+4.2) a
  have hs : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (side_closed hf.diff.continuous a (a+4.2) a)
      (show S ⊆ Icc a (a+4.2) from fun _ hh => hh.1)
  have hex (x : ℝ) : ∃ u, Opt 0.04 (R h) x u := by
    obtain ⟨v,hv⟩ := last_exists (by norm_num : (0:ℝ)<0.04) hf.diff.continuous (R_nn h) x
    exact ⟨v,hv.1⟩
  have h0 : a+1.5 ∈ S := by
    obtain ⟨v,hv⟩ := hex (a+1.5)
    have hu := occupied hc hm hb hg ha hr (by rw [add_sub_cancel_left,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1.5)]) hv
    exact ⟨⟨by linarith,by linarith⟩,v,((hf.radius ha hu).trans reach_bounds.2).le,hv⟩
  obtain ⟨r,h1,h2⟩ := hs.exists_isMaxOn ⟨_,h0⟩ continuous_id.continuousOn
  obtain ⟨hx,u,hu,ho⟩ := h1
  have h3 := (abs_le.mp hu).2
  have h4 := ((ray_min hc hm hb hg ha hr hx ho).2.2.2 (by linarith)).1
  refine ⟨r,⟨h2 h0,hx.2⟩,u,h4,ho,?_,?_⟩
  · intro y hy
    apply one_of_all hf (hex _)
    intro v hv
    have hm' := ordered (by norm_num) hy.2 hv ho
    exact ((ray_min hc hm hb hg ha hr ⟨hy.1,hy.2.le.trans hx.2⟩ hv).2.2.2 (by linarith)).1
  intro y hy v hv
  apply lt_of_not_ge
  intro hv'
  have hy' : y ∈ Icc a (a+4.2) := ⟨hx.1.trans hy.1.le,hy.2⟩
  have h5 := ((ray_min hc hm hb hg ha hr hy' hv).2.2.2 hv').1
  exact (not_le.mpr hy.1) (h2 (show y ∈ S from ⟨hy',v,((hf.radius ha h5).trans reach_bounds.2).le,hv⟩))

theorem trace_before (hf : Forced f) (ht : ∀ x, Opt 0.04 f x (T x))
    (hr : a < r) (h1 : Opt 0.04 f r u) (h2 : u ∈ basin f a)
    (ha : Center f a) (hw : Opt 0.04 f a a) :
    Trace.leftSignal T r = u := by
  have hk : (0:ℝ)<0.04 := by norm_num
  have hm := mono_choice hk ht
  have h3 : Opt 0.04 f r (Trace.leftSignal T r) :=
    closed_choice hf.diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hm.tendsto_nhdsLT r) (.of_forall ht)
  have h4 : Trace.leftSignal T r ≤ u := by
    apply csSup_le (nonempty_Iio.image T)
    rintro _ ⟨y,hy,rfl⟩
    exact ordered hk hy (ht _) h1
  have h0 : a ∈ basin f a := mem_connectedComponentIn ha.1
  have hu : Trace.leftSignal T r ∈ basin f a :=
    isPreconnected_connectedComponentIn.ordConnected.out h0 h2 ⟨ordered hk hr hw h3,h4⟩
  exact unique_branch hf hu h2 h3 h1

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracEscape -/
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

open Trace

theorem cube_bounds (hr : f a < 0.16) (hn : 0 ≤ f u)
    (hx : x ∈ Icc (a+1.5) (a+4.2)) (hu : 3.2 < u-a) (ho : Opt 0.04 f x u) :
    (u-x)^2 ≤ (x-a)^2+4 ∧ u-x ∈ Icc (-3:ℝ) 5 ∧ u-a < 9 ∧ f u ∈ Icc (0:ℝ) 0.96 := by
  have h := ho a
  unfold row at h
  have h1 : (u-x)^2 ≤ (x-a)^2+4 := by linarith
  have h2 : (x-a)^2 ≤ 4.2^2 := by
    apply pow_le_pow_left₀ <;> linarith [hx.1,hx.2]
  have h3 : u-x < 4.8 := by nlinarith
  exact ⟨h1,⟨by linarith [hx.2],by linarith⟩,by linarith [hx.2],hn,
    by linarith [sq_nonneg (u-x)]⟩

def Outgoing (f : ℝ → ℝ) (a r u : ℝ) :=
  3.2 < u-a ∧ Opt 0.04 f r u ∧ (u-r)^2 ≤ (r-a)^2+4 ∧
  u-r ∈ Icc (-3:ℝ) 5 ∧ u-a < 9 ∧ f u ∈ Icc (0:ℝ) 0.96

def OutCut (f T : ℝ → ℝ) (a r : ℝ) :=
    r ∈ Icc (a+1.5) (a+4.2) ∧
    (∀ x ∈ Ico a r, OneSide f a x) ∧
    (∀ y ∈ Ioc r (a+4.2), ∀ v, Opt 0.04 f y v → 3.2 < v-a) ∧
    leftSignal T r ∈ basin f a ∧ Opt 0.04 f r (leftSignal T r) ∧
    0 ≤ leftSignal T r-a ∧ leftSignal T r-a ≤ gamma (r-a) ∧ leftSignal T r-a ≤ 0.72 ∧
    (∀ v, Opt 0.04 f r v → v = leftSignal T r ∨ Outgoing f a r v) ∧
    (r < a+4.2 → Outgoing f a r (T r))

theorem ray_cut (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (ht : ∀ x, Opt 0.04 (R h) x (T x)) (hrt : ∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x))) :
    ∃ r, OutCut (R h) T a r := by
  obtain ⟨r,hx,u,hu,ho,hi,he⟩ := final_inside hc hm hb hg ha hr
  have hf := forced hc hm hb hg
  have h0 : r ∈ Icc a (a+4.2) := ⟨by linarith [hx.1],hx.2⟩
  have h1 := trace_before hf ht (by linarith [hx.1]) ho hu ha (wins hc hm hb hg ha hr)
  have h2 := ray_min hc hm hb hg ha hr h0 ho
  have h3 : u-a ≤ 3.2 := by
    linarith only [(hf.radius ha hu).trans reach_bounds.2,le_abs_self (u-a)]
  have h4 := (h2.2.2.2 h3).2
  have hh (v : ℝ) (hv : Opt 0.04 (R h) r v) : v=u ∨ Outgoing (R h) a r v := by
    rcases le_or_gt (v-a) 3.2 with hm'|hm'
    · have hh' := ((ray_min hc hm hb hg ha hr h0 hv).2.2.2 hm').1
      exact Or.inl (unique_branch hf hh' hu hv ho)
    exact Or.inr ⟨hm',hv,cube_bounds hr (R_nn h v) hx hm' hv⟩
  refine ⟨r,?_⟩
  unfold OutCut
  rw [h1]
  refine ⟨hx,hi,he,hu,ho,sub_nonneg.mpr h2.1,h4.1,h4.2,hh,?_⟩
  intro h5
  have ht' : 3.2 ≤ T r-a := by
    apply ge_of_tendsto ((hrt r).sub_const a)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h5)] with y hy hy'
    exact (he y ⟨hy,le_of_lt hy'⟩ _ (ht y)).le
  exact (hh _ (ht r)).resolve_left (by intro h;rw [h] at ht';linarith only [ht',h4.2])

end Wits.Gaussian.Local.Low
end
end
