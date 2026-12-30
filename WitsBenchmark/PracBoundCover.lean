/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracTraceShift_M


public import WitsBenchmark.PracTracePersist

public import WitsBenchmark.PracBoundCalc


public import WitsBenchmark.PracBoundOps
public import WitsBenchmark.PracBend_M





public import WitsBenchmark.PracTraceDual



/- Source module: PracTraceRoots -/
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

def RisingTest (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ x ∈ Icc (0:ℝ) L, ∀ d ∈ Ico (0:ℝ) 0.90, RootAt f a x d →
    0.0316 ≤ deriv (deriv f) (a+d)/2

theorem only_rising (hf : Forced f) (hu : RisingTest f a L) (hx : x ∈ Icc (0:ℝ) L)
    (hd : d ∈ Ico (0:ℝ) 0.90) (he : e ∈ Ico (0:ℝ) 0.90)
    (hr : RootAt f a x d) (hr' : RootAt f a x e) (hh : d < e) : False := by
  let G := fun z => deriv f (a+z)-0.08*(x-z)
  have h1 (z : ℝ) : HasDerivAt G (deriv (deriv f) (a+z)+0.08) z := by
    refine HasDerivAt.congr_deriv (((hf.diff₂ (a+z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_add a)).sub
      (((hasDerivAt_id' z).const_sub x).const_mul 0.08)) ?_
    ring
  have hc : Continuous G := continuous_iff_continuousAt.mpr (fun z => (h1 z).continuousAt)
  apply no_two_rising hc (sub_eq_zero.mpr hr) (sub_eq_zero.mpr hr') _ hh
  intro z hz hh'
  rw [(h1 z).deriv]
  have h2 := hu x hx z ⟨hd.1.trans hz.1,hz.2.trans_lt he.2⟩ (sub_eq_zero.mp hh')
  linarith only [h2]

theorem stationary_unique (hf : Forced f) (hu : RisingTest f a L) (hx : x ∈ Icc (0:ℝ) L)
    (hd : d ∈ Ico (0:ℝ) 0.90) (he : e ∈ Ico (0:ℝ) 0.90)
    (hr : RootAt f a x d) (hr' : RootAt f a x e) : d=e := by
  exact le_antisymm (le_of_not_gt (only_rising hf hu hx he hd hr' hr))
    (le_of_not_gt (only_rising hf hu hx hd he hr hr'))

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracTraceTable -/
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

def TravelSpec (ρ k p₁ j : ℝ) :=
  (ρ=0.24 ∧ k=4.8 ∧ p₁=4.35 ∧ j=3.34) ∨
  (ρ=0.27 ∧ k=3.55 ∧ p₁=3.32 ∧ j=2.96)

def TravelChecks (ρ k p₁ j : ℝ) :=
  (∀ d ∈ Icc (0.06:ℝ) 1.47, ∃ ℓ θ c, 0 ≤ ℓ ∧ θ ≤ 1 ∧
    SquareTest (shiftDen d 1 0 ℓ θ) (shiftNum d 1 0 θ) c ∧
      ∀ e ∈ Icc (0:ℝ) 3.1, min ((k+0.28*e)*d) (p₁+0.65*e) ≤ firstTravel d θ (1.5+e) ℓ ρ c) ∧
  (∀ d ∈ Icc (1.47:ℝ) 5.4, ∃ ℓ θ c, 0 ≤ ℓ ∧ θ ≤ d ∧
    SquareTest (effortDen d ℓ θ) (effortNum d ℓ θ) c ∧
      ∀ e ∈ Icc (0:ℝ) 3.1, (d ≤ 3.4 → p₁+0.65*e ≤ secondTravel d θ (1.5+e) ℓ ρ c) ∧
      (3.4 ≤ d → j+0.8*e ≤ secondTravel d θ (1.5+e) ℓ ρ c))

theorem travel_table (ht : T ∈ p.canonical) (hrow : TravelSpec ρ k p₁ j)
    (hchecks : TravelChecks ρ k p₁ j)
    (ho : Opt 0.04 (R (p.fit T)) r u) (hp : Opt 0.04 (R (p.fit T)) (r+s) (u+d))
    (hr : R (p.fit T) u ≤ ρ) (hd : 1.5 ≤ u-r) :
    let e := min (u-r) 4.6-1.5
    (d ∈ Icc (0.06:ℝ) 1.47 → min ((k+0.28*e)*d) (p₁+0.65*e) ≤ s) ∧
    (d ∈ Icc (1.47:ℝ) 3.4 → p₁+0.65*e ≤ s) ∧
    (3.4 ≤ d → j+0.8*e ≤ s) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let e := min (u-r) 4.6-1.5
  have he : e ∈ Icc (0:ℝ) 3.1 :=
    ⟨sub_nonneg.mpr (le_min hd (by norm_num)),by unfold e;linarith only [min_le_right (u-r) (4.6:ℝ)]⟩
  have hD : 1.5+e ≤ u-r := by unfold e;linarith only [min_le_left (u-r) (4.6:ℝ)]
  have hh (h : d ∈ Icc (1.47:ℝ) 5.4) : (d ≤ 3.4 → p₁+0.65*e ≤ s) ∧ (3.4 ≤ d → j+0.8*e ≤ s) := by
    obtain ⟨ℓ,θ,c,hl,hu,hw,htest⟩ := hchecks.2 d h
    have h0 : 0 < d := lt_of_lt_of_le (by norm_num) h.1
    have hs := second_travel (post_cont _) (post_mono _) (by have := p.hs;positivity)
      (Remote.canonical_policy ht).recv ho hp hr h0 hl hu hD hw
    exact ⟨fun hm => ((htest e he).1 hm).trans hs,fun hm => ((htest e he).2 hm).trans hs⟩
  refine ⟨fun h => ?_,fun h => (hh ⟨h.1,h.2.trans (by norm_num)⟩).1 h.2,fun h => ?_⟩
  · obtain ⟨ℓ,θ,c,hl,hu,hw,htest⟩ := hchecks.1 d h
    exact (htest e he).trans (first_travel (post_cont _) (post_mono _) (by have := p.hs;positivity)
      (Remote.canonical_policy ht).recv ho hp hr hl hu hD hw)
  rcases le_total d 5.4 with hx|hx
  · exact (hh ⟨le_trans (by norm_num) h,hx⟩).2 h
  have hmax : ρ ≤ 0.27 ∧ j ≤ 3.34 := by
    rcases hrow with ⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩ <;> norm_num
  exact le_trans (add_le_add_left hmax.2 _) (far_travel hp (hr.trans hmax.1) hx hD he.1)

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracTraceChart -/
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

open Dual

def NearChart (f : ℝ → ℝ) (a L x u : ℝ) :=
  ∃ F : ℝ → ℝ, AnalyticAt ℝ F (a+x) ∧ F (a+x) = u ∧
    0 < deriv F (a+x) ∧ deriv F (a+x) < 0.57 ∧
    ∀ᶠ y in 𝓝 (a+x), y-a ∈ Icc 0 L → ∀ v, Opt 0.04 f y v → v-a < 0.90 → F y=v

theorem chart_inverse {F : ℝ → ℝ} (ha : AnalyticAt ℝ F u) (hn : 0 < deriv F u)
    (he : F u=x) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G x ∧ G x=u ∧ deriv G x = (deriv F u)⁻¹ ∧
    ∀ᶠ y in 𝓝 x, F (G y)=y := by
  subst x
  have h := (ha.contDiffAt (n := 1)).hasStrictDerivAt_deriv one_ne_zero
  have hd := h.hasStrictFDerivAt_equiv hn.ne'
  let p := hd.toOpenPartialHomeomorph F
  have hx : u ∈ p.source := hd.mem_toOpenPartialHomeomorph_source
  have hy : F u ∈ p.target := p.map_source hx
  have hp : AnalyticAt ℝ p.symm (F u) := p.analyticAt_symm' hx ha hd.hasFDerivAt.fderiv
  have he : p.symm (F u) = u := p.left_inv hx
  have hr : ∀ᶠ y in 𝓝 (F u), F (p.symm y) = y :=
    by filter_upwards [p.open_target.mem_nhds hy] with y hy' using p.right_inv hy'
  have hv : HasDerivAt F (deriv F u) (p.symm (F u)) := by rw [he];exact h.hasDerivAt
  exact ⟨p.symm,hp,he,(hv.of_local_left_inverse hp.continuousAt hn.ne' hr).deriv,hr⟩

theorem root_inverse : RootAt f a x d ↔ inverseState 0.04 f (a+d) = a+x := by
  unfold RootAt inverseState
  norm_num
  constructor <;> intro h <;> linarith only [h]

theorem near_chart_pos (hf : Forced f) (hA : ∀ w, AnalyticAt ℝ f w) (ha : Center f a)
    (hs : RisingTest f a L) (hx : x ∈ Ioc (0:ℝ) L)
    (hu : u-a ∈ Ico (0:ℝ) 0.90) (ho : Opt 0.04 f (a+x) u)
    (hcoord : ∀ y ∈ Icc 0 L, ∀ v, Opt 0.04 f (a+y) v → 0 ≤ v-a) :
    NearChart f a L x u := by
  have hr : RootAt f a x (u-a) := root_opt hf (by rwa [add_sub_cancel])
  have h0 := hs x ⟨hx.1.le,hx.2⟩ _ hu hr
  rw [add_sub_cancel] at h0
  have h1 : 0 < u-a := hu.1.lt_of_ne (by
    intro he
    unfold RootAt at hr
    rw [← he,add_zero,ha.2] at hr
    linarith only [hr,hx.1])
  have hd : HasDerivAt (inverseState 0.04 f) (1+(2*0.04)⁻¹*deriv (deriv f) u) u :=
    (hasDerivAt_id' u).add (((hf.diff₂ u).hasDerivAt).const_mul _)
  have h2 : 1.79 ≤ deriv (inverseState 0.04 f) u := by
    rw [hd.deriv]
    norm_num
    linarith only [h0]
  have h3 : 0 < deriv (inverseState 0.04 f) u := by linarith
  obtain ⟨G,hg,he,hm,hg'⟩ := chart_inverse (analytic_state _ hA _) h3 (inverse_state (by norm_num) hA ho)
  refine ⟨G,hg,he,by rw [hm];positivity,?_,?_⟩
  · rw [hm,inv_eq_one_div,div_lt_iff₀ h3]
    linarith only [h2]
  have hn := hg.continuousAt.sub (continuousAt_const (y:=a))
  have hh : ∀ᶠ y in 𝓝 (a+x), G y-a ∈ Ioo 0 0.90 :=
    hn (isOpen_Ioo.mem_nhds (by simpa [he] using (show u-a ∈ Ioo 0 0.90 from ⟨h1,hu.2⟩)))
  filter_upwards [hg',hh] with y hy hy'
  intro hxy v hv hv'
  have hv0 : Opt 0.04 f (a+(y-a)) v := by rwa [add_sub_cancel]
  have ht : RootAt f a (y-a) (G y-a) := root_inverse.mpr (by rwa [add_sub_cancel,add_sub_cancel])
  have ht' : RootAt f a (y-a) (v-a) := root_opt hf (by rwa [add_sub_cancel a v])
  have h4 := stationary_unique hf hs hxy ⟨hy'.1.le,hy'.2⟩ ⟨hcoord _ hxy v hv0,hv'⟩ ht ht'
  linarith only [h4]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracTraceStartPrice -/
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

theorem start_price (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hx : x ∈ Icc (0:ℝ) 1.21)
    (hu : Opt 0.04 (R (p.fit T)) (a+x) u) :
    R (p.fit T) a + 0.032*x^2 ≤ row 0.04 (R (p.fit T)) (a+x) u := by
  apply near_price _ hx.1 (basic_center ht ha) hu
  intro y hy
  have h1 := start_analytic ht ha hr (x:=y) ⟨hy.1,hy.2.trans hx.2⟩
  obtain ⟨w,hw⟩ := h1.1.1.exists
  exact ⟨w,hw,(h1.2.2.2.2.2 w hw).2⟩

def rowWindow (f : ℝ → ℝ) (a L l r : ℝ) :=
  {x | x ∈ Icc 0 L ∧ ∃ u ∈ Icc (a+l) (a+r), Opt 0.04 f (a+x) u}

theorem window_closed (hf : Continuous f) (a L l r : ℝ) : IsClosed (rowWindow f a L l r) := by
  let S := (Icc (0:ℝ) L) ×ˢ Icc (a+l) (a+r)
  let U := {p : ℝ × ℝ | Opt 0.04 f (a+p.1) p.2}
  have hu : IsClosed U := by
    have he : U = ⋂ w : ℝ, {p : ℝ × ℝ | row 0.04 f (a+p.1) p.2 ≤ row 0.04 f (a+p.1) w} := by
      ext
      simp [U,Opt]
    rw [he]
    apply isClosed_iInter
    intro w
    unfold row
    exact isClosed_le (by fun_prop) (by fun_prop)
  have he : rowWindow f a L l r = Prod.fst '' (S ∩ U) := by
    ext y
    constructor
    · rintro ⟨hy,u,hu,ho⟩
      exact ⟨(y,u),⟨⟨hy,hu⟩,ho⟩,rfl⟩
    rintro ⟨⟨z,u⟩,⟨⟨hz,hu⟩,ho⟩,rfl⟩
    exact ⟨hz,u,hu,ho⟩
  rw [he]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_right hu).image continuous_fst).isClosed

theorem near_coords (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hx : x ∈ Icc (0:ℝ) 5.75)
    (hu : Opt 0.04 (R (p.fit T)) (a+x) u) :
    0 ≤ u-a ∧ u-a ≤ 12 := by
  constructor
  · letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
    rcases hx.1.eq_or_lt with he|he
    · rw [← he,add_zero] at hu
      have hh := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
        (Remote.canonical_policy ht).recv ha hu
      exact sub_nonneg.mpr hh.ge
    exact sub_nonneg.mpr (ordered (by norm_num) (lt_add_of_pos_right _ he) (basic_center ht ha) hu)
  by_contra! h
  have hv := hu a
  unfold row at hv
  have h0 : 6.25 ≤ u-(a+x) := by linarith only [h,hx.2]
  linarith only [hv,hr,R_nn (p.fit T) u,pow_le_pow_left₀ (by norm_num) h0 2,
    pow_le_pow_left₀ hx.1 hx.2 2]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracTraceExit -/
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

def SplitRows (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ x ∈ Icc 0 L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90 ∨ 2.55 < u-a

def FirstDeparture (f : ℝ → ℝ) (a L q : ℝ) :=
  q ∈ Ioc 1.21 L ∧
  (∃ u w, Opt 0.04 f (a+q) u ∧ Opt 0.04 f (a+q) w ∧ u-a < 0.90 ∧ 2.55 < w-a) ∧
  (∀ y ∈ Ico 0 q, ∀ v, Opt 0.04 f (a+y) v → v-a < 0.90) ∧
  (∀ y ∈ Ioc q L, ∀ v, Opt 0.04 f (a+y) v → 2.55 < v-a)

theorem cut_unique {q' : ℝ} (hq : FirstDeparture f a L q) (hq' : FirstDeparture f a L q') : q = q' := by
  obtain ⟨u,w,hu,hw,h1,h2⟩ := hq.2.1
  obtain ⟨v,z,hv,hz,h3,h4⟩ := hq'.2.1
  rcases lt_trichotomy q q' with he|he|he
  · linarith only [ordered (by norm_num : (0:ℝ)<0.04) (add_lt_add_right he a) hw hv,h2,h3]
  · exact he
  linarith only [ordered (by norm_num : (0:ℝ)<0.04) (add_lt_add_right he a) hz hu,h4,h1]

theorem first_exit (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hl : 1.21 ≤ L) (hh : L ≤ 5.75)
    (hs : SplitRows (R (p.fit T)) a L) :
    let f := R (p.fit T)
    (∀ x ∈ Icc (0:ℝ) L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90) ∨ ∃! q, FirstDeparture f a L q := by
  let f := R (p.fit T)
  have hf := actual ht
  have h1 : (0:ℝ) ≤ L := by linarith
  have cover : Icc 0 L ⊆ rowWindow f a L 0 0.90 ∪ rowWindow f a L 2.55 12 := by
    intro x hx
    obtain ⟨u,hu,_⟩ := last_exists (by norm_num : (0:ℝ)<0.04) hf.diff.continuous (R_nn _) (a+x)
    obtain ⟨hu1,hu2⟩ := near_coords ht ha hr (x:=x) ⟨hx.1,hx.2.trans hh⟩ hu
    rcases hs x hx u hu with h|h
    · exact Or.inl ⟨hx,u,⟨by linarith,by linarith⟩,hu⟩
    exact Or.inr ⟨hx,u,⟨by linarith,by linarith⟩,hu⟩
  by_cases h : ∀ x ∈ Icc (0:ℝ) L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90
  · exact Or.inl h
  push_neg at h
  obtain ⟨x,hx,w,hw,hf'⟩ := h
  have hfar := (hs x hx w hw).resolve_left (not_lt.mpr hf')
  have hw' := (near_coords ht ha hr (x:=x) ⟨hx.1,hx.2.trans hh⟩ hw).2
  have h0 : 0 ∈ rowWindow f a L 0 0.90 :=
    ⟨left_mem_Icc.mpr h1,a,⟨by linarith,by linarith⟩,by rw [add_zero];exact basic_center ht ha⟩
  have h2 : x ∈ rowWindow f a L 2.55 12 :=
    ⟨hx,w,⟨by linarith,by linarith⟩,hw⟩
  obtain ⟨q,hq,⟨_,u,hu,hu'⟩,_,v,hv,hv'⟩ := isPreconnected_closed_iff.mp
    isPreconnected_Icc _ _ (window_closed hf.diff.continuous a L 0 0.90)
    (window_closed hf.diff.continuous a L 2.55 12) cover
    ⟨0,left_mem_Icc.mpr h1,h0⟩ ⟨x,hx,h2⟩
  have hu0 := (hs q hq u hu').resolve_right (by linarith only [hu.2])
  have hv0 := (hs q hq v hv').resolve_left (by linarith only [hv.1])
  have hq1 : 1.21 < q := by
    by_contra! hsmall
    have hsmall' := (start_analytic ht ha hr (x:=q) ⟨hq.1,hsmall⟩).2.2.2.2.2 v hv'
    linarith only [hsmall,hsmall'.2,hv0]
  have hcut : FirstDeparture f a L q := by
    refine ⟨⟨hq1,hq.2⟩,⟨u,v,hu',hv',hu0,hv0⟩,?_,?_⟩
    · intro y hy z hz
      linarith only [ordered (by norm_num : (0:ℝ)<0.04) (add_lt_add_right hy.2 a) hz hu',hu0]
    intro y hy z hz
    linarith only [ordered (by norm_num : (0:ℝ)<0.04) (add_lt_add_right hy.1 a) hv' hz,hv0]
  exact Or.inr ⟨q,hcut,fun _ hx => cut_unique hx hcut⟩

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracTraceRect -/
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

def LocalBox (ρ L : ℝ) := (ρ=0.22 ∧ L=4.55) ∨ (ρ=0.20 ∧ L=4.95) ∨ (ρ=0.16 ∧ L=5.45)

structure LocalChecks (ρ L : ℝ) : Prop where
  bend : ∀ d ∈ Ico (0:ℝ) 0.90, ∃ ℓ t c, 0 ≤ ℓ ∧ 0 ≤ t ∧
    SquareTest (curveDen d ℓ t) (curveNum d ℓ t) c ∧ 0.0316 ≤ curvedFloor ρ L d ℓ t c
  middle : ∀ d ∈ Icc (0.15:ℝ) 2.55, ∃ μ ℓ θ c, offsetTest d μ ℓ θ c ∧
    (d < 0.90 → max (5*d) (min 3 (d/0.18)) < shiftedFloor ρ d μ ℓ c) ∧
    (0.90 ≤ d → L < shiftedFloor ρ d μ ℓ c)

def TightMoves (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ x ∈ Icc 0 L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90 →
    u-a ≤ 0.20*x ∧ (x ∈ Icc (1.2:ℝ) 3 → u-a ≤ 0.18*x)

theorem box_numbers (hb : LocalBox ρ L) : ρ ≤ 0.22 ∧ 1.21 ≤ L ∧ L ≤ 5.75 := by
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem local_rising (ht : T ∈ p.canonical) (hr : R (p.fit T) a ≤ ρ)
    (h : LocalChecks ρ L) : RisingTest (R (p.fit T)) a L := by
  intro x hx d hd hs
  obtain ⟨ℓ,t,c,hl,hu,h1,h2⟩ := h.bend d hd
  exact h2.trans (eq_S4_18 ht hr hl (.inr ⟨hu,hx.2,hs⟩) h1)

theorem local_split (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ ρ) (h : LocalChecks ρ L) : SplitRows (R (p.fit T)) a L := by
  intro x hx u ho
  by_contra! hn
  obtain ⟨μ,ℓ,θ,c,hs,_,h1⟩ := h.middle (u-a) ⟨by linarith only [hn.1],hn.2⟩
  exact (not_lt_of_ge hx.2) ((h1 hn.1).trans_le
    (eq_S4_17 ht ha hr (by linarith only [hn.1] : 0 < u-a) (by rwa [add_sub_cancel]) hs))

theorem local_move (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ ρ) (hb : LocalBox ρ L) (h : LocalChecks ρ L) :
    TightMoves (R (p.fit T)) a L := by
  intro x hx u ho hd
  obtain ⟨hr',_,hL⟩ := box_numbers hb
  have h0 := (near_coords ht ha (hr.trans hr') (x:=x) ⟨hx.1,hx.2.trans hL⟩ ho).1
  have ho' : Opt 0.04 (R (p.fit T)) (a+x) (a+(u-a)) := by rwa [add_sub_cancel]
  rcases le_total (u-a) 0.15 with h1|h1
  · refine ⟨?_,fun hs => by linarith only [hs.1,h1]⟩
    rcases le_total x 1.21 with hx'|hx'
    · exact start_displacement (actual ht) ha (hr.trans hr') ho' h0
        (by linarith only [h1,reach_bounds.1]) hx'
    linarith only [h1,hx']
  obtain ⟨μ,ℓ,θ,c,hs,h2,_⟩ := h.middle (u-a) ⟨h1,by linarith only [hd]⟩
  have h3 := max_lt_iff.mp ((h2 hd).trans_le (eq_S4_17 ht ha hr (by linarith) ho' hs))
  refine ⟨by linarith only [h3.1],fun h4 => ?_⟩
  have h5 := (min_lt_iff.mp h3.2).resolve_left (not_lt.mpr h4.2)
  rw [div_lt_iff₀ (by norm_num)] at h5
  linarith only [h5]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracTraceBox -/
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

def NearConclusion (f : ℝ → ℝ) (a L : ℝ) :=
  SplitRows f a L ∧ TightMoves f a L ∧
  (∀ x ∈ Icc (0:ℝ) L, ∀ d ∈ Ico (0:ℝ) 0.90, ∀ e ∈ Ico (0:ℝ) 0.90,
    RootAt f a x d → RootAt f a x e → d=e) ∧
  (∀ x ∈ Icc (0:ℝ) L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90 → NearChart f a L x u) ∧
  ((∀ x ∈ Icc (0:ℝ) L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90) ∨ ∃! q, FirstDeparture f a L q)

theorem near_full (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hl : 1.21 ≤ L) (hh : L ≤ 5.75)
    (hs : SplitRows (R (p.fit T)) a L) (hm : TightMoves (R (p.fit T)) a L)
    (hu : RisingTest (R (p.fit T)) a L) : NearConclusion (R (p.fit T)) a L := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := actual ht
  have hcoord (y : ℝ) (hy : y ∈ Icc 0 L) (w : ℝ) (hw : Opt 0.04 (R (p.fit T)) (a+y) w) :=
    (near_coords ht ha hr (x:=y) ⟨hy.1,hy.2.trans hh⟩ hw).1
  refine ⟨hs,hm,fun _ hx _ hd _ he => stationary_unique hf hu hx hd he,?_,
    first_exit ht ha hr hl hh hs⟩
  intro x hx u ho hd
  rcases hx.1.eq_or_lt with h|h
  · subst x
    have h1 := start_analytic ht ha hr (x:=0) ⟨le_rfl,by norm_num⟩
    refine ⟨inverseBranch (R (p.fit T)) a,h1.2.2.1,h1.1.1.unique h1.2.1 ho,
      h1.2.2.2.1,h1.2.2.2.2.1.trans (by norm_num),?_⟩
    have h2 : ∀ᶠ y in 𝓝 (a+0), y-a < 1.21 :=
      (show ContinuousAt (fun y : ℝ => y-a) (a+0) by fun_prop).eventually
        (gt_mem_nhds (by norm_num))
    filter_upwards [h2] with y hy
    intro hxy v hv _
    have ht' := start_analytic ht ha hr (x:=y-a) ⟨hxy.1,hy.le⟩
    rw [add_sub_cancel] at ht'
    exact ht'.1.1.unique ht'.2.1 hv
  exact near_chart_pos hf (risk_analytic (post_cont _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv) ha hu ⟨h,hx.2⟩ ⟨hcoord _ hx u ho,hd⟩ ho hcoord

theorem lemma_S4_6_boxes (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ ρ) (hb : LocalBox ρ L) (h : LocalChecks ρ L) :
    NearConclusion (R (p.fit T)) a L :=
  near_full ht ha (hr.trans (box_numbers hb).1) (box_numbers hb).2.1 (box_numbers hb).2.2
    (local_split ht ha hr h) (local_move ht ha hr hb h) (local_rising ht hr h)

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracBoundFast -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

def raw (D : P) (s : Nat) : B → Nat → P → P → P
  | [],_,_,_ => []
  | p::ps,n,u,v =>
    plus (scale (Int.ofNat (s^ps.length)) (times p u))
      (raw D s ps (n+1) v (plus (times D v) (scale (Int.ofNat ((n+1)*s*s)) u)))

def fastMoment (x : Q) (a : P) (s : Nat) : Q :=
  ⟨[raw a (s+1) x.num 0 [1] a],den x*(s+1)^(x.num.length-1)-1⟩

def fastTotal (v : Data) (rev : Bool) (c a b g h demand : Q) :=
  let p := marker v
  let w := offset v rev
  let m := fastMoment (coeff0 p c a b) [] 0
  let n := fastMoment (coeff1 p c a b g h) w (S-1)
  let r := fastMoment (coeff2 p g h) (scale 2 w) (S-1)
  (m+n+demand)*unitGap v - r*wide v.expMid

def fastCurve (v : Data) (rho src : Nat) :=
  let d := arg v
  let t := val v.tilt
  let l := val v.ell
  let c := val v.base
  let A := divideQ (sqr varZ-unity) 1 + t*varZ
  let b := varZ+t
  fastTotal v true c A b l (-(l*d)) (c*(unity+l*(sqr d-val rho)-val 80000*t*(val src-d)-val 31600))

def fastShift (v : Data) (rho : Nat) (goal : Q) :=
  let d := arg v
  let t := val v.tilt
  let l := val v.ell
  let m := val v.mix
  let c := val v.base
  let k := unity-m
  let r := d*m*(varZ-d)
  let A := d*(l-t*varZ)
  let b := -(t*d)
  let H := sqr d*(val 1040000*d*(unity+m)-l*val rho-val 80000*goal)-d*k*val rho
  fastTotal v false (d*c) A b (k+r) (d*(unity+r)) (c*H)

end Wits.Gaussian.Local.Low.Probe
end

/- Source module: PracBoundGuard -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

def line (v : Data) (mode src : Nat) : Q :=
  match mode with
  | 1 => divideQ (constQ 50*arg v) 8
  | 2 => constQ 3
  | 3 => constQ 5*arg v
  | _ => val src

def trial (v : Data) (mode rho src : Nat) : Bool :=
  if mode = 0 then pos (fastCurve v rho src)
  else pos (fastShift v rho (line v mode src))

def trials (v : Data) (mode : Nat) : Bool :=
  trial v mode 220000 4550000 && trial v mode 200000 4950000 && trial v mode 160000 5450000

def powerTest (a b u : Nat) : Bool :=
  let j := 96*b^4+96*a*b^3+48*a^2*b^2+16*a^3*b+5*a^4
  decide (0 < b ∧ a ≤ b ∧ 10^9*j^64 ≤ u*(96*b^4)^64)

def cguard (v : Data) (d : Q) :=
  let h := val 700000*val v.ell
  pos (h*(val 1350000-divideQ (sqr d) 1)-val 500000-
    divideQ (sqr (val v.tilt-h*d)) 1-val v.base)

def sguard (v : Data) :=
  let r := val v.ell-val v.tilt*val v.right-val v.base
  pos r && pos (val v.left*r-val 370000*(val v.mix*wide v.expTop-val v.tilt))

def dataOk (v : Data) (mode : Nat) :=
  decide (v.left < v.right ∧ 0 < v.ell ∧ 0 < v.base ∧
    4*v.right^2 < 4000000000000+(v.left+v.right)^2) &&
  powerTest ((v.left+v.right)^2) (64*4000000000000) v.expMid &&
  (if mode = 0 then cguard v (val v.left) && cguard v (val v.right)
    else decide (0 < v.left ∧ v.mix ≤ 1000000 ∧ v.tilt ≤ 1000000) &&
      powerTest (v.right^2) (128*1000000000000) v.expTop && sguard v)

def certified (v : Data) (mode : Nat) := dataOk v mode && trials v mode

end Wits.Gaussian.Local.Low.Probe
end

/- Source module: PracBoundExp -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem power_upper (a b u : ℕ) (h : powerTest a b u = true) :
    exp (64*((a:ℝ)/b)) ≤ (u:ℝ)/10^9 := by
  unfold powerTest at h
  dsimp only at h
  obtain ⟨hb,ha,hu⟩ := of_decide_eq_true h
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hq : (a:ℝ)/b ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast ha)
  have he : exp (64*((a:ℝ)/b)) = (exp ((a:ℝ)/b))^64 := by
    exact_mod_cast Real.exp_nat_mul ((a:ℝ)/b) 64
  rw [he]
  apply (pow_le_pow_left₀ (Real.exp_pos _).le (expo_le (by positivity) hq) 64).trans
  have hid : expo ((a:ℝ)/b) =
      (96*b^4+96*(a:ℝ)*b^3+48*(a:ℝ)^2*b^2+16*(a:ℝ)^3*b+5*(a:ℝ)^4)/(96*b^4) := by
    unfold expo
    field_simp
    ring
  rw [hid,div_pow,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (10^9:ℝ)]
  exact_mod_cast hu

theorem middle_upper (v : Data)
    (h : powerTest ((v.left+v.right)^2) (64*4000000000000) v.expMid = true) :
    exp (center v ^ 2) ≤ (v.expMid:ℝ)/10^9 := by
  have he := power_upper _ _ _ h
  push_cast at he
  rw [show center v ^ 2 = 64*(((v.left:ℝ)+v.right)^2/256000000000000) by
    unfold center;ring]
  exact he

def lo (v : Data) := (v.left:ℝ)/1000000
def hi (v : Data) := (v.right:ℝ)/1000000

theorem top_upper (v : Data)
    (h : powerTest (v.right^2) (128*1000000000000) v.expTop = true) :
    exp (hi v ^ 2/2) ≤ (v.expTop:ℝ)/10^9 := by
  have he := power_upper _ _ _ h
  push_cast at he
  rw [show hi v ^ 2/2 = 64*((v.right:ℝ)^2/128000000000000) by
    unfold hi;ring]
  exact he

theorem exp_gap (v : Data) (h : exp (center v^2) ≤ (v.expMid:ℝ)/10^9) (y : ℝ) :
    exp (y^2)*(1+center v^2-y^2) ≤ (v.expMid:ℝ)/10^9 := by
  rw [show 1+center v^2-y^2 = center v^2-y^2+1 by ring]
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
  rwa [← Real.exp_add,add_sub_cancel]

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundWindow -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

def num (n : ℕ) := (n:ℝ)/1000000
def param (v : Data) := num v.ell
def mass (v : Data) := num v.mix
def slope (v : Data) := num v.tilt
def minA (v : Data) := num v.base

structure Window (v : Data) (x : ℝ) : Prop where
  small : |x| ≤ 1
  gap : 0 < 1+center v^2-disp v x^2
  exp : Real.exp (center v^2) ≤ (v.expMid:ℝ)/10^9
  pos : 0 < minA v
  param_pos : 0 < param v

theorem data_window {v : Data} (hf : dataOk v n = true) (hd : d ∈ Icc (lo v) (hi v)) :
    ∃ x, Window v x ∧ disp v x = d := by
  simp only [dataOk,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨hl,hp,hb,hu⟩,he⟩,_⟩ := hf
  have hl' : (v.left:ℝ) < v.right := by exact_mod_cast hl
  have hu' : (4:ℝ)*v.right^2 < 4000000000000+((v.left:ℝ)+v.right)^2 := by exact_mod_cast hu
  have h0 : 0 < (v.right:ℝ)-v.left := sub_pos.mpr hl'
  let x := (2000000*d-v.left-v.right)/((v.right:ℝ)-v.left)
  have hx : |x| ≤ 1 := by
    rw [abs_le]
    unfold x
    constructor
    · rw [le_div_iff₀ h0]
      unfold lo hi at hd
      linarith only [hd.1]
    rw [div_le_iff₀ h0]
    unfold lo hi at hd
    linarith only [hd.2]
  have h1 : disp v x = d := by
    simp only [disp,delta,pe,Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_add,
      Nat.cast_sub hl.le,mul_zero,add_zero]
    unfold x
    field_simp; (push_cast; ring)
  refine ⟨x,⟨hx,?_,middle_upper _ he,?_,?_⟩,h1⟩
  · rw [h1]
    have h2 : 0 ≤ lo v := by unfold lo; positivity
    have h3 := pow_le_pow_left₀ (h2.trans hd.1) hd.2 2
    unfold hi at h3
    unfold center
    linarith only [hu',h3]
  · unfold minA num
    positivity
  unfold param num
  positivity

theorem cguard_bound {v : Data} (h : cguard v (val n) = true) :
    minA v ≤ baseCap (param v) (slope v) (num n) := by
  dsimp only [cguard] at h
  have h1 := pos_eval h (x:=0) (by norm_num) 0
  simp only [q_sub,q_mul,q_val,ev_div,q_sqr] at h1
  unfold baseCap minA param slope num
  norm_num at h1 ⊢
  linarith only [h1]

theorem curve_bound {v : Data} (hf : dataOk v 0 = true) (hd : d ∈ Icc (lo v) (hi v))
    (hp : 0 < param v) (z : ℝ) : minA v ≤ curveDen d (param v) (slope v) z := by
  simp only [dataOk,ite_true,Bool.and_eq_true] at hf
  exact bend_floor hp hd.1 hd.2 (cguard_bound hf.2.1) (cguard_bound hf.2.2) z

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundReal_M -/
@[expose] public section

/-! ### PracBoundReal -/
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

theorem exp_product_min (x : ℝ) : -0.37 ≤ x*exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x-1)) (Real.exp_pos x).le
  rw [← Real.exp_add,show -x-1+x = -1 by ring,Real.exp_neg] at h
  have h1 : (exp 1)⁻¹ ≤ 0.37 := by
    rw [inv_eq_one_div,div_le_iff₀ (Real.exp_pos 1)]
    linarith only [Real.exp_one_gt_d9]
  linarith only [h,h1]

theorem offset_safe (hd : 0 < d) (hm : μ ∈ Icc (0:ℝ) 1) (ht : θ ∈ Icc (0:ℝ) 1)
    (he : exp (d^2/2) ≤ H) (h1 : 0 ≤ ℓ-θ*d-c)
    (h2 : 0.37*(μ*H-θ) ≤ d*(ℓ-θ*d-c)) (z : ℝ) :
    c ≤ shiftDen d μ ((1-μ)/d) ℓ θ z := by
  let y := z-d
  let A := exp (d^2/2)
  have hf : 1 ≤ A := Real.one_le_exp (by positivity)
  have hk : d*((1-μ)/d) = 1-μ := by field_simp
  have hw : likelihood d z = A*exp (d*y) := by
    unfold likelihood A y
    rw [← Real.exp_add]
    ring_nf
  have hs : shiftDen d μ ((1-μ)/d) ℓ θ z =
      (ℓ-θ*d)+((1-μ)/d)*likelihood d z+y*(μ*likelihood d z-θ) := by
    unfold shiftDen y
    ring
  rw [hs]
  have h3 : 0 ≤ (1-μ)/d := div_nonneg (sub_nonneg.mpr hm.2) hd.le
  have h4 : 0 ≤ μ := hm.1
  generalize hk' : (1-μ)/d = k at hk h3 ⊢
  rcases le_total 0 y with hy|hy
  · have h5 : 1+d*y ≤ likelihood d z := by
      rw [hw]
      rw [add_comm 1]
      exact (Real.add_one_le_exp (d*y)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hf)
    have h6 : 0 ≤ k + μ*y := add_nonneg h3 (mul_nonneg h4 hy)
    linarith only [h1,h3,mul_le_mul_of_nonneg_left ht.2 hy,
      mul_le_mul_of_nonneg_left h5 h6,congrArg (fun w => w*y) hk,
      mul_nonneg (mul_nonneg h4 hd.le) (sq_nonneg y)]
  have h5 : exp (d*y) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le hy)
  have h6 : 0 ≤ k*likelihood d z :=
    mul_nonneg h3 (by unfold likelihood;positivity)
  have h7 : y*(μ*A-θ)*exp (d*y) ≤ y*(μ*likelihood d z-θ) := by
    rw [hw]
    linarith only [mul_le_mul_of_nonpos_left h5 (mul_nonpos_of_nonpos_of_nonneg hy ht.1)]
  rcases le_total (μ*A) θ with ht'|ht'
  · have h8 := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hy (sub_nonpos.mpr ht')) (Real.exp_pos (d*y)).le
    linarith only [h1,h6,h7,h8]
  have h8 := mul_le_mul_of_nonneg_left (exp_product_min (d*y)) (sub_nonneg.mpr ht')
  apply le_of_mul_le_mul_left _ hd
  change A ≤ H at he
  have h9 : -0.37*(μ*H-θ) ≤ d*(y*(μ*likelihood d z-θ)) := by
    calc
      _ ≤ (μ*A-θ)*(-0.37) := by linarith only [mul_le_mul_of_nonneg_left he h4]
      _ ≤ _ := h8
      _ = d*(y*(μ*A-θ)*exp (d*y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 hd.le
  rw [neg_mul] at h9
  have he10 := (neg_le_neg h2).trans h9
  calc
    d*c = d*(ℓ-θ*d) + -(d*(ℓ-θ*d-c)) := by ring
    _ ≤ d*((ℓ-θ*d)+k*likelihood d z) + d*(y*(μ*likelihood d z-θ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h6) hd.le) he10
    _ = _ := by rw [mul_add d (ℓ-θ*d+k*likelihood d z)]

end Wits.Gaussian.Local.Low
end
end

/-! ### PracTraceWitness -/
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

open Trace
theorem departure_signals (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hcut : FirstDeparture (R (p.fit T)) a L q) :
    let r := a+q
    Opt 0.04 (R (p.fit T)) r (leftSignal T r) ∧ Opt 0.04 (R (p.fit T)) r (T r) ∧
    leftSignal T r-a < 0.90 ∧ 2.55 < T r-a ∧ 1.65 < T r-leftSignal T r := by
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hm := mono_choice (by norm_num : (0:ℝ) < 0.04) ho
  obtain ⟨u,w,hu,hw,h1,h2⟩ := hcut.2.1
  have hl : Opt 0.04 (R (p.fit T)) (a+q) (leftSignal T (a+q)) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hm.tendsto_nhdsLT (a+q)) (.of_forall ho)
  have h3 : leftSignal T (a+q) ≤ u := by
    apply csSup_le (nonempty_Iio.image T)
    rintro _ ⟨y,hy,rfl⟩
    exact ordered (by norm_num) hy (ho _) hu
  have h4 : w ≤ T (a+q) := by
    apply ge_of_tendsto (ht.2.2 (a+q))
    filter_upwards [self_mem_nhdsWithin] with y hy using ordered (by norm_num) hy hw (ho _)
  refine ⟨hl,ho _,?_,?_,?_⟩ <;> linarith only [h1,h2,h3,h4]

theorem departure_bill (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hnear : NearConclusion (R (p.fit T)) a L)
    (hcut : FirstDeparture (R (p.fit T)) a L q) :
    ∀ y ∈ Icc 0 q, ∀ v, Opt 0.04 (R (p.fit T)) (a+y) v →
      R (p.fit T) a+0.032*y^2 ≤ row 0.04 (R (p.fit T)) (a+y) v := by
  intro y hy v hv
  apply near_price _ hy.1 (basic_center ht ha) hv
  intro x hx
  have hh : x ∈ Icc 0 L := ⟨hx.1,hx.2.trans (hy.2.trans hcut.1.2)⟩
  have h0 : ∃ u, Opt 0.04 (R (p.fit T)) (a+x) u ∧ u-a < 0.90 := by
    rcases (hx.2.trans hy.2).eq_or_lt with he|he
    · subst x
      obtain ⟨u,_,hu,_,h1,_⟩ := hcut.2.1
      exact ⟨u,hu,h1⟩
    obtain ⟨u,hu,_⟩ := last_exists (by norm_num : (0:ℝ)<0.04)
      (actual ht).diff.continuous (R_nn _) (a+x)
    exact ⟨u,hu,hcut.2.2.1 x ⟨hx.1,he⟩ u hu⟩
  obtain ⟨u,hu,h1⟩ := h0
  exact ⟨u,hu,(hnear.2.1 x hh u hu h1).1⟩

end Wits.Gaussian.Local.Low
end
end
end

/- Source module: PracBoundRaw -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem raw_mean (D : P) (s : ℕ) (hs : 0 < (s:ℝ)) (f : B) (n : ℕ) (u v : P)
    (hu : pe x u = (s:ℝ)^n * mixN (pe x D/s) n 0)
    (hv : pe x v = (s:ℝ)^(n+1) * mixN (pe x D/s) (n+1) 0) :
    Avg (fun z => (pe x D/s+z)^n*be x (pe x D/s+z) f)
      (pe x (raw D s f n u v) / (s:ℝ)^(n+f.length-1)) := by
  induction f generalizing n u v with
  | nil => simpa [be,pe,raw] using avg_const 0
  | cons p f ih =>
    have hw : pe x (plus (times D v) (scale (Int.ofNat ((n+1)*s*s)) u)) =
        (s:ℝ)^(n+2) * mixN (pe x D/s) (n+2) 0 := by
      rw [pe_plus,pe_times,pe_scale,hu,hv,mix_next]
      rw [pow_succ,pow_succ _ (n+1),pow_succ]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      field_simp
    apply (((mix_mean (pe x D/s) n 0).scale (pe x p)).plus (ih (n+1) v _ hv hw)).congr
    · intro z
      rw [pow_zero,one_mul,be,pow_succ]
      ring
    rw [raw,pe_plus,pe_scale,pe_times,hu]
    simp only [List.length_cons,show n+1+f.length-1=n+f.length by omega,
      show n+(f.length+1)-1=n+f.length by omega,Int.ofNat_eq_natCast,
      Int.cast_natCast,Nat.cast_pow,pow_add]
    try push_cast
    field_simp

theorem fast_mean (F : Q) (p : P) (s : ℕ) (x z₀ : ℝ) :
    Avg (fun z => ev x (pe x p/(s+1:ℝ)+z) F) (ev x z₀ (fastMoment F p s)) := by
  have h := raw_mean (x:=x) p (s+1) (by positivity) F.num 0 [1] p
    (by simp [pe,mixN,gm]) (by simp [mixN,gm];field_simp)
  simp only [pow_zero,one_mul,zero_add,Nat.cast_add,Nat.cast_one] at h
  apply (h.scale (den F:ℝ)⁻¹).congr
  · intro z
    rw [ev,← div_eq_inv_mul]
  have hd : den (fastMoment F p s) = den F*(s+1)^(F.num.length-1) :=
    Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (by positivity))
  rw [ev,hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  simp only [fastMoment,be,mul_zero,add_zero,div_eq_mul_inv,mul_inv]
  ring

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundQuot -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {α V : ℝ} {A N H : ℝ → ℝ}
theorem test_from_below (ha : 0 < α) (hc : 0 < c)
    (hfloor : ∀ z, c ≤ A z) (hm : Measurable A) (hn : Measurable N)
    (hg : Avg H t) (hv : 0 < t+α^2*c*V)
    (hh : ∀ z, H z ≤ -(α^2*c)*(N z^2/A z)) :
    ∃ I, SquareTest A N I ∧ I < V := by
  have hp (z : ℝ) : 0 < A z := hc.trans_le (hfloor z)
  have he : 0 < α^2*c := by positivity
  have h1 : ∀ z, N z ^ 2 / A z ≤ (α^2*c)⁻¹*(-1*H z) := by
    intro z
    rw [← div_eq_inv_mul,le_div_iff₀ he]
    linarith only [hh z]
  have h2 := (hg.scale (-1)).scale ((α^2*c)⁻¹)
  have h3 : Integrable (fun z => N z ^ 2 / A z) noise := by
    apply h2.1.mono' ((hn.pow_const 2).div hm).aestronglyMeasurable
    filter_upwards with z
    erw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (hp z).le)]
    exact h1 z
  refine ⟨_,⟨hp,h3,le_rfl⟩,lt_of_le_of_lt (integral_mono h3 h2.1 h1) ?_⟩
  rw [h2.2,← div_eq_inv_mul,div_lt_iff₀ he]
  linarith only [hv]

theorem scalar_test (a b g h p E A N : ℝ) (α : ℝ) (hc : 0 < c) (hfloor : c ≤ A)
    (he : a+g*E = α*A) (hn : b+h*E = α*N) :
    (α*c*(a*p^2-2*(b*p))-(b-a*p)^2) +
      (α*c*(g*p^2-2*(h*p))-2*((b-a*p)*(h-g*p)))*E -
      (h-g*p)^2*E^2 ≤ -(α^2*c)*(N^2/A) := by
  have hp := hc.trans_le hfloor
  calc
    _ = α*c*((a+g*E)*p^2-2*((b+h*E)*p))-((b+h*E)-(a+g*E)*p)^2 := by ring
    _ = -(α^2*c)*(N^2/A) - α^2*(A-c)*(N-A*p)^2/A := by
      rw [he,hn]
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (div_nonneg (mul_nonneg
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hfloor)) (sq_nonneg _)) hp.le)

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundIntegral -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {rev : Bool}
def mu (v : Data) (rev : Bool) (x : ℝ) := if rev then -disp v x else disp v x

theorem moment0 (F : Q) (x : ℝ) :
    Avg (fun z => ev x z F) (ev x 0 (fastMoment F [] 0)) := by
  simpa only [pe,zero_div,zero_add] using fast_mean F [] 0 x 0

theorem moment1 (F : Q) (x : ℝ) :
    Avg (fun z => ev x (mu v rev x+z) F) (ev x 0 (fastMoment F (offset v rev) (S-1))) := by
  have he : pe x (offset v rev) / (((S-1:ℕ):ℝ)+1) = mu v rev x := by
    cases rev <;> norm_num [offset,S,mu,disp,pe_scale]
    ring
  rw [← he]
  exact fast_mean _ _ _ _ _

theorem moment2 (F : Q) (x : ℝ) :
    Avg (fun z => ev x (2*mu v rev x+z) F)
      (ev x 0 (fastMoment F (scale 2 (offset v rev)) (S-1))) := by
  have he : pe x (scale 2 (offset v rev)) / (((S-1:ℕ):ℝ)+1) = 2*mu v rev x := by
    cases rev <;> norm_num [offset,S,mu,disp,pe_scale] <;> ring
  rw [← he]
  exact fast_mean _ _ _ _ _

def integrand (v : Data) (rev : Bool) (x : ℝ) (F G H : Q) (z : ℝ) :=
  ev x z F + ev x z G*likelihood (mu v rev x) z - ev x z H*likelihood (mu v rev x) z^2

theorem nonnegative2 (F G H : Q) (x z : ℝ) : 0 ≤ ev x z (coeff2 F G H) := by
  rw [coeff2,q_sqr]
  exact sq_nonneg _

theorem average_pos {F G H D : Q}
    (hw : Window v x) (hp : ∀ z, 0 ≤ ev x z H)
    (hs : pos ((fastMoment F [] 0+fastMoment G (offset v rev) (S-1)+D)*unitGap v -
      fastMoment H (scale 2 (offset v rev)) (S-1)*wide v.expMid) = true) :
    ∃ a, Avg (integrand v rev x F G H) a ∧ 0 < a+ev x 0 D := by
  have hb := moment2 (v:=v) (rev:=rev) H x
  have h0 := (avg_const 0).mono hb (fun z => hp _)
  have hv := pos_eval hs hw.small 0
  rw [q_sub,q_mul,q_add,q_add,q_gap,q_mul,q_wide] at hv
  have he := exp_gap v hw.exp (mu v rev x)
  have heq : mu v rev x^2 = disp v x^2 := by
    cases rev <;> simp [mu]
  have hq : exp (mu v rev x ^ 2)*(1+center v^2-disp v x^2) ≤ (v.expMid:ℝ)/10^9 := by
    rwa [← heq]
  refine ⟨_,three_terms (ev_cont x G).measurable (ev_cont x H).measurable
    (moment0 F x) (moment1 G x) hb,?_⟩
  apply pos_of_mul_pos_left _ hw.gap.le
  linarith only [hv,mul_le_mul_of_nonneg_left hq h0]

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundApply -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {rev : Bool} {α V : ℝ}
theorem from_kernel {C D T U G H : Q} {A N : ℝ → ℝ}
    (hw : Window v x) (ha : 0 < α) (hm : Measurable A) (hn : Measurable N)
    (hf : ∀ z, minA v ≤ A z)
    (hc : ∀ z, ev x z C = α*minA v) (hd : ev x 0 D = α^2*minA v*V)
    (he : ∀ z, ev x z T+ev x z G*likelihood (mu v rev x) z = α*A z)
    (hj : ∀ z, ev x z U+ev x z H*likelihood (mu v rev x) z = α*N z)
    (hs : pos (fastTotal v rev C T U G H D) = true) :
    ∃ I, SquareTest A N I ∧ I < V := by
  unfold fastTotal at hs
  dsimp only at hs
  obtain ⟨a,hi,hp⟩ := average_pos (v:=v) (rev:=rev) (D:=D)
    (F:=coeff0 (marker v) C T U) (G:=coeff1 (marker v) C T U G H)
    hw (nonnegative2 (marker v) G H x) hs
  rw [hd] at hp
  apply test_from_below ha hw.pos hf hm hn hi hp
  intro z
  unfold integrand
  simp only [coeff0,coeff1,coeff2,q_sub,q_mul,q_dbl,q_sqr,hc]
  exact scalar_test _ _ _ _ _ _ _ _ α hw.pos (hf z) (he z) (hj z)

theorem curve_check {v : Data} {r s : ℕ}
    (hw : Window v x) (hs : pos (fastCurve v r s) = true)
    (hf : ∀ z, minA v ≤ curveDen (disp v x) (param v) (slope v) z) :
    ∃ I, SquareTest (curveDen (disp v x) (param v) (slope v))
      (curveNum (disp v x) (param v) (slope v)) I ∧
      0.0316 ≤ curvedFloor (num r) (num s) (disp v x) (param v) (slope v) I := by
  let d := disp v x
  let V := 1+param v*(d^2-num r)-0.08*slope v*(num s-d)-0.0316
  have hm : Measurable (curveDen d (param v) (slope v)) := by
    unfold curveDen likelihood
    fun_prop
  have hn : Measurable (curveNum d (param v) (slope v)) := by
    unfold curveNum likelihood
    fun_prop
  dsimp only [fastCurve] at hs
  have h := from_kernel (V:=V) (α:=1) (rev:=true) hw (by norm_num) hm hn hf
    (fun z => by rw [q_val,one_mul]; rfl)
    (by
      simp only [q_mul,q_sub,q_add,q_unity,q_val,q_sqr,q_arg]
      unfold minA V d param slope num
      norm_num)
    (fun z => by
      simp only [q_add,ev_div,q_sub,q_sqr,ev_var,q_unity,q_mul,q_val]
      unfold mu curveDen d param slope num
      norm_num)
    (fun z => by
      simp only [q_add,ev_var,q_neg,q_mul,q_val,q_arg]
      unfold mu curveNum d slope param num
      norm_num
      ring) hs
  obtain ⟨I,hi,hlt⟩ := h
  refine ⟨I,hi,?_⟩
  unfold V d at hlt
  unfold curvedFloor
  linarith only [hlt]

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundShift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

def need (n : ℕ) (L d : ℝ) : ℝ :=
  match n with
  | 1 => 50*d/9
  | 2 => 3
  | 3 => 5*d
  | _ => L

theorem q_line (v : Data) (n s : ℕ) :
    ev x z (line v n s) = need n (num s) (disp v x) := by
  match n with
  | 0 => exact q_val s
  | 1 =>
    rw [line,ev_div,q_mul,ev_const,q_arg,need]
    norm_num
  | 2 => rw [line,ev_const,need];norm_num
  | 3 => rw [line,q_mul,ev_const,q_arg,need];norm_num
  | k+4 => exact q_val s

theorem offset_check {v : Data} {r s : ℕ}
    (hw : Window v x) (hd : 0 < disp v x) (hm' : mass v ∈ Icc (0:ℝ) 1)
    (hs : pos (fastShift v r (line v n s)) = true)
    (hf : ∀ z, minA v ≤ shiftDen (disp v x) (mass v) ((1-mass v)/disp v x) (param v) (slope v) z) :
    ∃ I, offsetTest (disp v x) (mass v) (param v) (slope v) I ∧
      need n (num s) (disp v x) < shiftedFloor (num r) (disp v x) (mass v) (param v) I := by
  let d := disp v x
  let V := 1.04*d*(1+mass v)-(param v+(1-mass v)/d)*num r-0.08*need n (num s) d
  have hm : Measurable (shiftDen d (mass v) ((1-mass v)/d) (param v) (slope v)) := by
    unfold shiftDen likelihood
    fun_prop
  have hn : Measurable (offsetNum d (mass v) (slope v)) := by
    unfold offsetNum likelihood
    fun_prop
  dsimp only [fastShift] at hs
  have h := from_kernel (V:=V) (α:=d) (rev:=false) hw hd hm hn hf
    (fun z => by rw [q_mul,q_arg,q_val]; rfl)
    (by
      simp only [q_line,q_sqr,q_arg,q_add,q_mul,q_sub,q_unity,q_val]
      unfold V d param minA mass num
      norm_num
      field_simp
      ring)
    (fun z => by
      simp only [q_add,q_arg,ev_var,q_unity,q_mul,q_val,q_sub]
      unfold mu shiftDen d param slope mass num
      simp only [Bool.false_eq_true,if_false]
      field_simp
      ring)
    (fun z => by
      simp only [q_add,ev_var,q_neg,q_mul,q_val,q_arg,q_sub,q_unity]
      unfold mu offsetNum d slope mass num
      simp only [Bool.false_eq_true,if_false]
      ring) hs
  obtain ⟨I,hi,hlt⟩ := h
  refine ⟨I,⟨hw.param_pos.le,hm',hi⟩,?_⟩
  unfold V d at hlt
  unfold shiftedFloor
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by norm_num)]
  linarith only [hlt]

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundOffset -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem shift_bound {v : Data} (hn : n ≠ 0) (hf : dataOk v n = true)
    (hd : d ∈ Icc (lo v) (hi v)) :
    0 < d ∧ mass v ∈ Icc (0:ℝ) 1 ∧
    ∀ z, minA v ≤ shiftDen d (mass v) ((1-mass v)/d) (param v) (slope v) z := by
  simp only [dataOk,if_neg hn,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨_,⟨⟨hl,hm,ht⟩,he⟩,hs⟩ := hf
  have hl' : 0 < lo v := by unfold lo; positivity
  have hd' := hl'.trans_le hd.1
  have hm' : mass v ∈ Icc (0:ℝ) 1 := by
    unfold mass num
    exact ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast hm)⟩
  have ht' : slope v ∈ Icc (0:ℝ) 1 := by
    unfold slope num
    exact ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast ht)⟩
  have he' : exp (d^2/2) ≤ (v.expTop:ℝ)/10^9 :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hd'.le hd.2 2) (by norm_num))).trans (top_upper v he)
  simp only [sguard,Bool.and_eq_true] at hs
  have hr := pos_eval hs.1 (x:=0) (by norm_num) 0
  have hu := pos_eval hs.2 (x:=0) (by norm_num) 0
  simp only [q_sub,q_mul,q_val,q_wide] at hr hu
  change 0 < param v-slope v*hi v-minA v at hr
  have h1 : param v-slope v*hi v-minA v ≤ param v-slope v*d-minA v :=
    by linarith only [mul_le_mul_of_nonneg_left hd.2 ht'.1]
  refine ⟨hd',hm',offset_safe hd' hm' ht' he' (hr.le.trans h1) ?_⟩
  apply le_trans _ (mul_le_mul hd.1 h1 hr.le hd'.le)
  unfold lo param slope hi minA mass num
  norm_num at hu
  linarith only [hu]

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundCover -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {ρ L : ℝ} {j : ℕ}

def Incoming (mode i j : ℕ) :=
  ∀ d ∈ Icc (num i) (num j), ∃ v : Data, d ∈ Icc (lo v) (hi v) ∧ certified v mode = true

theorem direct (h : certified v n = true) : Incoming n v.left v.right :=
  fun _ hd => ⟨v,hd,h⟩

theorem unite {k : ℕ} (h : Incoming n i j) (g : Incoming n j k) : Incoming n i k := by
  intro d hd
  rcases le_total d (num j) with hl|hl
  · exact h _ ⟨hd.1,hl⟩
  exact g _ ⟨hl,hd.2⟩

theorem choose_row (hb : LocalBox ρ L) (ht : trials v n = true) :
    ∃ r s, ρ=num r ∧ L=num s ∧ trial v n r s = true := by
  simp only [trials,Bool.and_eq_true] at ht
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨220000,4550000,by norm_num [num],by norm_num [num],ht.1.1⟩
  · exact ⟨200000,4950000,by norm_num [num],by norm_num [num],ht.1.2⟩
  exact ⟨160000,5450000,by norm_num [num],by norm_num [num],ht.2⟩

theorem certify_curve (hb : LocalBox ρ L) (hc : Incoming 0 i j) (hd : d ∈ Icc (num i) (num j)) :
    ∃ ℓ t c, 0 ≤ ℓ ∧ 0 ≤ t ∧ SquareTest (curveDen d ℓ t) (curveNum d ℓ t) c ∧
       0.0316 ≤ curvedFloor ρ L d ℓ t c := by
  obtain ⟨v,hv,hf⟩ := hc _ hd
  rw [certified,Bool.and_eq_true] at hf
  obtain ⟨x,hw,rfl⟩ := data_window hf.1 hv
  obtain ⟨r,s,rfl,rfl,ht⟩ := choose_row hb hf.2
  rw [trial,if_pos rfl] at ht
  obtain ⟨I,h1,h2⟩ := curve_check hw ht (curve_bound hf.1 hv hw.param_pos)
  exact ⟨param v,slope v,I,hw.param_pos.le,by unfold slope num;positivity,h1,h2⟩

theorem certify_shift (hb : LocalBox ρ L) (hn : n ≠ 0) (hc : Incoming n i j)
    (hd : d ∈ Icc (num i) (num j)) :
    ∃ μ ℓ θ c, offsetTest d μ ℓ θ c ∧ need n L d < shiftedFloor ρ d μ ℓ c := by
  obtain ⟨v,hv,hf⟩ := hc _ hd
  rw [certified,Bool.and_eq_true] at hf
  obtain ⟨x,hw,rfl⟩ := data_window hf.1 hv
  obtain ⟨r,s,rfl,rfl,ht⟩ := choose_row hb hf.2
  rw [trial,if_neg hn] at ht
  obtain ⟨hp,hm,ha⟩ := shift_bound hn hf.1 hv
  obtain ⟨I,h1,h2⟩ := offset_check hw hp hm ht ha
  exact ⟨mass v,param v,slope v,I,h1,h2⟩

end Wits.Gaussian.Local.Low.Probe
end
end
