/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.CentralCurvature
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
import WitsBenchmark.V14Names
public import WitsBenchmark.PracCdf
public import WitsBenchmark.PracCost_M

public import WitsBenchmark.PracODE
public import WitsBenchmark.PracAccount
public import WitsBenchmark.PracFlux




public import WitsBenchmark.PracShort


public import WitsBenchmark.PracSpan
public import WitsBenchmark.PracSwitch


/- Source module: PracHalf -/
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

theorem half_mass (hl : 3.2 ≤ d) :
    0.991*(sqrt 3.5)⁻¹ ≤ ∫ y, (Ioi 0).indicator (flux 3.5 (0.46*d)) y := by
  have hs : 1.8 ≤ sqrt 3.5 := by apply Real.le_sqrt_of_sq_le;norm_num
  have hp : (0:ℝ) < 3.5 := by norm_num
  have h := cut_bound hp
    (by nlinarith : 2.4 ≤ sqrt 3.5 * (0.46*d-0)) guardQ3
  let F := flux 3.5 (0.46*d)
  have he : ((Iic 0).indicator F)+(Ioi 0).indicator F = F := by
    ext y
    by_cases hy : 0 < y
    · simp [hy,not_le.mpr hy]
    simp [hy,le_of_not_gt hy]
  obtain ⟨hf,hm⟩ := flux_mass hp (0.46*d)
  have hi := integral_add (hf.indicator (measurableSet_Iic (a := 0)))
    (hf.indicator (measurableSet_Ioi (a := 0)))
  change (∫ y, (((Iic 0).indicator F)+(Ioi 0).indicator F) y) = _ at hi
  rw [he,show (∫ y, F y) = (sqrt 3.5)⁻¹ from hm] at hi
  linarith only [hi,h]

theorem half_edges (hl : 3.2 ≤ d) (hu : d ≤ 4.022) :
    bill 3.5 2.4 0.54 (0.41+2.4*0.16) (d^2) < d^2 * (0.991^2*sqrt (2*3.5-1)) := by
  have hx : (2.4494:ℝ) ≤ sqrt (2*3.5-1) := by apply Real.le_sqrt_of_sq_le;norm_num
  have h1 : EdgeOK 3.5 2.4 0.54 (0.41+2.4*0.16) (0.991^2*2.4494) (3.2^2) := by
    apply edge_cert <;> norm_num [ex]
  have h2 : EdgeOK 3.5 2.4 0.54 (0.41+2.4*0.16) (0.991^2*2.4494) (4.022^2) := by
    apply edge_cert <;> norm_num [ex]
  exact lt_of_lt_of_le (interval_bill (by norm_num) (by norm_num) (by norm_num)
    h1 h2 (by nlinarith) (by nlinarith)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (sq_nonneg _))

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracFront -/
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

def front (h : ℝ → ℝ) := ∫ z in Ioi 0, h z ^ 2 ∂noise

theorem front_split (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) (u : ℝ) :
    R h u = front (turn h u (-1)) + front (turn h u 1) := by
  have hi := (reflection (f := fun z => (u-h (u+z))^2) (by fun_prop) (R_integrable hc hb hg u)).2
  simpa only [R,front,turn,one_mul,neg_one_mul,neg_sq,sub_sq_comm u] using! hi

theorem front_line {F : ℝ → ℝ} (hr : 0 < r) (s d z : ℝ) :
    2*s*d*(Ioi 0).indicator F z - s^2*(F z^2/φ 0 z) - s^2/r*(F z^2/φ d z) ≤
    (Ioi 0).indicator (fun z => h z^2) z * TableBound.bell z + r*((d-h z)^2*φ d z) := by
  have he := phi_pos d z
  have he' := phi_pos 0 z
  by_cases hz : 0 < z
  · rw [indicator_of_mem (mem_Ioi.mpr hz),indicator_of_mem (mem_Ioi.mpr hz)]
    have h1 := weighted_square (by norm_num : (0:ℝ)<1) he' (F z) s (h z)
    have h2 := weighted_square hr he (F z) s (d-h z)
    change 2*s*h z*F z-s^2/1*(F z^2/φ 0 z) ≤ 1*(h z^2*TableBound.bell z) at h1
    linarith only [h1,h2]
  rw [indicator_of_notMem (mt mem_Ioi.mp hz),indicator_of_notMem (mt mem_Ioi.mp hz),
    mul_zero,zero_mul]
  have h2 : 0 ≤ s^2*(F z^2/φ 0 z) := by positivity
  have h3 : 0 ≤ s^2/r*(F z^2/φ d z) := by positivity
  have h4 : 0 ≤ r*((d-h z)^2*φ d z) := by positivity
  linarith only [h2,h3,h4]

theorem front_pair (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hr : 0 < r) (hk : 0 < 2*k-1) (m s d : ℝ) :
    2*s*d*(∫ z, (Ioi 0).indicator (flux k m) z) - s^2*(∫ z, flux k m z^2/φ 0 z)
      - s^2/r*(∫ z, flux k m z^2/φ d z) ≤ front h+r*R h d := by
  have hi : Integrable (fun z => h z^2) noise := by simpa using! R_integrable hc hb hg 0
  have h1 := ((flux_mass (by linarith : 0 < k) m).1.indicator
    (measurableSet_Ioi (a := 0))).const_mul (2*s*d)
  have h2 := (squared_mass hk 0 m).1.const_mul (s^2)
  have h3 := (squared_mass hk d m).1.const_mul (s^2/r)
  have h4 := (Resolution.unit_pdf _).1.mp (hi.indicator (measurableSet_Ioi (a := 0)))
  have h5 := translated_int d hc.measurable (R_integrable hc hb hg d)
  rw [front,← integral_indicator measurableSet_Ioi,(Resolution.unit_pdf _).2,
    translated d hc.measurable,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_sub h1 h2]
  erw [← integral_sub (h1.sub h2) h3,← integral_add h4 (h5.const_mul _)]
  exact integral_mono ((h1.sub h2).sub h3) (h4.add (h5.const_mul _))
    (fun z => front_line hr s d z)

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracTwo -/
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

theorem half_bound (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hl : 3.2 ≤ d) (hu : d ≤ 4.022) (hr : R h d < 0.16) :
    0.41 < front h := by
  have hk : (0:ℝ) < 2*3.5-1 := by norm_num
  have hp : (0:ℝ) < 3.5 := by norm_num
  have hs := Real.sqrt_pos.mpr hk
  let m := 0.46*d
  have ht := energy
    (B := (exp (exponent 3.5 d m)/2.4+exp (exponent 3.5 0 m))*(sqrt (2*3.5-1))⁻¹)
    (A := d*(∫ z, (Ioi 0).indicator (flux 3.5 m) z)) (C := front h+2.4*R h d)
    (by positivity) (by
      intro s
      have hh := front_pair hc hb hg (by norm_num : (0:ℝ)<2.4) hk m s d
      rw [(squared_mass hk 0 m).2,(squared_mass hk d m).2] at hh
      exact le_trans (le_of_eq (by ring)) hh)
  have hd : 0 ≤ d := by linarith
  have ht' := le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (half_mass hl) (by linarith : 0 ≤ d)) 2) ht
  rw [show exponent 3.5 d m = 3.5/(2*3.5-1)*0.54^2*d^2 by unfold exponent m;ring,
      show exponent 3.5 0 m = 3.5/(2*3.5-1)*(1-0.54)^2*d^2 by unfold exponent m;ring,
      ← mul_assoc d,mul_pow,inv_pow,Real.sq_sqrt hp.le,← div_eq_mul_inv,← div_eq_mul_inv,
      ← mul_div_assoc,div_le_div_iff₀ hp hs] at ht'
  have hedge := half_edges hl hu
  by_contra! bad
  unfold bill at hedge
  have hn : 0 ≤ exp (3.5/(2*3.5-1)*0.54^2*d^2)/2.4 +
      exp (3.5/(2*3.5-1)*(1-0.54)^2*d^2) := by positivity
  have hx : front h+2.4*R h d ≤ 0.41+2.4*0.16 := by linarith
  linarith only [ht',hedge,mul_le_mul_of_nonneg_right hx (mul_nonneg hp.le hn)]

theorem two_sides {b : ℝ} (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : R h a < 0.16) (hb' : R h b < 0.16)
    (hl : 3.2 ≤ u-a) (hu : 3.2 ≤ b-u) (hs : b-a ≤ 7.222) : 0.82 < R h u := by
  have hh (e d : ℝ) (he : |e|=1) (h1 : 3.2 ≤ d) (h2 : d ≤ 4.022) (h3 : R h (u+e*d)<0.16) :
      0.41 < front (turn h u e) := by
    obtain ⟨hc',hb'',hg'⟩ := turn_growth hc hb hg he u
    exact half_bound hc' hb'' hg' h1 h2 (by rwa [turn_risk hc he])
  have h1 := hh (-1) (u-a) (by norm_num) hl (by linarith)
    (by rw [show u + -1*(u-a) = a by ring];exact ha)
  have h2 := hh 1 (b-u) (by norm_num) hu (by linarith) (by simpa using hb')
  linarith only [h1,h2,front_split hc hb hg u]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracChoose -/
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

theorem row_cap (ha : f a < 0.16) (hb : f b < 0.16)
    (hu : u ∈ Icc a b) (ho : Opt 0.04 f x u) :
    f u ≤ 0.16+0.04*(u-a)*(b-u) := by
  have h1 := ho a
  have h2 := ho b
  unfold row at *
  rcases le_total x ((a+b)/2) with hx|hx
  · linarith only [h1,ha,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.1)]
  linarith only [h2,hb,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.2)]

theorem pick_side (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hc' : Center (R h) b) (hr' : R h b < 0.16) (hs : b-a ≤ 7.222)
    (hx : x ∈ Icc a b) (ho : Opt 0.04 (R h) x u) :
    u ∈ basin (R h) a ∨ u ∈ basin (R h) b := by
  have hu := confined hc hm hb hg ha hr hc' hr' hx ho
  have hrisk := row_cap hr hr' hu ho
  have hst := Wits.stationary ho ((forced hc hm hb hg).diff u).hasDerivAt
  have hl := sub_nonneg.mpr hu.1
  have hh := sub_nonneg.mpr hu.2
  by_cases h1 : u-a ≤ 3.2
  · have hu' : a+1*(u-a) = u := by ring
    left
    rw [← hu']
    apply (short_general hc hm hb hg ha hr (by norm_num) hl h1 ?_ ?_).1
    · rw [hu']
      linarith only [hrisk,mul_le_mul_of_nonneg_left (show b-u ≤ 8.4-(u-a) by linarith) hl]
    rw [hu']
    intro h0 h2
    have ht := ho b
    unfold row at ht
    have hy : 2*x ≤ b+u := by
      by_contra! hn
      linarith only [ht,hr',h2,mul_le_mul_of_nonneg_left hn.le hh]
    linarith only [h0,hy,hst,hs]
  by_cases h2 : b-u ≤ 3.2
  · have hu' : b+(-1)*(b-u) = u := by ring
    right
    rw [← hu']
    apply (short_general hc hm hb hg hc' hr' (by norm_num) hh h2 ?_ ?_).1
    · rw [hu']
      linarith only [hrisk,mul_le_mul_of_nonneg_left (show u-a ≤ 8.4-(b-u) by linarith) hh]
    rw [hu']
    intro h0 h3
    have ht := ho a
    unfold row at ht
    have hy : a+u ≤ 2*x := by
      by_contra! hn
      linarith only [ht,hr,h3,mul_le_mul_of_nonneg_left hn.le hl]
    linarith only [h0,hy,hst,hs]
  have hm' := two_sides hc hb hg hr hr' (le_of_not_ge h1) (le_of_not_ge h2) hs
  linarith only [hm',hrisk,sq_nonneg (2*u-a-b),
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 7.222+(b-a) by linarith)]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracUnique -/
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

variable {b w : ℝ}

theorem central_for_pair (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hc' : Center (R h) b) (hr' : R h b < 0.16) (hl : 6.193 ≤ b-a) (hs : b-a ≤ 7.222) :
    SingleSwitch (R h) a b := by
  have hf := forced hc hm hb hg
  have hk : (0:ℝ) < 0.04 := by norm_num
  have hex (x : ℝ) : ∃ u, Opt 0.04 (R h) x u := by
    obtain ⟨u,h1⟩ := last_exists hk hf.diff.continuous (R_nn h) x
    exact ⟨u,h1.1⟩
  have hside : ∀ x ∈ Icc a b, ∀ u, Opt 0.04 (R h) x u →
      u ∈ basin (R h) a ∨ u ∈ basin (R h) b :=
    fun _ hx _ => pick_side hc hm hb hg ha hr hc' hr' hs hx
  obtain ⟨z,hz,u,hu,w,hw,ho,ho'⟩ := cross_exists hf ha hc' hl
    (wins hc hm hb hg ha hr) (wins hc hm hb hg hc' hr') hex hside
  have hlt := (side_cut hf ha hc' hl hu hw).1
  obtain ⟨h1,h2⟩ := exact_width hf ha hc' hr hr' hl hs hz hu hw ho ho'
  have left (y : ℝ) (hy : y ∈ Ico a z) : OneSide (R h) a y := by
    apply one_of_all hf (hex y)
    intro v hv
    exact (hside y ⟨hy.1,hy.2.le.trans hz.2⟩ v hv).resolve_right
      (fun h => (not_lt.mpr (ordered hk hy.2 hv ho)) (side_cut hf ha hc' hl hu h).1)
  have right (y : ℝ) (hy : y ∈ Ioc z b) : OneSide (R h) b y := by
    apply one_of_all hf (hex y)
    intro v hv
    exact (hside y ⟨hz.1.trans hy.1.le,hy.2⟩ v hv).resolve_left
      (fun h => (not_lt.mpr (ordered hk hy.1 ho' hv)) (side_cut hf ha hc' hl h hw).1)
  refine ⟨hside,z,hz,h1,h2,⟨u,hu,w,hw,hlt,?_⟩,?_,left,right⟩
  · intro v
    constructor
    · intro hv
      rcases hside z hz v hv with hv'|hv'
      · exact Or.inl (unique_branch hf hv' hu hv ho)
      exact Or.inr (unique_branch hf hv' hw hv ho')
    rintro (rfl|rfl)
    · exact ho
    exact ho'
  intro y hy
  constructor
  · intro ht
    rcases lt_trichotomy y z with h|h|h
    · exact False.elim (no_second (left y ⟨hy.1,h⟩) ht)
    · exact h
    exact False.elim (no_second (right y ⟨h,hy.2⟩) ht)
  rintro rfl
  exact ⟨u,w,hlt,ho,ho'⟩

theorem switch_of_gap_bounds (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a < 0.16)
    (hc' : Center (R (p.fit T)) b) (hr' : R (p.fit T) b < 0.16)
    (hl : 6.193 ≤ b-a) (hs : b-a ≤ 7.222) :
    SingleSwitch (R (p.fit T)) a b := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact central_for_pair (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha hr hc' hr' hl hs

end Wits.Gaussian.Local.Low
end
end
