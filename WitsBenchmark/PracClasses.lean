/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracCost_M


public import WitsBenchmark.PracAccount





public import WitsBenchmark.LocalGeometry


public import WitsBenchmark.PracCenters
public import WitsBenchmark.PracBasin

/- Source module: PracMix -/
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

def both (x : ℝ) := side 0 x/2.4+side 1 x

theorem combined (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (d : ℝ) : (d*(98/75))^2 ≤ (2.4*R h 0+R h d)*both (d^2) := by
  have ha := side_mass 0 d
  have hu := side_mass 1 d
  rw [zero_mul] at ha
  rw [one_mul] at hu
  have hi := mix_mass d
  apply energy (by unfold both side off;positivity)
  intro s
  have ht := paired hc hb hg (by norm_num : (0:ℝ)<2.4) (by norm_num : (0:ℝ)<1)
    hi.1 ha.1 hu.1 s
  rw [hi.2,ha.2,hu.2,one_mul,sub_zero] at ht
  unfold both
  apply le_trans _ ht
  exact le_of_eq (by ring)

theorem convex_off (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : α+β = 1)
    (k l r s j x y : ℝ) :
    off k l r s j (α*x+β*y) ≤ α*off k l r s j x + β*off k l r s j y := by
  unfold off
  rw [← mul_assoc α, ← mul_assoc β,← add_mul]
  exact mul_le_mul_of_nonneg_right (convex_exp h1 h2 h3 _ _ _) (by positivity)

theorem convex_side (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : α+β = 1)
    (j x y : ℝ) : side j (α*x+β*y) ≤ α*side j x + β*side j y := by
  unfold side
  linarith only [convex_off h1 h2 h3 2.25 2.25 0.53 0.53 j x y,
    convex_off h1 h2 h3 2.25 6.25 0.53 0.546 j x y,
    convex_off h1 h2 h3 6.25 6.25 0.546 0.546 j x y]

theorem convex_both (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : α+β = 1)
    (x y : ℝ) : both (α*x+β*y) ≤ α*both x + β*both y := by
  unfold both
  rw [show (2.4:ℝ) = 12/5 by norm_num]
  simp only [div_div_eq_mul_div]
  linarith only [convex_side h1 h2 h3 0 x y,convex_side h1 h2 h3 1 x y]

theorem off_check (h0 : 0 < D) (h1 : D^2 ≤ k+l-1) (h2 : 0 ≤ coef k l r s j*x)
    (h3 : coef k l r s j*x ≤ 8) (h4 : ex (coef k l r s j*x) ≤ H*D) :
    off k l r s j x ≤ H := by
  have hs := Real.le_sqrt_of_sq_le h1
  unfold off
  rw [← div_eq_mul_inv]
  exact le_trans (div_le_div₀ ((Real.exp_pos _).le.trans (ex_bound h2 h3))
    (ex_bound h2 h3) h0 hs) ((div_le_iff₀ h0).mpr h4)

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracOuter -/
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

theorem mix_bound0 : 0.834*both 2.56 < 2.56*(98/75)^2 := by
  have h00 : off 2.25 2.25 0.53 0.53 0 2.56 ≤ 0.84872 := by
    apply off_check (D := 1.8708) <;> norm_num [ex,coef]
  have h01 : off 2.25 6.25 0.53 0.546 0 2.56 ≤ 0.5587 := by
    apply off_check (D := 2.7386) <;> norm_num [ex,coef]
  have h02 : off 6.25 6.25 0.546 0.546 0 2.56 ≤ 0.4465 := by
    apply off_check (D := 3.3911) <;> norm_num [ex,coef]
  have h10 : off 2.25 2.25 0.53 0.53 1 2.56 ≤ 0.76892 := by
    apply off_check (D := 1.8708) <;> norm_num [ex,coef]
  have h11 : off 2.25 6.25 0.53 0.546 1 2.56 ≤ 0.49494 := by
    apply off_check (D := 2.7386) <;> norm_num [ex,coef]
  have h12 : off 6.25 6.25 0.546 0.546 1 2.56 ≤ 0.39285 := by
    apply off_check (D := 3.3911) <;> norm_num [ex,coef]
  unfold both side
  norm_num
  linarith only [h00,h01,h02,h10,h11,h12]

theorem mix_bound1 : 0.834*both 16 < 16*(98/75)^2 := by
  have h00 : off 2.25 2.25 0.53 0.53 0 16 ≤ 9.61132 := by
    apply off_check (D := 1.8708) <;> norm_num [ex,coef]
  have h01 : off 2.25 6.25 0.53 0.546 0 16 ≤ 5.20888 := by
    apply off_check (D := 2.7386) <;> norm_num [ex,coef]
  have h02 : off 6.25 6.25 0.546 0.546 0 16 ≤ 3.94012 := by
    apply off_check (D := 3.3911) <;> norm_num [ex,coef]
  have h10 : off 2.25 2.25 0.53 0.53 1 16 ≤ 5.18515 := by
    apply off_check (D := 1.8708) <;> norm_num [ex,coef]
  have h11 : off 2.25 6.25 0.53 0.546 1 16 ≤ 2.44252 := by
    apply off_check (D := 2.7386) <;> norm_num [ex,coef]
  have h12 : off 6.25 6.25 0.546 0.546 1 16 ≤ 1.77041 := by
    apply off_check (D := 3.3911) <;> norm_num [ex,coef]
  unfold both side
  norm_num
  linarith only [h00,h01,h02,h10,h11,h12]

theorem price_bound (h1 : 2.56 ≤ x) (h2 : x ≤ 16) :
    0.834*both x < x*(98/75)^2 := by
  let a := (16-x)*25/336
  let b := (x-2.56)*25/336
  have ha : 0 ≤ a := by unfold a;linarith
  have hb : 0 ≤ b := by unfold b;linarith
  have hs : a+b=1 := by unfold a b;ring
  have he : a*2.56+b*16=x := by unfold a b;ring
  have h3 := convex_both ha hb hs 2.56 16
  rw [he] at h3
  rcases ha.eq_or_lt with h0|h0
  · have hb' : 0 < b := by linarith
    linarith only [h3,he,mul_le_mul_of_nonneg_left mix_bound0.le ha,mul_lt_mul_of_pos_left mix_bound1 hb']
  linarith only [h3,he,mul_lt_mul_of_pos_left mix_bound0 h0,mul_le_mul_of_nonneg_left mix_bound1.le hb]

theorem outer (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : R h a ≤ 0.16) (hl : 1.6 ≤ |u-a|) (hu : |u-a| ≤ 4) : 0.45 < R h u := by
  have h1 : 2.56 ≤ (u-a)^2 := by nlinarith [sq_abs (u-a)]
  have h2 : (u-a)^2 ≤ 16 := by nlinarith [sq_abs (u-a)]
  have hp : 0 ≤ both ((u-a)^2) := by unfold both side off;positivity
  obtain ⟨hv,hb',hg'⟩ := turn_growth hc hb hg (by norm_num : |(1:ℝ)|=1) a
  have hh := combined hv hb' hg' (u-a)
  rw [turn_risk hc (by norm_num),turn_risk hc (by norm_num),one_mul,one_mul,add_zero,add_sub_cancel] at hh
  by_contra! h0
  have hw : 2.4*R h a+R h u ≤ 0.834 := by linarith
  linarith only [hh,mul_le_mul_of_nonneg_right hw hp,price_bound h1 h2]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracIntervals -/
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

def End (H d : ℝ) :=
  EdgeOK 1.25 1.8 0.5945 (H+1.8*0.16) 1.22474 (d^2)

theorem short0 : End 0.3504 1.146 ∧ End 0.3504 1.15 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem short1 : End 0.353 1.15 ∧ End 0.353 1.17 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem short2 : End 0.369 1.17 ∧ End 0.369 1.3 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem short3 : End 0.45 1.3 ∧ End 0.45 1.6 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem short_range (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : R h a ≤ 0.16) (hh : End H L ∧ End H U) (hp : 0 ≤ H)
    (hn : 0 ≤ L) (hl : L ≤ |u-a|) (hu : |u-a| ≤ U) : H < R h u := by
  have h1 := pow_le_pow_left₀ hn hl 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h1 h2
  have hs : 1.22474 ≤ sqrt (2*1.25-1) := by apply Real.le_sqrt_of_sq_le;norm_num
  have he := by_edges (a := a) (u := u) hc hb hg (by norm_num : (0:ℝ)<1.8)
    (by norm_num : (0:ℝ)<2*1.25-1) (by positivity : 0 ≤ H+1.8*0.16) hs hh.1 hh.2 h1 h2
  linarith only [ha,he]

def EqEdge (H d : ℝ) := EdgeOK 3 1 0.5 H 2.23606 (d^2)

theorem equal_edges :
    (EqEdge 0.7 1.9 ∧ EqEdge 0.7 3.55) ∧
    (EqEdge 0.51 3.55 ∧ EqEdge 0.51 4) ∧
    (EqEdge 0.32 3.55 ∧ EqEdge 0.32 4.6) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> apply edge_cert <;> norm_num [ex]

theorem equal_cost (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (h1 : EqEdge H L) (h2 : EqEdge H U) (hp : 0 ≤ H) (hn : 0 ≤ L)
    (hl : L ≤ |u-a|) (hu : |u-a| ≤ U) : H < R h a + R h u := by
  have he := pow_le_pow_left₀ hn hl 2
  have hf := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at he hf
  have hs : 2.23606 ≤ sqrt (2*3-1) := by apply Real.le_sqrt_of_sq_le;norm_num
  simpa only [one_mul] using by_edges (a := a) (u := u) hc hb hg (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<2*3-1) hp hs h1 h2 he hf

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracHigh -/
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

def target (W s : ℝ) := min (0.45 : ℝ) (poly W (min s 3.45))

theorem target_le (hw : W ≤ 0.16) (hs : 0 ≤ s) :
    target W s ≤ 0.16 + 0.038905*s^2 := by
  apply le_trans (min_le_right _ _)
  have h1 := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 1+0.003*(min s 3.45)^2)
  have h2 := pow_le_pow_left₀ (le_min hs (by norm_num)) (min_le_left s 3.45) 2
  unfold poly
  linarith only [h1,h2,sq_nonneg ((min s 3.45)^2)]

theorem corner (hs : 0 ≤ s) (hu : d ≤ D) (h1 : 0.972 ≤ D) (h2 : D ≤ 1.6)
    (hw : W ≤ 0.16) (hr : 0.45-0.04*(2.729-D)^2 ≤ H) :
    target W s ≤ H+0.04*(s-d)^2 := by
  by_cases ht : 2.729 ≤ s
  · apply le_trans (min_le_left _ _)
    linarith only [hr,pow_le_pow_left₀ (by linarith : 0 ≤ 2.729-D)
      (by linarith : 2.729-D ≤ s-d) 2]
  apply le_trans (target_le hw hs)
  by_cases h : s ≤ D
  · linarith only [hr,sq_nonneg (s-d),pow_le_pow_left₀ hs (h.trans h2) 2,
      pow_le_pow_left₀ (by linarith : 0 ≤ 2.729-D) (by linarith : 2.729-D ≤ 2.729-0.972) 2]
  linarith only [hr,pow_le_pow_left₀ (by linarith : 0 ≤ s-D) (by linarith : s-D ≤ s-d) 2,
    mul_nonneg (by linarith : 0 ≤ 2.729-s) (by linarith : 0 ≤ 0.08*D-0.001095*(2.729+s))]

theorem aim (hh : target W |x-a| ≤ R h u+0.04*(|x-a|-|u-a|)^2) :
    target W |x-a| ≤ R h u+0.04*(x-u)^2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (x-a) (u-a)) 2
  rw [sq_abs,sq_abs,sub_sub_sub_cancel_right] at hi
  linarith only [hh,hi]

theorem high (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : R h a ≤ 0.16) (hw : W ≤ 0.16) (hl : 0.35 ≤ R h u) (hu : |u-a| ≤ 4) (x : ℝ) :
    target W |x-a| ≤ R h u+0.04*(x-u)^2 := by
  apply aim
  by_cases h0 : |u-a| ≤ 1.146
  · exact corner (abs_nonneg _) h0 (by norm_num) (by norm_num) hw (by linarith only [hl])
  by_cases h1 : |u-a| ≤ 1.15
  · have hk := short_range hc hb hg ha short0 (by norm_num) (by norm_num) (le_of_not_ge h0) h1
    exact corner (abs_nonneg _) h1 (by norm_num) (by norm_num) hw (by linarith only [hk])
  by_cases h2 : |u-a| ≤ 1.17
  · have hk := short_range hc hb hg ha short1 (by norm_num) (by norm_num) (le_of_not_ge h1) h2
    exact corner (abs_nonneg _) h2 (by norm_num) (by norm_num) hw (by linarith only [hk])
  by_cases h3 : |u-a| ≤ 1.3
  · have hk := short_range hc hb hg ha short2 (by norm_num) (by norm_num) (le_of_not_ge h2) h3
    exact corner (abs_nonneg _) h3 (by norm_num) (by norm_num) hw (by linarith only [hk])
  by_cases h4 : |u-a| ≤ 1.6
  · have hk := short_range hc hb hg ha short3 (by norm_num) (by norm_num) (le_of_not_ge h3) h4
    exact corner (abs_nonneg _) h4 (by norm_num) (by norm_num) hw (by linarith only [hk])
  apply le_trans (min_le_left _ _)
  linarith only [outer hc hb hg ha (le_of_not_ge h4) hu,sq_nonneg (|x-a|-|u-a|)]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracClasses -/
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

theorem separation (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : Center (R h) a) (hu : Center (R h) u) (hne : u ≠ a) :
    3.55 < |u-a| ∧ (R h a < 0.16 → 4 < |u-a|) ∧
    (R h a < 0.16 → R h u < 0.16 → 4.6 < |u-a|) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩ := equal_edges
  have hh : 1.9 ≤ |u-a| := by
    linarith only [(forced hc hm hb hg).gap ha hu hne,reach_bounds.1]
  have h0 : 3.55 < |u-a| := by
    apply lt_of_not_ge;intro hbad
    have hv := equal_cost (u := u) (a := a) hc hb hg h1 h2 (by norm_num) (by norm_num) hh hbad
    linarith only [hv,ha.1,hu.1]
  refine ⟨h0,?_,?_⟩
  · intro h
    apply lt_of_not_ge;intro hx
    have hv := equal_cost (u := u) (a := a) hc hb hg h3 h4 (by norm_num) (by norm_num) h0.le hx
    linarith only [hv,h,hu.1]
  intro h h'
  apply lt_of_not_ge;intro hx
  have hv := equal_cost (u := u) (a := a) hc hb hg h5 h6 (by norm_num) (by norm_num) h0.le hx
  linarith only [hv,h,h']

theorem actual_centers (ht : T ∈ p.canonical) :
    let f := R (p.fit T)
    (∀ x, f x < 0.35 → ∃! a, a ∈ basin f x ∧ Center f a) ∧
    (∀ a, Center f a → StrictConvexOn ℝ (basin f a) f ∧
      ∀ x ∈ basin f a, |x-a| < 0.972 ∧ f a+(0.35-f a)*(|x-a|/0.972)^2 ≤ f x) ∧
    ∀ a u, Center f a → Center f u → u ≠ a →
      3.55 < |u-a| ∧ (f a < 0.16 → 4 < |u-a|) ∧
      (f a < 0.16 → f u < 0.16 → 4.6 < |u-a|) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := actual ht
  exact ⟨fun _ hx => hf.unique hx,fun a ha => ⟨hf.strict a,fun _ hx =>
    ⟨(hf.radius ha hx).trans reach_bounds.2,hf.increase ha hx⟩⟩,
    fun _ _ => separation (post_cont _) (post_mono _) (by have := p.hs;positivity)
      (Remote.canonical_policy ht).recv⟩

theorem basin_edge (hf : Forced (R h)) (ha : Center (R h) a)
    (hu : u ∈ basin (R h) a) (hl : 0.96 ≤ |u-a|) (hw : W ≤ 0.16) (x : ℝ) :
    target W |x-a| ≤ R h u+0.04*(x-u)^2 := by
  have hd := ((hf.radius ha hu).trans reach_bounds.2).le
  apply aim
  apply corner (abs_nonneg _) hd (le_refl _) (by norm_num) hw
  have h1 : 0 ≤ R h a := integral_nonneg fun _ => sq_nonneg _
  have h2 : (0.96/0.972:ℝ)^2 ≤ (|u-a|/0.972)^2 :=
    pow_le_pow_left₀ (by norm_num) (div_le_div_of_nonneg_right hl (by norm_num)) 2
  linarith only [hf.increase ha hu,h1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha.1.le)]

end Wits.Gaussian.Local.Low
end
end
