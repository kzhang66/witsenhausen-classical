/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterAreaBounds
public import WitsBenchmark.V14OuterFrame12
public import WitsBenchmark.V14OuterMassLaw
public import WitsBenchmark.V14OuterFamily13
public import Wits.GaussianRisk

public import WitsBenchmark.V14OuterGapCheck
public import WitsBenchmark.V14OuterGapPosterior


public import WitsBenchmark.V14OuterMass13


public import Wits.GainInverse
public import WitsBenchmark.V14OuterPressure

/- Source module: V14OuterTranslate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

def factor (v d : ℝ) := Real.exp (-(2*v*d+d^2)/50)
def balance (u v : ℝ) := scaled v - scaled u

theorem shape_move (x d : ℝ) : sourceShape (x+d) = factor x d * sourceShape x := by
  unfold sourceShape factor
  rw [←Real.exp_add]
  congr 1
  ring

theorem factor_anti {u v d : ℝ} (hd : 0 ≤ d) (hu : u ≤ v) : factor v d ≤ factor u d := by
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hu hd]

theorem shape_interval (u v : ℝ) :
    balance u v = (unitsH:ℝ) * ∫ x in u..v, sourceShape x := by
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  unfold balance scaled Harea
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u v)]
  ring

theorem left_move {u v d : ℝ} (hd : 0 ≤ d) (hu : u ≤ v) :
    factor v d * balance u v ≤ balance (u+d) (v+d) := by
  rw [shape_interval,shape_interval,mul_left_comm,←intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_comp_add_right]
  apply mul_le_mul_of_nonneg_left _ units_positive.le
  apply intervalIntegral.integral_mono_on hu
    (Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _)
  intro x hx
  rw [shape_move]
  exact mul_le_mul_of_nonneg_right (factor_anti hd hx.2) (Real.exp_pos _).le

theorem right_move {v w d : ℝ} (hd : 0 ≤ d) (hw : v ≤ w) :
    balance (v+d) (w+d) ≤ factor v d * balance v w := by
  rw [shape_interval,shape_interval,mul_left_comm (factor v d),
    ←intervalIntegral.integral_comp_add_right]
  conv_rhs => rw [←intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ units_positive.le
  apply intervalIntegral.integral_mono_on hw
    (Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _)
  intro x hx
  rw [shape_move]
  exact mul_le_mul_of_nonneg_right (factor_anti hd hx.1) (Real.exp_pos _).le

theorem mass_shift {u v w a b c : ℝ} {R : ℕ} (hu : u ≤ v) (hw : v ≤ w)
    (ha : v-u ≤ b-a) (hb : v ≤ b) (hc : c-b ≤ w-v)
    (ht : balance a b ≤ (R:ℝ) * balance b c) :
    balance u v ≤ (R:ℝ) * balance v w := by
  have hd := sub_nonneg.mpr hb
  have hl := left_move hd hu
  have hr := right_move hd hw
  rw [add_sub_cancel] at hl hr
  have hi : factor v (b-v)*balance u v ≤ balance a b :=
    hl.trans (sub_le_sub_left (scaled_mono (by linarith)) _)
  have hj : balance b c ≤ factor v (b-v) * balance v w :=
    (sub_le_sub (scaled_mono (show c ≤ w+(b-v) by linarith)) le_rfl).trans hr
  apply (mul_le_mul_iff_of_pos_left (show 0 < factor v (b-v) from Real.exp_pos _)).mp
  rw [mul_left_comm]
  exact hi.trans (ht.trans (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)))

theorem balance_reflect (u v : ℝ) : balance (-v) (-u) = balance u v := by
  unfold balance scaled
  rw [area_reflect,area_reflect]
  ring

end Rows

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterReflect12 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

theorem compared {x y z : ℤ} {m : ℤ × ℤ × ℤ} {N : ℕ} (h : compare x y z m N) :
    balance (coord x) (coord y) ≤ (N:ℝ) * balance (coord y) (coord z) := by
  obtain ⟨hx,hy,hz,he⟩ := h
  have ht := (Int.cast_le (R:=ℝ)).mpr he
  have hmid := (area_bound hy).2
  push_cast at ht hmid
  unfold balance
  exact (sub_le_sub hmid (area_bound hx).1).trans
    (ht.trans (mul_le_mul_of_nonneg_left (sub_le_sub (area_bound hz).1 hmid) (Nat.cast_nonneg N)))

theorem positive_length : ∀ i, 3000 < short i := by decide +kernel

variable {c : Cut → ℝ} {f : Frame}

theorem Cuts.sep (hc : Cuts f c) (i : Cell) : c i.castSucc < c i.succ := by
  have h := (hc.lengths i).1
  have hp := (Int.cast_lt (R:=ℝ)).mpr (positive_length i)
  push_cast at hp
  unfold coord at h
  linarith only [h,hp]

def length (c : Cut → ℝ) (i : Cell) := balance (c i.castSucc) (c i.succ)

theorem left_step (hc : Cuts f c) {k : Edge} (h : upperTest f k) :
    length c k.castSucc ≤ (f.up k:ℝ) * length c k.succ := by
  apply mass_shift (hc.sep k.castSucc).le (hc.sep k.succ).le _ (hc.bounds k).2 _ (compared h)
  · apply (hc.lengths k.castSucc).2.trans
    unfold coord
    rw [Int.cast_sub]
    exact le_of_eq (by ring)
  · apply le_trans _ (hc.lengths k.succ).1
    unfold coord
    rw [Int.cast_add]
    exact le_of_eq (by ring)

theorem right_step (hc : Cuts f c) {k : Edge} (h : lowerTest f k) :
    length c k.succ ≤ (f.down k:ℝ) * length c k.castSucc := by
  unfold length
  rw [←balance_reflect,←balance_reflect (c k.castSucc.castSucc) (c k.castSucc.succ)]
  apply mass_shift (neg_le_neg (hc.sep k.succ).le) (neg_le_neg (hc.sep k.castSucc).le)
    _ _ _ (compared h)
  · have hh := (hc.lengths k.succ).2
    unfold coord at hh ⊢
    rw [Int.cast_sub,Int.cast_neg]
    linarith only [hh]
  · have hh := (hc.bounds k).1
    unfold coord at hh ⊢
    rw [Int.cast_neg]
    exact (neg_le_neg hh).trans_eq (by ring)
  · have hh : coord (short k.castSucc) ≤ c k.succ.castSucc - c k.castSucc.castSucc :=
      (hc.lengths k.castSucc).1
    unfold coord at hh ⊢
    rw [Int.cast_add,Int.cast_neg]
    linarith only [hh]

end Rows.Twelve

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterImprovements13 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen
variable {P : Cell → Polynomial} {t : ℝ} {a c : Cut → ℝ}
    {p : Parameters} {l h : Cell → ℝ} {T : ℝ → ℝ}

theorem two_synthetic (hf : Family P t a) (hc : Moved c a)
    (hterm : h 0 ≤ centers P t 0 ∧ centers P t 12 ≤ l 12)
    (hpen : c 2-4.57 ≤ l 1 ∧ h 11 ≤ c 11+4.57) :
    7.80 < l 1-h 0 ∧ 7.80 < l 12-h 11 := by
  have hl := hc.2.2 2
  have hr := hc.2.2 11
  rw [coord,show displacement 2 = 350 by decide] at hl
  rw [coord,show displacement 11 = 350 by decide] at hr
  push_cast at hl hr
  constructor
  · linarith only [(abs_le.mp hl).1,hterm.1,hpen.1,hf.synthetic.1]
  · linarith only [(abs_le.mp hr).2,hterm.2,hpen.2,hf.synthetic.2]

theorem left_mass (hp : p.σ = 5) {u v : ℝ} (hu : u ≤ v) :
    (cellLaw p u v).real univ = p.source.real (Ioc (-v) (-u)) := by
  have hh := congrArg (massUnit p * ·) (balance_reflect u v).symm
  dsimp only [balance] at hh
  rw [cell_mass hp hu,hh,← cell_mass hp (neg_le_neg hu)]
  simp [cellLaw,Measure.real]

theorem left_improved (hp : p.σ = 5) (hc : Cuts c)
    (hb : weights (laws p c) 1 / Q p (-c 1) < 280000) :
    weights (laws p c) 1 / weights (laws p c) 0 < 280100 := by
  have hl : -40.99 ≤ c 1 := by
    have h := (hc 1).1
    rw [coord,show bottom 1 = -40990 by decide] at h
    push_cast at h
    linarith
  have h₀ : c 0 = -49.4 := by
    apply le_antisymm
    · apply (hc 0).2.trans;rw [coord,show top 0 = -49400 by decide];norm_num
    · apply le_trans _ (hc 0).1;rw [coord,show bottom 0 = -49400 by decide];norm_num
  have he : weights (laws p c) 0 = p.source.real (Ioc (-c 1) 49.4) := by
    change (cellLaw p (c 0) (c 1)).real univ = _
    rw [left_mass hp (by linarith only [hl,h₀]),h₀,neg_neg]
  rw [he]
  exact improved_ratio hp (by linarith only [hl]) hb

theorem right_improved (hp : p.σ = 5) (hc : Cuts c)
    (hb : weights (laws p c) 11 / Q p (c 12) < 280000) :
    weights (laws p c) 11 / weights (laws p c) 12 < 280100 := by
  have hr : c 12 ≤ 40.99 := by
    have h := (hc 12).2
    rw [coord,show top 12 = 40990 by decide] at h
    push_cast at h
    linarith
  have h₁ : c 13 = 49.4 := by
    apply le_antisymm
    · apply (hc 13).2.trans;rw [coord,show top 13 = 49400 by decide];norm_num
    · apply le_trans _ (hc 13).1;rw [coord,show bottom 13 = 49400 by decide];norm_num
  have he : weights (laws p c) 12 = p.source.real (Ioc (c 12) 49.4) := by
    change (cellLaw p (c 12) (c 13)).real univ = _
    simp [cellLaw,h₁,Measure.real]
  rw [he]
  exact improved_ratio hp hr hb

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterTraces13 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen
variable {P : Cell → Polynomial} {t : ℝ} {a c : Cut → ℝ}
    {p : Parameters} {l h : Cell → ℝ} {T : ℝ → ℝ}

def TailGap (p : Parameters) (s r d : ℝ) := 7.40 < d ∧ (280000 ≤ Q p s / Q p r - 1 → 7.80 < d)

theorem odds_tail (p : Parameters) {s r : ℝ} (hr : s ≤ r) :
    p.source.real (Ioc s r) / Q p r = Q p s / Q p r - 1 := by
  rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr) measurableSet_Ioi]
  change (Q p s - Q p r) / Q p r = _
  rw [sub_div,div_self (Q_pos p r).ne']

theorem left_tail (hp : p.σ = 5) (hc : Cuts c) {d : ℝ}
    (ht : TailGap p (-c 2) (-c 1) d) :
    7.40 ≤ d ∧ (7.80 ≤ d ∨ weights (laws p c) 1 / weights (laws p c) 0 ≤ 280100) := by
  refine ⟨ht.1.le,?_⟩
  by_cases hb : 280000 ≤ Q p (-c 2)/Q p (-c 1)-1
  · exact Or.inl (ht.2 hb).le
  right
  refine (left_improved hp hc ?_).le
  have hh : 3 < c 2 - c 1 := cell_length hc 1
  have hl : c 1 ≤ c 2 := by linarith
  change (cellLaw p (c 1) (c 2)).real univ / _ < _
  rw [left_mass hp hl,odds_tail p (neg_le_neg hl)]
  exact lt_of_not_ge hb

theorem right_tail (hp : p.σ = 5) (hc : Cuts c) {d : ℝ} (ht : TailGap p (c 11) (c 12) d) :
    7.40 ≤ d ∧ (7.80 ≤ d ∨ weights (laws p c) 11 / weights (laws p c) 12 ≤ 280100) := by
  refine ⟨ht.1.le,?_⟩
  by_cases hb : 280000 ≤ Q p (c 11)/Q p (c 12)-1
  · exact Or.inl (ht.2 hb).le
  right
  have hh : 3 < c 12 - c 11 := cell_length hc 11
  have hl : c 11 ≤ c 12 := by linarith
  have he : weights (laws p c) 11 = p.source.real (Ioc (c 11) (c 12)) := by
    change (cellLaw p (c 11) (c 12)).real univ = _
    simp [cellLaw,Measure.real]
  refine (right_improved hp hc ?_).le
  rw [he,odds_tail p hl]
  exact lt_of_not_ge hb

theorem second_coordinates (hc : Cuts c) :
    -c 2 ∈ Icc (31.47:ℝ) 32.47 ∧ c 11 ∈ Icc (31.47:ℝ) 32.47 := by
  have hl := hc 2
  have hr := hc 11
  rw [show bottom 2 = -32470 by decide,show top 2 = -31470 by decide] at hl
  rw [show bottom 11 = 31470 by decide,show top 11 = 32470 by decide] at hr
  norm_num [coord] at hl hr
  constructor <;> constructor <;> linarith

theorem final_coordinates (hc : Cuts c) :
    -c 1 ∈ Icc (39.76:ℝ) 40.99 ∧ c 12 ∈ Icc (39.76:ℝ) 40.99 := by
  have hl := hc 1
  have hr := hc 12
  rw [show bottom 1 = -40990 by decide,show top 1 = -39760 by decide] at hl
  rw [show bottom 12 = 39760 by decide,show top 12 = 40990 by decide] at hr
  norm_num [coord] at hl hr
  constructor <;> constructor <;> linarith

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapRisk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {z v : ℝ} {g G b j : ℕ} {h : ℝ → ℝ}

theorem bell_floor (hz : |z| ≤ tick (j+1)) :
    0.3989*val (ar ((j+1)^2)) ≤ gaussianPDFReal 0 1 z := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,tick] at hh
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one]
  refine mul_le_mul (by simpa only [one_div] using Wits.Cert.normalizer.le)
    ((ar_bound _).trans (Real.exp_le_exp.mpr ?_)) (val_nonneg _) (by positivity)
  rw [Nat.cast_pow]
  linarith only [hh]

theorem scalar_bound {a t q u : ℝ} (hu : 0 < u) (hh : a * (1000000 * u^2) ≤ 3989*q*t*t) :
    100*(a/u) ≤ 0.3989*(q/u)*(t/u)^2 := by
  rw [←mul_div_assoc,←mul_div_assoc,div_pow,div_mul_div_comm]
  rw [div_le_div_iff₀ hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hu.le]

theorem atom_floor (h₁ : |z| ≤ tick (j+1)) (h₂ : 100*unit ≤ j*trace g G b j)
    (h₃ : val (trace g G b j) ≤ v-h (v+z)) :
    100*val (atom g G b j) ≤ gaussianPDFReal 0 1 z*(v-h (v+z))^2 := by
  unfold atom
  simp only [if_pos h₂]
  apply le_trans _ (mul_le_mul (bell_floor h₁)
    (pow_le_pow_left₀ (val_nonneg _) h₃ 2) (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  have hh := lower_div
    (3989*ar ((j+1)^2)*trace g G b j*trace g G b j) (1000000*unit^2)
  push_cast at hh
  exact scalar_bound unit_pos hh

def integrand (h : ℝ → ℝ) (v z : ℝ) := gaussianPDFReal 0 1 z*(v-h (v+z))^2

theorem integral_panel (hc : Continuous h)
    (he : ∀ x ∈ Icc (tick j) (tick (j+1)), 1 ≤ x*val (trace g G b j) →
      val (trace g G b j) ≤ v-h (v-x)) :
    val (atom g G b j) ≤ ∫ z in -tick (j+1)..-tick j, integrand h v z := by
  have hw : -tick j - -tick (j+1) = 1/100 := by unfold tick;push_cast;ring
  have hi : Continuous (integrand h v) := by unfold integrand gaussianPDFReal;fun_prop
  calc
    _ = ∫ _ in -tick (j+1)..-tick j, 100*val (atom g G b j) := by
      rw [intervalIntegral.integral_const,smul_eq_mul,hw]
      ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on (by linarith only [hw])
        (intervalIntegrable_const) (hi.intervalIntegrable _ _) ?_
      intro z hz
      have ht : -z ∈ Icc (tick j) (tick (j+1)) :=
        ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
      by_cases ha : 100*unit ≤ j*trace g G b j
      · have hu := he _ ht (active ha ht.1)
        rw [sub_neg_eq_add] at hu
        exact atom_floor (by
          rw [abs_of_nonpos (by linarith only [ht.1,tick_nonneg j])]
          exact ht.2) ha hu
      · simp only [atom,if_neg ha,val,Nat.cast_zero,zero_div,mul_zero]
        exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapMills -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
open Rows Rows.Thirteen
variable {p : Parameters} {s r : ℝ}

theorem amount (hp : p.σ = 5) (hr : r ≤ 49.4) :
    Q p r-Q p 49.4 = massUnit p * (scaled 49.4 - scaled r) := by
  have hh : p.source.real (Ioc r 49.4) = Q p r - Q p 49.4 := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr) measurableSet_Ioi]
    rfl
  rw [←hh,←cell_mass hp hr]
  simp [cellLaw,Measure.real]

theorem mills_scaled :
    40002 * (scaled 49.4 - scaled 39.76) < scaled 49.4 - scaled 32.47 := by
  have h₁ := (area_bound (high_checked 13)).2
  have h₂ := (area_bound (low_checked 12)).1
  have h₃ := (area_bound (high_checked 11)).2
  rw [show top 13 = 49400 by decide,
    show areaHigh 13 = 6266570686577501256039096 by decide] at h₁
  rw [show bottom 12 = 39760 by decide,
    show areaLow 12 = 6266570686577489755362297 by decide] at h₂
  rw [show top 11 = 32470 by decide,
    show areaHigh 11 = 6266570686053698994325920 by decide] at h₃
  rw [show coord 49400 = 49.4 by norm_num [coord]] at h₁
  rw [show coord 39760 = 39.76 by norm_num [coord]] at h₂
  rw [show coord 32470 = 32.47 by norm_num [coord]] at h₃
  push_cast at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem mills (hp : p.σ = 5) (hs : s ≤ 32.47) (hr : 39.76 ≤ r) :
    40000 < Q p s/Q p r - 1 := by
  have hh : 40002 * (Q p 39.76-Q p 49.4) < Q p 32.47-Q p 49.4 := by
    rw [amount hp (by norm_num),amount hp (by norm_num : (32.47:ℝ) ≤ 49.4),mul_left_comm]
    exact mul_lt_mul_of_pos_left mills_scaled (massUnit_pos p)
  have h₁ := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have h₂ : Q p 40.99 ≤ Q p 39.76 := measureReal_mono (Ioi_subset_Ioi (by norm_num))
  have h₃ : Q p 32.47 ≤ Q p s := measureReal_mono (Ioi_subset_Ioi hs)
  have h₄ : Q p r ≤ Q p 39.76 := measureReal_mono (Ioi_subset_Ioi hr)
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (Q_pos _ _)]
  linarith only [hh,h₁,h₂,h₃,h₄,Q_pos p 39.76]

theorem price (D g m : ℝ) (hd : 1.9 ≤ D) (hg : 7.40 < g)
    (hm : 0.03832*(g-D)^2 ≤ m) (hu : m ≤ 0.22+0.04*D^2) : 3.25 < D := by
  by_contra! h
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.15) (by linarith : 4.15 ≤ g-D) 2
  have h₂ := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ D) h 2
  linarith only [h₁,h₂,hm,hu]

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {v : ℝ} {g G b j : ℕ} {h : ℝ → ℝ}

theorem sum_lower (hc : Continuous h) {n : ℕ}
    (he : ∀ j : ℕ, 180 ≤ j → j < 180+n → ∀ x ∈ Icc (tick j) (tick (j+1)),
      1 ≤ x*val (trace g G b j) → val (trace g G b j) ≤ v-h (v-x)) :
    val (∑ i ∈ Finset.range n, atom g G b (180+i)) ≤
      ∫ z in -tick (180+n)..-tick 180, integrand h v z := by
  have hi : Continuous (integrand h v) := by unfold integrand gaussianPDFReal;fun_prop
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.add_succ,←intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable _ (-tick (180+n))) (hi.intervalIntegrable _ _)]
    rw [val,Nat.cast_add,add_div,add_comm]
    exact add_le_add (integral_panel hc (he (180+n) (by omega) (by omega)))
      (ih (fun j h₁ h₂ => he j h₁ (by omega)))

theorem risk_lower (hc : Continuous h)
    (hi : Integrable (fun z => (v-h (v+z))^2) (gaussianReal 0 1))
    (ht : test g G b)
    (he : ∀ j : ℕ, 180 ≤ j → j < 425 → ∀ x ∈ Icc (tick j) (tick (j+1)),
      1 ≤ x*val (trace g G b j) → val (trace g G b j) ≤ v-h (v-x)) :
    0.221 < R h v := by
  have hh := (total_lower ht).trans_le (sum_lower hc (n:=245) he)
  apply hh.trans_le
  apply le_trans _ (setIntegral_le_integral hi (s:=Ioc (-tick (180+245)) (-tick 180))
    (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (by norm_num [tick]),
    ←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [integrand,smul_eq_mul,indicator]
  split <;> simp

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapError -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r g G b v u z d : ℝ} {T : ℝ → ℝ}

structure Spread (p : Parameters) (T : ℝ → ℝ) (s r v d : ℝ) : Prop where
  measurable : Measurable T
  finite : Integrable (fun x => T x ^ 2) p.source
  ordered : s ≤ r
  ranges : ∀ᵐ x ∂p.source, (x ≤ r → d ≤ v-T x) ∧
    (s < x → x ≤ r → v-T x ≤ d+0.42) ∧ (r < x → v-T x ≤ 0)

theorem trace_error (h : Spread p T s r v d) (h₀ : 4.2 ≤ g) (h₁ : 7.30 ≤ G)
    (h₂ : g ≤ d) (h₃ : d+0.42 ≤ G) (hb : b ≤ Q p s/Q p r-1)
    (hz : z ≤ 4.25) (ha : 1 ≤ z*u) (hu : 0 ≤ u)
    (hu' : u ≤ g) (hw : g*u ≤ (g-u)*(b*gain G z)) :
    u ≤ v - post (p.source.map T) (v-z) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have hg : 0 < g := by linarith
  have he := actual p h.measurable v u z
  have hp : 0 ≤ g*(∫ x, cost T v u z x ∂p.source) := by
    rw [←integral_const_mul]
    apply (lower_nonneg (v:=v) h.ordered (by linarith only [h₁] : 0 ≤ G) hu' hb hw).trans
    refine integral_mono_ae (lower_integrable _ _ _ _ _ _ _ _) (he.1.const_mul _) ?_
    filter_upwards [h.ranges] with x hx
    simp only [cost,lower,indicator,mem_Ioc,mem_Ioi,factor (T x) v z,
      show v-u-T x=v-T x-u by ring]
    rw [←mul_assoc _ (likelihood _ _),←mul_assoc g]
    by_cases hr : x ≤ r
    · rw [if_neg (not_lt.mpr hr),add_zero]
      by_cases hs : s < x
      · rw [if_pos (And.intro hs hr)]
        exact mul_le_mul_of_nonneg_right (middle (h₂.trans (hx.1 hr)) ((hx.2.1 hs hr).trans h₃)
          h₀ h₁ hz hu hu') (Real.exp_pos _).le
      · rw [if_neg (by exact fun hh => hs hh.1)]
        exact mul_nonneg (mul_nonneg hg.le (mul_nonneg
          (sub_nonneg.mpr (hu'.trans (h₂.trans (hx.1 hr)))) (Real.exp_pos _).le)) (Real.exp_pos _).le
    · rw [if_neg (by exact fun hh => hr hh.2),if_pos (lt_of_not_ge hr),zero_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (suffix (hx.2.2 (lt_of_not_ge hr)) hu ha) hg.le)
        (Real.exp_pos _).le
  rw [he.2] at hp
  rw [le_sub_comm,post,div_le_iff₀ (Zpos _ _)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hg)

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapPanel -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r v d : ℝ} {g G b : ℕ} {T : ℝ → ℝ}

theorem Spread.integrable (h : Spread p T s r v d) (w : ℝ) :
    Integrable (fun z => (w-post (p.source.map T) (w+z))^2) (gaussianReal 0 1) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have hf : Integrable (fun y => y^2) (p.source.map T) :=
    (integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop)
      h.measurable.aemeasurable).mpr h.finite
  exact R_integrable (post_cont _) (Real.sqrt_nonneg _) (post_growth hf) w

theorem panel (h : Spread p T s r v d) (h₀ : 4.2 ≤ tick g) (h₁ : 7.30 ≤ tick G)
    (h₂ : tick g ≤ d) (h₃ : d+0.42 ≤ tick G) (hb : b ≤ Q p s/Q p r-1)
    (hc : test g G b) : 0.221 < R (post (p.source.map T)) v := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  refine risk_lower (post_cont _) (h.integrable v) hc ?_
  intro j _ hj x hx ha
  have hm : tick (j+1) ≤ 4.25 := by
    unfold tick
    have hh : ((j+1:ℕ):ℝ) ≤ 425 := by exact_mod_cast hj
    linarith
  have ht := trace_bound (G:=G) (b:=b) (by linarith only [h₀] : 0 < tick g) hx.1
  exact trace_error h h₀ h₁ h₂ h₃ hb (hx.2.trans hm) ha (val_nonneg _) ht.1 ht.2

theorem exclude74 (h : Spread p T s r v d) (hd : 4.2 ≤ d) (he : d ≤ 7.40)
    (hb : 40000 ≤ Q p s/Q p r-1) : 0.221 < R (post (p.source.map T)) v := by
  by_cases h₁ : d ≤ 6.88
  · apply panel h _ _ _ _ _ part1 <;> norm_num [tick] <;> linarith
  by_cases h₂ : d ≤ 7.33
  · apply panel h _ _ _ _ _ part2 <;> norm_num [tick] <;> linarith
  apply panel h _ _ _ _ _ part3 <;> norm_num [tick] <;> linarith

theorem exclude78 (h : Spread p T s r v d) (hd : 4.2 ≤ d) (he : d ≤ 7.80)
    (hb : 280000 ≤ Q p s/Q p r-1) : 0.221 < R (post (p.source.map T)) v := by
  by_cases h₁ : d ≤ 7.26
  · apply panel h _ _ _ _ _ part4 <;> norm_num [tick] <;> linarith
  by_cases h₂ : d ≤ 7.75
  · apply panel h _ _ _ _ _ part5 <;> norm_num [tick] <;> linarith
  apply panel h _ _ _ _ _ part6 <;> norm_num [tick] <;> linarith

end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapSwitch -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r v : ℝ} {T f h : ℝ → ℝ}

theorem jump_width (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) : f r - f s < 0.42 := by
  have hsr : s ≤ r := by linarith only [hs.2,hr.1]
  linarith only [(hf.difference le_rfl le_rfl hsr).2,hs.1,hr.2]

theorem profile (ht : Remote.Policy p T h)
    (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (hv : Opt (p.k^2) (R h) r v) :
    Spread p T s r v (v-f r) := by
  have hsr : s ≤ r := by linarith only [hs.2,hr.1]
  refine ⟨ht.adm.sig,(signal_moment p.source_moment.1 ht.adm).1,hsr,?_⟩
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
  filter_upwards [hn] with x hx
  refine ⟨fun h₁ => sub_le_sub_left (ordered p.Kpos (lt_of_le_of_ne h₁ hx)
      (ht.opt x) (ho r ⟨hsr,le_rfl⟩)) _,?_,fun h₁ => sub_nonpos.mpr
      (ordered p.Kpos h₁ hv (ht.opt x))⟩
  intro h₁ _
  linarith only [ordered p.Kpos h₁ (ho s ⟨le_rfl,hsr⟩) (ht.opt x),jump_width hs hr hf]

theorem jump (hp : p.σ = 5) (ht : Remote.Policy p T h)
    (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (hv : Opt (p.k^2) (R h) r v) (hd : 4.2 ≤ v - f r) (hu : R h v < 0.22) :
    Rows.Thirteen.TailGap p s r (v - f r) := by
  have hh := profile ht hs hr hf ho hv
  rw [ht.fit] at hu
  constructor
  · by_contra! hq
    linarith only [hu,exclude74 hh hd hq (mills hp hs.2 hr.1).le]
  · intro hb
    by_contra! hq
    linarith only [hu,exclude78 hh hd hq hb]

end Gap

end Wits.Gaussian.V14.Outer
end
end
