/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRuleTruncate

public import WitsBenchmark.PracHorner


/- Source module: PracRuleAngle_M -/
@[expose] public section

/-! ### PracRuleAngle -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Real (arctan)

def angle : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => angle k x + (-1:ℝ)^k * x^(2*k+1) / ((2*k+1:ℕ):ℝ)

theorem angle_deriv (k : ℕ) (x : ℝ) : HasDerivAt (angle k)
    ((1-(-1:ℝ)^k*x^(2*k))/(1+x^2)) x := by
  induction k with
  | zero =>
    simp only [angle,pow_zero,one_mul,Nat.mul_zero,sub_self,zero_div]
    exact hasDerivAt_const _ _
  | succ k ih =>
    have hh := ((((hasDerivAt_id' x).pow (2*k+1)).const_mul ((-1:ℝ)^k)).div_const
      ((2*k+1:ℕ):ℝ))
    have hp : (0:ℝ) < 1+x^2 := by positivity
    have hq : (0:ℝ) < ((2*k+1:ℕ):ℝ) := by positivity
    refine HasDerivAt.congr_deriv (ih.add hh) (Eq.symm ?_)
    simp only [Nat.add_sub_cancel,Nat.mul_succ,pow_add,pow_succ (-1:ℝ) k]
    field_simp
    ring

theorem angle_zero (k : ℕ) : angle k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [angle,ih]

theorem diff_estimate (h : ∀ t : ℝ, HasDerivAt f (g t) t)
    (hp : ∀ t, 0 ≤ t → 0 ≤ g t) (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hc.continuousOn
      (fun t _ => (h t).hasDerivWithinAt) (fun t ht => hp t (interior_subset ht))
  exact hm self_mem_Ici hx hx

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleFixed -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def S : ℕ := 2^226
def C : ℕ := 43021850411576323723422383121900936123471835983483132761238488771872
def unitErr : ℝ := 1/S
def cents (i : ℤ) := (i:ℝ)/S
def round (x : ℝ) := ⌊x*S⌋
def snapped (x : ℝ) := cents (round x)

theorem positive : (0:ℝ) < S := by norm_num [S]
theorem unit_positive : 0 < unitErr := one_div_pos.mpr positive
theorem unit_small : unitErr < 1/10^68 := by norm_num [unitErr,S]

theorem round_interval (x : ℝ) : snapped x ≤ x ∧ x < snapped x+unitErr := by
  unfold snapped cents round unitErr
  rw [← add_div,div_le_iff₀ positive,lt_div_iff₀ positive]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem round_pos (h : 0 ≤ x) : 0 ≤ snapped x := by
  unfold snapped cents round
  exact div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg h positive.le))) positive.le

theorem round_zero : snapped 0 = 0 := by simp [snapped,cents,round]
theorem round_width (x : ℝ) : |snapped x-x| ≤ unitErr := by
  obtain ⟨h1,h2⟩ := round_interval x
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleMoment -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxRecDepth 26000
set_option maxHeartbeats 44000000

theorem moment_table : (List.range 96).all testMoment = true := by decide +kernel

theorem check_each (hi : i < 96) : testMoment i = true :=
  List.all_eq_true.mp moment_table i (List.mem_range.mpr hi)

theorem each_node {c : Node} (hc : c ∈ nodes) :
    c.1.natAbs < scale ∧ 2*scale < 1000*c.2 ∧ c.2 < scale :=
  of_decide_eq_true (List.all_eq_true.mp data_checked.2 c hc)

end Wits.Gaussian.Reference.Rule
end
end
end

/- Source module: PracRuleHorner -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

def stage (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | j+1 =>
    let pre := stage a j
    let den := pre.2*(S:ℤ)*(↑(43-j:ℕ):ℤ)
    (den+a*pre.1,den)

def ratio (a : ℤ) (j : ℕ) := ((stage a j).1:ℝ)/((stage a j).2:ℝ)

theorem stage_pos (a : ℤ) (hj : j ≤ 43) : 0 < (stage a j).2 := by
  induction j with
  | zero => norm_num [stage]
  | succ j ih =>
    have hs : 0 < S := by norm_num [S]
    have h1 := ih (by omega)
    have h2 : 0 < 43-j := by omega
    simp only [stage]
    positivity

theorem ratio_step (a : ℤ) (hj : n+j=43) (hn : 0<n) :
    ratio a (j+1) = 1 + ratio a j * cents a / (n:ℝ) := by
  have hs := positive
  have hh : 0 < ((stage a j).2:ℝ) := Int.cast_pos.mpr (stage_pos a (by omega))
  simp only [ratio,stage,cents,show 43-j=n by omega]
  push_cast
  field_simp

theorem horner_tail (a : ℤ) (j n : ℕ) (h : n+j=43) :
    partialSum (cents a) 44 = tailValue (cents a) n (ratio a j) := by
  induction j generalizing n with
  | zero =>
    rw [show n=43 by omega,show ratio a 0=1 by norm_num [ratio,stage]]
    unfold tailValue partialSum
    rw [show 44=43+1 by rfl,Finset.sum_range_succ,mul_one]
  | succ j ih =>
    rw [ih (n+1) (by omega), next_value,ratio_step a (n:=n+1) (by omega) (by omega)]

theorem horner_exact (a : ℤ) :
    partialSum (cents a) 44 = ratio a 43 := by
  rw [horner_tail a 43 0 rfl]
  simp [partialSum,tailValue]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleTaylor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

theorem exp_43_lo (h : |x| ≤ 1) : partialSum x 44 ≤ exp x := by
  have hh := (abs_le.mp (Real.exp_bound h (by decide : 0 < 45))).1
  rw [show 45=44+1 by rfl,Finset.sum_range_succ] at hh
  have he : |x|^45 * (↑(45:ℕ).succ / (↑(45:ℕ).factorial * (↑(45:ℕ):ℝ))) ≤
      x^44/(↑(44:ℕ).factorial:ℝ) := by
    have hp : |x|^45 ≤ x^44 := by
      rw [show 45=44+1 by rfl,pow_succ]
      have hs : |x|^44=x^44 := Even.pow_abs (by decide : Even 44) _
      rw [hs]
      exact mul_le_of_le_one_right (by positivity) h
    apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤
      (↑(45:ℕ).succ / (↑(45:ℕ).factorial * (↑(45:ℕ):ℝ))))).trans
    rw [div_eq_mul_inv (x^44)]
    exact mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
  unfold partialSum
  change -(|x|^45 * (↑(45:ℕ).succ / (↑(45:ℕ).factorial * (↑(45:ℕ):ℝ)))) ≤
    exp x - ((∑ m ∈ Finset.range 44, x^m/(m.factorial:ℝ)) + x^44/(↑(44:ℕ).factorial:ℝ)) at hh
  linarith only [hh,he]

theorem exp_43_hi (h : |x| ≤ 0.2) : exp x < partialSum x 44 + unitErr := by
  have hh := (abs_le.mp (Real.exp_bound (h.trans (by norm_num : (0.2:ℝ) ≤ 1))
    (by decide : 0 < 44))).2
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 44
  have he := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤
    (↑(44:ℕ).succ / (↑(44:ℕ).factorial * (↑(44:ℕ):ℝ))))
  have hu : (0.2:ℝ)^44 * (↑(44:ℕ).succ / (↑(44:ℕ).factorial * (↑(44:ℕ):ℝ))) < unitErr := by
    norm_num [S,unitErr,Nat.factorial]
  unfold partialSum
  exact sub_lt_iff_lt_add'.mp ((hh.trans he).trans_lt hu)

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleMachin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Real (arctan)

theorem angle_low (hx : 0 ≤ x) : angle 64 x ≤ arctan x := by
  have he := diff_estimate (f:=fun x => arctan x-angle 64 x)
    (fun x => (Real.hasDerivAt_arctan x).sub (angle_deriv 64 x)) (by
      intro t _
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num
      positivity) hx
  simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he

theorem angle_high (hx : 0 ≤ x) : arctan x ≤ angle 65 x := by
  have he := diff_estimate (f:=fun x => angle 65 x-arctan x)
    (fun x => (angle_deriv 65 x).sub (Real.hasDerivAt_arctan x)) (by
      intro t _
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num
      positivity) hx
  simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he

theorem four_angles :
    Real.pi = 16*arctan (1/5)-4*arctan (1/239) := by
  have h1 : 2*arctan (1/5) = arctan (5/12) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]
    norm_num
  have h2 : 2*arctan (5/12) = arctan (120/119) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]
    norm_num
  have h3 : arctan (120/119) - arctan (1/239) = Real.pi/4 := by
    rw [sub_eq_add_neg,← Real.arctan_neg,Real.arctan_add (by norm_num),
      show (((120:ℝ)/119 + -(1/239)) / (1-(120/119)* -(1/239)))=1 by norm_num,
      Real.arctan_one]
  linarith only [h1,h2,h3]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleWeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def abscissa (c : Node) := (c.1:ℝ)/scale
def weight (c : Node) := (c.2:ℝ)/scale

def applyTo : List Node → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | c::cs, f => weight c * f (abscissa c) + applyTo cs f

def quadrature := applyTo nodes

theorem scale_positive : (0:ℝ) < scale := by norm_num [scale]

theorem proper {c : Node} (hc : c ∈ nodes) :
    |abscissa c| < 1 ∧ 0.002 < weight c ∧ weight c < 1 := by
  obtain ⟨h1,h2,h3⟩ := each_node hc
  have hp := scale_positive
  unfold abscissa weight
  rw [abs_div,abs_of_pos hp,div_lt_one hp,lt_div_iff₀ hp,div_lt_one hp]
  have ha : ((c.1.natAbs:ℕ):ℝ) < scale := by exact_mod_cast h1
  rw [Nat.cast_natAbs,Int.cast_abs] at ha
  have hb : 2*(scale:ℝ) < 1000*c.2 := by exact_mod_cast h2
  exact ⟨ha,by linarith,by exact_mod_cast h3⟩

theorem moment_scale (xs : List Node) (n : ℕ) :
    applyTo xs (fun z => z^n) = (totalPower n xs:ℝ)/(scale:ℝ)^(n+1) := by
  induction xs with
  | nil => simp [totalPower,applyTo]
  | cons c cs ih =>
    have hs : totalPower n (c::cs) = c.2*c.1^n+totalPower n cs := by simp [totalPower]
    rw [applyTo,ih,hs,weight,abscissa,pow_succ]
    push_cast
    have hp := scale_positive
    (simp only [div_pow,mul_pow]; field_simp)

def residue (n : ℕ) : ℤ := if n%2=0 then 2 else 0

theorem verified_moment (hi : i < 96) :
    |((i:ℝ)+1)*(totalPower i nodes:ℝ)-(residue i:ℝ)*(scale:ℝ)^(i+1)| * 10^76 <
    ((i:ℝ)+1)*(scale:ℝ)^(i+1) := by
  have h : (((i:ℤ)+1)*totalPower i nodes - residue i*(scale:ℤ)^(i+1)).natAbs * 10^76 <
      (i+1)*scale^(i+1) := of_decide_eq_true (check_each hi)
  have hh := (Nat.cast_lt (α:=ℝ)).mpr h
  rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs] at hh
  norm_num at hh ⊢
  exact hh

end Wits.Gaussian.Reference.Rule
end
end
