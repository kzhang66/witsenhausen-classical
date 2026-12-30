/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRuleDiag

public import WitsBenchmark.PracRuleWeights
public import WitsBenchmark.PracRuleTruncate


public import WitsBenchmark.PracRuleGaussian




public import WitsBenchmark.PracRuleConstant

/- Source module: PracRuleArc -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def alternate : List ℤ → ℤ
  | [] => 0
  | [n] => n
  | n::_::ns => n - alternate ns

def arcScale : ℕ := 8*10^20

def decimal (n : ℤ) := (n:ℝ)/arcScale

theorem zero_rec (n : ℕ) :
    Real.cos (((n+2:ℕ):ℝ)*Real.arccos 0) = -Real.cos ((n:ℝ)*Real.arccos 0) := by
  rw [← cos_rec,Real.cos_arccos (by norm_num) (by norm_num)]
  ring

theorem zero_alternate (l : List ℤ) (n : ℕ) :
    cheb n (l.map decimal) 0 = decimal (alternate l)*Real.cos ((n:ℝ)*Real.arccos 0) +
      decimal (alternate l.tail)*Real.cos (((n+1:ℕ):ℝ)*Real.arccos 0) := by
  induction l using alternate.induct generalizing n with
  | case1 => simp [cheb,alternate,decimal]
  | case2 m => simp [cheb,alternate,decimal]
  | case3 m k l ih =>
    simp only [List.map_cons,List.tail_cons,cheb,ih (n+2)]
    have hd : ∀ (a : ℤ) (u : List ℤ), alternate (a::u)=a-alternate u.tail := by
      intro a u
      cases u <;> simp [alternate]
    rw [alternate,hd k,zero_rec n,show n+2+1=n+1+2 by omega,zero_rec (n+1)]
    unfold decimal
    push_cast
    ring

theorem at_anchor (l : List ℤ) :
    cheb 0 (l.map decimal) ((3.29462462351828166-3.29462462351828166)/0.004) =
      decimal (alternate l) := by
  rw [sub_self,zero_div,zero_alternate]
  simp [Real.cos_arccos]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRulePoly -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def complexPoly : ℕ → List ℝ → ℂ → ℂ
  | _, [], _ => 0
  | n, u::us, z => (u:ℂ)*chebT n z+complexPoly (n+1) us z

def coeffMass : ℕ → List ℝ → ℝ
  | _, [] => 0
  | n, u::us => |u| * 7.2^n + coeffMass (n+1) us

theorem poly_diff (us : List ℝ) (n : ℕ) : Differentiable ℂ (complexPoly n us) := by
  induction us generalizing n with
  | nil => exact differentiable_const _
  | cons u us ih =>
    exact ((differentiable_const _).mul (diff_basis n)).add (ih _)

theorem poly_size {z : ℂ} (hz : ‖z‖ ≤ 3.5) (us : List ℝ) (n : ℕ) :
    ‖complexPoly n us z‖ ≤ coeffMass n us := by
  induction us generalizing n with
  | nil => simp [complexPoly,coeffMass]
  | cons u us ih =>
    rw [complexPoly,coeffMass]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (basis_size hz _) (abs_nonneg _)) (ih _)

theorem poly_real (hx : x ∈ Icc (-1:ℝ) 1) (us : List ℝ) (n : ℕ) :
    complexPoly n us x = (cheb n us x:ℂ) := by
  induction us generalizing n with
  | nil => simp [complexPoly,cheb]
  | cons u us ih =>
    rw [complexPoly,cheb,ih,classical_basis hx]
    push_cast
    rfl

def boundedCoeffs : List ℝ → Prop
  | [] => True
  | u::us => |u|+size us < 65 ∧ coeffMass 1 us < 2

theorem small_real {us : List ℝ} (hu : boundedCoeffs us) (x : ℝ) :
    |cheb 0 us x| < 65 := by
  refine lt_of_le_of_lt (cheb_abs _ _ _) ?_
  cases us
  · norm_num [size]
  exact hu.1

theorem small_complex {us : List ℝ} (hu : boundedCoeffs us)
    {z : ℂ} (hz : ‖z‖ ≤ 3.5) :
    ‖complexPoly 0 us z‖ < 67 ∧ |(complexPoly 0 us z).im| < 2 := by
  cases us with
  | nil => norm_num [complexPoly]
  | cons u us =>
    have h0 : |u| < 65 := by
      have h1 := hu.1
      have h2 := (abs_nonneg _).trans (cheb_abs us 1 0)
      linarith
    have h1 := (poly_size hz us 1).trans_lt hu.2
    rw [complexPoly,chebT,mul_one]
    constructor
    · apply (norm_add_le _ _).trans_lt
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith
    rw [Complex.add_im,Complex.ofReal_im,zero_add]
    exact (Complex.abs_im_le_norm _).trans_lt h1

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleExact -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem moment_integral (i : ℕ) :
    (∫ x in (-1:ℝ)..1, x^i) = (residue i:ℝ) / (i+1:ℝ) := by
  rw [integral_pow,one_pow,pow_succ,residue]
  by_cases he : i%2=0
  · rw [if_pos he,Even.neg_one_pow (Nat.even_iff.mpr he)]
    norm_num
  rw [if_neg he,Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  norm_num

theorem moment_close (hi : i < 96) :
    |quadrature (fun x => x^i) - (∫ x in (-1:ℝ)..1, x^i)| < 1/10^76 := by
  have hp := scale_positive
  have h1 : (0:ℝ)<(i+1:ℝ)*(scale:ℝ)^(i+1) := by positivity
  rw [moment_integral,quadrature,moment_scale]
  have he : (totalPower i nodes:ℝ)/(scale:ℝ)^(i+1) - (residue i:ℝ)/(i+1:ℝ) =
      (((i:ℝ)+1)*(totalPower i nodes:ℝ)-(residue i:ℝ)*(scale:ℝ)^(i+1)) /
        (((i:ℝ)+1)*(scale:ℝ)^(i+1)) := by
    field_simp
  rw [he,abs_div,abs_of_pos h1,div_lt_div_iff₀ h1 (by positivity),one_mul]
  exact verified_moment hi

theorem total_weights : quadrature (fun _ => 1) < 2.01 := by
  have ht := moment_close (by decide : 0 < 96)
  rw [moment_integral] at ht
  norm_num [residue] at ht
  linarith only [(abs_lt.mp ht).2]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleLinear -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem rule_sub (xs : List Node) (f g : ℝ → ℝ) :
    applyTo xs (fun t => f t-g t) = applyTo xs f - applyTo xs g := by
  induction xs with
  | nil => simp [applyTo]
  | cons c cs ih => rw [applyTo,applyTo,applyTo,ih];ring

theorem rule_sum (xs : List Node) (s : Finset ℕ) (a : ℕ → ℝ) :
    applyTo xs (fun t => ∑ i ∈ s, a i*t^i) =
      ∑ i ∈ s, a i * applyTo xs (fun t => t^i) := by
  induction xs with
  | nil => simp [applyTo]
  | cons c cs ih =>
    simp only [applyTo,ih,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem rule_abs_aux (h : ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ B)
    {xs : List Node} (hs : ∀ c ∈ xs, c ∈ nodes) :
    |applyTo xs f| ≤ applyTo xs (fun _ => 1) * B := by
  induction xs with
  | nil => simp [applyTo]
  | cons c cs ih =>
    have he := proper (hs c List.mem_cons_self)
    have hw : 0 ≤ weight c := le_trans (by norm_num) he.2.1.le
    rw [applyTo,applyTo,mul_one,add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hw]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ he.1.le) hw)
      (ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)))

theorem rule_size (hb : 0 ≤ B) (h : ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ B) :
    |quadrature f| ≤ 2.01*B :=
  (rule_abs_aux h (fun _ he => he)).trans (mul_le_mul_of_nonneg_right total_weights.le hb)

theorem integral_size (h : ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ B) :
    |∫ t in (-1:ℝ)..1, f t| ≤ 2*B := by
  have hv : ∀ t ∈ uIoc (-1:ℝ) 1, ‖f t‖ ≤ B := by
    intro t ht
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact (Real.norm_eq_abs _).trans_le (h t (abs_le.mpr ⟨ht.1.le,ht.2⟩))
  simpa only [Real.norm_eq_abs,show |(1:ℝ) - -1|=2 by norm_num,mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hv

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleError -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def error (B : ℝ) := B * (2/10^76 + 6 * (2/7)^96)

theorem partial_rule {a : ℕ → ℝ} (hb : 0 ≤ B) (h : ∀ i, |a i| ≤ decay B i) :
    |quadrature (pieceSum a) - (∫ x in (-1:ℝ)..1, pieceSum a x)| ≤ 2*B * (1/10^76) := by
  have ht : ∀ i ∈ Finset.range 96, IntervalIntegrable (fun t : ℝ => a i*t^i) volume (-1) 1 :=
    fun _ _ => (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  unfold quadrature pieceSum
  rw [rule_sum,intervalIntegral.integral_finsetSum ht,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (coefficient_sum hb h) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [intervalIntegral.integral_const_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (moment_close (Finset.mem_range.mp hi)).le (abs_nonneg _)

theorem analytic_rule {a : ℕ → ℝ} (hb : 0 ≤ B) (h : ∀ i, |a i| ≤ decay B i)
    (hc : IntervalIntegrable f volume (-1) 1)
    (hf : ∀ x : ℝ, |x| ≤ 1 → HasSum (fun i => a i*x^i) (f x)) :
    |quadrature f - (∫ x in (-1:ℝ)..1, f x)| ≤ error B := by
  let E := 1.4*decay B 96
  have hp : 0 ≤ E := by unfold E decay;positivity
  have hr : ∀ x : ℝ, |x| ≤ 1 → |f x-pieceSum a x| ≤ E :=
    fun x hx => series_tail h hx (hf _ hx)
  have h1 := rule_size hp hr
  have h2 := integral_size hr
  rw [quadrature,rule_sub,← quadrature] at h1
  rw [intervalIntegral.integral_sub hc ((sum_continuous _).intervalIntegrable _ _)] at h2
  have h3 := partial_rule hb h
  have hh : 2.01*E+2*E+2*B * (1/10^76) ≤ error B := by
    unfold E error decay
    norm_num
    linarith
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hh]

def realSlice (F : ℂ → ℂ) (x : ℝ) := (F x).re

theorem disk_rule {F : ℂ → ℂ} (hb : 0 ≤ B) (hd : Differentiable ℂ F)
    (h : ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖F z‖ ≤ B) :
    |quadrature (realSlice F) - (∫ t in (-1:ℝ)..1, realSlice F t)| ≤ error B := by
  have hc : Continuous (realSlice F) :=
    Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
  exact analytic_rule hb (cauchy_major h) (hc.intervalIntegrable _ _)
    (fun _ hx => real_series hd.differentiableOn hx)

theorem all_cell_error : 18*error (4*10^9) < 3/10^41 := by
  norm_num [error]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleCell -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def center (c : Piece) := (c.1+c.2.1)/2
def half (c : Piece) := (c.2.1-c.1)/2
def stretch (c : Piece) (z : ℂ) := (center c:ℂ) + half c*z
def position (c : Piece) (t : ℝ) := center c + half c*t
def signal (c : Piece) (t : ℝ) := cheb 0 c.2.2 t

def ValidCell (c : Piece) :=
  |center c| ≤ 70.5 ∧ 1.5 < half c ∧ half c < 6.5 ∧ boundedCoeffs c.2.2

variable {c : Piece} {z : ℂ}

theorem inside_disk (hc : ValidCell c) (hz : ‖z‖ ≤ 3.5) :
    ‖stretch c z‖ ≤ 94 ∧ |(stretch c z).im| ≤ 22.75 := by
  obtain ⟨ha,hb,hd,_⟩ := hc
  have hh : 0 < half c := by linarith
  have h1 := mul_le_mul hd.le hz (norm_nonneg _) (by norm_num)
  constructor
  · unfold stretch
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hh]
    linarith only [ha,h1]
  have hi := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hh.le
  simp only [stretch,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,zero_add,abs_mul,abs_of_pos hh]
  linarith only [hi,h1]

def integrand (c : Piece) (f : ℝ → ℝ) (z : ℂ) :=
  ((half c:ℂ)*sourceC (stretch c z))*channelC f (stretch c z) (complexPoly 0 c.2.2 z)

theorem cell_entire (c : Piece) (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) :
    Differentiable ℂ (integrand c f) := by
  have h1 := risk_entire hm hf
  have h2 := poly_diff c.2.2 0
  unfold integrand channelC sourceC stretch
  fun_prop

theorem bound_cell (hc : ValidCell c) (hf : ∀ t, |f t| ≤ 65) (hz : ‖z‖ ≤ 3.5) :
    ‖integrand c f z‖ ≤ 4*10^9 := by
  obtain ⟨ha,hb⟩ := inside_disk hc hz
  obtain ⟨h1,h2⟩ := small_complex hc.2.2.2 hz
  rw [integrand,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hs : |half c| ≤ 6.5 := abs_le.mpr ⟨by linarith [hc.2.1],hc.2.2.1.le⟩
  have hu := mul_le_mul hs (gaussian_norm hb) (norm_nonneg _) (by norm_num)
  exact (mul_le_mul hu (channel_norm hf ha h1.le h2.le) (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem rule_cell (hc : ValidCell c) (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) :
    |quadrature (realSlice (integrand c f)) -
      (∫ t in (-1:ℝ)..1, realSlice (integrand c f) t)| ≤ error (4*10^9) :=
  disk_rule (by norm_num) (cell_entire c hm hf) (fun _ => bound_cell hc hf)

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleBinary -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

def eval43 (a : ℤ) := (stage a 43).1*(S:ℤ)/(stage a 43).2

def iterateSq (a : ℤ) : ℕ → ℤ
  | 0 => a
  | k+1 => let u := iterateSq a k
           u*u/(S:ℤ)

def expLo (x : ℝ) := iterateSq (eval43 (round (x/1024))) 10

theorem floor_divided {a b : ℤ} (hb : 0 < b) :
    ⌊(a:ℝ)/(b:ℝ)⌋ = a/b := by
  have hp : (0:ℝ)<b := Int.cast_pos.mpr hb
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',by exact_mod_cast Int.lt_ediv_add_one_mul_self a hb⟩

theorem eval_exact (a : ℤ) :
    eval43 a = round (partialSum (cents a) 44) := by
  rw [round,horner_exact,ratio,div_mul_eq_mul_div]
  have he : ((stage a 43).1:ℝ)*(S:ℝ)=(((stage a 43).1*(S:ℤ):ℤ):ℝ) := by push_cast;rfl
  rw [he,floor_divided (stage_pos a le_rfl)]
  rfl

theorem fixed_product (u v : ℤ) :
    cents (u*v/(S:ℤ))=snapped (cents u*cents v) := by
  have hs := positive
  have he : cents u*cents v*S = ((u*v:ℤ):ℝ)/((S:ℤ):ℝ) := by
    unfold cents;push_cast;field_simp
  rw [snapped,round,he,floor_divided (by norm_num [S] : 0 < (S:ℤ))]

theorem square_formula (a : ℤ) (j : ℕ) :
    cents (iterateSq a (j+1))=snapped ((cents (iterateSq a j))^2) := by
  rw [iterateSq,pow_two,fixed_product]

theorem fixed_base (hx : -200 ≤ x) (hu : x ≤ 0) :
    |snapped (x/1024)| ≤ 0.2 ∧ snapped (x/1024) ≤ x/1024 := by
  obtain ⟨h1,h2⟩ := round_interval (x/1024)
  exact ⟨abs_le.mpr ⟨by linarith only [h2,hx,unit_small], by linarith only [h1,hu]⟩,h1⟩

theorem exp_move (hy : y ≤ x) (hx : x ≤ 0) :
    exp x - exp y ≤ x-y := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,show x+(y-x)=y by ring] at he
  nlinarith only [he,mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hx) (sub_nonneg.mpr hy)]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleSquaring -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

theorem fixed_start (hx : -200 ≤ x) (hu : x ≤ 0) :
    let a := cents (eval43 (round (x/1024)))
    0 ≤ a ∧ a ≤ exp (x/1024) ∧ exp (x/1024)-a ≤ 3*unitErr := by
  let z := snapped (x/1024)
  obtain ⟨h1,h2⟩ := fixed_base hx hu
  have h3 : exp z ≤ exp (x/1024) := Real.exp_le_exp.mpr h2
  have h4 := exp_move h2 (by linarith)
  have h5 := (round_interval (x/1024)).2
  have hl : partialSum z 44 ≤ exp z := exp_43_lo (h1.trans (by norm_num))
  have hh : exp z < partialSum z 44+unitErr := exp_43_hi h1
  have hq : 0 ≤ partialSum z 44 := by
    have hb : -0.2 ≤ z := (abs_le.mp h1).1
    linarith only [Real.add_one_le_exp z,hb,hh,unit_small]
  obtain ⟨hs,hs'⟩ := round_interval (partialSum z 44)
  rw [eval_exact]
  change 0 ≤ snapped (partialSum z 44) ∧ snapped (partialSum z 44) ≤ exp (x/1024) ∧
    exp (x/1024)-snapped (partialSum z 44) ≤ 3*unitErr
  refine ⟨round_pos hq,hs.trans (hl.trans h3),?_⟩
  change exp (x/1024) - exp z ≤ x/1024-z at h4
  change x/1024 < z+unitErr at h5
  linarith only [h4,h5,hh,hs']

theorem square_loss (h1 : 0 ≤ x) (h2 : x ≤ y) (h3 : y ≤ 1) :
    0 ≤ snapped (x^2) ∧ snapped (x^2) ≤ y^2 ∧
    y^2-snapped (x^2) ≤ 2*(y-x)+unitErr := by
  obtain ⟨h4,h5⟩ := round_interval (x^2)
  refine ⟨round_pos (sq_nonneg _),h4.trans (pow_le_pow_left₀ h1 h2 _),?_⟩
  nlinarith only [h5,mul_le_mul_of_nonneg_right (show y+x ≤ 2 by linarith) (sub_nonneg.mpr h2)]

theorem square_iter {a : ℤ} (h1 : 0 ≤ cents a) (h2 : cents a ≤ y) (h3 : y ≤ 1)
    (h4 : y-cents a ≤ 3*unitErr) (n : ℕ) :
    0 ≤ cents (iterateSq a n) ∧ cents (iterateSq a n) ≤ y^(2^n) ∧
    y^(2^n)-cents (iterateSq a n) ≤ (4*(2:ℝ)^n-1)*unitErr := by
  induction n with
  | zero => simp only [iterateSq,pow_zero,pow_one];exact ⟨h1,h2,by linarith⟩
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := square_loss ih.1 ih.2.1 (pow_le_one₀ (h1.trans h2) h3)
    rw [square_formula,pow_succ (2:ℕ),pow_mul,pow_succ (2:ℝ)]
    exact ⟨ha,hb,by linarith only [hc,ih.2.2]⟩

theorem lower_exponential (hx : -200 ≤ x) (hu : x ≤ 0) :
    0 ≤ cents (expLo x) ∧ cents (expLo x) ≤ exp x ∧
    exp x - cents (expLo x) < 10000*unitErr := by
  obtain ⟨h1,h2,h3⟩ := fixed_start hx hu
  have hh := square_iter h1 h2 (Real.exp_le_one_iff.mpr (by linarith)) h3 10
  rw [← Real.exp_nat_mul,show ((↑(2^10:ℕ)):ℝ)*(x/1024) = x by norm_num;ring] at hh
  exact ⟨hh.1,hh.2.1,lt_of_le_of_lt hh.2.2
    (mul_lt_mul_of_pos_right (by norm_num) unit_positive)⟩

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleNode -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers Central

def loc (c : Piece) (n : Node) := position c (abscissa n)
def out (c : Piece) (n : Node) := signal c (abscissa n)
def qty (c : Piece) (n : Node) := weight n * half c * dens classical (loc c n)
def raw (a x : ℝ) := a*((C:ℝ)/S)*cents (expLo (-x^2/50))
def fixedQty (c : Piece) (n : Node) := round (raw (weight n*half c/5) (loc c n))

variable {c : Piece} {d : Node}

theorem fixed_mass (c : Piece) (d : Node) :
    fixedQty c d = ⌊weight d * (c.2.1-c.1) * C *
      (expLo (-(loc c d)^2/50):ℝ)/(10*S)⌋ := by
  unfold fixedQty round raw half cents
  congr 1
  have hs := positive
  field_simp
  ring

theorem loc_le (hc : ValidCell c) (hd : d ∈ nodes) : |loc c d| ≤ 94 := by
  have hh : 0 < half c := by linarith [hc.2.1]
  unfold loc position
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hh]
  have hu := mul_le_of_le_one_right hh.le (proper hd).1.le
  linarith only [hu,hc.1,hc.2.2.1]

theorem mass_coeff (hc : ValidCell c) (hd : d ∈ nodes) :
    0 ≤ weight d*half c/5 ∧ weight d*half c/5 ≤ 1.3 := by
  obtain ⟨_,h1,h2⟩ := proper hd
  have hh : 0 ≤ half c := by linarith [hc.2.1]
  have hw : 0 ≤ weight d := by linarith
  exact ⟨by positivity,by linarith only [mul_le_of_le_one_left hh h2.le,hc.2.2.1]⟩

theorem raw_bound (ha : 0 ≤ a) (hb : a ≤ 1.3) (hx : |x| ≤ 94) :
    0 ≤ raw a x ∧ raw a x ≤ a*unitFactor*exp (-x^2/50) ∧
    a*unitFactor*exp (-x^2/50)-raw a x ≤ 10000*unitErr := by
  obtain ⟨hc,hu,hv⟩ := precise_constant
  have hn : -x^2/50 ≤ 0 := by nlinarith [sq_nonneg x]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  obtain ⟨h0,h1,h2⟩ := lower_exponential (by linarith only [hh] : -200 ≤ -x^2/50) hn
  have hf : 0 ≤ unitFactor := hc.trans hu
  have hp := unit_positive
  unfold raw
  refine ⟨mul_nonneg (mul_nonneg ha hc) h0,mul_le_mul (mul_le_mul_of_nonneg_left hu ha) h1 h0 (mul_nonneg ha hf),?_⟩
  have h3 := mul_le_mul (sub_le_iff_le_add'.mpr hv) (Real.exp_le_one_iff.mpr hn)
    (Real.exp_pos _).le (by positivity)
  have h4 := mul_le_mul (hu.trans Local.Low.GridBound.unit_upper) h2.le
    (sub_nonneg.mpr h1) (by norm_num)
  have h5 : unitFactor*exp (-x^2/50)-(C:ℝ)/S*cents (expLo (-x^2/50)) ≤ 4000*unitErr := by
    linarith only [h3,h4,hp]
  linarith only [mul_le_mul_of_nonneg_left h5 ha,mul_le_mul_of_nonneg_right hb hp.le,hp]

end Wits.Gaussian.Reference.Rule
end
end
