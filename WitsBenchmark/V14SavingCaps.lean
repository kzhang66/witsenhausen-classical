/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingKnot
public import Wits.BoxActual
public import Wits.BoxMoment
public import WitsBenchmark.V14SavingFirstGrid
public import WitsBenchmark.PracRebase

public import WitsBenchmark.V14SavingCone_M
public import Wits.BoxConclusions
public import Wits.V11SwapAverage

public import WitsBenchmark.V13ActTriangle_T_M

public import Wits.BoxMoment
public import WitsBenchmark.V14SavingRows


public import WitsBenchmark.V14AdjacentTrace_M
public import WitsBenchmark.PracWayTransport

public import WitsBenchmark.V14GeoArithmetic_M




/- Source module: V14SavingInteger -/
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

variable {i j k i' j' m n L H : ℕ} {B : ℕ → ℤ}

def score (B : ℕ → ℤ) (i j : ℕ) : ℤ := (j+1:ℤ)*i*40000-B j

theorem scale_score (B : ℕ → ℤ) (i j : ℕ) :
    (score B i j:ℝ)/10^9 = 0.08*knot i*step (j+1)-(B j:ℝ)/10^9 := by
  unfold score knot step
  push_cast
  ring

theorem below53 (hi : i ≤ 320) (hj : j < 800) (h : 0 ≤ B j) (h' : B j < 10^12) :
    |score B i j| < 2^53 := by
  have h₁ : (j+1:ℤ)*i ≤ 800*320 :=
    mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
  have h₂ : 0 ≤ (j+1:ℤ)*i := by positivity
  rw [abs_lt,score]
  omega

def Best (B : ℕ → ℤ) (i j L H : ℕ) : Prop :=
  L ≤ j ∧ j ≤ H ∧ ∀ k, L ≤ k → k ≤ H → score B i k ≤ score B i j

def Leftmost (B : ℕ → ℤ) (i j L H : ℕ) : Prop :=
  Best B i j L H ∧ ∀ k, L ≤ k → k < j → score B i k < score B i j

def scan (B : ℕ → ℤ) (i L : ℕ) : ℕ → ℕ
  | 0 => L
  | n+1 =>
    let j := scan B i L n
    if score B i j < score B i (L+n+1) then L+n+1 else j

theorem scanning (B : ℕ → ℤ) (i L : ℕ) (n : ℕ) :
    Leftmost B i (scan B i L n) L (L+n) := by
  induction n with
  | zero =>
    rw [scan,add_zero]
    exact ⟨⟨le_rfl,le_rfl,by intro k h h';rw [le_antisymm h' h]⟩,by intros;omega⟩
  | succ n ih =>
    obtain ⟨⟨hl,hu,hmax⟩,ht⟩ := ih
    rw [scan]
    split_ifs with h
    · refine ⟨⟨by omega,by omega,?_⟩,?_⟩
      · intro k hk hk'
        by_cases he : k = L+n+1
        · rw [he]
        exact (hmax k hk (by omega)).trans h.le
      · exact fun k hk hk' => (hmax k hk (by omega)).trans_lt h
    refine ⟨⟨hl,by omega,?_⟩,ht⟩
    intro k hk hk'
    by_cases he : k = L+n+1
    · rw [he];exact le_of_not_gt h
    exact hmax k hk (by omega)

theorem increasing_index (hi : i < i') (hj : Best B i j L H) (hj' : Best B i' j' L H) :
    j ≤ j' := by
  by_contra! hh
  have h₁ := hj.2.2 j' hj'.1 hj'.2.1
  have h₂ := hj'.2.2 j hj.1 hj.2.1
  unfold score at h₁ h₂
  have hp := mul_pos (show 0 < (j:ℤ)-j' by omega) (show 0 < (i':ℤ)-i by omega)
  linarith only [h₁,h₂,hp]

theorem left_unique (hj : Leftmost B i j L H) (hj' : Leftmost B i j' L H) : j=j' := by
  rcases lt_trichotomy j j' with h|h|h
  · exact False.elim ((not_lt_of_ge (hj.1.2.2 _ hj'.1.1 hj'.1.2.1)) (hj'.2 _ hj.1.1 h))
  · exact h
  exact False.elim ((not_lt_of_ge (hj'.1.2.2 _ hj.1.1 hj.1.2.1)) (hj.2 _ hj'.1.1 h))

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingBisect -/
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

variable {i j k i' j' n L H : ℕ} {B : ℕ → ℤ}

def pick (B : ℕ → ℤ) (i : ℕ) := scan B i 0 799
theorem global_best (B : ℕ → ℤ) (i : ℕ) : Leftmost B i (pick B i) 0 799 :=
  scanning B i 0 799

theorem pick_order (B : ℕ → ℤ) : Monotone (pick B) := by
  intro x y h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact increasing_index h (global_best B x).1 (global_best B y).1

theorem subset_scan (hj : L ≤ pick B i) (hh : pick B i ≤ H) (hu : H ≤ 799) :
    scan B i L (H-L) = pick B i := by
  have he := scanning B i L (H-L)
  rw [Nat.add_sub_of_le (hj.trans hh)] at he
  exact left_unique he ⟨⟨hj,hh,fun k _ h => (global_best B i).1.2.2 k (Nat.zero_le _) (h.trans hu)⟩,
    fun k _ h => (global_best B i).2 k (Nat.zero_le _) h⟩

/-- The source interval is half-open. The candidate column interval is closed. -/
def bisect (B : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_,_ => 0
  | n+1,a,b,l,h,i =>
    let m := (a+b-1)/2
    let j := scan B m l (h-l)
    if i=m then j else if i<m then bisect B n a m l j i else bisect B n (m+1) b j h i

theorem bisection_exact (B : ℕ → ℤ) {a b : ℕ} (hi : a ≤ i) (hi' : i < b)
    (hh : H ≤ 799) (hc : ∀ k, a ≤ k → k < b → L ≤ pick B k ∧ pick B k ≤ H)
    (hn : b-a ≤ n) : bisect B n a b L H i = pick B i := by
  induction n generalizing a b L H with
  | zero => omega
  | succ n ih =>
    let m := (a+b-1)/2
    have ma : a ≤ m := by unfold m;omega
    have mb : m < b := by unfold m;omega
    obtain ⟨h₁,h₂⟩ := hc m ma mb
    rw [bisect]
    rw [subset_scan h₁ h₂ hh]
    split_ifs with h h'
    · exact congrArg (pick B) h.symm
    · refine ih hi h' (h₂.trans hh) ?_ (by omega)
      intro k hk hk'
      exact ⟨(hc k hk (hk'.trans mb)).1,pick_order B hk'.le⟩
    · refine ih (by omega) hi' hh ?_ (by omega)
      intro k hk hk'
      exact ⟨pick_order B (show m ≤ k by omega),(hc k (by omega) hk').2⟩

theorem exact_integer (B : ℕ → ℤ) (hi : i ≤ 320) :
    Leftmost B i (bisect B 321 0 321 0 799 i) 0 799 := by
  have hc (k : ℕ) (_ : 0 ≤ k) (_ : k < 321) :=
    And.intro (global_best B k).1.1 (global_best B k).1.2.1
  rw [bisection_exact B (Nat.zero_le i) (by omega : i < 321) le_rfl hc le_rfl]
  exact global_best B i

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingKnotCode -/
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

def winningScore (B : ℕ → ℤ) (i : ℕ) :=
  max 0 (score B i (bisect B 321 0 321 0 799 i))

theorem price_to_integer {B : ℕ → ℤ} {i j : ℕ} (hi : i ≤ 320) (hj : j < 800) :
    0.08*knot i*step (j+1)-(B j:ℝ)/10^9 ≤ (winningScore B i : ℝ)/10^9 := by
  rw [←scale_score]
  have h := (exact_integer B hi).1.2.2 j (Nat.zero_le _) (by omega)
  have hh : score B i j ≤ winningScore B i := h.trans (le_max_right _ _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem price_to_knot {i : ℕ} (hi : i ≤ 320) (B : ℕ → ℤ)
    (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u)
    (hf : ∀ x, 0 ≤ f x) (hd : d ≤ u-r) (hv : f u ≤ V)
    (hB : ∀ j < 800, ∀ e ∈ Icc (step j) (step (j+1)), (B j:ℝ)/10^9 ≤ C f r u e) :
    A f T r u (knot i) ≤ max ((winningScore B i:ℝ)/10^9) (far V d (knot i)) := by
  refine knot_bound ht hu hf hd hv (by unfold knot;positivity) (fun j => (B j:ℝ)/10^9)
    hB (fun j hj => (price_to_integer hi hj).trans (le_max_left _ _)) (le_max_right _ _)

theorem price_to_slope {i j : ℕ} (hj : 2*i ≤ j) (hd : (j:ℝ)/40 ≤ u-r) (hw : 0 ≤ w)
    (ha : ∀ s ∈ Icc (0:ℝ) (u-r+w), A f T r u s ≤ 0.04*0.087*s^2) :
    A f T r u (knot i) ≤ 0.04*0.087*(knot i)^2 := by
  have hh : 2*(i:ℝ) ≤ j := by exact_mod_cast hj
  apply ha
  unfold knot
  exact ⟨by positivity,by linarith⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingRowLower -/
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

def harmonicCell (v d t : ℝ) (j : ℕ) :=
  ((step j)^2*shortSum (step (j+1)) t-v)/t-v+0.04*step j*(2*d+step j)

def savedLower (v d t : ℝ) (j : ℕ) :=
  max (harmonicCell v d t j)
    (if j < 194 then max 0 (firstGrid v d (step j) (step (j+1))) else 0)

theorem c_grid (ht : T ∈ p.canonical)
    (ho : Wits.Opt 0.04 (R (p.fit T)) r u)
    (hv : R (p.fit T) u ≤ v) (hd : 0 ≤ d) (hD : d ≤ u-r) (h : 0 < t)
    (j : ℕ) (he : e ∈ Icc (step j) (step (j+1))) :
    savedLower v d t j ≤ C (R (p.fit T)) r u e := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  obtain ⟨K,hK,hg⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |p.fit T y| ≤ 2*|y|+K :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  have ha : 0 ≤ step j := by unfold step; positivity
  refine max_le ?_ ?_
  · have hm := binary_grid hc hK hg h ha he.1 he.2 hv
    have hl := mul_le_mul he.1 (show 2*d+step j ≤ 2*(u-r)+e from by linarith only [hD,he.1])
      (by linarith only [hd,ha]) (ha.trans he.1)
    unfold harmonicCell C
    linarith only [hl,hm,hv]
  split_ifs with hj
  · have hu : step (j+1) ≤ 1.94 := by
      have hm : (j:ℝ)+1 ≤ 194 := by exact_mod_cast hj
      unfold step
      push_cast
      linarith only [hm]
    exact lower_grid (actual ht) ho hv hd hD ha he.1 he.2 hu
  exact C_sign ho e

theorem integer_lower (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ho : Wits.Opt 0.04 (R (p.fit T)) r u)
    (hv : R (p.fit T) u ≤ v) (hd : 0 ≤ d) (hD : d ≤ u-r)
    (B : ℕ → ℤ) (hB : ∀ j < 800, ∃ t > 0, (B j:ℝ)/10^9 ≤ savedLower v d t j)
    {i : ℕ} (hi : i ≤ 320) :
    A (R (p.fit T)) T r u (knot i) ≤ max ((winningScore B i:ℝ)/10^9) (far v d (knot i)) := by
  have hx := (Remote.canonical_policy ht).opt
  rw [hk] at hx
  apply price_to_knot hi B hx ho (R_nn _) hD hv
  intro j hj e he
  obtain ⟨t,hp,hg⟩ := hB j hj
  exact hg.trans (c_grid ht ho hv hd hD hp j he)

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingCharge -/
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

def ratio (t z : ℝ) := exp (t*z-t^2/2)
def charge (f : ℝ → ℝ) (g l t z : ℝ) := bill (f z) g l (ratio t z) t

theorem phi_shift (u z : ℝ) : φ u (u+z) = φ 0 z := by
  simp [φ,gaussianPDFReal]

theorem phi_step (u z t : ℝ) : φ (u+t) (u+z) = φ 0 z * ratio t z := by
  simp only [φ,normalize,W,ratio,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem ratio_mono (ht : 0 ≤ t) : Monotone (ratio t) := by
  intro x y h
  exact Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left h ht) _)

theorem upper_charge (hf : ∀ z, 0 < f z) (hm : Antitone f)
    (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) :
    ∃ C : ℝ, ∀ z, |charge f g l t z| ≤ C := by
  let c := (Real.log (l/2)+t^2/2)/t
  have hc : ratio t c = l/2 := by
    unfold ratio c
    rw [mul_div_cancel₀ _ ht.ne',add_sub_cancel_right,Real.exp_log (by positivity)]
  let B := f c*(2*t+t^2/g)+1/l*(f c)^2
  refine ⟨max (l*t^2) B,fun z => ?_⟩
  have hb : 0 < ratio t z := Real.exp_pos _
  unfold charge
  rw [abs_of_nonneg (bill_sign (hf z).le hb hl ht.le hg)]
  rcases le_total z c with h|h
  · have hb' := (ratio_mono ht.le h).trans_eq hc
    have hd : ratio t z < l := by linarith only [hl,hb']
    rw [bill,if_pos hd]
    refine (min_le_right _ _).trans (le_max_of_le_left ?_)
    rw [quadraticBill,div_le_iff₀ (sub_pos.mpr hd)]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ l*t^2)
      (show 0 ≤ l-2*ratio t z by linarith only [hb'])]
  apply le_max_of_le_right
  refine le_trans (show bill (f z) g l (ratio t z) t ≤ linearBill (f z) g l (ratio t z) t by
    unfold bill; split_ifs; exact min_le_left _ _;exact le_rfl) ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (hm h) (by positivity))
    (mul_le_mul (max_le (sub_le_self _ (by positivity)) (by positivity))
      (pow_le_pow_left₀ (hf z).le (hm h) 2) (sq_nonneg _) (by positivity))

theorem charge_int (hf : ∀ z, 0 < f z) (hm : Antitone f)
    (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) :
    Integrable (fun z => φ 0 z * charge f g l t z) := by
  obtain ⟨C,hC⟩ := upper_charge hf hm ht hl hg
  have hm₁ : Measurable (ratio t) := by unfold ratio; fun_prop
  have hm₂ := hm.measurable
  have hm₃ : Measurable (charge f g l t) := by
    unfold charge bill
    apply Measurable.ite (measurableSet_lt hm₁ measurable_const)
    · unfold linearBill quadraticBill; fun_prop
    · unfold linearBill; fun_prop
  apply ((integrable_gaussianPDFReal 0 1).mul_const C).mono'
  · exact ((show Continuous (φ 0) by unfold φ gaussianPDFReal;fun_prop).measurable.mul
      hm₃).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (phi_pos _ _)]
  exact mul_le_mul_of_nonneg_left (hC z) (phi_pos _ _).le

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingWLeft_M -/
@[expose] public section

/-! ### V14SavingWLeft -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem left_payment (ht : 0 < t) (hl : exp (-2.74*t) < l) (hl₁ : l ≤ 1) (hz : z ≤ -5) :
    ratio t z < l ∧ quadraticBill l (ratio t z) t ≤ t/(5-2.74) ∧
      t/(5-2.74) < 0.45*t := by
  have hb : 0 < ratio t z := Real.exp_pos _
  have h₁ : ratio t z*exp ((5-2.74)*t) < l := by
    rw [ratio,←Real.exp_add]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hz ht.le])) hl
  have h₃ : 1+(5-2.74)*t ≤ exp ((5-2.74)*t) := by
    simpa only [add_comm] using Real.add_one_le_exp ((5-2.74)*t)
  have h₄ := (mul_le_mul_of_nonneg_left h₃ hb.le).trans_lt h₁
  have h₅ : ratio t z < l := by nlinarith only [h₄,mul_pos hb ht]
  refine ⟨h₅,?_,(div_lt_iff₀ (by norm_num : (0:ℝ)<5-2.74)).mpr (by linarith)⟩
  unfold quadraticBill
  rw [div_le_div_iff₀ (sub_pos.mpr h₅) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_left h₄.le ht.le,
    mul_nonneg (sub_nonneg.mpr hl₁) (show 0 ≤ ratio t z*t^2 by positivity)]

theorem left_charge (ht : 0 < t) (hl : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (hz : z ≤ -5) (f : ℝ → ℝ) (g : ℝ) : charge f g l t z < 0.45*t := by
  obtain ⟨h₁,h₂,h₃⟩ := left_payment ht hl hl₁ hz
  rw [charge,bill,if_pos h₁]
  exact (min_le_right _ _).trans_lt (h₂.trans_lt h₃)

end Wits.Gaussian.V14.Saving
end
end

/-! ### V14SavingWRight -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem exp_twenty : 10.4*3.01*exp (-3.5*5.8) < 0.000001 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 20
  rw [← Real.exp_nat_mul] at h
  have hl := h.trans (Real.exp_le_exp.mpr (by norm_num : (↑(20:ℕ):ℝ)*1 ≤ 3.5*5.8))
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  norm_num at hl
  linarith only [hl]

theorem last_trial (hg : 3.5 ≤ g) (hg' : g ≤ 10.4) (ha : 0 < a) (ha' : a ≤ 3.01)
    (hx : x ≤ -0.8) (hb : f 5 ≤ g*a*exp (-g*(5-x))) :
    f 5 ≤ 10.4*3.01*exp (-3.5*5.8) := by
  have h : 0 < g := by linarith
  refine hb.trans (mul_le_mul (mul_le_mul hg' ha' ha.le (by norm_num)) ?_
    (Real.exp_pos _).le (by norm_num))
  exact Real.exp_le_exp.mpr (by nlinarith only [hg,hx,mul_nonneg h.le (show 0 ≤ -0.8-x by linarith only [hx])])

theorem bill_linear (a g l b t : ℝ) : bill a g l b t ≤ linearBill a g l b t := by
  unfold bill
  split_ifs
  · exact min_le_left _ _
  exact le_rfl

theorem right_charge (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l) (hz : 5 ≤ z)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) : charge f g l t z < 0.01*t := by
  have h := (hm hz).trans (hb.trans exp_twenty.le)
  have h₁ : t^2/g ≤ t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h₂ : max (1/l-1/ratio t z) 0 ≤ 16 := by
    have h₃ : 0 < ratio t z := Real.exp_pos _
    exact max_le ((sub_le_self _ (by positivity)).trans
      ((div_le_iff₀ (by linarith : 0 < l)).mpr (by linarith))) (by norm_num)
  apply lt_of_le_of_lt (bill_linear _ _ _ _ _)
  unfold linearBill
  have h₄ := mul_le_mul_of_nonneg_left h₁ (hf z).le
  have h₅ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (f z))
  have h₆ := pow_le_pow_left₀ (hf z).le h 2
  linarith only [ht,h₄,h₅,h₆,mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ t)]

end Wits.Gaussian.V14.Saving
end
end
end

/- Source module: V14SavingWTail -/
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

theorem exp_twelve : exp (-(5^2/2)) ≤ 4/10^6 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (by linarith only [Real.exp_one_gt_d9] : 2.718 ≤ exp 1) 12
  rw [← Real.exp_nat_mul] at h
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hh' : 1.64 ≤ exp 0.5 := by linarith only [hh]
  have hl := mul_le_mul h hh' (by norm_num) (Real.exp_pos _).le
  rw [←Real.exp_add] at hl
  rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
  norm_num at hl ⊢
  linarith only [hl]

theorem tail_prob : (∫ z in Ioi (5:ℝ), φ 0 z) ≤ 2/10^6 ∧
    (∫ z in Iic (-5:ℝ), φ 0 z) ≤ 2/10^6 := by
  have h₁ := (Resolution.tail_integral 5 0).2
  have h₂ := (Resolution.tail_integral (-5) 0).2
  rw [sub_zero, integral_Ici_eq_integral_Ioi] at h₁
  rw [sub_zero, integral_Ici_eq_integral_Ioi,TableBound.Q_neg] at h₂
  have h₃ := integral_add_compl (measurableSet_Iic (a:=(-5:ℝ))) (integrable_gaussianPDFReal 0 1)
  rw [compl_Iic,integral_gaussianPDFReal_eq_one _ one_ne_zero,h₂] at h₃
  have h₄ := Resolution.tail_half (show (0:ℝ) ≤ 5 by norm_num)
  unfold φ
  constructor <;> linarith only [h₁,h₃,h₄,exp_twelve]

theorem side_integral {B : Set ℝ} {F : ℝ → ℝ} (hB : MeasurableSet B)
    (hi : Integrable (fun z => φ 0 z * F z)) (hs : ∀ z ∈ B, F z ≤ a)
    (ha : 0 ≤ a) (hb : (∫ z in B, φ 0 z) ≤ 2/10^6) :
    (∫ z in B, φ 0 z * F z) ≤ (2/10^6)*a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb ha)
  rw [←integral_mul_const]
  apply setIntegral_mono_on hi.integrableOn
    (((integrable_gaussianPDFReal 0 1).mul_const a).integrableOn) hB
  exact fun z hz => mul_le_mul_of_nonneg_left (hs z hz) (phi_pos _ _).le

theorem W_tail (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) :
    (∫ z, φ 0 z * charge f g l t z) <
    (∫ z in Ioc (-5:ℝ) 5, φ 0 z * charge f g l t z) + 1/10^6*t := by
  have ht₀ : 0 < t := by linarith
  have hi := charge_int hf hm ht₀ (by linarith : 0 < l) (by linarith : 0 < g)
  have h₁ := side_integral measurableSet_Iic hi (fun z hz => (left_charge ht₀ h₀ hl₁ hz f g).le)
    (by positivity) tail_prob.2
  have h₂ := side_integral measurableSet_Ioi hi
    (fun z hz => (right_charge hm hf hg ht ht' hl (mem_Ioi.mp hz).le hb).le)
    (by positivity) tail_prob.1
  have hd : Disjoint (Iic (-5:ℝ)) (Ioi 5) := disjoint_left.mpr
    (fun _ h g => not_lt_of_ge ((mem_Iic.mp h).trans (by norm_num)) (mem_Ioi.mp g))
  rw [← integral_add_compl (show MeasurableSet (Ioc (-5:ℝ) 5) from measurableSet_Ioc) hi,
    compl_Ioc,setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn]
  linarith only [h₁,h₂,ht₀]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingWCell -/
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

theorem linear_mono (ha : 0 ≤ a) (hx : a ≤ x) (hb : 0 < b) (hy : b ≤ y)
    (hg : 0 < g) (ht : 0 ≤ t) (l : ℝ) :
    linearBill a g l b t ≤ linearBill x g l y t := by
  apply add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
  exact mul_le_mul (max_le_max (sub_le_sub_left (one_div_le_one_div_of_le hb hy) (1/l)) le_rfl)
    (pow_le_pow_left₀ ha hx _) (sq_nonneg _) (le_max_right _ _)

theorem quadratic_mono (hb : 0 < b) (hy : b ≤ y) (hl : y < l) (t : ℝ) :
    quadraticBill l b t ≤ quadraticBill l y t := by
  have hl' := hb.trans_le (hy.trans hl.le)
  unfold quadraticBill
  have := hb.trans_le hy
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy hl'.le) (sq_nonneg _))
    (sub_pos.mpr hl) (sub_le_sub_left hy l)

theorem bill_mono (ha : 0 ≤ a) (hx : a ≤ x) (hb : 0 < b) (hy : b ≤ y)
    (hg : 0 < g) (ht : 0 ≤ t) (l : ℝ) :
    bill a g l b t ≤ bill x g l y t := by
  have h₁ := linear_mono ha hx hb hy hg ht l
  by_cases h : y < l
  · rw [bill,if_pos (hy.trans_lt h),bill,if_pos h]
    exact min_le_min h₁ (quadratic_mono hb hy h t)
  rw [show bill x g l y t = _ from if_neg h]
  exact (bill_linear _ _ _ _ _).trans h₁

theorem cell_payment (hf : ∀ z, 0 < f z) (hm : Antitone f) (ht : 0 < t)
    (hg : 0 < g) (hl : 0 < l) (haz : a ≤ z) (hzb : z ≤ b)
    (hρ : φ 0 z ≤ ρ) (hx : f a ≤ x) :
    φ 0 z*charge f g l t z ≤ ρ*bill x g l (ratio t b) t := by
  have he := bill_mono (hf z).le ((hm haz).trans hx) (Real.exp_pos _)
    (ratio_mono ht.le hzb) hg ht.le l
  exact mul_le_mul hρ he
    (bill_sign (hf z).le (Real.exp_pos _) hl ht.le hg) ((phi_pos _ _).le.trans hρ)

theorem interval_payment (hf : ∀ z, 0 < f z) (hm : Antitone f) (ht : 0 < t)
    (hg : 0 < g) (hl : 0 < l) (hab : a ≤ b)
    (hρ : ∀ z ∈ Ioc a b, φ 0 z ≤ ρ) (hx : f a ≤ x) :
    (∫ z in a..b, φ 0 z*charge f g l t z) ≤ (b-a)*(ρ*bill x g l (ratio t b) t) := by
  rw [intervalIntegral.integral_of_le hab]
  have he := setIntegral_mono_on (s:=Ioc a b)
    (charge_int hf hm ht hl hg).integrableOn (integrable_const (ρ*bill x g l (ratio t b) t))
    measurableSet_Ioc (fun z hz => cell_payment hf hm ht hg hl hz.1.le hz.2 (hρ z hz) hx)
  simpa only [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,max_eq_left (sub_nonneg.mpr hab)] using he

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingWSum -/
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

def node (i : ℕ) : ℝ := -5+(i:ℝ)/200
def Wsum (g l t : ℝ) (P U : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range 2000, (1/200:ℝ)*(P i*bill (U i) g l (ratio t (node (i+1))) t)

theorem span (i : ℕ) : node i ≤ node (i+1) ∧ node (i+1)-node i = 1/200 := by
  unfold node
  push_cast
  constructor <;> linarith

theorem sum_payment (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) (P U : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hU : ∀ i < 2000, f (node i) ≤ U i) :
    (∫ z, φ 0 z * charge f g l t z) < Wsum g l t P U + 1/10^6*t := by
  have ht₀ : 0 < t := by linarith
  have hg₀ : 0 < g := by linarith
  have hl₀ : 0 < l := by linarith
  apply lt_of_lt_of_le (W_tail hm hf hg ht ht' hl h₀ hl₁ hb)
  refine add_le_add ?_ le_rfl
  have hi := charge_int hf hm ht₀ hl₀ hg₀
  have hh : ∀ i < 2000, IntervalIntegrable (fun z => φ 0 z * charge f g l t z)
      volume (node i) (node (i+1)) := fun _ _ => hi.intervalIntegrable
  have he := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [show node 0 = -5 by norm_num [node],show node 2000 = 5 by norm_num [node],
    intervalIntegral.integral_of_le (by norm_num)] at he
  rw [← he,Wsum]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  simpa only [(span i).2] using interval_payment hf hm ht₀ hg₀ hl₀ (span i).1 (hP i h) (hU i h)

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14WeightCodes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

set_option maxHeartbeats 140000000
set_option maxRecDepth 50000
set_option Elab.async false

def codes68 : List ℤ := [
  13399694164685494, 13738909037457188, 14086711175616518, 14443317966817044, 14808952301916994,
  15183842714283772, 15568223522618180, 15962334977442478, 16366423411252120, 16780741392461578,
  17205547883299928, 17641108401654630, 18087695187025112, 18545587370692248, 19015071150175852,
  19496439968128740, 19989994695720080, 20496043820721732, 21014903640319048, 21546898458784456,
  22092360790196608, 22651631566264552, 23225060349442056, 23813005551380580, 24415834656956756,
  25033924454005012, 25667661268761112, 26317441207355220, 26983670403417576, 27666765271863604,
  28367152769244496, 29085270660536532, 29821567792792036, 30576504375697760, 31350552269175436,
  32144195278385992, 32957929456016348, 33792263412429072, 34647718633505540, 35524829806606096,
  36424145154777816, 37346226779377152, 38291651011417768, 39261008771848480, 40254905940827640,
  41273963736416328, 42318819102928496, 43390125108961336, 44488551355676984, 45614784395198976,
  46769528159856816, 47953504402104000, 49167453145606768, 50412133147870808, 51688322374385960,
  52996818485014720, 54338439332367768, 55714023473157584, 57124430692305528, 58570542540153120,
  60053262883745016, 61573518471543736, 63132259512745208, 64730460271313960, 66369119674663952,
  68049261938343456, 69771937205893376, 71538222205512832, 73349220922723552, 75206065290750352,
  77109915897760448, 79061962712347712, 81063425827320464, 83115556222269040, 85219636545470560,
  87376981915655600, 89588940743937200, 91856895576530080, 94182263959025584, 96566499322417728,
  99011091891388832, 101517569615889744, 104087499126013776, 106722486711506672, 109424179325297632,
  112194265613192960, 115034476969327120, 117946588618266704, 120932420724589920, 123993839530534032,
  127132758522541552, 130351139627186768, 133650994437297856, 137034385469710912, 140503427453837728,
  144060288653955984, 147707192224030656, 151446417597487200, 155280301911974592, 159211241469952896,
  163241693236598560, 167374176375454304, 171611273823081728, 175955633903267104, 180409971982439872,
  184977072167037664, 189659789043193536, 194461049461426368, 199383854365923648, 204431280669786176,
  209606483178905024, 214912696563271776, 220353237379002144, 225931506141202432, 231650989449385344,
  237515262166959392, 243527989655132448, 249692930064235424, 256013936683004128, 262494960345978752,
  269140051904191616, 275953364756228896, 282939157444032480, 290101796315919232, 297445758253931968,
  304975633473669568, 312696128392124160, 320612068569755328, 328728401727268608, 337050200836735872,
  345582667293747648, 354331134167427712, 363301069534347584, 372498079896341504, 381927913684040128,
  391596464850482432, 401509776555126080, 411674044940401984, 422095623004954688, 432781024574052224,
  443736928371853632, 454970182194812800, 466487807192007616, 478297002254243648, 490405148512782976,
  502819813953174912, 515548758145544960, 528599937094244864, 541981508210864640, 555701835413351296,
  569769494352357952, 584193277773188992, 598982201009511680, 614145507619944832, 629692675164881024,
  645633421130185856, 661977709000627200, 678735754488470912, 695918031917496320, 713535280770672000,
  731598512401814400, 750119016918783104, 769108370239633408, 788578441328749824, 808541399613594112,
  829009722593993472, 849996203637613696, 871513959977883264, 893576440913447168, 916197436212901120,
  939391084734999424, 963171883264521344, 987554695574797696, 1012554761718150016, 1038187707548554752,
  1064469554491918080, 1091416729559000320, 1119046075609957120, 1147374861886373248, 1176420794801579264,
  1206202029009404416, 1236737178750974464, 1268045329487690752, 1300146049834056960, 1333059403784853248,
  1366805963258267392, 1401406820951350016, 1436883603527631360, 1473258485130241792, 1510554201245110784,
  1548794062908619776, 1588001971278943744, 1628202432574425344, 1669420573392856064, 1711682156414148096,
  1755013596503987456, 1799441977221439744, 1844995067751602176, 1891701340258691328, 1939589987683492864,
  1988690941989458944, 2039034892872553216, 2090653306938737152, 2143578447378526464, 2197843394126854912,
  2253482064543185664, 2310529234607158784, 2369020560656247808, 2428992601674531840, 2490482842138893824,
  2553529715451023872, 2618172627960553472, 2684451983591107072, 2752409209097459200, 2822086779957936640,
  2893528246923979776, 2966778263236020736, 3041882612538664448, 3118888237495450112, 3197843269130059776,
  3278797056906899456, 3361800199577422848, 3446904576809048064, 3534163381607212032, 3623631153565732352,
  3715363812954054656, 3809418695672117248, 3905854589081088512, 4004731768754012672, 4106112036146022400,
  4210058757229681664, 4316636902084658176, 4425913085519239168, 4537955608710775296, 4652834501878842368,
  4770621568075879424, 4891390428047022080, 5015216566266364928, 5142177378096776192, 5272352218180085760,
  5405822450030852096, 5542671496888710144, 5682984893858492416, 5826850341384403968, 5974357760053714944,
  6125599346807560192, 6280669632554870784, 6439665541278442496, 6602686450592371712, 6769834253872454656,
  6941213423941251072, 7116931078355771392, 7297097046368497664, 7481823937575838720, 7671227212295400448,
  7865425253745983488, 8064539442021273600, 8268694229968263168, 8478017220981061632, 8692639248738448384,
  8912694458995205120, 9138320393422212096, 9369658075569844224, 9606852099028537344, 9850050717772576768,
  10099405938868031488, 10355073617436504064, 10617213554101317632, 10885989594854273024, 11161569733475067904,
  11444126216520484864, 11733835650990878720, 12030879114708006912, 12335442269513881600, 12647715477284638720,
  12967893918953639936, 13296177716458016768, 13632772057864728576, 13977887325590984704, 14331739227911286784,
  14694548933794314240, 15066543211108069376, 15447954568383629312, 15839021400142108672, 16239988135870840832,
  16651105392848910336, 17072630132729993216, 17504825822210015232, 17947962597658886144, 18402317433984514048,
  18868174317757816832, 19345824424687734784, 19835566301641867264, 20337706053236371456, 20852557533163589632,
  21380442540361457664, 21921691020137619456, 22476641270411059200, 23045640153160257536, 23629043311192395776,
  24227215390493036544, 24840530268079804416, 25469371285705666560, 26114131489484718080, 26775213875526975488,
  27453031641859588096, 28148008446635126784, 28860578672974147584, 29591187700495511552, 30340292183584948224,
  31108360336966164480, 31895872228214026240, 32703320077895979008, 33531208567220457472, 34380055153422811136,
  35250390393271361536, 36142758274618159104, 37057716556412862464, 37995837117410041856, 38957706313461530624,
  39943925344143081472, 40955110628455178240, 41991894190096736256, 43054924052578582528, 44144864644128595968,
  45262397213133307904, 46408220253809614848, 47583049942856073216, 48787620587079729152, 50022685082328965120,
  51289015384148770816, 52587402990182850560, 53918659434933338112, 55283616797068148736, 56683128219292205056,
  58118068441884729344, 59589334349127401472, 61097845530141564928, 62644544853529616384, 64230399056680034304,
  65856399350145826816, 67523562036997439488, 69232929148192743424, 70985569093854257152, 72782577330947227648,
  74625077048150999040, 76514219867785101312, 78451186565583519744, 80437187808765722624, 82473464912770514944,
  84561290617129172992, 86701969880810192896, 88896840698030030848, 91147274934564028416, 93454679184974266368,
  95820495652119838720, 98246203048276377600, 100733317519483305984, 103283393593330679808, 105898025150340399104,
  108578846420293140480, 111327533003835523072, 114145802919501070336, 117035417677800275968, 119998183381895413760,
  123035951856966811648, 126150621807055863808, 129344140002308390912, 132618502495620923392, 135975755870056759296,
  139417998518306209792, 142947381954091745280, 146566112156880683008, 150276450950936395776, 154080717418745757696,
  157981289350677692416, 161980604731240054784, 166081163262603788288, 170285527927451418624, 174596326590449942528,
  179016253641247195136, 183548071677983031296, 188194613234529796096, 192958782550640394240, 197843557387134304256,
  202851990887364493312, 207987213485313589248, 213252434862216839168, 218650945952879378432, 224186121002398384128,
  229861419675547598848, 235680389218582495232, 241646666676873003008, 247763981168100769792, 254036156212971995136,
  260467112125130375168, 267060868461203783680, 273821546533638438912, 280753371986377179136, 287860677435803860992,
  295147905179352825856, 302619609971453984768, 310280461871029420032, 318135249159618232320, 326188881335115317248,
  334446392179948716032, 342912942907036860416, 351593825386013786112, 360494465451137957888, 369620426292436336640,
  378977411932376662016, 388571270791590117376, 398407999343925198848, 408493745865241722880, 418834814275219685376,
  429437668078454571008, 440308934403548053504, 451455408145963286528, 462884056214608871424, 474602021886822383616,
  486616629271861067776, 498935387891003162624, 511565997369489883136, 524516352248757223424, 537794546922845044736,
  551408880695960797184, 565367862968962514944, 579680218560678461440, 594354893159200194560, 609401058913642872832,
  624828120167738376192, 640645719337357148160, 656863742935481843712, 673492327755711512576, 690541867205458001920,
  708023017800985346048, 725946705830709690368, 744324134183174668288, 763166789349164711936, 782486448601885442048,
  802295187356685303808, 822605386721146044416, 843429741229822705664, 864781266782968741888, 886673308779249401856]

def gridIndex (k : Fin 445) : ℤ := (k.val:ℤ)-400
def actual68 (k : Fin 445) := codes68.getD k.val 0
def weightAt (k : Fin 445) : ℝ := (actual68 k:ℝ)/2^68

theorem trial_range (j : ℤ) : (-400 ≤ j ∧ j ≤ 44) ↔ ∃ k : Fin 445, gridIndex k = j := by
  unfold gridIndex
  constructor
  · rintro ⟨_,_⟩
    exact ⟨⟨(j+400).toNat,by omega⟩, by simp;omega⟩
  rintro ⟨k,rfl⟩
  omega

theorem weights_positive : codes68.length = 445 ∧
    ∀ k, 0 < actual68 k ∧ 100*actual68 k < 301*2^68 := by decide +kernel

end Wits.Gaussian.V14
end
end

/- Source module: V14Bounds_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

theorem weight_domain (k : Fin 445) : 0 < weightAt k ∧ weightAt k < 3.01 := by
  obtain ⟨ha,hb⟩ := weights_positive.2 k
  have h₁ : (0:ℝ) < actual68 k := by exact_mod_cast ha
  have h₂ : (100:ℝ)*actual68 k < 301*2^68 := by exact_mod_cast hb
  unfold weightAt
  exact ⟨by positivity,(div_lt_iff₀ (by norm_num)).mpr (by linarith only [h₂])⟩

theorem barrier_A_mono {B : ℝ} (hF : 0 ≤ F) (hA : 0 < A) (hB : A ≤ B) :
    barrier F A ≤ barrier F B := by
  unfold barrier
  apply max_le_max _ le_rfl
  apply sub_le_sub le_rfl
  have hu := max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hB hF) 1)
    (le_refl (0:ℝ))
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (le_max_right _ _) hu 2)
    (by positivity) (mul_le_mul_of_nonneg_left hB (by norm_num))

theorem trial_decreases (hg : 0 < g) (hp : 0 < p₀)
    {a b : ℝ} (hab : a < b) :
    Trace.trial g p₀ z₀ b < Trace.trial g p₀ z₀ a ∧ -b < -a := by
  refine ⟨?_,neg_lt_neg hab⟩
  unfold Trace.trial
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hab z₀) hg)) _)

theorem trial_antitone (hg : 0 < g) (hp : 0 < p₀)
    {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    barrier (Trace.trial g p₀ z₀ b) (-b) ≤ barrier (Trace.trial g p₀ z₀ a) (-a) := by
  rcases hab.eq_or_lt with e|he
  · rw [e]
  obtain ⟨h₁,h₂⟩ := trial_decreases (z₀:=z₀) hg hp he
  exact (barrier_mono (neg_pos.mpr hb) h₁.le).trans
    (barrier_A_mono (by unfold Trace.trial;positivity) (neg_pos.mpr hb) h₂.le)

theorem phi_increasing {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    φ 0 a ≤ φ 0 b := by
  rw [φ,normalize,normalize,W,W]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  exact Real.exp_le_exp.mpr (by nlinarith)

end Wits.Gaussian.V14
end
end

/- Source module: V14TraceCells_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

def integrand14 (g p z₀ z : ℝ) :=
  φ 0 z * barrier (Trace.trial g p z₀ z) (-z)^2

def rect14 (g p z₀ a b : ℝ) :=
  φ 0 a * barrier (Trace.trial g p z₀ b) (-b)^2

theorem rect_point {a b : ℝ} (hg : 0 < g) (hp : 0 < p₀)
    (hb : b < 0) (hz : z ∈ Icc a b) :
    rect14 g p₀ z₀ a b ≤ integrand14 g p₀ z₀ z :=
  mul_le_mul (phi_increasing hz.1 (hz.2.trans hb.le))
    (pow_le_pow_left₀ (le_max_right _ _) (trial_antitone hg hp hz.2 hb) 2)
    (sq_nonneg _) (phi_pos _ _).le

theorem integrable_cell {a b : ℝ} (hp : 0 < p₀) (hab : a ≤ b) (hb : b < 0) :
    IntervalIntegrable (integrand14 g p₀ z₀) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hn : ∀ z ∈ Icc a b, (0.734:ℝ)*(-z) ≠ 0 :=
    fun z hz => by linarith [hz.2]
  have hc : ContinuousOn (Trace.trial g p₀ z₀) (Icc a b) :=
    continuousOn_const.div (by fun_prop) (fun z _ => by positivity)
  unfold integrand14 barrier φ gaussianPDFReal
  fun_prop (disch := exact hn)

theorem rect_bound {a b : ℝ} (hg : 0 < g) (hp : 0 < p₀)
    (hab : a ≤ b) (hb : b < 0) :
    (b-a)*rect14 g p₀ z₀ a b ≤ ∫ z in a..b, integrand14 g p₀ z₀ z := by
  rw [←smul_eq_mul,←intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (integrable_cell hp hab hb) (fun _ => rect_point hg hp hb)

end Wits.Gaussian.V14
end
end

/- Source module: V14Riemann_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

def zGrid (i : ℕ) : ℝ := -5+(i:ℝ)/200
def zCount (k : Fin 109) := 300+5*k.val
def zTrial (k : Fin 109) := zGrid (zCount k)
def traceSum (g p₀ : ℝ) (k : Fin 109) :=
  ∑ i ∈ Finset.range (zCount k),
    (1/200:ℝ)*rect14 g p₀ (zTrial k) (zGrid i) (zGrid (i+1))

theorem z_bounds (k : Fin 109) : zTrial k ∈ Icc (-3.5:ℝ) (-0.8) ∧
    zTrial k = -3.5+0.025*(k.val:ℝ) := by
  have hv : (k.val:ℝ) ≤ 108 := by exact_mod_cast (show k.val ≤ 108 by omega)
  unfold zTrial zGrid zCount
  push_cast
  exact ⟨⟨by linarith [Nat.cast_nonneg (α:=ℝ) k.val],by linarith⟩,by ring⟩

theorem z_subcell (k : Fin 109) {i : ℕ} (hi : i < zCount k) :
    zGrid i ≤ zGrid (i+1) ∧ zGrid (i+1) < 0 ∧ zGrid (i+1)-zGrid i = 1/200 := by
  have he : zGrid (i+1)-zGrid i = 1/200 := by simp only [zGrid,Nat.cast_add,Nat.cast_one];ring
  have hu : zGrid (i+1) ≤ zTrial k := by
    unfold zGrid zTrial
    unfold zGrid
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by norm_num))
  exact ⟨by linarith,hu.trans_lt ((z_bounds k).1.2.trans_lt (by norm_num)),he⟩

theorem trace_sum_le (hg : 0 < g) (hp : 0 < p₀) (k : Fin 109) :
    traceSum g p₀ k ≤ Trace.lower g p₀ (zTrial k) := by
  have hh : ∀ i < zCount k, IntervalIntegrable (integrand14 g p₀ (zTrial k))
      volume (zGrid i) (zGrid (i+1)) :=
    fun _ h => integrable_cell hp (z_subcell k h).1 (z_subcell k h).2.1
  have he := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [intervalIntegral.integral_of_le (by
    change zGrid 0 ≤ zTrial k
    exact le_trans (by norm_num [zGrid]) (z_bounds k).1.1),
    ←integral_Icc_eq_integral_Ioc,show zGrid 0 = -5 by norm_num [zGrid]] at he
  change traceSum g p₀ k ≤ ∫ z in Icc (-5:ℝ) (zGrid (zCount k)),
    integrand14 g p₀ (zTrial k) z
  rw [←he]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨ha,hb,hw⟩ := z_subcell k (Finset.mem_range.mp hi)
  rw [←hw]
  exact rect_bound hg hp ha hb

theorem actual_test (ht : Trace.pair p T) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r) (j : Fin 445) (k : Fin 109)
    {V : ℝ} (hv : R (p.fit T) u ≤ V) (hs : V < traceSum g (weightAt j) k) :
    Trace.U p.source (Iic r) T u (zTrial k) < g*weightAt j :=
  trial_fails ht ho hg hgap (z_bounds k).1 (weight_domain j).1.le hv
    (hs.trans_le (trace_sum_le hg (weight_domain j).1 k))

end Wits.Gaussian.V14
end
end

/- Source module: V14Propagate_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

theorem propagate_right (ht : Trace.pair p T) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r) (j : Fin 445) (k : Fin 109)
    {V : ℝ} (hv : R (p.fit T) u ≤ V) (hs : V < traceSum g (weightAt j) k)
    (hz : zTrial k ≤ z) :
    Trace.U p.source (Iic r) T u z < g*weightAt j*Real.exp (-g*(z-zTrial k)) := by
  have ha : p.source (Iic r) ≠ 0 := by
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h
  have hb : p.source (Iic r)ᶜ ≠ 0 := by
    rw [compl_Iic]
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
    simp at h
  have hx : ∀ᵐ x ∂ProbabilityTheory.cond p.source (Iic r), g ≤ u-T x := by
    have he : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
    filter_upwards [ae_cond_mem measurableSet_Iic,he.filter_mono cond_absolutelyContinuous.ae_le]
      with x hxx hne
    linarith only [(switch_order ht ho hgap).1 x (lt_of_le_of_ne hxx hne)]
  rw [show -g*(z-zTrial k) = g*(zTrial k-z) by ring]
  exact (Trace.decay ha hb ht.1.sig hx hg hz).trans_lt
    (mul_lt_mul_of_pos_right (actual_test ht ho hg hgap j k hv hs) (Real.exp_pos _))

theorem minimum_bound {ι : Type} (I : Finset ι) (hne : I.Nonempty)
    (f : ι → ℝ) (x : ℝ) (h : ∀ i ∈ I, x < f i) :
    x < I.inf' hne f := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hne f
  rw [he]
  exact h i hi

end Wits.Gaussian.V14
end
end

/- Source module: V14SavingWitness -/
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

def WCell (g V l t : ℝ) (i : ℕ) (w : ℝ) : Prop :=
  (ratio t (node (i+1)) < l ∧ quadraticBill l (ratio t (node (i+1))) t ≤ w) ∨
  ∃ (j : Fin 445) (k : Fin 109), V < traceSum g (weightAt j) k ∧ zTrial k ≤ node i ∧
    linearBill (g*weightAt j*exp (-g*(node i-zTrial k))) g l (ratio t (node (i+1))) t ≤ w

theorem local_charge {i : ℕ} (hT : Trace.pair p T)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u) (hg : 0 < g)
    (hgap : g ≤ u-leftSignal T r) (hv : R (p.fit T) u ≤ V) (ht : 0 ≤ t)
    (h : WCell g V l t i w) :
    bill (Trace.U p.source (Iic r) T u (node i)) g l (ratio t (node (i+1))) t ≤ w := by
  rcases h with ⟨hb,hh⟩|⟨j,k,hj,hk,hw⟩
  · rw [bill,if_pos hb]
    exact (min_le_right _ _).trans hh
  have h₁ := propagate_right hT ho hg hgap j k hv hj hk
  have h₂ := (U_anti (p:=p) hT.1.sig (switch_order hT ho hgap).1 hg).1 (node i)
  exact (bill_linear _ _ _ _ _).trans ((linear_mono h₂.le h₁.le
    (show 0 < ratio t (node (i+1)) from Real.exp_pos _) le_rfl hg ht l).trans hw)

theorem must_propagate (hT : Trace.pair p T) (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 3.5 ≤ g) (hg' : g ≤ 10.4) (hgap : g ≤ u-leftSignal T r) (hv : R (p.fit T) u ≤ V)
    (ht : 0 < t) (ht' : t ≤ 1) (hl₁ : l ≤ 1) (h : WCell g V l t 1999 w) :
    Trace.U p.source (Iic r) T u 5 ≤ 10.4*3.01*exp (-3.5*5.8) := by
  rcases h with ⟨hb,_⟩|⟨j,k,hj,_,_⟩
  · rw [show node (1999+1) = 5 by norm_num [node],ratio] at hb
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ t*5-t^2/2 by nlinarith)
    exact False.elim ((not_lt.mpr (hl₁.trans he)) hb)
  obtain ⟨ha,ha'⟩ := weight_domain j
  have hz := (z_bounds k).1.2
  have hh := propagate_right hT ho (by linarith) hgap j k hv hj
    (by linarith only [hz] : zTrial k ≤ 5)
  exact last_trial (f:=Trace.U p.source (Iic r) T u) hg hg' ha ha'.le hz hh.le

def upperMass (P W : ℕ → ℝ) := ∑ i ∈ Finset.range 2000, (1/200:ℝ)*(P i*W i)

theorem finite_price (hT : Trace.pair p T)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u) (hg : 0 < g)
    (hgap : g ≤ u-leftSignal T r) (hv : R (p.fit T) u ≤ V) (ht : 0 ≤ t)
    {P W : ℕ → ℝ}
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hW : ∀ i < 2000, WCell g V l t i (W i)) :
    Wsum g l t P (fun i => Trace.U p.source (Iic r) T u (node i)) ≤ upperMass P W := by
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hh := Finset.mem_range.mp hi
  have hp : 0 ≤ P i := (phi_pos 0 _).le.trans (hP i hh (node (i+1))
    ⟨by linarith only [(span i).2],le_rfl⟩)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (local_charge hT ho hg hgap hv ht (hW i hh)) hp) (by norm_num)

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingRatio -/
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

open Central
def conditional (p : Parameters) (r s : ℝ) := dens p (r+s)/Geo.tail p r
def crossing (p : Parameters) (a b : ℝ) :=
  (25*(Real.log (Geo.tail p a)-Real.log (Geo.tail p b)))/(b-a)-(a+b)/2

theorem profile (hp : p.σ=5) (a s : ℝ) :
    conditional p a s = unitFactor/5 * exp (-(1/50)*(a+s)^2 - Real.log (Geo.tail p a)) := by
  rw [Real.exp_sub,Real.exp_log (Geo.tpos p _),conditional,Geo.dens_exp hp,mul_div_assoc]

theorem cuts (hp : p.σ=5) (hab : a < b) (s : ℝ) :
    (s ≤ crossing p a b → conditional p a s ≤ conditional p b s) ∧
    (crossing p a b ≤ s → conditional p b s ≤ conditional p a s) := by
  rw [profile hp,profile hp]
  have hu := div_pos norm_pos (show (0:ℝ)<5 by norm_num)
  unfold crossing
  constructor
  · intro h
    rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr hab)] at h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hu.le
  · intro h
    rw [sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr hab)] at h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hu.le

theorem centered_order (hp : p.σ=5) (hab : a < b) (hf : MonotoneOn f (Ici 0)) (hs : 0 ≤ s) :
    conditional p b s*(f s-f (max 0 (crossing p a b))) ≤
    conditional p a s*(f s-f (max 0 (crossing p a b))) := by
  rcases le_total s (crossing p a b) with h|h
  · exact mul_le_mul_of_nonpos_right ((cuts hp hab s).1 h)
      (sub_nonpos.mpr (hf hs (mem_Ici.mpr (le_max_left 0 (crossing p a b))) (h.trans (le_max_right _ _))))
  exact mul_le_mul_of_nonneg_right ((cuts hp hab s).2 h)
      (sub_nonneg.mpr (hf (mem_Ici.mpr (le_max_left 0 (crossing p a b))) hs (max_le hs h)))

def E (p : Parameters) (r : ℝ) (f : ℝ → ℝ) :=
  ∫ x, f (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)

theorem transported (hi : Integrable (fun x => f (x-r)) p.source) :
    Integrable (fun s => conditional p r s*f s) ∧
      E p r f = ∫ s in Ioi (0:ℝ), conditional p r s*f s := by
  have h₁ := (source_integral hi).1.comp_add_left r
  simp only [add_sub_cancel_left] at h₁
  simp only [conditional,div_mul_eq_mul_div]
  refine ⟨h₁.div_const _,?_⟩
  rw [E,Geo.conditional_formula,integral_div]
  congr 1
  rw [← integral_indicator measurableSet_Ioi,source,integral_gaussianReal_eq_integral_smul p.Vpos,
    ← integral_add_left_eq_self _ r,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  have he : r+s ∈ Ioi r ↔ s ∈ Ioi (0:ℝ) := by simp
  by_cases h : s ∈ Ioi (0:ℝ) <;> simp [indicator,he,h,dens]

theorem centered (hi : Integrable (fun x => f (x-r)) p.source) (c : ℝ) :
    Integrable (fun s => conditional p r s*(f s-c)) ∧
      E p r f - c = ∫ s in Ioi (0:ℝ), conditional p r s*(f s-c) := by
  have h₀ : p.source (Ioi r) ≠ 0 := by
    simpa only [compl_Iic] using (split_mass p r).2
  letI := cond_isProbabilityMeasure h₀
  have h₁ := transported (p:=p) (r:=r) (f:=fun s => f s-c) (hi.sub (integrable_const _))
  refine ⟨h₁.1,?_⟩
  rw [← h₁.2,E,E,integral_sub (cond_integrable h₀ hi) (integrable_const _),integral_const,
    probReal_univ,one_smul]

theorem ordered_average (hp : p.σ=5) (hab : a ≤ b) (hf : MonotoneOn f (Ici 0))
    (ha : Integrable (fun x => f (x-a)) p.source)
    (hb : Integrable (fun x => f (x-b)) p.source) :
    E p b f ≤ E p a f := by
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  let c := f (max 0 (crossing p a b))
  rw [← sub_le_sub_iff_right c]
  rw [(centered (f:=f) (r:=b) hb c).2,(centered (f:=f) (r:=a) ha c).2]
  apply setIntegral_mono_on (centered (f:=f) (r:=b) hb c).1.integrableOn
    (centered (f:=f) (r:=a) ha c).1.integrableOn measurableSet_Ioi
  exact fun s hs => centered_order hp h hf (mem_Ioi.mp hs).le

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingTriangle -/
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

open Central

omit [IsProbabilityMeasure μ] in
theorem split_tail (hf : Integrable f μ) (hab : a ≤ b) :
    (∫ x in Ioi a, f x ∂μ) = (∫ x in Ioc a b, f x ∂μ)+(∫ x in Ioi b, f x ∂μ) := by
  have h : Ioi a = Ioc a b ∪ Ioi b := by
    ext x; simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · exact fun h => (le_or_gt x b).imp_left (fun y => ⟨h,y⟩)
    exact fun h => h.elim (·.1) (fun h' => hab.trans_lt h')
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr (fun _ h g => not_lt_of_ge h.2 g)
  rw [h,setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn]

theorem part_moment (hp : p.σ=5) (hab : a ≤ b) :
    (∫ x in Ioc a b, x ∂p.source) = 25*(dens p a-dens p b) := by
  have hi : Integrable (fun x : ℝ => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)
  have h := split_tail hi hab
  rw [Geo.revenue hp,Geo.revenue hp] at h
  linarith only [h]

def hat (p : Parameters) (r a b u v : ℝ) :=
  let mass := Geo.tail p (r+a)-Geo.tail p (r+b)
  let moment := 25*(dens p (r+a)-dens p (r+b))
  ((r+b)*mass-moment)/(b-a)*u+(moment-(r+a)*mass)/(b-a)*v

theorem hat_integral (hp : p.σ=5) (r u v : ℝ) (hab : a ≤ b) :
    Integrable (fun x => chord a b u v (x-r)) p.source ∧
    (∫ x in Ioc (r+a) (r+b), chord a b u v (x-r) ∂p.source) = hat p r a b u v := by
  have hi : Integrable (fun x : ℝ => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)
  have he (x : ℝ) : chord a b u v (x-r) =
      (r+b-x)/(b-a)*u+(x-(r+a))/(b-a)*v := by unfold chord; ring
  simp_rw [he]
  have h₁ : Integrable (fun x => r+b-x) p.source := (integrable_const _).sub hi
  have h₂ : Integrable (fun x => x-(r+a)) p.source := hi.sub (integrable_const _)
  have h₃ := (h₁.div_const (b-a)).mul_const u
  have h₄ := (h₂.div_const (b-a)).mul_const v
  refine ⟨h₃.add h₄,?_⟩
  have hs : r+a ≤ r+b := by linarith
  rw [integral_add h₃.integrableOn h₄.integrableOn,integral_mul_const,integral_mul_const,
    integral_div,integral_div,integral_sub (integrable_const _) hi.integrableOn,
    integral_sub hi.integrableOn (integrable_const _),part_moment hp hs,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,Geo.span p hs]
  unfold hat
  ring

theorem hat_bound (hp : p.σ=5) (hf : ConvexOn ℝ (Ici 0) f)
    (hi : Integrable (fun x => f (x-r)) p.source)
    (ha : 0 ≤ a) (hab : a < b) (hu : f a ≤ u) (hv : f b ≤ v) :
    (∫ x in Ioc (r+a) (r+b), f (x-r) ∂p.source) ≤ hat p r a b u v := by
  obtain ⟨h₁,h₂⟩ := hat_integral hp r u v hab.le
  rw [←h₂]
  apply setIntegral_mono_on hi.integrableOn h₁.integrableOn measurableSet_Ioc
  exact fun x hx => interpolation hf ha hab
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩ hu hv

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingOrder -/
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

open Central

theorem saving_source (hf : ∀ x, 0 ≤ f x) (hc : Measurable f) (hm : Measurable T)
    (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (p : Parameters) (r u a : ℝ) :
    Integrable (fun x => A f T r u (x-a)) p.source := by
  have h₁ := (centered_integral p.source_moment.1 (u-r+a)).1
  have hi : Integrable (fun x => f u+0.04*(u-r+a-x)^2) p.source :=
    (integrable_const _).add (h₁.const_mul _)
  apply hi.mono'
  · apply Measurable.aestronglyMeasurable
    unfold A Wits.row
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative ht _ _ _)]
  unfold A Wits.row
  linarith only [hf (T (r+(x-a))),sq_nonneg (T (r+(x-a))-(r+(x-a)))]

theorem mean_source (p : Parameters) (r : ℝ) :
    Integrable (fun x => x-r) p.source := by
  have hm : Integrable (fun x => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)
  exact hm.sub (integrable_const _)

theorem mean_excess (hp : p.σ=5) (r : ℝ) :
    E p r id = 25*dens p r/Geo.tail p r-r := by
  have hm : Integrable (fun x => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)
  rw [E,Geo.conditional_formula]
  simp only [id_eq]
  rw [integral_sub hm.integrableOn (integrable_const r),setIntegral_const,smul_eq_mul,Geo.revenue hp]
  change (25*dens p r-Geo.tail p r*r)/Geo.tail p r = _
  rw [sub_div,mul_div_cancel_left₀ _ (Geo.tpos p r).ne']

theorem lower_mean (hp : p.σ=5) (hb : r ≤ b) :
    25*dens p b/Geo.tail p b-b ≤ E p r id := by
  rw [← mean_excess hp]
  exact ordered_average hp hb (monotone_id.monotoneOn _) (mean_source p _) (mean_source p _)

theorem lower_cut (hp : p.σ=5) (hf : ∀ x, 0 ≤ f x) (hc : Measurable f)
    (hm : Measurable T) (ht : ∀ x, Wits.Opt 0.04 f x (T x))
    (hu : Wits.Opt 0.04 f r u) (ha : a ≤ r) :
    E p r (A f T r u) ≤ E p a (A f T r u) :=
  ordered_average hp ha (increasing ht hu)
    (saving_source hf hc hm ht p r u a) (saving_source hf hc hm ht p r u r)

theorem bounds_independent (ha : a ≤ x) (ha' : x ≤ a+w) (hb : b ≤ y) (hb' : y ≤ b+0.025) :
    a+b ≤ x+y ∧ x+y ≤ a+b+(w+0.025) ∧
    (w = 0.1 → x+y ≤ a+b+0.125) ∧ (w = 0.25 → x+y ≤ a+b+0.275) := by
  refine ⟨by linarith,by linarith,?_,?_⟩ <;> intro hw <;> linarith

theorem endpoints (hl : l ≤ 1) (ht : 0 ≤ t) (hV : v ≤ V)
    (hd : D ≤ d) (hm : m ≤ n) (hw : w ≤ x) (ha : a ≤ b) :
    (1-l)*v-x-0.08*t*(d-m)-0.04*t^2-b ≤
      (1-l)*V-w-0.08*t*(D-n)-0.04*t^2-a := by
  have h₁ := mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr hl)
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub hd hm) (by positivity : 0 ≤ 0.08*t)
  linarith only [ha,hw,h₁,h₂]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingAverage -/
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

open Central

def after (p : Parameters) (r V : ℝ) :=
  V*Geo.tail p (r+16) +
    0.04*((25+r^2)*Geo.tail p (r+16)+25*dens p (r+16)*(r+16-2*r))

theorem after_integral (hp : p.σ=5) (r V : ℝ) :
    Integrable (fun x => V+0.04*(x-r)^2) p.source ∧
      (∫ x in Ioi (r+16), V+0.04*(x-r)^2 ∂p.source) = after p r V := by
  have hi : Integrable (fun x => (x-r)^2) p.source := by
    simp_rw [show ∀ x : ℝ, (x-r)^2=(r-x)^2 from fun x => by ring]
    exact (centered_integral p.source_moment.1 r).1
  have h₁ := hi.const_mul (0.04:ℝ)
  refine ⟨(integrable_const _).add h₁,?_⟩
  rw [integral_add (integrable_const _) h₁.integrableOn,integral_const_mul,Geo.tail_square hp,
    setIntegral_const,smul_eq_mul,after,Geo.tail,mul_comm _ V]

def hats (p : Parameters) (r : ℝ) (B : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, hat p r (knot i) (knot (i+1)) (B i) (B (i+1))

theorem hat_sum (hp : p.σ=5) (hf : ConvexOn ℝ (Ici 0) f)
    (hi : Integrable (fun x => f (x-r)) p.source)
    (B : ℕ → ℝ) (N : ℕ) (hb : ∀ i ≤ N, f (knot i) ≤ B i) :
    (∫ x in Ioi r, f (x-r) ∂p.source) ≤ hats p r B N +
      (∫ x in Ioi (r+knot N), f (x-r) ∂p.source) := by
  induction N with
  | zero => simp [hats,knot]
  | succ n ih =>
    have h₀ : 0 ≤ knot n := by unfold knot; positivity
    have hs : knot n < knot (n+1) := by unfold knot;push_cast;linarith
    have hl := hat_bound hp hf hi h₀ hs (hb n (Nat.le_succ _)) (hb (n+1) le_rfl)
    have ht := ih (fun i h => hb i (Nat.le_succ_of_le h))
    rw [split_tail hi (show r+knot n ≤ r+knot (n+1) by linarith)] at ht
    rw [hats,Finset.sum_range_succ,add_assoc]
    exact ht.trans (add_le_add le_rfl (add_le_add hl le_rfl))

def Aupper (p : Parameters) (r V : ℝ) (B : ℕ → ℝ) :=
  (hats p r B 320+after p r V)/Geo.tail p r

theorem saved (hp : p.σ=5) (hf : ∀ x, 0 ≤ f x) (hc : Measurable f)
    (hm : Measurable T) (ht : ∀ x, Wits.Opt 0.04 f x (T x))
    (hu : Wits.Opt 0.04 f r u) (ha : a ≤ r) (hd : 0 ≤ u-r) (hD : u-r ≤ 32)
    (hv : f u ≤ V) (B : ℕ → ℝ) (hb : ∀ i ≤ 320, A f T r u (knot i) ≤ B i) :
    E p r (A f T r u) ≤ Aupper p a V B := by
  apply le_trans (lower_cut hp hf hc hm ht hu ha)
  have hi := saving_source hf hc hm ht p r u a
  have h₁ := hat_sum hp (convex ht hu) hi B 320 hb
  rw [show knot 320 = 16 by norm_num [knot]] at h₁
  rw [E,Geo.conditional_formula,Aupper]
  refine div_le_div_of_nonneg_right
    (h₁.trans (add_le_add le_rfl ?_)) (Geo.tpos _ _).le
  obtain ⟨hi',he⟩ := after_integral hp a V
  rw [← he]
  apply setIntegral_mono_on hi.integrableOn hi'.integrableOn measurableSet_Ioi
  intro x hx
  exact (beyond_input hf hd hD (by linarith only [mem_Ioi.mp hx] : 16 ≤ x-a)).trans
    (add_le_add hv le_rfl)

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingCompare -/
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

theorem scale_harm (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    harm a (d*b) = d * harm (a/d) b := by
  unfold harm
  field_simp

theorem comparison_point {B : Set ℝ} (ha : μ B ≠ 0) (hb : μ Bᶜ ≠ 0)
    (hs : Measurable T) (hh : g ≤ u-H μ B T (u+z))
    (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) (h : ℝ → ℝ) :
    harm (Packet.P μ B T (u+z)) (φ (u+t) (u+z)) * (u+t-H μ B T (u+z))^2 ≤
      Packet.excess μ B T h (u+z) + l*((u-h (u+z))^2*φ u (u+z)) +
      φ 0 z*charge (U μ B T u) g l t z := by
  have hx := P_pos ha hb hs (u+z)
  have hd := phi_pos 0 z
  have hr : 0 < ratio t z := Real.exp_pos _
  have h₁ := square _ _ (H μ B T (u+z)) u (h (u+z)) hx (mul_pos hd hl).le
  have h₂ := bill_bound (div_pos hx hd) hr hl ht.le hg hh
  have h₃ := mul_le_mul_of_nonneg_left h₂ hd.le
  have h₄ := mul_nonneg (add_pos hx (mul_pos hd hl)).le
    (sq_nonneg (h (u+z) - mean (Packet.P μ B T (u+z)) (φ 0 z*l) (H μ B T (u+z)) u))
  rw [scale_harm hx hl hd] at h₁
  rw [phi_step,scale_harm hx hr hd,phi_shift]
  unfold charge U prob Packet.excess
  linarith only [h₁,h₃,h₄]

theorem trial_int {B : Set ℝ} (ha : μ B ≠ 0) (hb : μ Bᶜ ≠ 0)
    (hs : Measurable T) (hx : Integrable (fun x => x^2) μ)
    (hi : Integrable (fun x => T x ^ 2) μ) (v : ℝ) :
    Integrable (fun y => harm (Packet.P μ B T y) (φ v y)*(v-H μ B T y)^2) := by
  obtain ⟨C,hc,hg⟩ := mix_growth ha hb hs hi v
  have hf := mix_cont ha hb hs v
  have ht := translated_int v hf.measurable (R_integrable hf hc hg v)
  letI := cond_isProbabilityMeasure ha
  have hd := moment_policy (cond_integrable ha hx) hs (cond_integrable ha hi) hf hc hg
  apply ((excess_int ha hd).add ht).congr
  filter_upwards with y
  simp only [Pi.add_apply]
  rw [mul_comm ((v-mix μ B T v y)^2)]
  have he := square _ _ (H μ B T y) v (mix μ B T v y) (P_pos ha hb hs y) (phi_pos v y).le
  simpa [Packet.mix,Packet.excess,φ] using he

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingIntegrate -/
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

theorem compare_integral (hT : Trace.pair p T)
    (hlft : ∀ x < r, T x ≤ u-g) (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) :
    (∫ y, harm (Packet.P p.source (Iic r) T y) (φ (u+t) y)*(u+t-H p.source (Iic r) T y)^2) ≤
    L p.source (Iic r) T (p.fit T) + l*R (p.fit T) u +
      (∫ z, φ 0 z * charge (U p.source (Iic r) T u) g l t z) := by
  obtain ⟨ha,hb⟩ := split_mass p r
  have hs := hT.1.sig
  have hx := p.source_moment.1
  have hi := signal_moment hx hT.1
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hp := post_growth hi.2.1
  have h₁ := (trial_int ha hb hs hx hi.1 (u+t)).comp_add_left u
  have h₂ := (translated_int u hc.measurable (R_integrable hc (Real.sqrt_nonneg _) hp u)).comp_add_left u
  letI := cond_isProbabilityMeasure ha
  have hd := moment_policy (cond_integrable ha hx) hs (cond_integrable ha hi.1)
    hc (Real.sqrt_nonneg _) hp
  have h₃ := (excess_int ha hd).comp_add_left u
  obtain ⟨hu,hm⟩ := U_anti (p:=p) hs hlft hg
  have h₄ := charge_int hu hm ht hl hg
  have he := integral_mono h₁ ((h₃.add (h₂.const_mul l)).add h₄)
    (fun z => comparison_point ha hb hs ((left_input hs hlft).1 (u+z)) ht hl hg (p.fit T))
  simp only [Pi.add_apply] at he
  have h₅ : Integrable (fun z => Packet.excess p.source (Iic r) T (p.fit T) (u+z)
      + l*((u-p.fit T (u+z))^2*gaussianPDFReal u 1 (u+z))) :=
    h₃.add (h₂.const_mul l)
  rw [integral_add h₅ h₄,integral_add h₃ (h₂.const_mul _),integral_const_mul] at he
  rw [L,translated u hc.measurable]
  rw [← integral_add_left_eq_self _ u,
      ← integral_add_left_eq_self (Packet.excess p.source (Iic r) T (p.fit T)) u,
      ← integral_add_left_eq_self (fun y => (u-p.fit T y)^2*gaussianPDFReal u 1 y) u]
  exact he

theorem gain_necessary (hT : Trace.pair p T) (hk : p.k^2=0.04)
    (hgap : g ≤ u-leftSignal T r) (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) :
    let ν := ProbabilityTheory.cond p.source (Ioi r)
    (1-l)*R (p.fit T) u-(∫ z, φ 0 z * charge (U p.source (Iic r) T u) g l t z) -
      0.08*t*(u-r-(∫ x, x-r ∂ν))-0.04*t^2-
      (∫ x, A (R (p.fit T)) T r u (x-r) ∂ν) ≤ 0 := by
  have hh := (switch_order hT ho hgap).1
  have hb : p.source (Ioi r) ≠ 0 := by simpa only [compl_Iic] using (split_mass p r).2
  letI := cond_isProbabilityMeasure hb
  have hj := cond_integrable hb (row_int hT.1 0.04)
  have hc := (lemma_S3_6 p hT.1 hT.2.1 hh).1 (u+t)
  rw [hk] at hc
  have h₅ := compare_integral hT hh ht hl hg
  apply cancellation (cond_integrable hb p.source_moment.1) hj
  unfold Parameters.fit at *
  linarith only [hc,h₅]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingGrid -/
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

open Central

def gainCell (p : Parameters) (a b v V D t g l : ℝ) (B P U : ℕ → ℝ) :=
  (1-l)*v-(Wsum g l t P U+1/10^6*t)-0.08*t*(D-(25*dens p b/Geo.tail p b-b))-
    0.04*t^2-Aupper p a V B

theorem rounded_gain (hT : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hgap : g ≤ u-leftSignal T r) (hg : 3.5 ≤ g)
    (ha : a ≤ r) (hb : r ≤ b) (hd : 0 ≤ u-r) (hD : u-r ≤ D) (hD' : D ≤ 32)
    (hv : v ≤ R (p.fit T) u) (hV : R (p.fit T) u ≤ V)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (h₅ : Trace.U p.source (Iic r) T u 5 ≤ 10.4*3.01*exp (-3.5*5.8))
    (B P U : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hU : ∀ i < 2000, Trace.U p.source (Iic r) T u (node i) ≤ U i)
    (hB : ∀ i ≤ 320, A (R (p.fit T)) T r u (knot i) ≤ B i) :
    gainCell p a b v V D t g l B P U ≤ 0 := by
  have hx := pair hT
  have ht₀ : 0 < t := by linarith
  have hl₀ : 0 < l := by linarith
  have hg₀ : 0 < g := by linarith
  have h₁ := gain_necessary hx hk hgap ho ht₀ hl₀ hg₀
  obtain ⟨hpos,hanti⟩ := U_anti (p:=p) hx.1.sig (switch_order hx ho hgap).1 hg₀
  have h₂ := sum_payment hanti hpos hg ht ht' hl h₀ hl₁ h₅ P U hP hU
  have h₃ := lower_mean hp hb
  have hq := (Remote.canonical_policy hT).opt
  rw [hk] at hq ho
  have hm : Measurable (R (p.fit T)) := (actual hT).diff.continuous.measurable
  have h₄ := saved hp (R_nn _) hm hx.1.sig hq ho ha hd (hD.trans hD') hV B hB
  exact (endpoints hl₁ ht₀.le hv hD h₃ h₂.le h₄).trans h₁

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingApply -/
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

open Central
theorem finite_gain (hT : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hgap : g ≤ u-leftSignal T r) (hg : 3.5 ≤ g) (hg' : g ≤ 10.4)
    (ha : a ≤ r) (hb : r ≤ b) (hd : 0 ≤ u-r) (hD : u-r ≤ D) (hD' : D ≤ 32)
    (hv : v ≤ R (p.fit T) u) (hV : R (p.fit T) u ≤ V)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (B P W : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hW : ∀ i < 2000, WCell g V l t i (W i))
    (hB : ∀ i ≤ 320, A (R (p.fit T)) T r u (knot i) ≤ B i) :
    (1-l)*v-(upperMass P W+1/10^6*t)-0.08*t*(D-(25*dens p b/Geo.tail p b-b))-
      0.04*t^2-Aupper p a V B ≤ 0 := by

  have h₁ := must_propagate (pair hT) ho hg hg' hgap hV (by linarith) ht' hl₁
    (hW 1999 (by decide))
  have h₂ := finite_price (pair hT) ho (by linarith) hgap hV (by linarith) hP hW
  have h₃ := rounded_gain hT hp hk ho hgap hg ha hb hd hD hD' hv hV ht ht'
    hl h₀ hl₁ h₁ B P (fun i => Trace.U p.source (Iic r) T u (node i)) hP
    (fun _ _ => le_rfl) hB
  unfold gainCell at h₃
  linarith only [h₂,h₃]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingCaps -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

open Central
def jump (n : ℕ) := (gap (row n):ℝ)/10
def base (n : ℕ) := (12000+500*(bucket (row n):ℝ))/2000
def right (n : ℕ) := ((R (row n):ℝ)+250)/2000
def dlo (n : ℕ) := (D (row n):ℝ)/40
def dhi (n : ℕ) := ((D (row n):ℝ)+1)/40
def vlo (n : ℕ) := (V (row n):ℝ)/100
def vhi (n : ℕ) := ((V (row n):ℝ)+1)/100
def testAt (n : ℕ) := (choice n:ℝ)/40

def TraceCap (n : ℕ) :=
  ∃ H W : ℕ → ℝ,
    (∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ H i) ∧
    (∀ i < 2000, WCell (jump n) (vhi n) (asDyadic (L n)) (testAt n) i (W i)) ∧
    upperMass H W+1/10^6*testAt n ≤ asDyadic (P n)

def MeanCap (p : Parameters) (n : ℕ) :=
  asDyadic (M n) ≤ 25*dens p (right n)/Geo.tail p (right n)-right n

def KnotCap (p : Parameters) (n : ℕ) :=
  ∃ (C : ℕ → ℤ) (U : ℕ → ℝ),
    (∀ j < 800, ∃ t > 0, (C j:ℝ)/10^9 ≤ savedLower (vhi n) (dlo n) t j) ∧
    (∀ i ≤ 320, max ((winningScore C i:ℝ)/10^9) (far (vhi n) (dlo n) (knot i)) ≤ U i) ∧
    Aupper p (base n) (vhi n) U ≤ asDyadic (B n)

theorem charges (n : ℕ) (h : Sound n) (h₁ : TraceCap n) (h₂ : MeanCap p n) (h₃ : KnotCap p n) :
    ∃ (C : ℕ → ℤ) (U H W : ℕ → ℝ),
      (∀ j < 800, ∃ t > 0, (C j:ℝ)/10^9 ≤ savedLower (vhi n) (dlo n) t j) ∧
      (∀ i ≤ 320, max ((winningScore C i:ℝ)/10^9) (far (vhi n) (dlo n) (knot i)) ≤ U i) ∧
      (∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ H i) ∧
      (∀ i < 2000, WCell (jump n) (vhi n) (asDyadic (L n)) (testAt n) i (W i)) ∧
      0.0012439 < (1-asDyadic (L n))*vlo n-(upperMass H W+1/10^6*testAt n)-
        0.08*testAt n*(dhi n-(25*dens p (right n)/Geo.tail p (right n)-right n))-
        0.04*(testAt n)^2-Aupper p (base n) (vhi n) U := by
  obtain ⟨H,W,hH,hW,hP⟩ := h₁
  obtain ⟨C,U,hC,hU,hB⟩ := h₃
  refine ⟨C,U,H,W,hC,hU,hH,hW,?_⟩
  have hv := (final_operands n h).1.trans_le (final_operands n h).2
  change 0.0012439 < (1-asDyadic (L n))*vlo n-asDyadic (P n)-
    0.08*testAt n*(dhi n-asDyadic (M n))-0.04*(testAt n)^2-asDyadic (B n) at hv
  have hn : 0 ≤ testAt n := by unfold testAt; positivity
  unfold MeanCap at h₂
  linarith only [hv,hP,hB,mul_le_mul_of_nonneg_left h₂ hn]

end Hard.Price
end Wits.Gaussian.V14.Saving
end
end
