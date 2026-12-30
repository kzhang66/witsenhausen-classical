/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeQuadCode



/- Source module: V14BridgeQuadExpo_M -/
@[expose] public section

/-! ### V14BridgeQuadExpo -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real
variable {p : Line} {t x : ℝ}

theorem spread (hp : Enc p t x) (ht : |t| ≤ 1) :
    |(S:ℝ)*x-p.a| ≤ (width p:ℝ) := by
  have hb : |(p.b:ℝ)*t| ≤ |(p.b:ℝ)| :=
    (abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) ht)
  rw [width,Int.cast_add,Int.cast_abs,add_comm |(p.b:ℝ)|]
  exact (abs_sub_le _ ((p.a:ℝ)+p.b*t) _).trans (add_le_add hp
    (by rwa [add_sub_cancel_left]))

theorem exp_rem (hp : Enc p t x) (ht : |t| ≤ 1) (h : width p ≤ S) :
    (S:ℝ)*|exp (x-(p.a:ℝ)/S)-1-(x-(p.a:ℝ)/S)| ≤
      (((width p * width p/S:ℤ)):ℝ)+1 := by
  let z := x-(p.a:ℝ)/S
  have hu : (S:ℝ)*|z| ≤ (width p:ℝ) := by
    rw [←abs_of_pos spos,←abs_mul]
    unfold z
    rw [mul_sub,mul_div_cancel₀ _ spos.ne']
    exact spread hp ht
  have hv : |z| ≤ 1 := by
    apply le_of_mul_le_mul_left _ spos
    rw [mul_one]
    exact hu.trans (Int.cast_le.mpr h)
  apply (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hv) spos.le).trans
  have hw := pow_le_pow_left₀ (mul_nonneg spos.le (abs_nonneg _)) hu 2
  rw [mul_pow,sq_abs] at hw
  apply le_of_mul_le_mul_right _ spos
  have hr := (div_round (width p*width p)).2
  rw [Int.cast_mul] at hr
  change (S:ℝ)*z^2*S ≤ _
  rw [show (S:ℝ)*z^2*S=(S:ℝ)^2*z^2 by ring]
  apply hw.trans
  rw [sq,add_mul,one_mul,add_comm]
  exact sub_le_iff_le_add.mp hr

theorem Enc.expo (hp : Enc p t x) (ht : |t| ≤ 1) (ha : safe p = true) :
    Enc (expo p) t (exp x) := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true ha
  let z := x - (p.a:ℝ)/S
  have hh : Enc (tangent p) t (exp z) := by
    rw [Enc,tangent]
    simp only [Int.cast_add,Int.cast_one]
    have he : (S:ℝ)*exp z-((S:ℝ)+p.b*t) =
        (S*x-(p.a+p.b*t)) + S*(exp z-1-z) := by
      dsimp [z]
      field_simp [spos.ne']
      ring
    rw [he,add_assoc (p.r:ℝ)]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos spos]
    exact add_le_add hp (exp_rem hp ht h₁)
  have hw := (center_ok h₂ t).times hh ht
  rwa [←Real.exp_add,show (p.a:ℝ)/S+z=x by unfold z;ring] at hw
end Wits.Gaussian.V14.CheckedQuad
end
end

/-! ### V14BridgeQuadFirst -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
set_option maxHeartbeats 150000000
/-- all checks in one evaluation: the kernel computes the common parts once -/
theorem once0 : valid false = true ∧ total false .lo ≤ 0 ∧ total false .hi ≤ 0 ∧ total false .sq ≤ 0 ∧ total false .n ≤ 0 ∧ total false .g ≤ 0 ∧ total false .n' ≤ 0 ∧ total false .g' ≤ 0 := by decide +kernel
theorem bound_first : total false .n ≤ 0 := once0.2.2.2.2.1
end Wits.Gaussian.V14.CheckedQuad
end
end

/-! ### V14BridgeQuadTests1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
set_option maxHeartbeats 180000000
/-- all checks in one evaluation: the kernel computes the common parts once -/
theorem once1 : valid true = true ∧ total true .lo ≤ 0 ∧ total true .hi ≤ 0 ∧ total true .sq ≤ 0 ∧ total true .n ≤ 0 ∧
    total true .g ≤ 0 ∧ total true .n' ≤ 0 ∧ total true .g' ≤ 0 := by decide +kernel
theorem ok1 : valid true = true := once1.1
theorem check1_lo : total true .lo ≤ 0 := once1.2.1
theorem check1_hi : total true .hi ≤ 0 := once1.2.2.1
theorem check1_sq : total true .sq ≤ 0 := once1.2.2.2.1
theorem check1_n : total true .n ≤ 0 := once1.2.2.2.2.1
theorem check1_g : total true .g ≤ 0 := once1.2.2.2.2.2.1
theorem check1_n' : total true .n' ≤ 0 := once1.2.2.2.2.2.2.1
theorem check1_g' : total true .g' ≤ 0 := once1.2.2.2.2.2.2.2
end Wits.Gaussian.V14.CheckedQuad
end
end
end

/- Source module: V14BridgeQuadSem -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real
variable {s : Bool} {p : Line} {t x w : ℝ}
def coord (z : ℤ) := (z:ℝ)/10^12
def offset (s : Bool) : ℝ := if s then 32 else 20
def weight (s : Bool) (x : ℝ) := exp (offset s - x^2/50)
def level (s : Bool) (f : Bool) := coord (zone s f)
def eval (s : Bool) (w : ℝ) : Col → ℝ
  | .lo => -w
  | .hi => w
  | .sq => w^2
  | .n => N (level s false) w
  | .g => N₁ (level s false) w ^ 2
  | .n' => N (level s true) w
  | .g' => N₁ (level s true) w ^ 2
def target (s : Bool) (j : Col) (x : ℝ) := eval s (signal s x) j
def excess (s : Bool) (j : Col) (x : ℝ) :=
  weight s x * (target s j x - coord (cap s j))

theorem short_ok (s : Bool) (hp : Enc p t x) (ht : |t| ≤ 1) :
    x ∈ domain s → Enc (P s p) t (signal s x) := by
  intro hx
  have hh := ((hp.plus (const_ok (if s then -40000000000000 else -32000000000000) t)).times
    (const_ok 100000000000 t) ht)
  rw [show x+((if s then -40000000000000 else -32000000000000:ℤ):ℝ)/10^12 = x-base s by
    cases s <;> norm_num [base] <;> ring] at hh
  rw [show (x-(base s:ℝ))*((100000000000:ℤ)/10^12:ℝ) = (x-base s)/10 by push_cast;ring] at hh
  unfold P
  apply Enc.wider (x:= short s ((x-base s)/10)) _ ((approximate hx).trans (by norm_num [S]))
  cases s
  · have h₄ := (const_ok 107778802 t).plus (hh.times (const_ok (-536069855) t) ht)
    have h₃ := (const_ok 21273278342 t).plus (hh.times h₄ ht)
    have h₂ := (const_ok 291668975363 t).plus (hh.times h₃ ht)
    have h₁ := (const_ok (-21463651047) t).plus (hh.times h₂ ht)
    norm_num [short] at h₁ ⊢
    exact h₁
  have h₄ := (const_ok 507846651 t).plus (hh.times (const_ok (-601352273) t) ht)
  have h₃ := (const_ok 22889991007 t).plus (hh.times h₄ ht)
  have h₂ := (const_ok 278618445061 t).plus (hh.times h₃ ht)
  have h₁ := (const_ok (-27759947997) t).plus (hh.times h₂ ht)
  norm_num [short] at h₁ ⊢
  exact h₁

theorem weight_ok (hp : Enc p t x) (ht : |t| ≤ 1) (h : safe (rhoArg s p) = true) :
    Enc (expo (rhoArg s p)) t (weight s x) := by
  have he := ((const_ok (if s then 32000000000000 else 20000000000000) t).plus
    ((const_ok (-20000000000) t).times (hp.times hp ht) ht)).expo ht h
  unfold weight
  convert he using 2
  · cases s <;> rfl
  cases s <;> norm_num [offset] <;> ring

theorem tilt_ok (hp : Enc p t w) (ht : |t| ≤ 1) (z : ℤ)
    (h : safe (tilt p z) = true) : Enc (expo (tilt p z)) t (InlineTransfer.A (coord z) w) := by
  have he := (hp.times ((const_ok z t).plus ((const_ok (-500000000000) t).times hp ht)) ht).expo ht h
  unfold InlineTransfer.A
  convert he using 2
  · rfl
  unfold coord
  push_cast
  ring

theorem deriv_ok (hp : Enc p t w) (ht : |t| ≤ 1) (z : ℤ)
    (h : safe (tilt p z) = true) : Enc (slopeSq p z) t (N₁ (coord z) w ^ 2) := by
  have he := ((const_ok 1000000000000 t).plus
    (hp.times ((const_ok z t).plus hp.neg) ht)).times (tilt_ok hp ht z h) ht
  rw [show ((1000000000000:ℤ):ℝ)/10^12=1 by norm_num,←sub_eq_add_neg] at he
  rw [sq]
  exact he.times he ht

theorem at_point {j : Col} (hp : Enc p t x) (ht : |t| ≤ 1)
    (hx : x ∈ domain s) (hg : guard s p = true) :
    Enc (integrand s j p) t (excess s j x) := by
  simp only [guard,Bool.and_eq_true] at hg
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hg
  have hw := short_ok s hp ht hx
  have hz : Enc (entry s (P s p) j) t (target s j x) := by
    cases j
    · exact hw.neg
    · exact hw
    · rw [target,eval,sq];exact hw.times hw ht
    · exact hw.times (tilt_ok hw ht _ h₂) ht
    · exact deriv_ok hw ht _ h₂
    · exact hw.times (tilt_ok hw ht _ h₃) ht
    exact deriv_ok hw ht _ h₃
  have hq := (weight_ok hp ht h₁).times (hz.plus (const_ok (-(cap s j)) t)) ht
  rw [Int.cast_neg,neg_div,←sub_eq_add_neg] at hq
  exact hq

end Wits.Gaussian.V14.CheckedQuad
end
end

/- Source module: V14BridgeQuadTests0 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
set_option maxHeartbeats 180000000
theorem ok0 : valid false = true := once0.1
theorem check0_lo : total false .lo ≤ 0 := once0.2.1
theorem check0_hi : total false .hi ≤ 0 := once0.2.2.1
theorem check0_sq : total false .sq ≤ 0 := once0.2.2.2.1
theorem check0_g : total false .g ≤ 0 := once0.2.2.2.2.2.1
end Wits.Gaussian.V14.CheckedQuad
end
end

/- Source module: V14BridgeQuadArea -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
variable {s : Bool} {j : Col} {a b x y : ℝ} {l w : ℕ}
theorem signal_cont (s : Bool) : Continuous (signal s) := by
  have hh (xs : List ℝ) (k : ℕ) : Continuous (fun t => Outer.evaluate t id k xs) := by
    induction xs generalizing k with
    | nil => exact continuous_const
    | cons d ds ih => exact ((Outer.Rows.Thirteen.cheb_cont k).mul continuous_const).add (ih (k+1))
  have hc (p : Piece) : Continuous (Rebase.continued94 p) := by
    unfold Rebase.continued94
    exact (hh _ 0).comp (by fun_prop)
  cases s <;> exact (hc _).sub continuous_const

theorem target_cont (s : Bool) (j : Col) : Continuous (target s j) := by
  have hh := signal_cont s
  unfold target
  cases j <;> simp only [eval,InlineTransfer.N,InlineTransfer.N₁,InlineTransfer.A] <;>
    fun_prop

theorem excess_cont (s : Bool) (j : Col) : Continuous (excess s j) := by
  have hh := target_cont s j
  unfold excess weight
  fun_prop

def grid (l : ℕ) : ℝ := (l:ℝ)/1000000
def chart (a b x : ℝ) := (2*x-(a+b))/(b-a)
def sumOn (s : Bool) (j : Col) (x y : ℝ) :=
  (∫ z in Ioc x y, (S:ℝ)*excess s j z)*1000000

theorem grid_le (l w : ℕ) : grid l ≤ grid (l+w) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..)) (by norm_num)
theorem step (l w : ℕ) : grid (l+w)-grid l = (w:ℝ)/1000000 := by
  unfold grid;push_cast;ring

theorem chart_limit (hx : x ∈ Ioc a b) : |chart a b x| ≤ 1 := by
  have h := sub_pos.mpr (hx.1.trans_le hx.2)
  rw [chart,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul,abs_le]
  constructor <;> linarith only [hx.1,hx.2]

theorem enc_point (hx : x ∈ Ioc (grid l) (grid (l+w))) :
    Enc (point l w) (chart (grid l) (grid (l+w)) x) x := by
  have hd := sub_pos.mpr (hx.1.trans_le hx.2)
  rw [step] at hd
  have hw : (w:ℝ) ≠ 0 := by linarith only [hd]
  rw [Enc,point,chart,step]
  simp only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_zero]
  apply le_of_eq
  rw [abs_eq_zero]
  unfold grid S
  push_cast
  field_simp
  ring

theorem centroid (hab : a ≤ b) :
    (∫ x in Ioc a b, chart a b x) = 0 := by
  have h₁ : IntegrableOn (fun x : ℝ => 2*x) (Ioc a b) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have h₂ : IntegrableOn (fun _ : ℝ => a+b) (Ioc a b) :=
    continuous_const.integrableOn_Ioc
  unfold chart
  rw [integral_div,integral_sub h₁ h₂,integral_const_mul,←intervalIntegral.integral_of_le hab,
    integral_id,setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul]
  rw [show 2*((b^2-a^2)/2)-(b-a)*(a+b)=0 by ring,zero_div]

theorem enc_le (h : guard s (point l w) = true)
    (hd : Ioc (grid l) (grid (l+w)) ⊆ domain s)
    (hx : x ∈ Ioc (grid l) (grid (l+w))) :
    let v := integrand s j (point l w)
    (S:ℝ)*excess s j x ≤ (v.a:ℝ)+v.r+v.b*chart (grid l) (grid (l+w)) x := by
  have hq := (abs_le.mp (at_point (j:=j) (enc_point hx) (chart_limit hx) (hd hx) h)).2
  dsimp only
  exact (sub_le_iff_le_add.mp hq).trans_eq (by ring)

theorem inner_piece (h : guard s (point l w) = true)
    (hd : Ioc (grid l) (grid (l+w)) ⊆ domain s) (j : Col) :
    sumOn s j (grid l) (grid (l+w)) ≤ (inner (integrand s j (point l w)) w:ℝ) := by
  let v := integrand s j (point l w)
  let f := fun x => (v.a:ℝ)+v.r+v.b*chart (grid l) (grid (l+w)) x
  have hh := grid_le l w
  have hc : Continuous (chart (grid l) (grid (l+w))) := by
    unfold chart
    exact (Continuous.sub (continuous_const.mul continuous_id) continuous_const).div_const _
  have hu : Continuous (fun x => (v.b:ℝ)*chart (grid l) (grid (l+w)) x) :=
    continuous_const.mul hc
  have he : (∫ x in Ioc (grid l) (grid (l+w)), f x) = (w:ℝ)/1000000*(v.a+v.r) := by
    unfold f
    rw [integral_add (continuous_const.integrableOn_Ioc) hu.integrableOn_Ioc,
      integral_const_mul,centroid hh,mul_zero,add_zero,setIntegral_const,
      Real.volume_real_Ioc_of_le hh,step,smul_eq_mul]
  unfold sumOn
  have hm : (∫ x in Ioc (grid l) (grid (l+w)), (S:ℝ)*excess s j x) ≤
      ∫ x in Ioc (grid l) (grid (l+w)), f x :=
    setIntegral_mono_on (continuous_const.mul (excess_cont s j)).integrableOn_Ioc
      (continuous_const.add hu).integrableOn_Ioc measurableSet_Ioc (fun _ => enc_le h hd)
  rw [he] at hm
  apply (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 1000000)).trans_eq
  change _ = (inner v w:ℝ)
  simp only [inner,Int.cast_mul,Int.cast_add,Int.cast_natCast]
  ring

end Wits.Gaussian.V14.CheckedQuad
end
end

/- Source module: V14BridgeQuadLaw -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real Central InlineTransfer.Envelope
variable {s : Bool} {x y : ℝ} {j : Col}

theorem density_change (x y : ℝ) (s : Bool) (j : Col) :
    (∫ t in Ioc x y, target s j t - coord (cap s j) ∂classical.source) =
      (unitFactor/5/exp (offset s)) * (∫ t in Ioc x y, excess s j t) := by
  rw [←integral_const_mul,←integral_indicator measurableSet_Ioc,source,
    integral_gaussianReal_eq_integral_smul classical.Vpos,←integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [smul_eq_mul,indicator]
  split
  · change dens classical t * _ = _
    rw [Local.Numbers.source_density (p:=classical) rfl t,excess,weight,exp_sub]
    field_simp
  simp

theorem group_price (hxy : x < y) (h : (∫ t in Ioc x y, excess s j t) ≤ 0) :
    (∫ t, target s j t ∂group (Ioc x y)) ≤ coord (cap s j) := by
  have hm : classical.source (Ioc x y) ≠ 0 := by
    intro hz
    have hx := gaussianReal_absolutelyContinuous' 0 classical.Vpos hz
    rw [Real.volume_Ioc,ENNReal.ofReal_eq_zero] at hx
    exact (not_le_of_gt hxy) (sub_nonpos.mp hx)
  have hp := ENNReal.toReal_pos hm (measure_ne_top _ _)
  have hv : (∫ t in Ioc x y, target s j t - coord (cap s j) ∂classical.source) ≤ 0 := by
    rw [density_change]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (div_nonneg Gaussian.norm_pos.le (by norm_num)) (exp_pos _).le) h
  rw [integral_sub (target_cont s j).integrableOn_Ioc continuous_const.integrableOn_Ioc,
    setIntegral_const,smul_eq_mul,Measure.real,sub_nonpos] at hv
  rw [group,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    inv_mul_le_iff₀ hp]
  exact hv

end Wits.Gaussian.V14.CheckedQuad
end
end

/- Source module: V14BridgeQuadSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
variable {s : Bool} {j : Col} {a b x y : ℝ} {l w : ℕ}

theorem loose_piece (h : guard s (point l w) = true)
    (hd : Ioc (grid l) (grid (l+w)) ⊆ domain s)
    (hx : grid l ≤ x) (hxy : x ≤ y) (hy : y ≤ grid (l+w)) (j : Col) :
    sumOn s j x y ≤ (loose (integrand s j (point l w)) w:ℝ) := by
  let v := integrand s j (point l w)
  let C : ℝ := max 0 ((v.a:ℝ)+(|(v.b:ℝ)|+v.r))
  have hb (z) (hz : z ∈ Ioc x y) : (S:ℝ)*excess s j z ≤ C := by
    have hh : z ∈ Ioc (grid l) (grid (l+w)) := ⟨hx.trans_lt hz.1,hz.2.trans hy⟩
    have hv : (v.b:ℝ)*chart (grid l) (grid (l+w)) z ≤ |(v.b:ℝ)| :=
      (le_abs_self _).trans ((abs_mul ..).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) (chart_limit hh)))
    exact (enc_le (j:=j) h hd hh).trans (le_max_of_le_right
      (by change (v.a:ℝ)+v.r+v.b*chart _ _ z ≤ _;linarith only [hv]))
  have hm : (∫ z in Ioc x y, (S:ℝ)*excess s j z) ≤ ∫ _ in Ioc x y, C :=
    setIntegral_mono_on (continuous_const.mul (excess_cont s j)).integrableOn_Ioc
      continuous_const.integrableOn_Ioc measurableSet_Ioc hb
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hxy,smul_eq_mul] at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_right (sub_le_sub hy hx)
    (show 0 ≤ C from le_max_left ..))
  rw [step] at hh
  refine (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 1000000)).trans_eq ?_
  change _ = (loose v w:ℝ)
  simp only [loose,Int.cast_mul,Int.cast_natCast,Int.cast_max,width,Int.cast_add,
    Int.cast_zero,Int.cast_abs,C]
  ring

theorem split (hx : x ≤ a) (hy : a ≤ y) :
    sumOn s j x y = sumOn s j x a + sumOn s j a y := by
  have hc : Continuous (fun z => (S:ℝ)*excess s j z) :=
    continuous_const.mul (excess_cont s j)
  rw [sumOn,sumOn,sumOn,←Ioc_union_Ioc_eq_Ioc hx hy,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hc.integrableOn_Ioc hc.integrableOn_Ioc,add_mul]

theorem mesh_sum (ws : List ℕ) (hh : check s l ws = true)
    (hd : Ioc (grid l) (grid (l+ws.sum)) ⊆ domain s) (j : Col) :
    sumOn s j (grid l) (grid (l+ws.sum)) ≤ (cost s j l ws:ℝ) := by
  induction ws generalizing l with
  | nil => simp [sumOn,cost]
  | cons w ws ih =>
    rw [check,Bool.and_eq_true] at hh
    rw [List.sum_cons,←Nat.add_assoc] at hd ⊢
    rw [cost,Int.cast_add,split (grid_le l w) (grid_le (l+w) ws.sum)]
    apply add_le_add
    · exact inner_piece hh.1 (Subset.trans (Ioc_subset_Ioc le_rfl (grid_le (l+w) ws.sum)) hd) j
    exact ih hh.2 (Subset.trans (Ioc_subset_Ioc (grid_le l w) le_rfl) hd)

theorem endpoints : ∀ s, L s ≤ A s ∧ A s ≤ B s ∧ B s ≤ R s ∧ A s+(widths s).sum = B s :=
  by decide +kernel

theorem domain_ends (s : Bool) : domain s = Icc (grid (L s)) (grid (R s)) := by
  cases s <;> norm_num [grid,domain,L,R]

theorem sum_bound (x y : ℝ) (hx : x ∈ Icc (grid (L s)) (grid (A s)))
    (hy : y ∈ Icc (grid (B s)) (grid (R s))) (hv : valid s = true) (j : Col) :
    sumOn s j x y ≤ (total s j:ℝ) := by
  obtain ⟨ha,hb,hc,he⟩ := endpoints s
  have hl : L s + (A s-L s) = A s := Nat.add_sub_of_le ha
  have hr : B s + (R s-B s) = R s := Nat.add_sub_of_le hc
  have hb' : grid (A s) ≤ grid (B s) := by
    rw [←he]
    exact grid_le (A s) (widths s).sum
  have ht : Ioc (grid (L s)) (grid (R s)) ⊆ domain s := by
    rw [domain_ends];exact Ioc_subset_Icc_self
  simp only [valid,Bool.and_eq_true] at hv
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hv
  rw [total,Int.cast_add,Int.cast_add,split (hx.2.trans hb') hy.1,split hx.2 hb']
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine loose_piece h₁ ?_ hx.1 hx.2 (by rw [hl]) j
    rw [hl]
    exact (Ioc_subset_Ioc le_rfl (hb'.trans (hy.1.trans hy.2))).trans ht
  · have hm := mesh_sum _ h₂ (by rw [he];exact
      (Ioc_subset_Ioc (hx.1.trans hx.2) (hy.1.trans hy.2)).trans ht) j
    rwa [he] at hm
  refine loose_piece h₃ ?_ le_rfl hy.1 (by rw [hr];exact hy.2) j
  rw [hr]
  exact (Ioc_subset_Ioc ((hx.1.trans hx.2).trans hb') le_rfl).trans ht
end Wits.Gaussian.V14.CheckedQuad
end
end
