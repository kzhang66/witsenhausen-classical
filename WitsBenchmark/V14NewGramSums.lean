/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxConclusions
public import Wits.RemoteReflect
public import Wits.V13FiniteLog
import WitsBenchmark.V14Names
public import Wits.GainMass
public import Wits.I94

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxConclusions
public import Wits.V13FiniteLog
public import Wits.Variation

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxConclusions
public import Wits.V13FiniteLog

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxConclusions
public import Wits.V13FiniteLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring



/- Source module: V14BridgeAllRepresentatives -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Search Reference
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

def conclusion (T : ℝ → ℝ) : Prop :=
    rms classical.source (firstError T) < 1.29e-4 ∧
    rms Reference.law (secondError T (classical.fit T)) < 1.32e-4 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 ∧
    classical.cost I94 (classical.fit T)-classical.optimum ≤ 1.79e-14

namespace Orient
open Remote
variable {A h g : ℝ → ℝ}

theorem mirrors (c : ℝ) (ps : List Piece) : flipLaw (Reference.odd c ps) = Reference.odd c ps := by
  funext x
  rcases lt_trichotomy x 0 with h|h|h
  · simp [flipLaw,Reference.odd,h,h.ne,not_lt.mpr h.le,neg_pos.mpr h]
  · simp [h,flipLaw,Reference.odd]
  · simp [flipLaw,Reference.odd,h,h.ne',not_lt.mpr (neg_nonpos.mpr h.le)]

theorem mirror_recv (ha : Measurable A) (he : flipLaw A = A) :
    flipLaw (classical.fit A) = classical.fit A := by
  rw [← reflect_fit classical ha,he]

def both := Prod.map (fun x : ℝ => -x) (fun z : ℝ => -z)

theorem change (F : ℝ × ℝ → ℝ) (hf : Measurable F) :
    (∫ w, F (both w) ∂Reference.law) = ∫ w, F w ∂Reference.law := by
  have h₁ : MeasurePreserving (fun x => -x) classical.source classical.source :=
    ⟨measurable_neg,reflect_map _⟩
  have h₂ : MeasurePreserving (fun z => -z) noise noise := ⟨measurable_neg,reflect_map _⟩
  have h : MeasurePreserving both Reference.law Reference.law := h₁.prod h₂
  have hh := integral_map (μ:=Reference.law) h.measurable.aemeasurable hf.aestronglyMeasurable
  rw [h.map_eq] at hh
  exact hh.symm

theorem norm_first (ha : Measurable A) (he : flipLaw A = A) (ht : Measurable T) :
    rms classical.source (fun x => A x-flipLaw T x) =
      rms classical.source (fun x => A x-T x) := by
  have hh (x : ℝ) : -A (-x) = A x := congrFun he x
  unfold rms
  congr 1
  apply Eq.trans _ (reflect_int _ (show Measurable (fun x => (A x-T x)^2) by fun_prop))
  exact integral_congr_ae (.of_forall fun x => by dsimp only;rw [←hh x,flipLaw];ring)

theorem run_flip (T h : ℝ → ℝ) (w : ℝ × ℝ) :
    executed (flipLaw T) (flipLaw h) w = -executed T h (both w) := by
  simp [executed,flipLaw,both,sub_eq_add_neg,add_comm]

theorem norm_second (ha : Measurable A) (he : flipLaw A = A)
    (hg : Measurable g) (hf : flipLaw g = g) (ht : Measurable T) (hh : Measurable h) :
    rms Reference.law (fun w => executed (flipLaw T) (flipLaw h) w - executed A g w) =
    rms Reference.law (fun w => executed T h w - executed A g w) := by
  have hr (w) := run_flip A g w
  rw [he,hf] at hr
  unfold rms
  congr 1
  apply Eq.trans _ (change (fun w => (executed T h w-executed A g w)^2) (by unfold executed;fun_prop))
  exact integral_congr_ae (.of_forall fun w => by dsimp only;rw [run_flip,hr w];ring)

theorem price (ha : Measurable A) (he : flipLaw A = A) (hh : Measurable h) :
    classical.cost A (flipLaw h) = classical.cost A h := by
  have hr (w) := run_flip A h w
  rw [he] at hr
  have hd (x : ℝ) : -A (-x) = A x := congrFun he x
  unfold Parameters.cost J
  congr 1
  apply Eq.trans _ (change (squareErr A h) (by unfold squareErr;fun_prop))
  apply integral_congr_ae
  filter_upwards with w
  change (A w.1-executed A (flipLaw h) w)^2 = (A (-w.1)-executed A h (both w))^2
  rw [←hd w.1,hr w];ring

theorem negated (ht : T ∈ classical.canonical) (hc : conclusion T) :
    conclusion (flipLaw T) := by
  have he : flipLaw I94 = I94 := mirrors _ _
  have hg : flipLaw (recv classical) = recv classical := mirror_recv reference_meas he
  have hn := norm_second reference_meas he (reference_feasible classical).recv hg ht.1.sig ht.1.recv
  have hw := norm_second reference_meas he (reference_feasible classical).recv hg reference_meas ht.1.recv
  rw [he] at hw
  unfold conclusion firstError secondError obsDiff
  rw [reflect_fit classical ht.1.sig,norm_first reference_meas he ht.1.sig,
    hn,hw,price reference_meas he ht.1.recv]
  exact hc

variable {h : ℝ → ℝ}

theorem transfer (hs : Measurable S) (ht : Measurable T)
    (hf : Measurable (classical.fit T)) (he : S =ᵐ[classical.source] T) (hc : conclusion T) :
    conclusion S := by
  have hfit : classical.fit S = classical.fit T := by
    rw [Parameters.fit,Parameters.fit,Measure.map_congr he]
  have hw := (same_of_ae hs hf ht hf he (Filter.EventuallyEq.refl _ _)).2
  have h₁ : rms classical.source (firstError S) = rms classical.source (firstError T) := by
    unfold rms
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [firstError,hx]
  have h₂ : rms Reference.law (secondError S (classical.fit T)) =
      rms Reference.law (secondError T (classical.fit T)) := by
    unfold rms
    congr 1
    apply integral_congr_ae
    filter_upwards [hw] with w h
    simp only [secondError,h]
  unfold conclusion
  rw [hfit,h₁,h₂]
  exact hc


/-- No parity of optimal policies, and no uniqueness assumption. -/
theorem lift_optimal
    (ho : ∀ U ∈ classical.canonical, ∃ T ∈ classical.canonical,
      (U =ᵐ[classical.source] T ∨ U =ᵐ[classical.source] flipLaw T) ∧ conclusion T)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    conclusion S := by
  obtain ⟨r,hr,he⟩ := classical.exact_optimal_rep hs hp
  obtain ⟨T,ht,hu,hc⟩ := ho _ (classical.in_canonical hr).1
  rcases hu with hu|hu
  · exact transfer hs.sig ht.1.sig ht.1.recv (he.1.trans hu) hc
  apply transfer hs.sig (ht.1.sig.comp measurable_neg).neg _ (he.1.trans hu) (negated ht hc)
  change Measurable (classical.fit (flipLaw T))
  rw [reflect_fit classical ht.1.sig]
  exact (ht.1.recv.comp measurable_neg).neg


end Orient
end Wits.Gaussian.V14.Inward
end
end

/- Source module: V14BridgeInward -/
@[expose] public section

/- A pointwise optimum near a switch cannot have high conditional cost
   unless there is enough cost throughout a three-unit inward interval.
   The constants are balanced for k=1/5. No branch or risk hypotheses. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference Central
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {T : ℝ → ℝ} {x y z c a b : ℝ}

def val (T : ℝ → ℝ) (x : ℝ) := row (classical.k^2) (R (classical.fit T)) x (T x)
def F (T : ℝ → ℝ) (x : ℝ) := dens classical x * val T x
def window (c : ℝ) := Icc (c-3.01) (c+3.01)
def spent (T : ℝ → ℝ) (c : ℝ) := ∫ z in window c, F T z

theorem minimum (ht : T ∈ classical.canonical) (x : ℝ) :
    Opt (classical.k^2) (R (classical.fit T)) x (T x) := by
  obtain ⟨s,hs,rfl⟩ := classical.canonical_stream ht
  rw [(classical.in_canonical hs).2]
  exact (classical.signal_last s x).1

theorem pos (T : ℝ → ℝ) (x : ℝ) : 0 ≤ val T x :=
  add_nonneg (mul_nonneg classical.Kpos.le (sq_nonneg _)) (R_nn _ _)
theorem nn (T : ℝ → ℝ) (x : ℝ) : 0 ≤ F T x :=
  mul_nonneg (gaussianPDFReal_nonneg ..) (pos T x)
theorem spent_nn (T : ℝ → ℝ) (c : ℝ) : 0 ≤ spent T c := integral_nonneg (nn T)
theorem finite (ht : T ∈ classical.canonical) : Integrable (val T) classical.source :=
  row_int ht.1 _
theorem density_integral (ht : T ∈ classical.canonical) :
    Integrable (F T) ∧ (∫ x, F T x) = classical.optimum := by
  obtain ⟨hi,h⟩ := Gain.to_density (finite ht)
  refine ⟨hi,h.trans ?_⟩
  exact (J_row ht.1 _).symm.trans ht.2.1

theorem near_trial (ht : T ∈ classical.canonical) (x z : ℝ) :
    val T x ≤ 1.52 * val T z + 0.117*(z-x)^2 := by
  have hh := minimum ht x (T z)
  unfold val row at *
  rw [show classical.k^2 = 0.04 by norm_num [classical]] at hh ⊢
  linarith only [hh, R_nn (classical.fit T) (T z),
    sq_nonneg (13*(T z-z)-25*(z-x)),sq_nonneg (z-x)]

set_option backward.isDefEq.respectTransparency false in
theorem dens_in (hxz : |z| ≤ |x|) : dens classical x ≤ dens classical z := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hxz 2
  rw [sq_abs,sq_abs] at hh
  unfold dens
  simp only [gaussianPDFReal_def,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg hh) (by positivity)

theorem integrate_square (hab : a ≤ b) (h : b=x ∧ a=x-3 ∨ a=x ∧ b=x+3) :
    (∫ z in Icc a b, (z-x)^2) = 9 := by
  have hd (z : ℝ) : HasDerivAt (fun t : ℝ => (t-x)^3/3) ((z-x)^2) z := by
    convert ((((hasDerivAt_id' z).sub_const x).pow 3).div_const 3) using 1
    ring
  have hc : Continuous (fun t : ℝ => (t-x)^2) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      (hc.intervalIntegrable _ _)]
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> ring

theorem one (ht : T ∈ classical.canonical)
    (h : b=x ∧ a=x-3 ∨ a=x ∧ b=x+3)
    (hw : Icc a b ⊆ window c) (hz : ∀ z ∈ Icc a b, |z| ≤ |x|) :
    F T x ≤ 1.52/3 * spent T c + 0.351*dens classical x := by
  have hab : a ≤ b := by rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> linarith
  have hlen : b-a=3 := by rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> linarith
  have hi := (density_integral ht).1
  have hi₀ : IntegrableOn (fun _ => F T x) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_Icc
  have hi₁ := (hi.const_mul (1.52:ℝ)).integrableOn (s:=Icc a b)
  have hi₂ : IntegrableOn (fun z : ℝ => 0.117 * dens classical x * (z-x)^2) (Icc a b) volume := (show Continuous (fun z : ℝ => 0.117 * dens classical x * (z-x)^2)
    by fun_prop).continuousOn.integrableOn_Icc (a:=a) (b:=b)
  have hu : (∫ _ in Icc a b, F T x) ≤
      ∫ z in Icc a b, 1.52*F T z + 0.117 * dens classical x * (z-x)^2 := by
    apply setIntegral_mono_on hi₀ (hi₁.add hi₂) measurableSet_Icc
    intro z hm
    have hx : 0 ≤ dens classical x := gaussianPDFReal_nonneg ..
    have hh := mul_le_mul_of_nonneg_left (near_trial ht x z) hx
    have hh' := mul_le_mul_of_nonneg_right (dens_in (hz z hm)) (pos T z)
    dsimp only [Pi.add_apply,F]
    linarith only [hh,hh']
  have hm : (∫ z in Icc a b, F T z) ≤ spent T c :=
    setIntegral_mono_set hi.integrableOn (.of_forall (nn T)) (.of_forall fun _ h₀ => hw h₀)
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,hlen,
    ENNReal.toReal_ofReal (by norm_num),integral_add hi₁ hi₂,integral_const_mul,
    integral_const_mul,integrate_square hab h] at hu
  linarith only [hu,hm]

theorem from_window (ht : T ∈ classical.canonical) (hc : |x-c| ≤ 0.001) (hx : 3 ≤ |x|) :
    F T x ≤ 1.52/3 * spent T c + 0.351*dens classical x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  rcases le_total 0 x with hs|hs
  · rw [abs_of_nonneg hs] at hx
    apply one ht (a:=x-3) (b:=x) (Or.inl ⟨rfl,rfl⟩)
    · intro z hz; exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    intro z hz;rw [abs_of_nonneg hs];exact abs_le.mpr ⟨by linarith [hz.1],hz.2⟩
  rw [abs_of_nonpos hs] at hx
  apply one ht (a:=x) (b:=x+3) (Or.inr ⟨rfl,rfl⟩)
  · intro z hz; exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  intro z hz;rw [abs_of_nonpos hs];exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

end Wits.Gaussian.V14.Inward
end
end

/- Source module: V14BridgeSixStripDensity -/
@[expose] public section

open MeasureTheory ProbabilityTheory
namespace Wits.Gaussian.V14
open Central Real
theorem density_identity (p : Parameters) (x : ℝ) :
    dens p x = (sqrt (2*Real.pi)*p.σ)⁻¹*exp (-x^2/(2*p.σ^2)) := by
  have hc_ : ∀ (m v x : ℝ) (h : 0 ≤ v), ProbabilityTheory.gaussianPDFReal m (⟨v,h⟩ : NNReal) x = (Real.sqrt (2*Real.pi*v))⁻¹*Real.exp (-(x-m)^2/(2*v)) := fun _ _ _ _ => rfl
  simp only [dens,hc_,NNReal.coe_mk,sub_zero,Real.sqrt_mul
    (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq p.hs.le]

end Wits.Gaussian.V14

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

open Central
def lowExp (n : ℕ) (x : ℝ) := 2.718^n * (1+x/8+(x/8)^2/2)^8
def highExp (n : ℕ) (y : ℝ) :=
  2.7183^n * ((∑ i ∈ Finset.range 6, y^i / (i.factorial:ℝ)) + y^6 * 7 / 4320)

theorem exp_window (n : ℕ) (h0 : 0 ≤ x) (h1 : y ≤ 1) (hx : n+x ≤ z) (hy : z ≤ n+y) :
    lowExp n x ≤ Real.exp z ∧ Real.exp z ≤ highExp n y := by
  have h2 : 0 ≤ y := by linarith
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr hx)
    rw [Real.exp_add,show Real.exp (n:ℝ) = Real.exp 1 ^ n by
      rw [← Real.exp_nat_mul,mul_one]]
    have he : Real.exp x = Real.exp (x/8)^8 := by
      rw [← Real.exp_nat_mul];norm_num;ring
    rw [he]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num)
       (show (2.718:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) _)
      (pow_le_pow_left₀ (by positivity) (Real.quadratic_le_exp_of_nonneg (by positivity)) _)
      (by positivity) (by positivity)
  apply le_trans (Real.exp_le_exp.mpr hy)
  rw [Real.exp_add,show Real.exp (n:ℝ) = Real.exp 1 ^ n by
    rw [← Real.exp_nat_mul,mul_one]]
  apply mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 2.7183 by linarith [Real.exp_one_lt_d9]) _) _
      (Real.exp_pos _).le (by positivity)
  have h := Real.exp_bound' h2 h1 (by decide : 0 < 6)
  norm_num [Nat.factorial] at h ⊢
  exact h

theorem density_window {a b : ℝ} (n : ℕ) (x y : ℝ) (h0 : 0 ≤ x) (h1 : y ≤ 1)
    (hx : n+x ≤ u^2/50) (hy : u^2/50 ≤ n+y)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a*highExp n y ≤ 0.3989/5) (hu : 0.4/5 ≤ b*lowExp n x) :
    dens classical u ∈ Icc a b := by
  have h := exp_window n h0 h1 hx hy
  have he : dens classical u = unitFactor / 5 / Real.exp (u^2/50) := by
    rw [Wits.Gaussian.V14.density_identity,show classical.σ = 5 by rfl,neg_div,Real.exp_neg]
    unfold unitFactor
    norm_num [div_eq_mul_inv,mul_inv_rev,mul_comm]
  have hf : 0.3989 < unitFactor := by simpa [unitFactor,one_div] using Cert.normalizer
  rw [he,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  exact ⟨(mul_le_mul_of_nonneg_left h.2 ha).trans (hl.trans (by linarith)),
    (show unitFactor/5 ≤ 0.4/5 by linarith [V13.Fin.factor]).trans
      (hu.trans (mul_le_mul_of_nonneg_left h.1 hb))⟩

def cut : Fin 6 → ℝ := ![pc1.1,pc2.1,pc3.1,pc4.1,pc5.1,pc6.1]
def width : Fin 6 → ℝ := ![1.04e-9,1.08e-9,1.27e-9,4.56e-9,2.73e-7,1.19e-4]
def lowD : Fin 6 → ℝ := ![0.0641,0.0109,2.67e-4,6.71e-7,1.04e-10,5.49e-16]
def highD : Fin 6 → ℝ := ![0.0645,0.0111,2.71e-4,6.8e-7,1.07e-10,5.65e-16]

theorem density0 : dens classical (cut 0 - width 0) ∈ Icc (lowD 0) (highD 0) := by
  change dens classical (pc1.1 - 1.04e-9) ∈ Icc (0.0641:ℝ) 0.0645
  apply density_window 0 0.2170 0.2171 <;>
    norm_num [cut,width,lowD,highD,pc1,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density1 : dens classical (cut 1 - width 1) ∈ Icc (lowD 1) (highD 1) := by
  change dens classical (pc2.1 - 1.08e-9) ∈ Icc (0.0109:ℝ) 0.0111
  apply density_window 1 0.9854 0.9855 <;>
    norm_num [cut,width,lowD,highD,pc2,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density2 : dens classical (cut 2 - width 2) ∈ Icc (lowD 2) (highD 2) := by
  change dens classical (pc3.1 - 1.27e-9) ∈ Icc (2.67e-4:ℝ) 2.71e-4
  apply density_window 5 0.6935 0.6936 <;>
    norm_num [cut,width,lowD,highD,pc3,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density3 : dens classical (cut 3 - width 3) ∈ Icc (lowD 3) (highD 3) := by
  change dens classical (pc4.1 - 4.56e-9) ∈ Icc (6.71e-7:ℝ) 6.8e-7
  apply density_window 11 0.6826 0.6827 <;>
    norm_num [cut,width,lowD,highD,pc4,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density4 : dens classical (cut 4 - width 4) ∈ Icc (lowD 4) (highD 4) := by
  change dens classical (pc5.1 - 2.73e-7) ∈ Icc (1.04e-10:ℝ) 1.07e-10
  apply density_window 20 0.4442 0.4443 <;>
    norm_num [cut,width,lowD,highD,pc5,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density5 : dens classical (cut 5 - width 5) ∈ Icc (lowD 5) (highD 5) := by
  change dens classical (pc6.1 - 1.19e-4) ∈ Icc (5.49e-16:ℝ) 5.65e-16
  apply density_window 32 0.5972 0.5973 <;>
    norm_num [cut,width,lowD,highD,pc6,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density_checks (i : Fin 6) :
    dens classical (cut i - width i) ∈ Icc (lowD i) (highD i) := by
  fin_cases i
  · exact density0
  · exact density1
  · exact density2
  · exact density3
  · exact density4
  · exact density5
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeV14ClassicalPosterior -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

/-- This upper bound is obtained from the earlier feasible finite table.
The precision claim of Theorem 6.1 is not an input. -/
theorem moment (ht : T ∈ classical.canonical) :
    (∫ x, T x ^ 2 ∂classical.source) < 50 := by
  have ha := ht.1
  have h := ht.2.1.trans_lt (uniform_upper (p := classical)
    (by norm_num [classical]) (by norm_num [classical]) (by norm_num [classical]))
  have hb : 0.04 * (∫ x, (T x-x)^2 ∂classical.source) < 0.167754 := by
    have hk : classical.k^2 = 0.04 := by norm_num [classical]
    rw [← hk]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (integral_nonneg (μ := classical.source.prod noise)
      (f := squareErr T (classical.fit T)) fun _ => sq_nonneg _)) h
  have he : (∫ x, T x^2 ∂classical.source) ≤
      ∫ x, 3.5*(T x-x)^2+1.4*x^2 ∂classical.source := by
    apply integral_mono (signal_moment classical.source_moment.1 ha).1
      ((ha.effort.const_mul _).add (classical.source_moment.1.const_mul _))
    intro x
    change T x ^ 2 ≤ 3.5*(T x-x)^2+1.4*x^2
    linarith [sq_nonneg (5*T x-7*x)]
  rw [integral_add (ha.effort.const_mul _) (classical.source_moment.1.const_mul _),
    integral_const_mul,integral_const_mul,classical.source_moment.2,
    show classical.σ = 5 from rfl] at he
  linarith only [he,hb]

theorem posterior (ht : T ∈ classical.canonical) (y : ℝ) :
    0 ≤ deriv (classical.fit T) y ∧ deriv (classical.fit T) y ≤ y^2+50 ∧
    |classical.fit T y-y| ≤ |y|+8 ∧ |classical.fit T y| ≤ 2*|y|+8 := by
  let μ := classical.source.map T
  have hm := ht.1.sig
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : Integrable (fun u => u^2) μ := (signal_moment classical.source_moment.1 ht.1).2.1
  have hf : Integrable (fun u => u) μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable |>.mpr hi).integrable (by norm_num)
  have he : (∫ u, u ∂μ) = 0 := by
    unfold μ
    rw [integral_map hm.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
    exact classical.centered ht.1 ht.2.1
  have hb : (∫ u, u^2 ∂μ) < 50 := by
    unfold μ
    rw [integral_map hm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
    exact moment ht
  obtain ⟨h1,h2,h3⟩ := posterior_bound hi y
  obtain ⟨h4,h5⟩ := second_moment_shift hf hi y
  have h6 := jensen_prior h4
  rw [h5,he] at h6
  have h7 : |post μ y-y| ≤ |y|+8 := by
    have hh := Real.sqrt_le_iff.mpr
      (show (0:ℝ) ≤ 8 ∧ (∫ u, u^2 ∂μ) ≤ 8^2 from ⟨by norm_num,by linarith⟩)
    exact (le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)).trans (add_le_add le_rfl hh)
  refine ⟨(derivative_bound hi y).1,?_,h7,?_⟩
  · change deriv (post μ) y ≤ _
    rw [(posterior_variance μ y).deriv]
    apply le_trans (div_le_div_of_nonneg_right _ (Zpos μ y).le)
      (h2.trans (by linarith only [h6,hb]))
    rw [projection μ y y]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Zpos μ y).le)
  have hh := abs_add_le (post μ y-y) y
  rw [sub_add_cancel] at hh
  change |post μ y| ≤ _
  linarith only [hh,h7]

theorem best (ht : T ∈ classical.canonical) (x : ℝ) :
    Opt (classical.k^2) (R (classical.fit T)) x (T x) := by
  obtain ⟨s,hs,rfl⟩ := classical.canonical_stream ht
  rw [(classical.in_canonical hs).2]
  exact (classical.signal_last s x).1

theorem signal_and_risk (ht : T ∈ classical.canonical) (x : ℝ) :
    T x ^ 2 ≤ 4*x^2+200 ∧ R (classical.fit T) (T x) ≤ 0.04*(x^2+100) := by
  have hh := classical.row_envelope ht.1 ht.2.1 (best ht x)
  rw [show classical.k^2 = 0.04 by norm_num [classical],
      show classical.σ = 5 by rfl,row] at hh
  exact ⟨by linarith only [hh,R_nn (classical.fit T) (T x),sq_nonneg (T x-2*x)],
    by linarith only [hh,sq_nonneg (T x-x)]⟩

theorem residual (ht : T ∈ classical.canonical) (u z : ℝ) :
    |u - classical.fit T (u+z)| ≤ |u|+8+2*|z| := by
  have h := abs_add_le (classical.fit T (u+z)-(u+z)) z
  rw [show classical.fit T (u+z)-(u+z)+z = classical.fit T (u+z)-u by ring,abs_sub_comm] at h
  linarith only [h,(posterior ht (u+z)).2.2.1,abs_add_le u z]

theorem feasible_cross (ht : T ∈ classical.canonical) :
    Admissible classical.source I94 (classical.fit T) :=
  classical.growth_admissible reference_meas ht.1.recv (by norm_num : (0:ℝ) ≤ 76)
    (fun x => (reference_bound x).trans (by linarith [abs_nonneg x]))
    (fun y => (posterior ht y).2.2.2.trans (by linarith))

theorem fitted_bound (y : ℝ) : |recv classical y| ≤ 76 := by
  let μ := classical.source.map I94
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  have he : ∀ᵐ u ∂μ, |u| ≤ 76 := by
    exact (ae_map_iff reference_meas.aemeasurable
      (measurableSet_le measurable_id.abs measurable_const)).mpr (.of_forall reference_bound)
  change |M μ y / Z μ y| ≤ 76
  rw [abs_div,abs_of_pos (Zpos μ y),div_le_iff₀ (Zpos μ y)]
  unfold Z M
  rw [← integral_const_mul]
  apply (abs_integral_le_integral_abs ..).trans
  apply integral_mono_ae (Mint μ y).abs ((Zint μ y).const_mul 76)
  filter_upwards [he] with u hu
  rw [abs_mul,abs_of_pos (Wpos _ _)]
  exact mul_le_mul_of_nonneg_right hu (Wpos _ _).le
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14BridgeV14GaussianTail -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

/-- Exact rationals at 49.4/5. The exponential bound follows from
a lower Taylor bound at 1 and the tangent bound at 0.1009. -/
theorem at_cut :
    bell 9.88 < 2.8e-22 ∧ TableBound.Q 9.88 < 2.84e-23 := by
  have h : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h' : (1.1009:ℝ) ≤ Real.exp 0.1009 := by linarith [Real.add_one_le_exp (0.1009:ℝ)]
  have hx : (1.45e21:ℝ) < Real.exp (9.88^2/2) := by
    calc
      _ < (2.718:ℝ)^48 * 1.1009^8 := by norm_num
      _ ≤ Real.exp 1 ^ 48 * Real.exp 0.1009 ^ 8 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) h _) (pow_le_pow_left₀ (by norm_num) h' _)
          (by norm_num) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add];norm_num
  have hb : bell 9.88 < 2.8e-22 := by
    rw [bell_eq,Quad.shape,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith only [V13.Fin.factor,hx]
  have hm : 9.88*TableBound.Q 9.88 ≤ bell 9.88 := by
    rw [← moment_tail,TableBound.Q,mul_comm,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
      measurableSet_Ici (fun x hx => hx)
  exact ⟨hb,by linarith⟩

def outside := {x : ℝ | 49.4 < |x|}
theorem outside_meas : MeasurableSet outside :=
  measurableSet_lt measurable_const measurable_id.abs

theorem sym_tail (F : ℝ → ℝ) (hm : Measurable F) (hi : Integrable F classical.source)
    (hn : ∀ x, 0 ≤ F x) (he : ∀ x, F (-x) = F x) :
    (∫ x in outside, F x ∂classical.source) ≤ 2 * ∫ x in Ici 9.88, F (5*x) ∂noise := by
  let A := fun x : ℝ => 5*x
  let G := (Ici 9.88).indicator (fun x => F (5*x))
  have ha : Measurable A := by unfold A;fun_prop
  have hs : noise.map A = classical.source := rescaled classical
  have hg : Measurable G := (hm.comp ha).indicator measurableSet_Ici
  have hg' : Integrable G noise := by
    have hi' : Integrable F (noise.map A) := hs.symm ▸ hi
    exact ((integrable_map_measure hm.aestronglyMeasurable ha.aemeasurable).mp hi').indicator
      measurableSet_Ici
  have hg'' : Integrable (fun x => G (-x)) noise := by
    have hx : noise.map (fun x => -x) = noise := Remote.reflect_map _
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_neg.aemeasurable).mp (by rwa [hx])
  have hng (x : ℝ) : 0 ≤ G x := indicator_nonneg (fun _ _ => hn _) x
  rw [← integral_indicator outside_meas,← hs,integral_map ha.aemeasurable
    (hm.indicator outside_meas).aestronglyMeasurable]
  have hj := (integrable_map_measure (hm.indicator outside_meas).aestronglyMeasurable
    ha.aemeasurable (μ := noise)).mp (by rw [hs];exact hi.indicator outside_meas)
  apply le_trans _ (le_of_eq (show (∫ x, G x + G (-x) ∂noise) =
    2 * ∫ x in Ici 9.88, F (5*x) ∂noise by
    have heq : (∫ x, G (-x) ∂noise) = ∫ x, G x ∂noise := Remote.reflect_int 1 hg
    rw [integral_add hg' hg'',heq,two_mul]
    unfold G;rw [integral_indicator measurableSet_Ici]))
  apply integral_mono hj (hg'.add hg'')
  intro x
  change outside.indicator F (5*x) ≤ G x + G (-x)
  by_cases h : 5*x ∈ outside
  · rw [indicator_of_mem h]
    change 49.4 < |5*x| at h
    rcases lt_abs.mp h with h|h
    · exact le_add_of_le_of_nonneg (by
        unfold G;rw [indicator_of_mem (show x ∈ Ici (9.88:ℝ) from by change 9.88 ≤ x;linarith)])
        (hng (-x))
    exact le_add_of_nonneg_of_le (hng x) (by
      unfold G
      rw [indicator_of_mem (show -x ∈ Ici (9.88:ℝ) from by change 9.88 ≤ -x;linarith),mul_neg,he])
  rw [indicator_of_notMem h]
  exact add_nonneg (hng _) (hng _)

theorem tail_numbers :
    classical.source.real outside < 6e-23 ∧
    (∫ x in outside, x^2 ∂classical.source) < 1.6e-19 := by
  obtain ⟨hb,hq⟩ := at_cut
  have h0 := sym_tail (fun _ => 1) measurable_const (integrable_const _)
    (fun _ => zero_le_one) (fun _ => rfl)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h0
  have h1 := sym_tail (fun x => x^2) (by fun_prop) classical.source_moment.1
    (fun _ => sq_nonneg _) (fun _ => neg_sq _)
  have h2 := Resolution.tail_two 9.88
  rw [integral_sub (noise_int 2).integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_one] at h2
  simp_rw [mul_pow,integral_const_mul] at h1
  unfold TableBound.Q at hq
  exact ⟨by linarith only [h0,hq],by linarith only [h1,h2,hq,hb]⟩
end Wits.Gaussian.V14.ClassicalBounds
end
end

/- Source module: V14NewGramLebesgue -/
@[expose] public section

open Set Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
private theorem endpoint {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo (0:ℝ) x, 0 ≤ g t) (h0 : f 0 = 0) : 0 ≤ f x := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  have h := hp t ht
  rw [e,h0,sub_zero,sub_zero,le_div_iff₀ hx,zero_mul] at h
  exact h

private def gap (x : ℝ) := sin x - x * cos x
private def remainder (x : ℝ) := gap x - x^2 / 3 * sin x
private theorem gap_d (t : ℝ) : HasDerivAt gap (t * sin t) t := by
  unfold gap
  convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1
  ring

private theorem rem_d (t : ℝ) : HasDerivAt remainder (t/3 * gap t) t := by
  unfold remainder
  convert (gap_d t).sub (((hasDerivAt_pow 2 t).div_const 3).mul (hasDerivAt_sin t)) using 1
  unfold gap
  norm_num
  ring

private theorem gap_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) : 0 ≤ gap x := by
  refine endpoint hx gap_d (fun t ht => ?_) (by simp [gap])
  exact mul_nonneg ht.1.le (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])).le

private theorem rem_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) : 0 ≤ remainder x := by
  refine endpoint hx rem_d (fun t ht => ?_) (by simp [remainder,gap])
  exact mul_nonneg (div_nonneg ht.1.le (by norm_num)) (gap_pos ht.1 (ht.2.le.trans hu))

/-- Cubic correction for the cotangent on the full half interval. -/
theorem cot_upper {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) :
    cot x ≤ 1/x - x/3 - x^3/45 := by
  have h : 0 ≤ remainder x - x^4/45 * sin x := by
    apply endpoint (f := fun t => remainder t - t^4/45 * sin t)
      (g := fun t => t/3 * remainder t + t^3/45 * gap t) hx
    · intro t
      convert (rem_d t).sub (((hasDerivAt_pow 4 t).div_const 45).mul (hasDerivAt_sin t)) using 1
      unfold remainder gap
      norm_num
      ring
    · intro t ht
      have b := ht.1
      exact add_nonneg (mul_nonneg (by positivity) (rem_pos b (ht.2.le.trans hu)))
        (mul_nonneg (by positivity) (gap_pos b (ht.2.le.trans hu)))
    · simp [remainder,gap]
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith)
  rw [cot_eq_cos_div_sin,div_le_iff₀ hs]
  unfold remainder gap at h
  field_simp
  linarith only [h]

private theorem chord {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ π/4) :
    y * (√2 / 2) ≤ π/4 * sin y := by
  rcases hy.eq_or_lt with e|h
  · subst y; simp
  rcases hu.eq_or_lt with e|u
  · rw [e,sin_pi_div_four]
  let f : ℝ → ℝ := fun t => sin t/t
  let g : ℝ → ℝ := fun t => (cos t*t-sin t*1)/t^2
  have d (t : ℝ) (ht : y ≤ t) : HasDerivAt f (g t) t :=
    (hasDerivAt_sin t).div (hasDerivAt_id' t) (ne_of_gt (h.trans_le ht))
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g u
    (fun v hv => (d v hv.1).continuousAt.continuousWithinAt) (fun v hv => d v hv.1.le)
  have hg := gap_pos (h.trans ht.1) (by linarith [ht.2])
  unfold gap at hg
  have h' : g t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hg]) (sq_nonneg _)
  rw [e,div_le_iff₀ (sub_pos.mpr u),zero_mul,sub_nonpos] at h'
  unfold f at h'
  rw [sin_pi_div_four,div_le_div_iff₀ (by positivity) h] at h'
  linarith only [h']

theorem sine_parabola {a : ℝ} (h : a ∈ Icc (0:ℝ) 1) :
    sin (π*a) ≤ 4*a*(1-a) := by
  let y := |π*a-π/2| / 2
  have h₀ := mul_nonneg pi_pos.le h.1
  have h₁ : π*a ≤ π := (mul_le_mul_of_nonneg_left h.2 pi_pos.le).trans_eq (mul_one _)
  have hy : y ≤ π/4 := by
    unfold y
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
    constructor <;> linarith
  have ch := chord (by unfold y; positivity) hy
  have c2 := pow_le_pow_left₀ (by unfold y; positivity) ch 2
  rw [mul_pow,div_pow (√2) 2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_pow] at c2
  have sq : y^2 = (π*a-π/2)^2/4 := by
    unfold y
    rw [div_pow,sq_abs]
    norm_num
  rw [sq] at c2
  have cs := cos_two_mul' y
  rw [show 2*y = |π*a-π/2| by unfold y;ring,cos_abs,cos_sub_pi_div_two] at cs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pi_pos)
  rw [cs]
  linarith only [c2,congrArg (fun z : ℝ => π^2*z) (sin_sq_add_cos_sq y)]

end Wits.Gaussian.V14.Interpolation
end
end

/- Source module: V14NewGramHarmonic -/
@[expose] public section

open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxRecDepth 9000
set_option maxHeartbeats 6000000

def H (n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((j:ℝ)+1)
def level (n : ℕ) : ℝ :=
  (3+2*H n-1/n)/π - π/12 - π^3/1440*(1-1/(2*(n:ℝ)^2))

def upperSum : ℕ → ℕ
  | 0 => 0
  | i+1 => upperSum i + (1000000/(i+1)+1)

theorem majorize (n : ℕ) : H n ≤ (upperSum n:ℝ) / 1000000 := by
  induction n with
  | zero => simp [H,upperSum]
  | succ i ih =>
    have b : 1000000 ≤ (1000000/(i+1)+1)*(i+1) := by
      have e := Nat.mod_add_div 1000000 (i+1)
      have r := Nat.mod_lt 1000000 (Nat.succ_pos i)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (1000000/(i+1))]
      rw [Nat.add_comm ((i+1)*(1000000/(i+1)))]
      exact le_trans (le_of_eq e.symm) (Nat.add_le_add_right r.le _)
    have bb : 1 / ((i:ℝ)+1) ≤ ((1000000/(i+1)+1:ℕ):ℝ)/1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      exact_mod_cast b
    rw [H,sum_range_succ,upperSum,Nat.cast_add,add_div]
    exact add_le_add ih bb

theorem numerical {n m : ℕ} {u : ℝ} (e : upperSum n = m)
    (h : 0 ≤ 3+2*(m:ℝ)/1000000-1/n)
    (h' : 0 ≤ 1-1/(2*(n:ℝ)^2))
    (hu : (3+2*(m:ℝ)/1000000-1/n)/3.14-3.14/12-
          3.14^3/1440*(1-1/(2*(n:ℝ)^2)) < u) : level n < u := by
  have hm := majorize n
  rw [e] at hm
  have q : (3+2*H n-1/n)/π ≤ (3+2*(m:ℝ)/1000000-1/n)/3.14 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ pi_pos.le)
      (div_le_div_of_nonneg_left h (by norm_num) pi_gt_d2.le)
    linarith only [hm]
  exact lt_of_le_of_lt (sub_le_sub (sub_le_sub q (div_le_div_of_nonneg_right pi_gt_d2.le (by norm_num)))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 3) (by norm_num)) h')) hu

theorem level24 : level 24 < 3.1 := by
  apply numerical (m:=3775976)
  · decide +kernel
  all_goals norm_num

theorem level55 : level 55 < 3.6 := by
  apply numerical (m:=4593649)
  · decide +kernel
  all_goals norm_num

theorem level70 : level 70 < 4 := by
  apply numerical (m:=4832882)
  · decide +kernel
  all_goals norm_num

theorem level110 : level 110 < 4.1 := by
  apply numerical (m:=5282300)
  · decide +kernel
  all_goals norm_num

theorem level120 : level 120 < 4.1 := by
  apply numerical (m:=5368939)
  · decide +kernel
  all_goals norm_num

theorem level240 : level 240 < 4.6 := by
  apply numerical (m:=6060070)
  · decide +kernel
  all_goals norm_num
end Wits.Gaussian.V14.Interpolation
end
end

/- Source module: V14NewGramSums -/
@[expose] public section

open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def pairInv (a : ℝ) (i : ℕ) := 1 / ((i:ℝ)+a) + 1 / ((i:ℝ)+1-a)
def oddTerm (i : ℕ) : ℝ := 2*(i:ℝ)+1

private theorem pair_recip {a x : ℝ} (h : a ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    1/(x+a)+1/(x+1-a) ≤ 1/x + 1/(x+1) := by
  have p : 0 < x+a := add_pos hx h.1
  have q : 0 < x+1-a := by linarith [h.2]
  field_simp
  linarith only [mul_nonneg (mul_nonneg h.1.le (sub_nonneg.mpr h.2.le))
    (show 0 ≤ 2*x+1 by positivity)]

theorem reciprocal_sum {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n, pairInv a i ≤ 1/a + 1/(1-a) + (2*H n-1-1/n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with e|p
    · subst n; simp [pairInv,H]; norm_num
    have t : pairInv a n ≤ 1/(n:ℝ)+1/((n:ℝ)+1) := pair_recip h (by positivity)
    have u : H (n+1) = H n + 1/((n:ℝ)+1) := by rw [H,H,sum_range_succ]
    rw [sum_range_succ,u,Nat.cast_succ]
    linarith only [t,ih p]

theorem odd_total (n : ℕ) : ∑ i ∈ range n, oddTerm i = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,oddTerm,Nat.cast_succ]; ring

theorem odd_cubes (n : ℕ) :
    ∑ i ∈ range n, (oddTerm i)^3 = (n:ℝ)^2 * (2*(n:ℝ)^2-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,oddTerm,Nat.cast_succ]; ring

theorem cubic_pair (a : ℝ) (i : ℕ) :
    (oddTerm i)^3/4 ≤ ((i:ℝ)+a)^3 + ((i:ℝ)+1-a)^3 := by
  unfold oddTerm
  linarith only [mul_nonneg (show (0:ℝ) ≤ 2*i+1 by positivity) (sq_nonneg (2*a-1))]

theorem leading {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (2*H n - 1 - 1/n)/π - π/12 - π^3/1440*(1-1/(2*(n:ℝ)^2)) := by
  have H2 : (1.5:ℝ) ≤ H n := by
    have eq : H 2 = 1.5 := by norm_num [H,sum_range_succ]
    rw [←eq]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => by positivity)
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hi : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  have b : (1.5:ℝ)/3.15 ≤ (2*H n-1-1/n)/π :=
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.5) pi_pos pi_lt_d2.le).trans
      (div_le_div_of_nonneg_right (by linarith only [H2,hi]) pi_pos.le)
  have q : π^3/1440*(1-1/(2*(n:ℝ)^2)) ≤ 3.15^3/1440 := by
    apply le_trans (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ π^3/1440)
      (sub_le_self (1:ℝ) (show 0 ≤ 1/(2*(n:ℝ)^2) by positivity)))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3) (by norm_num)
  linarith only [b,q,pi_lt_d2]
end Wits.Gaussian.V14.Interpolation
end
end
