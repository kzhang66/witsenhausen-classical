/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Real.Basic
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import WitsBenchmark.V14Names


public import WitsBenchmark.EB_M


public import WitsBenchmark.V14BridgeTwoPhysical







/- Source module: ED -/
@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 3: shares, posterior mean and the bulk derivative of a finite mixture. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
noncomputable section
theorem mean_close {ι : Type} [Fintype ι] [Nonempty ι] {w w' f f' : ι → ℝ} {ε τ ρ A' : ℝ} (hw : ∀ i, 0 < w' i)
    (h : ∀ i, |w i-w' i| ≤ ε*w' i) (h₀ : 0 ≤ ε) (hε : ε < 1) (hf : ∀ i, |f i-f' i| ≤ τ)
    (hA : A' = (∑ i, w' i*f' i)/∑ i, w' i) (hρ : ∀ i, |f' i-A'| ≤ ρ) :
    0 < ∑ i, w' i ∧ |∑ i, w i-∑ i, w' i| ≤ ε*∑ i, w' i ∧ 0 < ∑ i, w i ∧
    |(∑ i, w i*f i)/(∑ i, w i)-A'| ≤ τ+ε*ρ/(1-ε) := by
  have hW : 0 < ∑ i, w' i := sum_pos (fun i _ => hw i) univ_nonempty
  have hd : |∑ i, w i-∑ i, w' i| ≤ ε*∑ i, w' i := by
    rw [← sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)
  have hl : (1-ε)*∑ i, w' i ≤ ∑ i, w i := by linarith [(abs_le.mp hd).1]
  have hs : 0 < ∑ i, w i := lt_of_lt_of_le (mul_pos (by linarith) hW) hl
  have hwi (i : ι) : 0 ≤ w i := by nlinarith [(abs_le.mp (h i)).1,hw i]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ i₀)
  refine ⟨hW,hd,hs,?_⟩
  have hz : ∑ i, w' i*(f' i-A') = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    rw [hA,mul_div_cancel₀ _ hW.ne',sub_self]
  have he : (∑ i, w i*f i)/(∑ i, w i)-A' = (∑ i, w i*(f i-f' i)+∑ i, (w i-w' i)*(f' i-A'))/∑ i, w i := by
    rw [eq_div_iff hs.ne',sub_mul,div_mul_cancel₀ _ hs.ne']
    have : ∑ i, (w i-w' i)*(f' i-A') = ∑ i, w i*f' i-A'*∑ i, w i := by
      have e : ∑ i, (w i-w' i)*(f' i-A') = ∑ i, w i*f' i-A'*∑ i, w i-∑ i, w' i*(f' i-A') := by
        rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [e,hz,sub_zero]
    rw [this]; simp only [mul_sub,sum_sub_distrib]; ring
  rw [he,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  have h₁ : |∑ i, w i*(f i-f' i)| ≤ τ*∑ i, w i := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (hwi i),mul_comm]; exact mul_le_mul_of_nonneg_right (hf i) (hwi i)
  have h₂ : |∑ i, (w i-w' i)*(f' i-A')| ≤ ε*ρ*∑ i, w' i := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,mul_right_comm]; exact mul_le_mul (h i) (hρ i) (abs_nonneg _) (mul_nonneg h₀ (hw i).le)
  have h₃ : ε*ρ*∑ i, w' i ≤ ε*ρ/(1-ε)*∑ i, w i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg h₀ hρ0]
  refine (abs_add_le _ _).trans ?_
  linarith
/-- unnormalised Gaussian -/
def gg (t : ℝ) : ℝ := Real.exp (-(t^2/2))
theorem gg_pos (t : ℝ) : 0 < gg t := Real.exp_pos _
theorem gg_shift (x d : ℝ) : gg (x-d) = gg x*Real.exp (x*d-d^2/2) := by
  unfold gg; rw [← Real.exp_add]; congr 1; ring
section mix
variable (m u : Fin 13 → Fin 48 → ℝ) (C : Fin 13 → ℝ) (y : ℝ)
def Wt (c : Fin 13) : ℝ := ∑ j, m c j*gg (y-u c j)
def Dt : ℝ := ∑ c, Wt m u y c
def Mu : ℝ := (∑ c, ∑ j, m c j*gg (y-u c j)*u c j)/Dt m u y
def Sh (c : Fin 13) : ℝ := Wt m u y c/Dt m u y
def Am (c : Fin 13) : ℝ := (∑ j, m c j*gg (y-u c j)*(u c j-C c))/Wt m u y c
def Bm (c : Fin 13) : ℝ := (∑ j, m c j*gg (y-u c j)*(u c j-C c)^2)/Wt m u y c
def Nu (c : Fin 13) : ℝ := C c-Mu m u y
/-- bulk derivative of cell c over the density -/
def Jt (c : Fin 13) : ℝ := (∑ j, m c j*(gg (y-u c j)*(1+(u c j-Mu m u y)*(y-u c j))))/Dt m u y
variable {m u y}
variable (hm : ∀ c j, 0 < m c j)
include hm
theorem Wt_pos (c : Fin 13) : 0 < Wt m u y c := sum_pos (fun j _ => mul_pos (hm c j) (gg_pos _)) univ_nonempty
theorem Dt_pos : 0 < Dt m u y := sum_pos (fun c _ => Wt_pos hm c) univ_nonempty
theorem Sh_pos (c : Fin 13) : 0 < Sh m u y c := div_pos (Wt_pos hm c) (Dt_pos hm)
theorem Sh_sum : ∑ c, Sh m u y c = 1 := by
  unfold Sh; rw [← sum_div]; exact div_self (Dt_pos hm).ne'
theorem Nu_eq (l : Fin 13) : Nu m u C y l = -∑ c, Sh m u y c*(C c-C l+Am m u C y c) := by
  have hD := (Dt_pos (u:=u) (y:=y) hm).ne'
  have h (c : Fin 13) : Sh m u y c*(C c-C l+Am m u C y c) = (∑ j, m c j*gg (y-u c j)*u c j)/Dt m u y-C l*Sh m u y c := by
    have hW := (Wt_pos (u:=u) (y:=y) hm c).ne'
    have : ∑ j, m c j*gg (y-u c j)*(u c j-C c) = ∑ j, m c j*gg (y-u c j)*u c j-C c*Wt m u y c := by
      unfold Wt; rw [mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    unfold Sh Am; rw [this]; field_simp; (try ring)
  rw [sum_congr rfl fun c _ => h c,sum_sub_distrib,← mul_sum,Sh_sum hm,← sum_div]
  unfold Nu Mu; ring
theorem Jt_eq (c : Fin 13) : Jt m u y c =
    Sh m u y c*(1+Nu m u C y c*(y-C c)+Am m u C y c*((y-C c)-Nu m u C y c)-Bm m u C y c) := by
  have hD := (Dt_pos (u:=u) (y:=y) hm).ne'
  have hW := (Wt_pos (u:=u) (y:=y) hm c).ne'
  have h : ∑ j, m c j*(gg (y-u c j)*(1+(u c j-Mu m u y)*(y-u c j))) =
      Wt m u y c*(1+Nu m u C y c*(y-C c))+(∑ j, m c j*gg (y-u c j)*(u c j-C c))*((y-C c)-Nu m u C y c)
        -∑ j, m c j*gg (y-u c j)*(u c j-C c)^2 := by
    unfold Wt; rw [sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold Nu; ring
  unfold Jt Sh Am Bm; rw [h]; field_simp; (try ring)
theorem edge_eq (c : Fin 13) (e : ℝ) {M : ℝ} (hM : 0 < M) : M*((e-Mu m u y)*gg (y-e))/Dt m u y =
    Sh m u y c*(gg (y-e)*M/Wt m u y c)*(Nu m u C y c+(e-C c)) := by
  have hD := (Dt_pos (u:=u) (y:=y) hm).ne'
  have hW := (Wt_pos (u:=u) (y:=y) hm c).ne'
  unfold Sh Nu; field_simp; (try ring)
end mix
end
end Wits.Gaussian.V14.Red.EP
end

/- Source module: EP -/
@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 6: one cell of the true source against the tabulated one. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
noncomputable section
/-- the true rule `m,u` lies in the box around the table `μ,d` with cell centres `C`, cell masses `M` -/
structure Src (m u μ d : Fin 13 → Fin 48 → ℝ) (C M σ : Fin 13 → ℝ) : Prop where
  m0 : ∀ c j, 0 < m c j
  μ0 : ∀ c j, 0 < μ c j
  M0 : ∀ c, 0 < M c
  du : ∀ c j, |u c j-C c-d c j| ≤ σ c
  dm : ∀ c j, |m c j-M c*μ c j| ≤ 0.00471*(M c*μ c j)
  dd : ∀ c j, |d c j|+σ c ≤ 0.1375
  s0 : ∀ c, 0 ≤ σ c
  s1 : ∀ c, σ c ≤ 0.00088
  hull : ∀ c, |C c| ≤ 44.75
variable {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ : Fin 13 → ℝ} {y x : ℝ}
def Po (μ d : Fin 13 → Fin 48 → ℝ) (c : Fin 13) (x : ℝ) (r : ℕ) : ℝ := ∑ j, μ c j*(cc (d c j)*Ex (x*d c j))*d c j^r
def eta (s x : ℝ) : ℝ := etaR s 0.1375 x
def eps (s x : ℝ) : ℝ := 1.00471*(1+eta s x)-1
theorem eta_pos {s : ℝ} (h : 0 ≤ s) (x : ℝ) : 0 < eta s x := by unfold eta etaR; positivity
theorem eta_small {s : ℝ} (h : 0 ≤ s) (h₁ : s ≤ 0.00088) (hx : |x| ≤ 8.85) : eta s x ≤ 0.02 := by
  unfold eta etaR
  have h₂ : s*(|x|+0.1375) ≤ 0.00088*(8.85+0.1375) := by gcongr
  have h₃ : (|x| *0.1375)^7 ≤ (8.85*0.1375)^7 := by gcongr
  norm_num at h₂ h₃ ⊢; linarith
theorem atom8 {s t t' : ℝ} (hx : |x| ≤ 8.85) (h₁ : s ≤ 0.00088) (ht : |t-t'| ≤ s) (ht' : |t'|+s ≤ 0.1375) :
    0 < cc t'*Ex (x*t') ∧ |gg (x-t)-gg x*(cc t'*Ex (x*t'))| ≤ eta s x*(gg x*(cc t'*Ex (x*t'))) := by
  have h₀ : 0 ≤ s := (abs_nonneg _).trans ht
  have h := atom (x:=x) (δ:=0.1375) (by nlinarith) ht ht' le_rfl (by
    have : s*(|x|+0.1375) ≤ 0.00088*(8.85+0.1375) := by gcongr
    linarith)
  refine ⟨h.1,?_⟩
  rw [gg_shift,← mul_sub,abs_mul,abs_of_pos (gg_pos x)]
  refine (mul_le_mul_of_nonneg_left h.2 (gg_pos x).le).trans (le_of_eq ?_)
  unfold eta; ring
theorem cell_real (h : Src m u μ d C M σ) (c : Fin 13) (hx : |x| ≤ 8.85) (hy : y = C c+x) :
    0 < Po μ d c x 0 ∧ |Wt m u y c/(M c*gg x)-Po μ d c x 0| ≤ eps (σ c) x*Po μ d c x 0 ∧
    |Am m u C y c-Po μ d c x 1/Po μ d c x 0| ≤ σ c+eps (σ c) x*(0.1375+|Po μ d c x 1/Po μ d c x 0|)/(1-eps (σ c) x) ∧
    |Bm m u C y c-Po μ d c x 2/Po μ d c x 0| ≤ 2*0.1375*σ c+eps (σ c) x*0.1375^2/(1-eps (σ c) x) := by
  have hM := h.M0 c
  have hg := gg_pos x
  have hη := eta_pos (h.s0 c) x
  have hη' := eta_small (h.s0 c) (h.s1 c) hx
  have hd (j : Fin 48) : |d c j| ≤ 0.1375 := by linarith [h.dd c j,h.s0 c]
  have hu (j : Fin 48) : |u c j-C c| ≤ 0.1375 := by
    have := abs_add_le (u c j-C c-d c j) (d c j)
    rw [sub_add_cancel] at this
    linarith [h.dd c j,h.du c j]
  let w (j : Fin 48) : ℝ := m c j*gg (y-u c j)/(M c*gg x)
  let w' (j : Fin 48) : ℝ := μ c j*(cc (d c j)*Ex (x*d c j))
  have hw' (j : Fin 48) : 0 < w' j := mul_pos (h.μ0 c j) (atom8 hx (h.s1 c) (h.du c j) (h.dd c j)).1
  have hw (j : Fin 48) : |w j-w' j| ≤ eps (σ c) x*w' j := by
    have h₁ := atom8 hx (h.s1 c) (h.du c j) (h.dd c j)
    have h₂ := h.dm c j
    have hq := h₁.1
    set q := cc (d c j)*Ex (x*d c j)
    have hy' : y-u c j = x-(u c j-C c) := by rw [hy]; ring
    have h₃ : |gg (y-u c j)/gg x-q| ≤ eta (σ c) x*q := by
      rw [hy',show gg (x-(u c j-C c))/gg x-q = (gg (x-(u c j-C c))-gg x*q)/gg x by field_simp,abs_div,abs_of_pos hg,div_le_iff₀ hg]
      refine h₁.2.trans (le_of_eq (by ring))
    have h₄ : |m c j/M c-μ c j| ≤ 0.00471*μ c j := by
      rw [show m c j/M c-μ c j = (m c j-M c*μ c j)/M c by field_simp,abs_div,abs_of_pos hM,div_le_iff₀ hM]
      exact h₂.trans (le_of_eq (by ring))
    have h₅ := three (c:=1) (c':=1) (r:=0) (h.μ0 c j).le hq.le zero_le_one h₄ h₃ (by simp) (by norm_num) hη.le le_rfl
    have e : w j = m c j/M c*(gg (y-u c j)/gg x)*1 := by simp only [w]; field_simp
    rw [e,show w' j = μ c j*q*1 by simp only [w',mul_one,q]]
    refine h₅.trans (le_of_eq ?_)
    unfold eps; ring
  have he0 : 0 ≤ eps (σ c) x := by unfold eps; linarith
  have he1 : eps (σ c) x < 1 := by unfold eps; linarith
  have hs : ∑ j, w j = Wt m u y c/(M c*gg x) := by simp only [w,Wt,sum_div]
  have hs' : ∑ j, w' j = Po μ d c x 0 := by simp only [w',Po,pow_zero,mul_one]
  have hP : 0 < Po μ d c x 0 := by rw [← hs']; exact sum_pos (fun j _ => hw' j) univ_nonempty
  have hrat (f : Fin 48 → ℝ) : (∑ j, w j*f j)/(∑ j, w j) = (∑ j, m c j*gg (y-u c j)*f j)/Wt m u y c := by
    have hz : M c*gg x ≠ 0 := (mul_pos hM hg).ne'
    have hW := (Wt_pos (u:=u) (y:=y) h.m0 c).ne'
    rw [hs,show ∑ j, w j*f j = (∑ j, m c j*gg (y-u c j)*f j)/(M c*gg x) by
      rw [sum_div]; exact sum_congr rfl fun j _ => by simp only [w]; ring]
    field_simp
  refine ⟨hP,?_,?_,?_⟩
  · have := (mean_close (f:=fun _ => 0) (f':=fun _ => 0) (τ:=0) (ρ:=0) (A':=0) hw' hw he0 he1 (by simp) (by simp) (by simp)).2.1
    rwa [hs,hs'] at this
  · have := (mean_close (f:=fun j => u c j-C c) (f':=fun j => d c j) (τ:=σ c) (ρ:=0.1375+|Po μ d c x 1/Po μ d c x 0|)
      (A':=Po μ d c x 1/Po μ d c x 0) hw' hw he0 he1 (h.du c) (by rw [hs']; simp only [Po,pow_one,w'])
      (fun j => (abs_sub _ _).trans (add_le_add (hd j) le_rfl))).2.2.2
    rwa [hrat] at this
  · have hsq (j : Fin 48) : |(u c j-C c)^2-d c j^2| ≤ 2*0.1375*σ c := by
      rw [sq_sub_sq,abs_mul,mul_comm]
      have := abs_add_le (u c j-C c) (d c j)
      calc |u c j-C c-d c j| *|u c j-C c+d c j| ≤ σ c*(0.1375+0.1375) :=
            mul_le_mul (h.du c j) (this.trans (add_le_add (hu j) (hd j))) (abs_nonneg _) (h.s0 c)
        _ = _ := by ring
    have hd2 (j : Fin 48) : 0 ≤ d c j^2 ∧ d c j^2 ≤ 0.1375^2 := ⟨sq_nonneg _,by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd j) 2⟩
    have hB : 0 ≤ Po μ d c x 2/Po μ d c x 0 ∧ Po μ d c x 2/Po μ d c x 0 ≤ 0.1375^2 := by
      constructor
      · exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (hw' j).le (hd2 j).1) hP.le
      · rw [div_le_iff₀ hP,← hs',mul_sum]
        exact sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd2 j).2 (hw' j).le
    have := (mean_close (f:=fun j => (u c j-C c)^2) (f':=fun j => d c j^2) (τ:=2*0.1375*σ c) (ρ:=0.1375^2)
      (A':=Po μ d c x 2/Po μ d c x 0) hw' hw he0 he1 hsq (by rw [hs']; simp only [Po,w'])
      (fun j => abs_le.mpr ⟨by linarith [(hd2 j).1,hB.2],by linarith [(hd2 j).2,hB.1]⟩)).2.2.2
    rwa [hrat] at this
/-- edge density over the cell weight -/
theorem edge_real (h : Src m u μ d C M σ) (c : Fin 13) (hx : |x| ≤ 8.85) (hy : y = C c+x) {t t' : ℝ}
    (ht : |t-C c-t'| ≤ σ c) (ht' : |t'|+σ c ≤ 0.1375) :
    |gg (y-t)*M c/Wt m u y c-cc t'*Ex (x*t')/Po μ d c x 0| ≤
      cc t'*Ex (x*t')/Po μ d c x 0*(eta (σ c) x+eps (σ c) x)/(1-eps (σ c) x) := by
  obtain ⟨hP,h₁,-,-⟩ := cell_real h c hx hy
  have h₂ := atom8 hx (h.s1 c) ht ht'
  rw [show x-(t-C c) = y-t by rw [hy]; ring] at h₂
  have hM := h.M0 c
  have hg := gg_pos x
  have hη := eta_pos (h.s0 c) x
  have hη' := eta_small (h.s0 c) (h.s1 c) hx
  have he0 : 0 ≤ eps (σ c) x := by unfold eps; linarith
  have he1 : eps (σ c) x < 1 := by unfold eps; linarith
  have hW := Wt_pos (u:=u) (y:=y) h.m0 c
  have hq := h₂.1
  set q := cc t'*Ex (x*t')
  set P := Po μ d c x 0
  set e := eps (σ c) x
  set n := eta (σ c) x
  set W := Wt m u y c/(M c*gg x) with hWd
  have hW' : 0 < W := by positivity
  have hWl : (1-e)*P ≤ W := by linarith [(abs_le.mp h₁).1]
  have hG : |gg (y-t)/gg x-q| ≤ n*q := by
    rw [show gg (y-t)/gg x-q = (gg (y-t)-gg x*q)/gg x by field_simp,abs_div,abs_of_pos hg,div_le_iff₀ hg]
    exact h₂.2.trans (le_of_eq (by ring))
  rw [show gg (y-t)*M c/Wt m u y c = gg (y-t)/gg x/W by rw [hWd]; field_simp; (try ring)]
  set g := gg (y-t)/gg x
  rw [show g/W-q/P = ((g-q)*P-q*(W-P))/(W*P) by field_simp; (try ring),abs_div,abs_of_pos (mul_pos hW' hP),div_le_iff₀ (mul_pos hW' hP)]
  have h₃ : |(g-q)*P-q*(W-P)| ≤ n*q*P+q*(e*P) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos hP]; exact mul_le_mul_of_nonneg_right hG hP.le
    · rw [abs_mul,abs_of_pos hq]; exact mul_le_mul_of_nonneg_left h₁ hq.le
  refine h₃.trans ?_
  have h1e : 1-e ≠ 0 := by linarith
  have h₄ : q/P*(n+e)/(1-e)*(W*P) = q*(n+e)*(W/(1-e)) := by
    rw [div_mul_eq_mul_div,div_eq_iff h1e,div_mul_eq_mul_div,mul_div_assoc',div_mul_cancel₀ _ h1e,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff hP.ne']; ring
  rw [h₄]
  have h₅ : P ≤ W/(1-e) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc n*q*P+q*(e*P) = q*(n+e)*P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₅ (by positivity)
end
end Wits.Gaussian.V14.Red.EP
end

/- Source module: EQ -/
@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 7: the program of one cell is correct. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
theorem bnd_spec {Q : Nat → Prop} {n : Nat} {k : Nat → Nat} (h : Q (k n)) : Q (bnd n k) := by rwa [bnd_eq]
/-- the full information on a forced ball -/
theorem fz_all {Q : Nat → Prop} {b : B3} {k : B3 → Nat}
    (hk : ∀ b' : B3, b'.c = b.c → b'.r = b.r → (b'.p:ℝ)+b'.n = |b.c| → Q (k b')) : Q (fz b k) := by
  rw [fz_eq]; exact hk _ (nrm_c b) rfl (nrm_abs b)
theorem fz_spec {Q : Nat → Prop} {b : B3} {x : ℝ} {k : B3 → Nat} (h : b.Holds x) (hk : ∀ b' : B3, b'.Holds x → Q (k b')) : Q (fz b k) := by
  rw [fz_eq]; exact hk _ h.nrm
theorem mag_ok {b : B3} {x : ℝ} (h : b.Holds x) : |x| *S ≤ mag b := by
  have := h.size; unfold mag; push_cast [Nat.add_eq]; exact this
theorem rel_ok {V E P : ℝ} {v e ep : ℕ} (hV : 0 ≤ V) (hE : 0 ≤ E) (h₁ : V*S ≤ v) (h₂ : E*S ≤ e) (h₃ : P*S ≤ ep) (h₄ : ep < S) :
    V*E/(1-P)*S ≤ rel v e ep := by
  have hS := S_pos
  have h₅ := (div_le' (Nat.mul v e) (Nat.sub S ep) (Nat.sub_pos_of_lt h₄)).2
  have h₆ : ((Nat.sub S ep : ℕ):ℝ) = (S:ℝ)-ep := Nat.cast_sub h₄.le
  have h₇ : (ep:ℝ) < S := by exact_mod_cast h₄
  rw [h₆] at h₅
  unfold rel
  set R := Nat.div (Nat.mul v e) (Nat.sub S ep)
  push_cast [Nat.add_eq,Nat.mul_eq] at h₅ ⊢
  have hP : (S:ℝ)-ep ≤ (1-P)*S := by linarith
  have hP' : 0 < 1-P := by
    by_contra h; push_neg at h; nlinarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hP']
  have h₈ : V*S*(E*S) ≤ (v:ℝ)*e := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
  have h₉ : (0:ℝ) ≤ (R:ℝ)+1 := by positivity
  have : V*E*S*S ≤ ((R:ℝ)+1)*(1-P)*S := by nlinarith [mul_le_mul_of_nonneg_left hP h₉]
  exact le_of_mul_le_mul_right this hS
theorem et_ok {σ x : ℝ} {sg m : ℕ} (hs : σ*S = sg) (hx : |x| = m/125) : (eta σ x+5/10^6)*S ≤ etN sg m := by
  have h₁ := (div_le' (Nat.mul (Nat.mul sg 102) (Nat.add (Nat.mul 16 m) 275)) 200000 (by norm_num)).2
  have h₂ := (div_le' (Nat.mul (Nat.pow m 7) 21426371106959261696) 6700000000000000000000000000000 (by norm_num)).2
  unfold etN eta etaR
  set A := Nat.div (Nat.mul (Nat.mul sg 102) (Nat.add (Nat.mul 16 m) 275)) 200000
  set B := Nat.div (Nat.mul (Nat.pow m 7) 21426371106959261696) 6700000000000000000000000000000
  simp only [Nat.add_eq,Nat.mul_eq,Nat.pow_eq] at h₁ h₂ ⊢
  push_cast at h₁ h₂ ⊢
  rw [hx,show (1.02*(σ*((m:ℝ)/125+0.1375))+((m:ℝ)/125*0.1375)^7/670+1/10^6+5/10^6)*(S:ℝ) =
    1.02*((σ*S)*((m:ℝ)/125+0.1375))+((m:ℝ)/125*0.1375)^7/670*S+6/10^6*S by ring,hs]
  have e : ((m:ℝ)/125*0.1375)^7/670*S = (m:ℝ)^7*21426371106959261696/6700000000000000000000000000000 := by
    rw [show (S:ℝ) = 1099511627776 by norm_num [S]]; ring
  rw [e,show (S:ℝ) = 1099511627776 by norm_num [S]]
  have h₃ : (m:ℝ)^7*21426371106959261696/6700000000000000000000000000000 ≤ B+1 := by rw [div_le_iff₀ (by norm_num)]; linarith
  have h₄ : 1.02*((sg:ℝ)*((m:ℝ)/125+0.1375)) ≤ A+1 := by nlinarith
  linarith
theorem ep_ok {σ x : ℝ} {et : ℕ} (h : (eta σ x+5/10^6)*S ≤ et) : eps σ x*S ≤ epN et := by
  have h₁ := (div_le' et 200 (by norm_num)).2
  unfold epN eps
  set A := Nat.div et 200
  simp only [Nat.add_eq]
  push_cast at h₁ ⊢
  have hS : (S:ℝ) = 1099511627776 := by norm_num [S]
  rw [hS] at h ⊢
  nlinarith
noncomputable section
/-- edge factor -/
def kap (x t : ℝ) : ℝ := cc t*Ex (x*t)
/-- the constants of a cell, seen from one side -/
structure CDok (μ d : Fin 13 → Fin 48 → ℝ) (σ eL eR : ℝ) (D : CD) (c : Fin 13) (s : ℝ) : Prop where
  q : ∀ m ≤ 1100, (poly D.pp D.pn m).Holds (Po μ d c (s*(m/125)) 0)
  a : ∀ m ≤ 1100, (poly D.ap D.an m).Holds (Po μ d c (s*(m/125)) 1)
  b : ∀ m ≤ 1100, (poly D.bp D.bn m).Holds (Po μ d c (s*(m/125)) 2)
  l : ∀ m ≤ 1100, (poly D.lp D.ln m).Holds (kap (s*(m/125)) eL)
  r : ∀ m ≤ 1100, (poly D.rp D.rn m).Holds (kap (s*(m/125)) eR)
  sg : σ*S = D.sg
  el : eL*S = (D.elp:ℝ)-D.eln
  er : eR*S = (D.erp:ℝ)-D.ern
  s : (D.neg = true ∧ s = -1) ∨ (D.neg = false ∧ s = 1)
  dl : |eL|+σ ≤ 0.1375
  dr : |eR|+σ ≤ 0.1375
theorem CDok.x {μ d : Fin 13 → Fin 48 → ℝ} {σ eL eR s : ℝ} {D : CD} {c : Fin 13} (h : CDok μ d σ eL eR D c s) (m : ℕ) :
    |s*((m:ℝ)/125)| = m/125 := by
  have : (0:ℝ) ≤ (m:ℝ)/125 := by positivity
  rcases h.s with h|h <;> rw [h.2] <;> simp [abs_of_nonneg this]
/-- what the program knows about one cell at one node -/
structure CVok (m u : Fin 13 → Fin 48 → ℝ) (C M : Fin 13 → ℝ) (y : ℝ) (c : Fin 13) (σ eL eR x P : ℝ) (v : CV) : Prop where
  q : v.q.Holds P
  q0 : v.q.n = 0
  q1 : v.q.r < v.q.p
  A : v.A.Holds (Am m u C y c)
  B : v.B.Holds (Bm m u C y c)
  gl : ∀ t, |t-C c-eL| ≤ σ → v.gl.Holds (gg (y-t)*M c/Wt m u y c)
  gr : ∀ t, |t-C c-eR| ≤ σ → v.gr.Holds (gg (y-t)*M c/Wt m u y c)
  l : kap x eL*S ≤ v.l ∧ (v.l:ℝ) ≤ kap x eL*S+6
  r : kap x eR*S ≤ v.r ∧ (v.r:ℝ) ≤ kap x eR*S+6
  et : (eta σ x+5/10^6)*S ≤ v.et
  ep : eps σ x*S ≤ v.ep
  ep1 : v.ep < S
  ete : v.et ≤ v.ep
theorem okc_iff {v : CV} (h : okc v = 0) : v.q.n = 0 ∧ 4 ≤ v.q.p ∧ v.ep < S := by
  unfold okc okq at h
  simp only [Nat.add_eq,Nat.sub_eq] at h
  omega
theorem kap_low {x t : ℝ} (hx : |x| ≤ 8.85) (ht : |t| ≤ 0.1375) : 0.26 ≤ kap x t := by
  have h₁ := (Ex_rel (z:=x*t) (Z:=8.85*0.1375) (by rw [abs_mul]; gcongr) (by norm_num)).1
  have h₂ := (cc_rel ht).1
  unfold kap; nlinarith
theorem edge_num {k : ℝ} (hk : 0.26 ≤ k) {b b' : B3} (h : b.Holds k) (h₁ : b'.c = b.c) (h₂ : b.r = 3) (h₃ : (b'.p:ℝ)+b'.n = |b.c|) :
    k*S ≤ (Nat.add b'.p 3 : ℕ) ∧ ((Nat.add b'.p 3 : ℕ):ℝ) ≤ k*S+6 := by
  unfold Holds at h
  rw [h₂] at h
  have h₄ := abs_le.mp h
  have hS : (S:ℝ) = 1099511627776 := by norm_num [S]
  push_cast [Nat.add_eq] at h₄ ⊢
  have hc : 0 < b.c := by nlinarith [h₄.2]
  rw [abs_of_pos hc] at h₃
  unfold B3.c at h₁ hc h₄ h₃
  have : (b'.n:ℝ) = 0 := by linarith
  constructor <;> linarith [h₄.1,h₄.2]
theorem cellK_spec {Q : Nat → Prop} {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ : Fin 13 → ℝ} {y eL eR s : ℝ} {D : CD} {c : Fin 13} {n : ℕ}
    {k : CV → Nat} (h : Src m u μ d C M σ) (hD : CDok μ d (σ c) eL eR D c s) (hn : n ≤ 1100) (hy : y = C c+s*(n/125))
    (hk : ∀ v, (okc v = 0 → CVok m u C M y c (σ c) eL eR (s*(n/125)) (Po μ d c (s*(n/125)) 0) v) → Q (k v)) : Q (cellK D n k) := by
  have hS := S_pos
  have hSn : (S:ℝ) = 1099511627776 := by norm_num [S]
  have hx := hD.x n
  have hx' : |s*((n:ℝ)/125)| ≤ 8.85 := by
    rw [hx]; have : (n:ℝ) ≤ 1100 := by exact_mod_cast hn
    linarith
  have hs0 := h.s0 c
  have hl := kap_low hx' (by linarith [hD.dl] : |eL| ≤ 0.1375)
  have hr := kap_low hx' (by linarith [hD.dr] : |eR| ≤ 0.1375)
  obtain ⟨hP,-,hA,hB⟩ := cell_real h c hx' hy
  have hEL := fun t ht => edge_real h c hx' hy (t:=t) ht hD.dl
  have hER := fun t ht => edge_real h c hx' hy (t:=t) ht hD.dr
  have hη := eta_pos hs0 (s*((n:ℝ)/125))
  have hε : 0 ≤ eps (σ c) (s*((n:ℝ)/125)) := by unfold eps; linarith
  have het := et_ok hD.sg hx
  have hep := ep_ok het
  have hqa := hD.a n hn; have hqb := hD.b n hn; have hql := hD.l n hn; have hqr := hD.r n hn; have hqq := hD.q n hn
  set x := s*((n:ℝ)/125)
  unfold cellK
  apply bnd_spec; apply bnd_spec
  generalize etN D.sg n = et at het hep ⊢
  have hete : et ≤ epN et := by unfold epN; simp only [Nat.add_eq]; omega
  generalize epN et = ep at hep hete ⊢
  apply fz_all; intro q hq₁ hq₂ hq₃
  have hq : q.Holds (Po μ d c x 0) := by unfold Holds at hqq ⊢; rwa [hq₁,hq₂]
  have hq4 : q.r = 3 := hq₂
  have hηS : eta (σ c) x*S ≤ et := by nlinarith
  -- divisions make sense only when the checks hold
  have hdiv {a : B3} {z : ℝ} (ha : a.Holds z) (h₀ : q.n = 0 ∧ 4 ≤ q.p) : (div3 a q).Holds (z/Po μ d c x 0) :=
    ha.div hq h₀.1 (by omega)
  unfold cellK1
  apply fz_all; intro a ha₁ ha₂ _
  apply fz_all; intro A hA₁ hA₂ _
  have hAA : (q.n = 0 ∧ 4 ≤ q.p) → ep < S → A.Holds (Am m u C y c) := by
    intro h₀ h₁
    have ha : a.Holds (Po μ d c x 1/Po μ d c x 0) := by have := hdiv hqa h₀; unfold Holds at this ⊢; rwa [ha₁,ha₂]
    have h₂ := mag_ok ha
    have h₃ : (wid a (Nat.add D.sg (rel (Nat.add dN (mag a)) ep ep))).Holds (Am m u C y c) := by
      apply ha.wid
      refine (mul_le_mul_of_nonneg_right hA hS.le).trans ?_
      have h₄ := rel_ok (v:=Nat.add dN (mag a)) (V:=0.1375+|Po μ d c x 1/Po μ d c x 0|) (by positivity) hε
        (by push_cast [Nat.add_eq]; rw [add_mul]; refine add_le_add ?_ h₂; rw [hSn]; norm_num [dN]) hep hep h₁
      push_cast [Nat.add_eq]
      rw [add_mul,hD.sg,mul_comm (eps (σ c) x)]
      exact add_le_add le_rfl h₄
    unfold Holds at h₃ ⊢; rwa [hA₁,hA₂]
  unfold cellK2
  apply fz_all; intro b hb₁ hb₂ _
  apply fz_all; intro B hB₁ hB₂ _
  have hBB : (q.n = 0 ∧ 4 ≤ q.p) → ep < S → B.Holds (Bm m u C y c) := by
    intro h₀ h₁
    have hb : b.Holds (Po μ d c x 2/Po μ d c x 0) := by have := hdiv hqb h₀; unfold Holds at this ⊢; rwa [hb₁,hb₂]
    have h₃ : (wid b (Nat.add (Nat.add (Nat.div (Nat.mul 11 D.sg) 40) 1) (rel d2N ep ep))).Holds (Bm m u C y c) := by
      apply hb.wid
      refine (mul_le_mul_of_nonneg_right hB hS.le).trans ?_
      have h₄ := rel_ok (v:=d2N) (V:=0.1375^2) (by positivity) hε (by rw [hSn]; norm_num [d2N]) hep hep h₁
      have h₅ := (div_le' (Nat.mul 11 D.sg) 40 (by norm_num)).2
      push_cast [Nat.add_eq,Nat.mul_eq] at h₅ ⊢
      rw [add_mul,mul_comm (eps (σ c) x)]
      refine add_le_add ?_ h₄
      rw [mul_assoc,hD.sg]
      linarith
    unfold Holds at h₃ ⊢; rwa [hB₁,hB₂]
  have hedge {eT : ℝ} (heT : 0.26 ≤ kap x eT) (hET : ∀ t, |t-C c-eT| ≤ σ c → |gg (y-t)*M c/Wt m u y c-cc eT*Ex (x*eT)/Po μ d c x 0| ≤
      cc eT*Ex (x*eT)/Po μ d c x 0*(eta (σ c) x+eps (σ c) x)/(1-eps (σ c) x)) {g : B3} (hg : (q.n = 0 ∧ 4 ≤ q.p) → g.Holds (kap x eT/Po μ d c x 0)) {G : B3}
      (hG₁ : G.c = (wid g (rel (mag g) (Nat.add et ep) ep)).c) (hG₂ : G.r = (wid g (rel (mag g) (Nat.add et ep) ep)).r) :
      (q.n = 0 ∧ 4 ≤ q.p) → ep < S → ∀ t, |t-C c-eT| ≤ σ c → G.Holds (gg (y-t)*M c/Wt m u y c) := by
    intro h₀ h₁ t ht
    have hg' := hg h₀
    have h₃ : (wid g (rel (mag g) (Nat.add et ep) ep)).Holds (gg (y-t)*M c/Wt m u y c) := by
      apply hg'.wid
      refine (mul_le_mul_of_nonneg_right (hET t ht) hS.le).trans ?_
      have hpos : 0 ≤ kap x eT/Po μ d c x 0 := by positivity
      exact rel_ok (v:=mag g) (V:=kap x eT/Po μ d c x 0) hpos (by positivity) (by have := mag_ok hg'; rwa [abs_of_nonneg hpos] at this)
        (by push_cast [Nat.add_eq]; rw [add_mul]; exact add_le_add hηS hep) hep h₁
    unfold Holds at h₃ ⊢; rwa [hG₁,hG₂]
  unfold cellK3
  apply fz_all; intro l hl₁ hl₂ hl₃
  have hll : l.Holds (kap x eL) := by unfold Holds at hql ⊢; rwa [hl₁,hl₂]
  apply fz_all; intro g hg₁ hg₂ _
  apply fz_all; intro gl hgl₁ hgl₂ _
  have hgl := hedge hl hEL (g:=g) (fun h₀ => by have := hdiv hll h₀; unfold Holds at this ⊢; rwa [hg₁,hg₂]) hgl₁ hgl₂
  apply bnd_spec
  unfold cellK4
  apply fz_all; intro r hr₁ hr₂ hr₃
  have hrr : r.Holds (kap x eR) := by unfold Holds at hqr ⊢; rwa [hr₁,hr₂]
  apply fz_all; intro g' hg'₁ hg'₂ _
  apply fz_all; intro gr hgr₁ hgr₂ _
  have hgr := hedge hr hER (g:=g') (fun h₀ => by have := hdiv hrr h₀; unfold Holds at this ⊢; rwa [hg'₁,hg'₂]) hgr₁ hgr₂
  apply bnd_spec
  apply hk
  intro ho
  obtain ⟨o₁,o₂,o₃⟩ := okc_iff ho
  exact ⟨hq,o₁,by change q.r < q.p; change 4 ≤ q.p at o₂; omega,hAA ⟨o₁,o₂⟩ o₃,hBB ⟨o₁,o₂⟩ o₃,hgl ⟨o₁,o₂⟩ o₃,hgr ⟨o₁,o₂⟩ o₃,
    edge_num hl hql hl₁ rfl hl₃,edge_num hr hqr hr₁ rfl hr₃,het,hep,o₃,hete⟩
end
end Wits.Gaussian.V14.Red.EP
end

/- Source module: ER -/
@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 8: the test side of one node. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
noncomputable section
theorem tri {T g κ L L' f f' η β k ρ F : ℝ} (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hT : |T-g*κ| ≤ η*(g*κ)) (hη : 0 ≤ η)
    (hL : |L-L'| ≤ β) (hL' : |L'| ≤ k) (hf : |f-f'| ≤ ρ) (hF : |f| ≤ F) :
    |T*L*f-g*(κ*(L'*f'))| ≤ g*(κ*(k*ρ+(η*(k+β)+β)*F)) := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans hL
  have hk : 0 ≤ k := (abs_nonneg _).trans hL'
  have hF0 : 0 ≤ F := (abs_nonneg _).trans hF
  have h₁ : |L| ≤ k+β := by have := abs_add_le (L-L') L'; rw [sub_add_cancel] at this; linarith
  rw [show T*L*f-g*(κ*(L'*f')) = (T-g*κ)*L*f+(g*κ*((L-L')*f)+g*κ*(L'*(f-f'))) by ring]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  have hgk : 0 ≤ g*κ := mul_nonneg hg hκ
  have e₁ : |(T-g*κ)*L*f| ≤ η*(g*κ)*(k+β)*F := by rw [abs_mul,abs_mul]; gcongr
  have e₂ : |g*κ*((L-L')*f)| ≤ g*κ*(β*F) := by rw [abs_mul,abs_of_nonneg hgk,abs_mul]; gcongr
  have e₃ : |g*κ*(L'*(f-f'))| ≤ g*κ*(k*ρ) := by rw [abs_mul,abs_of_nonneg hgk,abs_mul]; gcongr
  refine (add_le_add e₁ (add_le_add e₂ e₃)).trans (le_of_eq (by ring))
theorem shr_up (x : ℕ) : (x:ℝ) ≤ ((shr x:ℕ):ℝ)*S+S := (shr_le x).2
/-- one row of radii: `F` is the ball of the functional `f`, `V` the rounded product of the balls of `ν` and `f` -/
theorem row_ok {T g κ L L' f v' q : ℝ} {kp kf be et : ℕ} {F : B3} (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hT : |T-g*κ| ≤ et/S*(g*κ))
    (hk : κ*S ≤ kp) (hL : |L-L'| *S ≤ be) (hL' : |L'| *S ≤ kf) (hf : F.Holds f) (hv : |v'-L'*(F.c/S)| *S ≤ q) (hq : q ≤ 64) :
    |T*L*f-g*(κ*v')| ≤ g*(((kbN kp kf:ℕ):ℝ)*F.r+(rkN kp kf be et:ℕ)*(mag F:ℕ)+64*kp)/S^2 := by
  have hS := S_pos
  have hq0 : 0 ≤ q := le_trans (by positivity) hv
  have h₁ := tri (f':=F.c/S) (η:=et/S) (β:=be/S) (k:=kf/S) (ρ:=F.r/S) (F:=(mag F:ℕ)/S) hg hκ hT (by positivity)
    (by rwa [le_div_iff₀ hS]) (by rwa [le_div_iff₀ hS])
    (by rw [show f-F.c/S = (f*S-F.c)/S by field_simp,abs_div,abs_of_pos hS]; exact div_le_div_of_nonneg_right hf hS.le)
    (by rw [le_div_iff₀ hS]; exact mag_ok hf)
  have h₂ : |g*(κ*(L'*(F.c/S)))-g*(κ*v')| ≤ g*(κ*(q/S)) := by
    rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hg,abs_of_nonneg hκ,abs_sub_comm]
    gcongr; rwa [le_div_iff₀ hS]
  have h₃ := (abs_sub_le (T*L*f) (g*(κ*(L'*(F.c/S)))) (g*(κ*v'))).trans (add_le_add h₁ h₂)
  refine h₃.trans ?_
  rw [← mul_add,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hg
  rw [← mul_add,le_div_iff₀ (by positivity)]
  have b₁ := shr_up (Nat.mul kp kf)
  have b₂ := shr_up (Nat.mul et (Nat.add kf be))
  have b₃ := shr_up (Nat.mul kp (Nat.add (Nat.add (shr (Nat.mul et (Nat.add kf be))) 1) be))
  unfold kbN rkN
  set a₂ := shr (Nat.mul et (Nat.add kf be))
  set a₃ := shr (Nat.mul kp (Nat.add (Nat.add a₂ 1) be))
  set a₁ := shr (Nat.mul kp kf)
  push_cast [Nat.add_eq,Nat.mul_eq] at b₁ b₂ b₃ ⊢
  have hkS : 0 ≤ κ*S := by positivity
  have hr : (0:ℝ) ≤ F.r := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ (mag F:ℕ) := Nat.cast_nonneg _
  have e : κ*((kf:ℝ)/S*(F.r/S)+((et:ℝ)/S*(kf/S+be/S)+be/S)*((mag F:ℕ)/S)+q/S)*S^2 =
      κ*S*(kf*(F.r:ℝ))/S+κ*S*(((et:ℝ)*(kf+be)/S+be)*(mag F:ℕ))/S+κ*S*q := by field_simp; (try ring)
  rw [e]
  have c₁ : κ*S*(kf*(F.r:ℝ))/S ≤ (a₁+1)*F.r := by
    rw [div_le_iff₀ hS]
    calc κ*S*(kf*(F.r:ℝ)) ≤ kp*(kf*F.r) := by gcongr
      _ = (kp*kf)*F.r := by ring
      _ ≤ (a₁*S+S)*F.r := by gcongr
      _ = _ := by ring
  have c₂ : κ*S*(((et:ℝ)*(kf+be)/S+be)*(mag F:ℕ))/S ≤ (a₃+1)*(mag F:ℕ) := by
    rw [div_le_iff₀ hS]
    have : (et:ℝ)*(kf+be)/S ≤ a₂+1 := by rw [div_le_iff₀ hS]; linarith
    calc κ*S*(((et:ℝ)*(kf+be)/S+be)*(mag F:ℕ)) ≤ kp*((a₂+1+be)*(mag F:ℕ)) := by gcongr
      _ = (kp*(a₂+1+be))*(mag F:ℕ) := by ring
      _ ≤ (a₃*S+S)*(mag F:ℕ) := by gcongr
      _ = _ := by ring
  have c₃ : κ*S*q ≤ 64*kp := by
    calc κ*S*q ≤ kp*64 := by gcongr
      _ = _ := by ring
  linarith
theorem mul3_c (a b : B3) : |(mul3 a b).c*S-a.c*b.c| ≤ S := by
  have h₁ := shr_le (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n))
  have h₂ := shr_le (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
  simp only [mul3,B3.c]
  set P := shr (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n))
  set N := shr (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
  push_cast [Nat.add_eq,Nat.mul_eq] at h₁ h₂ ⊢
  exact abs_le.mpr ⟨by nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2],by nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2]⟩
theorem c_div {F : B3} {z : ℝ} (h : F.Holds z) : |z-F.c/S| *S ≤ F.r := by
  rw [show |z-F.c/S| *(S:ℝ) = |(z-F.c/S)*S| by rw [abs_mul,abs_of_pos S_pos],sub_mul,div_mul_cancel₀ _ S_pos.ne']
  exact h
theorem Ex_mono {a b : ℝ} (h : |a| ≤ b) : Ex a ≤ Ex b := by
  unfold Ex
  refine sum_le_sum fun r _ => ?_
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) (Nat.cast_nonneg _)
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h _
theorem shr90 (x : ℕ) : ((Nat.shiftRight x 90:ℕ):ℝ)*2^90 ≤ x ∧ (x:ℝ) ≤ ((Nat.shiftRight x 90:ℕ)+1)*2^90 := by
  have h : Nat.shiftRight x 90 = x/2^90 := Nat.shiftRight_eq_div_pow _ _
  have h₁ := Nat.div_mul_le_self x (2^90)
  have h₂ := Nat.lt_div_mul_add (a:=x) (b:=2^90) (by positivity)
  rw [h]
  generalize x/2^90 = q at h₁ h₂ ⊢
  constructor
  · exact_mod_cast h₁
  · rw [add_mul,one_mul]; exact_mod_cast h₂.le
/-- bound of the source factor over a cell -/
theorem kap_num {x t : ℝ} {n : ℕ} (hx : |x| = n/125) (hn : n ≤ 1100) (ht : |t| ≤ 0.1375) :
    kap x t*S ≤ (Nat.add (Nat.shiftRight (hr KL n) 90) 4 : ℕ) := by
  have h₁ : Ex (x*t) ≤ Ex ((n:ℝ)/125*0.1375) := Ex_mono (by rw [abs_mul,hx]; gcongr)
  have h₂ : cc t ≤ 1 := by
    have : t^2 ≤ 0.1375^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    unfold cc; norm_num at this; nlinarith [sq_nonneg t]
  have h₃ : 0 ≤ Ex ((n:ℝ)/125*0.1375) := by unfold Ex; positivity
  have h₀ := (cc_rel ht).1
  have h₄ : kap x t ≤ Ex ((n:ℝ)/125*0.1375) := by
    unfold kap
    rcases le_total 0 (Ex (x*t)) with h|h
    · nlinarith
    · nlinarith
  refine (mul_le_mul_of_nonneg_right h₄ S_pos.le).trans ?_
  have h₅ : Ex ((n:ℝ)/125*0.1375)*2^130 ≤ (hr KL n:ℕ) := by
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    simp only [hr,KL,Ex,sum_range_succ,range_zero,sum_empty,Nat.factorial,Nat.add_eq,Nat.mul_eq]
    push_cast
    have p1 : (0:ℝ) ≤ n^2 := by positivity
    have p2 : (0:ℝ) ≤ n^3 := by positivity
    have p3 : (0:ℝ) ≤ n^4 := by positivity
    have p4 : (0:ℝ) ≤ n^5 := by positivity
    have p5 : (0:ℝ) ≤ n^6 := by positivity
    ring_nf
    norm_num
    linarith
  have h₇ := (shr90 (hr KL n)).2
  rw [show (S:ℝ) = 2^40 by norm_num [S]]
  push_cast [Nat.add_eq]
  generalize Nat.shiftRight (hr KL n) 90 = K at h₇ ⊢
  have : Ex ((n:ℝ)/125*0.1375)*2^130 ≤ ((K:ℝ)+1)*2^90 := h₅.trans h₇
  nlinarith
end
end Wits.Gaussian.V14.Red.EP
end

/- Source module: EU -/
@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 10000
/-! Endpoint matrix, part 9: a cell as test cell. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
noncomputable section
/-- the three tests, without the unit factor of the density -/
def ker (y μ t : ℝ) : ℝ := (1+(t-μ)*(y-t))*gg (y-t)
def edg (y μ t : ℝ) : ℝ := (t-μ)*gg (y-t)
def slo (y μ t : ℝ) : ℝ := (t-μ)*(1+(t-μ)*(y-t)/2)*gg (y-t)
def FV.at (F : FV) : Fin 6 → B3 := ![F.a0,F.a1,F.a2,F.a3,F.a4,F.a5]
/-- unit of the radii -/
def UU : ℝ := S^2*2^100
structure TestOK (y μ Cc σ eL eR x g : ℝ) (f : Fin 6 → ℝ) (F V : FV) (L : List ℕ) : Prop where
  node : ∀ (i : Fin 6) t d', |t-Cc-d'| ≤ σ → |d'|+σ ≤ 0.1375 →
    |ker y μ t*f i-g*(kap x d'*((1+d'*x-d'^2)*((F.at i).c/S)+(x-d')*((V.at i).c/S)))| ≤ L.getD i 0/UU
  left : ∀ (i : Fin 6) t, |t-Cc-eL| ≤ σ → |edg y μ t*f i-g*(kap x eL*((V.at i).c/S+eL*((F.at i).c/S)))| ≤ L.getD (6+i) 0/UU
  right : ∀ (i : Fin 6) t, |t-Cc-eR| ≤ σ → |edg y μ t*f i-g*(kap x eR*((V.at i).c/S+eR*((F.at i).c/S)))| ≤ L.getD (12+i) 0/UU
  sleft : ∀ t, |t-Cc-eL| ≤ σ → |slo y μ t-((L.getD 18 0:ℝ)-L.getD 19 0)/UU| ≤ L.getD 20 0/UU
  sright : ∀ t, |t-Cc-eR| ≤ σ → |slo y μ t-((L.getD 21 0:ℝ)-L.getD 22 0)/UU| ≤ L.getD 23 0/UU
/-- the table value of the Gaussian -/
def PHok (ph n : ℕ) : Prop := 1 ≤ ph ∧ |gg ((n:ℝ)/125)*2^100-(ph:ℝ)| ≤ (ph:ℝ)/10^10
theorem gg_even {x : ℝ} {n : ℕ} (h : |x| = n/125) : gg x = gg ((n:ℝ)/125) := by unfold gg; rw [← h,sq_abs]
/-- the actual Gaussian at a test point against the table -/
theorem gauss_near {y x Cc t d' s : ℝ} {ph n et : ℕ} (hp : PHok ph n) (hx : |x| = n/125) (hx' : |x| ≤ 8.85) (hy : y = Cc+x) (hs : s ≤ 0.00088)
    (ht : |t-Cc-d'| ≤ s) (hd : |d'|+s ≤ 0.1375) (he : (eta s x+5/10^6)*S ≤ et) :
    0 < kap x d' ∧ |gg (y-t)-(ph:ℝ)/2^100*kap x d'| ≤ ((et:ℝ)-1000)/S*((ph:ℝ)/2^100*kap x d') := by
  have hS := S_pos
  obtain ⟨h₁,h₂⟩ := atom8 (x:=x) hx' hs ht hd
  rw [show x-(t-Cc) = y-t by rw [hy]; ring] at h₂
  have hη := eta_pos ((abs_nonneg _).trans ht) x
  have hη' := eta_small ((abs_nonneg _).trans ht) hs hx'
  have he' : eta s x+4/10^6 ≤ ((et:ℝ)-1000)/S := by
    rw [le_div_iff₀ hS]; rw [show (S:ℝ) = 1099511627776 by norm_num [S]] at he ⊢; linarith
  have hg : |gg x-(ph:ℝ)/2^100| ≤ 1/10^10*((ph:ℝ)/2^100) := by
    rw [gg_even hx,show gg ((n:ℝ)/125)-(ph:ℝ)/2^100 = (gg ((n:ℝ)/125)*2^100-(ph:ℝ))/2^100 by field_simp,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^100),
      div_le_iff₀ (by positivity)]
    refine hp.2.trans (le_of_eq ?_); field_simp; (try ring)
  change 0 < kap x d' at h₁
  change |gg (y-t)-gg x*kap x d'| ≤ eta s x*(gg x*kap x d') at h₂
  refine ⟨h₁,?_⟩
  set κ := kap x d'
  set g : ℝ := ph/2^100
  have hg0 : 0 ≤ g := by positivity
  have h₃ := (abs_le.mp hg)
  have h₄ : gg x*κ ≤ (1+1/10^10)*(g*κ) := by nlinarith
  have h₅ : |gg x*κ-g*κ| ≤ 1/10^10*(g*κ) := by rw [← sub_mul,abs_mul,abs_of_pos h₁]; nlinarith
  refine (abs_sub_le _ (gg x*κ) _).trans ?_
  have h₆ : 0 ≤ g*κ := by positivity
  have h₇ : eta s x*(gg x*κ) ≤ eta s x*((1+1/10^10)*(g*κ)) := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right he' h₆]
theorem ball_at {ν t s : ℝ} {nu : B3} (h : nu.Holds ν) {a : B3} {e : ℝ} {sg : ℕ} (ha : e*S = a.c) (hsg : s*S = sg) (har : a.r = sg+1) (ht : |t-e| ≤ s) :
    (add3 nu a).Holds (ν+t) := by
  refine h.add ?_
  unfold Holds
  rw [← ha,← sub_mul,abs_mul,abs_of_pos S_pos,har]
  push_cast
  rw [← hsg]
  have := mul_le_mul_of_nonneg_right ht S_pos.le
  linarith
/-- the radius list -/
def radL (F : FV) (ph kp kf be l r et : ℕ) (dl dr sl sr : B3) : List ℕ :=
  [ph*(kbN kp kf*F.a0.r+rkN kp kf be et*mag F.a0+64*kp),ph*(kbN kp kf*F.a1.r+rkN kp kf be et*mag F.a1+64*kp),ph*(kbN kp kf*F.a2.r+rkN kp kf be et*mag F.a2+64*kp),
   ph*(kbN kp kf*F.a3.r+rkN kp kf be et*mag F.a3+64*kp),ph*(kbN kp kf*F.a4.r+rkN kp kf be et*mag F.a4+64*kp),ph*(kbN kp kf*F.a5.r+rkN kp kf be et*mag F.a5+64*kp),
   ph*(kbN l (dl.p+dl.n)*F.a0.r+rkN l (dl.p+dl.n) dl.r et*mag F.a0+64*l),ph*(kbN l (dl.p+dl.n)*F.a1.r+rkN l (dl.p+dl.n) dl.r et*mag F.a1+64*l),
   ph*(kbN l (dl.p+dl.n)*F.a2.r+rkN l (dl.p+dl.n) dl.r et*mag F.a2+64*l),ph*(kbN l (dl.p+dl.n)*F.a3.r+rkN l (dl.p+dl.n) dl.r et*mag F.a3+64*l),
   ph*(kbN l (dl.p+dl.n)*F.a4.r+rkN l (dl.p+dl.n) dl.r et*mag F.a4+64*l),ph*(kbN l (dl.p+dl.n)*F.a5.r+rkN l (dl.p+dl.n) dl.r et*mag F.a5+64*l),
   ph*(kbN r (dr.p+dr.n)*F.a0.r+rkN r (dr.p+dr.n) dr.r et*mag F.a0+64*r),ph*(kbN r (dr.p+dr.n)*F.a1.r+rkN r (dr.p+dr.n) dr.r et*mag F.a1+64*r),
   ph*(kbN r (dr.p+dr.n)*F.a2.r+rkN r (dr.p+dr.n) dr.r et*mag F.a2+64*r),ph*(kbN r (dr.p+dr.n)*F.a3.r+rkN r (dr.p+dr.n) dr.r et*mag F.a3+64*r),
   ph*(kbN r (dr.p+dr.n)*F.a4.r+rkN r (dr.p+dr.n) dr.r et*mag F.a4+64*r),ph*(kbN r (dr.p+dr.n)*F.a5.r+rkN r (dr.p+dr.n) dr.r et*mag F.a5+64*r),
   ph*l*sl.p,ph*l*sl.n,ph*l*(shr (et*mag sl)+1+sl.r),ph*r*sr.p,ph*r*sr.n,ph*r*(shr (et*mag sr)+1+sr.r)]
theorem rad_eq (F : FV) (ph kp kf be l r et : ℕ) (dl dr sl sr : B3) :
    (Nat.add (Nat.mul ph (rowN (kbN kp kf) (rkN kp kf be et) kp (packL X (rad F)) (packL X (mags F))))
     (Nat.add (Nat.mul (Nat.pow X 6) (Nat.mul ph (rowN (kbN l (Nat.add dl.p dl.n)) (rkN l (Nat.add dl.p dl.n) dl.r et) l (packL X (rad F)) (packL X (mags F)))))
     (Nat.add (Nat.mul (Nat.pow X 12) (Nat.mul ph (rowN (kbN r (Nat.add dr.p dr.n)) (rkN r (Nat.add dr.p dr.n) dr.r et) r (packL X (rad F)) (packL X (mags F)))))
      (Nat.mul (Nat.pow X 18) (packL X [Nat.mul (Nat.mul ph l) sl.p,Nat.mul (Nat.mul ph l) sl.n,Nat.mul (Nat.mul ph l) (Nat.add (Nat.add (shr (Nat.mul et (mag sl))) 1) sl.r),
        Nat.mul (Nat.mul ph r) sr.p,Nat.mul (Nat.mul ph r) sr.n,Nat.mul (Nat.mul ph r) (Nat.add (Nat.add (shr (Nat.mul et (mag sr))) 1) sr.r)])))))
     = packL X (radL F ph kp kf be l r et dl dr sl sr) := by
  simp only [radL,rowN,packL,hr,rad,mags,Nat.add_eq,Nat.mul_eq,Nat.pow_eq]
  generalize kbN kp kf = b₁; generalize rkN kp kf be et = b₂
  generalize kbN l (dl.p+dl.n) = b₃; generalize rkN l (dl.p+dl.n) dl.r et = b₄
  generalize kbN r (dr.p+dr.n) = b₅; generalize rkN r (dr.p+dr.n) dr.r et = b₆
  generalize X = Z
  ring
theorem slB_ok {D' x τ : ℝ} {dl xb e : B3} (h₁ : dl.Holds D') (h₂ : xb.Holds x) (h₃ : e.Holds τ) : (slB dl xb e).Holds (D'*(1+D'*(x-τ)/2)) := by
  have h := h₁.mul (Holds.one.add ((h₁.mul (h₂.add h₃.neg)).frac (k:=1) (d:=2) (by norm_num)))
  unfold slB
  convert h using 1
  push_cast; ring
/-- one slope digit triple -/
theorem slope_ok {T κ v : ℝ} {ph l et : ℕ} {sl : B3} (hT : |T-(ph:ℝ)/2^100*κ| ≤ ((et:ℝ)-1000)/S*((ph:ℝ)/2^100*κ))
    (hl : κ*S ≤ l ∧ (l:ℝ) ≤ κ*S+6) (hκ1 : 0.26 ≤ κ) (hv : sl.Holds v) :
    |v*T-(((ph*l*sl.p:ℕ):ℝ)-(ph*l*sl.n:ℕ))/UU| ≤ (ph*l*(shr (et*mag sl)+1+sl.r):ℕ)/UU := by
  have hS := S_pos
  have hg : (0:ℝ) ≤ (ph:ℝ)/2^100 := by positivity
  set g := (ph:ℝ)/2^100 with hgd
  have h₁ : |g*κ-g*(l/S)| ≤ 24/S*(g*κ) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hg,show κ-l/S = (κ*S-l)/S by field_simp,abs_div,abs_of_pos hS]
    have : |κ*S-l| ≤ 6 := abs_le.mpr ⟨by linarith,by linarith⟩
    calc g*(|κ*S-l|/S) ≤ g*(6/S) := by gcongr
      _ ≤ g*(24*κ/S) := by gcongr; linarith
      _ = _ := by ring
  have hgk : 0 ≤ g*κ := by positivity
  have hlS : κ ≤ l/S := by rw [le_div_iff₀ hS]; exact hl.1
  have h₂ : |T-g*(l/S)| ≤ et/S*(g*(l/S)) := by
    refine (abs_sub_le _ (g*κ) _).trans ((add_le_add hT h₁).trans ?_)
    rw [← add_mul,← add_div]
    calc ((et:ℝ)-1000+24)/S*(g*κ) ≤ et/S*(g*κ) := by gcongr; linarith
      _ ≤ _ := by gcongr
  have h₃ := mag_ok hv
  have h₄ : |v-sl.c/S| ≤ sl.r/S := by rw [le_div_iff₀ hS]; exact c_div hv
  have h₅ := shr_up (et*mag sl)
  have h₆ : |v| ≤ (mag sl:ℕ)/S := by rwa [le_div_iff₀ hS]
  have hgl : 0 ≤ g*(l/S) := by positivity
  have e₁ : (((ph*l*sl.p:ℕ):ℝ)-(ph*l*sl.n:ℕ))/UU = g*(l/S)*(sl.c/S) := by
    unfold UU B3.c; push_cast; rw [hgd]; field_simp; (try ring)
  have hw (w : ℕ) : ((ph*l*w:ℕ):ℝ)/UU = g*(l/S)*((w:ℝ)/S) := by
    unfold UU; push_cast; rw [hgd,div_mul_div_comm,div_mul_div_comm]; congr 1; ring
  have e₂ : ((ph*l*(shr (et*mag sl)+1+sl.r):ℕ):ℝ)/UU = g*(l/S)*((((shr (et*mag sl):ℕ):ℝ)+1+sl.r)/S) := by
    rw [hw]; push_cast; rfl
  rw [e₁,e₂,show v*T-g*(l/S)*(sl.c/S) = v*(T-g*(l/S))+g*(l/S)*(v-sl.c/S) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hgl]
  have h₇ : ((et:ℝ)*(mag sl:ℕ))/S ≤ (shr (et*mag sl):ℕ)+1 := by rw [div_le_iff₀ hS]; push_cast at h₅; linarith
  calc |v| *|T-g*(l/S)|+g*(l/S)*|v-sl.c/S| ≤ (mag sl:ℕ)/S*(et/S*(g*(l/S)))+g*(l/S)*(sl.r/S) := by gcongr
    _ = g*(l/S)*((((et:ℝ)*(mag sl:ℕ))/S+sl.r)/S) := by ring
    _ ≤ _ := by gcongr
theorem dN_ok : 0.1375*(S:ℝ) ≤ dN := by norm_num [S,dN]
/-- both constants of the bulk rows -/
theorem be_ok {ν x τ d' s : ℝ} {nu : B3} {sg xq : ℕ} (hν : nu.Holds ν) (hs : s*S = sg) (hx : |x| *S ≤ xq) (hτ : |τ-d'| ≤ s) (hd : |d'|+s ≤ 0.1375) :
    |(1+(ν+τ)*(x-τ))-(1+(nu.c/S+d')*(x-d'))| *S ≤ beN nu sg xq := by
  have hS := S_pos
  have hs0 := (abs_nonneg _).trans hτ
  have h₁ : |ν-nu.c/S| ≤ nu.r/S := by rw [le_div_iff₀ hS]; exact c_div hν
  have h₂ : |nu.c/S| ≤ ((nu.p:ℝ)+nu.n)/S := by rw [abs_div,abs_of_pos hS]; exact div_le_div_of_nonneg_right (c_abs nu) hS.le
  have hτ' : |τ| ≤ 0.1375 := by have := abs_add_le (τ-d') d'; rw [sub_add_cancel] at this; linarith
  have hx' : |x| ≤ xq/S := by rwa [le_div_iff₀ hS]
  have hδ : (0.1375:ℝ) ≤ dN/S := by rw [le_div_iff₀ hS]; exact dN_ok
  have hsS : s = sg/S := by rw [eq_div_iff hS.ne']; exact hs
  have b₁ := shr_up (Nat.mul (Nat.add nu.r sg) (Nat.add xq dN))
  have b₂ := shr_up (Nat.mul (Nat.add (Nat.add nu.p nu.n) dN) sg)
  unfold beN
  set a₁ := shr (Nat.mul (Nat.add nu.r sg) (Nat.add xq dN))
  set a₂ := shr (Nat.mul (Nat.add (Nat.add nu.p nu.n) dN) sg)
  push_cast [Nat.add_eq,Nat.mul_eq] at b₁ b₂ ⊢
  have e₁ : |ν+τ-nu.c/S-d'| ≤ nu.r/S+sg/S := by
    rw [show ν+τ-nu.c/S-d' = (ν-nu.c/S)+(τ-d') by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ (hsS ▸ hτ))
  have e₂ : |x-τ| ≤ xq/S+dN/S := (abs_sub _ _).trans (add_le_add hx' (hτ'.trans hδ))
  have e₃ : |nu.c/S+d'| ≤ ((nu.p:ℝ)+nu.n)/S+dN/S := (abs_add_le _ _).trans (add_le_add h₂ (by linarith))
  have e₄ : |d'-τ| ≤ sg/S := by rw [abs_sub_comm]; exact hsS ▸ hτ
  rw [show (1+(ν+τ)*(x-τ))-(1+(nu.c/S+d')*(x-d')) = (ν+τ-nu.c/S-d')*(x-τ)+(nu.c/S+d')*(d'-τ) by ring]
  have h := (abs_add_le ((ν+τ-nu.c/S-d')*(x-τ)) ((nu.c/S+d')*(d'-τ))).trans (add_le_add
    ((abs_mul _ _).le.trans (mul_le_mul e₁ e₂ (abs_nonneg _) (by positivity))) ((abs_mul _ _).le.trans (mul_le_mul e₃ e₄ (abs_nonneg _) (by positivity))))
  refine (mul_le_mul_of_nonneg_right h hS.le).trans ?_
  have e : (((nu.r:ℝ)/S+sg/S)*(xq/S+dN/S)+(((nu.p:ℝ)+nu.n)/S+dN/S)*(sg/S))*S = (((nu.r:ℝ)+sg)*(xq+dN)+((nu.p:ℝ)+nu.n+dN)*sg)/S := by field_simp; (try ring)
  rw [e,div_le_iff₀ hS]
  linarith
theorem kf_ok {ν x d' s : ℝ} {nu t : B3} {xq : ℕ} (hν : nu.Holds ν) (hx : |x| *S ≤ xq) (ht : t.Holds (1+ν*x)) (hs0 : 0 ≤ s) (hd : |d'|+s ≤ 0.1375) :
    |1+(nu.c/S+d')*(x-d')| *S ≤ kfN t nu xq := by
  have hS := S_pos
  have h₁ : |ν-nu.c/S| ≤ nu.r/S := by rw [le_div_iff₀ hS]; exact c_div hν
  have h₂ : |nu.c/S| ≤ ((nu.p:ℝ)+nu.n)/S := by rw [abs_div,abs_of_pos hS]; exact div_le_div_of_nonneg_right (c_abs nu) hS.le
  have hx' : |x| ≤ xq/S := by rwa [le_div_iff₀ hS]
  have hδ : (0.1375:ℝ) ≤ dN/S := by rw [le_div_iff₀ hS]; exact dN_ok
  have hd' : |d'| ≤ dN/S := by linarith
  have h₃ : |1+ν*x| ≤ (mag t:ℕ)/S := by rw [le_div_iff₀ hS]; exact mag_ok ht
  have b₁ := shr_up (Nat.mul nu.r xq)
  have b₂ := shr_up (Nat.mul dN (Nat.add (Nat.add xq (Nat.add nu.p nu.n)) dN))
  unfold kfN
  set a₁ := shr (Nat.mul nu.r xq)
  set a₂ := shr (Nat.mul dN (Nat.add (Nat.add xq (Nat.add nu.p nu.n)) dN))
  push_cast [Nat.add_eq,Nat.mul_eq] at b₁ b₂ ⊢
  rw [show 1+(nu.c/S+d')*(x-d') = (1+ν*x)-(ν-nu.c/S)*x+d'*(x-nu.c/S-d') by ring]
  have e₁ : |(ν-nu.c/S)*x| ≤ nu.r/S*(xq/S) := (abs_mul _ _).le.trans (mul_le_mul h₁ hx' (abs_nonneg _) (by positivity))
  have e₂ : |x-nu.c/S-d'| ≤ xq/S+((nu.p:ℝ)+nu.n)/S+dN/S := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx' h₂)) hd')
  have e₃ : |d'*(x-nu.c/S-d')| ≤ dN/S*(xq/S+((nu.p:ℝ)+nu.n)/S+dN/S) := (abs_mul _ _).le.trans (mul_le_mul hd' e₂ (abs_nonneg _) (by positivity))
  have h := (abs_add_le ((1+ν*x)-(ν-nu.c/S)*x) (d'*(x-nu.c/S-d'))).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₃ e₁)) e₃)
  refine (mul_le_mul_of_nonneg_right h hS.le).trans ?_
  have e : ((mag t:ℕ)/S+(nu.r:ℝ)/S*(xq/S)+dN/S*(xq/S+((nu.p:ℝ)+nu.n)/S+dN/S))*S = (mag t:ℕ)+((nu.r:ℝ)*xq+dN*(xq+((nu.p:ℝ)+nu.n)+dN))/S := by field_simp; (try ring)
  rw [e]
  have : ((nu.r:ℝ)*xq+dN*(xq+((nu.p:ℝ)+nu.n)+dN))/S ≤ a₁+1+(a₂+1) := by rw [div_le_iff₀ hS]; linarith
  linarith
theorem shr_lt {x a : ℕ} (h : x < 2^40*a) : shr x < a := by
  have : shr x = x/2^40 := Nat.shiftRight_eq_div_pow _ _
  rw [this]; exact Nat.div_lt_of_lt_mul h
theorem row_size {ph a b be et r g : ℕ} (h₁ : ph < 2^101) (h₂ : a < 2^52) (h₃ : b < 2^52) (h₄ : be < 2^52) (h₅ : et < 2^41) (h₆ : r < 2^52) (h₇ : g < 2^52) :
    ph*(kbN a b*r+rkN a b be et*g+64*a) < 2^225 := by
  have k₁ : kbN a b ≤ 2^64 := by
    have : shr (Nat.mul a b) < 2^64 := shr_lt (by have := Nat.mul_lt_mul'' h₂ h₃; exact this.trans_le (by norm_num))
    exact this
  have k₂ : shr (Nat.mul et (Nat.add b be)) < 2^54 := shr_lt (by
    have : b+be < 2^53 := by omega
    have := Nat.mul_lt_mul'' h₅ this; exact this.trans_le (by norm_num))
  have k₃ : rkN a b be et ≤ 2^68 := by
    unfold rkN
    set q := shr (Nat.mul et (Nat.add b be))
    have : shr (Nat.mul a (Nat.add (Nat.add q 1) be)) < 2^68 := shr_lt (by
      have : q+1+be < 2^55 := by omega
      have := Nat.mul_lt_mul'' h₂ this; exact this.trans_le (by norm_num))
    exact this
  have k₄ : kbN a b*r ≤ 2^64*2^52 := Nat.mul_le_mul k₁ h₆.le
  have k₅ : rkN a b be et*g ≤ 2^68*2^52 := Nat.mul_le_mul k₃ h₇.le
  have k₆ : kbN a b*r+rkN a b be et*g+64*a < 2^121 := by omega
  exact (Nat.mul_lt_mul'' h₁ k₆).trans_le (by norm_num)
theorem slope_size {ph l et g p : ℕ} (h₁ : ph < 2^101) (h₂ : l < 2^52) (h₅ : et < 2^41) (h₆ : p < 2^52) (h₇ : g < 2^52) :
    ph*l*p < 2^225 ∧ ph*l*(shr (et*g)+1+p) < 2^225 := by
  have k₁ : ph*l < 2^101*2^52 := Nat.mul_lt_mul'' h₁ h₂
  have k₂ : shr (et*g) < 2^54 := shr_lt (by have := Nat.mul_lt_mul'' h₅ h₇; exact this.trans_le (by norm_num))
  constructor
  · exact (Nat.mul_lt_mul'' k₁ h₆).trans_le (by norm_num)
  · have : shr (et*g)+1+p < 2^55 := by omega
    exact (Nat.mul_lt_mul'' k₁ this).trans_le (by norm_num)
theorem testK_spec {Q : Nat → Prop} {Z : Prop} {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ eL eR : Fin 13 → ℝ} {y s : ℝ} {D : CD} {c : Fin 13} {n xq ph : ℕ}
    {v : CV} {nu xb t : B3} {f : Fin 6 → ℝ} {F : FV} {k : Nat → Nat → Nat → Nat}
    (h : Src m u μ d C M σ) (hD : CDok μ d (σ c) (eL c) (eR c) D c s) (hn : n ≤ 1100) (hy : y = C c+s*(n/125))
    (hν : Z → nu.Holds (C c-Mu m u y)) (hx : xb.Holds (s*(n/125))) (ht : Z → t.Holds (1+(C c-Mu m u y)*(s*(n/125)))) (hq : |s*(n/125)| *S ≤ xq) (hp : PHok ph n)
    (hF : Z → ∀ i, (F.at i).Holds (f i)) (hv : Z → CVok m u C M y c (σ c) (eL c) (eR c) (s*(n/125)) (Po μ d c (s*(n/125)) 0) v)
    (hk : ∀ V L z, L.length = 24 → (Z → TestOK y (Mu m u y) (C c) (σ c) (eL c) (eR c) (s*(n/125)) (ph/2^100) f F V L) →
      (z < 2^52 → ph < 2^101 → v.et < 2^41 → (∀ a ∈ mags F, a < 2^52) → (∀ a ∈ cen V, a < 2^52) ∧ ∀ a ∈ L, a < 2^225) →
      Q (k (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul ph (geo (Nat.mul n X)))) (packL X L) z)) :
    Q (testK D v nu xb t n xq ph F k) := by
  have hS := S_pos
  have hxn := hD.x n
  have hx8 : |s*((n:ℝ)/125)| ≤ 8.85 := by
    rw [hxn]; have : (n:ℝ) ≤ 1100 := by exact_mod_cast hn
    linarith
  have hs0 := h.s0 c
  have hs1 := h.s1 c
  set x := s*((n:ℝ)/125)
  set ν := C c-Mu m u y
  unfold testK testV
  apply fz_all; intro v0 hv0 _ _
  apply fz_all; intro v1 hv1 _ _
  apply fz_all; intro v2 hv2 _ _
  unfold test1
  apply fz_all; intro v3 hv3 _ _
  apply fz_all; intro v4 hv4 _ _
  apply fz_all; intro v5 hv5 _ _
  have hV (i : Fin 6) : |((⟨v0,v1,v2,v3,v4,v5⟩:FV).at i).c/S-nu.c/S*((F.at i).c/S)| *S ≤ 1 := by
    have e : ((⟨v0,v1,v2,v3,v4,v5⟩:FV).at i).c = (mul3 nu (F.at i)).c := by
      fin_cases i
      exacts [hv0,hv1,hv2,hv3,hv4,hv5]
    have h₁ := mul3_c nu (F.at i)
    rw [e,show ∀ t:ℝ, |t| *(S:ℝ) = |t*S| from fun t => by rw [abs_mul,abs_of_pos hS],
      show ((mul3 nu (F.at i)).c/S-nu.c/S*((F.at i).c/S))*S = ((mul3 nu (F.at i)).c*S-nu.c*(F.at i).c)/S by field_simp; (try ring),
      abs_div,abs_of_pos hS,div_le_one hS]
    exact h₁
  generalize (⟨v0,v1,v2,v3,v4,v5⟩:FV) = V at hV ⊢
  unfold test2
  apply bnd_spec; apply bnd_spec; apply bnd_spec
  apply fz_all; intro dl hdl₁ hdl₂ hdl₃
  apply fz_all; intro dr hdr₁ hdr₂ hdr₃
  have hdl (hz : Z) (τ : ℝ) (hτ : |τ-eL c| ≤ σ c) : dl.Holds (ν+τ) := by
    have := ball_at (hν hz) (a:=⟨D.elp,D.eln,Nat.add D.sg 1⟩) hD.el hD.sg rfl hτ
    unfold Holds at this ⊢; rwa [hdl₁,hdl₂]
  have hdr (hz : Z) (τ : ℝ) (hτ : |τ-eR c| ≤ σ c) : dr.Holds (ν+τ) := by
    have := ball_at (hν hz) (a:=⟨D.erp,D.ern,Nat.add D.sg 1⟩) hD.er hD.sg rfl hτ
    unfold Holds at this ⊢; rwa [hdr₁,hdr₂]
  have hball {e τ : ℝ} {p q : ℕ} (h₁ : e*S = (p:ℝ)-q) (hτ : |τ-e| ≤ σ c) : (⟨p,q,Nat.add D.sg 1⟩:B3).Holds τ := by
    unfold Holds; rw [show B3.c ⟨p,q,Nat.add D.sg 1⟩ = e*S from h₁.symm,← sub_mul,abs_mul,abs_of_pos hS]
    push_cast [Nat.add_eq]; rw [← hD.sg]
    have := mul_le_mul_of_nonneg_right hτ hS.le; linarith
  apply fz_all; intro sl hsl₁ hsl₂ _
  apply fz_all; intro sr hsr₁ hsr₂ _
  have hsl (hz : Z) (τ : ℝ) (hτ : |τ-eL c| ≤ σ c) : sl.Holds ((ν+τ)*(1+(ν+τ)*(x-τ)/2)) := by
    have := slB_ok (hdl hz τ hτ) hx (hball hD.el hτ)
    unfold Holds at this ⊢; rwa [hsl₁,hsl₂]
  have hsr (hz : Z) (τ : ℝ) (hτ : |τ-eR c| ≤ σ c) : sr.Holds ((ν+τ)*(1+(ν+τ)*(x-τ)/2)) := by
    have := slB_ok (hdr hz τ hτ) hx (hball hD.er hτ)
    unfold Holds at this ⊢; rwa [hsr₁,hsr₂]
  unfold test3
  apply bnd_spec; apply bnd_spec; apply bnd_spec; apply bnd_spec
  unfold test4
  rw [rad_eq]
  have hkn (d' : ℝ) (h₁ : |d'| ≤ 0.1375) := kap_num hxn hn h₁
  have hbn (hz : Z) (τ d' : ℝ) (h₁ : |τ-d'| ≤ σ c) (h₂ : |d'|+σ c ≤ 0.1375) := be_ok (hν hz) hD.sg hq h₁ h₂
  have hfn (hz : Z) (d' : ℝ) (h₂ : |d'|+σ c ≤ 0.1375) := kf_ok (hν hz) hq (ht hz) hs0 h₂
  generalize Nat.add (Nat.shiftRight (hr KL n) 90) 4 = kp at hkn ⊢
  generalize kfN t nu xq = kf at hfn ⊢
  generalize beN nu D.sg xq = be at hbn ⊢
  have hg : (0:ℝ) ≤ (ph:ℝ)/2^100 := by positivity
  apply hk _ _ _ rfl
  · intro ho
    have hv' := hv ho
    have hF' := hF ho
    have h1000 : ((v.et:ℝ)-1000)/S ≤ v.et/S := div_le_div_of_nonneg_right (by linarith) hS.le
    -- rows
    have hed {eT : ℝ} {l : ℕ} {dd : B3} (h₂ : |eT|+σ c ≤ 0.1375) (hl : kap x eT*S ≤ l) (hdd : ∀ τ, |τ-eT| ≤ σ c → dd.Holds (ν+τ))
        (hc : dd.c = nu.c+eT*S) (hdn : (dd.p:ℝ)+dd.n = |dd.c|) (i : Fin 6) (t : ℝ) (h₁ : |t-C c-eT| ≤ σ c) :
        |edg y (Mu m u y) t*f i-(ph:ℝ)/2^100*(kap x eT*((V.at i).c/S+eT*((F.at i).c/S)))| ≤
          (ph:ℝ)/2^100*(((kbN l (dd.p+dd.n):ℕ):ℝ)*(F.at i).r+(rkN l (dd.p+dd.n) dd.r v.et:ℕ)*(mag (F.at i):ℕ)+64*l)/S^2 := by
      obtain ⟨g₁,g₂⟩ := gauss_near hp hxn hx8 hy hs1 h₁ h₂ hv'.et
      have g₃ := g₂.trans (mul_le_mul_of_nonneg_right h1000 (mul_nonneg hg g₁.le))
      have hcd : dd.c/S = nu.c/S+eT := by rw [hc]; field_simp
      have := row_ok (kp:=l) (kf:=dd.p+dd.n) (be:=dd.r) (L:=ν+(t-C c)) (L':=dd.c/S) (v':=(V.at i).c/S+eT*((F.at i).c/S)) (q:=1) hg g₁.le g₃ hl (c_div (hdd _ h₁))
        (by rw [abs_div,abs_of_pos hS,div_mul_cancel₀ _ hS.ne',← hdn]; push_cast; exact le_rfl) (hF' i)
        (by rw [hcd,show (V.at i).c/S+eT*((F.at i).c/S)-(nu.c/S+eT)*((F.at i).c/S) = (V.at i).c/S-nu.c/S*((F.at i).c/S) by ring]; exact hV i) (by norm_num)
      rwa [show gg (y-t)*(ν+(t-C c))*f i = edg y (Mu m u y) t*f i by simp only [edg,ν]; ring] at this
    have cv (w : ℝ) : (ph:ℝ)/2^100*w/S^2 = ph*w/UU := by unfold UU; rw [div_mul_eq_mul_div,div_div,mul_comm ((S:ℝ)^2)]
    have hcl : dl.c = nu.c+eL c*S := by rw [hdl₁,hD.el]; simp only [add3,B3.c,Nat.add_eq]; push_cast; ring
    have hcr : dr.c = nu.c+eR c*S := by rw [hdr₁,hD.er]; simp only [add3,B3.c,Nat.add_eq]; push_cast; ring
    rw [← hdl₁] at hdl₃
    rw [← hdr₁] at hdr₃
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i t' d' h₁ h₂
      obtain ⟨g₁,g₂⟩ := gauss_near hp hxn hx8 hy hs1 h₁ h₂ hv'.et
      have g₃ := g₂.trans (mul_le_mul_of_nonneg_right h1000 (mul_nonneg hg g₁.le))
      have hd1 : |d'| ≤ 0.1375 := by linarith
      have := row_ok (L:=1+(ν+(t'-C c))*(x-(t'-C c))) (L':=1+(nu.c/S+d')*(x-d')) (v':=(1+d'*x-d'^2)*((F.at i).c/S)+(x-d')*((V.at i).c/S)) (q:=64)
        hg g₁.le g₃ (hkn d' hd1) (hbn ho _ d' h₁ h₂) (hfn ho d' h₂) (hF' i)
        (by
          rw [show (1+d'*x-d'^2)*((F.at i).c/S)+(x-d')*((V.at i).c/S)-(1+(nu.c/S+d')*(x-d'))*((F.at i).c/S) = (x-d')*((V.at i).c/S-nu.c/S*((F.at i).c/S)) by ring,
            abs_mul,mul_assoc]
          have : |x-d'| ≤ 64 := (abs_sub _ _).trans (by linarith)
          have h1 := hV i
          generalize |(V.at i).c/S-nu.c/S*((F.at i).c/S)| *(S:ℝ) = w at h1 ⊢
          have h0 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (x-d'))
          linarith) le_rfl
      rw [show gg (y-t')*(1+(ν+(t'-C c))*(x-(t'-C c)))*f i = ker y (Mu m u y) t'*f i by
        simp only [ker,ν]; rw [show y-t' = x-(t'-C c) by rw [hy]; ring]; ring,cv] at this
      refine this.trans (le_of_eq ?_)
      fin_cases i <;> · simp only [radL,List.getD_cons_succ,List.getD_cons_zero,FV.at]; push_cast; rfl
    · intro i t' h₁
      have := hed hD.dl hv'.l.1 (hdl ho) hcl hdl₃ i t' h₁
      rw [cv] at this
      refine this.trans (le_of_eq ?_)
      fin_cases i <;> · simp only [radL,List.getD_cons_succ,List.getD_cons_zero,FV.at]; push_cast; rfl
    · intro i t' h₁
      have := hed hD.dr hv'.r.1 (hdr ho) hcr hdr₃ i t' h₁
      rw [cv] at this
      refine this.trans (le_of_eq ?_)
      fin_cases i <;> · simp only [radL,List.getD_cons_succ,List.getD_cons_zero,FV.at]; push_cast; rfl
    · intro t' h₁
      obtain ⟨g₁,g₂⟩ := gauss_near hp hxn hx8 hy hs1 h₁ hD.dl hv'.et
      have := slope_ok g₂ hv'.l (kap_low hx8 (by linarith [hD.dl])) (hsl ho _ h₁)
      rwa [show (ν+(t'-C c))*(1+(ν+(t'-C c))*(x-(t'-C c))/2)*gg (y-t') = slo y (Mu m u y) t' by
        simp only [slo,ν]; rw [show y-t' = x-(t'-C c) by rw [hy]; ring]; ring] at this
    · intro t' h₁
      obtain ⟨g₁,g₂⟩ := gauss_near hp hxn hx8 hy hs1 h₁ hD.dr hv'.et
      have := slope_ok g₂ hv'.r (kap_low hx8 (by linarith [hD.dr])) (hsr ho _ h₁)
      rwa [show (ν+(t'-C c))*(1+(ν+(t'-C c))*(x-(t'-C c))/2)*gg (y-t') = slo y (Mu m u y) t' by
        simp only [slo,ν]; rw [show y-t' = x-(t'-C c) by rw [hy]; ring]; ring] at this
  · intro hz h₁ h₂ h₃
    simp only [mag,packL,hr,cen,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hz
    refine ⟨?_,?_⟩
    · simp only [cen,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    simp only [mags,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h₃
    obtain ⟨m0,m1,m2,m3,m4,m5⟩ := h₃
    have rr (b : B3) (hb : mag b < 2^52) : b.r < 2^52 := by simp only [mag,Nat.add_eq] at hb; omega
    have ha₁ : kp < 2^52 := by omega
    have ha₂ : kf < 2^52 := by omega
    have ha₃ : be < 2^52 := by omega
    have ha₄ : v.l < 2^52 := by omega
    have ha₅ : v.r < 2^52 := by omega
    have ha₆ : dl.p+dl.n < 2^52 := by omega
    have ha₇ : dr.p+dr.n < 2^52 := by omega
    have ha₈ : dl.r < 2^52 := by omega
    have ha₉ : dr.r < 2^52 := by omega
    have hb₁ : mag sl < 2^52 := by simp only [mag,Nat.add_eq]; omega
    have hb₂ : mag sr < 2^52 := by simp only [mag,Nat.add_eq]; omega
    have hb₃ : sl.p < 2^52 := by omega
    have hb₄ : sl.n < 2^52 := by omega
    have hb₅ : sr.p < 2^52 := by omega
    have hb₆ : sr.n < 2^52 := by omega
    simp only [radL,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m0) m0,row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m1) m1,row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m2) m2,
      row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m3) m3,row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m4) m4,row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m5) m5,
      row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m0) m0,row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m1) m1,row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m2) m2,
      row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m3) m3,row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m4) m4,row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m5) m5,
      row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m0) m0,row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m1) m1,row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m2) m2,
      row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m3) m3,row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m4) m4,row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m5) m5,
      (slope_size h₁ ha₄ h₂ hb₃ hb₁).1,(slope_size h₁ ha₄ h₂ hb₄ hb₁).1,(slope_size h₁ ha₄ h₂ (by omega) hb₁).2,
      (slope_size h₁ ha₅ h₂ hb₅ hb₂).1,(slope_size h₁ ha₅ h₂ hb₆ hb₂).1,(slope_size h₁ ha₅ h₂ (by omega) hb₂).2⟩
end
end Wits.Gaussian.V14.Red.EP
end

/- Source module: ES -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 10: a node between two cells, and a node beyond the outermost cell. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
noncomputable section
/-- quotient of two approximations -/
theorem quot_err {g q W P n e : ℝ} (hq : 0 < q) (hP : 0 < P) (hG : |g-q| ≤ n*q) (h₁ : |W-P| ≤ e*P) (hn : 0 ≤ n) (he0 : 0 ≤ e) (he1 : e < 1) :
    |g/W-q/P| ≤ q/P*(n+e)/(1-e) := by
  have hWl : (1-e)*P ≤ W := by linarith [(abs_le.mp h₁).1]
  have hW' : 0 < W := lt_of_lt_of_le (mul_pos (by linarith) hP) hWl
  rw [show g/W-q/P = ((g-q)*P-q*(W-P))/(W*P) by field_simp; (try ring),abs_div,abs_of_pos (mul_pos hW' hP),div_le_iff₀ (mul_pos hW' hP)]
  have h₃ : |(g-q)*P-q*(W-P)| ≤ n*q*P+q*(e*P) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos hP]; exact mul_le_mul_of_nonneg_right hG hP.le
    · rw [abs_mul,abs_of_pos hq]; exact mul_le_mul_of_nonneg_left h₁ hq.le
  refine h₃.trans ?_
  have h₀ : q/P*(W*P) = q*W := by rw [div_mul_eq_mul_div,div_eq_iff hP.ne']; ring
  have h₄ : q/P*(n+e)/(1-e)*(W*P) = q*(n+e)*(W/(1-e)) := by
    rw [show q/P*(n+e)/(1-e)*(W*P) = q/P*(W*P)*(n+e)/(1-e) by ring,h₀]; ring
  rw [h₄]
  have h₅ : P ≤ W/(1-e) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc n*q*P+q*(e*P) = q*(n+e)*P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₅ (by positivity)
/-- the leading factor of the ratio of two cell weights -/
theorem lm_ok {G₁ G₂ R : ℝ} {p₁ p₂ MR : ℕ} (h₁ : 1 ≤ p₁) (hg₁ : |G₁*2^100-p₁| ≤ (p₁:ℝ)/10^10) (hg₂ : |G₂*2^100-p₂| ≤ (p₂:ℝ)/10^10)
    (hR : |R*S-MR| ≤ (MR:ℝ)/2^20) :
    (⟨Nat.div (Nat.mul p₂ MR) p₁,0,Nat.add (Nat.shiftRight (Nat.div (Nat.mul p₂ MR) p₁) 16) 3⟩ : B3).Holds (G₂/G₁*R) := by
  have hp₁ : (1:ℝ) ≤ p₁ := by exact_mod_cast h₁
  have hd := div_le' (Nat.mul p₂ MR) p₁ h₁
  set q := Nat.div (Nat.mul p₂ MR) p₁
  have hq : (q:ℝ) ≤ 2^16*((Nat.shiftRight q 16:ℕ):ℝ)+2^16 := by
    have : Nat.shiftRight q 16 = q/2^16 := Nat.shiftRight_eq_div_pow _ _
    rw [this]
    have := Nat.lt_div_mul_add (a:=q) (b:=2^16) (by norm_num)
    have h : ((q:ℕ):ℝ) < ((q/2^16*2^16+2^16:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h; linarith
  unfold Holds B3.c
  push_cast [Nat.mul_eq,Nat.add_eq] at hd ⊢
  have a₁ := abs_le.mp hg₁; have a₂ := abs_le.mp hg₂; have a₃ := abs_le.mp hR
  have hG₁ : 0 < G₁*2^100 := by linarith
  have b₁ : (p₁:ℝ)*(1-1/10^10) ≤ G₁*2^100 := by linarith
  have b₁' : G₁*2^100 ≤ (p₁:ℝ)*(1+1/10^10) := by linarith
  have hp₂ : (0:ℝ) ≤ p₂ := Nat.cast_nonneg _
  have hMR : (0:ℝ) ≤ MR := Nat.cast_nonneg _
  have b₂ : (p₂:ℝ)*(1-1/10^10) ≤ G₂*2^100 := by linarith
  have b₂' : G₂*2^100 ≤ (p₂:ℝ)*(1+1/10^10) := by linarith
  have b₃ : (MR:ℝ)*(1-1/2^20) ≤ R*S := by linarith
  have b₃' : R*S ≤ (MR:ℝ)*(1+1/2^20) := by linarith
  have e : G₂/G₁*R*S = (G₂*2^100)*(R*S)/(G₁*2^100) := by
    have : G₁ ≠ 0 := by rintro rfl; simp at hG₁
    field_simp; (try ring)
  have hRS : 0 ≤ R*S := le_trans (by positivity) b₃
  have hG₂ : 0 ≤ G₂*2^100 := le_trans (by positivity) b₂
  have hpq : 0 ≤ (p₂:ℝ)*MR := by positivity
  have c₁ : G₂*2^100*(R*S) ≤ (p₂:ℝ)*MR*((1+1/10^10)*(1+1/2^20)) := by
    calc _ ≤ ((p₂:ℝ)*(1+1/10^10))*((MR:ℝ)*(1+1/2^20)) := mul_le_mul b₂' b₃' hRS (by positivity)
      _ = _ := by ring
  have c₂ : (p₂:ℝ)*MR*((1-1/10^10)*(1-1/2^20)) ≤ G₂*2^100*(R*S) := by
    calc _ = ((p₂:ℝ)*(1-1/10^10))*((MR:ℝ)*(1-1/2^20)) := by ring
      _ ≤ _ := mul_le_mul b₂ b₃ (mul_nonneg hMR (by norm_num)) hG₂
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  rw [e,sub_zero]
  refine abs_le.mpr ⟨?_,?_⟩
  · have : (q:ℝ)-((Nat.shiftRight q 16:ℕ)+3) ≤ G₂*2^100*(R*S)/(G₁*2^100) := by
      rw [le_div_iff₀ hG₁]
      rcases le_total 0 ((q:ℝ)-((Nat.shiftRight q 16:ℕ)+3)) with h|h
      · have h₇ : ((q:ℝ)-((Nat.shiftRight q 16:ℕ)+3))*(1+1/10^10) ≤ q*((1-1/10^10)*(1-1/2^20)) := by linarith
        calc _ ≤ ((q:ℝ)-((Nat.shiftRight q 16:ℕ)+3))*((p₁:ℝ)*(1+1/10^10)) := mul_le_mul_of_nonneg_left b₁' h
          _ = (((q:ℝ)-((Nat.shiftRight q 16:ℕ)+3))*(1+1/10^10))*p₁ := by ring
          _ ≤ (q*((1-1/10^10)*(1-1/2^20)))*p₁ := mul_le_mul_of_nonneg_right h₇ (by linarith)
          _ = (q*p₁)*((1-1/10^10)*(1-1/2^20)) := by ring
          _ ≤ (p₂:ℝ)*MR*((1-1/10^10)*(1-1/2^20)) := mul_le_mul_of_nonneg_right hd.1 (by norm_num)
          _ ≤ _ := c₂
      · exact (mul_nonpos_of_nonpos_of_nonneg h hG₁.le).trans (mul_nonneg hG₂ hRS)
    linarith
  · have : G₂*2^100*(R*S)/(G₁*2^100) ≤ (q:ℝ)+((Nat.shiftRight q 16:ℕ)+3) := by
      rw [div_le_iff₀ hG₁]
      calc _ ≤ (p₂:ℝ)*MR*((1+1/10^10)*(1+1/2^20)) := c₁
        _ ≤ (q*p₁+p₁)*((1+1/10^10)*(1+1/2^20)) := mul_le_mul_of_nonneg_right hd.2 (by norm_num)
        _ ≤ ((q:ℝ)+((Nat.shiftRight q 16:ℕ)+3))*((p₁:ℝ)*(1-1/10^10)) := by
          have h₅ : (q:ℝ)*(1/2^16) ≤ (Nat.shiftRight q 16:ℕ)+1 := by linarith
          have h₆ : (q+1)*((1+1/10^10)*(1+1/2^20)) ≤ ((q:ℝ)+((Nat.shiftRight q 16:ℕ)+3))*(1-1/10^10) := by linarith
          calc _ = (p₁:ℝ)*((q+1)*((1+1/10^10)*(1+1/2^20))) := by ring
            _ ≤ p₁*(((q:ℝ)+((Nat.shiftRight q 16:ℕ)+3))*(1-1/10^10)) := mul_le_mul_of_nonneg_left h₆ (by linarith)
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b₁ (by positivity)
    linarith
section share
variable {m u : Fin 13 → Fin 48 → ℝ} {C : Fin 13 → ℝ} {y : ℝ} {l r : Fin 13}
/-- the total share of the cells which are not near -/
def Rest (m u : Fin 13 → Fin 48 → ℝ) (y : ℝ) (T : Finset (Fin 13)) : ℝ := ∑ c ∈ univ \ T, Sh m u y c
theorem Rest_pos (hm : ∀ c j, 0 < m c j) (T : Finset (Fin 13)) : 0 ≤ Rest m u y T := sum_nonneg fun c _ => (Sh_pos hm c).le
theorem two_shares (hm : ∀ c j, 0 < m c j) (hlr : l ≠ r) :
    |Sh m u y l-1/(1+Wt m u y r/Wt m u y l)| ≤ Rest m u y {l,r} ∧ |Sh m u y r-(1-1/(1+Wt m u y r/Wt m u y l))| ≤ Rest m u y {l,r} := by
  have h₁ := Sh_sum (u:=u) (y:=y) hm
  have h₂ : Rest m u y {l,r}+(Sh m u y l+Sh m u y r) = 1 := by
    rw [← h₁,← sum_sdiff (subset_univ ({l,r}:Finset (Fin 13))),sum_pair hlr]; rfl
  have hφ := Rest_pos (u:=u) (y:=y) hm {l,r}
  have hl := Wt_pos (u:=u) (y:=y) hm l
  have hr := Wt_pos (u:=u) (y:=y) hm r
  have hD := Dt_pos (u:=u) (y:=y) hm
  have h₃ : Sh m u y r = Wt m u y r/Wt m u y l*Sh m u y l := by unfold Sh; field_simp
  set U := Wt m u y r/Wt m u y l
  have hU : 0 < U := div_pos hr hl
  have h₄ : Sh m u y l = (1-Rest m u y {l,r})/(1+U) := by rw [eq_div_iff (by positivity)]; rw [h₃] at h₂; linarith
  constructor
  · rw [h₄,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 1+U),div_le_iff₀ (by positivity),show 1-Rest m u y {l,r}-1 = -Rest m u y {l,r} by ring,abs_neg,abs_of_nonneg hφ]
    nlinarith
  · rw [h₃,h₄,show U*((1-Rest m u y {l,r})/(1+U))-(1-1/(1+U)) = -(U*Rest m u y {l,r})/(1+U) by field_simp; (try ring),abs_div,abs_of_pos (by positivity : 0 < 1+U),
      div_le_iff₀ (by positivity),abs_neg,abs_of_nonneg (by positivity)]
    nlinarith
theorem Am_bound (hm : ∀ c j, 0 < m c j) (hu : ∀ c j, |u c j-C c| ≤ 0.1375) (c : Fin 13) : |Am m u C y c| ≤ 0.1375 := by
  have hW := Wt_pos (u:=u) (y:=y) hm c
  unfold Am
  rw [abs_div,abs_of_pos hW,div_le_iff₀ hW]
  unfold Wt
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_pos (mul_pos (hm c j) (gg_pos _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (hu c j) (mul_pos (hm c j) (gg_pos _)).le
theorem nu_rest (hm : ∀ c j, 0 < m c j) (hu : ∀ c j, |u c j-C c| ≤ 0.1375) (hC : ∀ c, |C c| ≤ 44.75) (T : Finset (Fin 13)) :
    |Nu m u C y l+∑ c ∈ T, Sh m u y c*(C c-C l+Am m u C y c)| ≤ 90*Rest m u y T := by
  rw [Nu_eq (C:=C) hm l,← sum_sdiff (subset_univ T)]
  rw [show -(∑ c ∈ univ \ T, Sh m u y c*(C c-C l+Am m u C y c)+∑ c ∈ T, Sh m u y c*(C c-C l+Am m u C y c))+∑ c ∈ T, Sh m u y c*(C c-C l+Am m u C y c) =
    -∑ c ∈ univ \ T, Sh m u y c*(C c-C l+Am m u C y c) by ring,abs_neg]
  unfold Rest; rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul,abs_of_pos (Sh_pos hm c),mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Sh_pos hm c).le
  have h₁ := Am_bound (y:=y) hm hu c
  have h₂ := abs_add_le (C c-C l) (Am m u C y c)
  have h₃ := abs_sub (C c) (C l)
  linarith [hC c,hC l]
end share
/-- the three functionals of a cell -/
def fnc (m u : Fin 13 → Fin 48 → ℝ) (M UL UR : Fin 13 → ℝ) (y : ℝ) (c : Fin 13) : Fin 3 → ℝ :=
  ![Jt m u y c,M c*((UL c-Mu m u y)*gg (y-UL c))/Dt m u y,M c*((UR c-Mu m u y)*gg (y-UR c))/Dt m u y]
/-- constants of a block between the cells `l` and `r`, seen from the sides `sl`, `sr` -/
structure PairOK (μ d : Fin 13 → Fin 48 → ℝ) (C M σ eL eR : Fin 13 → ℝ) (w : WD) (l r : Fin 13) (sl sr : ℝ) : Prop where
  ne : l ≠ r
  dl : CDok μ d (σ l) (eL l) (eR l) w.l l sl
  dr : CDok μ d (σ r) (eL r) (eR r) w.r r sr
  MR : |M r/M l*S-w.MR| ≤ (w.MR:ℝ)/2^20
  G : w.G.Holds (C r-C l)
section node
variable {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ eL eR UL UR : Fin 13 → ℝ} {y : ℝ}
theorem lt_one {x : ℝ} {e : ℕ} (h₁ : x*S ≤ e) (h₂ : e < S) : x < 1 := by
  refine lt_of_mul_lt_mul_right ?_ S_pos.le
  rw [one_mul]; exact h₁.trans_lt (by exact_mod_cast h₂)
theorem sgB_ok {D : CD} {c : Fin 13} {s e f : ℝ} (h : CDok μ d (σ c) e f D c s) (n : ℕ) :
    (sgB D.neg (Nat.div (Nat.mul n S) 125)).Holds (s*((n:ℝ)/125)) ∧ |s*((n:ℝ)/125)| *S ≤ (Nat.add (Nat.div (Nat.mul n S) 125) 1:ℕ) := by
  have h₁ := div_le' (Nat.mul n S) 125 (by norm_num)
  rw [h.x n]
  set q := Nat.div (Nat.mul n S) 125
  push_cast [Nat.mul_eq,Nat.add_eq] at h₁ ⊢
  refine ⟨?_,by linarith⟩
  rcases h.s with h|h <;> rw [h.1,h.2] <;> unfold sgB Holds B3.c <;> push_cast <;> refine abs_le.mpr ⟨?_,?_⟩ <;> linarith
theorem jB_spec {Q : Nat → Prop} {Z : Prop} {ν x A B : ℝ} {nu xb : B3} {v : CV} {k : B3 → B3 → Nat} (h₁ : Z → nu.Holds ν) (h₂ : xb.Holds x)
    (hA : Z → v.A.Holds A) (hB : Z → v.B.Holds B) (hk : ∀ t j : B3, (Z → t.Holds (1+ν*x)) → (Z → j.Holds (1+ν*x+A*(x-ν)-B)) → Q (k t j)) :
    Q (jB nu xb v k) := by
  unfold jB
  apply fz_all; intro t ht₁ ht₂ _
  have ht : Z → t.Holds (1+ν*x) := fun z => by have := Holds.one.add ((h₁ z).mul h₂); unfold Holds at this ⊢; rwa [ht₁,ht₂]
  apply fz_all; intro j hj₁ hj₂ _
  apply hk t j ht
  intro z
  have := (ht z).add (((hA z).mul (h₂.add (h₁ z).neg)).add (hB z).neg)
  rw [show 1+ν*x+(A*(x+-ν)+-B) = 1+ν*x+A*(x-ν)-B by ring] at this
  unfold Holds at this ⊢; rwa [hj₁,hj₂]
theorem fun3_spec {Q : Nat → Prop} {Z : Prop} {D : CD} {c : Fin 13} {s x P : ℝ} {sh nu j : B3} {v : CV} {k : B3 → B3 → B3 → Nat}
    (h : Src m u μ d C M σ) (hD : CDok μ d (σ c) (eL c) (eR c) D c s) (hL : |UL c-C c-eL c| ≤ σ c) (hR : |UR c-C c-eR c| ≤ σ c)
    (hx : y = C c+x) (h₁ : Z → sh.Holds (Sh m u y c)) (h₂ : Z → nu.Holds (Nu m u C y c))
    (h₃ : Z → j.Holds (1+Nu m u C y c*x+Am m u C y c*(x-Nu m u C y c)-Bm m u C y c)) (hv : Z → CVok m u C M y c (σ c) (eL c) (eR c) x P v)
    (hk : ∀ a0 a1 a2 : B3, (Z → a0.Holds (fnc m u M UL UR y c 0) ∧ a1.Holds (fnc m u M UL UR y c 1) ∧ a2.Holds (fnc m u M UL UR y c 2)) → Q (k a0 a1 a2)) :
    Q (fun3 D sh nu j v k) := by
  have hS := S_pos
  have hball {e τ : ℝ} {p q : ℕ} (h₁ : e*S = (p:ℝ)-q) (hτ : |τ-e| ≤ σ c) : (⟨p,q,D.sg⟩:B3).Holds τ := by
    unfold Holds; rw [show B3.c ⟨p,q,D.sg⟩ = e*S from h₁.symm,← sub_mul,abs_mul,abs_of_pos hS]
    rw [← hD.sg]; exact mul_le_mul_of_nonneg_right hτ hS.le
  unfold fun3
  apply fz_all; intro a0 ha₀ hr₀ _
  apply fz_all; intro el he₁ he₂ _
  apply fz_all; intro er hf₁ hf₂ _
  apply fz_all; intro a1 ha₁ hr₁ _
  apply fz_all; intro a2 ha₂ hr₂ _
  apply hk
  intro z
  have hv := hv z
  have e₀ := (h₁ z).mul (h₃ z)
  have hel : el.Holds (Nu m u C y c+(UL c-C c)) := by have := (h₂ z).add (hball hD.el hL); unfold Holds at this ⊢; rwa [he₁,he₂]
  have her : er.Holds (Nu m u C y c+(UR c-C c)) := by have := (h₂ z).add (hball hD.er hR); unfold Holds at this ⊢; rwa [hf₁,hf₂]
  have e₁ := (h₁ z).mul ((hv.gl _ hL).mul hel)
  have e₂ := (h₁ z).mul ((hv.gr _ hR).mul her)
  refine ⟨?_,?_,?_⟩
  · have : fnc m u M UL UR y c 0 = Sh m u y c*(1+Nu m u C y c*x+Am m u C y c*(x-Nu m u C y c)-Bm m u C y c) := by
      change Jt m u y c = _
      rw [Jt_eq (C:=C) h.m0 c,show y-C c = x by rw [hx]; ring]
    rw [this]; unfold Holds at e₀ ⊢; rwa [ha₀,hr₀]
  · have : fnc m u M UL UR y c 1 = Sh m u y c*(gg (y-UL c)*M c/Wt m u y c*(Nu m u C y c+(UL c-C c))) := by
      change M c*((UL c-Mu m u y)*gg (y-UL c))/Dt m u y = _
      rw [edge_eq (C:=C) h.m0 c (UL c) (h.M0 c)]; ring
    rw [this]; unfold Holds at e₁ ⊢; rwa [ha₁,hr₁]
  · have : fnc m u M UL UR y c 2 = Sh m u y c*(gg (y-UR c)*M c/Wt m u y c*(Nu m u C y c+(UR c-C c))) := by
      change M c*((UR c-Mu m u y)*gg (y-UR c))/Dt m u y = _
      rw [edge_eq (C:=C) h.m0 c (UR c) (h.M0 c)]; ring
    rw [this]; unfold Holds at e₂ ⊢; rwa [ha₂,hr₂]
theorem excess_ok : ∀ (L K : List ℕ), excess L K = 0 → ∀ i, L.getD i 0 ≤ K.getD i 0
  | [],_,_,i => by simp
  | a::L,K,h,i => by
    have h' : Nat.add (Nat.sub a (List.headD K 0)) (excess L (List.tailD K [])) = 0 := h
    simp only [Nat.add_eq,Nat.sub_eq] at h'
    have h₁ : a ≤ List.headD K 0 := by omega
    have h₂ := excess_ok L _ (by omega : excess L (List.tailD K []) = 0)
    cases i with
    | zero => cases K <;> simpa using h₁
    | succ i => have := h₂ i; cases K <;> simpa using this
/-- the packed node -/
def enc2 (F V W : FV) (L K : List ℕ) (p q n n' z : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul p (geo (Nat.mul n X))))
    (Nat.add (Nat.mul (Nat.pow Y 24) (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen W)))) (Nat.mul q (geo (Nat.mul n' X)))))
      (Nat.mul (Nat.pow Y 48) (Nat.add (packL X L) (Nat.add (Nat.mul (Nat.pow X 24) (packL X K)) (Nat.mul (Nat.pow X 48) z)))))
def f2 (a b : Fin 3 → ℝ) : Fin 6 → ℝ := ![a 0,a 1,a 2,b 0,b 1,b 2]
theorem nd_spec {Q : Nat → Prop} {w : WD} {l r : Fin 13} {sl sr : ℝ} {n n' T : ℕ} (h : Src m u μ d C M σ) (hw : PairOK μ d C M σ eL eR w l r sl sr)
    (hL : ∀ c, |UL c-C c-eL c| ≤ σ c) (hR : ∀ c, |UR c-C c-eR c| ≤ σ c) (hn : n ≤ 1100) (hn' : n' ≤ 1100)
    (hy : y = C l+sl*(n/125)) (hy' : y = C r+sr*(n'/125)) (hp : PHok (phT T n) n) (hq : PHok (phT T n') n') (hφ : Rest m u y {l,r}*S ≤ w.eF)
    (hk : ∀ F V W L K z, L.length = 24 → K.length = 24 → (z = 0 → phT T n < 2^101 → phT T n' < 2^101 →
      TestOK y (Mu m u y) (C l) (σ l) (eL l) (eR l) (sl*(n/125)) (phT T n/2^100) (f2 (fnc m u M UL UR y l) (fnc m u M UL UR y r)) F V L ∧
      TestOK y (Mu m u y) (C r) (σ r) (eL r) (eR r) (sr*(n'/125)) (phT T n'/2^100) (f2 (fnc m u M UL UR y l) (fnc m u M UL UR y r)) F W K ∧
      (∀ i : Fin 6, |f2 (fnc m u M UL UR y l) (fnc m u M UL UR y r) i| *S ≤ w.FM.getD i 0) ∧
      (∀ a ∈ cen F, a < 2^52) ∧ (∀ a ∈ cen V, a < 2^52) ∧ (∀ a ∈ cen W, a < 2^52) ∧ (∀ a ∈ L, a < 2^225) ∧ ∀ a ∈ K, a < 2^225) →
      Q (enc2 F V W L K (phT T n) (phT T n') n n' z)) : Q (nd T w n n') := by
  have hS := S_pos
  unfold nd
  apply bnd_spec; apply bnd_spec
  generalize phT T n = p at hp hk ⊢
  generalize phT T n' = q at hq hk ⊢
  apply cellK_spec h hw.dl hn hy; intro vl hvl
  apply cellK_spec h hw.dr hn' hy'; intro vr hvr
  have hxl8 : |sl*((n:ℝ)/125)| ≤ 8.85 := by
    rw [hw.dl.x n]; have : (n:ℝ) ≤ 1100 := by exact_mod_cast hn
    linarith
  have hxr8 : |sr*((n':ℝ)/125)| ≤ 8.85 := by
    rw [hw.dr.x n']; have : (n':ℝ) ≤ 1100 := by exact_mod_cast hn'
    linarith
  obtain ⟨hPl,hWl,-,-⟩ := cell_real h l hxl8 hy
  obtain ⟨hPr,hWr,-,-⟩ := cell_real h r hxr8 hy'
  have hηl := eta_pos (h.s0 l) (sl*((n:ℝ)/125))
  have hηr := eta_pos (h.s0 r) (sr*((n':ℝ)/125))
  have hεl : 0 ≤ eps (σ l) (sl*((n:ℝ)/125)) := by unfold eps; linarith
  have hεr : 0 ≤ eps (σ r) (sr*((n':ℝ)/125)) := by unfold eps; linarith
  have hgl := gg_even (hw.dl.x n)
  have hgr := gg_even (hw.dr.x n')
  have hG₁ := gg_pos (sl*((n:ℝ)/125))
  have hG₂ := gg_pos (sr*((n':ℝ)/125))
  have hshare := two_shares (u:=u) (y:=y) h.m0 hw.ne
  have hu (c j) : |u c j-C c| ≤ 0.1375 := by
    have := abs_add_le (u c j-C c-d c j) (d c j)
    rw [sub_add_cancel] at this
    linarith [h.dd c j,h.du c j]
  have hnu := nu_rest (y:=y) (l:=l) h.m0 hu h.hull {l,r}
  rw [sum_pair hw.ne] at hnu
  have hNr : Nu m u C y r = Nu m u C y l+(C r-C l) := by unfold Nu; ring
  have hxbl := sgB_ok hw.dl n
  have hxbr := sgB_ok hw.dr n'
  have hWpl := Wt_pos (u:=u) (y:=y) h.m0 l
  have hWpr := Wt_pos (u:=u) (y:=y) h.m0 r
  have hMl := h.M0 l
  have hMr := h.M0 r
  set xl := sl*((n:ℝ)/125)
  set xr := sr*((n':ℝ)/125)
  set Pl := Po μ d l xl 0
  set Pr := Po μ d r xr 0
  unfold nd2
  apply bnd_spec
  have hlm := lm_ok hp.1 hp.2 hq.2 hw.MR
  rw [← hgl,← hgr] at hlm
  generalize Nat.div (Nat.mul q w.MR) p = lm at hlm ⊢
  apply fz_all; intro u0 hu₁ hu₂ _
  apply fz_all; intro u' hv₁ hv₂ _
  have hU : okc vl = 0 → okc vr = 0 → u'.Holds (Wt m u y r/Wt m u y l) := by
    intro z₁ z₂
    have vl' := hvl z₁
    have vr' := hvr z₂
    have h₁ : u0.Holds (gg xr/gg xl*(M r/M l)*Pr/Pl) := by
      have := (hlm.mul vr'.q).div vl'.q vl'.q0 vl'.q1; unfold Holds at this ⊢; rwa [hu₁,hu₂]
    have he1 : eps (σ l) xl < 1 := lt_one vl'.ep vl'.ep1
    have hq := quot_err hPr hPl hWr hWl hεr hεl he1
    have hρ : 0 < gg xr/gg xl*(M r/M l) := by positivity
    have h₂ : |Wt m u y r/Wt m u y l-gg xr/gg xl*(M r/M l)*Pr/Pl| ≤
        gg xr/gg xl*(M r/M l)*Pr/Pl*(eps (σ r) xr+eps (σ l) xl)/(1-eps (σ l) xl) := by
      rw [show Wt m u y r/Wt m u y l-gg xr/gg xl*(M r/M l)*Pr/Pl = gg xr/gg xl*(M r/M l)*(Wt m u y r/(M r*gg xr)/(Wt m u y l/(M l*gg xl))-Pr/Pl) by
        field_simp; (try ring),abs_mul,abs_of_pos hρ]
      refine (mul_le_mul_of_nonneg_left hq hρ.le).trans (le_of_eq (by ring))
    have h₃ : (wid u0 (rel (mag u0) (Nat.add vl.ep vr.ep) vl.ep)).Holds (Wt m u y r/Wt m u y l) := by
      apply h₁.wid
      refine (mul_le_mul_of_nonneg_right h₂ hS.le).trans ?_
      have hpos : 0 ≤ gg xr/gg xl*(M r/M l)*Pr/Pl := by positivity
      exact rel_ok hpos (by positivity) (by have := mag_ok h₁; rwa [abs_of_nonneg hpos] at this)
        (by push_cast [Nat.add_eq]; rw [add_mul]; linarith [vr'.ep,vl'.ep]) vl'.ep vl'.ep1
    unfold Holds at h₃ ⊢; rwa [hv₁,hv₂]
  -- the checks of this node
  let Z : Prop := okc vl = 0 ∧ okc vr = 0 ∧ u'.n = 0 ∧ u'.r < Nat.add S u'.p
  apply fz_all; intro s0 hs₁ hs₂ _
  have hs0 : Z → s0.Holds (1/(1+Wt m u y r/Wt m u y l)) := by
    intro z
    have h₁ : (⟨Nat.add S u'.p,0,u'.r⟩:B3).Holds (1+Wt m u y r/Wt m u y l) := by
      have := hU z.1 z.2.1
      unfold Holds B3.c at this ⊢
      rw [z.2.2.1] at this
      push_cast [Nat.add_eq] at this ⊢
      rwa [show (1+Wt m u y r/Wt m u y l)*S-(S+u'.p-0) = Wt m u y r/Wt m u y l*S-(u'.p-0) by ring]
    have := Holds.one.div h₁ rfl z.2.2.2
    unfold Holds at this ⊢; rwa [hs₁,hs₂]
  apply fz_all; intro shl ha₁ ha₂ _
  have hsl : Z → shl.Holds (Sh m u y l) := by
    intro z
    have := (hs0 z).wid (t:=w.eF) (x':=Sh m u y l) ((mul_le_mul_of_nonneg_right hshare.1 hS.le).trans hφ)
    unfold Holds at this ⊢; rwa [ha₁,ha₂]
  apply fz_all; intro shr' hb₁ hb₂ _
  have hsr : Z → shr'.Holds (Sh m u y r) := by
    intro z
    have := (Holds.one.add (hs0 z).neg).wid (t:=w.eF) (x':=Sh m u y r) ((mul_le_mul_of_nonneg_right (by rw [← sub_eq_add_neg]; exact hshare.2) hS.le).trans hφ)
    unfold Holds at this ⊢; rwa [hb₁,hb₂]
  unfold nd3
  apply fz_all; intro nl hc₁ hc₂ _
  have hnl : Z → nl.Holds (Nu m u C y l) := by
    intro z
    have := (((hsl z).mul (hvl z.1).A).add ((hsr z).mul (hw.G.add (hvr z.2.1).A))).neg.wid (t:=Nat.add (Nat.mul 128 w.eF) 1) (x':=Nu m u C y l) (by
      rw [show Nu m u C y l- -(Sh m u y l*Am m u C y l+Sh m u y r*(C r-C l+Am m u C y r)) =
        Nu m u C y l+(Sh m u y l*(C l-C l+Am m u C y l)+Sh m u y r*(C r-C l+Am m u C y r)) by ring]
      refine (mul_le_mul_of_nonneg_right hnu hS.le).trans ?_
      push_cast [Nat.add_eq,Nat.mul_eq]
      have : (0:ℝ) ≤ w.eF := Nat.cast_nonneg _
      rw [mul_assoc]; generalize Rest m u y _*(S:ℝ) = R at hφ ⊢
      linarith)
    unfold Holds at this ⊢; rwa [hc₁,hc₂]
  apply fz_all; intro nr hd₁ hd₂ _
  have hnr : Z → nr.Holds (Nu m u C y r) := by
    intro z; rw [hNr]; have := (hnl z).add hw.G; unfold Holds at this ⊢; rwa [hd₁,hd₂]
  apply bnd_spec; apply bnd_spec
  generalize Nat.div (Nat.mul n S) 125 = ql at hxbl ⊢
  generalize Nat.div (Nat.mul n' S) 125 = qr at hxbr ⊢
  unfold nd4
  apply jB_spec (Z:=Z) hnl hxbl.1 (fun z => (hvl z.1).A) (fun z => (hvl z.1).B); intro tl jl htl hjl
  apply jB_spec (Z:=Z) hnr hxbr.1 (fun z => (hvr z.2.1).A) (fun z => (hvr z.2.1).B); intro tr jr htr hjr
  apply fun3_spec (Z:=Z) (UL:=UL) (UR:=UR) h hw.dl (hL l) (hR l) hy hsl hnl hjl (fun z => hvl z.1); intro a0 a1 a2 hf₁
  apply fun3_spec (Z:=Z) (UL:=UL) (UR:=UR) h hw.dr (hL r) (hR r) hy' hsr hnr hjr (fun z => hvr z.2.1); intro a3 a4 a5 hf₂
  have hF : Z → ∀ i, ((⟨a0,a1,a2,a3,a4,a5⟩:FV).at i).Holds (f2 (fnc m u M UL UR y l) (fnc m u M UL UR y r) i) := by
    intro z i
    have h₁ := hf₁ z; have h₂ := hf₂ z
    fin_cases i
    exacts [h₁.1,h₁.2.1,h₁.2.2,h₂.1,h₂.2.1,h₂.2.2]
  generalize (⟨a0,a1,a2,a3,a4,a5⟩:FV) = F at hF ⊢
  unfold nd5
  apply testK_spec (Z:=Z) h hw.dl hn hy hnl hxbl.1 htl hxbl.2 hp hF (fun z => hvl z.1); intro V L z₁ hl₁ ht₁ hz₁
  apply testK_spec (Z:=Z) h hw.dr hn' hy' hnr hxbr.1 htr hxbr.2 hq hF (fun z => hvr z.2.1); intro W K z₂ hl₂ ht₂ hz₂
  unfold nd6
  apply hk _ _ _ _ _ _ hl₁ hl₂
  intro hz hp1 hq1
  unfold szB at hz
  simp only [Nat.add_eq,Nat.sub_eq] at hz
  have hzz : Z := ⟨by omega,by omega,by omega,by simp only [Nat.add_eq]; omega⟩
  have hex : excess (mags F) w.FM = 0 := by omega
  have hsz : Nat.shiftRight (z₁+z₂+(packL 1 (cen F)+packL 1 (mags F))) 52 = 0 := by omega
  have hsz' : z₁+z₂+(packL 1 (cen F)+packL 1 (mags F)) < 2^52 := by
    have e : Nat.shiftRight (z₁+z₂+(packL 1 (cen F)+packL 1 (mags F))) 52 = (z₁+z₂+(packL 1 (cen F)+packL 1 (mags F)))/2^52 := Nat.shiftRight_eq_div_pow _ _
    rw [e] at hsz; omega
  have hcF : ∀ a ∈ cen F, a < 2^52 := by
    simp only [packL,hr,cen,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hsz'
    simp only [cen,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have hmF : ∀ a ∈ mags F, a < 2^52 := by
    simp only [packL,hr,mags,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hsz'
    simp only [mags,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have el : vl.et < 2^41 := by
    have h₁ := (hvl hzz.1).ete; have h₂ := (hvl hzz.1).ep1; rw [show S = 1099511627776 from rfl] at h₂; omega
  have er : vr.et < 2^41 := by
    have h₁ := (hvr hzz.2.1).ete; have h₂ := (hvr hzz.2.1).ep1; rw [show S = 1099511627776 from rfl] at h₂; omega
  have s₁ := hz₁ (by omega) hp1 el hmF
  have s₂ := hz₂ (by omega) hq1 er hmF
  refine ⟨ht₁ hzz,ht₂ hzz,?_,hcF,s₁.1,s₂.1,s₁.2,s₂.2⟩
  intro i
  have h₁ := excess_ok _ _ hex i
  have h₂ := mag_ok (hF hzz i)
  refine h₂.trans ?_
  have h₃ : (mags F).getD i 0 = mag (F.at i) := by fin_cases i <;> rfl
  rw [← h₃]; exact_mod_cast h₁
theorem z3_ok : z3.Holds 0 := by simp [Holds,B3.c,z3]
theorem nd1_spec {Q : Nat → Prop} {w : WD} {l : Fin 13} {sl : ℝ} {n T : ℕ} (h : Src m u μ d C M σ) (hw : CDok μ d (σ l) (eL l) (eR l) w.l l sl)
    (hL : ∀ c, |UL c-C c-eL c| ≤ σ c) (hR : ∀ c, |UR c-C c-eR c| ≤ σ c) (hn : n ≤ 1100)
    (hy : y = C l+sl*(n/125)) (hp : PHok (phT T n) n) (hφ : Rest m u y {l}*S ≤ w.eF)
    (hk : ∀ F V L z, L.length = 24 → (z = 0 → phT T n < 2^101 →
      TestOK y (Mu m u y) (C l) (σ l) (eL l) (eR l) (sl*(n/125)) (phT T n/2^100) (f2 (fnc m u M UL UR y l) 0) F V L ∧
      (∀ i : Fin 6, |f2 (fnc m u M UL UR y l) 0 i| *S ≤ w.FM.getD i 0) ∧
      (∀ a ∈ cen F, a < 2^52) ∧ (∀ a ∈ cen V, a < 2^52) ∧ ∀ a ∈ L, a < 2^225) →
      Q (Nat.add (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul (phT T n) (geo (Nat.mul n X))))
        (Nat.mul (Nat.pow Y 48) (Nat.add (packL X L) (Nat.mul (Nat.pow X 48) z))))) : Q (nd1 T w n) := by
  have hS := S_pos
  unfold nd1
  apply bnd_spec
  generalize phT T n = p at hp hk ⊢
  apply cellK_spec h hw hn hy; intro vl hvl
  have hu (c j) : |u c j-C c| ≤ 0.1375 := by
    have := abs_add_le (u c j-C c-d c j) (d c j)
    rw [sub_add_cancel] at this
    linarith [h.dd c j,h.du c j]
  have hnu := nu_rest (y:=y) (l:=l) h.m0 hu h.hull {l}
  rw [sum_singleton] at hnu
  have hr0 := Rest_pos (u:=u) (y:=y) h.m0 {l}
  have h1 : Rest m u y {l}+Sh m u y l = 1 := by
    rw [← Sh_sum (u:=u) (y:=y) h.m0,← sum_sdiff (subset_univ ({l}:Finset (Fin 13))),sum_singleton]; rfl
  have hxbl := sgB_ok hw n
  set xl := sl*((n:ℝ)/125)
  set Pl := Po μ d l xl 0
  let Z : Prop := okc vl = 0
  unfold ne2
  apply fz_all; intro shl ha₁ ha₂ _
  have hsl : shl.Holds (Sh m u y l) := by
    have := Holds.one.wid (t:=w.eF) (x':=Sh m u y l) (by
      rw [show Sh m u y l-1 = -Rest m u y {l} by linarith,abs_neg,abs_of_nonneg hr0]; exact hφ)
    unfold Holds at this ⊢; rwa [ha₁,ha₂]
  apply fz_all; intro nl hc₁ hc₂ _
  have hnl : Z → nl.Holds (Nu m u C y l) := by
    intro z
    have := (hsl.mul (hvl z).A).neg.wid (t:=Nat.add (Nat.mul 128 w.eF) 1) (x':=Nu m u C y l) (by
      rw [show Nu m u C y l- -(Sh m u y l*Am m u C y l) = Nu m u C y l+Sh m u y l*(C l-C l+Am m u C y l) by ring]
      refine (mul_le_mul_of_nonneg_right hnu hS.le).trans ?_
      push_cast [Nat.add_eq,Nat.mul_eq]
      have : (0:ℝ) ≤ w.eF := Nat.cast_nonneg _
      rw [mul_assoc]; generalize Rest m u y _*(S:ℝ) = R at hφ ⊢
      linarith)
    unfold Holds at this ⊢; rwa [hc₁,hc₂]
  apply bnd_spec
  generalize Nat.div (Nat.mul n S) 125 = ql at hxbl ⊢
  unfold ne4
  apply jB_spec (Z:=Z) hnl hxbl.1 (fun z => (hvl z).A) (fun z => (hvl z).B); intro tl jl htl hjl
  apply fun3_spec (Z:=Z) (UL:=UL) (UR:=UR) h hw (hL l) (hR l) hy (fun _ => hsl) hnl hjl (fun z => hvl z); intro a0 a1 a2 hf₁
  have hF : Z → ∀ i, ((⟨a0,a1,a2,z3,z3,z3⟩:FV).at i).Holds (f2 (fnc m u M UL UR y l) 0 i) := by
    intro z i
    have h₁ := hf₁ z
    fin_cases i
    exacts [h₁.1,h₁.2.1,h₁.2.2,z3_ok,z3_ok,z3_ok]
  generalize (⟨a0,a1,a2,z3,z3,z3⟩:FV) = F at hF ⊢
  apply testK_spec (Z:=Z) h hw hn hy hnl hxbl.1 htl hxbl.2 hp hF (fun z => hvl z); intro V L z₁ hl₁ ht₁ hz₁
  unfold ne6
  apply hk _ _ _ _ hl₁
  intro hz hp1
  unfold szB at hz
  simp only [Nat.add_eq,Nat.sub_eq] at hz
  have hzz : Z := by change okc vl = 0; omega
  have hex : excess (mags F) w.FM = 0 := by omega
  have hsz : Nat.shiftRight (z₁+(packL 1 (cen F)+packL 1 (mags F))) 52 = 0 := by omega
  have hsz' : z₁+(packL 1 (cen F)+packL 1 (mags F)) < 2^52 := by
    have e : Nat.shiftRight (z₁+(packL 1 (cen F)+packL 1 (mags F))) 52 = (z₁+(packL 1 (cen F)+packL 1 (mags F)))/2^52 := Nat.shiftRight_eq_div_pow _ _
    rw [e] at hsz; omega
  have hcF : ∀ a ∈ cen F, a < 2^52 := by
    simp only [packL,hr,cen,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hsz'
    simp only [cen,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have hmF : ∀ a ∈ mags F, a < 2^52 := by
    simp only [packL,hr,mags,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hsz'
    simp only [mags,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have el : vl.et < 2^41 := by
    have h₁ := (hvl hzz).ete; have h₂ := (hvl hzz).ep1; rw [show S = 1099511627776 from rfl] at h₂; omega
  have s₁ := hz₁ (by omega) hp1 el hmF
  refine ⟨ht₁ hzz,?_,hcF,s₁.1,s₁.2⟩
  intro i
  have h₁ := excess_ok _ _ hex i
  have h₂ := mag_ok (hF hzz i)
  refine h₂.trans ?_
  have h₃ : (mags F).getD i 0 = mag (F.at i) := by fin_cases i <;> rfl
  rw [← h₃]; exact_mod_cast h₁
end node
end
end Wits.Gaussian.V14.Red.EP
end
