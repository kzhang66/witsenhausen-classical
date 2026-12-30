/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP68Frame







/- Source module: CP68Integrals -/
@[expose] public section

-- V14NewGramAbstractAverage
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse.Motion
set_option maxRecDepth 21000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {l r : ℝ} {f g : ℝ → ℝ} {K : ℝ → ℂ}

def average (l r : ℝ) (disc : Bool) (f : ℝ → ℝ) :=
  if disc then ∑ k, ruleCoeff k*(span l r*f (mapped l r (ruleNode k)))
  else ∫ x in l..r, f x

def cumulative (l r : ℝ) (disc : Bool) (K : ℝ → ℂ) :=
  if disc then ∑ k, (ruleCoeff k:ℂ)*((span l r:ℂ)*K (mapped l r (ruleNode k)))
  else ∫ x in l..r, K x

theorem mono (hl : l < r) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc l r, f x ≤ g x) (disc : Bool) :
    average l r disc f ≤ average l r disc g := by
  cases disc
  · exact intervalIntegral.integral_mono_on hl.le (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) h
  have he : 0 < span l r := half_pos (sub_pos.mpr hl)
  unfold average
  simp only [if_true]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h _ (node_inside hl k)) he.le)
    (le_trans (by norm_num) (nodes k).1.le)

theorem affine (l r : ℝ) (disc : Bool) (hf : Continuous f) (hg : Continuous g) (A B U : ℝ) :
    average l r disc (fun x => A*f x+B*g x-U) =
      A*average l r disc f+B*average l r disc g-U*average l r disc (fun _ => 1) := by
  cases disc
  · change (∫ x in l..r, A*f x+B*g x-U) =
      A*(∫ x in l..r, f x)+B*(∫ x in l..r, g x)-U*(∫ _ in l..r, (1:ℝ))
    have h₁ : Continuous (fun x => A*f x) := continuous_const.mul hf
    have h₂ : Continuous (fun x => B*g x) := continuous_const.mul hg
    erw [intervalIntegral.integral_sub ((h₁.add h₂).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    ring
  simp only [average,if_true,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unit_mass (hl : l < r) (hu : r-l < 13.1) (disc : Bool) :
    average l r disc (fun _ => 1) ≤ 15 := by
  cases disc
  · simp only [average,Bool.false_eq_true,if_false,intervalIntegral.integral_const,
      smul_eq_mul,mul_one]
    exact hu.le.trans (by norm_num)
  simp only [average,if_true,mul_one,←Finset.sum_mul]
  have ht : 0 < span l r := half_pos (sub_pos.mpr hl)
  have hs : (∑ k, ruleCoeff k) ≤ 2.001 :=
    (Finset.sum_le_sum fun k _ => le_abs_self (ruleCoeff k)).trans Phase.Ellipse.Motion.weights
  exact (mul_le_mul hs (show span l r ≤ 6.55 by unfold span;linarith only [hu])
    ht.le (by norm_num)).trans (by norm_num)

theorem projection (hl : l < r) (h : Continuous K) (w : ℂ) (disc : Bool) :
    average l r disc (fun x => (w*K x).re) = (w*cumulative l r disc K).re := by
  cases disc
  · change (∫ x in l..r, (w*K x).re) = (w*∫ x in l..r, K x).re
    rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_of_le hl.le]
    exact integral_re ((continuous_const.mul h).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [average,cumulative,if_true,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm w,mul_left_comm w]
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]

theorem triangle (hl : l < r) (_h : Continuous K) (disc : Bool) :
    ‖cumulative l r disc K‖ ≤ average l r disc (fun x => ‖K x‖) := by
  cases disc
  · change ‖∫ x in l..r, K x‖ ≤ ∫ x in l..r, ‖K x‖
    rw [intervalIntegral.integral_of_le hl.le,intervalIntegral.integral_of_le hl.le]
    exact norm_integral_le_integral_norm _
  simp only [average,cumulative,if_true]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  have he : 0 < span l r := half_pos (sub_pos.mpr hl)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos he,abs_of_pos (lt_trans (by norm_num) (nodes k).1)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractModulus
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a : ℝ} {z : ℂ}

def Kcell (p : Parameters) (c : Cell) (a r : ℝ) (z : ℂ) (disc : Bool) :=
  cumulative (left c a) (right c a) disc (kernel p c a r z)
def den (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool) :=
  ∑ i, Kcell p (C i) a r z disc
def keep (z : ℂ) := inflate z*0.23
def bonus (z : ℂ) := inflate z*adjust z.re*0.009
def loss (z : ℂ) := inflate z*adjust z.re*(2*Real.exp (-128))

theorem Frame.step (h : Frame p C r a) (hz : |z.im| ≤ 0.083)
    (i : Fin (m+1)) (disc : Bool) :
    keep z*part p (C i) a r z.re disc + bonus z*part p (C i) a r (anchor z.re) disc -
      loss z*15 ≤ (turn z*Kcell p (C i) a r z disc).re := by
  let c := C i
  let l := left c a
  let b := right c a
  have hf := atom_cont h.sigma c a r z.re
  have hg := atom_cont h.sigma c a r (anchor z.re)
  have hu : 0 < loss z := by unfold loss inflate adjust;positivity
  have hw := unit_mass (h.ordered i) (h.envelope.width.moved h.time i).2 disc
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hw hu.le) _).trans ?_
  change keep z*average l b disc (atom p c a r z.re) +
    bonus z*average l b disc (atom p c a r (anchor z.re)) -
    loss z*average l b disc (fun _ => 1) ≤ (turn z*cumulative l b disc (kernel p c a r z)).re
  rw [←affine l b disc hf hg,←Translate.projection (h.ordered i) (kernel_cont h.sigma c a r z)]
  refine mono (h.ordered i)
    (((continuous_const.fun_mul hf).fun_add (continuous_const.fun_mul hg)).fun_sub continuous_const)
    (Complex.continuous_re.comp (continuous_const.fun_mul (kernel_cont h.sigma c a r z))) ?_ disc
  intro x hx
  exact le_trans (le_of_eq (by unfold keep bonus loss c;ring)) (h.projection hz hx)

theorem Frame.surplus (h : Frame p C r a) (hm : m ≤ 12) (z : ℂ) (disc : Bool) :
    (∑ _i : Fin (m+1), loss z*15) < bonus z * evidence p C a r (anchor z.re) disc := by
  have hh : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (by omega : m+1 ≤ 13)
  have he := exp_lower_nat 22
  norm_num at he
  have hm' : 390*Real.exp (-128) < 0.009*evidence p C a r (anchor z.re) disc := by
    have hb := h.inner (anchor_bounded z.re) disc
    rw [show (-106:ℝ) = 22+(-128) by norm_num,Real.exp_add] at hb
    linarith only [hb,mul_le_mul_of_nonneg_right he (Real.exp_pos (-128)).le,Real.exp_pos (-128)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : 0 < inflate z*adjust z.re := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  unfold loss bonus
  linarith only [mul_lt_mul_of_pos_left hm' hp,
    mul_le_mul_of_nonneg_right hh (mul_pos hp (Real.exp_pos (-128))).le]

theorem Frame.modulus (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) :
    0.23*(inflate z * evidence p C a r z.re disc) < ‖den p C a r z disc‖ := by
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h.step hz i disc)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.mul_sum,←Complex.re_sum] at hi
  have hu := h.surplus hm z disc
  have hs : keep z*evidence p C a r z.re disc < (turn z * den p C a r z disc).re := by
    rw [den,Finset.mul_sum]
    unfold evidence at hu ⊢
    apply lt_of_lt_of_le _ hi
    linarith only [hu]
  have hn := hs.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_mul,turn_norm,one_mul,keep] at hn
  exact lt_of_eq_of_lt (by ring) hn

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractReceiver
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a B : ℝ} {z : ℂ}
    {i : Fin (m+1)} {U : ℝ → ℂ}

def moment (p : Parameters) (c : Cell) (a r : ℝ) (z : ℂ) (disc : Bool)
    (U : ℝ → ℂ) := cumulative (left c a) (right c a) disc
      (fun x => U x * kernel p c a r z x)

def first (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool) :=
  ∑ i, moment p (C i) a r z disc (fun x => (RealCell (C i) r a x:ℂ))

def mean (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool) :=
  first p C a r z disc / den p C a r z disc

theorem scalar (l b : ℝ) (disc : Bool) (k : ℝ) (f : ℝ → ℝ) :
    average l b disc (fun x => k*f x) = k*average l b disc f := by
  cases disc
  · exact intervalIntegral.integral_const_mul _ _
  simp only [average,if_true,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Frame.bound (h : Frame p C r a) (z : ℂ) (disc : Bool) (hU : Continuous U)
    (hu : ∀ x ∈ Icc (left (C i) a) (right (C i) a), ‖U x‖ ≤ B) :
    ‖moment p (C i) a r z disc U‖ ≤ B*(inflate z * part p (C i) a r z.re disc) := by
  have hf := kernel_cont h.sigma (C i) a r z
  have hg := atom_cont h.sigma (C i) a r z.re
  refine (triangle (h.ordered i) (hU.fun_mul hf) disc).trans ?_
  change _ ≤ B*(inflate z * average (left (C i) a) (right (C i) a) disc (atom p (C i) a r z.re))
  rw [←scalar,←scalar]
  refine mono (h.ordered i) (hU.fun_mul hf).norm
    (continuous_const.fun_mul (continuous_const.fun_mul hg)) ?_ disc
  intro x hx
  rw [norm_mul,←kernel_norm]
  exact mul_le_mul_of_nonneg_right (hu x hx) (norm_nonneg _)

theorem Frame.abs_sum (_h : Frame p C r a) (z : ℂ) (disc : Bool) :
    (∑ i, average (left (C i) a) (right (C i) a) disc
      (fun x => ‖kernel p (C i) a r z x‖)) = inflate z * evidence p C a r z.re disc := by
  rw [evidence,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kernel_norm,scalar]
  rfl

theorem Frame.real_nonneg (h : Frame p C r a) (y : ℝ) (disc : Bool) :
    0 ≤ evidence p C a r y disc := by
  refine le_trans ?_ (h.single 0 y disc)
  cases disc
  · exact h.envelope.positive h.sigma h.time 0 (y+r)
  exact le_trans (mul_nonneg (by norm_num) (atom_pos ..).le) (h.taken 0 0 y)

theorem Frame.den_positive (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) : 0 < ‖den p C a r z disc‖ :=
  lt_of_le_of_lt (mul_nonneg (by norm_num)
    (mul_nonneg (Real.exp_pos _).le (h.real_nonneg z.re disc))) (h.modulus hm hz disc)

theorem Frame.mean_bound (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) : ‖mean p C a r z disc‖ < 198 := by
  have hn : ‖first p C a r z disc‖ ≤ 45.4*(inflate z*evidence p C a r z.re disc) := by
    rw [evidence,Finset.mul_sum,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    apply h.bound
    · have := (C i).hu
      unfold RealCell val
      fun_prop
    intro x hx
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (h.bounds.support i a h.time x hx a h.time).1.le
  rw [mean,norm_div,div_lt_iff₀ (h.den_positive hm hz disc)]
  linarith only [hn,h.modulus hm hz disc,h.den_positive hm hz disc]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractEntire
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 14500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a l b : ℝ} {z : ℂ}
    {i : Fin (m+1)} {U : ℝ → ℂ}

theorem since_compact (hl : l < b) {F G : ℂ → ℝ → ℂ}
    (hf : ∀ z, Continuous (F z)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ x z, HasDerivAt (fun w => F w x) (G z x) z) (disc : Bool) :
    Differentiable ℂ (fun z => cumulative l b disc (F z)) := by
  cases disc
  · intro z
    have hm : IsCompact (Metric.closedBall z 1 ×ˢ Icc l b) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    obtain ⟨M,hM⟩ := hm.exists_bound_of_continuousOn hg.continuousOn
    have hc : AEStronglyMeasurable (G z) (volume.restrict (Ioc l b)) :=
      (hg.comp (continuous_const (y:=z) |>.prodMk continuous_id)).aestronglyMeasurable
    have he : ∀ᵐ x ∂volume.restrict (Ioc l b), ∀ w ∈ Metric.ball z 1, ‖G w x‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact fun w hw => hM (w,x) ⟨Metric.ball_subset_closedBall hw,⟨hx.1.le,hx.2⟩⟩
    change DifferentiableAt ℂ (fun w => ∫ x in l..b, F w x) z
    simp only [intervalIntegral.integral_of_le hl.le]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioc l b))
      (F:=F) (F':=G) (x₀:=z) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
      (Eventually.of_forall fun w => (hf w).aestronglyMeasurable)
      ((hf z).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hc he
      ((continuous_const (y:=M)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun x w _ => hd x w)).2.differentiableAt
  unfold cumulative
  simp only [if_true]
  apply Differentiable.fun_sum
  intro k _
  exact differentiable_const _ |>.mul ((differentiable_const _).mul (fun z => (hd _ z).differentiableAt))

theorem weighted (_hp : p.σ = 5) (c : Cell) (a r : ℝ) (_hu : Continuous U) (x : ℝ) (z : ℂ) :
    HasDerivAt (fun w => U x*kernel p c a r w x)
      (-(z-RealCell c r a x)*(U x*kernel p c a r z x)) z := by
  have hh := (((((hasDerivAt_id' z).sub_const (RealCell c r a x:ℂ)).pow 2).div_const 2).neg.cexp)
  unfold kernel complexPhi
  convert ((hh.const_mul (unitFactor:ℂ)).mul_const (dens p x:ℂ)).const_mul (U x) using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem entire (hp : p.σ = 5) (c : Cell) (a r : ℝ) (hl : left c a < right c a)
    (disc : Bool) (hu : Continuous U) :
    Differentiable ℂ (fun z => moment p c a r z disc U) := by
  have hh := c.hu
  have hf := continuous_dens hp
  refine since_compact hl (F:=fun z x => U x*kernel p c a r z x)
    (G:=fun z x => -(z-RealCell c r a x)*(U x*kernel p c a r z x))
    (fun z => hu.mul (kernel_cont hp c a r z)) ?_ (weighted hp c a r hu) disc
  unfold Function.uncurry kernel RealCell complexPhi val
  fun_prop

theorem Frame.analytic_den (h : Frame p C r a) (disc : Bool) (z : ℂ) :
    AnalyticAt ℂ (fun w => den p C a r w disc) z := by
  unfold den
  apply Finset.analyticAt_fun_sum
  intro i _
  simpa only [moment,one_mul,Kcell] using
    (entire h.sigma (C i) a r (h.ordered i) disc (U:=fun _ => 1) continuous_const).analyticAt z

theorem Frame.analytic_mean (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) : AnalyticAt ℂ (fun w => mean p C a r w disc) z := by
  unfold mean
  refine AnalyticAt.div ?_ (h.analytic_den disc z) (norm_pos_iff.mp (h.den_positive hm hz disc))
  unfold first
  apply Finset.analyticAt_fun_sum
  intro i _
  have he : Continuous (fun x => (RealCell (C i) r a x:ℂ)) := by
    have := (C i).hu
    unfold RealCell val
    fun_prop
  exact (entire h.sigma (C i) a r (h.ordered i) disc he).analyticAt z

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractFormula
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a : ℝ} {z : ℂ}

def bulk (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool)
    (i : Fin (m+1)) :=
  moment p (C i) a r z disc (fun x =>
    testFactor true (mean p C a r z disc) z (RealCell (C i) r a x))

def side (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool)
    (i : Fin (m+1)) (x : ℝ) :=
  ((RealCell (C i) r a x:ℂ)-mean p C a r z disc)*kernel p (C i) a r z x

def both (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool) (k : Fin m) :=
  side p C a r z disc k.castSucc (right (C k.castSucc) a) -
    side p C a r z disc k.succ (left (C k.succ) a)

def relative (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ)
    (disc : Bool) (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) :=
  ((∑ j, ((Q j-Q i:ℝ):ℂ)*bulk p C a r z disc j)+both p C a r z disc k) /
    den p C a r z disc / (l:ℂ)

theorem linearity (l b : ℝ) (disc : Bool) (h z : ℂ) {U K : ℝ → ℂ}
    (hu : Continuous U) (hk : Continuous K) :
    cumulative l b disc (fun x => testFactor true h z (U x)*K x) =
      (1-h*z)*cumulative l b disc K+
      (z+h)*cumulative l b disc (fun x => U x*K x)-
      cumulative l b disc (fun x => U x^2*K x) := by
  cases disc
  · have he : (fun x => testFactor true h z (U x)*K x) =
        fun x => (1-h*z)*K x+(z+h)*(U x*K x)-U x^2*K x := by
      funext x
      rw [testFactor,if_pos rfl];ring
    have hf : Continuous (fun x => (1-h*z)*K x) := continuous_const.mul hk
    have hg : Continuous (fun x => (z+h)*(U x*K x)) := continuous_const.mul (hu.mul hk)
    have hd : Continuous (fun x => U x^2*K x) := (hu.pow 2).mul hk
    simp only [cumulative,Bool.false_eq_true,if_false,he]
    erw [intervalIntegral.integral_sub ((hf.add hg).intervalIntegrable _ _)
      (hd.intervalIntegrable _ _),intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp only [cumulative,if_true,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib,testFactor]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Frame.bulk_analytic (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (i : Fin (m+1)) :
    AnalyticAt ℂ (fun w => bulk p C a r w disc i) z := by
  let U := fun x => (RealCell (C i) r a x:ℂ)
  have hu : Continuous U := by
    have := (C i).hu
    unfold U RealCell val
    fun_prop
  have he : (fun w => bulk p C a r w disc i) =
      fun w => (1-mean p C a r w disc*w)*Kcell p (C i) a r w disc+
        (w+mean p C a r w disc)*moment p (C i) a r w disc U-
        moment p (C i) a r w disc (fun x => U x^2) := by
    funext w
    exact linearity _ _ disc _ w hu (kernel_cont h.sigma _ a r w)
  have hd : AnalyticAt ℂ (fun w => Kcell p (C i) a r w disc) z := by
    simpa only [moment,one_mul,Kcell] using
      (entire h.sigma (C i) a r (h.ordered i) disc (U:=fun _ => 1) continuous_const).analyticAt z
  have hh := h.analytic_mean hm hz disc
  rw [he]
  exact (((analyticAt_const.sub (hh.mul analyticAt_id)).mul hd).add
    ((analyticAt_id.add hh).mul ((entire h.sigma _ _ _ (h.ordered i) disc hu).analyticAt z))).sub
    ((entire h.sigma _ _ _ (h.ordered i) disc (hu.pow 2)).analyticAt z)

theorem Frame.side_analytic (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (i : Fin (m+1)) (x : ℝ) :
    AnalyticAt ℂ (fun w => side p C a r w disc i x) z := by
  unfold side
  refine (analyticAt_const.sub (h.analytic_mean hm hz disc)).mul ?_
  apply Differentiable.analyticAt
  unfold kernel complexPhi
  fun_prop

theorem Frame.relative_analytic (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (k : Fin m) (Q : Fin (m+1) → ℝ) {l : ℝ} (hl : 0 < l) (i : Fin (m+1)) :
    AnalyticAt ℂ (fun w => relative p C a r w disc k Q l i) z := by
  unfold relative both
  refine AnalyticAt.div (AnalyticAt.div ?_ (h.analytic_den disc z)
    (norm_pos_iff.mp (h.den_positive hm hz disc))) analyticAt_const
    (show (l:ℂ) ≠ 0 by exact_mod_cast hl.ne')
  refine AnalyticAt.add ?_ ((h.side_analytic hm hz disc _ _).sub (h.side_analytic hm hz disc _ _))
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.mul (h.bulk_analytic hm hz disc j)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractIdentity
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a y : ℝ}

theorem real_rule {l b : ℝ} (hl : l < b) {K : ℝ → ℂ} {f : ℝ → ℝ}
    (he : ∀ x, K x = (f x:ℂ)) :
    cumulative l b false K = ((∫ x in l..b, f x:ℝ):ℂ) := by
  change (∫ x in l..b, K x) = _
  rw [intervalIntegral.integral_of_le hl.le,intervalIntegral.integral_of_le hl.le]
  simp_rw [he]
  rw [integral_complex_ofReal]

theorem Frame.den_real (h : Frame p C r a) (y : ℝ) :
    den p C a r y false = (V13.Flow.total C (dens p) (y+r) 0 a:ℂ) := by
  rw [den,V13.Flow.total,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ =>
    real_rule (h.ordered i) (kernel_real p (C i) a r y)

theorem Frame.first_real (h : Frame p C r a) (y : ℝ) :
    first p C a r y false =
      ((V13.Flow.linear C (dens p) (y+r) 0 0 a-r*V13.Flow.total C (dens p) (y+r) 0 a:ℝ):ℂ) := by
  rw [first,V13.Flow.linear,V13.Flow.total,Finset.mul_sum,←Finset.sum_sub_distrib,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let c := C i
  have hu : Continuous (inside c (dens p) (y+r) 0 0 a) := by
    have := c.hu
    have hf := continuous_dens h.sigma
    unfold inside V13.Flow.density zed val gauss
    fun_prop
  have hv : Continuous (fun x => r*V13.Flow.density c (dens p) (y+r) 0 a x) :=
    continuous_const.mul (atom_cont h.sigma c a r y)
  rw [slab,slab,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
    (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  apply real_rule (h.ordered i)
  intro x
  rw [kernel_real,←Complex.ofReal_mul,RealCell,inside,sub_zero,sub_mul]
  rfl

theorem Frame.mean_real (h : Frame p C r a) (y : ℝ) :
    mean p C a r y false = ((postAt C (dens p) a (y+r)-r:ℝ):ℂ) := by
  have hh := strictly_positive C (continuous_dens h.sigma) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos) (y+r) 0 a h.ordered
  rw [mean,h.first_real,h.den_real,←Complex.ofReal_div,sub_div,mul_div_cancel_right₀ _ hh.ne']
  rfl

theorem Frame.bulk_real (h : Frame p C r a) (y : ℝ) (i : Fin (m+1)) :
    bulk p C a r y false i =
      ((∫ x in left (C i) a..right (C i) a,
        V13.Flow.D (postAt C (dens p) a (y+r)) (y+r) (val (C i) a x)*dens p x:ℝ):ℂ) := by
  unfold bulk moment
  apply real_rule (h.ordered i)
  intro x
  simp only [h.mean_real,kernel_real,as_product,testFactor,if_pos rfl,RealCell,
    V13.Flow.D,show y-(val (C i) a x-r) = y+r-val (C i) a x by ring]
  push_cast
  ring

theorem Frame.side_real (h : Frame p C r a) (y : ℝ) (i : Fin (m+1)) (x : ℝ) :
    side p C a r y false i x =
      ((V13.Flow.E (postAt C (dens p) a (y+r)) (y+r) (val (C i) a x)*dens p x:ℝ):ℂ) := by
  rw [side,h.mean_real,kernel_real,as_product,RealCell,sub_sub_eq_add_sub,V13.Flow.E]
  push_cast
  ring

theorem Frame.both_real (h : Frame p C r a) (hj : Joined C) (y : ℝ) (k : Fin m) :
    both p C a r y false k = ((dens p (left (C k.succ) a) *
      jumpE C (y+r) (postAt C (dens p) a (y+r)) a k:ℝ):ℂ) := by
  rw [both,h.side_real,h.side_real,common_cut hj k a]
  unfold jumpE
  push_cast
  ring

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractSigmoid
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 22000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {z : ℂ}

def den (z : ℂ) := Complex.exp z + Complex.exp (-z)
def sigma (z : ℂ) := Complex.exp z / den z
def slope (z : ℂ) := 2/(den z)^2
def atReal (x : ℝ) := 1/(1+Real.exp (-2*x))
def amp := Real.cos 0.070 ^ 2

theorem cosine : 0.9975 ≤ Real.cos 0.070 := by
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=0.070)]

theorem amp_lower : 0.995 ≤ amp := by
  unfold amp
  linarith only [pow_le_pow_left₀ (by norm_num) cosine 2]

theorem amp_positive : 0 < amp := lt_of_lt_of_le (by norm_num) amp_lower

theorem expand (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  linarith only [Real.add_one_le_exp x,Real.add_one_le_exp (-x)]

theorem lower (hz : |z.im| ≤ 0.070) :
    (Real.exp z.re + Real.exp (-z.re))*Real.cos 0.070 ≤ ‖den z‖ := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.im)
    (by linarith only [Real.pi_gt_three]) hz
  rw [Real.cos_abs] at hc
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (den z)))
  rw [den,Complex.add_re,Complex.exp_re,Complex.exp_re,Complex.neg_re,
    Complex.neg_im,Real.cos_neg,←add_mul]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem nonzero (hz : |z.im| ≤ 0.070) : den z ≠ 0 := by
  have hc : 0 < Real.cos 0.070 := lt_of_lt_of_le (by norm_num) cosine
  exact norm_pos_iff.mp ((mul_pos (by positivity) hc).trans_le (lower hz))

theorem slope_deriv (hz : |z.im| ≤ 0.070) : HasDerivAt sigma (slope z) z := by
  have h := (hasDerivAt_id' z).cexp
  have k := (hasDerivAt_id' z).neg.cexp
  have e : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  unfold sigma slope den
  refine HasDerivAt.congr_deriv (h.div (h.add k) (nonzero hz)) (Eq.symm ?_)
  congr 1
  linear_combination -2 * e

theorem agrees (x : ℝ) : sigma x = (atReal x:ℂ) := by
  have h : 0 < Real.exp x + Real.exp (-x) := by positivity
  have he : Real.exp x * Real.exp (-2*x) = Real.exp (-x) := by
    rw [←Real.exp_add];ring_nf
  have hg : Real.exp x / (Real.exp x + Real.exp (-x)) = atReal x := by
    rw [atReal,div_eq_div_iff h.ne' (by positivity),mul_add,mul_one,one_mul,he]
  rw [←hg]
  simp only [sigma,den,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_exp]

theorem peak (hz : |z.im| ≤ 0.070) : amp*‖slope z‖ ≤ 1/2 := by
  have hc : 0 < Real.cos 0.070 := lt_of_lt_of_le (by norm_num) cosine
  have he := (mul_le_mul_of_nonneg_right (expand z.re) hc.le).trans (lower hz)
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [slope,norm_div,norm_pow,Complex.norm_ofNat,←mul_div_assoc,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr (nonzero hz)) _),amp]
  linarith only [hs]

theorem tail (hz : |z.im| ≤ 0.070) : amp*‖slope z‖ ≤ 2*Real.exp (-2*|z.re|) := by
  have hc : 0 < Real.cos 0.070 := lt_of_lt_of_le (by norm_num) cosine
  have hu : Real.exp |z.re| ≤ Real.exp z.re + Real.exp (-z.re) := by
    rcases le_total 0 z.re with h|h
    · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (by positivity)
    rw [abs_of_nonpos h];exact le_add_of_nonneg_left (by positivity)
  have he := (mul_le_mul_of_nonneg_right hu hc.le).trans (lower hz)
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,←Real.exp_nat_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  rw [slope,norm_div,norm_pow,Complex.norm_ofNat,←mul_div_assoc,neg_mul,Real.exp_neg,
    ←div_eq_mul_inv,div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr (nonzero hz)) _)
      (Real.exp_pos _),amp]
  linarith only [hs]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractSpacing
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {x : ℝ} {k j : Fin n}

def Spaced (b : Fin n → ℝ) := Monotone (fun i => b i - 5.99*(i.val:ℝ))

theorem adjacent (b : Fin (n+1) → ℝ)
    (h : ∀ i : Fin n, 5.99 < b i.succ - b i.castSucc) : Spaced b := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  simp only [Fin.val_succ,show i.castSucc.val = i.val from rfl,Nat.cast_add,Nat.cast_one]
  linarith only [h i]

theorem Spaced.sorted (h : Spaced b) : Monotone b := by
  intro i j hij
  have hc : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
  have hu := h hij
  dsimp only at hu
  linarith only [hc,hu]

theorem Spaced.right (h : Spaced b)
    (hk : ∀ i, |x-b k| ≤ |x-b i|) (hj : k < j) :
    2.995 + 5.99*((j.val-(k.val+1):ℕ):ℝ) ≤ |x-b j| := by
  let q : Fin n := ⟨k.val+1,by omega⟩
  have hq := h (show k ≤ q by change k.val ≤ k.val+1;omega)
  have hr := h (show q ≤ j by change k.val+1 ≤ j.val;omega)
  have eq : (q.val:ℝ) = k.val+1 := by simp [q]
  dsimp only at hq hr
  rw [eq] at hq hr
  have hu := hk q
  have hx : x ≤ b q := by
    apply le_of_not_gt; intro he
    rw [abs_of_pos (sub_pos.mpr he)] at hu
    linarith only [hu,hq,le_abs_self (x-b k)]
  rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hu
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  linarith only [hq,hr,hu,le_abs_self (x-b k),neg_le_abs (x-b j)]

theorem Spaced.left (h : Spaced b)
    (hk : ∀ i, |x-b k| ≤ |x-b i|) (hj : j < k) :
    2.995 + 5.99*((k.val-(j.val+1):ℕ):ℝ) ≤ |x-b j| := by
  let q : Fin n := ⟨k.val-1,by omega⟩
  have hq := h (show q ≤ k by change k.val-1 ≤ k.val;omega)
  have hr := h (show j ≤ q by change j.val ≤ k.val-1;omega)
  have eq : (q.val:ℝ) = k.val-1 := by
    dsimp only [q]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  dsimp only at hq hr
  rw [eq] at hq hr
  have hu := hk q
  have hx : b q ≤ x := by
    apply le_of_not_gt; intro he
    rw [abs_of_neg (sub_neg.mpr he)] at hu
    linarith only [hu,hq,neg_le_abs (x-b k)]
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hu
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  linarith only [hq,hr,hu,neg_le_abs (x-b k),le_abs_self (x-b j)]

def first := Real.exp (-5.99)
def ratio := Real.exp (-11.98)
def sumCap := 1/2 + 4*first/(1-ratio)

theorem ratio_lt : ratio < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

theorem first_size : first ≤ 0.004 := by
  have he : 2.7^5 ≤ Real.exp ((5:ℕ)*1) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 5).trans_eq
      (Real.exp_nat_mul 1 5).symm
  have hh : 250 ≤ Real.exp (5.99) := by
    rw [show (5.99:ℝ) = (5:ℕ)*1 + 0.99 by norm_num,Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul he (Real.add_one_le_exp 0.99)
      (by norm_num) (Real.exp_pos _).le)
  rw [first,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [hh]

theorem constant : 0.341/amp * sumCap < 0.18 := by
  have hr : ratio ≤ 0.004 := (Real.exp_le_exp.mpr (by norm_num : (-11.98:ℝ) ≤ -5.99)).trans first_size
  have hd : 0 < 1-ratio := sub_pos.mpr ratio_lt
  have h : 4*first/(1-ratio) ≤ 0.017 := by
    rw [div_le_iff₀ hd]
    linarith only [hr,first_size]
  rw [sumCap,div_mul_eq_mul_div,div_lt_iff₀ amp_positive]
  linarith only [amp_lower,h]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractTails
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 9200000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {z : ℂ}

theorem ray (hz : |z.im| ≤ 0.070) (S : Finset (Fin n)) (r : Fin n → ℕ)
    (hi : Set.InjOn r ↑S) (hd : ∀ i ∈ S, 2.995 + 5.99*(r i:ℝ) ≤ |z.re-b i|) :
    (∑ i ∈ S, amp*‖slope (z-b i)‖) ≤ 2*first*(1-ratio)⁻¹ := by
  have hr : 0 < ratio := Real.exp_pos _
  have hf : 0 < first := Real.exp_pos _
  have hg := (hasSum_geometric_of_lt_one hr.le ratio_lt).mul_left (2*first)
  refine le_trans ?_ ((hg.summable.sum_le_tsum (S.image r)
    (fun k _ => show 0 ≤ 2*first*ratio^k by positivity)).trans_eq hg.tsum_eq)
  rw [Finset.sum_image hi]
  refine Finset.sum_le_sum fun i h => ?_
  have hz' : |(z-b i).im| ≤ 0.070 := by simpa using hz
  refine (tail hz').trans ?_
  rw [Complex.sub_re,Complex.ofReal_re,first,ratio,←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact Real.exp_le_exp.mpr (by linarith only [hd i h])

theorem whole [NeZero n] (hb : Spaced b) (hz : |z.im| ≤ 0.070) :
    (∑ i, amp*‖slope (z-b i)‖) ≤ sumCap := by
  obtain ⟨k,hk,hu⟩ := Finset.univ.exists_min_image (fun i => |z.re-b i|) Finset.univ_nonempty
  have h : ∀ i, |z.re-b k| ≤ |z.re-b i| := fun i => hu i (Finset.mem_univ i)
  let S := Finset.univ.erase k
  let l := S.filter (fun i => i < k)
  let r := S.filter (fun i => ¬i < k)
  have hl (i : Fin n) (hi : i ∈ l) : i < k := (Finset.mem_filter.mp hi).2
  have hr (i : Fin n) (hi : i ∈ r) : k < i := by
    obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hi
    exact lt_of_le_of_ne (le_of_not_gt h₁) (Finset.mem_erase.mp h₀).1.symm
  have h₁ := ray (b:=b) hz l (fun i => k.val-(i.val+1)) (by
    intro i hi j hj h'
    have hi' := hl i hi
    have hj' := hl j hj
    dsimp only at h'
    omega) (fun i hi => hb.left h (hl i hi))
  have h₂ := ray (b:=b) hz r (fun i => i.val-(k.val+1)) (by
    intro i hi j hj h'
    have hi' := hr i hi
    have hj' := hr j hj
    dsimp only at h'
    omega) (fun i hi => hb.right h (hr i hi))
  have h₃ := peak (z:=z-b k) (by simpa using hz)
  rw [←Finset.sum_erase_add _ _ hk,←Finset.sum_filter_add_sum_filter_not S (fun i => i < k)]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  unfold sumCap
  ring

theorem small [NeZero n] (hb : Spaced b) (hz : |z.im| ≤ 0.070)
    {v : Fin n → ℂ} (hv : ∀ i, ‖v i‖ ≤ 0.341) :
    ‖∑ i, v i*slope (z-b i)‖ < 0.18 := by
  have ha : 0 < amp := amp_positive
  apply lt_of_le_of_lt _ constant
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (whole hb hz) (by positivity))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul,←mul_assoc,div_mul_cancel₀ _ ha.ne']
  exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractConvex
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ}

def move (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :=
  e 0 + ∑ i, (e i.succ-e i.castSucc)*atReal (x-b i)
def realY (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) := x+move b e x
def weight (s : Fin n → ℝ) (i : Fin (n+1)) :=
  Fin.cases (motive:=fun _ => ℝ) 1 s i - Fin.lastCases (motive:=fun _ => ℝ) 0 s i
def fractions (b : Fin n → ℝ) (x : ℝ) (i : Fin n) := atReal (x-b i)

theorem bounded (x : ℝ) : atReal x ∈ Icc (0:ℝ) 1 := by
  unfold atReal
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem ordered (h : Spaced b) (x : ℝ) : Antitone (fractions b x) := by
  intro i j hij
  unfold fractions atReal
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith only [h.sorted hij])))

theorem nonnegative (h : Spaced b) (x : ℝ) (i : Fin (n+1)) :
    0 ≤ weight (fractions b x) i := by
  have up (k : Fin (n+1)) : Fin.lastCases (motive:=fun _ => ℝ) 0 (fractions b x) k ≤ 1 := by
    cases k using Fin.lastCases with
    | last => simp
    | cast j => simpa [fractions] using (bounded (x-b j)).2
  unfold weight
  rw [sub_nonneg]
  cases i using Fin.cases with
  | zero => rw [Fin.cases_zero];exact up _
  | succ j =>
    rw [Fin.cases_succ]
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      cases j using Fin.lastCases with
      | last =>
        rw [show (Fin.last m).succ = Fin.last (m+1) from rfl,Fin.lastCases_last]
        exact (bounded _).1
      | cast k =>
        rw [show k.castSucc.succ = k.succ.castSucc from rfl,Fin.lastCases_castSucc]
        exact ordered h x (Fin.castSucc_le_succ k)

theorem total (s : Fin n → ℝ) : ∑ i, weight s i = 1 := by
  simp only [weight,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (f:=fun i => Fin.lastCases (motive:=fun _ => ℝ) 0 s i)]
  simp

theorem convex (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    move b e x = ∑ i, e i * weight (fractions b x) i := by
  let s := fractions b x
  rw [show (∑ i, e i * weight s i) =
      (∑ i, e i * Fin.cases (motive:=fun _ => ℝ) 1 s i) - (∑ i, e i * Fin.lastCases (motive:=fun _ => ℝ) 0 s i) by
        simp only [weight,mul_sub,Finset.sum_sub_distrib]]
  rw [Fin.sum_univ_succ (f:=fun i => e i * Fin.cases (motive:=fun _ => ℝ) 1 s i),
    Fin.sum_univ_castSucc (f:=fun i => e i * Fin.lastCases (motive:=fun _ => ℝ) 0 s i)]
  simp only [Fin.cases_zero,Fin.cases_succ,Fin.lastCases_last,Fin.lastCases_castSucc,
    mul_one,mul_zero,add_zero,move,sub_mul,Finset.sum_sub_distrib,s,fractions]
  ring

theorem shifted (h : Spaced b) (he : ∀ i, |e i| ≤ 0.431) (x : ℝ) :
    |realY b e x - x| ≤ 0.431 := by
  rw [realY,add_sub_cancel_left,convex]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum
    (g:=fun i => 0.431 * weight (fractions b x) i) ?_) ?_)
  · intro i _
    rw [abs_mul,abs_of_nonneg (nonnegative h x i)]
    exact mul_le_mul_of_nonneg_right (he i) (nonnegative h x i)
  rw [←Finset.mul_sum,total,mul_one]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractTransform
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {z w : ℂ}

def delta (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (z : ℂ) :=
  (e 0:ℂ) + ∑ i, ((e i.succ-e i.castSucc:ℝ):ℂ)*sigma (z-b i)
def Y (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (z : ℂ) := z + delta b e z
def change (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (z : ℂ) :=
  ∑ i, ((e i.succ-e i.castSucc:ℝ):ℂ)*slope (z-b i)
def jac (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (z : ℂ) := 1 + change b e z
def band := {z : ℂ | |z.im| ≤ 0.070}

structure Admissible (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) : Prop where
  spaced : Spaced b
  small : ∀ i, |e i| ≤ 0.431
  jump : ∀ i : Fin n, |e i.succ-e i.castSucc| ≤ 0.341

theorem band_convex : Convex ℝ band := by
  intro x hx y hy a b ha hb hab
  change |(a • x + b • y).im| ≤ 0.070
  simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (show |x.im| ≤ 0.070 from hx) ha)
    (mul_le_mul_of_nonneg_left (show |y.im| ≤ 0.070 from hy) hb)).trans_eq
    (by rw [←add_mul,hab,one_mul])

theorem real_delta (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    delta b e x = (move b e x:ℂ) := by
  unfold delta move
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Complex.ofReal_sub x,agrees]

theorem real_Y (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    Y b e x = (realY b e x:ℂ) := by
  rw [Y,real_delta,realY,Complex.ofReal_add]

theorem delta_deriv (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hz : z ∈ band) :
    HasDerivAt (delta b e) (change b e z) z := by
  have hs (i : Fin n) : HasDerivAt (fun v : ℂ =>
      ((e i.succ-e i.castSucc:ℝ):ℂ)*sigma (v-b i))
      (((e i.succ-e i.castSucc:ℝ):ℂ)*slope (z-b i)) z := by
    have h₀ : |(z-b i).im| ≤ 0.070 := by simpa using (show |z.im| ≤ 0.070 from hz)
    simpa only [mul_one,Function.comp_def] using
      (((slope_deriv h₀).comp z ((hasDerivAt_id' z).sub_const (b i:ℂ))).const_mul
        ((e i.succ-e i.castSucc:ℝ):ℂ))
  exact (HasDerivAt.fun_sum (u:=Finset.univ)
    (A:= fun i => fun v => ((e i.succ-e i.castSucc:ℝ):ℂ)*sigma (v-b i))
      (fun i _ => hs i)).const_add _

theorem derivative (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hz : z ∈ band) :
    HasDerivAt (Y b e) (jac b e z) z :=
  (hasDerivAt_id' z).add (delta_deriv b e hz)

variable [NeZero n]

theorem Admissible.size (h : Admissible b e) (hz : z ∈ band) :
    ‖change b e z‖ < 0.18 :=
  Logistic.small h.spaced hz (v:=fun i => ((e i.succ-e i.castSucc:ℝ):ℂ))
    (fun i => by simpa only [Complex.norm_real,Real.norm_eq_abs] using h.jump i)

theorem Admissible.jacobian (h : Admissible b e) (hz : z ∈ band) :
    ‖jac b e z - 1‖ < 0.18 ∧ 0.82 < (jac b e z).re ∧ ‖jac b e z‖ < 1.18 := by
  have hu := h.size hz
  rw [jac,add_sub_cancel_left,Complex.add_re,Complex.one_re]
  refine ⟨hu,?_,(norm_add_le _ _).trans_lt ?_⟩
  · linarith only [neg_le_abs (change b e z).re,Complex.abs_re_le_norm (change b e z),hu]
  rw [norm_one]; linarith only [hu]

theorem Admissible.lip (h : Admissible b e) (hz : z ∈ band) (hw : w ∈ band) :
    ‖delta b e z-delta b e w‖ ≤ 0.18*‖z-w‖ :=
  band_convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f':=change b e)
    (fun _ ht => (delta_deriv b e ht).hasDerivWithinAt) (fun _ ht => (h.size ht).le) hw hz

theorem Admissible.imaginary (h : Admissible b e) (hz : z ∈ band) :
    |(Y b e z).im| < 0.083 := by
  have hw : (z.re:ℂ) ∈ band := by norm_num [band]
  have hu := h.lip hz hw
  have he : z-(z.re:ℂ) = z.im*Complex.I := by
    linear_combination -(Complex.re_add_im z)
  rw [real_delta,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at hu
  have hm := (Complex.abs_im_le_norm _).trans hu
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hm
  rw [Y,Complex.add_im]
  exact (abs_add_le _ _).trans_lt (by linarith only [hm,show |z.im| ≤ 0.070 from hz])

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractSubstitute
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {c x y : ℝ}

def line (c x : ℝ) : ℂ := x+(c:ℂ)*Complex.I
def traceY (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (c x : ℝ) := (Y b e (line c x)).re
def speed (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (c x : ℝ) := (jac b e (line c x)).re

theorem inside (hc : |c| ≤ 0.070) (x : ℝ) : line c x ∈ band := by
  simpa [line,band] using hc

theorem zero (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    traceY b e 0 x = realY b e x := by simp [traceY,line,real_Y]

theorem horizontal (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hc : |c| ≤ 0.070) (x : ℝ) :
    HasDerivAt (traceY b e c) (speed b e c x) x := by
  have hh := (derivative b e (inside hc x)).comp (x:ℂ)
    ((hasDerivAt_id' (x:ℂ)).add_const ((c:ℂ)*Complex.I))
  rw [mul_one] at hh
  exact hh.real_of_complex

variable [NeZero n]

theorem Admissible.progress (h : Admissible b e) (hc : |c| ≤ 0.070) (x : ℝ) :
    0.82 < speed b e c x ∧ speed b e c x < 1.18 :=
  ⟨(h.jacobian (inside hc x)).2.1, (le_abs_self _).trans_lt
    ((Complex.abs_re_le_norm _).trans_lt (h.jacobian (inside hc x)).2.2)⟩

theorem Admissible.shift (h : Admissible b e) (hc : |c| ≤ 0.070) (x : ℝ) :
    |traceY b e c x - x| ≤ 0.444 := by
  have hu := h.lip (inside hc x) (inside (show |(0:ℝ)| ≤ 0.070 by norm_num) x)
  have hh := (Complex.abs_re_le_norm _).trans hu
  have hv : |move b e x| ≤ 0.431 := by
    simpa [realY] using shifted h.spaced h.small x
  rw [show line 0 x = (x:ℂ) by simp [line],real_delta,Complex.sub_re,Complex.ofReal_re,
    show line c x - (x:ℂ) = (c:ℂ)*Complex.I by simp [line],
    norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one] at hh
  rw [traceY,Y,Complex.add_re,show (line c x).re = x by simp [line],add_sub_cancel_left]
  linarith only [hh,hv,hc,abs_sub_abs_le_abs_sub (delta b e (line c x)).re (move b e x)]

theorem Admissible.difference (h : Admissible b e) (hc : |c| ≤ 0.070) (hxy : x ≤ y) :
    0.82*(y-x) ≤ traceY b e c y - traceY b e c x ∧
    traceY b e c y - traceY b e c x ≤ 1.18*(y-x) := by
  have hu := h.lip (inside hc y) (inside hc x)
  have hh := (Complex.abs_re_le_norm _).trans hu
  rw [Complex.sub_re,show line c y - line c x = ((y-x:ℝ):ℂ) by
    rw [line,line,add_sub_add_right_eq_sub,Complex.ofReal_sub],Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy),abs_le] at hh
  simp only [traceY,Y,Complex.add_re,show ∀ t, (line c t).re = t from fun t => by simp [line]]
  constructor <;> linarith only [hh.1,hh.2]

theorem Admissible.bijective (h : Admissible b e) (hc : |c| ≤ 0.070) :
    Function.Bijective (traceY b e c) := by
  have hm : StrictMono (traceY b e c) := fun _ _ hxy =>
    sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr hxy)).trans_le (h.difference hc hxy.le).1)
  have hs : Continuous (traceY b e c) :=
    continuous_iff_continuousAt.mpr fun x => (horizontal b e hc x).continuousAt
  refine ⟨hm.injective,?_⟩
  intro y
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show y-1 ≤ y+1 by linarith) hs.continuousOn
    (show y ∈ Icc (traceY b e c (y-1)) (traceY b e c (y+1)) from
      ⟨by linarith only [(abs_le.mp (h.shift hc (y-1))).2],
       by linarith only [(abs_le.mp (h.shift hc (y+1))).1]⟩)
  exact ⟨x,hx⟩

theorem Admissible.substitution (h : Admissible b e) (hc : |c| ≤ 0.070) (F : ℝ → ℝ) :
    (∫ y, F y) = ∫ x, speed b e c x * F (traceY b e c x) := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (traceY b e c) (speed b e c x) univ x :=
    fun x _ => (horizontal b e hc x).hasDerivWithinAt
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    (h.bijective hc).injective.injOn F
  have hs (x : ℝ) : |speed b e c x| = speed b e c x :=
    abs_of_pos (lt_trans (by norm_num) (h.progress hc x).1)
  simpa only [image_univ,(h.bijective hc).surjective.range_eq,hs,smul_eq_mul,setIntegral_univ]
    using he

theorem Admissible.real_substitution (h : Admissible b e) (F : ℝ → ℝ) :
    (∫ y, F y) = ∫ x : ℝ, (jac b e x).re * F (realY b e x) := by
  simpa [zero,speed,line] using h.substitution (show |(0:ℝ)| ≤ 0.070 by norm_num) F

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractEdge
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 10500000
set_option Elab.async false
variable {x d : ℝ}

def edge (x : ℝ) := (1+|x|)*Real.exp (0.001*x^2)*gauss x
def comparable (x : ℝ) := (1.003/40000)*polyMajor 0 (0.9988*x)

theorem edge_positive (x : ℝ) : 0 < edge x := by
  exact mul_pos (by positivity) (bell_positive _)

theorem edge_bound (x : ℝ) : edge x ≤ comparable x := by
  have he : Real.exp (0.001*x^2)*gauss x ≤ gauss (0.9988*x) := by
    rw [gauss,gauss,mul_left_comm,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [sq_nonneg x])) norm_pos.le
  rw [edge,comparable,poly_eq,sub_zero,mul_assoc,←mul_assoc (1.003/40000)]
  refine mul_le_mul ?_ he (by exact mul_nonneg (Real.exp_pos _).le (bell_positive _).le)
    (by positivity)
  have h := sq_nonneg (|x|-1)
  rw [sub_sq,sq_abs] at h
  linarith only [h,sq_nonneg x]

theorem integral : Integrable edge ∧ (∫ x, edge x) ≤ 2.01 := by
  have h : (∫ x, comparable x) = (1.003/40000)*(|((0.9988:ℝ)⁻¹)| * 80000) := by
    unfold comparable
    rw [integral_const_mul,Measure.integral_comp_mul_left (polyMajor 0) (0.9988:ℝ),
      (major_integral 0).2,smul_eq_mul]
  have hn : Integrable comparable := by
    by_contra he
    rw [integral_undef he] at h
    norm_num at h
  have he : Continuous edge := by unfold edge gauss;fun_prop
  have hh : Integrable edge := hn.mono' he.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (edge_positive _)]
    exact edge_bound x)
  exact ⟨hh,(integral_mono hh hn (fun x => edge_bound x)).trans (by rw [h,abs_of_pos (by positivity)];norm_num)⟩

theorem major (hd : |x-d| ≤ 46) :
    edge d ≤ (10*Real.exp 1600)*Real.exp (-(x^2/4)) := by
  have he : 1+|d| ≤ 10*Real.exp (0.1*d^2) := by
    have hh := sq_nonneg (|d|-1)
    rw [sub_sq,sq_abs] at hh
    linarith only [Real.add_one_le_exp (0.1*d^2),hh,sq_nonneg d]
  have hu : gauss d ≤ Real.exp (-(d^2/2)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [normal_hull.2])
  have hx := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hx
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    hu (bell_positive _).le (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [hx,sq_nonneg (d-2*(x-d)),sq_nonneg d])) (by norm_num)

theorem edge_tail (hd : 11.1 + (|x|-57) ≤ |d|) (hx : 57 ≤ |x|) :
    edge d ≤ (13/(2.718:ℝ)^61)*Real.exp (-(11*(|x|-57))) := by
  have he : 1+|d| ≤ 13*Real.exp ((|d|-11.1)/13) := by
    linarith only [Real.add_one_le_exp ((|d|-11.1)/13),hd,hx]
  have hu : gauss d ≤ Real.exp (-(d^2/2)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [normal_hull.2])
  have hs := sq_nonneg (|d|-11.1)
  rw [sub_sq,sq_abs] at hs
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    hu (bell_positive _).le (by positivity)).trans ?_
  have ha : Real.exp (-61) ≤ ((2.718:ℝ)^61)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa using exp_lower_nat 61)
  rw [mul_assoc,mul_assoc,div_eq_mul_inv (13:ℝ),mul_assoc,←Real.exp_add,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)) (by norm_num)
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [hs,hx,hd]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractStrip
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {C x u t : ℝ} {F : ℂ → ℂ}

structure Tested (b : Fin n → ℝ) (e : Fin (n+1) → ℝ)
    (F : ℂ → ℂ) (C u : ℝ) : Prop where
  map : Admissible b e
  positive : 0 < C
  test : |u| ≤ 45.4
  analytic : ∀ z ∈ band, AnalyticAt ℂ F z
  bound : ∀ z ∈ band, ‖F z‖ ≤ 1.18*270*C*edge ((Y b e z).re-u)

theorem edge_ne : (∫ x, edge x) ≠ 0 := by
  intro hz
  have h := (integral_eq_zero_iff_of_nonneg (fun x => (edge_positive x).le) integral.1).mp hz
  obtain ⟨x,hx⟩ := h.exists
  exact (edge_positive x).ne' hx

variable [NeZero n]

theorem Admissible.edge_line (h : Admissible b e) (ht : |t| ≤ 0.070) (u : ℝ) :
    Integrable (fun x => speed b e t x * edge (traceY b e t x-u)) ∧
    (∫ x, speed b e t x * edge (traceY b e t x-u)) ≤ 2.01 := by
  have he := h.substitution ht (fun y => edge (y-u))
  rw [integral_sub_right_eq_self] at he
  refine ⟨?_,he.symm.trans_le integral.2⟩
  by_contra hn
  exact edge_ne (he.trans (integral_undef hn))

theorem Tested.plane (h : Tested b e F C u) (ht : |t| ≤ 0.070) :
    Integrable (fun x => F (line t x)) ∧ (∫ x, ‖F (line t x)‖) ≤ 1000*C := by
  have hc : Continuous (fun x => F (line t x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (f:=line t) (g:=F) (h.analytic _ (inside ht x)).continuousAt
      (by unfold line;fun_prop)
  obtain ⟨hi,hu⟩ := h.map.edge_line ht u
  have hh : 0 < C := h.positive
  have hd : ∀ᵐ x ∂volume, ‖F (line t x)‖ ≤
      400*C*(speed b e t x*edge (traceY b e t x-u)) := by
    refine ae_of_all _ fun x => (h.bound _ (inside ht x)).trans ?_
    rw [←mul_assoc (400*C)]
    apply mul_le_mul_of_nonneg_right _ (edge_positive _).le
    linarith only [mul_lt_mul_of_pos_left (h.map.progress ht x).1 hh,hh]
  have he := hi.const_mul (400*C)
  have hg := he.mono' hc.aestronglyMeasurable hd
  refine ⟨hg,(integral_mono_ae hg.norm he hd).trans ?_⟩
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hu hh.le,hh]

theorem Tested.decay (h : Tested b e F C u) (ht : |t| ≤ 0.070) (x : ℝ) :
    ‖F (line t x)‖ ≤ (1.18*270*C*(10*Real.exp 1600))*Real.exp (-(x^2/4)) := by
  have hh : 0 < C := h.positive
  have hd : |x-(traceY b e t x-u)| ≤ 46 := by
    rw [show x-(traceY b e t x-u) = u-(traceY b e t x-x) by ring]
    exact (abs_sub _ _).trans ((add_le_add h.test (h.map.shift ht x)).trans (by norm_num))
  exact (h.bound _ (inside ht x)).trans ((mul_le_mul_of_nonneg_left (major hd)
    (by positivity : 0 ≤ 1.18*270*C)).trans_eq (by ring))

theorem Tested.band_estimate (h : Tested b e F C u) :
    Band F (1/0.070) (1000*C) (1.18*270*C*(10*Real.exp 1600)) where
  large := by norm_num
  pos := mul_pos (by norm_num) h.positive
  decay := by have := h.positive;positivity
  analytic := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact h.analytic _ (inside ht x)
  tail := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact h.decay ht x
  bound := by
    intro t ht
    rw [one_div_one_div] at ht
    exact h.plane ht

omit [NeZero n] in
theorem Tested.tail (h : Tested b e F C u) (hC : C ≤ 1e14) (hx : 57 ≤ |x|) :
    ‖F x‖ ≤ 1e-8*Real.exp (-(11*(|x|-57))) := by
  have hs : |x-(realY b e x-u)| ≤ 45.831 := by
    rw [show x-(realY b e x-u) = u-(realY b e x-x) by ring]
    exact (abs_sub _ _).trans ((add_le_add h.test (shifted h.map.spaced h.map.small x)).trans
      (by norm_num))
  have hd : 11.1+(|x|-57) ≤ |realY b e x-u| := by
    linarith only [hs,abs_sub_abs_le_abs_sub x (realY b e x-u)]
  have hu := h.bound (x:ℂ) (by norm_num [band])
  rw [real_Y,Complex.ofReal_re] at hu
  refine hu.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num))
    (edge_tail hd hx) (edge_positive _).le (by norm_num)).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractMesh
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {H : ℕ} {k : ℤ}

def place (H : ℕ) (k : ℤ) := (k:ℝ)/H
def mesh (H : ℕ) := Finset.Icc (-(57*H):ℤ) (57*H)
def geo (b k : ℤ) := (0.93:ℝ)^(k+b).natAbs
def lattice (H : ℕ) (k : ℤ) := geo (-(57*H)) k + geo (57*H) k

theorem sum_geo (b : ℤ) : HasSum (geo b) (193/7) := by
  have hh := geometric_pair 1 0.93 (by norm_num) (by norm_num)
  have h := (Equiv.addRight b).hasSum_iff.mpr hh
  norm_num [Function.comp_def,Equiv.coe_addRight] at h
  unfold geo
  norm_num
  exact h

theorem sum_lattice (H : ℕ) : HasSum (lattice H) (386/7) := by
  simpa only [show (193:ℝ)/7+193/7=386/7 by norm_num] using!
    (sum_geo (-(57*H))).add (sum_geo (57*H))

theorem outside (hH : 0 < (H:ℝ)) (hk : k ∉ mesh H) : 57 < |place H k| := by
  by_contra! he
  apply hk
  rw [mesh,Finset.mem_Icc]
  rw [place,abs_le,le_div_iff₀ hH,div_le_iff₀ hH,neg_mul] at he
  exact_mod_cast he

theorem factor (hH : 0 < (H:ℝ)) (h₁ : (H:ℝ) ≤ 140) :
    Real.exp (-(11/(H:ℝ))) ≤ 0.93 := by
  have hu : 11/140 ≤ 11/(H:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hH h₁
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (11/(H:ℝ)),hu]

theorem lattice_tail (hH : 0 < (H:ℝ)) (h₁ : (H:ℝ) ≤ 140) (hk : k ∉ mesh H) :
    Real.exp (-(11*(|place H k|-57))) ≤ lattice H k := by
  have hh (n : ℤ) (hn : 57 ≤ place H n) :
      Real.exp (-(11*(place H n-57))) ≤ geo (-(57*H)) n := by
    rw [place,le_div_iff₀ hH] at hn
    have hv : (0:ℝ) ≤ n+(-(57*H):ℤ) := by push_cast;linarith only [hn]
    have he : -(11*(place H n-57)) = ((n+(-(57*H):ℤ)).natAbs:ℝ)*(-(11/(H:ℝ))) := by
      rw [place,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,abs_of_nonneg hv]
      push_cast
      field_simp
      ring_nf
    rw [he,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (factor hH h₁) _
  have h₂ := (outside hH hk).le
  unfold lattice
  rcases le_total 0 (place H k) with hs|hs
  · rw [abs_of_nonneg hs] at h₂ ⊢
    exact (hh _ h₂).trans (le_add_of_nonneg_right (by unfold geo;positivity))
  rw [abs_of_nonpos hs,←show place H (-k) = -place H k by simp [place,neg_div]] at h₂ ⊢
  have h₃ := hh _ h₂
  rw [geo,show -k+ -(57*H:ℤ) = -(k+57*H) by ring,Int.natAbs_neg] at h₃
  exact h₃.trans (le_add_of_nonneg_left (by unfold geo;positivity))

theorem infinite125 : 2*3e15/(Real.exp (2*Real.pi*125*0.070)-1) < 1e-8 := by
  have he : (2.718:ℝ)^54*(0.235+1)^4 ≤ Real.exp (2*Real.pi*125*0.070) := by
    refine le_trans (mul_le_mul (exp_lower_nat 54)
      (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 0.235) 4)
      (by norm_num) (by positivity)) ?_
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
    norm_num
    linarith only [Real.pi_gt_d2]
  norm_num at he
  rw [div_lt_iff₀ (by linarith only [he] : (0:ℝ) < Real.exp (2*Real.pi*125*0.070)-1)]
  linarith only [he]

theorem infinite140 : 2*3e17/(Real.exp (2*Real.pi*140*0.070)-1) < 1e-8 := by
  have he := (exp_lower_nat 61).trans (Real.exp_le_exp.mpr
    (show (61:ℕ) ≤ 2*Real.pi*140*0.070 by norm_num;linarith only [Real.pi_gt_d2]))
  norm_num at he
  rw [div_lt_iff₀ (by linarith only [he] : (0:ℝ) < Real.exp (2*Real.pi*140*0.070)-1)]
  linarith only [he]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractFinite
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {n H : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {A B C D u : ℝ} {F : ℂ → ℂ}

def term (F : ℂ → ℂ) (H : ℕ) (k : ℤ) := ((H:ℝ):ℂ)⁻¹ * F (place H k)
def observation (f : ℝ → ℝ) (H : ℕ) := (∑ k ∈ mesh H, f (place H k))/H

theorem grid_sum (h : Band F A B D) (hH : 0 < (H:ℝ)) :
    HasSum (term F H) (periodicSum F H 0) := by
  have hs := (grid_series h hH 0).hasSum
  unfold periodicSum
  simpa only [zero_add,V13.Discrete.scale,term,place] using! hs

theorem finite (H : ℕ) (f : ℤ → ℂ) :
    HasSum (fun k => if k ∈ mesh H then f k else 0) (∑ k ∈ mesh H, f k) := by
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s:=mesh H)
    (f:=fun k => if k ∈ mesh H then f k else (0:ℂ)) (fun _ hk => if_neg hk)
  rwa [Finset.sum_congr (s₂:=mesh H) (g:=f) rfl (fun k hk => if_pos hk)] at h

theorem finite_real (H : ℕ) (f : ℝ → ℝ) (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    ∑ k ∈ mesh H, term F H k = (observation f H:ℂ) := by
  rw [observation,Complex.ofReal_div,Complex.ofReal_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [term,hf,div_eq_mul_inv,mul_comm]

variable [NeZero n]

theorem Tested.omitted (h : Tested b e F C u) (hC : C ≤ 1e14)
    (h₁ : 125 ≤ (H:ℝ)) (h₂ : (H:ℝ) ≤ 140) :
    ‖periodicSum F H 0-(∑ k ∈ mesh H, term F H k)‖ < 1e-8 := by
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by norm_num) h₁
  have hh := (grid_sum h.band_estimate hH).sub (finite H (term F H))
  have he := (sum_lattice H).mul_left (1e-8/(H:ℝ))
  refine lt_of_le_of_lt (hh.norm_le_of_bounded he ?_) ?_
  · intro k
    by_cases hk : k ∈ mesh H
    · rw [if_pos hk,sub_self,norm_zero]
      unfold lattice geo
      positivity
    rw [if_neg hk,sub_zero,term,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hH]
    have ht := (h.tail hC (outside hH hk).le).trans
      (mul_le_mul_of_nonneg_left (lattice_tail hH h₂ hk) (by norm_num))
    exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hH.le)).trans_eq (by ring)
  rw [div_mul_eq_mul_div,div_lt_iff₀ hH]
  linarith only [h₁]

theorem Tested.unbounded (h : Tested b e F C u) (hH : 0 < H)
    (hs : 2*(1000*C)/(Real.exp (2*Real.pi*H*0.070)-1) < 1e-8) :
    ‖periodicSum F H 0 - ∫ y : ℝ, F y‖ < 1e-8 :=
  (trapezoid h.band_estimate (show 0 < (H:ℝ) by exact_mod_cast hH)
    (by norm_num : (0:ℝ)<0.070) (by norm_num)).trans_lt hs

theorem Tested.truncated (h : Tested b e F C u) (hC : C ≤ 1e14)
    (h₁ : 125 ≤ (H:ℝ)) (h₂ : (H:ℝ) ≤ 140)
    (hs : 2*(1000*C)/(Real.exp (2*Real.pi*H*0.070)-1) < 1e-8)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation f H - ∫ y, f y| < 2e-8 := by
  have hH : 0 < H := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ) < 125) h₁)
  have he := h.unbounded hH hs
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd := h.omitted hC h₁ h₂
  rw [norm_sub_rev,finite_real _ _ hf] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F H 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

theorem twelve (h : Tested b e F 3e12 u) {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation f 125 - ∫ y, f y| < 2e-8 := by
  refine h.truncated (by norm_num) (by norm_num) (by norm_num) ?_ hf
  convert infinite125 using 1; norm_num

theorem thirteen (h : Tested b e F 1e14 u) {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation f 140 - ∫ y, f y| < 2e-8 := by
  refine h.truncated (by norm_num) (by norm_num) (by norm_num) ?_ hf
  have hs : 0 < Real.exp (2*Real.pi*140*0.070)-1 := by
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [Nat.cast_ofNat]
  exact (div_le_div_of_nonneg_right (by norm_num) hs.le).trans_lt infinite140

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractObserve
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {C u : ℝ} {F : ℂ → ℂ} {z : ℂ}

def pull (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  jac b e z * F (Y b e z)
def sample (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (jac b e x).re * f (realY b e x)

theorem analytic_Y (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hz : z ∈ band) :
    AnalyticAt ℂ (Y b e) z := by
  unfold Y delta
  refine analyticAt_id.add (analyticAt_const.add ?_)
  apply Finset.analyticAt_fun_sum
  intro i _
  refine analyticAt_const.mul ?_
  unfold sigma
  have he : |(z-b i).im| ≤ 0.070 := by simpa using (show |z.im| ≤ 0.070 from hz)
  refine AnalyticAt.div ?_ ?_ (nonzero he)
  · apply Differentiable.analyticAt;fun_prop
  apply Differentiable.analyticAt
  unfold den
  fun_prop

theorem analytic_jac (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hz : z ∈ band) :
    AnalyticAt ℂ (jac b e) z := by
  unfold jac change
  refine analyticAt_const.add ?_
  apply Finset.analyticAt_fun_sum
  intro i _
  refine analyticAt_const.mul ?_
  unfold slope
  have he : |(z-b i).im| ≤ 0.070 := by simpa using (show |z.im| ≤ 0.070 from hz)
  refine AnalyticAt.div analyticAt_const ?_ (pow_ne_zero 2 (nonzero he))
  apply Differentiable.analyticAt
  unfold den
  fun_prop

theorem real_jac (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    ((jac b e x).re:ℂ) = jac b e x := by
  let s := fun t => (2:ℝ)/(Real.exp t + Real.exp (-t))^2
  have hs (t : ℝ) : slope t = (s t:ℂ) := by
    simp only [s,slope,den,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,
      Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_ofNat]
  have he : jac b e x = ((1 + ∑ i, (e i.succ-e i.castSucc)*s (x-b i):ℝ):ℂ) := by
    simp only [jac,change,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sum,
      Complex.ofReal_mul,←Complex.ofReal_sub x,hs]
  rw [he,Complex.ofReal_re]

theorem pull_real (b : Fin n → ℝ) (e : Fin (n+1) → ℝ)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, F x = (f x:ℂ)) (x : ℝ) :
    pull b e F x = (sample b e f x:ℂ) := by
  rw [pull,sample,real_Y,hf,Complex.ofReal_mul,real_jac]

structure Strip (F : ℂ → ℂ) (C u : ℝ) : Prop where
  positive : 0 < C
  test : |u| ≤ 45.4
  analytic : ∀ z : ℂ, |z.im| < 0.083 → AnalyticAt ℂ F z
  bound : ∀ z : ℂ, |z.im| < 0.083 →
    ‖F z‖ ≤ 256*(1+|z.re-u|)*Real.exp 0.004*gauss (z.re-u)*(C*Real.exp (0.004*|z.re-u|))

theorem Strip.major (h : Strip F C u) (hz : |z.im| < 0.083) :
    ‖F z‖ ≤ 270*C*edge (z.re-u) := by
  have hc : 0 < C := h.positive
  let d := z.re-u
  have he : Real.exp 0.004*Real.exp (0.004*|d|) ≤ 1.01*Real.exp (0.001*d^2) := by
    have hh := sq_nonneg (|d|-2)
    rw [sub_sq,sq_abs] at hh
    rw [←Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr (show 0.004+0.004*|d| ≤ 0.008+0.001*d^2 by
      linear_combination 0.001*hh)) ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right ((Real.exp_bound_div_one_sub_of_interval (by norm_num)
      (by norm_num)).trans (by norm_num)) (Real.exp_pos _).le
  refine (h.bound z hz).trans ?_
  have hv := mul_le_mul_of_nonneg_left he
    (mul_nonneg (show 0 ≤ 256*C*(1+|d|) by positivity) (bell_positive d).le)
  unfold edge
  unfold d at *
  linarith only [hv,show 0 ≤ C*(1+|z.re-u|)*Real.exp (0.001*(z.re-u)^2)*gauss (z.re-u)
    from mul_nonneg (by positivity) (bell_positive _).le]

variable [NeZero n]

theorem Strip.apply (h : Strip F C u) (g : Admissible b e) :
    Tested b e (pull b e F) C u := by
  refine ⟨g,h.positive,h.test,?_,?_⟩
  · intro z hz
    exact (analytic_jac b e hz).mul ((h.analytic _ (g.imaginary hz)).comp (analytic_Y b e hz))
  intro z hz
  rw [pull,norm_mul]
  exact (mul_le_mul (g.jacobian hz).2.2.le (h.major (g.imaginary hz)) (norm_nonneg _)
    (by norm_num)).trans_eq (by ring)

theorem Strip.fast (h : Strip F 3e12 u) (g : Admissible b e)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation (sample b e f) 125 - ∫ y, f y| < 2e-8 := by
  rw [g.real_substitution]
  exact twelve (h.apply g) (pull_real b e hf)

theorem Strip.fine (h : Strip F 1e14 u) (g : Admissible b e)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation (sample b e f) 140 - ∫ y, f y| < 2e-8 := by
  rw [g.real_substitution]
  exact thirteen (h.apply g) (pull_real b e hf)

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end
end

/- Source module: CP69Nodes -/
@[expose] public section

-- V14NewGramAbstractCap
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse Zone
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {z h : ℂ} {u x y l C : ℝ}

theorem precise :
    (∀ i, 17*MovingPanels.D ≤ 1000000000 * Common.rawScale i) ∧
    (∀ k i, 17*MovingPanels.D ≤ 1000000000 * wideInt k i) ∧
    (∀ k i, 8*MovingPanels.D ≤ 1000000 * arcInt k i) := by decide +kernel

theorem sharp12 (k : Fin 32) (i : Fin 8) : 8e-6 ≤ arcLambda k i := by
  have ht : 8*(MovingPanels.D:ℝ) ≤ 1000000*(arcInt k i:ℝ) := by exact_mod_cast precise.2.2 k i
  rw [arcLambda,le_div_iff₀ MovingPanels.D_positive]
  linarith only [ht]

theorem sharpWide (k : Fin 4) (i : Fin 11) : 1.7e-8 ≤ wideLambda k i := by
  have ht : 17*(MovingPanels.D:ℝ) ≤ 1000000000*(wideInt k i:ℝ) := by exact_mod_cast precise.2.1 k i
  rw [wideLambda,le_div_iff₀ MovingPanels.D_positive]
  linarith only [ht]

theorem sharpLocal (i : Fin 11) : 1.7e-8 ≤ Common.lam i := by
  have ht : 17*(MovingPanels.D:ℝ) ≤ 1000000000*(Common.rawScale i:ℝ) := by exact_mod_cast precise.1 i
  rw [Common.lam,le_div_iff₀ MovingPanels.D_positive]
  linarith only [ht]

theorem differences (hh : ‖h‖ ≤ 198) (hz : |z.im| ≤ 0.083) (hu : |u| ≤ 45.4) :
    ‖(u:ℂ)-h‖ ≤ 244 ∧ ‖z-u‖ ≤ |z.re-u|+0.083 ∧ ‖z-u‖ ≤ |z.re|+46 := by
  have hd : ‖z-u‖ ≤ |z.re-u|+0.083 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    linarith only [hz]
  refine ⟨(norm_sub_le _ _).trans ?_,hd,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,hh]
  linarith only [hd,abs_sub z.re u,hu]

theorem multiplier (hh : ‖h‖ ≤ 198) (hz : |z.im| ≤ 0.083) (hu : |u| ≤ 45.4) :
    ‖1+((u:ℂ)-h)*(z-u)‖ ≤ 1+256*(|z.re|+46) := by
  obtain ⟨he,_,hd⟩ := differences hh hz hu
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_mul (he.trans (by norm_num)) hd (norm_nonneg _) (by norm_num))

theorem factors (hh : ‖h‖ ≤ 198) (hz : |z.im| ≤ 0.083) (hu : |u| ≤ 45.4)
    (q : Bool) : ‖testFactor q h z u‖ ≤ 256*(1+|z.re-u|) := by
  obtain ⟨he,hd,_⟩ := differences hh hz hu
  cases q
  · exact he.trans (by linarith only [abs_nonneg (z.re-u)])
  rw [testFactor,if_pos rfl]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  linarith only [mul_le_mul he hd (norm_nonneg _) (by norm_num),abs_nonneg (z.re-u)]

theorem offset (hu : |u| ≤ 45.4) (y : ℝ) :
    damp y ≤ 1.24*(Real.exp (0.004*|y-u|)-0.002*|y-u|) := by
  have hg : Real.exp 0.192 ≤ 1.24 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hd : 0.002*(|y|+50) ≤ 0.192+0.002*|y-u| := by
    linarith only [hu,abs_sub_abs_le_abs_sub y u]
  refine (Real.exp_le_exp.mpr hd).trans ?_
  rw [Real.exp_add]
  have hp : 0 ≤ 0.002*|y-u| := by positivity
  refine mul_le_mul hg ?_ (Real.exp_pos _).le (by norm_num)
  rw [show 0.004*|y-u| = 0.002*|y-u|+0.002*|y-u| by ring,Real.exp_add]
  nlinarith only [hp,Real.add_one_le_exp (0.002*|y-u|)]

theorem column_cap (hu : |u| ≤ 45.4) (hC : 1.7e6 ≤ C*l) (y : ℝ) :
    2.2*(1+256*(|y|+46)) + 256000*damp y ≤
      0.23*(C*l)*Real.exp (0.004*|y-u|) := by
  have hs := mul_le_mul_of_nonneg_right hC (Real.exp_pos (0.004*|y-u|)).le
  linarith only [hs,offset hu y,hu,abs_sub_abs_le_abs_sub y u,abs_nonneg (y-u),
    Real.add_one_le_exp (0.004*|y-u|)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRelSize
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 13500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a x u l M : ℝ} {z : ℂ}
    {i : Fin (m+1)} {Q : Fin (m+1) → ℝ}

theorem Frame.bulk_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (i : Fin (m+1)) :
    ‖bulk p C a r z disc i‖ ≤
      (1+256*(|z.re|+46))*(inflate z * part p (C i) a r z.re disc) := by
  apply h.bound
  · have := (C i).hu
    unfold testFactor RealCell val
    simp only [if_true]
    fun_prop
  intro x hx
  exact multiplier (h.mean_bound hm hz disc).le hz (h.bounds.support i a h.time x hx a h.time).1.le

theorem Frame.side_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r z disc i x‖ ≤
      128000*damp z.re*(inflate z * evidence p C a r z.re disc) := by
  have h₀ : x ∈ Icc (left (C i) a) (right (C i) a) := by
    rcases hx with h₁|h₁
    · exact h₁.symm ▸ left_mem_Icc.mpr (h.ordered i).le
    exact h₁.symm ▸ right_mem_Icc.mpr (h.ordered i).le
  have hw := (differences (h.mean_bound hm hz disc).le hz
    (h.bounds.support i a h.time x h₀ a h.time).1.le).1
  have hu : ‖kernel p (C i) a r z x‖ ≤ inflate z * (500*damp z.re * evidence p C a r z.re disc) :=
    (kernel_norm p (C i) a r z x).trans_le (mul_le_mul_of_nonneg_left (h.sided hx z.re disc)
      (Real.exp_pos _).le)
  rw [side,norm_mul]
  exact (mul_le_mul (hw.trans (by norm_num : (244:ℝ) ≤ 256)) hu
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem Frame.both_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (k : Fin m) :
    ‖both p C a r z disc k‖ ≤ 256000*damp z.re*(inflate z * evidence p C a r z.re disc) :=
  (norm_sub_le _ _).trans ((add_le_add
    (h.side_size hm hz disc (i:=k.castSucc) (Or.inr rfl))
    (h.side_size hm hz disc (i:=k.succ) (Or.inl rfl))).trans_eq (by ring))

theorem Frame.body_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (hq : ∀ i, |Q i| ≤ 1.1) (i : Fin (m+1)) :
    ‖∑ j, ((Q j-Q i:ℝ):ℂ)*bulk p C a r z disc j‖ ≤
      2.2*(1+256*(|z.re|+46))*(inflate z * evidence p C a r z.re disc) := by
  rw [evidence,Finset.mul_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul ((abs_sub _ _).trans
    ((add_le_add (hq j) (hq i)).trans (by norm_num))) (h.bulk_size hm hz disc j)
    (norm_nonneg _) (by norm_num)

theorem Frame.relative_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1)
    (hl : 0 < l) (hM : 1.7e6 ≤ M*l) (i : Fin (m+1)) (hu : |u| ≤ 45.4) :
    ‖relative p C a r z disc k Q l i‖ ≤ M*Real.exp (0.004*|z.re-u|) := by
  have hp : 0 < M*l := lt_of_lt_of_le (by norm_num) hM
  have hn : 0 ≤ inflate z * evidence p C a r z.re disc :=
    mul_nonneg (Real.exp_pos _).le (h.real_nonneg z.re disc)
  rw [relative,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,
    div_le_iff₀ hl,div_le_iff₀ (h.den_positive hm hz disc)]
  refine (norm_add_le _ _).trans ((add_le_add (h.body_size hm hz disc hq i)
    (h.both_size hm hz disc k)).trans ?_)
  rw [←add_mul]
  refine (mul_le_mul_of_nonneg_right (column_cap hu hM z.re) hn).trans ?_
  have hh := mul_le_mul_of_nonneg_left (h.modulus hm hz disc).le
    (mul_pos hp (Real.exp_pos (0.004*|z.re-u|))).le
  linarith only [hh]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractColumn
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a u l M : ℝ} {z h : ℂ}
    {Q : Fin (m+1) → ℝ}

def product (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (disc : Bool)
    (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) (q : Bool) (u : ℝ) (z : ℂ) :=
  testFactor q (mean p C a r z disc) z u * complexPhi (z-u) * relative p C a r z disc k Q l i

def gradient (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (disc : Bool)
    (u : ℝ) (z : ℂ) :=
  endpointFactor (mean p C a r z disc) z u * complexPhi (z-u)

theorem density_bound (hz : |z.im| ≤ 0.083) (u : ℝ) :
    ‖complexPhi (z-u)‖ ≤ Real.exp 0.004*gauss (z.re-u) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at he
  rw [exact_envelope,Complex.sub_re,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,
    sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [he])) (bell_positive _).le

theorem Frame.strip (g : Frame p C r a) (hm : m ≤ 12) (disc : Bool) (k : Fin m)
    (hq : ∀ i, |Q i| ≤ 1.1) (hl : 0 < l) (hM : 1.7e6 ≤ M*l) (i : Fin (m+1))
    (q : Bool) (hu : |u| ≤ 45.4) :
    Motion.Logistic.Strip (product p C a r disc k Q l i q u) M u := by
  have hp : 0 < M := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hM) hl.le
  refine ⟨hp,hu,?_,?_⟩
  · intro z hz
    exact ((analytic_testFactor (g.analytic_mean hm hz.le disc) u q).mul
      (Phase.Ellipse.analytic_phi u)).mul (g.relative_analytic hm hz.le disc k Q hl i)
  intro z hz
  rw [product,norm_mul,norm_mul]
  have hf := factors (g.mean_bound hm hz.le disc).le hz.le hu q
  exact (mul_le_mul (mul_le_mul hf (density_bound hz.le u) (norm_nonneg _) (by positivity))
    (g.relative_size hm hz.le disc k hq hl hM i hu) (norm_nonneg _)
    (by have := bell_positive (z.re-u);positivity)).trans_eq (by ring)

theorem endpoint (hh : ‖h‖ ≤ 198) (hz : |z.im| ≤ 0.083) (hu : |u| ≤ 45.4) :
    ‖endpointFactor h z u‖ ≤ 256*(1+|z.re-u|)*1000 := by
  obtain ⟨he,hd,_⟩ := differences hh hz hu
  rw [endpointFactor,norm_mul]
  refine (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul he hd (norm_nonneg _) (by norm_num),abs_nonneg (z.re-u)]

theorem Frame.gradient_strip (g : Frame p C r a) (hm : m ≤ 12) (disc : Bool)
    (hM : 1000 ≤ M) (hu : |u| ≤ 45.4) :
    Motion.Logistic.Strip (gradient p C a r disc u) M u := by
  refine ⟨lt_of_lt_of_le (by norm_num) hM,hu,?_,?_⟩
  · intro z hz
    exact (analytic_endpointFactor (g.analytic_mean hm hz.le disc) u).mul
      (Phase.Ellipse.analytic_phi u)
  intro z hz
  rw [gradient,norm_mul]
  have hf := endpoint (g.mean_bound hm hz.le disc).le hz.le hu
  have hd := mul_le_mul hf (density_bound hz.le u) (norm_nonneg _) (by positivity)
  have hp := bell_positive (z.re-u)
  refine hd.trans ?_
  have he : 1000 ≤ M*Real.exp (0.004*|z.re-u|) :=
    hM.trans (le_mul_of_one_le_right (le_trans (by norm_num) hM)
      (Real.one_le_exp_iff.mpr (by positivity)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRepresentation
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a : ℝ}
    {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}

theorem Frame.relative_real (h : Frame p C r a) (hj : Joined C)
    (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ)
    (l : Fin n → ℝ) (j : Fin n) (i : Fin (m+1)) (y : ℝ) :
    relative p C a r y false (sel j) (fun k => A k j) (l j) i =
      (rel C (dens p) a (column sel A l j) i (y+r):ℂ) := by
  let w := column sel A l j
  let D := fun k => ∫ x in left (C k) a..right (C k) a,
    V13.Flow.D (postAt C (dens p) a (y+r)) (y+r) (val (C k) a x)*dens p x
  let E := fun k : Fin m => dens p (left (C k.succ) a) *
    jumpE C (y+r) (postAt C (dens p) a (y+r)) a k
  have h₁ : (∑ k, (w.1 k - w.1 i)*D k) = (∑ k, (A k j-A i j)*D k)/l j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (A k j/l j - A i j/l j)*D k = _
    rw [←sub_div,div_mul_eq_mul_div]
  have h₂ : (∑ k : Fin m, w.2 k*dens p (left (C k.succ) a)*
      jumpE C (y+r) (postAt C (dens p) a (y+r)) a k) = E (sel j)/l j := by
    rw [Finset.sum_eq_single_of_mem (sel j) (Finset.mem_univ _)]
    · simp only [w,column,E,if_pos rfl,if_true]
      ring
    intro k _ hk
    simp only [w,column,if_neg (Ne.symm hk),zero_mul]
  have hr : rel C (dens p) a w i (y+r) =
      ((∑ k, (A k j-A i j)*D k)+E (sel j))/V13.Flow.total C (dens p) (y+r) 0 a/l j := by
    rw [rel_eq,h₁,h₂,←add_div]
    ring
  rw [relative,hr,h.den_real,h.both_real hj]
  simp only [h.bulk_real,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,D,E]

def observationIntegrand (p : Parameters) (C : Fin (m+1) → Cell) (a : ℝ) (w : Direction m)
    (i : Fin (m+1)) (q : Bool) (u y : ℝ) :=
  (if q then V13.Flow.D (postAt C (dens p) a y) y u else
    V13.Flow.E (postAt C (dens p) a y) y u)*rel C (dens p) a w i y

def gradientIntegrand (p : Parameters) (C : Fin (m+1) → Cell) (a u y : ℝ) :=
  let e := u-postAt C (dens p) a y
  e*(1+e*(y-u)/2)*gauss (y-u)

theorem Frame.product_real (h : Frame p C r a) (hj : Joined C)
    (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (j : Fin n) (i : Fin (m+1)) (q : Bool) (u y : ℝ) :
    product p C a r false (sel j) (fun k => A k j) (l j) i q (u-r) y =
      (observationIntegrand p C a (column sel A l j) i q u (y+r):ℂ) := by
  rw [product,h.relative_real hj,h.mean_real,←Complex.ofReal_sub y,sub_sub_eq_add_sub,real_phi]
  cases q <;> simp only [testFactor,observationIntegrand,Bool.false_eq_true,if_false,if_true,
    V13.Flow.D,V13.Flow.E] <;> push_cast <;> ring

theorem Frame.gradient_real (h : Frame p C r a) (u y : ℝ) :
    gradient p C a r false (u-r) y = (gradientIntegrand p C a u (y+r):ℂ) := by
  rw [gradient,h.mean_real,←Complex.ofReal_sub y,sub_sub_eq_add_sub,real_phi,
    endpointFactor,gradientIntegrand]
  push_cast
  ring

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractActualRule
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n d : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ : ℝ}
    {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {b : Fin d → ℝ} {e : Fin (d+1) → ℝ}

def Accurate (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (r : ℝ) (H : ℕ) (f : ℝ → ℝ) :=
  |observation (sample b e (fun y => f (y+r))) H - ∫ y, f y| < 2e-8

def Tests (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    Accurate b e r H (gradientIntegrand p C a (val (C i) a x)) ∧
    ∀ (j : Fin n) (q : Bool), Accurate b e r H
      (observationIntegrand p C a (column sel A l j) i q (val (C i) a x))

variable [NeZero d]

theorem fast {F : ℂ → ℂ} {u : ℝ} {f : ℝ → ℝ} (g : Phase.Ellipse.Motion.Logistic.Admissible b e)
    (h : Strip F 3e12 u) (hf : ∀ y : ℝ, F y = (f (y+r):ℂ)) :
    Accurate b e r 125 f := by
  have he := h.fast g (f:=fun y => f (y+r)) hf
  rw [integral_add_right_eq_self] at he
  exact he

theorem fine {F : ℂ → ℂ} {u : ℝ} {f : ℝ → ℝ} (g : Phase.Ellipse.Motion.Logistic.Admissible b e)
    (h : Strip F 1e14 u) (hf : ∀ y : ℝ, F y = (f (y+r):ℂ)) :
    Accurate b e r 140 f := by
  have he := h.fine g (f:=fun y => f (y+r)) hf
  rw [integral_add_right_eq_self] at he
  exact he

omit [NeZero d] in
theorem Frame.tests (h : Frame p C r a) (hm : m ≤ 12) (hj : V13.Flow.Joined C)
    (g : Phase.Ellipse.Motion.Logistic.Admissible b e) {M : ℝ} {H : ℕ} (hM : 1000 ≤ M)
    (hA : ∀ i j, |A i j| ≤ 1.1) (hl : ∀ j, 0 < l j)
    (hC : ∀ j, 1.7e6 ≤ M*l j)
    (rule : ∀ {F : ℂ → ℂ} {u : ℝ} {f : ℝ → ℝ}, Phase.Ellipse.Motion.Logistic.Admissible b e → Strip F M u →
      (∀ y : ℝ, F y = (f (y+r):ℂ)) → Accurate b e r H f) :
    Tests p C a r sel A l b e H := by
  intro t ht i x hx
  have hu : |val (C i) a x-r| ≤ 45.4 := (h.bounds.support i t ht x hx a h.time).1.le
  refine ⟨rule g (h.gradient_strip hm false hM hu) (h.gradient_real _),?_⟩
  intro j q
  exact rule g (h.strip hm false (sel j) (Q:=fun k => A k j)
    (fun k => hA k j) (hl j) (hC j) i q hu) (h.product_real hj sel A l j i q _)

theorem actual12 (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) (g : Phase.Ellipse.Motion.Logistic.Admissible b e) :
    Tests p (shortTrial k θ w) a θ shortSel (qentry (MovingPanels.twelve k))
      (arcLambda k) b e 125 := by
  exact (frame12 hp hl hr k hv ha).tests (by decide) (short_grid hl hr k hv.cap).join g
    (M:=3e12) (by norm_num) (coeff12 k)
    (fun j => lt_of_lt_of_le (by norm_num) (sharp12 k j))
    (fun j => by linarith only [sharp12 k j]) fast

theorem actualWide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (k : Fin 4)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Phase.Ellipse.Motion.Logistic.Admissible b e) :
    Tests p (wideTrial θ w) a (θ-phase) longSel (qentry (MovingPanels.thirteen k))
      (wideLambda k) b e 140 := by
  exact (frameWide hp hθ hv ha).tests (by decide) (wide_grid hθ hv.cap).join g
    (M:=1e14) (by norm_num) (coeffWide k)
    (fun j => lt_of_lt_of_le (by norm_num) (sharpWide k j))
    (fun j => by linarith only [sharpWide k j]) fine

theorem actualLocal (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Phase.Ellipse.Motion.Logistic.Admissible b e) :
    Tests p (localTrial θ w) a (θ-phase) longSel (qentry MovingPanels.panel_local_0)
      Common.lam b e 140 := by
  exact (frameLocal hp hθ hv ha).tests (by decide) (local_grid hθ hv.cap).join g
    (M:=1e14) (by norm_num) coeffLocal
    (fun j => lt_of_lt_of_le (by norm_num) (sharpLocal j))
    (fun j => by linarith only [sharpLocal j]) fine

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractComplex
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {d : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {s : ℝ} {b : Axis}

theorem complexSpread {z : ℂ} {Q : Outer.Polynomial}
    (hd : 0 < b.d) (ha : 1 ≤ b.value) (ht : |s| ≤ b.value)
    (hz : ‖z‖ ≤ 3.5) (h : Poly.tested b Q = true) :
    ‖Poly.eval z s 0 Q - (Outer.center Q s:ℂ)‖ < 1.81 := by
  simp only [Poly.tested,decide_eq_true_eq] at h
  obtain ⟨_,hc,hn,_,h₂⟩ := h
  have hp : 0 < b.scale*scale := by unfold Axis.scale scale; positivity
  have he : Poly.eval z s 0 Q = (Outer.center Q s:ℂ) + Poly.eval z s 1 Q.tail := by
    cases Q <;> simp [Poly.eval,Outer.center,evaluate,Phase.Ellipse.T]
  rw [he,add_sub_cancel_left]
  apply lt_of_le_of_lt (Poly.sum_bound hd ha ht hz hc (by omega : Q.tail.length+1 ≤ 11))
  rw [div_lt_iff₀ (by positivity)]
  have hu := (Nat.cast_lt (α:=ℝ)).mpr h₂
  norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu ⊢
  linarith only [hu]

def Graph (c : Cell) (a r : ℝ) := ∃ (j : ℝ) (U : ℂ → ℂ),
  |j| ≤ 45.15 ∧ Differentiable ℂ U ∧
  (∀ x : ℝ, U x = (RealCell c r a (mapped (left c a) (right c a) x):ℂ)) ∧
  (∀ x ∈ Icc (left c a) (right c a), |RealCell c r a x-j| ≤ 0.23) ∧
  (∀ t, ‖U (jouk (circle56 t)) - (j:ℂ)‖ ≤ 1.81)

theorem Centers.graph (h : Centers d P s r) (e : Envelope C) (ha : a ∈ Icc (0:ℝ) 1)
    (hd : 0 < b.d) (hb : 1 ≤ b.value) (hs : |s| ≤ b.value)
    (hc : ∀ i, Poly.tested b (P i) = true)
    (he : ∀ i x, (C i).u x = Outer.trial (P i) s (coordinate (C i) x))
    (i : Fin (m+1)) : Graph (C i) a r := by
  let c := C i
  let Z := fun z => Phase.Ellipse.back c.l c.r (Phase.Ellipse.affine (left c a) (right c a) z)
  let U := fun z => Poly.eval (Z z) s 0 (P i) + ((a*c.q:ℝ):ℂ) - (r:ℂ)
  refine ⟨Outer.center (P i) s-r+a*(C i).q,U,?_,?_,?_,?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add (h.translated i).le
      (e.travel ha i)).trans (by norm_num))
  · have hz : Differentiable ℂ Z := by
      unfold Z Phase.Ellipse.back Phase.Ellipse.affine
      simp only [div_eq_mul_inv]
      fun_prop
    exact (((Poly.diff s 0 (P i)).comp hz).add (differentiable_const _)).sub
      (differentiable_const _)
  · intro x
    have hz : Z x = ((coordinate c (mapped (left c a) (right c a) x):ℝ):ℂ) := by
      unfold Z coordinate mapped span Phase.Ellipse.back Phase.Ellipse.affine
      push_cast
      ring
    unfold U
    rw [hz,Poly.exact_real,RealCell,val,he,Complex.ofReal_sub,Complex.ofReal_add]
    rfl
  · intro x hx
    rw [RealCell,val,show (C i).u x + a*(C i).q-r-(Outer.center (P i) s-r+a*(C i).q) =
      (C i).u x-Outer.center (P i) s by ring,he]
    exact (h.spread i _ (argument e ha hx)).le
  intro t
  have hz : ‖Z (jouk (circle56 t))‖ ≤ 3.5 := by
    obtain ⟨_,hl,hu,hw⟩ := e.width i
    rcases hl with h | ⟨h,vl,vr⟩
    · exact (Motion.back_radius h (Trial.motion hu ha) (Trial.motion hw ha) t).le
    unfold Z c left right cut
    rw [vl,vr,mul_zero,add_zero,add_zero]
    exact (Motion.back_fixed h t).le
  have hu := complexSpread hd hb hs hz (hc i)
  rw [show U (jouk (circle56 t)) - ((Outer.center (P i) s-r+a*(C i).q:ℝ):ℂ) =
    Poly.eval (Z (jouk (circle56 t))) s 0 (P i) - (Outer.center (P i) s:ℂ) by
      unfold U c;push_cast;ring]
  exact hu.le

theorem graph12 (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) (i : Fin 12) :
    Graph (shortTrial k θ w i) a θ := by
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  have h := centers (b:=phaseA) (q:=10454) (by decide) (by norm_num [phaseA,Axis.value]) ht
    (ht.trans (by norm_num [phaseA,Axis.value])) arc
  rw [shift12] at h
  exact h.graph (sharpEnvelope12 hl hr k hv) ha (by decide) (by norm_num [phaseA,Axis.value])
    ht Poly.arc (fun _ _ => rfl) i

theorem graphWide (hθ : |θ-phase| ≤ 0.12) {w : Fin 11 → ℝ} (hv : Long w)
    (ha : a ∈ Icc (0:ℝ) 1) (i : Fin 13) : Graph (wideTrial θ w i) a (θ-phase) := by
  have ht : |Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have h := centers (b:=phaseB) (q:=7500) (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) (ht.trans (by norm_num)) broad
  rw [shiftWide] at h
  exact h.graph (b:=phaseB) (sharpEnvelopeWide hθ hv) ha (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) Poly.wide (fun _ _ => rfl) i

theorem graphLocal (hθ : |θ-phase| ≤ 0.002) {w : Fin 11 → ℝ} (hv : Long w)
    (ha : a ∈ Icc (0:ℝ) 1) (i : Fin 13) : Graph (localTrial θ w i) a (θ-phase) := by
  have ht := small_argument (hθ.trans (by norm_num))
  have h := centers (b:=phaseB) (q:=7500) (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) (ht.trans (by norm_num)) central
  rw [shiftLocal] at h
  exact h.graph (b:=phaseB) (sharpEnvelopeLocal hθ hv) ha (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) Poly.central (fun _ _ => rfl) i

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractNear
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Near
open Parameters V13.FixedPath V11 V13.Flow
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000
set_option Elab.async false
variable {a b c x y u A J : ℝ} {Z U : ℂ}

theorem cell_peak (hab : a ≤ b) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, |c| ≤ |x|) ∧
    ∀ x ∈ Icc (a-12.5) (b+12.5), |c| ≤ |x|+12.5 := by
  rcases le_or_gt 0 a with ha|ha
  · refine ⟨a,⟨le_rfl,hab⟩,?_,?_⟩
    · intro x hx
      rw [abs_of_nonneg ha]
      exact hx.1.trans (le_abs_self _)
    intro x hx
    rw [abs_of_nonneg ha]
    linarith only [hx.1,le_abs_self x]
  rcases le_or_gt b 0 with hb|hb
  · refine ⟨b,⟨hab,le_rfl⟩,?_,?_⟩
    · intro x hx
      rw [abs_of_nonpos hb]
      linarith only [hx.2,neg_le_abs x]
    intro x hx
    rw [abs_of_nonpos hb]
    linarith only [hx.2,neg_le_abs x]
  refine ⟨0,⟨ha.le,hb.le⟩,fun _ _ => by simp,fun x _ => ?_⟩
  rw [abs_zero]
  positivity

theorem slice (ha : -50 ≤ a) (hb : b ≤ 50) (hab : 0.1 ≤ b-a) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, sourcePdf x ≤ sourcePdf c) ∧
      (∀ x ∈ Icc (a-12.5) (b+12.5), |c| ≤ |x|+12.5) ∧
      ∃ l, a ≤ l ∧ l+0.1 ≤ b ∧ ∀ x ∈ Icc l (l+0.1), 0.8*sourcePdf c < sourcePdf x := by
  obtain ⟨c,hc,h₁,h₂⟩ := cell_peak (by linarith only [hab] : a ≤ b)
  obtain ⟨l,hl,hr,hd⟩ := peak_slice hab hc
  refine ⟨c,hc,fun x hx => peak_max (h₁ x hx),h₂,l,hl,hr,?_⟩
  intro x hx
  exact peak_floor (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (abs_le.mpr ⟨ha.trans (hl.trans hx.1),hx.2.trans (hr.trans hb)⟩) (hd x hx)

def sourceInflation : ℝ := 50*12.5/25+17.8^2/50
def likelihoodInflation : ℝ := (1.81+0.23)*29+(0.23^2+1.81^2)/2

theorem source_compare (hc : |c| ≤ 50) (hx : |c| ≤ |Z.re|+12.5) (hy : |Z.im| ≤ 17.8) :
    sourceEnvelope Z ≤ Real.exp sourceInflation * sourcePdf c := by
  have hd : c^2-Z.re^2 ≤ 2*50*12.5 := by
    rcases le_or_gt |c| |Z.re| with h|h
    · linarith only [sq_le_sq.mpr h]
    have hh := mul_le_mul (show |c|-|Z.re| ≤ 12.5 by linarith only [hx])
      (show |c|+|Z.re| ≤ 100 by linarith only [hc,h]) (by positivity) (by norm_num)
    rw [sub_mul, mul_add, mul_add] at hh
    nlinarith only [hh,sq_abs c,sq_abs Z.re]
  have hh : Z.im^2 ≤ 17.8^2 := by
    exact sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 17.8)];exact hy)
  rw [sourceEnvelope,sourcePdf,sourceShape,mul_left_comm (Real.exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg norm_pos.le (by norm_num))
  unfold sourceInflation
  linarith only [hd,hh]

theorem signal_compare (ha : |y-a| ≤ 29) (hu : |u-a| ≤ 0.23) (hz : ‖U-(a:ℂ)‖ ≤ 1.81) :
    kernelEnvelope y U ≤ Real.exp likelihoodInflation * gauss (y-u) := by
  have hr : |U.re-a| ≤ 1.81 := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans hz
  have hi : |U.im| ≤ 1.81 := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (Complex.abs_im_le_norm _).trans hz
  have hm : (U.re-u)*(y-a) ≤ (1.81+0.23)*29 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_sub_le U.re a u).trans
      (add_le_add hr (by rwa [abs_sub_comm]))) ha (abs_nonneg _) (by norm_num)
  have h₁ : U.im^2 ≤ 1.81^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<1.81)];exact hi)
  have h₂ : (u-a)^2 ≤ 0.23^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.23)];exact hu)
  rw [kernelEnvelope,gauss,gauss,mul_assoc,mul_left_comm (Real.exp likelihoodInflation),
    ←Real.exp_add,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) norm_pos.le
  unfold likelihoodInflation
  linarith only [hm,h₁,h₂,sq_nonneg (U.re-a)]

theorem combined_inflation :
    6.55 * Real.exp sourceInflation * Real.exp likelihoodInflation <
      0.04 * Real.exp 100 := by
  have he : 6.55 < 0.04*Real.exp 6 := by
    have hh : (2.7:ℝ)^6 ≤ Real.exp 6 := by
      rw [show (6:ℝ) = (6:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 6
    linarith only [hh]
  rw [mul_assoc,←Real.exp_add]
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  rw [mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by norm_num [sourceInflation,likelihoodInflation])) (by norm_num)

theorem scaled_kernel (hJ : J ≤ 6.55) (hc : |c| ≤ 50)
    (hx : |c| ≤ |Z.re|+12.5) (hy : |Z.im| ≤ 17.8) (ha : |y-A| ≤ 29)
    (hu : |u-A| ≤ 0.23) (hz : ‖U-(A:ℂ)‖ ≤ 1.81)
    (hs : 0.8*sourcePdf c < sourcePdf x) :
    J*sourceEnvelope Z*kernelEnvelope y U ≤
      0.05*Real.exp 100 * (sourcePdf x * gauss (y-u)) := by
  have hp (d) : 0 < gauss d := mul_pos norm_pos (Real.exp_pos _)
  have he : 0 < sourceEnvelope Z := mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)
  have hk : 0 < kernelEnvelope y U := mul_pos (hp _) (Real.exp_pos _)
  calc
    _ ≤ 6.55*(Real.exp sourceInflation*sourcePdf c)*
        (Real.exp likelihoodInflation*gauss (y-u)) := by
      exact mul_le_mul (mul_le_mul hJ (source_compare hc hx hy) he.le (by norm_num))
        (signal_compare ha hu hz) hk.le
        (mul_nonneg (by norm_num) (mul_pos (Real.exp_pos _) (sourcePdf_pos c)).le)
    _ = (6.55*Real.exp sourceInflation*Real.exp likelihoodInflation) *
        (sourcePdf c * gauss (y-u)) := by ring
    _ ≤ (0.04*Real.exp 100)*(sourcePdf c * gauss (y-u)) :=
      mul_le_mul_of_nonneg_right combined_inflation.le
        (mul_pos (sourcePdf_pos c) (hp _)).le
    _ = 0.05*Real.exp 100*((0.8*sourcePdf c)*gauss (y-u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs.le (hp _).le) (by positivity)

theorem from_slice {f : ℝ → ℝ} {l M : ℝ} (hM : 0 < M)
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (ha : a ≤ l) (hb : l+0.1 ≤ b)
    (hs : ∀ x ∈ Icc l (l+0.1), M ≤ 0.05*Real.exp 100*f x) :
    M < Real.exp 100 * ∫ x in a..b, f x := by
  have hl : l ≤ l+0.1 := by linarith
  have h₁ := intervalIntegral.integral_mono_on (μ:=volume) hl
    (f:=fun _ => M) (g:=fun x => 0.05*Real.exp 100*f x)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _) hs
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at h₁
  have h₂ := intervalIntegral.integral_mono_interval ha hl hb
    (show 0 ≤ᵐ[volume.restrict (Ioc a b)] f from Filter.Eventually.of_forall hp)
    (hf.intervalIntegrable _ _)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 100).le,hM]

theorem integrated_compare
    {p : ℝ → ℝ} (hp : Continuous p) (ha : -50 ≤ a) (hb : b ≤ 50)
    (hl : 0.1 ≤ b-a) (hJ : (b-a)/2 ≤ 6.55)
    (hr : Z.re ∈ Icc (a-12.5) (b+12.5)) (hi : |Z.im| ≤ 17.8)
    (hy : |y-A| ≤ 29) (hz : ‖U-(A:ℂ)‖ ≤ 1.81)
    (hu : ∀ x ∈ Icc a b, |p x-A| ≤ 0.23) :
    (b-a)/2 * sourceEnvelope Z * kernelEnvelope y U <
      Real.exp 100 * ∫ x in a..b, sourcePdf x*gauss (y-p x) := by
  obtain ⟨c,hc,_,hr',l,h₁,h₂,h₃⟩ := slice ha hb hl
  have hg (d) : 0 < gauss d := mul_pos norm_pos (Real.exp_pos _)
  have hj : 0 < (b-a)/2 := by linarith only [hl]
  have hm : 0 < (b-a)/2 * sourceEnvelope Z * kernelEnvelope y U :=
    mul_pos (mul_pos hj (mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)))
      (mul_pos (hg _) (Real.exp_pos _))
  refine from_slice hm (f:=fun x => sourcePdf x*gauss (y-p x)) ?_
    (fun x => (mul_pos (sourcePdf_pos x) (hg _)).le) h₁ h₂ ?_
  · unfold sourcePdf sourceShape gauss
    fun_prop
  intro x hx
  exact scaled_kernel hJ (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (hr' _ hr) hi hy (hu _ ⟨h₁.trans hx.1,hx.2.trans h₂⟩) hz (h₃ _ hx)

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Near

end
end

-- V14NewGramAbstractCells
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

open V11
variable {U : ℂ → ℂ} {j : ℝ} {l b : ℝ}

def analyticWeight (l b y : ℝ) (U : ℂ → ℂ) (z : ℂ) :=
  jac l b z * complexPhi ((y:ℂ) - U z)

theorem analyticWeight_norm (hl : l < b) (y : ℝ) (U : ℂ → ℂ) (z : ℂ) :
    ‖analyticWeight l b y U z‖ =
      (b-l)/2 * sourceEnvelope (Phase.Ellipse.affine l b z) * kernelEnvelope y (U z) := by
  have hp : 0 < span l b := half_pos (sub_pos.mpr hl)
  have hq : 0 < normal := by unfold normal; positivity
  have he : ‖complexPhi ((y:ℂ)-U z)‖ = kernelEnvelope y (U z) := by
    simp only [exact_envelope,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_sub,neg_sq,kernelEnvelope]
  rw [analyticWeight,norm_mul,he,jac,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),Complex.norm_exp,sourceEnvelope,mul_assoc (span l b)]
  rw [show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.neg_re,
    pow_two,Complex.mul_re,neg_div]
  simp only [pow_two]
  rfl

theorem analyticWeight_real (hp : p.σ = 5)
    (hw : ∀ x : ℝ, U x = (RealCell c r a (mapped (left c a) (right c a) x):ℂ))
    (y x : ℝ) :
    analyticWeight (left c a) (right c a) y U x =
      (span (left c a) (right c a):ℂ)*kernel p c a r y (mapped (left c a) (right c a) x) := by
  rw [analyticWeight,jac_real hp,hw,kernel,Complex.ofReal_mul]
  ring

theorem analyticWeight_diff (hU : Differentiable ℂ U) (l b y : ℝ) :
    Differentiable ℂ (analyticWeight l b y U) := by
  apply (jac_diff l b).mul
  unfold complexPhi
  fun_prop

theorem Frame.near (h : Frame p C r a) (hy : |y-j| ≤ 29)
    (hu : ∀ x ∈ Icc (left (C i) a) (right (C i) a), |RealCell (C i) r a x-j| ≤ 0.23)
    (t : ℝ) (hz : ‖U (jouk (circle56 t))-(j:ℂ)‖ ≤ 1.81) :
    ‖analyticWeight (left (C i) a) (right (C i) a) y U (jouk (circle56 t))‖ <
      Real.exp 100 * part p (C i) a r y false := by
  have hl := h.ordered i
  have hl' := h.envelope.width_lower h.time i
  have hb := (h.envelope.width.moved h.time i).2
  have hm := (abs_le.mp (h.source i _ ⟨le_rfl,hl.le⟩)).1
  have hn := (abs_le.mp (h.source i _ ⟨hl.le,le_rfl⟩)).2
  have hf : Continuous (RealCell (C i) r a) := by
    have := (C i).hu
    unfold RealCell val
    fun_prop
  obtain ⟨hv,hw,hx⟩ := Motion.affine_bounds hl hb t
  have he : atom p (C i) a r y =
      fun x => sourcePdf x * gauss (y-RealCell (C i) r a x) := by
    funext x
    rw [as_product,dens_eq h.sigma,mul_comm,neg_div]
    rfl
  rw [analyticWeight_norm hl,part,he]
  exact Motion.Near.integrated_compare hf hm hn (by linarith only [hl'])
    (by linarith only [hb]) ⟨hw.le,hx.le⟩ hv.le hy hz hu

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRotation
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {l b B : ℝ} {K : ℝ → ℂ} {F : ℂ → ℂ}

theorem projection_rule (hl : l < b) (hk : Continuous K) (hf : Differentiable ℂ F)
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) (hB : 0 < B)
    (he : ∀ x : ℝ, F x = (span l b:ℂ)*K (mapped l b x)) {w : ℂ} (hw : ‖w‖ = 1) :
    |(w*(cumulative l b true K - cumulative l b false K)).re| < 3e-71*B := by
  have h₁ : ∀ t, ‖w*F (jouk (circle56 t))‖ ≤ B := by
    intro t
    rw [norm_mul,hw,one_mul]
    exact hb t
  have h' := error56 ((differentiable_const w).fun_mul hf).differentiableOn h₁ hB
  have ha : span l b ≠ 0 := (half_pos (sub_pos.mpr hl)).ne'
  have hl' : span l b*(-1)+(l+b)/2 = l := by unfold span; ring
  have hb' : span l b*1+(l+b)/2 = b := by unfold span; ring
  let f := fun x => (w*K x).re
  have hi : (∫ x in (-1:ℝ)..1, span l b * f (mapped l b x)) = ∫ x in l..b, f x := by
    unfold mapped
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f ha,
      hl',hb',smul_eq_mul,mul_inv_cancel_left₀ ha]
  have h₂ (x : ℝ) : (w * F x).re = span l b * f (mapped l b x) := by
    rw [he,mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h₃ := h'.1.trans_lt h'.2
  unfold Phase.Ellipse.discrepancy at h₃
  simp only [h₂,hi] at h₃
  rw [mul_sub,Complex.sub_re,←projection hl hk,←projection hl hk]
  exact h₃

theorem complex_rule (hl : l < b) (hk : Continuous K) (hf : Differentiable ℂ F)
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) (hB : 0 < B)
    (he : ∀ x : ℝ, F x = (span l b:ℂ)*K (mapped l b x)) :
    ‖cumulative l b true K - cumulative l b false K‖ < 3e-71*B := by
  let d := cumulative l b true K - cumulative l b false K
  change ‖d‖ < _
  by_cases hd : d = 0
  · rw [hd,norm_zero]
    positivity
  have hw : ‖(‖d‖:ℂ)/d‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hd)]
  have h := projection_rule hl hk hf hb hB he hw
  change |((‖d‖:ℂ)/d*d).re| < _ at h
  rw [div_mul_cancel₀ _ hd,Complex.ofReal_re,abs_of_nonneg (norm_nonneg _)] at h
  exact h

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractFar
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

open V11
variable {j : ℝ}

theorem Frame.nonnegative (h : Frame p C r a) (i : Fin (m+1)) (y : ℝ) (disc : Bool) :
    0 ≤ part p (C i) a r y disc := by
  cases disc
  · exact h.envelope.positive h.sigma h.time i (y+r)
  exact le_trans (mul_nonneg (by norm_num) (atom_pos ..).le) (h.taken 0 i y)

theorem Frame.far (h : Frame p C r a) (hy : 29 < |y-j|)
    (hu : ∀ x ∈ Icc (left (C i) a) (right (C i) a), |RealCell (C i) r a x-j| ≤ 0.23)
    (disc : Bool) :
    part p (C i) a r y disc ≤ 2 * Real.exp (-(28.77^2/2)) := by
  let f := atom p (C i) a r y
  let E := Real.exp (-(28.77^2/2))
  have he : 0 < E := Real.exp_pos _
  have hf : Continuous f := atom_cont h.sigma _ _ _ _
  have hg (x : ℝ) (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
      f x ≤ (0.08*E)*1 := by
    have hn : 28.77 ≤ |y-RealCell (C i) r a x| := by
      linarith only [hy,hu x hx,abs_sub_le y (RealCell (C i) r a x) j]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28.77) hn 2
    rw [sq_abs] at hh
    have hk : gauss (y-RealCell (C i) r a x) ≤ E := by
      rw [gauss]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le
        (by unfold unitFactor;linarith only [Gap.Lift.normal_high])).trans
          (Real.exp_le_exp.mpr (by linarith only [hh]))
    have hd : dens p x ≤ 0.08 := by
      rw [dens_eq h.sigma]
      exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
        linarith only [sq_nonneg x]))).trans (by linarith only [Gap.Lift.normal_high])
    rw [mul_one]
    unfold f
    rw [as_product,mul_comm]
    exact mul_le_mul hd hk (mul_pos norm_pos (Real.exp_pos _)).le (by norm_num)
  have hm := unit_mass (h.ordered i) (h.envelope.width.moved h.time i).2 disc
  have hw := mono (h.ordered i) hf (continuous_const (y:=(0.08*E)*1)) hg disc
  rw [scalar] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (by
    change 0.08*E*15 ≤ 2*E;linarith only [he]))

def slack (p : Parameters) (c : Cell) (a r y : ℝ) :=
  3e-71 * Real.exp 100 * part p c a r y false + 4*Real.exp (-(28.77^2/2))

theorem near_coeff : 3e-71 * Real.exp 100 < 9e-28 := by
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.719) 100
  rw [←Real.exp_nat_mul,mul_one] at he
  norm_num at he
  linarith only [he]

theorem far_coeff : 52 * Real.exp (-(28.77^2/2)) < 1e-74 * Real.exp (-235) := by
  have he := exp_lower_nat 178
  norm_num at he
  have hs := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(28.77^2/2))).le
  rw [←Real.exp_add] at hs
  have hh := Real.exp_le_exp.mpr (by norm_num : (178:ℝ)+ -(28.77^2/2) ≤ -235)
  linarith only [hs,hh,Real.exp_pos (-(28.77^2/2))]

theorem Frame.slack_total (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45) :
    (∑ i, slack p (C i) a r y) < 1e-27 * evidence p C a r y false := by
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  have hb := h.outer hy false
  have hh := mul_lt_mul_of_pos_right near_coeff ((Real.exp_pos _).trans hb)
  simp only [slack,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 3e-71*Real.exp 100*evidence p C a r y false +
    4*(((m+1:ℕ):ℝ)*Real.exp (-(28.77^2/2))) < _
  linarith only [hb,hh,far_coeff,Real.exp_pos (-235),
    mul_le_mul_of_nonneg_right hn (Real.exp_pos (-(28.77^2/2))).le]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end
end

/- Source module: CP69Pruning -/
@[expose] public section

-- V14NewGramAbstractTest
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {B : ℝ} {f : ℂ → ℂ}

def test (p : Parameters) (c : Cell) (a r y : ℝ) (disc : Bool) (f : ℂ → ℂ) :=
  moment p c a r y disc (fun x => f (RealCell c r a x))

theorem Frame.test_size (h : Frame p C r a) (hf : Continuous f)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 45.4 → ‖f z‖ ≤ B) (i : Fin (m+1)) (y : ℝ) (disc : Bool) :
    ‖test p (C i) a r y disc f‖ ≤ B*part p (C i) a r y disc := by
  have hu : Continuous (fun x => f (RealCell (C i) r a x)) := by
    have := (C i).hu
    unfold RealCell val
    fun_prop
  have hd : ∀ x ∈ Icc (left (C i) a) (right (C i) a), ‖f (RealCell (C i) r a x)‖ ≤ B := by
    intro x hx
    apply hb
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (h.bounds.support i a h.time x hx a h.time).1.le
  simpa only [inflate,Complex.ofReal_im,Complex.ofReal_re,zero_pow (by decide : 2 ≠ 0),zero_div,
    Real.exp_zero,one_mul] using! h.bound (y:ℂ) disc hu hd

theorem Frame.test_error (h : Frame p C r a) (g : Graph (C i) a r)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖z‖ ≤ 47 → ‖f z‖ ≤ B) (hB : 0 < B)
    (y : ℝ) :
    ‖test p (C i) a r y true f - test p (C i) a r y false f‖ ≤ B*slack p (C i) a r y := by
  obtain ⟨j,U,hj,hU,he,hu,hz⟩ := g
  rcases le_or_gt |y-j| 29 with hy|hy
  · let c := C i
    let l := left c a
    let b := right c a
    let F := fun z => f (U z) * analyticWeight l b y U z
    have hd : Differentiable ℂ F := (hf.comp hU).mul (analyticWeight_diff hU _ _ _)
    have hn (t) := h.near hy hu t (hz t)
    have hp : 0 < Real.exp 100*part p c a r y false := (norm_nonneg _).trans_lt (hn 0)
    have hw (t : ℝ) : ‖F (jouk (circle56 t))‖ ≤ B*(Real.exp 100*part p c a r y false) := by
      have hj' : ‖(j:ℂ)‖ ≤ 45.15 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hj
      have hs : ‖U (jouk (circle56 t))‖ ≤ 47 := by
        have hh := (norm_add_le _ _).trans (add_le_add (hz t) hj')
        rw [sub_add_cancel] at hh
        exact hh.trans (by norm_num)
      unfold F
      rw [norm_mul]
      exact mul_le_mul (hb _ hs) (hn t).le (norm_nonneg _) hB.le
    have hk : Continuous (fun x => f (RealCell c r a x) * kernel p c a r y x) := by
      have := c.hu
      refine Continuous.mul ?_ (kernel_cont h.sigma c a r y)
      unfold RealCell val
      exact hf.continuous.comp (Complex.continuous_ofReal.comp (by fun_prop))
    have ht := complex_rule (h.ordered i) hk hd hw (mul_pos hB hp) (by
      intro x
      unfold F l b
      rw [he,analyticWeight_real h.sigma he,mul_left_comm])
    refine ht.le.trans ?_
    unfold slack c
    linarith only [mul_pos hB (Real.exp_pos (-(28.77^2/2)))]
  have hs (disc : Bool) := (h.test_size hf.continuous
    (fun z hz => hb z (hz.trans (by norm_num))) i y disc).trans
      (mul_le_mul_of_nonneg_left (h.far hy hu disc) hB.le)
  refine (norm_sub_le _ _).trans ((add_le_add (hs true) (hs false)).trans ?_)
  unfold slack
  linarith only [mul_nonneg (mul_pos hB (Real.exp_pos 100)).le (h.nonnegative i y false)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractTotal
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {B : ℝ} {f : ℂ → ℂ}

def Sound (C : Fin (m+1) → Cell) (a r : ℝ) := ∀ i, Graph (C i) a r

theorem Frame.test_total (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖z‖ ≤ 47 → ‖f z‖ ≤ B) (hB : 0 < B)
    (hy : |y| ≤ 57.45) :
    ‖(∑ i, test p (C i) a r y true f) - (∑ i, test p (C i) a r y false f)‖ <
      B * (1e-27 * evidence p C a r y false) := by
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  refine (Finset.sum_le_sum fun i _ => h.test_error (g i) hf hb hB y).trans_lt ?_
  rw [←Finset.mul_sum]
  exact mul_lt_mul_of_pos_left (h.slack_total hm hy) hB

theorem Frame.den_cast (h : Frame p C r a) (y : ℝ) (disc : Bool) :
    den p C a r y disc = (evidence p C a r y disc:ℂ) := by
  cases disc
  · exact h.den_real y
  simp only [den,evidence,Kcell,cumulative,part,if_true,kernel_real,Complex.ofReal_sum,
    Complex.ofReal_mul]

theorem Frame.den_size (h : Frame p C r a) (y : ℝ) (disc : Bool) :
    ‖den p C a r y disc‖ = evidence p C a r y disc := by
  rw [h.den_cast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.real_nonneg y disc)]

theorem Frame.den_error (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) :
    ‖den p C a r y true - den p C a r y false‖ < 1e-27 * evidence p C a r y false := by
  have he := h.test_total g hm (differentiable_const (1:ℂ)) (B:=1)
    (fun _ _ => by norm_num) zero_lt_one hy
  simpa only [den,Kcell,test,moment,one_mul] using he

theorem Frame.evidence_error (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) :
    |evidence p C a r y true - evidence p C a r y false| < 1e-27 * evidence p C a r y false := by
  have he := h.den_error g hm hy
  rwa [h.den_cast,h.den_cast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he

theorem Frame.first_error (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) :
    ‖first p C a r y true - first p C a r y false‖ <
      47 * (1e-27 * evidence p C a r y false) := by
  have hs := h.test_total g hm (f:=id) differentiable_id (B:=47) (fun _ hh => hh) (by norm_num) hy
  simpa only [first,test,id_eq] using hs

theorem Frame.positive_real (h : Frame p C r a) (hy : |y| ≤ 57.45) (disc : Bool) :
    0 < ‖den p C a r y disc‖ := by
  rw [h.den_size]
  exact (Real.exp_pos _).trans (h.outer hy disc)

theorem Frame.precise_mean (h : Frame p C r a) (hy : |y| ≤ 57.45) (disc : Bool) :
    ‖mean p C a r y disc‖ ≤ 45.4 := by
  rw [mean,norm_div,div_le_iff₀ (h.positive_real hy disc),h.den_size,evidence,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  exact h.test_size continuous_id (B:=45.4) (fun _ hh => hh) i y disc

theorem quotient {A B P Q : ℂ} (hp : 0 < ‖P‖) (hq : 0 < ‖Q‖) :
    ‖A/P-B/Q‖*‖Q‖ ≤ ‖A-B‖ + ‖A/P‖ * ‖P-Q‖ := by
  have hp' := norm_ne_zero_iff.mp hp.ne'
  have hq' := norm_ne_zero_iff.mp hq.ne'
  rw [←norm_mul,←norm_mul,show (A/P-B/Q)*Q = A-B-A/P*(P-Q) by
    field_simp;ring]
  exact norm_sub_le _ _

theorem Frame.mean_error (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) :
    ‖mean p C a r y true - mean p C a r y false‖ < 1e-25 := by
  have hh := quotient (A:=first p C a r y true) (B:=first p C a r y false)
    (h.positive_real hy true) (h.positive_real hy false)
  have he := mul_le_mul (h.precise_mean hy true) (h.den_error g hm hy).le
    (norm_nonneg _) (by norm_num)
  rw [h.den_size] at hh
  apply lt_of_mul_lt_mul_right _ ((Real.exp_pos _).trans (h.outer hy false)).le
  unfold mean at *
  linarith only [he,hh,h.first_error g hm hy,(Real.exp_pos _).trans (h.outer hy false)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractBulkChange
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 900000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {s t z : ℂ}

theorem factor_le (hy : |y| ≤ 57.45) (hs : ‖s‖ ≤ 45.4) (hz : ‖z‖ ≤ 47) :
    ‖testFactor true s y z‖ ≤ 1e4 := by
  have hy' : ‖(y:ℂ)‖ ≤ 57.45 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hy
  simp only [testFactor,if_true]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  refine (add_le_add le_rfl (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hz hs))
    ((norm_sub_le _ _).trans (add_le_add hy' hz)) (norm_nonneg _) (by norm_num))).trans ?_
  norm_num

theorem factor_diff (s : ℂ) (y : ℝ) : Differentiable ℂ (testFactor true s y) := by
  unfold testFactor
  simp only [if_true]
  fun_prop

theorem Frame.shift_factor (h : Frame p C r a) (i : Fin (m+1)) (disc : Bool)
    (y : ℝ) (s t : ℂ) :
    test p (C i) a r y disc (testFactor true s y) -
      test p (C i) a r y disc (testFactor true t y) =
    (t-s)*((y:ℂ)*Kcell p (C i) a r y disc - test p (C i) a r y disc id) := by
  have hu : Continuous (fun x => (RealCell (C i) r a x:ℂ)) := by
    have := (C i).hu
    unfold RealCell val
    fun_prop
  have hk := kernel_cont h.sigma (C i) a r y
  unfold test moment Kcell
  rw [linearity _ _ _ s y hu hk,linearity _ _ _ t y hu hk]
  simp only [id_eq]
  ring

theorem Frame.norm_cell (h : Frame p C r a) (i : Fin (m+1)) (y : ℝ) (disc : Bool) :
    ‖Kcell p (C i) a r y disc‖ ≤ part p (C i) a r y disc := by
  have he := h.test_size (continuous_const (y:=(1:ℂ))) (B:=1)
    (fun _ _ => by norm_num) i y disc
  simpa only [test,moment,one_mul] using! he

theorem Frame.sensitivity (h : Frame p C r a) (i : Fin (m+1)) (disc : Bool)
    (hy : |y| ≤ 57.45) (s t : ℂ) :
    ‖test p (C i) a r y disc (testFactor true s y) -
      test p (C i) a r y disc (testFactor true t y)‖ ≤
    ‖s-t‖ * (104*part p (C i) a r y disc) := by
  rw [h.shift_factor,norm_mul,norm_sub_rev t s]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have he := h.test_size continuous_id (B:=45.4) (fun _ hh => hh) i y disc
  have hh := mul_le_mul hy (h.norm_cell i y disc) (norm_nonneg _) (by norm_num)
  linarith only [hh,he,h.nonnegative i y disc]

theorem Frame.local_slack (h : Frame p C r a) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (i : Fin (m+1)) :
    slack p (C i) a r y < 1e-27 * evidence p C a r y false := by
  refine lt_of_le_of_lt (Finset.single_le_sum (f:=fun j => slack p (C j) a r y) ?_
    (Finset.mem_univ i)) (h.slack_total hm hy)
  intro j _
  have := h.nonnegative j y false
  unfold slack
  positivity

theorem Frame.bulk_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (i : Fin (m+1)) :
    ‖bulk p C a r y true i - bulk p C a r y false i‖ <
      3e-23 * evidence p C a r y false := by
  let s := mean p C a r y true
  let t := mean p C a r y false
  let M := fun (d : Bool) (z : ℂ) => test p (C i) a r y d (testFactor true z y)
  have hs : ‖s‖ ≤ 45.4 := h.precise_mean hy true
  have he := h.test_error (g i) (factor_diff s y) (fun _ hz => factor_le hy hs hz)
    (by norm_num) y
  have hh : ‖M false s - M false t‖ ≤ 1e-25*(104*evidence p C a r y false) :=
    (h.sensitivity i false hy s t).trans (mul_le_mul (h.mean_error g hm hy).le
      (mul_le_mul_of_nonneg_left (h.single i y false) (by norm_num))
      (mul_nonneg (by norm_num) (h.nonnegative i y false)) (by norm_num))
  change ‖M true s - M false t‖ < _
  rw [←sub_add_sub_cancel (M true s) (M false s) (M false t)]
  refine (norm_add_le _ _).trans_lt ?_
  change ‖M true s - M false s‖ ≤ _ at he
  linarith only [hh,he,h.local_slack hm hy i,(Real.exp_pos _).trans (h.outer hy false)]

theorem Frame.bulk_normalized (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (i : Fin (m+1)) :
    ‖bulk p C a r y true i/den p C a r y true -
      bulk p C a r y false i/den p C a r y false‖ < 4e-23 := by
  have hs : ‖bulk p C a r y true i/den p C a r y true‖ ≤ 1e4 := by
    rw [norm_div,div_le_iff₀ (h.positive_real hy true),h.den_size]
    exact (h.test_size (factor_diff _ y).continuous
      (fun _ hz => factor_le hy (h.precise_mean hy true) (hz.trans (by norm_num))) i y true).trans
        (mul_le_mul_of_nonneg_left (h.single i y true) (by norm_num))
  have he := mul_le_mul hs (h.den_error g hm hy).le (norm_nonneg _) (by norm_num)
  have hh := quotient (A:=bulk p C a r y true i) (B:=bulk p C a r y false i)
    (h.positive_real hy true) (h.positive_real hy false)
  rw [h.den_size] at hh
  apply lt_of_mul_lt_mul_right _ ((Real.exp_pos _).trans (h.outer hy false)).le
  linarith only [he,hh,h.bulk_change g hm hy i,(Real.exp_pos _).trans (h.outer hy false)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractSideChange
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 900000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}


theorem damp_moving (hy : |y| ≤ 57.45) : damp y ≤ 2 := by
  have hh := Real.add_one_le_exp (-(0.002*(|y|+50)))
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at hh
  unfold damp
  linarith only [hh,mul_le_mul_of_nonneg_right hy (Real.exp_pos (0.002*(|y|+50))).le,
    Real.exp_pos (0.002*(|y|+50))]

theorem Frame.side_mass (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hx : x = left (C i) a ∨ x = right (C i) a) (disc : Bool) :
    ‖kernel p (C i) a r y x‖ ≤ 1000 * evidence p C a r y disc := by
  rw [kernel_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (atom_pos ..)]
  refine (h.sided hx y disc).trans (mul_le_mul_of_nonneg_right ?_ (h.real_nonneg y disc))
  linarith only [damp_moving hy]

theorem Frame.normalized_side (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hx : x = left (C i) a ∨ x = right (C i) a) (disc : Bool) :
    ‖side p C a r y disc i x / den p C a r y disc‖ ≤ 91000 := by
  have hu : x ∈ Icc (left (C i) a) (right (C i) a) := by
    rcases hx with hx|hx
    · rw [hx]; exact left_mem_Icc.mpr (h.ordered i).le
    rw [hx]; exact right_mem_Icc.mpr (h.ordered i).le
  have he : ‖(RealCell (C i) r a x:ℂ) - mean p C a r y disc‖ ≤ 91 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [(h.bounds.support i a h.time x hu a h.time).1,h.precise_mean hy disc]
  rw [norm_div,div_le_iff₀ (h.positive_real hy disc),h.den_size,side,norm_mul]
  exact (mul_le_mul he (h.side_mass hy hx disc) (norm_nonneg _) (by norm_num)).trans_eq
    (by ring)

theorem Frame.side_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r y true i x - side p C a r y false i x‖ ≤
      1e-22 * evidence p C a r y false := by
  rw [side,side,←sub_mul,sub_sub_sub_cancel_left,norm_mul,norm_sub_rev]
  exact (mul_le_mul (h.mean_error g hm hy).le (h.side_mass hy hx false)
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem Frame.sides_normalized (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r y true i x/den p C a r y true -
      side p C a r y false i x/den p C a r y false‖ < 2e-22 := by
  have he := mul_le_mul (h.normalized_side hy hx true) (h.den_error g hm hy).le
    (norm_nonneg _) (by norm_num)
  have hh := quotient (A:=side p C a r y true i x) (B:=side p C a r y false i x)
    (h.positive_real hy true) (h.positive_real hy false)
  rw [h.den_size] at hh
  apply lt_of_mul_lt_mul_right _ ((Real.exp_pos _).trans (h.outer hy false)).le
  linarith only [he,hh,h.side_change g hm hy hx,(Real.exp_pos _).trans (h.outer hy false)]

theorem Frame.both_normalized (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (k : Fin m) :
    ‖both p C a r y true k/den p C a r y true -
      both p C a r y false k/den p C a r y false‖ < 4e-22 := by
  rw [both,both,sub_div,sub_div,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt
    ((add_lt_add (h.sides_normalized g hm hy (i:=k.castSucc) (Or.inr rfl))
      (h.sides_normalized g hm hy (i:=k.succ) (Or.inl rfl))).trans_eq (by norm_num))

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRelativeChange
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 900000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {Q : Fin (m+1) → ℝ} {l : ℝ}

def scaled (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (disc : Bool) (Q : Fin (m+1) → ℝ) (i : Fin (m+1)) :=
  ∑ j, ((Q j-Q i:ℝ):ℂ) * (bulk p C a r y disc j / den p C a r y disc)

theorem relative_eq (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (disc : Bool) (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) :
    relative p C a r y disc k Q l i =
      (scaled p C a r y disc Q i + both p C a r y disc k / den p C a r y disc) / l := by
  rw [relative,add_div,Finset.sum_div,scaled]
  simp only [mul_div_assoc]

theorem Frame.scaled_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (hq : ∀ i, |Q i| ≤ 1.1) (i : Fin (m+1)) :
    ‖scaled p C a r y true Q i - scaled p C a r y false Q i‖ ≤ 1.15e-21 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  rw [scaled,scaled,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => (2.2:ℝ)*4e-23) ?_).trans ?_
  · intro j _
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (hq j) (hq i)).trans (by norm_num)))
      (h.bulk_normalized g hm hy j).le (norm_nonneg _) (by norm_num)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hn]

theorem Frame.relative_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1)
    (hl : 1.7e-8 ≤ l) (i : Fin (m+1)) :
    ‖relative p C a r y true k Q l i - relative p C a r y false k Q l i‖ < 1e-13 := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  rw [relative_eq,relative_eq,←sub_div,add_sub_add_comm,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,div_lt_iff₀ hp]
  refine (norm_add_le _ _).trans_lt ?_
  linarith only [h.scaled_change g hm hy hq i,h.both_normalized g hm hy k,hl]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractDiscard
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}


def Distant (C : Fin (m+1) → Cell) (a r y : ℝ) (K : Fin (m+1) → Bool) :=
  ∀ i, K i = false → ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    26.3 ≤ |y-RealCell (C i) r a x|

set_option exponentiation.threshold 1000 in
theorem gaussian_drop (h : 26.3 ≤ |y-u|) :
    gauss (y-u) < 5e-48*Real.exp (-235) ∧ gauss (y-u) < 1e-145 := by
  have hn : gauss (y-u) ≤ Real.exp (-(26.3^2/2)) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 26.3) h 2
    rw [sq_abs] at hh
    rw [gauss]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le
      (by unfold unitFactor;linarith only [Gap.Lift.normal_high])).trans
        (Real.exp_le_exp.mpr (by linarith only [hh]))
  have hq := Real.exp_pos (-(26.3^2/2))
  constructor
  · have he : (1359/500:ℝ)^110 ≤ Real.exp 110 := by
      have hh := exp_lower_nat 110
      norm_num at hh ⊢
      exact hh
    have hc : (2e47:ℝ) < (1359/500:ℝ)^110 := by norm_num
    have hs := mul_lt_mul_of_pos_right (hc.trans_le he) hq
    rw [←Real.exp_add] at hs
    have ht := Real.exp_le_exp.mpr (by norm_num : (110:ℝ)+ -(26.3^2/2) ≤ -235)
    linarith only [hs,ht,hn]
  have he : (1359/500:ℝ)^340 ≤ Real.exp 340 := by
    have hh := exp_lower_nat 340
    norm_num at hh ⊢
    exact hh
  have hc : (1e145:ℝ) < (1359/500:ℝ)^340 := by norm_num
  have hs := mul_lt_mul_of_pos_right (hc.trans_le he) hq
  rw [←Real.exp_add] at hs
  have ht := Real.exp_le_one_iff.mpr (by norm_num : (340:ℝ)+ -(26.3^2/2) ≤ 0)
  linarith only [hs,ht,hn]

theorem Frame.atom_drop (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hi : K i = false)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    atom p (C i) a r y x ≤ 4e-49 * evidence p C a r y true := by
  have he := (gaussian_drop (hd i hi a h.time x hx)).1
  have hu : dens p x ≤ 0.08 := by
    rw [dens_eq h.sigma]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      linarith only [sq_nonneg x]))).trans (by linarith only [Gap.Lift.normal_high])
  rw [as_product]
  refine (mul_le_mul he.le hu (gaussianPDFReal_pos _ _ _ p.Vpos).le (by positivity)).trans ?_
  linarith only [h.outer hy true]

theorem Frame.part_drop (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hi : K i = false) :
    part p (C i) a r y true ≤ 1e-47 * evidence p C a r y true := by
  let E := evidence p C a r y true
  have he : 0 < E := (Real.exp_pos _).trans (h.outer hy true)
  have hm := unit_mass (h.ordered i) (h.envelope.width.moved h.time i).2 true
  have hw := mono (h.ordered i) (atom_cont h.sigma (C i) a r y)
    (continuous_const (y:=(4e-49*E)*1))
    (fun _ hx => by rw [mul_one];exact h.atom_drop hy hd hi hx) true
  rw [scalar] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (by
    change 4e-49*E*15 ≤ 1e-47*E;linarith only [he]))

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractPartial
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}


def mask (b : Bool) (x : ℂ) := if b then x else 0

def trimmed (K : Fin (m+1) → Bool) (f : Fin (m+1) → ℂ) :=
  ∑ i, mask (K i) (f i)

def partialDen (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) :=
  trimmed K (fun i => Kcell p (C i) a r y true)

def partialFirst (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) :=
  trimmed K (fun i => test p (C i) a r y true id)

def partialMean (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) :=
  partialFirst p C a r y K / partialDen p C a r y K

theorem removed {B : ℝ} (hm : m ≤ 12) (hB : 0 ≤ B) (f : Fin (m+1) → ℂ)
    (hf : ∀ i, K i = false → ‖f i‖ ≤ B) :
    ‖(∑ i, f i) - trimmed K f‖ ≤ 13 * B := by
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  rw [trimmed,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => B) ?_).trans ?_
  · intro i _
    cases hi : K i with
    | true => simpa only [mask,if_true,sub_self,norm_zero] using hB
    | false => simpa only [mask,Bool.false_eq_true,if_false,sub_zero] using hf i hi
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn hB

theorem Frame.partial_den (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    ‖den p C a r y true - partialDen p C a r y K‖ ≤ 1e-45 * evidence p C a r y true := by
  have hp := h.real_nonneg y true
  rw [den,partialDen]
  refine (removed hm (B:=1e-47 * evidence p C a r y true) (by positivity) _ ?_).trans ?_
  · intro i hi
    exact (h.norm_cell i y true).trans (h.part_drop hy hd hi)
  linarith only [hp]

theorem Frame.partial_lower (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    0.99 * evidence p C a r y true ≤ ‖partialDen p C a r y K‖ := by
  have he := (norm_sub_norm_le (den p C a r y true) _).trans (h.partial_den hm hy hd)
  rw [h.den_size] at he
  linarith only [he,h.real_nonneg y true]

theorem Frame.partial_pos (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    0 < ‖partialDen p C a r y K‖ :=
  lt_of_lt_of_le (mul_pos (by norm_num) ((Real.exp_pos _).trans (h.outer hy true)))
    (h.partial_lower hm hy hd)

theorem Frame.partial_first (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    ‖first p C a r y true - partialFirst p C a r y K‖ ≤ 1e-44 * evidence p C a r y true := by
  have hp := h.real_nonneg y true
  have hh := removed (K:=K) hm (B:=45.4*(1e-47 * evidence p C a r y true)) (by positivity)
    (fun i => test p (C i) a r y true id) (fun i hi =>
      (h.test_size continuous_id (B:=45.4) (fun _ hu => hu) i y true).trans
        (mul_le_mul_of_nonneg_left (h.part_drop hy hd hi) (by norm_num)))
  simp only [test,id_eq] at hh
  simp only [first,partialFirst,test,id_eq]
  exact hh.trans (by linarith only [hp])

theorem Frame.partial_mean (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    ‖mean p C a r y true - partialMean p C a r y K‖ < 1e-42 := by
  have hp := h.partial_pos hm hy hd
  have hh := quotient (A:=first p C a r y true) (B:=partialFirst p C a r y K)
    (h.positive_real hy true) hp
  have he := mul_le_mul (h.precise_mean hy true) (h.partial_den hm hy hd) (norm_nonneg _)
    (by norm_num)
  apply lt_of_mul_lt_mul_right _ hp.le
  unfold mean partialMean at *
  linarith only [he,hh,h.partial_first hm hy hd,h.partial_lower hm hy hd,
    (Real.exp_pos _).trans (h.outer hy true)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractKept
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}


def keptBulk (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (i : Fin (m+1)) :=
  mask (K i) (test p (C i) a r y true (testFactor true (partialMean p C a r y K) y))

def keptSide (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (i : Fin (m+1)) (x : ℝ) :=
  mask (K i) (((RealCell (C i) r a x:ℂ)-partialMean p C a r y K)*kernel p (C i) a r y x)

def keptBoth (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (k : Fin m) :=
  keptSide p C a r y K k.castSucc (right (C k.castSucc) a) -
    keptSide p C a r y K k.succ (left (C k.succ) a)

theorem Frame.kept_bulk (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (i : Fin (m+1)) :
    ‖bulk p C a r y true i - keptBulk p C a r y K i‖ ≤
      2e-40 * evidence p C a r y true := by
  have hp := h.real_nonneg y true
  rw [keptBulk,mask]
  split
  · refine (h.sensitivity i true hy _ _).trans ?_
    refine (mul_le_mul (h.partial_mean hm hy hd).le
      (mul_le_mul_of_nonneg_left (h.single i y true) (by norm_num))
      (mul_nonneg (by norm_num) (h.nonnegative i y true)) (by norm_num)).trans ?_
    linarith only [hp]
  next hi =>
    have hi' : K i = false := by simpa using hi
    rw [sub_zero]
    refine (h.test_size (factor_diff _ y).continuous
      (fun _ hz => factor_le hy (h.precise_mean hy true) (hz.trans (by norm_num))) i y true).trans ?_
    linarith only [hp,h.part_drop hy hd hi']

theorem Frame.kept_bulk_norm (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (i : Fin (m+1)) :
    ‖bulk p C a r y true i/den p C a r y true -
      keptBulk p C a r y K i/partialDen p C a r y K‖ < 3e-40 := by
  have hs : ‖bulk p C a r y true i/den p C a r y true‖ ≤ 1e4 := by
    rw [norm_div,div_le_iff₀ (h.positive_real hy true),h.den_size]
    exact (h.test_size (factor_diff _ y).continuous
      (fun _ hz => factor_le hy (h.precise_mean hy true) (hz.trans (by norm_num))) i y true).trans
        (mul_le_mul_of_nonneg_left (h.single i y true) (by norm_num))
  have hp := h.partial_pos hm hy hd
  have he := mul_le_mul hs (h.partial_den hm hy hd) (norm_nonneg _) (by norm_num)
  have hh := quotient (A:=bulk p C a r y true i) (B:=keptBulk p C a r y K i)
    (h.positive_real hy true) hp
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [he,hh,h.kept_bulk hm hy hd i,h.partial_lower hm hy hd,
    (Real.exp_pos _).trans (h.outer hy true)]

theorem Frame.kept_side (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r y true i x - keptSide p C a r y K i x‖ ≤
      1e-39 * evidence p C a r y true := by
  rw [keptSide,mask]
  split
  · rw [side,←sub_mul,sub_sub_sub_cancel_left,norm_mul,norm_sub_rev]
    exact (mul_le_mul (h.partial_mean hm hy hd).le (h.side_mass hy hx true)
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  next hi =>
    have hi' : K i = false := by simpa using hi
    have hu : x ∈ Icc (left (C i) a) (right (C i) a) := by
      rcases hx with hx|hx
      · rw [hx];exact left_mem_Icc.mpr (h.ordered i).le
      rw [hx];exact right_mem_Icc.mpr (h.ordered i).le
    have he : ‖(RealCell (C i) r a x:ℂ) - mean p C a r y true‖ ≤ 91 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith only [(h.bounds.support i a h.time x hu a h.time).1,h.precise_mean hy true]
    rw [sub_zero,side,norm_mul,kernel_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (atom_pos ..)]
    refine (mul_le_mul he (h.atom_drop hy hd hi' hu) (atom_pos ..).le (by norm_num)).trans ?_
    linarith only [h.real_nonneg y true]

theorem Frame.kept_side_norm (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r y true i x/den p C a r y true -
      keptSide p C a r y K i x/partialDen p C a r y K‖ < 2e-39 := by
  have hp := h.partial_pos hm hy hd
  have he := mul_le_mul (h.normalized_side hy hx true) (h.partial_den hm hy hd)
    (norm_nonneg _) (by norm_num)
  have hh := quotient (A:=side p C a r y true i x) (B:=keptSide p C a r y K i x)
    (h.positive_real hy true) hp
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [he,hh,h.kept_side hm hy hd hx,h.partial_lower hm hy hd,
    (Real.exp_pos _).trans (h.outer hy true)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractClipped
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}

variable {Q : Fin (m+1) → ℝ} {l : ℝ}

def keptRelative (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) :=
  ((∑ j, ((Q j-Q i:ℝ):ℂ)*(keptBulk p C a r y K j / partialDen p C a r y K)) +
    keptBoth p C a r y K k / partialDen p C a r y K) / (l:ℂ)

theorem Frame.kept_both (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (k : Fin m) :
    ‖both p C a r y true k/den p C a r y true -
      keptBoth p C a r y K k/partialDen p C a r y K‖ < 4e-39 := by
  rw [both,keptBoth,sub_div,sub_div,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt
    ((add_lt_add (h.kept_side_norm hm hy hd (i:=k.castSucc) (Or.inr rfl))
      (h.kept_side_norm hm hy hd (i:=k.succ) (Or.inl rfl))).trans_eq (by norm_num))

theorem Frame.kept_scaled (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hq : ∀ i, |Q i| ≤ 1.1) (i : Fin (m+1)) :
    ‖scaled p C a r y true Q i -
      (∑ j, ((Q j-Q i:ℝ):ℂ)*(keptBulk p C a r y K j / partialDen p C a r y K))‖ ≤ 9e-39 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  rw [scaled,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => (2.2:ℝ)*3e-40) ?_).trans ?_
  · intro j _
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (hq j) (hq i)).trans (by norm_num)))
      (h.kept_bulk_norm hm hy hd j).le (norm_nonneg _) (by norm_num)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hn]

theorem Frame.kept_relative (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1)
    (hl : 1.7e-8 ≤ l) (i : Fin (m+1)) :
    ‖relative p C a r y true k Q l i - keptRelative p C a r y K k Q l i‖ < 1e-30 := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  rw [relative_eq,keptRelative,←sub_div,add_sub_add_comm,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,div_lt_iff₀ hp]
  refine (norm_add_le _ _).trans_lt ?_
  linarith only [h.kept_scaled hm hy hd hq i,h.kept_both hm hy hd k,hl]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRectangle
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {n H : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {x y : ℝ} {i j : ℤ}

def profile (x : ℝ) := (1+|x|)*Real.exp (0.004*|x|)*gauss x

theorem profile_pos (x : ℝ) : 0 < profile x :=
  mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (mul_pos norm_pos (Real.exp_pos _))

theorem rect (hd : |x-y| ≤ 0.007) : profile x ≤ 1.2 * edge y := by
  have hx : |x| ≤ |y|+0.007 := by linarith only [abs_sub_abs_le_abs_sub x y,hd]
  have ht : y^2 - x^2 ≤ 2*|y| *0.007 := by
    have hh := mul_le_mul_of_nonneg_left (((abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)).trans hd)
      (abs_nonneg y)
    nlinarith only [hh,sq_nonneg (|x| -|y|),sq_abs x,sq_abs y]
  have he : Real.exp (0.004*|x|+ -(x^2/2)) ≤
      1.1 * Real.exp (0.001*y^2+ -(y^2/2)) := by
    have hf : Real.exp 0.04 ≤ 1.1 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith only [hx,ht,sq_nonneg (|y| -5.5),sq_abs y]
  have hm : 1+|x| ≤ 1.01*(1+|y|) := by linarith only [hx,abs_nonneg y]
  have hh := mul_le_mul hm he (Real.exp_pos _).le (by positivity)
  have hh' := mul_le_mul_of_nonneg_right hh norm_pos.le
  rw [Real.exp_add,Real.exp_add] at hh'
  unfold profile edge gauss
  refine le_trans (le_of_eq (by ring :
    (1+|x|)*Real.exp (0.004*|x|)*(unitFactor*Real.exp (-(x^2/2))) =
      (1+|x|)*(Real.exp (0.004*|x|)*Real.exp (-(x^2/2)))*unitFactor)) (hh'.trans ?_)
  have hp := (edge_positive y).le
  unfold edge gauss at hp
  linarith only [hp]

theorem rectangle (hH : 125 ≤ (H:ℝ)) (x : ℝ) :
    (0.82/H)*profile x ≤ 1.2 * ∫ t in Ioc x (x+0.82/H), edge t := by
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hl : x ≤ x+0.82/H := le_add_of_nonneg_right (by positivity)
  have he : 0.82/(H:ℝ) ≤ 0.007 := (div_le_iff₀ hp).mpr (by linarith only [hH])
  have hf : Continuous edge := by unfold edge gauss; fun_prop
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hl (f:=fun _ => profile x)
    (g:=fun t => 1.2 * edge t) (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul hf).intervalIntegrable _ _) (fun t ht =>
      rect (abs_le.mpr ⟨by linarith only [ht.2,he],by linarith only [ht.1]⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hl] at hh
  exact hh

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractMeshTotal
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {n H : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {x y : ℝ} {i j : ℤ}


theorem area {d : ℤ → ℝ} (hH : 125 ≤ (H:ℝ)) (hd : ∀ i j, i < j → d i + 0.82/H ≤ d j) :
    0.82/(H:ℝ) * (∑ k ∈ mesh H, profile (d k)) ≤ 1.2*2.01 := by
  let D := fun k => Ioc (d k) (d k+0.82/H)
  have hw : PairwiseDisjoint (↑(mesh H) : Set ℤ) D := by
    intro i _ j _ hne
    rw [Function.onFun,Set.disjoint_left]
    intro x hi hj
    rcases (show i < j ∨ j < i by omega) with hij|hji
    · exact (not_lt_of_ge (hi.2.trans (hd i j hij)) hj.1)
    exact (not_lt_of_ge (hj.2.trans (hd j i hji)) hi.1)
  have he := integral_biUnion_finset (mesh H) (fun _ _ => measurableSet_Ioc)
    hw (fun _ _ => integral.1.integrableOn)
  have hh := (setIntegral_le_integral (s:=⋃ k ∈ mesh H, D k)
    integral.1 (.of_forall fun x => (edge_positive x).le)).trans integral.2
  unfold D at hh
  rw [he] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => rectangle hH (d k)

variable [NeZero n]

theorem Admissible.gaps (h : Admissible b e) (hH : 125 ≤ (H:ℝ)) (u : ℝ) :
    ∀ i j, i < j → realY b e (place H i)-u + 0.82/H ≤ realY b e (place H j)-u := by
  intro i j hij
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hi : place H i ≤ place H j := div_le_div_of_nonneg_right (by exact_mod_cast hij.le) hp.le
  have hh := (h.difference (by norm_num : |(0:ℝ)| ≤ 0.070) hi).1
  rw [zero,zero] at hh
  have hl : 0.82/(H:ℝ) ≤ 0.82*(place H j-place H i) := by
    rw [place,place,←sub_div,←mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hp.le
    linarith only [show (i:ℝ)+1 ≤ (j:ℝ) by exact_mod_cast (show i+1 ≤ j by omega)]
  linarith only [hl,hh]

theorem Admissible.observation_profile (h : Admissible b e) (hH : 125 ≤ (H:ℝ)) (u : ℝ) :
    observation (sample b e (fun y => profile (y-u))) H < 6 := by
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have he := area hH (h.gaps hH u)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at he
  have hh : (∑ k ∈ mesh H, sample b e (fun y => profile (y-u)) (place H k)) ≤
      1.18*(∑ k ∈ mesh H, profile (realY b e (place H k)-u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (profile_pos _).le
    simpa only [speed,line,Complex.ofReal_zero,zero_mul,add_zero]
      using (h.progress (by norm_num : |(0:ℝ)| ≤ 0.070) (place H k)).2.le
  rw [observation,div_lt_iff₀ hp]
  linarith only [he,hh,hp]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end
end

/- Source module: CP70Table -/
@[expose] public section

-- V14NewGramAbstractChangedRows
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

open V11
variable {Q : Fin (m+1) → ℝ} {l u : ℝ}

theorem detector (s t : ℂ) (y u : ℝ) (q : Bool) :
    ‖testFactor q s y u - testFactor q t y u‖ ≤ ‖s-t‖*(1+|y-u|) := by
  cases q
  · simp only [testFactor,Bool.false_eq_true,if_false,sub_sub_sub_cancel_left,norm_sub_rev t s]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith only [abs_nonneg (y-u)])
  simp only [testFactor,if_true,add_sub_add_left_eq_sub,←sub_mul,sub_sub_sub_cancel_left]
  rw [norm_mul,norm_sub_rev t s,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem endpoint_change {s t : ℂ} (hs : ‖s‖ ≤ 45.4) (ht : ‖t‖ ≤ 45.4)
    (hu : |u| ≤ 45.4) (y : ℝ) :
    ‖endpointFactor s y u - endpointFactor t y u‖ ≤ ‖s-t‖*(100*(1+|y-u|)) := by
  have hu' : ‖(u:ℂ)‖ ≤ 45.4 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu
  have he : ‖((u:ℂ)-s)+((u:ℂ)-t)‖ ≤ 182 :=
    (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hu' hs))
      ((norm_sub_le _ _).trans (add_le_add hu' ht))).trans (by norm_num))
  rw [show endpointFactor s y u - endpointFactor t y u =
    (t-s)*(1+(((u:ℂ)-s)+((u:ℂ)-t))*((y:ℂ)-u)/2) by unfold endpointFactor;ring]
  rw [norm_mul,norm_sub_rev t s]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (y-u)),abs_nonneg (y-u)]

theorem phi_real_norm (y u : ℝ) : ‖complexPhi ((y:ℂ)-u)‖ = gauss (y-u) := by
  rw [←Complex.ofReal_sub,real_phi,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_positive _)]

theorem Frame.gradient_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (hu : |u| ≤ 45.4) :
    ‖gradient p C a r true u y - gradient p C a r false u y‖ ≤
      5e-11 * Logistic.profile (y-u) := by
  rw [gradient,gradient,←sub_mul,norm_mul,phi_real_norm]
  refine (mul_le_mul_of_nonneg_right (endpoint_change (h.precise_mean hy true)
    (h.precise_mean hy false) hu y) (bell_positive _).le).trans ?_
  have he : ‖mean p C a r y true - mean p C a r y false‖ * 100 ≤
      5e-11 * Real.exp (0.004 * |y-u|) := by
    linarith only [h.mean_error g hm hy,Real.one_le_exp_iff.mpr
      (by positivity : (0:ℝ) ≤ 0.004*|y-u|)]
  unfold Logistic.profile
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 1+|y-u|))
      (bell_positive (y-u)).le).trans_eq (by ring))
  exact le_of_eq (by ring)

theorem Frame.product_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1)
    (hl : 1.7e-8 ≤ l) (i : Fin (m+1)) (q : Bool) (hu : |u| ≤ 45.4) :
    ‖product p C a r true k Q l i q u y - product p C a r false k Q l i q u y‖ ≤
      5e-11 * Logistic.profile (y-u) := by
  let R := fun d => relative p C a r y d k Q l i
  let D := fun d => testFactor q (mean p C a r y d) y u
  let P := complexPhi ((y:ℂ)-u)
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hz : |(y:ℂ).im| ≤ 0.083 := by norm_num
  have hs : ‖R false‖ ≤ 1e14*Real.exp (0.004*|y-u|) :=
    h.relative_size hm hz false k hq hp (by linarith only [hl]) i hu
  have ht : ‖R true - R false‖ ≤ 1e-13*Real.exp (0.004*|y-u|) :=
    (h.relative_change g hm hy k hq hl i).le.trans
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by positivity)))
  have hd : ‖D true‖ ≤ 256*(1+|y-u|) := factors
    ((h.precise_mean hy true).trans (by norm_num)) hz hu q
  have he : ‖D true-D false‖ ≤ 1e-25*(1+|y-u|) := (detector _ _ y u q).trans
    (mul_le_mul_of_nonneg_right (h.mean_error g hm hy).le (by positivity))
  have hi : ‖P‖ = gauss (y-u) := phi_real_norm _ _
  have hn := bell_positive (y-u)
  change ‖D true * P * R true - D false * P * R false‖ ≤ _
  rw [show D true * P * R true - D false * P * R false =
    D true * P * (R true - R false) + (D true-D false) * P * R false by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,hi]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hd hn.le) ht (norm_nonneg _)
    (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_right he hn.le) hs (norm_nonneg _)
    (by positivity))).trans ?_
  have hh := (Logistic.profile_pos (y-u)).le
  unfold Logistic.profile at hh ⊢
  linarith only [hh]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractOnGrid
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {n H : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {x y : ℝ} {i j : ℤ}


theorem retained (hH : 125 ≤ (H:ℝ)) (hi : i ∈ mesh H) :
    |place H i| ≤ 57 := by
  have h₀ : 0 < (H:ℝ) := by linarith only [hH]
  rw [mesh,Finset.mem_Icc] at hi
  rw [place,abs_div,abs_of_pos h₀,div_le_iff₀ h₀,abs_le]
  exact ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩

variable [NeZero n]

theorem Admissible.inside_real (h : Admissible b e) (hH : 125 ≤ (H:ℝ))
    (hi : i ∈ mesh H) : |realY b e (place H i)| ≤ 57.45 := by
  have he := h.shift (by norm_num : |(0:ℝ)| ≤ 0.070) (place H i)
  rw [zero] at he
  linarith only [he,retained hH hi,
    abs_sub_abs_le_abs_sub (realY b e (place H i)) (place H i)]

theorem Admissible.replace (h : Admissible b e) (hH : 125 ≤ (H:ℝ)) {u : ℝ}
    {F : ℂ → ℂ} {f : ℝ → ℝ}
    (he : ∀ y : ℝ, |y| ≤ 57.45 → ‖F y - (f y:ℂ)‖ ≤ 5e-11 * profile (y-u)) :
    |observation (sample b e (fun y => (F y).re)) H - observation (sample b e f) H| < 3e-10 := by
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hs := h.observation_profile hH u
  refine lt_of_le_of_lt ?_
    ((mul_lt_mul_of_pos_left hs (by norm_num : (0:ℝ) < 5e-11)).trans_eq (by norm_num))
  rw [observation,observation,observation,←sub_div,abs_div,abs_of_pos hp,
    ←Finset.sum_sub_distrib,←mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) hp.le
  intro i hi
  have hj : 0 < (jac b e (place H i)).re := by
    have hh := (h.progress (by norm_num : |(0:ℝ)| ≤ 0.070) (place H i)).1
    simp only [speed,line,Complex.ofReal_zero,zero_mul,add_zero] at hh
    linarith only [hh]
  have hh := (Complex.abs_re_le_norm _).trans (he _ (h.inside_real hH hi))
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  rw [sample,sample,sample,←mul_sub,abs_mul,abs_of_pos hj,mul_left_comm (5e-11:ℝ)]
  exact mul_le_mul_of_nonneg_left hh hj.le

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractReplacement
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {u : ℝ} {f : ℝ → ℝ}

def Replaced (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (F : ℂ → ℂ) (f : ℝ → ℝ) :=
  |observation (sample b e (fun y => (F y).re)) H - ∫ y, f y| < 2.03e-8

def ReplacedRows (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    Replaced b e H (gradient p C a r true (val (C i) a x-r))
      (gradientIntegrand p C a (val (C i) a x)) ∧
    ∀ (j : Fin n) (q : Bool),
      Replaced b e H (product p C a r true (sel j) (fun k => A k j) (l j) i q (val (C i) a x-r))
        (observationIntegrand p C a (column sel A l j) i q (val (C i) a x))

variable [NeZero d]

theorem replace_test (h : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (ht : Accurate b e r H f)
    (he : ∀ y : ℝ, |y| ≤ 57.45 → ‖F y - (f (y+r):ℂ)‖ ≤ 5e-11 * profile (y-u)) :
    Replaced b e H F f := by
  have hs := h.replace hH (f:=fun y => f (y+r)) he
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hs ht).trans_eq (by norm_num))

theorem Frame.replace_rows (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hj : V13.Flow.Joined C) (hb : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (ht : Tests p C a r sel A l b e H)
    (hA : ∀ i j, |A i j| ≤ 1.1) (hl : ∀ j, 1.7e-8 ≤ l j) :
    ReplacedRows p C a r sel A l b e H := by
  intro t hw i x hx
  have hu : |val (C i) a x-r| ≤ 45.4 := (h.bounds.support i t hw x hx a h.time).1.le
  obtain ⟨hs,hp⟩ := ht t hw i x hx
  refine ⟨replace_test hb hH hs (u:=val (C i) a x-r) ?_,?_⟩
  · intro y hy
    rw [←h.gradient_real]
    exact h.gradient_change g hm hy hu
  intro j q
  apply replace_test hb hH (hp j q) (u:=val (C i) a x-r)
  intro y hy
  rw [←h.product_real hj]
  exact h.product_change g hm hy (sel j) (Q:=fun k => A k j) (fun k => hA k j) (hl j) i q hu

theorem replace12 (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e) :
    ReplacedRows p (shortTrial k θ w) a θ shortSel (qentry (MovingPanels.twelve k))
      (arcLambda k) b e 125 := by
  exact (frame12 hp hl hr k hv ha).replace_rows (graph12 hl hr k hv ha) (by decide)
    (short_grid hl hr k hv.cap).join g (by norm_num) (actual12 hp hl hr k hv ha g)
    (coeff12 k) (fun j => (le_trans (by norm_num) (sharp12 k j)))

theorem replaceWide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (k : Fin 4)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e) :
    ReplacedRows p (wideTrial θ w) a (θ-phase) longSel (qentry (MovingPanels.thirteen k))
      (wideLambda k) b e 140 := by
  exact (frameWide hp hθ hv ha).replace_rows (graphWide hθ hv ha) (by decide)
    (wide_grid hθ hv.cap).join g (by norm_num) (actualWide hp hθ k hv ha g)
    (coeffWide k) (sharpWide k)

theorem replaceLocal (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e) :
    ReplacedRows p (localTrial θ w) a (θ-phase) longSel (qentry MovingPanels.panel_local_0)
      Common.lam b e 140 := by
  exact (frameLocal hp hθ hv ha).replace_rows (graphLocal hθ hv ha) (by decide)
    (local_grid hθ hv.cap).join g (by norm_num) (actualLocal hp hθ hv ha g)
    coeffLocal sharpLocal

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractMasked
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}

variable {Q : Fin (m+1) → ℝ} {l : ℝ}

def keptTest (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (k : Fin m) (Q : Fin (m+1) → ℝ)
    (l : ℝ) (i : Fin (m+1)) (q : Bool) (u : ℝ) :=
  mask (K i) (testFactor q (partialMean p C a r y K) y u * complexPhi ((y:ℂ)-u) *
    keptRelative p C a r y K k Q l i)

def keptGradient (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (i : Fin (m+1)) (u : ℝ) :=
  mask (K i) (endpointFactor (partialMean p C a r y K) y u * complexPhi ((y:ℂ)-u))

theorem Frame.kept_mean (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) : ‖partialMean p C a r y K‖ ≤ 46 := by
  have he := norm_sub_norm_le (partialMean p C a r y K) (mean p C a r y true)
  rw [norm_sub_rev] at he
  linarith only [he,h.partial_mean hm hy hd,h.precise_mean hy true]

theorem test_diff {s t : ℂ} (hy : |y| ≤ 57.45) (hu : |u| ≤ 45.4) (q : Bool)
    (hd : ‖s-t‖ ≤ 1e-42) :
    ‖testFactor q s y u - testFactor q t y u‖ ≤ 1.04e-40 := by
  have he := (abs_sub y u).trans (add_le_add hy hu)
  refine (detector _ _ y u q).trans ?_
  exact (mul_le_mul hd (add_le_add le_rfl he) (by positivity) (by norm_num)).trans (by norm_num)

theorem phi_le_one (y u : ℝ) : ‖complexPhi ((y:ℂ)-u)‖ ≤ 1 := by
  rw [phi_real_norm,gauss]
  exact mul_le_one₀ (by unfold unitFactor;linarith only [Gap.Lift.normal_high]) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg (y-u)]))

theorem Frame.real_column (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1) (hl : 1.7e-8 ≤ l)
    (i : Fin (m+1)) (hu : |u| ≤ 45.4) :
    ‖relative p C a r y true k Q l i‖ ≤ 2e14 := by
  have he := (abs_sub y u).trans (add_le_add hy hu)
  have hp : Real.exp (0.004*|y-u|) ≤ 2 := by
    refine (Real.exp_le_exp.mpr (by linarith only [he] : 0.004*|y-u| ≤ 0.45)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hs : ‖relative p C a r y true k Q l i‖ ≤ 1e14*Real.exp (0.004*|y-u|) :=
    h.relative_size hm (by norm_num) true k hq (by linarith only [hl]) (by linarith only [hl]) i hu
  linarith only [hs,hp]

theorem Frame.kept_test (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1) (hl : 1.7e-8 ≤ l)
    (i : Fin (m+1)) (q : Bool) (hu : |u| ≤ 45.4) (hu' : K i = false → 26.3 ≤ |y-u|) :
    ‖product p C a r true k Q l i q u y - keptTest p C a r y K k Q l i q u‖ ≤ 1e-24 := by
  let R := relative p C a r y true k Q l i
  let W := keptRelative p C a r y K k Q l i
  let D := testFactor q (mean p C a r y true) y u
  let T := testFactor q (partialMean p C a r y K) y u
  let P := complexPhi ((y:ℂ)-u)
  have hp : ‖P‖ ≤ 1 := phi_le_one _ _
  have hs : ‖R‖ ≤ 2e14 := h.real_column hm hy k hq hl i hu
  have hv {s : ℂ} (hh : ‖s‖ ≤ 46) : ‖testFactor q s y u‖ ≤ 27000 := by
    have hz : |(y:ℂ).im| ≤ 0.083 := by norm_num
    refine (factors (hh.trans (by norm_num)) hz hu q).trans ?_
    rw [Complex.ofReal_re]
    linarith only [(abs_sub y u).trans (add_le_add hy hu)]
  change ‖D * P * R - mask (K i) (T * P * W)‖ ≤ _
  cases hi : K i with
  | false =>
    have hh : ‖P‖ ≤ 1e-145 := (phi_real_norm y u).trans_le (gaussian_drop (hu' hi)).2.le
    have ht : ‖D‖ ≤ 27000 := hv ((h.precise_mean hy true).trans (by norm_num))
    simp only [mask,Bool.false_eq_true,if_false,sub_zero,norm_mul]
    exact (mul_le_mul (mul_le_mul ht hh (norm_nonneg _) (by norm_num))
      hs (norm_nonneg _) (by norm_num)).trans (by norm_num)
  | true =>
    have ht : ‖T‖ ≤ 27000 := hv (h.kept_mean hm hy hd)
    have he : ‖D-T‖ ≤ 1.04e-40 := test_diff hy hu q (h.partial_mean hm hy hd).le
    have hw : ‖R-W‖ ≤ 1e-30 := (h.kept_relative hm hy hd k hq hl i).le
    rw [mask,if_pos rfl,show D*P*R-T*P*W = T*P*(R-W)+(D-T)*P*R by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact (add_le_add (mul_le_mul (mul_le_mul ht hp (norm_nonneg _) (by norm_num))
      hw (norm_nonneg _) (by norm_num)) (mul_le_mul
        (mul_le_mul he hp (norm_nonneg _) (by norm_num)) hs (norm_nonneg _) (by norm_num))).trans
          (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractLost
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}


theorem endpoint_diff {s t : ℂ} (hy : |y| ≤ 57.45) (hu : |u| ≤ 45.4)
    (hs : ‖s‖ ≤ 46) (ht : ‖t‖ ≤ 46) (hd : ‖s-t‖ ≤ 1e-42) :
    ‖endpointFactor s y u - endpointFactor t y u‖ ≤ 1e-38 := by
  have hu' : ‖(u:ℂ)‖ ≤ 45.4 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu
  have he : ‖((u:ℂ)-s)+((u:ℂ)-t)‖ ≤ 184 :=
    (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hu' hs))
      ((norm_sub_le _ _).trans (add_le_add hu' ht))).trans (by norm_num))
  rw [show endpointFactor s y u - endpointFactor t y u =
    (t-s)*(1+(((u:ℂ)-s)+((u:ℂ)-t))*((y:ℂ)-u)/2) by unfold endpointFactor;ring]
  rw [norm_mul,norm_sub_rev t s]
  refine (mul_le_mul hd (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  have hh := mul_le_mul he ((abs_sub y u).trans (add_le_add hy hu))
    (abs_nonneg _) (by norm_num)
  linarith only [hh]

theorem Frame.kept_gradient (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (i : Fin (m+1)) (hu : |u| ≤ 45.4)
    (hu' : K i = false → 26.3 ≤ |y-u|) :
    ‖gradient p C a r true u y - keptGradient p C a r y K i u‖ ≤ 1e-24 := by
  rw [gradient,keptGradient]
  cases hi : K i with
  | false =>
    have he := (phi_real_norm y u).trans_le (gaussian_drop (hu' hi)).2.le
    have hs : ‖endpointFactor (mean p C a r y true) y u‖ ≤ 27000000 := by
      refine (endpoint ((h.precise_mean hy true).trans (by norm_num)) (by norm_num) hu).trans ?_
      rw [Complex.ofReal_re]
      linarith only [(abs_sub y u).trans (add_le_add hy hu)]
    simp only [mask,Bool.false_eq_true,if_false,sub_zero,norm_mul]
    exact (mul_le_mul hs he (norm_nonneg _) (by norm_num)).trans (by norm_num)
  | true =>
    rw [mask,if_pos rfl,←sub_mul,norm_mul]
    exact (mul_le_mul (endpoint_diff hy hu ((h.precise_mean hy true).trans (by norm_num))
      (h.kept_mean hm hy hd) (h.partial_mean hm hy hd).le) (phi_le_one _ _)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractPruned
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}


def clipped (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (F : ℝ → ℂ) (x : ℝ) :=
  (Logistic.jac b e x).re * (F x).re

def Pruned (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (F : ℝ → ℂ) (f : ℝ → ℝ) :=
  |observation (clipped b e F) H - ∫ y, f y| < 2.04e-8

def PrunedRows (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    Pruned b e H (fun s => keptGradient p C a r (realY b e s) (K s) i (val (C i) a x-r))
      (gradientIntegrand p C a (val (C i) a x)) ∧
    ∀ (j : Fin n) (q : Bool),
      Pruned b e H (fun s => keptTest p C a r (realY b e s) (K s)
        (sel j) (fun k => A k j) (l j) i q (val (C i) a x-r))
        (observationIntegrand p C a (column sel A l j) i q (val (C i) a x))

variable [NeZero d]

theorem cost {G : ℝ → ℂ} (h : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (he : ∀ x : ℝ, |realY b e x| ≤ 57.45 → ‖F (realY b e x) - G x‖ ≤ 1e-24) :
    |observation (sample b e (fun y => (F y).re)) H - observation (clipped b e G) H| < 1e-18 := by
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hn : (mesh H).card = 114*H+1 := by rw [mesh,Int.card_Icc];omega
  rw [observation,observation,←sub_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp,
    ←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (Finset.sum_le_sum (g:=fun _ => (2e-24:ℝ)) ?_).trans_lt ?_
  · intro i hi
    have hj := (Complex.abs_re_le_norm _).trans
      (h.jacobian (by norm_num [Logistic.band] : (place H i:ℂ) ∈ Logistic.band)).2.2.le
    have hh := (Complex.abs_re_le_norm _).trans (he _ (h.inside_real hH hi))
    rw [Complex.sub_re] at hh
    rw [sample,clipped,←mul_sub,abs_mul]
    exact (mul_le_mul hj hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [Finset.sum_const,hn,nsmul_eq_mul]
  push_cast
  linarith only [hH]

theorem prune {G : ℝ → ℂ} (h : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (ht : Replaced b e H F f)
    (he : ∀ x : ℝ, |realY b e x| ≤ 57.45 → ‖F (realY b e x) - G x‖ ≤ 1e-24) :
    Pruned b e H G f := by
  have hs := cost h hH he
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hs ht).trans_le (by norm_num))

theorem Frame.prune_rows (h : Frame p C r a) (hm : m ≤ 12)
    (hb : Logistic.Admissible b e) (hH : 125 ≤ (H:ℝ))
    (ht : ReplacedRows p C a r sel A l b e H)
    (hA : ∀ i j, |A i j| ≤ 1.1) (hl : ∀ j, 1.7e-8 ≤ l j)
    (hd : ∀ s, Distant C a r (realY b e s) (K s)) :
    PrunedRows p C a r sel A l b e H K := by
  intro t hw i x hx
  have hu : |val (C i) a x-r| ≤ 45.4 := (h.bounds.support i t hw x hx a h.time).1.le
  obtain ⟨hs,hp⟩ := ht t hw i x hx
  refine ⟨prune hb hH hs ?_,?_⟩
  · intro s hy
    exact h.kept_gradient hm hy (hd s) i hu (fun hi => hd s i hi t hw x hx)
  intro j q
  apply prune hb hH (hp j q)
  intro s hy
  exact h.kept_test hm hy (hd s) (sel j) (Q:=fun k => A k j) (fun k => hA k j)
    (hl j) i q hu (fun hi => hd s i hi t hw x hx)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractDerivative
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Pace
open Central Parameters V13.Flow Zone Trial Matrix.Translate
set_option maxRecDepth 26000
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {α : Type} {x y z t : ℝ} {a b : Axis} {u : α → ℝ}
    {v : α → ℕ} {D k : ℕ} {C : List α}


theorem sharp (hy : 1 ≤ y) (hx : |x| ≤ y) (k : ℕ) :
    |aux k x| ≤ (k:ℝ)*cheb (k-1) y := by
  induction k using Nat.twoStepInduction with
  | zero => simp [aux]
  | one => simp [aux,cheb]
  | more k h₀ _ =>
    have hh : aux (k+2) x = aux k x + 2*cheb (k+1) x := by
      rw [aux,aux_identity];ring
    rw [hh,show k+2-1=k+1 by omega]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    have hm : Monotone (fun n => cheb n y) :=
      monotone_nat_of_le_succ (fun n => (cheb_progress hy n).2)
    have ht := mul_le_mul_of_nonneg_left
      (show cheb (k-1) y ≤ cheb (k+1) y from hm (by omega)) (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [h₀,ht,cheb_majorant hy hx (k+1)]

def rate (x : ℝ) (u : α → ℝ) (k : ℕ) : List α → ℝ
  | [] => 0
  | c::cs => k*aux k x*u c + rate x u (k+1) cs

def fee (a : Axis) (v : α → ℕ) (k : ℕ) : List α → ℕ
  | [] => 0
  | c::cs => k*k*a.weight (k-1)*v c + fee a v (k+1) cs

theorem differential (k : ℕ) (u : α → ℝ) (C : List α) (x : ℝ) :
    HasDerivAt (fun t => evaluate t u k C) (rate x u k C) x := by
  induction C generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons c C ih => exact ((cheb_derivative k x).mul_const (u c)).add (ih (k+1))

theorem rate_bound (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |x| ≤ a.value)
    (hc : ∀ c ∈ C, |u c| ≤ (v c:ℝ)/(D:ℝ)) (hn : C.length+k ≤ a.depth+1) :
    |rate x u k C| ≤ (fee a v k C:ℝ)/((a.scale*D:ℕ):ℝ) := by
  induction C generalizing k with
  | nil => simp [rate,fee]
  | cons c C ih =>
    simp only [List.length_cons] at hn
    rw [rate,fee,Nat.cast_add,add_div]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih (k:=k+1) (fun r hr => hc r (List.mem_cons_of_mem _ hr)) (by omega))
    have hi := Axis.bound hd ha (x:=a.value) (by rw [abs_of_nonneg (zero_le_one.trans ha)])
      (k:=k-1) (by omega)
    rw [abs_of_nonneg (zero_le_one.trans (cheb_progress ha (k-1)).1)] at hi
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hu := (sharp ha hx k).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k))
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
      (hc c List.mem_cons_self) (abs_nonneg _) (by positivity)).trans_eq
    push_cast
    ring

theorem nested (k : ℕ) (C : Outer.Polynomial) (x z : ℝ) :
    HasDerivAt (fun t => evaluate z (evaluate t ordinate 0) k C)
      (evaluate z (fun c => rate x ordinate 0 c) k C) x := by
  induction C generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons c C ih =>
    exact ((differential 0 ordinate c x).const_mul (cheb k z)).add (ih (k+1))

end Wits.Gaussian.V14.Outer.Debit.Moving.Pace

end
end

-- V14NewGramAbstractPace
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Pace
open Central Parameters V13.Flow Zone Trial Matrix.Translate
set_option maxRecDepth 26000
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {α : Type} {x y z t : ℝ} {a b : Axis} {u : α → ℝ}
    {v : α → ℕ} {D k : ℕ} {C : List α}


variable {m : ℕ} {R L : List ℤ} {P : Outer.Polynomial} {q : ℝ}

def translated (R : List ℤ) (P : Outer.Polynomial) :=
  minus (P.headD []) R :: P.tail

theorem translate_eq (R : List ℤ) (P : Outer.Polynomial) (t z : ℝ) :
    Outer.trial (translated R P) t z = Outer.trial P t z - curve R t := by
  have hh := center_sub P t z
  rw [Outer.trial,translated,evaluate,cheb,one_mul]
  change curve (minus (P.headD []) R) t + _ = _
  rw [curve_minus]
  change Outer.center P t - curve R t + _ = _
  linarith only [hh]

def cutCheck (a : Axis) (m : ℕ) (L : List ℤ) :=
  decide (L.length ≤ a.depth+1 ∧ fee a Int.natAbs 0 L * m < 13400 * (a.scale*scale))

def phaseCheck (a : Axis) (m : ℕ) (R : List ℤ) (P : Outer.Polynomial) :=
  let T := translated R P
  decide (T.length ≤ endA.depth+1 ∧ (∀ c ∈ T, c.length ≤ a.depth+1) ∧
    summed endA (fee a Int.natAbs 0) 0 T * m < 3900 * (endA.scale*(a.scale*scale)))

theorem cut_rate (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |x| ≤ a.value)
    (hq : |q| ≤ (m:ℝ)/10000) (hc : cutCheck a m L = true) :
    |rate x ordinate 0 L * q| < 1.34 := by
  simp only [cutCheck,decide_eq_true_eq] at hc
  have hp : 0 < a.scale*scale := by unfold Axis.scale scale; positivity
  rw [abs_mul]
  refine (mul_le_mul (rate_bound hd ha hx (k:=0) (C:=L)
    (u:=ordinate) (fun c _ => ordinate_le c) hc.1) hq (abs_nonneg _) (by positivity)).trans_lt ?_
  rw [div_mul_div_comm,div_lt_iff₀ (by positivity)]
  have he : (fee a Int.natAbs 0 L:ℝ)*m < 13400*((a.scale*scale:ℕ):ℝ) := by exact_mod_cast hc.2
  linarith only [he]

theorem signal_rate (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |x| ≤ a.value)
    (hq : |q| ≤ (m:ℝ)/10000) (hc : phaseCheck a m R P = true) (hz : |z| ≤ 1) :
    |evaluate z (fun c => rate x ordinate 0 c) 0 (translated R P) * q| < 0.39 := by
  simp only [phaseCheck,decide_eq_true_eq] at hc
  obtain ⟨hn,hc,ht⟩ := hc
  have hp : 0 < endA.scale*(a.scale*scale) := by
    unfold Axis.scale scale endA
    positivity
  have he (c) (hr : c ∈ translated R P) :
      |rate x ordinate 0 c| ≤ (fee a Int.natAbs 0 c:ℝ)/((a.scale*scale:ℕ):ℝ) :=
    rate_bound hd ha hx (fun t _ => ordinate_le t) (hc c hr)
  rw [abs_mul]
  refine (mul_le_mul (evaluate_bound (a:=endA) (k:=0) (by decide)
    (by norm_num [endA,Axis.value]) (show |z| ≤ endA.value by simpa [endA,Axis.value] using hz)
    he hn) hq (abs_nonneg _) (by positivity)).trans_lt ?_
  rw [div_mul_div_comm,div_lt_iff₀ (by positivity)]
  have hh : (summed endA (fee a Int.natAbs 0) 0 (translated R P):ℝ)*m <
      3900*((endA.scale*(a.scale*scale):ℕ):ℝ) := by exact_mod_cast ht
  linarith only [hh]

def Slow (f : ℝ → ℝ) (x L : ℝ) := ∃ v : ℝ, HasDerivAt f v x ∧ |v| < L

theorem cut_slow {A : ℝ → ℝ} (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |A x| ≤ a.value)
    (he : HasDerivAt A q x) (hq : |q| ≤ (m:ℝ)/10000) (hc : cutCheck a m L = true) :
    Slow (fun s => curve L (A s)) x 1.34 :=
  ⟨_,(differential 0 ordinate L _).comp x he,cut_rate hd ha hx hq hc⟩

theorem signal_slow {A : ℝ → ℝ} (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |A x| ≤ a.value)
    (he : HasDerivAt A q x) (hq : |q| ≤ (m:ℝ)/10000) (hc : phaseCheck a m R P = true)
    (hz : |z| ≤ 1) :
    Slow (fun s => Outer.trial P (A s) z - curve R (A s)) x 0.39 := by
  simp_rw [←translate_eq]
  exact ⟨_,(nested 0 (translated R P) _ z).comp x he,signal_rate hd ha hx hq hc hz⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Pace

end
end

-- V14NewGramAbstractCertified
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Pace
open Central Parameters V13.Flow Zone Trial Matrix.Translate
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {α : Type} {x y z t : ℝ} {a b : Axis} {u : α → ℝ}
    {v : α → ℕ} {D k : ℕ} {C : List α}


variable {θ : ℝ}

theorem fast12 : ∀ i, phaseCheck phaseA 6071 r12 (Arc.cells i) = true := by decide +kernel
theorem fastWide : ∀ i, phaseCheck phaseB 62500 rWide (Wide13.cells i) = true := by decide +kernel
theorem fastLocal : ∀ i, phaseCheck phaseB 2500000 rLocal (Local13.cells i) = true := by decide +kernel

theorem slow12 (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (i : Fin 12) (hz : |z| ≤ 1) :
    Slow (fun s => Outer.trial (Arc.cells i) (Arc.argument s) z - s) θ 0.39 := by
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  have he := signal_slow (by decide) (by norm_num [phaseA,Axis.value]) ht (Arc.rate θ)
    (by rw [abs_of_pos (by positivity)];norm_num) (fast12 i) hz
  simpa only [shift12] using he

theorem slowWide (hθ : |θ-phase| ≤ 0.12) (i : Fin 13) (hz : |z| ≤ 1) :
    Slow (fun s => Outer.trial (Wide13.cells i) (Wide13.argument s) z - (s-phase)) θ 0.39 := by
  have ht : |Wide13.argument θ| ≤ phaseB.value := by
    change |(θ-phase)/0.16| ≤ _
    norm_num [phaseB,Axis.value,abs_le]
    constructor <;> linarith only [(abs_le.mp hθ).1,(abs_le.mp hθ).2]
  have he := signal_slow (by decide) (by norm_num [phaseB,Axis.value]) ht (Wide13.rate θ)
    (by rw [abs_of_pos (by positivity)];norm_num) (fastWide i) hz
  simpa only [shiftWide] using he

theorem slowLocal (hθ : |θ-phase| ≤ 0.002) (i : Fin 13) (hz : |z| ≤ 1) :
    Slow (fun s => Outer.trial (Local13.cells i) (Local13.argument s) z - (s-phase)) θ 0.39 := by
  have ht : |Local13.argument θ| ≤ phaseB.value :=
    (small_argument (hθ.trans (by norm_num))).trans (by norm_num [phaseB,Axis.value])
  have he := signal_slow (by decide) (by norm_num [phaseB,Axis.value]) ht (Local13.rate θ)
    (by rw [abs_of_pos (by positivity)];norm_num) (fastLocal i) hz
  simpa only [shiftLocal] using he

end Wits.Gaussian.V14.Outer.Debit.Moving.Pace

end
end

-- V14NewGramAbstractDecision
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}

variable {t θ' : ℝ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ}

def representative (c : Cell) (r : ℝ) :=
  RealCell c r 0 (mapped (left c 0) (right c 0) (ruleNode 24))

theorem nominal {z : ℝ} (h : 0 < c.r - c.l) :
    coordinate c (mapped (left c 0) (right c 0) z) = z := by
  unfold coordinate mapped span left right cut
  simp only [zero_mul,add_zero]
  field_simp
  ring

theorem Frame.approach (h : Frame p C r a) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :
    |RealCell (C i) r a x - representative (C i) r| < 0.75 := by
  obtain ⟨j,hj⟩ := h.bounds.variation
  have ht₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hh := hj i 0 ht₀ _ (node_inside (h.envelope.width.moved ht₀ i).1 24) 0
  rw [zero_mul,add_zero] at hh
  change |representative (C i) r - j i| < _ at hh
  have he := hj i t ht x hx a
  obtain ⟨ha,hb⟩ := abs_lt.mp he
  obtain ⟨hu,hv⟩ := abs_lt.mp hh
  obtain ⟨hm,hn⟩ := abs_le.mp (h.envelope.travel h.time i)
  rw [abs_lt]
  constructor <;> linarith only [ha,hb,hu,hv,hm,hn]

def Predictor (N : Fin (m+1) → ℝ → ℝ) (θ₀ : ℝ) (M : Fin (m+1) → ℝ) :=
  ∀ i, |M i-N i θ₀| ≤ 1e-6

def Selection (M : Fin (m+1) → ℝ) (K : ℝ → Fin (m+1) → Bool) :=
  ∀ x i, K x i = false → 27.59999 ≤ |x - M i|

theorem phase_span {L R : ℝ} {f : ℝ → ℝ} (hs : ∀ x ∈ Icc L R, Pace.Slow f x 0.39)
    (h : θ ∈ Icc L R) (h' : θ' ∈ Icc L R) (hw : |θ-θ'| ≤ 0.0525) :
    |f θ-f θ'| ≤ 0.39*0.0525 := by
  have hd : ∀ x ∈ Icc L R, DifferentiableAt ℝ f x := fun x hx =>
    (hs x hx).choose_spec.1.differentiableAt
  have hr : ∀ x ∈ Icc L R, ‖deriv f x‖ ≤ 0.39 := by
    intro x hx
    obtain ⟨v,hv,hm⟩ := hs x hx
    rw [hv.deriv,Real.norm_eq_abs]
    exact hm.le
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le hd hr (convex_Icc _ _) h' h
  simp only [Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hw (by norm_num))

theorem Frame.separate (h : Frame p C r a) (hb : Logistic.Admissible b e)
    {N : Fin (m+1) → ℝ → ℝ} {M : Fin (m+1) → ℝ} {K : ℝ → Fin (m+1) → Bool}
    {L R : ℝ} (hs : ∀ i x, x ∈ Icc L R → Pace.Slow (N i) x 0.39)
    (hh : θ ∈ Icc L R) (h' : θ' ∈ Icc L R) (hw : |θ-θ'| ≤ 0.0525)
    (he : ∀ i, representative (C i) r = N i θ) (hm : Predictor N θ' M)
    (hk : Selection M K) (x : ℝ) :
    Distant C a r (Logistic.realY b e x) (K x) := by
  intro i hi t ht z hz
  have h₁ := Logistic.shifted hb.spaced hb.small x
  have h₂ := h.approach ht hz
  rw [he] at h₂
  have h₃ := phase_span (hs i) hh h' hw
  have h₄ := hm i
  have h₅ := hk x i hi
  have h₆ := abs_sub_le x (Logistic.realY b e x) (M i)
  rw [abs_sub_comm x (Logistic.realY b e x)] at h₆
  have h₇ := abs_sub_le (Logistic.realY b e x) (RealCell (C i) r a z) (M i)
  have h₈ := abs_sub_le (RealCell (C i) r a z) (N i θ) (M i)
  have h₉ := abs_sub_le (N i θ) (N i θ') (M i)
  rw [abs_sub_comm (N i θ') (M i)] at h₉
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractPanorama
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}

variable {θ' : ℝ}

def node12 (i : Fin 12) (s : ℝ) :=
  Outer.trial (Arc.cells i) (Arc.argument s) (ruleNode 24) - s

def nodeWide (i : Fin 13) (s : ℝ) :=
  Outer.trial (Wide13.cells i) (Wide13.argument s) (ruleNode 24) - (s-phase)

def nodeLocal (i : Fin 13) (s : ℝ) :=
  Outer.trial (Local13.cells i) (Local13.argument s) (ruleNode 24) - (s-phase)

theorem Frame.represents (h : Frame p C r a) {P : Outer.Polynomial} {s : ℝ} (i : Fin (m+1))
    (he : ∀ x, (C i).u x = Outer.trial P s (coordinate (C i) x)) :
    representative (C i) r = Outer.trial P s (ruleNode 24)-r := by
  have hu := h.envelope.distance i
  rw [representative,RealCell,val,zero_mul,add_zero,he,nominal (by linarith only [hu])]

theorem interval {u θ : ℝ} : θ ∈ Icc (phase-u) (phase+u) ↔ |θ-phase| ≤ u := by
  rw [mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

variable [NeZero d]

theorem pruned12 (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e)
    {M : Fin 12 → ℝ} {K : ℝ → Fin 12 → Bool}
    (h' : θ' ∈ Icc (0:ℝ) 3.355) (hw : |θ-θ'| ≤ 0.0525)
    (hm : Predictor node12 θ' M) (hk : Selection M K) :
    PrunedRows p (shortTrial k θ w) a θ shortSel (qentry (MovingPanels.twelve k))
      (arcLambda k) b e 125 K := by
  have h := frame12 hp hl hr k hv ha
  have hd := h.separate g (N:=node12)
    (fun i t ht => Pace.slow12 ht.1 ht.2 i (nodes 24).2.le)
    (show θ ∈ Icc (0:ℝ) 3.355 from ⟨hl,hr⟩) h' hw
    (fun i => h.represents (P:=Arc.cells i) (s:=Arc.argument θ) i (fun _ => rfl)) hm hk
  exact h.prune_rows (by decide) g (by norm_num) (replace12 hp hl hr k hv ha g)
    (coeff12 k) (fun j => (le_trans (by norm_num) (sharp12 k j))) hd

theorem prunedWide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (k : Fin 4)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e)
    {M : Fin 13 → ℝ} {K : ℝ → Fin 13 → Bool}
    (h' : |θ'-phase| ≤ 0.12) (hw : |θ-θ'| ≤ 0.0525)
    (hm : Predictor nodeWide θ' M) (hk : Selection M K) :
    PrunedRows p (wideTrial θ w) a (θ-phase) longSel (qentry (MovingPanels.thirteen k))
      (wideLambda k) b e 140 K := by
  have h := frameWide hp hθ hv ha
  have hd := h.separate g (N:=nodeWide)
    (fun i t ht => Pace.slowWide (interval.mp ht) i (nodes 24).2.le)
    (interval.mpr hθ) (interval.mpr h') hw
    (fun i => h.represents (P:=Wide13.cells i) (s:=Wide13.argument θ) i (fun _ => rfl)) hm hk
  exact h.prune_rows (by decide) g (by norm_num) (replaceWide hp hθ k hv ha g)
    (coeffWide k) (sharpWide k) hd

theorem prunedLocal (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Logistic.Admissible b e)
    {M : Fin 13 → ℝ} {K : ℝ → Fin 13 → Bool}
    (h' : |θ'-phase| ≤ 0.002)
    (hm : Predictor nodeLocal θ' M) (hk : Selection M K) :
    PrunedRows p (localTrial θ w) a (θ-phase) longSel (qentry MovingPanels.panel_local_0)
      Common.lam b e 140 K := by
  have h := frameLocal hp hθ hv ha
  have hw : |θ-θ'| ≤ 0.0525 := (abs_sub_le θ phase θ').trans
    ((add_le_add hθ (show |phase-θ'| ≤ 0.002 by rwa [abs_sub_comm])).trans (by norm_num))
  have hd := h.separate g (N:=nodeLocal)
    (fun i t ht => Pace.slowLocal (interval.mp ht) i (nodes 24).2.le)
    (interval.mpr hθ) (interval.mpr h') hw
    (fun i => h.represents (P:=Local13.cells i) (s:=Local13.argument θ) i (fun _ => rfl)) hm hk
  exact h.prune_rows (by decide) g (by norm_num) (replaceLocal hp hθ hv ha g)
    coeffLocal sharpLocal hd

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractValues
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}
variable {t : ℝ}


def allowance : ℝ := 6e-7

def testSum (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (q : Bool) (j : Fin n) (i : Fin (m+1)) (x : ℝ) :=
  observation (clipped b e (fun s => keptTest p C a r (realY b e s) (K s)
    (sel j) (fun k => A k j) (l j) i q (val (C i) a x-r))) H

def sumSlope (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (i : Fin (m+1)) (x : ℝ) :=
  0.04*(val (C i) a x-x) +
    observation (clipped b e (fun s => keptGradient p C a r (realY b e s) (K s)
      i (val (C i) a x-r))) H

def sumG (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (j : Fin n) (i : Fin (m+1)) (x : ℝ) :=
  0.04 * (A i j/l j) - testSum p C a r sel A l b e H K true j i x

def sumPrice (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (j : Fin n) (i : Fin (m+1)) (x : ℝ) :=
  0.04 * (val (C i) a x-x) * (A i j/l j) - testSum p C a r sel A l b e H K false j i x

theorem PrunedRows.slope_ok (h : PrunedRows p C a r sel A l b e H K)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :
    |rowSlope 0.04 (postAt C (dens p) a) x (val (C i) a x) -
      sumSlope p C a r b e H K i x| ≤ allowance := by
  rw [rowSlope,sumSlope,add_sub_add_left_eq_sub,abs_sub_comm]
  exact le_trans (show _ < (2.04e-8:ℝ) from (h t ht i x hx).1).le (by norm_num [allowance])

theorem PrunedRows.g_ok (h : PrunedRows p C a r sel A l b e H K)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) (j : Fin n) :
    |gcol p C sel A l a j i x - sumG p C a r sel A l b e H K j i x| ≤ allowance := by
  let f := observationIntegrand p C a (column sel A l j) i true (val (C i) a x)
  have he : (∫ z, rD C (dens p) a (column sel A l j) i (val (C i) a x) z) =
      ∫ y, f y := integral_add_left_eq_self f (val (C i) a x)
  rw [gcol,slopeRate,he,sumG]
  change |0.04*(A i j/l j) - (∫ y, f y) -
    (0.04*(A i j/l j) - testSum p C a r sel A l b e H K true j i x)| ≤ allowance
  rw [sub_sub_sub_cancel_left]
  exact le_trans (show _ < (2.04e-8:ℝ) from (h t ht i x hx).2 j true).le (by norm_num [allowance])

theorem PrunedRows.price_ok (h : PrunedRows p C a r sel A l b e H K)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) (j : Fin n) :
    |priceRate C (dens p) 0.04 a (column sel A l j) i x -
      sumPrice p C a r sel A l b e H K j i x| ≤ allowance := by
  let f := observationIntegrand p C a (column sel A l j) i false (val (C i) a x)
  have he : (∫ z, rE C (dens p) a (column sel A l j) i (val (C i) a x) z) =
      ∫ y, f y := integral_add_left_eq_self f (val (C i) a x)
  rw [V13.Flow.priceRate,he,sumPrice]
  change |0.04*(val (C i) a x-x)*(A i j/l j) - (∫ y, f y) -
    (0.04*(val (C i) a x-x)*(A i j/l j) -
      testSum p C a r sel A l b e H K false j i x)| ≤ allowance
  rw [sub_sub_sub_cancel_left]
  exact le_trans (show _ < (2.04e-8:ℝ) from (h t ht i x hx).2 j false).le (by norm_num [allowance])

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractJump
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}
variable {t : ℝ}


def sumJump (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (j : Fin n) (k : Fin m) :=
  let i := k.castSucc
  let z := k.succ
  let x := left (C z) a
  let w := column sel A l j
  0.04*(val (C z) a x-val (C i) a x)*w.2 k +
    sumPrice p C a r sel A l b e H K j i x - sumPrice p C a r sel A l b e H K j z x +
    w.2 k*(sumSlope p C a r b e H K i x*deriv (C i).u x -
      sumSlope p C a r b e H K z x*deriv (C z).u x)

def jumpError (C : Fin (m+1) → Cell) (a : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (j : Fin n) (k : Fin m) :=
  let x := left (C k.succ) a
  2 * allowance + |(column sel A l j).2 k| * (allowance * |deriv (C k.castSucc).u x| +
      allowance * |deriv (C k.succ).u x|)

theorem price_diff {v w f g F G h j H J u z : ℝ} (hf : |f-F| ≤ allowance)
    (hg : |g-G| ≤ allowance) (hh : |h-H| ≤ allowance) (hj : |j-J| ≤ allowance) :
    |v+f-g+w*(h*u-j*z) - (v+F-G+w*(H*u-J*z))| ≤
      2*allowance + |w| * (allowance*|u|+allowance*|z|) := by
  rw [show v+f-g+w*(h*u-j*z) - (v+F-G+w*(H*u-J*z)) =
      ((f-F)-(g-G)) + w*((h-H)*u-(j-J)*z) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · linarith only [hf,hg]
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hj (abs_nonneg _))

theorem PrunedRows.jump_ok (h : PrunedRows p C a r sel A l b e H K)
    (hs : V13.Flow.Joined C) (hw : Trial.Widths C) (ha : a ∈ Icc (0:ℝ) 1)
    (j : Fin n) (k : Fin m) :
    |bcol p C sel A l a j k - sumJump p C a r sel A l b e H K j k| ≤
      jumpError C a sel A l j k := by
  have hl : left (C k.succ) a ∈ Icc (left (C k.castSucc) a) (right (C k.castSucc) a) := by
    rw [←common_cut hs]
    exact right_mem_Icc.mpr (hw.moved ha k.castSucc).1.le
  have hr := left_mem_Icc.mpr (hw.moved ha k.succ).1.le
  unfold bcol jumpRate sumJump jumpError
  exact price_diff (h.price_ok ha hl j) (h.price_ok ha hr j)
    (h.slope_ok ha hl) (h.slope_ok ha hr)

def finiteCuts (p : Parameters) (C : Fin (m+1) → Cell) (t a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) (K : ℝ → Fin (m+1) → Bool)
    (R : Fin n → Fin n → ℝ) :=
  ∀ i j, let w := dens p (left (C (sel i).succ) t)/l i
         let mid := w * sumJump p C a r sel A l b e H K j (sel i)
         let rad := |w| * jumpError C a sel A l j (sel i)
         if i = j then R i j ≤ mid - rad else |mid| + rad ≤ R i j

theorem PrunedRows.cuts (h : PrunedRows p C a r sel A l b e H K)
    (hs : V13.Flow.Joined C) (hw : Trial.Widths C) (ha : a ∈ Icc (0:ℝ) 1)
    {R : Fin n → Fin n → ℝ} (hc : finiteCuts p C t a r sel A l b e H K R) :
    Cuts (boundary p C sel A l t a) R := by
  intro i j
  let w := dens p (left (C (sel i).succ) t)/l i
  have he := mul_le_mul_of_nonneg_left (h.jump_ok hs hw ha j (sel i)) (abs_nonneg w)
  rw [←abs_mul,mul_sub] at he
  specialize hc i j
  simp only [boundary]
  dsimp only at hc
  by_cases hh : i = j
  · rw [if_pos hh] at hc ⊢
    unfold w at he
    linarith only [hc,(abs_le.mp he).1]
  rw [if_neg hh] at hc ⊢
  refine le_trans ?_ hc
  have hu := abs_add_le (w * sumJump p C a r sel A l b e H K j (sel i))
    (w*bcol p C sel A l a j (sel i) - w * sumJump p C a r sel A l b e H K j (sel i))
  rw [add_comm,sub_add_cancel] at hu
  exact hu.trans (add_le_add le_rfl he)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractTable
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}
variable {t : ℝ}

variable {P : MovingPanels.Panel} {N : Fin (m+1) → ℝ → ℝ} {θ₀ : ℝ}

/-- The midpoint and radius data for the finite bulk sums, including
    the observation allowance in the reported radius. -/
def bulkFits (S : Samples n ((m+1)*48)) (w : Site m → ℝ) (g : Site m → Fin n → ℝ) :=
  ∀ k, 0 ≤ S.mass k ∧ |w k - S.mass k| ≤ S.dev k ∧
    ∀ j, |g k j - S.mid k j| + allowance ≤ S.radius k j

theorem PrunedRows.fits (h : PrunedRows p C a r sel A l b e H K)
    (hw : Trial.Widths C) (ht : t ∈ Icc (0:ℝ) 1)
    {S : Samples n ((m+1)*48)}
    (hf : bulkFits S (mass p C t) (samples C t (sumG p C a r sel A l b e H K))) :
    Fits S (mass p C t) (samples C t (gcol p C sel A l a)) := by
  intro k
  refine ⟨(hf k).1,(hf k).2.1,?_⟩
  intro j
  have hi := node_inside (hw.moved ht (ix k).1).1 (ix k).2
  have he : |samples C t (gcol p C sel A l a) k j -
      samples C t (sumG p C a r sel A l b e H K) k j| ≤ allowance :=
    h.g_ok ht hi j
  have hh := (hf k).2.2 j
  rw [add_comm] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add he le_rfl).trans hh)

/-- All numerical premises concern only finite sums, the actual polynomial
    endpoint derivatives, and inequalities on numerical data. -/
def Table (p : Parameters) (P : MovingPanels.Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → Cell) (r : ℝ)
    (N : Fin (m+1) → ℝ → ℝ) (θ₀ : ℝ) (d H : ℕ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
    let A : Fin (m+1) → Fin n → ℝ := qentry P
    ∃ (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (M : Fin (m+1) → ℝ)
      (K : ℝ → Fin (m+1) → Bool) (S : Samples n ((m+1)*48)) (R : Fin n → Fin n → ℝ),
      Logistic.Admissible b e ∧ Predictor N θ₀ M ∧ Selection M K ∧
      S.lift = samples C t (qcol A l) ∧
      bulkFits S (mass p C t) (samples C t (sumG p C a r sel A l b e H K)) ∧
      finiteCuts p C t a r sel A l b e H K R ∧ Recorded P S R

theorem Table.covers (h : Table p P l sel C r N θ₀ d H) (hs : V13.Flow.Joined C)
    (hw : Trial.Widths C)
    (hr : ∀ a ∈ Icc (0:ℝ) 1, ∀ (b : Fin d → ℝ) (e : Fin (d+1) → ℝ)
      (M : Fin (m+1) → ℝ) (K : ℝ → Fin (m+1) → Bool),
      Logistic.Admissible b e → Predictor N θ₀ M → Selection M K →
      PrunedRows p C a r sel (qentry P) l b e H K) :
    Coverage p P l sel C := by
  intro t ht a ha
  obtain ⟨b,e,M,K,S,R,hb,hm,hk,he,hf,hc,hp⟩ := h t ht a ha
  have hd := hr a ha b e M K hb hm hk
  exact ⟨S,R,he,hd.fits hw ht hf,hd.cuts hs hw ha hc,hp⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractConsequences
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open Logistic
variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {d H : ℕ} {b : Fin d → ℝ} {e : Fin (d+1) → ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    {K : ℝ → Fin (m+1) → Bool}
variable {t : ℝ}


def mid12 (k : Fin 32) : ℝ := (k.val+0.5)*3.355/32
def midWide (k : Fin 4) : ℝ := phase-0.12+(k.val+0.5)*0.06

theorem Table.twelve {v : Fin 8 → ℝ} (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    (h : Table p (MovingPanels.twelve k) (arcLambda k) shortSel (shortTrial k θ v)
      θ node12 (mid12 k) 10 125) :
    Price p 44 (shortCuts θ) v shortSel (shortTrial k θ v) 0.020 0.063 0.008 1.35 := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have hh : mid12 k ∈ Icc (0:ℝ) 3.355 :=
    short_range k (by unfold mid12;linarith) (by unfold mid12;linarith)
  have hw : |θ-mid12 k| ≤ 0.0525 := by
    rw [abs_le]
    unfold mid12
    constructor <;> linarith only [hl,hr]
  refine Matrix.twelve hp hv k hl hr (h.covers (short_grid ha hb k hv.cap).join
    (short_widths ha hb k hv) ?_)
  intro a ha' b e M K g hm hk
  exact pruned12 hp ha hb k hv ha' g hh hw hm hk

theorem Table.thirteen {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12)
    (hv : Long v) (k : Fin 4) (hl : phase-0.12 + 0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12 + 0.06*(k.val+1))
    (h : Table p (MovingPanels.thirteen k) (wideLambda k) longSel (wideTrial θ v)
      (θ-phase) nodeWide (midWide k) 11 140) :
    Price p 49.4 (wideCuts θ) v longSel (wideTrial θ v) 0.020 0.063 0.008 1.50 := by
  have hh : |midWide k-phase| ≤ 0.12 := by
    have hk : (k.val:ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
    rw [abs_le]
    unfold midWide
    constructor <;> linarith only [hk,Nat.cast_nonneg (α:=ℝ) k.val]
  have hw : |θ-midWide k| ≤ 0.0525 := by
    rw [abs_le]
    unfold midWide
    constructor <;> linarith only [hl,hr]
  refine Matrix.thirteen hp hθ hv k hl hr (h.covers (wide_grid hθ hv.cap).join
    (wide_width hθ hv) ?_)
  intro a ha b e M K g hm hk
  exact prunedWide hp hθ k hv ha g hh hw hm hk

theorem Table.central {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    (hv : Long v)
    (h : Table p MovingPanels.panel_local_0 Common.lam longSel (localTrial θ v)
      (θ-phase) nodeLocal phase 11 140) :
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.020 0.063 0.008 1.50 ∧
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.060 0.085 0.020 1.50 := by
  refine Matrix.central hp hθ hv (h.covers (local_grid hθ hv.cap).join (local_width hθ hv) ?_)
  intro a ha b e M K g hm hk
  exact prunedLocal hp hθ hv ha g (by norm_num) hm hk

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end
end
