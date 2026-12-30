/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP64Fixed
public import WitsBenchmark.CP60Shifts_T
public import WitsBenchmark.KB
public import WitsBenchmark.CP53Columns_T
meta import WitsBenchmark.KB
@[expose] public section

-- V14NewGramAbstractCut
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

/-- The Boolean selects the twelve-cell family. -/
def rate (s : Bool) : ℝ := if s then 0.548 else 0.738
def dc (s : Bool) : ℝ := if s then 1.35 else 1.50

structure Box (s : Bool) (c v : Fin n → ℝ) : Prop where
  count : n ≤ 11
  radius : ∀ i, |c i| ≤ if s then 33 else 41
  speed : ∀ i, |v i| ≤ if s then 0.415 else 0.45

theorem rate_pos (s : Bool) : 0 < rate s := by cases s <;> norm_num [rate]

theorem rate_end (s : Bool) : Real.exp (rate s) < 1+rate s*dc s := by
  cases s
  · change Real.exp 0.738 < 1+(0.738:ℝ)*1.50
    linarith only [Common.exp_endpoint]
  change Real.exp 0.548 < 1+(0.548:ℝ)*1.35
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.226)
  have hh : 1.2515 ≤ Real.exp 0.226 := by linarith only [h]
  have h2 := mul_self_le_mul_self (by norm_num) hh
  rw [show (0.548:ℝ) = 1-(0.226+0.226) by norm_num,Real.exp_sub,
    div_lt_iff₀ (Real.exp_pos _),Real.exp_add]
  linarith only [Real.exp_one_lt_d9,h2]

theorem drift_bound (b : Box s c v) (i : Fin n) :
    |c i| *|v i| ≤ 25 * rate s := by
  have h := mul_le_mul (b.radius i) (b.speed i) (abs_nonneg _)
    (show (0:ℝ) ≤ if s then 33 else 41 by split <;> norm_num)
  refine h.trans ?_
  cases s <;> norm_num [rate]

theorem growth (hp : p.σ = 5) (b : Box s c v) (ht : 0 ≤ t) (i : Fin n) :
    dens p (c i+t*v i) ≤ Real.exp (rate s*t)*dens p (c i) := by
  have h := drift_bound b i
  rw [←abs_mul] at h
  have hx := mul_le_mul_of_nonneg_right (abs_le.mp h).1 ht
  rw [dens_change hp]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  apply Real.exp_le_exp.mpr
  linarith only [hx,sq_nonneg (t*v i)]

def edge (p : Parameters) (c v : Fin n → ℝ) (t : ℝ) (Δ : Fin n → ℝ) :=
  ∑ i, dens p (c i+t*v i)*v i*Δ i

theorem weighted (p : Parameters) (c v : Fin n → ℝ) (hV : 0 ≤ V)
    (hv : (∑ i, dens p (c i)*(v i)^2) = V^2) {Δ : Fin n → ℝ}
    (hz : 0 ≤ ζ) (hΔ : (∑ i, dens p (c i)*(Δ i)^2) ≤ ζ^2) :
    (∑ i, dens p (c i)*|v i| *|Δ i|) ≤ V*ζ := by
  let a := fun i => Real.sqrt (dens p (c i))
  have ha (i) : a i^2 = dens p (c i) := Real.sq_sqrt (gaussianPDFReal_nonneg ..)
  have he (i) : dens p (c i)*|v i| *|Δ i| = a i*|v i| *(a i*|Δ i|) := by rw [←ha];ring
  simp only [he]
  apply le_of_sq_le_sq _ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => a i*|v i|) (fun i => a i*|Δ i|)).trans ?_
  simp only [mul_pow,ha,sq_abs,hv]
  exact mul_le_mul_of_nonneg_left hΔ (sq_nonneg _)

theorem edge_bound (hp : p.σ = 5) (b : Box s c v) (ht : 0 ≤ t) (hV : 0 ≤ V)
    (hv : (∑ i, dens p (c i)*(v i)^2) = V^2) {Δ : Fin n → ℝ}
    (hz : 0 ≤ ζ) (hΔ : (∑ i, dens p (c i)*(Δ i)^2) ≤ ζ^2) :
    |edge p c v t Δ| ≤ Real.exp (rate s*t)*(V*ζ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted p c v hV hv hz hΔ) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ dens p (c i+t*v i) from gaussianPDFReal_nonneg ..),
    ←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (growth hp b ht i) (abs_nonneg _)) (abs_nonneg _)

theorem free_mass (hp : p.σ = 5) (b : Box s c v) (hV : 0 ≤ V)
    (hv : (∑ i, dens p (c i)*(v i)^2) = V^2) :
    (∑ i, dens p (c i)*|v i|) ≤ V := by
  have h (i : Fin n) : dens p (c i) ≤ 0.08 := by
    rw [dens_eq hp]
    refine (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (show -(c i^2)/50 ≤ 0 by nlinarith)) (by positivity)).trans ?_
    linarith only [Gap.Lift.normal_high]
  have hm : (∑ i, dens p (c i)) ≤ 1 := by
    refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hh : (n : ℝ) ≤ 11 := by exact_mod_cast b.count
    linarith only [hh]
  simpa only [abs_one,mul_one] using weighted p c v hV hv (Δ:=fun _ => 1)
    (show (0:ℝ) ≤ 1 by norm_num) (by simpa using hm)

def mu (p : Parameters) (L : ℝ) := p.source.restrict (Icc (-L) L)
instance finite (p : Parameters) (L : ℝ) : IsFiniteMeasure (mu p L) := by
  unfold mu
  infer_instance

def strip (c v : Fin n → ℝ) (t : ℝ) (i : Fin n) :=
  Ioc (min (c i) (c i+t*v i)) (max (c i) (c i+t*v i))
def swept (c v : Fin n → ℝ) (t : ℝ) := ⋃ i, strip c v t i
def error (η β V : ℝ) := Real.sqrt (η^2+2.3*β^2*V)

theorem strip_mass (hp : p.σ = 5) (b : Box s c v) (ht : t ∈ Icc (0:ℝ) 1)
    (L : ℝ) (i : Fin n) :
    (mu p L).real (strip c v t i) ≤ 2.1*dens p (c i)*|v i| := by
  let a := c i
  let e := a + t*v i
  have ha : |a| ≤ 41 := (b.radius i).trans (by split <;> norm_num)
  have hv : |v i| ≤ 0.45 := (b.speed i).trans (by split <;> norm_num)
  have hs : |e-a| ≤ |v i| := by
    change |a+t*v i-a| ≤ |v i|
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hd : 0 ≤ dens p a := gaussianPDFReal_nonneg ..
  have hlen : max a e-min a e ≤ |v i| := by
    rcases le_total a e with h|h
    · rw [max_eq_right h,min_eq_left h]
      exact (le_abs_self _).trans hs
    rw [max_eq_left h,min_eq_right h,←neg_sub]
    exact (neg_le_abs _).trans hs
  have hcap (x : ℝ) (hx : x ∈ Icc (min a e) (max a e)) : dens p x ≤ 2.1*dens p a := by
    have hh : |x-a| ≤ 0.45 := by
      have h1 := abs_le.mp (hs.trans hv)
      rcases le_total a e with h|h
      · rw [min_eq_left h,max_eq_right h] at hx
        exact abs_le.mpr ⟨by linarith only [hx.1],(sub_le_sub_right hx.2 a).trans h1.2⟩
      rw [min_eq_right h,max_eq_left h] at hx
      exact abs_le.mpr ⟨h1.1.trans (sub_le_sub_right hx.1 a),by linarith only [hx.2]⟩
    have h := mul_le_mul ha hh (abs_nonneg _) (by norm_num)
    rw [←abs_mul] at h
    rw [show x=a+(x-a) by ring,dens_change hp]
    refine mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr ?_) Common.exp_endpoint) hd
    linarith only [(abs_le.mp h).1,sq_nonneg (x-a)]
  have hh : min a e ≤ max a e := min_le_max
  change (p.source.restrict _).real (Ioc (min a e) (max a e)) ≤ 2.1*dens p a*|v i|
  rw [measureReal_restrict_apply measurableSet_Ioc]
  refine (measureReal_mono inter_subset_left).trans ?_
  have hvol := integrate_density p (fun _ => (1:ℝ)) hh
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at hvol
  rw [hvol]
  refine le_trans (b:=∫ _ in min a e..max a e, 2.1*dens p a)
    (intervalIntegral.integral_mono_on hh ((continuous_dens hp).intervalIntegrable _ _)
      intervalIntegrable_const hcap) ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hlen (by positivity)

theorem swept_mass (hp : p.σ = 5) (b : Box s c v) (ht : t ∈ Icc (0:ℝ) 1)
    (hV : 0 ≤ V) (hv : (∑ i, dens p (c i)*(v i)^2) = V^2) (L : ℝ) :
    (mu p L).real (swept c v t) ≤ 2.1*V := by
  let μ := mu p L
  have h := measure_iUnion_le (μ:=μ) (strip c v t)
  rw [tsum_fintype] at h
  have h' := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _) h
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)] at h'
  refine h'.trans ((Finset.sum_le_sum fun i _ => strip_mass hp b ht L i).trans ?_)
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (free_mass hp b hV hv) (by norm_num)

theorem extended (hp : p.σ = 5) (b : Box s c v) (ht : t ∈ Icc (0:ℝ) 1)
    (hV : 0 ≤ V) (hv : (∑ i, dens p (c i)*(v i)^2) = V^2)
    {q G : ℝ → ℝ} (hq : Integrable (fun x => q x ^ 2) (mu p L))
    (hG : Integrable (fun x => G x ^ 2) (mu p L))
    (hs : (∫ x, q x ^ 2 ∂mu p L) ≤ η^2)
    (h : ∀ᵐ x ∂mu p L, (x ∉ swept c v t → G x = q x) ∧
      (x ∈ swept c v t → |G x| ≤ β)) :
    (∫ x, G x ^ 2 ∂mu p L) ≤ error η β V ^ 2 := by
  let S := swept c v t
  have hm : MeasurableSet S := MeasurableSet.iUnion fun _ => measurableSet_Ioc
  have hi := (integrable_const (μ:=mu p L) (β^2)).indicator hm
  have hh : (∫ x, G x ^ 2 ∂mu p L) ≤
      ∫ x, q x ^ 2 + S.indicator (fun _ => β^2) x ∂mu p L := by
    apply integral_mono_ae hG (hq.add hi)
    filter_upwards [h] with x hx
    change G x ^ 2 ≤ q x ^ 2 + S.indicator (fun _ => β^2) x
    by_cases hu : x ∈ S
    · rw [indicator_of_mem hu]
      exact le_add_of_nonneg_of_le (sq_nonneg _) (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx.2 hu) 2)
    rw [indicator_of_notMem hu,hx.1 hu,add_zero]
  rw [integral_add hq hi,integral_indicator hm,setIntegral_const,smul_eq_mul] at hh
  rw [error,Real.sq_sqrt (by positivity)]
  have hm' := mul_le_mul_of_nonneg_right (swept_mass hp b ht hV hv L) (sq_nonneg β)
  unfold S at hh
  linarith only [hh,hs,hm',mul_nonneg (sq_nonneg β) hV]


end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractMix
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}


variable {B M A : ℝ}

private theorem increase {f g : ℝ → ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hf : ∀ a ∈ Icc (0:ℝ) 1, HasDerivAt f (g a) a)
    (hg : ∀ a ∈ Ioo (0:ℝ) t, B ≤ g a) :
    f 0+B*t ≤ f t := by
  have h : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun x hx => (hf x (h hx)).continuousAt.continuousWithinAt)
    (fun x hx => hf x (h (Ioo_subset_Icc_self hx)))
  have hs := hg a ha
  rw [he,sub_zero,le_div_iff₀ ht.1] at hs
  linarith only [hs]

theorem price {J : ℝ → ℝ} {Z K : ℝ → ℝ → ℝ}
    (s : Bool) (hV : 0 ≤ V) (hz : 0 ≤ ζ)
    (hZ : ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, HasDerivAt (Z t) (K t a) a)
    (hK : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, B ≤ K t a)
    (hi : ∀ t ∈ Ioo (0:ℝ) 1, -2.8*A*V - Real.exp (rate s*t)*(V*ζ)/2 ≤ Z t 0)
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt J (2*Z t t) t) :
    J 0+B-5.6*A*V-dc s*ζ*V ≤ J 1 := by
  let d := V*ζ / rate s
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hV hz) (rate_pos s).le
  have he : Real.exp (rate s)*d ≤ (1+rate s*dc s)*d :=
    mul_le_mul_of_nonneg_right (rate_end s).le hd
  have hc : rate s * d = V*ζ := mul_div_cancel₀ _ (rate_pos s).ne'
  let F := fun t => J t - B*t^2 + 5.6*A*V*t + Real.exp (rate s*t)*d
  let g := fun t => 2*Z t t-B*(2*t)+5.6*A*V+Real.exp (rate s*t)*rate s*d
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (g t) t := by
    have h := hasDerivAt_id' t
    convert (((hJ t ht).sub ((h.pow 2).const_mul B)).add (h.const_mul (5.6*A*V))).add
      (((h.const_mul (rate s)).exp).mul_const d) using 1
    unfold g
    ring
  have h0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ g t := by
    intro t ht
    have h := increase ⟨ht.1,ht.2.le⟩ (hZ t (Ioo_subset_Icc_self ht)) (hK t ht)
    unfold g
    rw [mul_assoc (Real.exp _) (rate s),hc]
    linarith only [h,hi t ht]
  have hf := increase (show (1:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num) hF h0
  simp only [F,mul_zero,mul_one,zero_pow (by decide : 2 ≠ 0),one_pow,
    Real.exp_zero,one_mul] at hf
  linarith only [he,hf,congrArg (fun r => dc s * r) hc]


/-- The final payment is the real fitted cost with the original Gaussian
    source restricted to [-L,L]. Only local boundedness is used. -/
theorem fixed {U T : ℝ → ℝ} (hL : 0 < L)
    (hU : Measurable U) (hT : Measurable T)
    (hu : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |U x| ≤ K)
    (ht : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |T x| ≤ K)
    (p : Parameters) :
    -2*norm p L U T*Real.sqrt (∫ x, gradient (mu p L) id U 0 0.04 x ^ 2 ∂mu p L) ≤
      deriv (path p L U T) 0 := by
  obtain ⟨C,hC,hU'⟩ := hu
  obtain ⟨D,hD,hT'⟩ := ht
  have hx : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  have hn : mu p L ≠ 0 := by
    have h := Outer.interval_mass_pos p (show -L < L by linarith)
    have hh := h.trans_le (measureReal_mono (Ioc_subset_Icc_self))
    intro he
    have := congrArg (fun μ : Measure ℝ => μ.real univ) he
    simp [mu,Measure.real] at this
    unfold Measure.real at hh
    exact hh.ne' this
  have h : Data (mu p L) U (T-U) (1+C+D) := by
    refine ⟨hn,by linarith only [hC,hD],hU,hT.sub hU,?_⟩
    filter_upwards [hx] with x h
    refine ⟨by linarith only [hU' _ h,hD],?_⟩
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (hT' x h) (hU' x h)).trans (by linarith))
  have hg : gradient (mu p L) id U (T-U) 0.04 = gradient (mu p L) id U 0 0.04 := by
    funext x
    have he : V13.FixedPath.post (mu p L) U (T-U) 0 = V13.FixedPath.post (mu p L) U 0 0 := by
      funext y
      simp only [V13.FixedPath.post,V13.FixedPath.mass,avg,V13.FixedPath.position,V13.FixedPath.factor,
        V13.FixedPath.bell,atTime,zero_mul,add_zero]
    rw [gradient,gradient,he]
  have hd := directional_bound h (effort_data h hL.le (hx.mono fun _ h => abs_le.mpr h))
    0.04 (show 0 ≤ norm p L U T from Real.sqrt_nonneg _) (norm_sq p L U T)
  rw [hg,←along_cost h] at hd
  exact hd


variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}

def contrast (p : Parameters) (C : Fin (m+1) → V13.Flow.Cell)
    (sel : Fin n → Fin m) (i : Fin n) := V13.Flow.jump C (dens p) 0.04 0 (sel i)

theorem free_edges (r : Grid C sel c v) (p : Parameters) (t : ℝ) :
    (∑ k, V13.Flow.atCut C (dens p) t k * V13.Flow.jump C (dens p) 0.04 0 k) =
      edge p c v t (contrast p C sel) := by
  let w := fun k => V13.Flow.atCut C (dens p) t k * V13.Flow.jump C (dens p) 0.04 0 k
  have h : (∑ k, w k) = ∑ i, w (sel i) := by
    have hj : Set.InjOn sel (↑(Finset.univ : Finset (Fin n))) := fun _ _ _ _ h => r.injective h
    rw [← Finset.sum_image hj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hn => ?_
    have hz : (C k.succ).vl = 0 :=
      r.pin k (fun i h => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩))
    simp only [w,V13.Flow.atCut,hz,mul_zero,zero_mul]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [w,V13.Flow.atCut,V13.Flow.left,V13.Flow.cut,r.base i,r.dir i,contrast]

theorem integrated (hp : p.σ = 5) (r : Grid C sel c v) (b : Box s c v)
    (hV : 0 ≤ V) (hv : (∑ i, dens p (c i)*(v i)^2) = V^2)
    (hz : 0 ≤ ζ)
    (hd : (∑ i, dens p (c i)*(contrast p C sel i)^2) ≤ ζ^2)
    (hq : ∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤ 2.8*V)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.Gfield C (dens p) 0.04 0) ≤ A)
    (hK : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, B ≤ V13.Flow.gram C (dens p) 0.04 t a)
    (hM : ∀ a ∈ Icc (0:ℝ) 1,
      V13.Flow.fieldNorm C (dens p) 1 (V13.Flow.gfield C (dens p) 0.04 a) ^ 2 ≤ M) :
    V13.Flow.fitted C (dens p) 0.04 0+B-5.6*A*V-dc s*ζ*V ≤ V13.Flow.fitted C (dens p) 0.04 1 ∧
    0 ≤ M ∧ V13.Flow.fieldNorm C (dens p) 1 (V13.Flow.Gfield C (dens p) 0.04 1) ≤ A+Real.sqrt M := by
  have hf := continuous_dens hp
  have hpos (x : ℝ) : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  let Z := fun t a => V13.Flow.trial C (dens p) 0.04 t a / 2
  have hx (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      -2.8*A*V-Real.exp (rate s*t)*(V*ζ)/2 ≤ Z t 0 := by
    have ht' := Ioo_subset_Icc_self ht
    have he := (abs_le.mp (edge_bound hp b ht.1.le hV hv hz hd)).1
    rw [←free_edges r] at he
    have hh := V13.Flow.initial_bound hf hpos (r.ordered t ht') (r.ordered 0 h0)
      0.04 (hi t ht') (hq t ht') he
    unfold Z
    linarith only [hh]
  have hdZ (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivAt (Z t) (V13.Flow.gram C (dens p) 0.04 t a) a := by
    convert (V13.Flow.derivative_trial r.join hf hpos (r.ordered a ha) r.smooth 0.04 t).div_const 2 using 1
    ring
  have hdJ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (V13.Flow.fitted C (dens p) 0.04) (2*Z t t) t := by
    rw [show 2*Z t t = V13.Flow.trial C (dens p) 0.04 t t by unfold Z; ring]
    exact V13.Flow.diagonal r.join hf hpos (r.ordered t ht) 0.04
  exact ⟨price s hV hz hdZ hK hx hdJ, (sq_nonneg _).trans (hM 0 h0),
    V13.Flow.terminal_norm r.join hf hpos r.ordered r.smooth 0.04
      (hi 1 (by norm_num)) (fun a ha => Real.le_sqrt_of_sq_le (hM a ha))⟩
end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractLaw
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

open MovingPanels
variable {P : Panel} {ρ di dout dw : ℝ} {l : Fin n → ℝ}

def contribution (p : Parameters) (c v : Fin n → ℝ) (outer : Bool) :=
  Real.sqrt (∑ i : Fin n, if decide (i.val = 0 ∨ i.val+1 = n) = outer then
    dens p (c i)*(v i)^2 else 0)

theorem parts (p : Parameters) (c v : Fin n → ℝ) (di dout : ℝ) :
    debit di dout (fun i => dens p (c i)) v =
      di*contribution p c v false ^ 2 + dout*contribution p c v true ^ 2 := by
  have h (u : Bool) : 0 ≤ ∑ i : Fin n, if decide (i.val = 0 ∨ i.val+1 = n) = u then
      dens p (c i)*(v i)^2 else 0 := by
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  rw [contribution,contribution,Real.sq_sqrt (h false),Real.sq_sqrt (h true),
    Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val = 0 ∨ i.val+1 = n
  · simp [need,h,mul_assoc]
  simp [need,h,mul_assoc]

def raw (P : Panel) : ℝ := (((P.last[0]?).getD 0 : ℤ) : ℝ) / MovingPanels.D

theorem allowance {a b : ℤ} (h : checked P n a b = true) :
    raw P + 1e-6 < (2.64:ℝ)^2 := by
  simp only [checked,Bool.and_eq_true,extraTest,decide_eq_true_eq] at h
  have hh : 1000000*(((P.last[0]?).getD 0 : ℤ) : ℝ) + MovingPanels.D < 6969600*(MovingPanels.D:ℝ) := by
    exact_mod_cast h.2.2.2.2.1
  unfold raw
  rw [←lt_sub_iff_add_lt,div_lt_iff₀ D_positive]
  linarith only [hh]

/-- A record associates its proved matrix and lift bounds with the cut family. -/
structure Entry (n : ℕ) (s : Bool) (P : Panel) (ρ di dout dw : ℝ) : Prop where
  count : n = if s then 8 else 11
  less : dw < 0.04
  limit : raw P + 1e-6 < (2.64:ℝ)^2
  coeffs : ∀ f l v : Fin n → ℝ, (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ l i) →
    (∀ i, ρ*f i ≤ l i^2) →
    debit di dout f v ≤ form (MovingPanels.lower P) (magnitude l v) -
      form (MovingPanels.upper P) (magnitude l v) / (0.04-dw)

theorem Entry.twelve (k : Fin 32) :
    Entry 8 true (MovingPanels.twelve k) 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance (check_twelve k),?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact panel_twelve_bound k

theorem Entry.wide (k : Fin 4) :
    Entry 11 false (MovingPanels.thirteen k) 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance (check_thirteen k),?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact panel_thirteen_bound k

theorem Entry.central :
    Entry 11 false panel_local_0 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance valid_local_0,?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact panel_local_bound 0

theorem Entry.strong :
    Entry 11 false panel_local_0 0.995 0.060 0.085 0.020 := by
  refine ⟨rfl,by norm_num,allowance valid_local_0,?_⟩
  rw [show (0.04:ℝ)-0.020 = 0.020 by norm_num]
  exact bounds_local

theorem Entry.weight (e : Entry n s P ρ di dout dw) (hl : ∀ i, 0 ≤ l i)
    (hs : ∀ i, ρ * dens p (c i) ≤ l i ^ 2) (v : Fin n → ℝ) :
    di*contribution p c v false ^ 2 + dout*contribution p c v true ^ 2 ≤
      form (MovingPanels.lower P) (magnitude l v) -
      form (MovingPanels.upper P) (magnitude l v) / (0.04-dw) := by
  rw [← parts]
  exact e.coeffs _ _ _ (fun _ => gaussianPDFReal_nonneg ..) hl hs

def rows (A : ℝ → Fin n → ℝ) (x : ℝ) := ∑ i, A x i ^ 2

/-- A contains the signed lift columns divided by their panel scales.
    The quadrature inclusion here concerns the sum of squared columns,
    independently of the cut velocity. -/
theorem lift_bound (e : Entry n s P ρ di dout dw)
    (hs : ∀ i, l i ^ 2 ≤ 1.12 * dens p (c i))
    (hv : (∑ i, dens p (c i)*(v i)^2) = V^2)
    {q : ℝ → ℝ} (hq : MemLp q 2 (mu p L))
    (A : ℝ → Fin n → ℝ)
    (ha : Integrable (rows A) (mu p L))
    (he : ∀ᵐ x ∂mu p L, q x = ∑ i, A x i*(l i * v i))
    (hr : (∫ x, rows A x ∂mu p L) ≤ raw P + 1e-6) :
    (∫ x, q x ^ 2 ∂mu p L) ≤ (2.8*V)^2 := by
  let w := fun i => l i * v i
  have hb : (∑ i, w i^2) ≤ 1.12*V^2 := by
    rw [←hv,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show w i = l i*v i from rfl,mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)
  have h : (∫ x, q x ^ 2 ∂mu p L) ≤
      (∫ x, rows A x * (1.12*V^2) ∂mu p L) := by
    apply integral_mono_ae hq.integrable_sq (ha.mul_const _)
    filter_upwards [he] with x hx
    rw [hx]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A x) w).trans
      (mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [integral_mul_const] at h
  have hh := mul_le_mul_of_nonneg_right (hr.trans e.limit.le)
    (show 0 ≤ (1.12:ℝ)*V^2 by positivity)
  linarith only [h,hh,sq_nonneg V]


variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}

/-- Evaluations of the labels at the moved and nominal partitions. -/
structure Values where
  endSignal : ℝ → ℝ
  q : ℝ → ℝ → ℝ
  G₀ : ℝ → ℝ → ℝ

/-- The remaining split-integral identities concern the same piecewise
    functions in the unlabelled and labelled coordinates. -/
structure Realizes (p : Parameters) (L : ℝ) (c v : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) (F : Values) : Prop where
  measurable : Measurable F.endSignal
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |F.endSignal x| ≤ K
  velocity : ∀ t ∈ Icc (0:ℝ) 1, MemLp (F.q t) 2 (mu p L)
  initial : ∀ t ∈ Icc (0:ℝ) 1, MemLp (F.G₀ t) 2 (mu p L)
  off : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂mu p L, x ∉ swept c v t → F.G₀ t x = F.G₀ 0 x
  lifted : ∀ t ∈ Icc (0:ℝ) 1,
    V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) =
      Real.sqrt (∫ x, F.q t x ^ 2 ∂mu p L)
  origin : ∀ t ∈ Icc (0:ℝ) 1,
    V13.Flow.fieldNorm C (dens p) t (V13.Flow.Gfield C (dens p) 0.04 0) =
      Real.sqrt (∫ x, F.G₀ t x ^ 2 ∂mu p L)
  terminal : V13.Flow.fieldNorm C (dens p) 1 (V13.Flow.Gfield C (dens p) 0.04 1) =
    Real.sqrt (∫ x, gradient (mu p L) id F.endSignal 0 0.04 x ^ 2 ∂mu p L)
  cost : V13.Flow.fitted C (dens p) 0.04 1 = fittedJ (mu p L) 0.04 F.endSignal

/-- The three remaining integrations are the positive sum of squared lift
    columns, the mixed score and the terminal response Gram norm. -/
structure Enclosure (p : Parameters) (L : ℝ) (P : Panel) (v l : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) (F : Values) : Prop where
  columns : ∀ t ∈ Icc (0:ℝ) 1, ∃ A : ℝ → Fin n → ℝ, Integrable (rows A) (mu p L) ∧
    (∀ᵐ x ∂mu p L, F.q t x = ∑ i, A x i*(l i*v i)) ∧
    (∫ x, rows A x ∂mu p L) ≤ raw P + 1e-6
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    form (MovingPanels.lower P) (magnitude l v) ≤ V13.Flow.gram C (dens p) 0.04 t a
  gram : ∀ a ∈ Icc (0:ℝ) 1,
    V13.Flow.fieldNorm C (dens p) 1 (V13.Flow.gfield C (dens p) 0.04 a)^2 ≤
      form (MovingPanels.upper P) (magnitude l v)

structure Initial (p : Parameters) (L : ℝ) (c v : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) (sel : Fin n → Fin m)
    (F : Values) (η ζ β : ℝ) : Prop where
  err : (∫ x, F.G₀ 0 x ^ 2 ∂mu p L) ≤ η^2
  trace : (∑ i, dens p (c i)*(contrast p C sel i)^2) ≤ ζ^2
  strip : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂mu p L, x ∈ swept c v t → |F.G₀ t x| ≤ β

variable {F : Values}

def target (p : Parameters) (L : ℝ) (c v : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) (F : Values)
    (η ζ β V di dout dw d : ℝ) (T : ℝ → ℝ) :=
  let W := norm p L F.endSignal T
  let A := error η β V
  V13.Flow.fitted C (dens p) 0.04 0 + di*contribution p c v false ^ 2 +
    dout*contribution p c v true ^ 2 + dw*W^2 - 5.6*A*V - 2*A*W - d*ζ*V

/-- Reduction of mov6 for an arbitrary candidate. Derivatives of the
    posterior and moving-boundary terms are supplied by the actual Flow lemmas. -/
theorem reduction (hp : p.σ = 5) (hL : 0 < L)
    (e : Entry n s P ρ di dout dw) (b : Box s c v)
    (hl : ∀ i, 0 ≤ l i)
    (hs : ∀ i, ρ*dens p (c i) ≤ l i^2)
    (hu : ∀ i, l i^2 ≤ 1.12*dens p (c i))
    (hV : 0 ≤ V) (hv : (∑ i, dens p (c i)*(v i)^2) = V^2)
    (hz : 0 ≤ ζ) (r : Grid C sel c v)
    (R : Realizes p L c v C F) (Q : Enclosure p L P v l C F)
    (I : Initial p L c v C sel F η ζ β) :
    (∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤ 2.8*V) ∧
    ∀ T : ℝ → ℝ, Measurable T →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |T x| ≤ K) →
      Curved p L F.endSignal T →
      target p L c v C F η ζ β V di dout dw (dc s) T ≤ fittedJ (mu p L) 0.04 T := by
  let A := error η β V
  let B := form (MovingPanels.lower P) (magnitude l v)
  let M := form (MovingPanels.upper P) (magnitude l v)
  have lift (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤ 2.8*V := by
    rw [R.lifted t ht]
    obtain ⟨Y,hY,hy,hsq⟩ := Q.columns t ht
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      lift_bound e hu hv (R.velocity t ht) Y hY hy hsq⟩
  refine ⟨lift,?_⟩
  have init (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      V13.Flow.fieldNorm C (dens p) t (V13.Flow.Gfield C (dens p) 0.04 0) ≤ A := by
    rw [R.origin t ht]
    refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,?_⟩
    apply extended hp b ht hV hv (R.initial 0 (by norm_num)).integrable_sq
      (R.initial t ht).integrable_sq I.err
    filter_upwards [R.off t ht,I.strip t ht] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨hj,hM,hscore⟩ := integrated hp r b hV hv hz I.trace lift init Q.mixed Q.gram
  intro T hT ht hc
  have hw' : 0 ≤ norm p L F.endSignal T := Real.sqrt_nonneg _
  have hfix := fixed hL R.measurable hT R.bounded ht p
  rw [← R.terminal] at hfix
  have hfin : -2*(A+Real.sqrt M)*norm p L F.endSignal T ≤
      deriv (path p L F.endSignal T) 0 := by
    unfold M
    linarith only [hfix,mul_le_mul_of_nonneg_right hscore hw']
  have hj' : V13.Flow.fitted C (dens p) 0.04 0 + B - 5.6*A*V -dc s*ζ*V ≤
      path p L F.endSignal T 0 := by
    rw [path,show along F.endSignal T 0 = F.endSignal by ext;simp [along]]
    rw [R.cost] at hj
    exact hj
  have h := Variation.moving_gram hc e.less (Real.sq_sqrt hM).le
    (e.weight hl hs v) hj' hfin
  rw [path,show along F.endSignal T 1 = T by ext;simp [along]] at h
  exact h

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractRows
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

open Rows
variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}
    {B : ℝ → Fin (m+2) → ℝ} {x : ℝ}

def assemble (b : Fin (m+2) → ℝ) (H : Fin (m+1) → ℝ → ℝ) (x : ℝ) :=
  ∑ i : Fin (m+1), (Ioc (b i.castSucc) (b i.succ)).indicator (H i) x

def signal (C : Fin (m+1) → V13.Flow.Cell) (B : ℝ → Fin (m+2) → ℝ) (t : ℝ) :=
  assemble (B t) (fun i => V13.Flow.val (C i) t)

def values (p : Parameters) (C : Fin (m+1) → V13.Flow.Cell)
    (B : ℝ → Fin (m+2) → ℝ) : Values where
  endSignal := signal C B 1
  q t := assemble (B t) (V13.Flow.fieldQ C)
  G₀ t := assemble (B t) (V13.Flow.Gfield C (dens p) 0.04 0)

theorem one_cell (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) {i : Fin (m+1)}
    (hx : x ∈ Ioc (B t i.castSucc) (B t i.succ)) (H : Fin (m+1) → ℝ → ℝ) :
    assemble (B t) H x = H i x := by
  have hm := ascending r b ht
  unfold assemble
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hx]
  intro j _ hji
  apply indicator_of_notMem
  intro h
  rcases lt_or_gt_of_ne hji with hlt|hlt
  · have he : B t j.succ ≤ B t i.castSucc := hm (show j.val+1 ≤ i.val from hlt)
    exact not_le_of_gt hx.1 (h.2.trans he)
  have he : B t i.succ ≤ B t j.castSucc := hm (show i.val+1 ≤ j.val from hlt)
  exact not_le_of_gt h.1 (hx.2.trans he)

theorem unchanged (r : Grid C sel c v) (b : Partition L C B)
    (hx : x ∉ swept c v t) (i : Fin (m+2)) : x ≤ B t i ↔ x ≤ B 0 i := by
  refine Fin.lastCases (motive:=fun j => x ≤ B t j ↔ x ≤ B 0 j) ?_ (fun k => ?_) i
  · (try dsimp only); rw [b.stop,b.stop]
  · (try dsimp only); rw [b.left,b.left]
    refine Fin.cases (motive:=fun i => x ≤ V13.Flow.left (C i) t ↔ x ≤ V13.Flow.left (C i) 0)
      ?_ (fun j => ?_) k
    · simp only [V13.Flow.left,V13.Flow.cut,r.join.start,mul_zero,add_zero]
    · by_cases h : ∃ k, sel k = j
      · obtain ⟨k,rfl⟩ := h
        have hh : x ∉ strip c v t k := fun h => hx (mem_iUnion.mpr ⟨k,h⟩)
        simp only [V13.Flow.left,V13.Flow.cut,r.base k,r.dir k,zero_mul,add_zero]
        constructor
        · intro hi
          exact le_of_not_gt fun h => hh
            ⟨lt_of_le_of_lt (min_le_left _ _) h,hi.trans (le_max_right _ _)⟩
        intro hi
        exact le_of_not_gt fun h => hh
          ⟨lt_of_le_of_lt (min_le_right _ _) h,hi.trans (le_max_left _ _)⟩
      have hv : (C j.succ).vl = 0 := r.pin j (not_exists.mp h)
      simp only [V13.Flow.left,V13.Flow.cut,hv,mul_zero,add_zero]

theorem same_piece (r : Grid C sel c v) (b : Partition L C B)
    (hx : x ∉ swept c v t) (H : Fin (m+1) → ℝ → ℝ) :
    assemble (B t) H x = assemble (B 0) H x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : x ∈ Ioc (B t i.castSucc) (B t i.succ) ↔ x ∈ Ioc (B 0 i.castSucc) (B 0 i.succ) :=
    and_congr (by rw [←not_le,←not_le,unchanged r b hx]) (unchanged r b hx _)
  simp only [indicator_apply,h]

theorem meas (b : Fin (m+2) → ℝ) {H : Fin (m+1) → ℝ → ℝ} (h : ∀ i, Continuous (H i)) :
    Measurable (assemble b H) :=
  Finset.measurable_sum _ fun i _ => (h i).measurable.indicator measurableSet_Ioc

theorem bounded (b : Fin (m+2) → ℝ) {H : Fin (m+1) → ℝ → ℝ}
    (h : ∀ i, Continuous (H i)) (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |assemble b H x| ≤ K := by
  have hh (i) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |H i x| ≤ K := by
    obtain ⟨w,hw⟩ := (isCompact_Icc (a:=-L) (b:=L)).exists_bound_of_continuousOn
      (h i).continuousOn
    refine ⟨max w 0,le_max_right _ _,fun x hx => ?_⟩
    rw [←Real.norm_eq_abs]
    exact (hw x hx).trans (le_max_left _ _)
  choose K hK hbound using hh
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hK i,fun x hx => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [indicator]
  split
  · exact hbound _ x hx
  simpa only [abs_zero] using hK i

theorem lp (p : Parameters) (L : ℝ) (b : Fin (m+2) → ℝ)
    {H : Fin (m+1) → ℝ → ℝ} (h : ∀ i, Continuous (H i)) :
    MemLp (assemble b H) 2 (mu p L) := by
  obtain ⟨K,_,hk⟩ := bounded b h L
  apply (memLp_two_iff_integrable_sq (meas b h).aestronglyMeasurable).mpr
  refine (integrable_const (K^2)).mono'
    ((meas b h).pow_const (2:ℕ)).aestronglyMeasurable ?_
  have h0 : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  filter_upwards [h0] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (abs_le.mp (hk x hx)).1 (abs_le.mp (hk x hx)).2

theorem split (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (g : ℝ → ℝ) (H : Fin (m+1) → ℝ → ℝ)
    (hi : Integrable g (mu p L))
    (he : ∀ i : Fin (m+1), ∀ x ∈ Ioc (B t i.castSucc) (B t i.succ), g x = H i x) :
    (∫ x, g x ∂mu p L) = ∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
      H i x * dens p x := by
  have hm := ascending r b ht
  have hl (i : Fin (m+1)) : B t i.castSucc ≤ B t i.succ :=
    hm (show i.val ≤ i.val+1 from Nat.le_succ _)
  let ν := fun i : Fin (m+1) => cellLaw p (B t i.castSucc) (B t i.succ)
  have hd : mu p L = ∑ i, ν i := split_closed p (B t) hl (b.start t) (b.stop t)
  have hle (i : Fin (m+1)) : ν i ≤ mu p L := by
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    have h0 := hm (Fin.zero_le i.castSucc)
    have h1 := hm (Fin.le_last i.succ)
    rw [b.start] at h0
    rw [b.stop] at h1
    exact ⟨h0.trans hx.1.le,hx.2.trans h1⟩
  rw [hd,integral_finsetSum_measure (fun i _ => hi.mono_measure (hle i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b.left,← b.right,←integrate_density p (H i) (hl i)]
  exact integral_congr_ae ((cell_ae p _ _).mono fun x hx => he i x (Ioo_subset_Ioc_self hx))

theorem norm_label (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) {H : Fin (m+1) → ℝ → ℝ} (h : ∀ i, Continuous (H i)) :
    V13.Flow.fieldNorm C (dens p) t H =
      Real.sqrt (∫ x, assemble (B t) H x ^ 2 ∂mu p L) := by
  apply congrArg Real.sqrt
  symm
  exact split r b ht _ (fun i x => H i x*H i x) (lp p L (B t) h).integrable_sq
    (fun i x hx => by rw [one_cell r b ht hx,sq])

theorem cell_cont (C : Fin (m+1) → V13.Flow.Cell) (t : ℝ) (i : Fin (m+1)) :
    Continuous (V13.Flow.val (C i) t) := (C i).hu.add continuous_const

theorem signal_data (p : Parameters) (hL : 0 < L) (C : Fin (m+1) → V13.Flow.Cell)
    (B : ℝ → Fin (m+2) → ℝ) (t : ℝ) :
    ∃ H : ℝ, Data (mu p L) (signal C B t) 0 H := by
  have hn : mu p L ≠ 0 := by
    have h := Outer.interval_mass_pos p (show -L < L by linarith)
    have hh := h.trans_le (measureReal_mono Ioc_subset_Icc_self)
    intro he
    have := congrArg (fun μ : Measure ℝ => μ.real univ) he
    simp [mu,Measure.real] at this
    unfold Measure.real at hh
    exact hh.ne' this
  obtain ⟨K,hK,hb⟩ := bounded (B t) (cell_cont C t) L
  have hs : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  refine ⟨1+K,hn,by linarith,meas (B t) (cell_cont C t),measurable_const,?_⟩
  filter_upwards [hs] with x hx
  refine ⟨(hb _ hx).trans (by linarith),?_⟩
  simp only [Pi.zero_apply,abs_zero]
  linarith

theorem expected (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Parameters) (F : ℝ → ℝ) (hf : Continuous F) :
    (∫ x, F (signal C B t x) ∂mu p L) =
      ∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
        F (V13.Flow.val (C i) t x) * dens p x := by
  obtain ⟨_,h⟩ := signal_data p hL C B t
  refine split r b ht _ (fun i x => F (V13.Flow.val (C i) t x))
    (average_integrable h (F:=fun z => F z.1) (hf.comp continuous_fst)) ?_
  intro i x hx
  exact congrArg F (one_cell r b ht hx _)

theorem posterior (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Parameters) :
    V13.FixedPath.post (mu p L) (signal C B t) 0 0 = V13.Flow.postAt C (dens p) t := by
  funext y
  have h₁ := expected hL r b ht p (fun u => u * V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss; fun_prop)
  have h₀ := expected hL r b ht p (fun u => V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss; fun_prop)
  simp only [V13.FixedPath.post,avg,V13.FixedPath.mass,V13.FixedPath.factor,bell,atTime,
    V13.FixedPath.position,zero_mul,add_zero,sub_zero,V13.Flow.postAt,V13.Flow.receiver,
    V13.Flow.total,V13.Flow.linear,V13.Flow.slab,V13.Flow.inside,V13.Flow.density,
    V13.Flow.zed,mul_zero,h₁,h₀,mul_assoc]

theorem agrees (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Parameters) :
    V13.Flow.fitted C (dens p) 0.04 t = fittedJ (mu p L) 0.04 (signal C B t) := by
  let U := signal C B t
  obtain ⟨H,hd⟩ := signal_data p hL C B t
  have hs : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  have hi : Integrable (fun x => 0.04*(U x-x)^2) (mu p L) := by
    have he := effort_data hd hL.le (hs.mono fun _ h => abs_le.mpr h)
    exact average_integrable he (F:=fun z => 0.04*z.1^2) (by fun_prop)
  have hx := split r b ht _ (fun i x => 0.04*(V13.Flow.val (C i) t x-x)^2) hi
    (fun i x h => by rw [show U x = V13.Flow.val (C i) t x from one_cell r b ht h _])
  have hh := congrFun (fittedJ_eq hd 0.04) 0
  have he : current (signal C B t) 0 0 = signal C B t := by
    funext x
    simp only [current,atTime,V13.FixedPath.position,zero_mul,add_zero]
  rw [he] at hh
  symm
  rw [hh,V13.Flow.fitted]
  simp only [paymentCost,penalty,mmse,V13.FixedPath.fit,avg,V13.FixedPath.cost,bell,
    atTime,V13.FixedPath.position,zero_mul,add_zero,id_eq]
  apply congrArg₂ (·+·)
  · exact hx
  unfold V13.Flow.estimation
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  rw [posterior hL r b ht p]
  have hw := expected hL r b ht p
    (fun u => (u-V13.Flow.postAt C (dens p) t y)^2 * V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss;fun_prop)
  simpa only [V13.Flow.best,V13.Flow.square,V13.Flow.slab,V13.Flow.loss,V13.Flow.density,
    V13.Flow.zed,V13.Flow.postAt,mul_zero,add_zero,mul_assoc,U] using hw

theorem realize (hp : p.σ = 5) (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B) :
    Realizes p L c v C (values p C B) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hpos (x : ℝ) : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  have hg := V13.Flow.field_cont (continuous_dens hp) hpos (r.ordered 0 h0) 0.04
  have hq (i) : Continuous (V13.Flow.fieldQ C i) := continuous_const
  refine ⟨meas _ (cell_cont C 1),bounded _ (cell_cont C 1) L,
    fun t _ => lp p L (B t) hq,fun t _ => lp p L (B t) hg,
    fun t _ => .of_forall fun _ hx => same_piece r b hx _,
    fun t ht => norm_label r b ht hq,fun t ht => norm_label r b ht hg,?_,
    agrees hL r b h1 p⟩
  obtain ⟨H,hd⟩ := signal_data p hL C B 1
  have hs : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  have hi := gradient_square hd (effort_data hd hL.le (hs.mono fun _ h => abs_le.mpr h)) 0.04
  apply congrArg Real.sqrt
  symm
  let G := V13.Flow.Gfield C (dens p) 0.04 1
  refine split r b h1 _ (fun i x => G i x * G i x) hi ?_
  intro i x hx
  have he : signal C B 1 x = V13.Flow.val (C i) 1 x := one_cell r b h1 hx _
  simp only [values,gradient,id_eq,posterior hL r b h1 p,he,G,V13.Flow.Gfield,sq]

theorem canonical_rows (hp : p.σ = 5) (hL : 0 < L) (r : Grid C sel c v)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L) :
    Realizes p L c v C (values p C (edges C)) :=
  realize hp hL r (partition r h₀ h₁)

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractPoint
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

open MovingPanels
variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}
    {B : ℝ → Fin (m+2) → ℝ} {x : ℝ} {i : Fin (m+1)}

/-- A point lying in both copies of the same cell does not belong
    to any moving-cut strip. -/
theorem untouched (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Ioc (B t i.castSucc) (B t i.succ))
    (hx₀ : x ∈ Ioc (B 0 i.castSucc) (B 0 i.succ)) : x ∉ swept c v t := by
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  let j := (sel k).succ.castSucc
  have e (a : ℝ) : B a j = c k+a*v k := by
    rw [show j = (sel k).succ.castSucc from rfl,b.left,V13.Flow.left,V13.Flow.cut,r.base,r.dir]
  have e₀ : B 0 j = c k := by rw [e,zero_mul,add_zero]
  have hm := ascending r b ht
  have hm₀ := ascending r b (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  change x ∈ Ioc (min (c k) (c k+t*v k)) (max (c k) (c k+t*v k)) at hk
  rw [←e t,←e₀] at hk
  rcases le_or_gt j i.castSucc with hij|hij
  · exact (not_le_of_gt (max_lt ((hm₀ hij).trans_lt hx₀.1) ((hm hij).trans_lt hx.1))) hk.2
  have hji : i.succ ≤ j := hij
  exact (not_le_of_gt hk.1) (le_min (hx₀.2.trans (hm₀ hji)) (hx.2.trans (hm hji)))

theorem outside (b : Fin (m+2) → ℝ) (H : Fin (m+1) → ℝ → ℝ)
    (hx : ¬∃ i : Fin (m+1), x ∈ Ioc (b i.castSucc) (b i.succ)) :
    assemble b H x = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hx ⟨i,h⟩) _

theorem initial (hp : p.σ = 5) (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B)
    (hβ : 0 ≤ β)
    (hη : V13.Flow.fieldNorm C (dens p) 0 (V13.Flow.Gfield C (dens p) 0.04 0) ≤ η)
    (hζ : (∑ j, dens p (c j)*(contrast p C sel j)^2) ≤ ζ^2)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ i : Fin (m+1),
      ∀ x ∈ Icc (B t i.castSucc) (B t i.succ) \ Icc (B 0 i.castSucc) (B 0 i.succ),
        |V13.Flow.Gfield C (dens p) 0.04 0 i x| ≤ β) :
    Initial p L c v C sel (values p C B) η ζ β := by
  refine ⟨?_,hζ,?_⟩
  · rw [(realize hp hL r b).origin 0 (by norm_num)] at hη
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hη 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    exact hsq
  intro t ht
  have hae : ∀ᵐ x ∂mu p L, ∀ j, x ≠ B 0 j := by
    apply ae_all_iff.mpr
    intro j
    have hh : ∀ᵐ x ∂p.source, x ≠ B 0 j := by simp [ae_iff]
    exact hh.filter_mono ae_restrict_le
  filter_upwards [hae] with x hx
  intro hs
  change |assemble (B t) (V13.Flow.Gfield C (dens p) 0.04 0) x| ≤ β
  by_cases hmem : ∃ i : Fin (m+1), x ∈ Ioc (B t i.castSucc) (B t i.succ)
  · obtain ⟨i,hi⟩ := hmem
    rw [one_cell r b ht hi]
    apply h t ht i x
    refine ⟨Ioc_subset_Icc_self hi,fun hu => ?_⟩
    exact untouched r b ht hi ⟨lt_of_le_of_ne hu.1 (hx _).symm,hu.2⟩ hs
  rw [outside _ _ hmem,abs_zero]
  exact hβ

def normalized (B : ℝ → Fin (m+2) → ℝ) (A : Fin (m+1) → Fin n → ℝ)
    (l : Fin n → ℝ) (t x : ℝ) (j : Fin n) :=
  assemble (B t) (fun i _ => A i j / l j) x

theorem column_identity (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j * v j) (x : ℝ) :
    assemble (B t) (V13.Flow.fieldQ C) x =
      ∑ j, normalized B A l t x j * (l j*v j) := by
  by_cases hmem : ∃ i : Fin (m+1), x ∈ Ioc (B t i.castSucc) (B t i.succ)
  · obtain ⟨i,hi⟩ := hmem
    rw [one_cell r b ht hi,V13.Flow.fieldQ,hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [normalized,one_cell r b ht hi,←mul_assoc,div_mul_cancel₀ _ (hl j).ne']
  simp only [normalized,outside _ _ hmem,zero_mul,Finset.sum_const_zero]

theorem columns (p : Parameters) (L : ℝ) (B : ℝ → Fin (m+2) → ℝ)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t : ℝ) :
    Integrable (rows (normalized B A l t)) (mu p L) := by
  apply integrable_finsetSum
  intro j _
  exact (lp p L (B t) (H:=fun i _ => A i j / l j) (fun _ => continuous_const)).integrable_sq

theorem columns_integral (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Parameters) (A : Fin (m+1) → Fin n → ℝ)
    (l : Fin n → ℝ) :
    (∫ x, rows (normalized B A l t) x ∂mu p L) =
      ∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
        (∑ j, (A i j/l j)^2)*dens p x := by
  refine split r b ht _ (fun i _ => ∑ j, (A i j/l j)^2) (columns p L B A l t) ?_
  intro i x hx
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [normalized,one_cell r b ht hx]

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractBox
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open Central Parameters MovingPanels
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
set_option Elab.async false
variable {p : Parameters} {t x : ℝ} {a : Axis} {d l r m u R : ℤ} {C : List ℤ}

/-- The leading linear term keeps its panel sign. Higher Chebyshev terms
    use the exact axis majorant. All endpoint integers are in units of 1e-4. -/
def bracket (a : Axis) (d l r m u : ℤ) (C : List ℤ) :=
  decide (C.tail.tail.length+2 ≤ a.depth+1 ∧ 0 ≤ c1 C ∧
    m*d*a.scale*scale + 10000*d*(summed a Int.natAbs 2 C.tail.tail:ℤ) ≤
      10000*(d*c0 C+l*c1 C)*a.scale ∧
    10000*(d*c0 C+r*c1 C)*a.scale + 10000*d*(summed a Int.natAbs 2 C.tail.tail:ℤ) ≤
      u*d*a.scale*scale)

theorem bracket_sound (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value)
    (hd' : 0 < d) (hx : (l:ℝ)/d ≤ t) (hy : t ≤ (r:ℝ)/d)
    (h : bracket a d l r m u C = true) :
    (m:ℝ)/10000 ≤ curve C t ∧ curve C t ≤ (u:ℝ)/10000 := by
  simp only [bracket,decide_eq_true_eq] at h
  obtain ⟨hn,hc,h₁,h₂⟩ := h
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hp : 0 < (a.scale:ℝ) := by unfold Axis.scale;positivity
  have hh : 0 < (d:ℝ) := by exact_mod_cast hd'
  have hm : 0 ≤ ordinate (c1 C) :=
    div_nonneg (by exact_mod_cast hc) hs.le
  have hb := abs_le.mp (evaluate_bound hd ha ht (fun c _ => ordinate_le c) hn)
  rw [curve_split]
  constructor
  · refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx hm)) hb.1)
    have hz := (Int.cast_le (R:=ℝ)).mpr h₁
    push_cast at hz
    unfold ordinate
    rw [Nat.cast_mul]
    field_simp
    (field_simp; grind)
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy hm)) hb.2) ?_
  have hz := (Int.cast_le (R:=ℝ)).mpr h₂
  push_cast at hz
  unfold ordinate
  rw [Nat.cast_mul]
  field_simp
  grind

def signed (a : Axis) (d l r m u : ℤ) (C : List ℤ) :=
  bracket a d l r m u C || bracket a d l r (-u) (-m) C

theorem signed_sound (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value)
    (hd' : 0 < d) (hx : (l:ℝ)/d ≤ t) (hy : t ≤ (r:ℝ)/d)
    (hm : 0 ≤ m) (h : signed a d l r m u C = true) :
    (m:ℝ)/10000 ≤ |curve C t| ∧ |curve C t| ≤ (u:ℝ)/10000 := by
  have hp : 0 ≤ (m:ℝ) := by exact_mod_cast hm
  simp only [signed,Bool.or_eq_true] at h
  rcases h with h|h
  · have h' := bracket_sound hd ha ht hd' hx hy h
    rw [abs_of_nonneg ((show 0 ≤ (m:ℝ)/10000 by positivity).trans h'.1)]
    exact h'
  have h' := bracket_sound hd ha ht hd' hx hy h
  push_cast at h'
  rw [abs_of_nonpos (show curve C t ≤ 0 by linarith only [hp,h'.2])]
  constructor <;> linarith only [h'.1,h'.2]

def key (m : ℤ) : ℤ := m^2/2500
def back (u : ℤ) : ℤ := -(u^2)/10000

def ratios (m u R : ℤ) :=
  decide (0 ≤ m ∧ 0 < R ∧ 2500*key m ≤ m^2 ∧ 10000*back u ≤ -(u^2) ∧
    0 ≤ Gap.Lift.e (back u) ∧
    90*39895*1000000000000000*MovingPanels.D^2 < 50000000*R^2*Gap.Lift.e (key m) ∧
    50000000*R^2*1000000000000000^4 < 112*39894*MovingPanels.D^2*(Gap.Lift.e (back u))^4)

theorem high_scale (hp : p.σ = 5) (hx : |x| ≤ (u:ℝ)/10000)
    (hk : 10000*back u ≤ -(u^2)) (hb : 0 ≤ Gap.Lift.e (back u))
    (hr : 50000000*R^2*1000000000000000^4 < 112*39894*MovingPanels.D^2*(Gap.Lift.e (back u))^4) :
    ((R:ℝ)/MovingPanels.D)^2 < 1.12 * dens p x := by
  have hk' := (Int.cast_le (R:=ℝ)).mpr hk
  have hb' := (Int.cast_le (R:=ℝ)).mpr hb
  have hr' := (Int.cast_lt (R:=ℝ)).mpr hr
  push_cast at hk' hb' hr'
  have hd := D_positive
  have hu := pow_le_pow_left₀ (div_nonneg hb' (by norm_num : (0:ℝ) ≤ 1000000000000000))
    (Gap.Lift.down (back u)) 4
  rw [←Real.exp_nat_mul,div_pow] at hu
  push_cast at hu
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  have h := hu.trans (Real.exp_le_exp.mpr (show (4:ℝ)*((back u:ℝ)/2000000) ≤ -(x^2)/50 by
    linarith only [hk',hh]))
  rw [dens_eq hp]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul
    (show (0.39894:ℝ)/5 ≤ (Real.sqrt (2*Real.pi))⁻¹/5 by linarith only [Gap.Lift.normal_low])
    h (by positivity) (by positivity)) (by norm_num))
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hr']

theorem low_scale (hp : p.σ = 5) (hx : (m:ℝ)/10000 ≤ |x|)
    (hm : 0 ≤ m) (hk : 2500*key m ≤ m^2)
    (hr : 90*39895*1000000000000000*MovingPanels.D^2 < 50000000*R^2*Gap.Lift.e (key m)) :
    0.90 * dens p x < ((R:ℝ)/MovingPanels.D)^2 := by
  have hk' := (Int.cast_le (R:=ℝ)).mpr hk
  have hm' := (Int.cast_le (R:=ℝ)).mpr hm
  have hr' := (Int.cast_lt (R:=ℝ)).mpr hr
  push_cast at hk' hm' hr'
  have hd := D_positive
  have hu := pow_le_pow_left₀ (by positivity) hx 2
  rw [sq_abs] at hu
  have he : (Gap.Lift.e (key m):ℝ)/1000000000000000 ≤ Real.exp (x^2/50) := by
    refine (Gap.Lift.down _).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hk',hu]
  have hl : 0.90*0.39895/5 < ((R:ℝ)/MovingPanels.D)^2*((Gap.Lift.e (key m):ℝ)/1000000000000000) := by
    rw [div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [hr']
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_lt_iff₀ (Real.exp_pos _)]
  exact lt_of_le_of_lt (by linarith only [Gap.Lift.normal_high]) (hl.trans_le
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

def test (a : Axis) (d l r m u R : ℤ) (C : List ℤ) :=
  signed a d l r m u C && ratios m u R

theorem sound (hp : p.σ = 5) (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value)
    (hd' : 0 < d) (hx : (l:ℝ)/d ≤ t) (hy : t ≤ (r:ℝ)/d)
    (h : test a d l r m u R C = true) :
    (m:ℝ)/10000 ≤ |curve C t| ∧ |curve C t| ≤ (u:ℝ)/10000 ∧
    0 < (R:ℝ)/MovingPanels.D ∧ 0.90*dens p (curve C t) < ((R:ℝ)/MovingPanels.D)^2 ∧
    ((R:ℝ)/MovingPanels.D)^2 < 1.12*dens p (curve C t) := by
  simp only [test,ratios,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hs,hm,hr,hk,hu,hb,hlo,hhi⟩ := h
  obtain ⟨h₁,h₂⟩ := signed_sound hd ha ht hd' hx hy hm hs
  exact ⟨h₁,h₂,div_pos (by exact_mod_cast hr) D_positive,
    low_scale hp h₁ hm hk hlo,high_scale hp h₂ hu hb hhi⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end

-- V14NewGramAbstractPanels
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open Central Parameters MovingPanels
set_option maxHeartbeats 95000000
set_option maxRecDepth 40000
set_option Elab.async false

def arcs : Fin 32 → Fin 8 → ℤ × ℤ := ![
    ![(278591,280028), (203336,204653), (132585,133792), (64981,66096), (66036,67164), (133674,134904), (204487,205831), (279826,281290)],
    ![(277372,278809), (202193,203510), (131499,132705), (63926,65041), (67103,68231), (134786,136016), (205666,207010), (281090,282553)],
    ![(276152,277589), (201050,202367), (130412,131619), (62872,63987), (68171,69299), (135898,137128), (206845,208189), (282354,283817)],
    ![(274933,276370), (199907,201225), (129325,130532), (61817,62932), (69238,70366), (137010,138239), (208025,209368), (283618,285081)],
    ![(273713,275150), (198764,200082), (128239,129445), (60762,61877), (70306,71434), (138122,139351), (209204,210547), (284881,286345)],
    ![(272494,273931), (197621,198939), (127152,128359), (59707,60822), (71373,72501), (139234,140463), (210383,211727), (286145,287608)],
    ![(271274,272711), (196478,197796), (126066,127272), (58653,59768), (72441,73569), (140346,141575), (211562,212906), (287409,288872)],
    ![(270055,271492), (195335,196653), (124979,126186), (57598,58713), (73508,74636), (141458,142687), (212741,214085), (288673,290136)],
    ![(268835,270272), (194192,195510), (123892,125099), (56543,57658), (74576,75704), (142570,143799), (213920,215264), (289936,291400)],
    ![(267616,269053), (193049,194367), (122806,124012), (55488,56603), (75643,76771), (143681,144911), (215099,216443), (291200,292664)],
    ![(266396,267833), (191906,193224), (121719,122926), (54434,55549), (76711,77839), (144793,146023), (216278,217622), (292464,293927)],
    ![(265177,266614), (190763,192081), (120632,121839), (53379,54494), (77778,78906), (145905,147135), (217457,218801), (293728,295191)],
    ![(263957,265394), (189620,190938), (119546,120753), (52324,53439), (78846,79974), (147017,148247), (218636,219980), (294992,296455)],
    ![(262738,264175), (188478,189795), (118459,119666), (51269,52384), (79913,81041), (148129,149359), (219815,221159), (296255,297719)],
    ![(261518,262955), (187335,188652), (117373,118579), (50215,51330), (80981,82109), (149241,150471), (220994,222338), (297519,298982)],
    ![(260299,261736), (186192,187509), (116286,117493), (49160,50275), (82048,83176), (150353,151583), (222173,223517), (298783,300246)],
    ![(259079,260516), (185049,186366), (115199,116406), (48105,49220), (83116,84244), (151465,152695), (223352,224696), (300047,301510)],
    ![(257860,259296), (183906,185223), (114113,115319), (47050,48165), (84183,85311), (152577,153807), (224531,225875), (301310,302774)],
    ![(256640,258077), (182763,184080), (113026,114233), (45996,47111), (85251,86379), (153689,154918), (225710,227054), (302574,304037)],
    ![(255421,256857), (181620,182937), (111940,113146), (44941,46056), (86318,87446), (154801,156030), (226889,228233), (303838,305301)],
    ![(254201,255638), (180477,181795), (110853,112060), (43886,45001), (87386,88514), (155913,157142), (228068,229412), (305102,306565)],
    ![(252982,254418), (179334,180652), (109766,110973), (42831,43946), (88453,89581), (157025,158254), (229247,230591), (306365,307829)],
    ![(251762,253199), (178191,179509), (108680,109886), (41777,42892), (89521,90649), (158137,159366), (230427,231770), (307629,309093)],
    ![(250542,251979), (177048,178366), (107593,108800), (40722,41837), (90588,91716), (159249,160478), (231606,232949), (308893,310356)],
    ![(249323,250760), (175905,177223), (106506,107713), (39667,40782), (91656,92784), (160360,161590), (232785,234128), (310157,311620)],
    ![(248103,249540), (174762,176080), (105420,106627), (38612,39727), (92723,93851), (161472,162702), (233964,235308), (311421,312884)],
    ![(246884,248321), (173619,174937), (104333,105540), (37558,38673), (93791,94919), (162584,163814), (235143,236487), (312684,314148)],
    ![(245664,247101), (172476,173794), (103247,104453), (36503,37618), (94858,95986), (163696,164926), (236322,237666), (313948,315411)],
    ![(244445,245882), (171333,172651), (102160,103367), (35448,36563), (95926,97054), (164808,166038), (237501,238845), (315212,316675)],
    ![(243225,244662), (170190,171508), (101073,102280), (34393,35508), (96993,98121), (165920,167150), (238680,240024), (316476,317939)],
    ![(242006,243443), (169047,170365), (99987,101193), (33339,34454), (98061,99189), (167032,168262), (239859,241203), (317739,319203)],
    ![(240786,242223), (167905,169222), (98900,100107), (32284,33399), (99128,100256), (168144,169374), (241038,242382), (319003,320467)]]

def wide : Fin 4 → Fin 11 → ℤ × ℤ := ![
    ![(404509,405305), (320455,321194), (242372,243060), (169366,170012), (100250,100867), (33546,34147), (98407,99023), (167436,168081), (240319,241006), (318250,318988), (402131,402926)],
    ![(403716,404512), (319720,320459), (241688,242375), (168723,169368), (99636,100252), (32946,33547), (99021,99637), (168079,168725), (241003,241690), (318985,319723), (402923,403719)],
    ![(402923,403719), (318985,319724), (241003,241691), (168079,168725), (99021,99638), (32346,32947), (99636,100252), (168723,169368), (241688,242375), (319720,320458), (403716,404511)],
    ![(402131,402927), (318250,318988), (240319,241006), (167436,168082), (98407,99023), (31746,32347), (100250,100866), (169366,170011), (242372,243059), (320455,321193), (404509,405304)]]

def den : ℤ := 32*329462462351828166
def start (j : ℕ) : ℤ := 671000000000000000*j - den

def arcInt (k : Fin 32) (i : Fin 8) := MovingPanels.get (MovingPanels.twelve k).cuts i.val 1
def wideInt (k : Fin 4) (i : Fin 11) := MovingPanels.get (MovingPanels.thirteen k).cuts i.val 1
def arcLambda (k : Fin 32) (i : Fin 8) : ℝ := (arcInt k i:ℝ)/MovingPanels.D
def wideLambda (k : Fin 4) (i : Fin 11) : ℝ := (wideInt k i:ℝ)/MovingPanels.D

theorem wide_checks : ∀ k : Fin 4, ∀ i : Fin 11,
    test phaseB 8 (3*(k.val:ℤ)-6) (3*((k.val:ℤ)+1)-6) (wide k i).1 (wide k i).2 (wideInt k i)
      (Wide13.cuts (Rows.Thirteen.free i)) = true ∧ (wide k i).2 ≤ 410000 := by
  decide +kernel

theorem arc_checks : ∀ k : Fin 32, ∀ i : Fin 8,
    test phaseA den (start k.val) (start (k.val+1)) (arcs k i).1 (arcs k i).2 (arcInt k i)
      (Arc.cuts (Rows.Twelve.free i)) = true ∧ (arcs k i).2 ≤ 330000 := by
  decide +kernel

variable {p : Parameters} {θ : ℝ}

theorem wide_scales (hp : p.σ = 5) (k : Fin 4)
    (hl : phase-0.12 + 0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12 + 0.06*(k.val+1)) (i : Fin 11) :
    let x := Wide13.location (Rows.Thirteen.free i) (Wide13.argument θ)
    |x| ≤ 41 ∧ 0 < wideLambda k i ∧ 0.90*dens p x < (wideLambda k i)^2 ∧
      (wideLambda k i)^2 < 1.12*dens p x := by
  have hk : (k.val:ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
  have hn : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
  have ht : |Wide13.argument θ| ≤ phaseB.value := by
    change |(θ-phase)/0.16| ≤ _
    norm_num [phaseB,Axis.value,abs_le]
    constructor <;> linarith only [hl,hr,hk,hn]
  have hx : ((3*(k.val:ℤ)-6:ℤ):ℝ)/((8:ℤ):ℝ) ≤ Wide13.argument θ := by
    change _ ≤ (θ-phase)/0.16
    push_cast
    norm_num
    linarith only [hl]
  have hy : Wide13.argument θ ≤ ((3*((k.val:ℤ)+1)-6:ℤ):ℝ)/((8:ℤ):ℝ) := by
    change (θ-phase)/0.16 ≤ _
    push_cast
    norm_num
    linarith only [hr]
  obtain ⟨_,hu,h⟩ := sound hp (by decide) (by norm_num [phaseB,Axis.value]) ht
    (by decide) hx hy (wide_checks k i).1
  have hi : ((wide k i).2:ℝ) ≤ 410000 := by exact_mod_cast (wide_checks k i).2
  exact ⟨hu.trans (by linarith only [hi]),h⟩

theorem arc_scales (hp : p.σ = 5) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (i : Fin 8) :
    let x := Arc.location (Rows.Twelve.free i) (Arc.argument θ)
    |x| ≤ 33 ∧ 0 < arcLambda k i ∧ 0.90*dens p x < (arcLambda k i)^2 ∧
      (arcLambda k i)^2 < 1.12*dens p x := by
  have hk : (k.val:ℝ) ≤ 31 := by exact_mod_cast (show k.val ≤ 31 by omega)
  have hn : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
  have ht : |Arc.argument θ| ≤ phaseA.value :=
    phase_ellipse (θ:=θ) (by linarith only [hl,hn]) (by linarith only [hr,hk])
  have hx : (start k.val:ℝ)/den ≤ Arc.argument θ := by
    unfold start den Arc.argument
    push_cast
    norm_num
    linarith only [hl]
  have hy : Arc.argument θ ≤ (start (k.val+1):ℝ)/den := by
    unfold start den Arc.argument
    push_cast
    norm_num
    linarith only [hr]
  obtain ⟨_,hu,h⟩ := sound hp (by decide) (by norm_num [phaseA,Axis.value]) ht
    (by decide) hx hy (arc_checks k i).1
  have hi : ((arcs k i).2:ℝ) ≤ 330000 := by exact_mod_cast (arc_checks k i).2
  exact ⟨hu.trans (by linarith only [hi]),h⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end

-- V14NewGramAbstractScale
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Full
open Parameters Central Rows Rows.Thirteen Local13 MovingPanels
set_option maxHeartbeats 35000000
set_option maxRecDepth 45000
set_option Elab.async false

def baseCut : Fin 11 → ℤ := ![403690,319696,241665,168701,99615,32926,99615,168701,241665,319696,403690]
def factorKey (i : Fin 11) : ℤ := (baseCut i)^2/2500
theorem minCutTests : ∀ i : Fin 11, 0 < baseCut i ∧
    (Outer.lower phaseB 5000 (baseCut i) (minus (cuts (free i)) []) = true ∨
     Outer.lower phaseB 5000 (baseCut i) (minus [] (cuts (free i))) = true) := by
  decide +kernel

theorem scaleTests : ∀ i : Fin 11,
    0 < rawScale i ∧ 2500*factorKey i ≤ (baseCut i)^2 ∧
    995*39895*1000000000000000*MovingPanels.D^2 <
      1000*500000*(rawScale i)^2*Gap.Lift.e (factorKey i) := by
  decide +kernel

variable {p : Parameters} {θ : ℝ}

theorem abs_min_cut (hθ : |θ-phase| ≤ 0.002) (i : Fin 11) :
    (baseCut i:ℝ)/10000 ≤ |refcut θ (free i)| := by
  have he : |argument θ| ≤ (5000:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.004| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [hθ]
  have hh {C : List ℤ} (h : Outer.lower phaseB 5000 (baseCut i) C = true) :
      (baseCut i:ℝ)/10000 < curve C (argument θ) :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value])
      (he.trans (by norm_num [phaseB,Axis.value])) he h
  change _ ≤ |curve (cuts (free i)) (argument θ)|
  rcases (minCutTests i).2 with h|h
  · have h₁ := hh h
    rw [curve_minus,show curve [] (argument θ) = 0 from rfl,sub_zero] at h₁
    exact h₁.le.trans (le_abs_self _)
  have h₁ := hh h
  rw [curve_minus,show curve [] (argument θ) = 0 from rfl,zero_sub] at h₁
  exact h₁.le.trans (neg_le_abs _)

theorem scale_lower (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) (i : Fin 11) :
    0.995*dens p (refcut θ (free i)) < (lam i)^2 := by
  have h₀ := (Int.cast_lt (R:=ℝ)).mpr (minCutTests i).1
  have h₁ := (Int.cast_le (R:=ℝ)).mpr (scaleTests i).2.1
  have h₂ := (Int.cast_lt (R:=ℝ)).mpr (scaleTests i).2.2
  push_cast at h₀ h₁ h₂
  let x := refcut θ (free i)
  have hu := pow_le_pow_left₀ (by positivity) (abs_min_cut hθ i) 2
  rw [sq_abs] at hu
  have he : (Gap.Lift.e (factorKey i):ℝ)/1000000000000000 ≤ Real.exp (x^2/50) := by
    refine (Gap.Lift.down _).trans (Real.exp_le_exp.mpr ?_)
    unfold x
    linarith only [h₁,hu]
  have hd : 0 < (MovingPanels.D:ℝ) := by norm_num [MovingPanels.D]
  have hl : 0.995*0.39895/5 < (lam i)^2*((Gap.Lift.e (factorKey i):ℝ)/1000000000000000) := by
    rw [lam,div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [h₂]
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_lt_iff₀ (Real.exp_pos _)]
  exact lt_of_le_of_lt (by linarith only [Gap.Lift.normal_high]) (hl.trans_le
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)))


theorem highTests : ∀ i : Fin 11, 0 ≤ Lift13.floorD i ∧
    50000000*(unitsH:ℤ)*(rawScale i)^2 <
      112*39894*Lift13.floorD i*MovingPanels.D^2 := by decide +kernel

theorem scale_upper (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    (lam i)^2 < 1.12*dens p (refcut θ (free i)) := by
  have hf := (Int.cast_le (R:=ℝ)).mpr (highTests i).1
  have he := (Int.cast_lt (R:=ℝ)).mpr (highTests i).2
  push_cast at hf he
  have hh : 0.39894/5 ≤ dens p 0 := by
    rw [dens_eq hp,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
    linarith only [Gap.Lift.normal_low]
  have hd : 0 < (MovingPanels.D:ℝ) := D_positive
  have hu : 0 < (unitsH:ℝ) := units_positive
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (Lift13.priced hp hθ i) (by norm_num))
  unfold massUnit
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hh hu.le) hf) (by norm_num))
  rw [lam,div_pow,div_mul_eq_mul_div,←mul_div_assoc,div_lt_div_iff₀ (by positivity) hu]
  linarith only [he]

theorem full (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) (i : Fin 11) :
    0.995*dens p (refcut θ (free i)) < (lam i)^2 ∧
    (lam i)^2 < 1.12*dens p (refcut θ (free i)) :=
  ⟨scale_lower hp hθ i,scale_upper hp (hθ.trans (by norm_num)) i⟩

end Wits.Gaussian.V14.Outer.Debit.Common.Full

end
end

-- V14NewGramAbstractActual
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters MovingPanels
set_option maxHeartbeats 11500000
set_option maxRecDepth 20000
set_option Elab.async false
variable {p : Parameters} {n m : ℕ} {s : Bool} {c v l : Fin n → ℝ}
    {η ζ β V θ L : ℝ} {P : Panel} {ρ di dout dw : ℝ}

/-- Cut velocities are indexed only by their free coordinates. -/
def total (p : Parameters) (c v : Fin n → ℝ) :=
  Real.sqrt (∑ i, dens p (c i)*(v i)^2)

def shortSel : Fin 8 → Fin 11 := ![1,2,3,4,6,7,8,9]
def wideCuts (θ : ℝ) (i : Fin 11) := Wide13.location (Rows.Thirteen.free i) (Wide13.argument θ)
/-- Record inclusion is needed only for the three integrals below. All
    source weights, domains, edge velocities and costs are real. -/
def Comparison (p : Parameters) (L : ℝ) (c l : Fin n → ℝ) (sel : Fin n → Fin m)
    (P : Panel) (speed di dout dw d : ℝ) : Prop :=
  ∀ (v : Fin n → ℝ) (C : Fin (m+1) → V13.Flow.Cell)
      (Q : Fin (m+1) → Fin n → ℝ) (η ζ β : ℝ),
    (∀ i, |v i| ≤ speed) → 0 ≤ ζ → 0 ≤ β → Grid C sel c v →
    (C 0).l = -L → (C (Fin.last m)).r = L →
    (∀ i, (C i).q = ∑ j, Q i j * v j) →
    (∀ t ∈ Icc (0:ℝ) 1,
      (∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
        (∑ j, (Q i j/l j)^2)*dens p x) ≤ raw P + 1e-6) →
    (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, form (MovingPanels.lower P) (magnitude l v) ≤
        V13.Flow.gram C (dens p) 0.04 t a) →
    (∀ a ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) 1
      (V13.Flow.gfield C (dens p) 0.04 a)^2 ≤ form (MovingPanels.upper P) (magnitude l v)) →
    V13.Flow.fieldNorm C (dens p) 0 (V13.Flow.Gfield C (dens p) 0.04 0) ≤ η →
    (∑ j, dens p (c j)*(contrast p C sel j)^2) ≤ ζ^2 →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (V13.Flow.left (C i) t) (V13.Flow.right (C i) t) \
      Icc (V13.Flow.left (C i) 0) (V13.Flow.right (C i) 0),
        |V13.Flow.Gfield C (dens p) 0.04 0 i x| ≤ β) →
    (∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤ 2.8*total p c v) ∧
    ∀ T : ℝ → ℝ, Measurable T →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |T x| ≤ K) →
      Curved p L (signal C (edges C) 1) T →
      let W := norm p L (signal C (edges C) 1) T
      let V := total p c v
      let A := Real.sqrt (η^2 + 2.3*β^2*V)
      fittedJ (mu p L) 0.04 (signal C (edges C) 0) + di*contribution p c v false ^ 2 +
        dout*contribution p c v true ^ 2 + dw*W^2 - 5.6*A*V - 2*A*W - d*ζ*V ≤
        fittedJ (mu p L) 0.04 T

private theorem compare (hp : p.σ = 5) (hL : 0 < L)
    (e : Entry n s P ρ di dout dw) (sel : Fin n → Fin m) (hn : n ≤ 11)
    (hr : ∀ i, |c i| ≤ if s then 33 else 41)
    (hl : ∀ i, 0 < l i) (hs : ∀ i, ρ*dens p (c i) ≤ l i^2)
    (hu : ∀ i, l i^2 < 1.12*dens p (c i)) :
    Comparison p L c l sel P (if s then 0.415 else 0.45) di dout dw (dc s) := by
  intro v C Q η ζ β hv hz hb r h₀ h₁ hq hf hm hg he hj hi
  have b := partition r h₀ h₁
  have R := canonical_rows hp hL r h₀ h₁
  have hs' : (∑ i, dens p (c i)*(v i)^2) = total p c v ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  have H : Enclosure p L P v l C (values p C (edges C)) := by
    refine ⟨?_,hm,hg⟩
    intro t ht
    refine ⟨normalized (edges C) Q l t,columns p L (edges C) Q l t,
      .of_forall (column_identity r b ht Q l hl hq),?_⟩
    rw [columns_integral r b ht]
    exact hf t ht
  have I : Initial p L c v C sel (values p C (edges C)) η ζ β := by
    refine initial hp hL r b hb he hj ?_
    intro t ht i
    rw [b.left,b.right,b.left,b.right]
    exact hi t ht i
  obtain ⟨lift,cost⟩ := reduction hp hL e ⟨hn,hr,hv⟩ (fun i => (hl i).le) hs
    (fun i => (hu i).le) (Real.sqrt_nonneg _) hs' hz r R H I
  refine ⟨lift,?_⟩
  intro T hT ht hc
  have h := cost T hT ht hc
  unfold target at h
  rw [agrees hL r b (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) p] at h
  exact h

theorem all_twelve (hp : p.σ = 5) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) :
    Comparison p 44 (shortCuts θ) (Zone.arcLambda k) shortSel (MovingPanels.twelve k)
      0.415 0.020 0.063 0.008 1.35 := by
  have h := Zone.arc_scales hp k hl hr
  exact compare hp (by norm_num) (Entry.twelve k) shortSel (by decide)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1.le) (fun i => (h i).2.2.2)

theorem all_wide (hp : p.σ = 5) (k : Fin 4)
    (hl : phase-0.12 + 0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12 + 0.06*(k.val+1)) :
    Comparison p 49.4 (wideCuts θ) (Zone.wideLambda k) longSel (MovingPanels.thirteen k)
      0.45 0.020 0.063 0.008 1.50 := by
  have h := Zone.wide_scales hp k hl hr
  exact compare hp (by norm_num) (Entry.wide k) longSel (by decide)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1.le) (fun i => (h i).2.2.2)

theorem all_local (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) :
    Comparison p 49.4 (localCuts θ) Common.lam longSel panel_local_0
      0.45 0.020 0.063 0.008 1.50 ∧
    Comparison p 49.4 (localCuts θ) Common.lam longSel panel_local_0
      0.45 0.060 0.085 0.020 1.50 := by
  have h := Common.Full.full hp hθ
  have hr (i : Fin 11) : |localCuts θ i| ≤ 41 := by
    have hi : ∀ j : Fin 11, Lift13.span j ≤ 41000 := by decide +kernel
    have h' : (Lift13.span i:ℝ) ≤ 41000 := by exact_mod_cast hi i
    exact (Lift13.interval (hθ.trans (by norm_num)) i).trans (by linarith only [h'])
  have hlo (i : Fin 11) : 0.90 * dens p (localCuts θ i) ≤ Common.lam i ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.90:ℝ) ≤ 0.995)
      (show 0 ≤ dens p (localCuts θ i) from gaussianPDFReal_nonneg ..)) (h i).1.le
  exact ⟨compare hp (by norm_num) Entry.central longSel (by decide) hr Common.lam_pos
    hlo (fun i => (h i).2),compare hp (by norm_num) Entry.strong longSel (by decide) hr
      Common.lam_pos (fun i => (h i).1.le) (fun i => (h i).2)⟩


private theorem slot (n : ℕ) (hn : 0 < n) (w x : ℝ) (hx : 0 ≤ x) (hu : x ≤ n*w) :
    ∃ k : Fin n, k.val*w ≤ x ∧ x ≤ (k.val+1)*w := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n*w ≤ x
    · refine ⟨Fin.last n,h,?_⟩
      simpa only [Fin.val_last,Nat.cast_add,Nat.cast_one] using hu
    · have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [hx] at h)
      obtain ⟨k,hl,hr⟩ := ih hn' (le_of_not_ge h)
      exact ⟨k.castSucc,hl,hr⟩

theorem cover_twelve (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ phase + 0.060) :
    ∃ k : Fin 32, 3.355*k.val/32 ≤ θ ∧ θ ≤ 3.355*(k.val+1)/32 ∧
      Comparison p 44 (shortCuts θ) (Zone.arcLambda k) shortSel (MovingPanels.twelve k)
        0.415 0.020 0.063 0.008 1.35 := by
  obtain ⟨k,ha,hb⟩ := slot 32 (by decide) (3.355/32) θ hl
    (by unfold phase at hr; norm_num; linarith only [hr])
  have a : 3.355*k.val/32 ≤ θ := by linarith only [ha]
  have b : θ ≤ 3.355*(k.val+1)/32 := by linarith only [hb]
  exact ⟨k,a,b,all_twelve hp k a b⟩

theorem cover_wide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) :
    ∃ k : Fin 4, phase-0.12+0.06*k.val ≤ θ ∧ θ ≤ phase-0.12+0.06*(k.val+1) ∧
      Comparison p 49.4 (wideCuts θ) (Zone.wideLambda k) longSel (MovingPanels.thirteen k)
        0.45 0.020 0.063 0.008 1.50 := by
  obtain ⟨k,ha,hb⟩ := slot 4 (by decide) 0.06 (θ-phase+0.12)
    (by linarith only [(abs_le.mp hθ).1]) (by norm_num; linarith only [(abs_le.mp hθ).2])
  have a : phase-0.12+0.06*k.val ≤ θ := by linarith only [ha]
  have b : θ ≤ phase-0.12+0.06*(k.val+1) := by linarith only [hb]
  exact ⟨k,a,b,all_wide hp k a b⟩

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractGrid
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {n m : ℕ} {sel : Fin n → Fin m} {v : Fin n → ℝ}
    {a : Fin (m+2) → ℝ} {θ : ℝ}

def idx (sel : Fin n → Fin m) (j : Fin n) := (sel j).succ.castSucc
def speed (sel : Fin n → Fin m) (v : Fin n → ℝ) (k : Fin (m+2)) : ℝ :=
  if h : ∃ j, idx sel j = k then v (Classical.choose h) else 0

theorem at_free (h : Function.Injective sel) (v : Fin n → ℝ) (i : Fin n) :
    speed sel v (idx sel i) = v i := by
  have ex : ∃ j, idx sel j = idx sel i := ⟨i,rfl⟩
  rw [speed,dif_pos ex]
  apply congrArg v
  apply h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val (Classical.choose_spec ex)))

theorem at_pin (j : Fin m) (hj : ∀ i, sel i ≠ j) :
    speed sel v j.succ.castSucc = 0 := by
  rw [speed,dif_neg]
  rintro ⟨i,h⟩
  exact hj i (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))

theorem at_start : speed sel v 0 = 0 := by
  rw [speed,dif_neg]
  rintro ⟨i,h⟩
  have he : (sel i).val+1 = 0 := congrArg Fin.val h
  omega

theorem at_end : speed sel v (Fin.last m).succ = 0 := by
  rw [speed,dif_neg]
  rintro ⟨i,h⟩
  have he : (sel i).val+1 = m+1 := congrArg Fin.val h
  omega

theorem travel (sel : Fin n → Fin m) (hv : ∀ i, |v i| ≤ 0.45)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : Fin (m+2)) :
    |t*speed sel v k| ≤ 0.45 := by
  rw [abs_mul,abs_of_nonneg ht.1]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  rw [speed]
  split
  · exact hv _
  · norm_num

def u (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (i : Fin (m+1)) (x : ℝ) :=
  Outer.trial (P i) t (2*(x-a i.castSucc)/(a i.succ-a i.castSucc)-1)

theorem smooth (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (i : Fin (m+1)) : ContDiff ℝ 1 (u a P t i) := by
  exact (Common.Shell.smooth_trial (P i) t).comp
    (show ContDiff ℝ 1 (fun x : ℝ => 2*(x-a i.castSucc)/(a i.succ-a i.castSucc)-1) by
      simp only [div_eq_mul_inv]
      exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul contDiff_const).sub contDiff_const)

def state (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (sel : Fin n → Fin m) (v : Fin n → ℝ) (q : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    V13.Flow.Cell where
  l := a i.castSucc
  r := a i.succ
  vl := speed sel v i.castSucc
  vr := speed sel v i.succ
  u := u a P t i
  hu := (smooth a P t i).continuous
  q := q i

theorem grid (hs : Function.Injective sel) (hv : ∀ i, |v i| ≤ 0.45)
    (ha : ∀ i : Fin (m+1), 1 < a i.succ-a i.castSucc)
    (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) (q : Fin (m+1) → ℝ) :
    Grid (state a P t sel v q) sel (fun j => a (idx sel j)) v := by
  refine ⟨⟨at_start,at_end,fun _ => rfl,fun _ => rfl⟩,?_,smooth a P t,hs,
    fun j h => at_pin j h,fun _ => rfl,at_free hs v⟩
  intro b hb i
  change a i.castSucc + b*speed sel v i.castSucc < a i.succ + b*speed sel v i.succ
  linarith only [ha i,(abs_le.mp (travel sel hv hb i.castSucc)).2,
    (abs_le.mp (travel sel hv hb i.succ)).1]

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial

end
end

-- V14NewGramAbstractLift
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open MovingPanels
set_option maxHeartbeats 115000000
set_option maxRecDepth 48000
set_option Elab.async false

namespace Reg
/-- a vector read from a list -/
def vec {α β : Type} (g : β → α) (d : β) (n : ℕ) : List β → Fin n → α :=
  Nat.rec (motive := fun n => List β → Fin n → α) (fun _ => Matrix.vecEmpty) (fun _ f l => Matrix.vecCons (g (l.headD d)) (f l.tail)) n
theorem vec_eq {α β : Type} (g : β → α) (d : β) : ∀ (n : ℕ) (l : List β) (i : Fin n), vec g d n l i = g (l.getD i.val d)
  | 0,_,i => i.elim0
  | n+1,l,i => by
    show Matrix.vecCons (g (l.headD d)) (vec g d n l.tail) i = _
    refine Fin.cases ?_ (fun i => ?_) i
    · cases l <;> rfl
    · rw [Matrix.cons_val_succ,vec_eq g d n]
      cases l <;> rfl
def all2 {α β : Type} (r : α → β → Bool) (l : List α) : List β → Bool :=
  List.rec (motive := fun _ => List β → Bool) (fun m => m.isEmpty)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b m' _ => cond (r a b) (ih m') false) m) l
theorem all2_ok {α β : Type} {r : α → β → Bool} {a : α} {b : β} (h₀ : r a b = true) :
    ∀ {l : List α} {m : List β}, all2 r l m = true → ∀ i : ℕ, r (l.getD i a) (m.getD i b) = true
  | [],[],_,_ => h₀
  | [],_::_,h,_ => absurd h (by simp [all2])
  | _::_,[],h,_ => absurd h (by simp [all2])
  | x::l,y::m,h,i => by
    have h : cond (r x y) (all2 r l m) false = true := h
    rcases hr : r x y with _|_
    · rw [hr] at h; cases h
    · rw [hr] at h
      cases i with
      | zero => exact hr
      | succ i => exact all2_ok h₀ (l := l) (m := m) h i
/-- `a*2^87 = b*D` for numbers `≥ 0` -/
def one (a b : ℤ) : Bool := Int.rec (motive := fun _ => Bool)
  (fun n => Int.rec (motive := fun _ => Bool) (fun m => Nat.beq (Nat.mul n 154742504910672534362390528) (Nat.mul m 1329227995784915872903807060280344576000000000000)) (fun _ => false) b) (fun _ => false) a
theorem one_ok {a b : ℤ} (h : one a b = true) : a * 2^87 = b * MovingPanels.D := by
  rcases a with n|n
  · rcases b with m|m
    · have h : n * 154742504910672534362390528 = m * 1329227995784915872903807060280344576000000000000 := Nat.eq_of_beq_eq_true h
      rw [show ((2:ℤ)^87) = ((154742504910672534362390528:ℕ):ℤ) by norm_num,show MovingPanels.D = ((1329227995784915872903807060280344576000000000000:ℕ):ℤ) by norm_num [MovingPanels.D]]
      show (n:ℤ) * _ = (m:ℤ) * _
      exact_mod_cast h
    · cases h
  · cases h
def table : List (List (List ℤ)) := [[[21424891693653184726695936, 21529420185374001706565632, 23556868643540794764951552, 26300935601585187385769984, 3854250732407277588840448, 174351765194599766687744, 1114847731096763236352, 624972380753984640],[58988990017068436253835264, 25392632487166342699417600, 27783883767582895999287296, 31020342677569438507597824, 4545852675953500341927936, 205637228450900988657664, 1314894617279243223040, 737116645152217984],[166152607884322428420096, 59303507194536716362842112, 33971117066104860993126400, 37928307696130154662199296, 5558175189325487760474112, 251430880552616175075328, 1607710403154710626304, 901266217974065792],[856092044965028167680, 1670384549666896023126016, 65570872389798219143446528, 48885739962506083668328448, 7163923820390808868093952, 324068891860767617318912, 2072175572221905600512, 1161640701764473344],[37572407611825618944, 64197156885316132405248, 10785425878560991575277568, 83411057242958638197243904, 10064085004379436313739264, 455261244637843235536896, 2911051488777862643712, 1631906069942949120],[7202014169196795904, 12305541829708990119936, 1859005149660557374128128, 43559713135075156482326528, 16637601015941776176840704, 752622314200391254802432, 4812450728116228194304, 2697811283925910528],[3075935326145422336, 5255620154602304831488, 793969503112612278173696, 17069436478908456666923008, 42818296652547638488465408, 1776972369767802582597632, 11362394940172566265856, 6369643870415099904],[1867415342392381440, 3190712635297769193472, 482022758704144124477440, 10362938159252725473214464, 83102168227955321583173632, 10502693228231809145241600, 60359938270583316283392, 33837171903304372224],[1331675371261466880, 2275333899610862125056, 343735976449390258683904, 7389930460195836045295616, 48673836573507820198035456, 65381406872582805824471040, 1616227035322200547655680, 793150762382107082752],[1034259679923260544, 1767161998724102094848, 266966160562004495958016, 5739467198508860849520640, 37803046989947705007013888, 33773953322107325342810112, 59270803024825276203794432, 159465691380470553509888],[846461348588760832, 1446285065203161235456, 218491101106875641364480, 4697308847417542918012928, 30938862605810620851814400, 27641361866031560004730880, 25305260613393506942058496, 59001291920903818260250624],[718028680779008384, 1226841791570962022400, 185339681901933819330560, 3984591240398624438353920, 26244542339340744936914944, 23447367831610593873231872, 21465720703369629784866816, 21378661716560415962431488]],[[21471466773136523910971392, 21593943765255018445275136, 23667476442888881087447040, 26354308606091024761094144, 3726717025864150520168448, 163935379030738980569088, 1012461375347352535040, 543564583487415936],[58976978354365387589550080, 25481114872848780793741312, 27927908516741096755167232, 31098402972912525043040256, 4397571173980702223892480, 193445730442603669749760, 1194716671026010783744, 641412784215031680],[173094382239367737376768, 59337589998658973970989056, 34170510464218303100354560, 38049691532374913029505024, 5380540820934592445808640, 236685799525050799357952, 1461766407770878246912, 784784948782146432],[923792940254080663552, 1726167516372865218772992, 65763975452521504119455744, 49093420066072787677085696, 6942215299696726380642304, 305382643374937115459584, 1886036638013470277632, 1012564769922290688],[41704058304823959552, 68262420760939338924032, 11074542536579152003203072, 83716679183402581803139072, 9770348110386550823452672, 429790002734935438262272, 2654373813952401375232, 1425065322720029952],[8138551676810444800, 13321419102342403325952, 1944248558400865394753536, 44305509913177685441380352, 16211618385350448061087744, 713136464684454569312256, 4404315469386187014144, 2364564181861009408],[3504679304696227328, 5736561453580582649856, 837245735654459571175424, 17507005971930320623108096, 42081514400170804816904192, 1698058047406131061456896, 10487169982838719119360, 5630292989426644992],[2135367532015678976, 3495231948034229665792, 510125807471013958516736, 10666851054009615734800384, 82790286373714915917561856, 10226249945322082210414592, 56738922888332562137088, 30461674626096394240],[1525468089430138880, 2496930725948590391296, 364424685317403514503168, 7620206195715649862369280, 48457917830256515035955200, 65195558667317773321895936, 1563653346542675405307904, 734649619702244179968],[1185989600967915520, 1941262420257211940864, 283325419992168991293440, 5924401413553087796215808, 37674066753314356274921472, 33579022772559275372838912, 59239448724184967552172032, 153025268469138771148800],[971294843022614912, 1589843769465259425792, 232036199230599321354240, 4851931700146226971279360, 30854087357359483602862080, 27500352133026927026896896, 25218981334705488200204288, 59013874914169796410998784],[824317974718769024, 1349267738400154189824, 196924354314475661164544, 4117734734482894363820032, 26185229938075940534878208, 23338983767076305094311936, 21402831249059607989977088, 21332768156404197200232448]],[[21518393649642564143284224, 21659305233626482423627776, 23779179414430903670145024, 26404559828103327721193472, 3601990949109167042854912, 154066024645393920294912, 918917728468878360576, 472402342244116160],[58965264925435670015508480, 25570726609810180701945856, 28073425682557362377850880, 31172919598943140958961664, 4252469080480274756665344, 181888576460493867188224, 1084863699833978355712, 557712771165178368],[180299624904465684889600, 59373080556553459543834624, 34372128156851365639880704, 38167040944484060464414720, 5206575566163707741339648, 222698060830238989877248, 1328269465403288977408, 682844162374983424],[996594592907850153984, 1783618471010042220904448, 65960734291273769950380032, 49296667681239097883492352, 6724829043356199376912384, 287637501528429394132992, 1715596934076341682176, 881963624050307328],[46272353239650983936, 72568145320462402977792, 11370137007438465624702976, 84018756018387833860390912, 9481777819595085281492992, 405558991089961252421632, 2418932712194564423680, 1243538396930956032],[9191667623598126080, 14415136148188890660864, 2032795843322050552791040, 45055424931851929900810240, 15791599558836100695851008, 675445608052831450824704, 4028655540926521802752, 2071073671415057920],[3990479867133915648, 6258201768921699188736, 882520040862263315267584, 17950182859216181845295104, 41349612055054920370356224, 1622171159112498869698560, 9675344321697940504576, 4973954879730250752],[2440005952814342144, 3826619874929880858624, 539622858623387506311168, 10975760933246092403802112, 82475681878423642442825728, 9956000681218028200787968, 53322819954493022535680, 27412492175480893440],[1746171084659371264, 2738490440926329569280, 386176857996005021319168, 7854717055777023832621056, 48238190160530091825692672, 65013305648959179146133504, 1512622748556878850031616, 680289483734971449344],[1358963162100550912, 2131238835460007788544, 300543359515473804787712, 6112958358605578547232768, 37541523857812237053853696, 33386327142764209351163904, 59209416006750404962418688, 146823209890730167238656],[1113701536166352768, 1746599195021871939584, 246302188691862230925312, 5009709831999294187503616, 30766141391092183453401088, 27360862209374400003702784, 25133776584753652170752000, 59026730711665300404699136],[945628489739260288, 1483013092227284992000, 209131763896005198610432, 4253674964634156335628288, 26123102890662976037060608, 23231727683591930984267776, 21340740244551917058916352, 21287208811769671888928768]],[[21565675036856519210565632, 21725517446264493499744256, 23891963215388516873666560, 26451587013426040383995904, 3480070370227916277547008, 144719926933913461587968, 833507234648936808448, 410244470235403328],[58953857849095064542773248, 25661486709673392122888192, 28220423197566491951104000, 31243769004522052345921536, 4110547874185929585328128, 170938551444171325964288, 984512100909153124352, 484567653990350016],[187777193089321075212288, 59410008311457628504981504, 34575962906165529790119936, 38280198372160269711310848, 5036287011958279393771520, 209435732858782852579328, 1206234706098998214656, 593697447859065472],[1074861159910961184768, 1842780872254572306890752, 66161165024453192690171904, 49495272569803926075867136, 6511784394981733371478016, 270794800563022980972544, 1559629210410437836800, 767634919759249536],[51321396520882683904, 77127341977267477676032, 11672302129367873361018880, 84317006175542273709703168, 9198418361179508058357760, 382519400908057946882048, 2203101499602323898368, 1084345966066931968],[10375170466201100288, 15592118976994961522688, 2124741250732584421294080, 45809188168594359513513984, 15377647693634581892694016, 639484784467881886744576, 3683080869335277240320, 1812777978719044608],[4540545531516949504, 6823668717396748664832, 929862735563904186843136, 18398832682202815124209664, 40622826915682147729670144, 1549221896021683038322688, 8922666600020368687104, 4391653101792490496],[2786097253818251776, 4187030950915952607232, 570567566386014990630912, 11289598761543761863376896, 82158620674212703129042944, 9691849500806712815255552, 50100868439910249398272, 24659179161320128512],[1997331085108681728, 3001649372115614826496, 409035375536801134411776, 8093424059024895249481728, 48014858263219581648633856, 64834623911320893112975360, 1463095384144647045513216, 629790332619713019904],[1556004107476491776, 2338409884589557809152, 318655594549974115811328, 6305114446614917464195072, 37405574486117773989642240, 33195866396888738385887232, 59180677109846424380506112, 140851614390498812231680],[1276030585876696320, 1917657235424586760192, 261319544757457235476480, 5170628305333830945865728, 30675148540567961267601408, 27222897833993306866974720, 25049627937268966252085248, 59039852365413128387690496],[1083976463289214336, 1629032509771973132288, 221988594199659764776960, 4392402067343916218187776, 26058261764180976171220992, 23125605954266009635389440, 21279432796272598766845952, 21241974751138267707473920]],[[21613321627417836955631616, 21792595237216648666546176, 24005814477901274342752256, 26495291275277359973924864, 3360950799305249623375872, 135874053779005768728576, 755572360743633158144, 355993881729885120],[58942766726460395480940544, 25753413634405996051824640, 28368886915515628413517824, 31310827744416698973814784, 3971805799043990919577600, 160569251668493877641216, 892898130082494021632, 420696001908512704],[195536192548292805001216, 59448403122602752555876352, 34782005460296903432339456, 38389006407476912848896000, 4869678933861548639125504, 196867808205573732696064, 1094748191161229377536, 515799251450504192],[1158981224982495494144, 1903699112529489268047872, 66365281551121610654613504, 49689023700731181299400704, 6303095979907158185607168, 254816941183778846408704, 1416993402734908538880, 667627626464219008],[56899515995685027840, 81953641087160004116480, 11981129637128976233136128, 84611144807407958511058944, 8920307926173808301441024, 360623666117568593133568, 2005366493235341950976, 944844252263647232],[11704412670184591360, 16858126441375328108544, 2220179943647294695407616, 46566521802272915037618176, 14969858161715729999593472, 605190445914742513991680, 3365360502624138297344, 1585616164639065856],[5162943005722294272, 7436301884826500202496, 979345383190248921497600, 18852813184107939947872256, 39901387796538810265763840, 1479121725706915062743040, 8225142792436890730496, 3875340950243817472],[3178991638443286528, 4578772511453721657344, 603014749699775882330112, 11608289188353717926100992, 81839364210759016344715264, 9433699999902286624063488, 47062816300503253647360, 22174017381296656384],[2282935411876087040, 3288162756678791987200, 433044148127215311126528, 8336283159388311804444672, 47788124891866482157289472, 64659487872371295472582656, 1415032263103023199289344, 582890145201162354688],[1780290083410619648, 2564191486935117594624, 337698648231282483396608, 6500841926564104158314496, 37266373988155501806878720, 33007638884347759206334464, 59153204681501051415691264, 135102810233513105686528],[1460927359169183744, 2104206237129388064768, 277119554252855928946688, 5334668724299737646235648, 30581232712382595253403648, 27086463693230607263858688, 24966517912501028472750080, 59053231832627843646357504],[1241633564606776064, 1788352497115644035072, 235522278236263662223360, 4533903552819633223368704, 25990809703460230980960256, 23020626081740193307557888, 21218896639150208113967104, 21197062199550644223737856]],[[21661338176693073191370752, 21860551267799374049050624, 24120715694094198675341312, 26535571643433410166259712, 3244624715174349136461824, 127506080244578253799424, 684504050592836091904, 308681572494245952],[58932000949953999002402816, 25846526328695099729379328, 28518801086809647802744832, 31373973269340117490728960, 3836238029871548471443456, 150755084798095205072896, 809314081287904296960, 364965471040414720],[203585990572956421455872, 59488295345270211697704960, 34990244420403369609265152, 38493307968726384538288128, 4706751378203478560079872, 184964201287680710934528, 992962412092263366656, 447782885326766848],[1249369368916626243584, 1966418528527489706229760, 66573095441624635243757568, 49877709500231138383233024, 6098773795241925229412352, 239667391206400926416896, 1286631192497779638272, 580214739965949440],[63059644836660125696, 87061315401294691696640, 12296710021201089418756096, 84900884069629247382093824, 8647478751491693805043712, 339825470244480014614528, 1824320145602255257600, 822689085316173312],[13196452444252452864, 18219267035251821510656, 2319207914304317459267584, 47327140397752688725458944, 14568318591592202615390208, 572500477691862613753856, 3073413402676353826816, 1385975848121529088],[5866692727120497664, 8099664804667357921280, 1031040748338044091760640, 19311974348409667877601280, 39185514938291081766240256, 1411783449286483598376960, 7579022802229199372288, 3417809835508869120],[3624689674677026816, 5004313801897822650368, 637020367096417712340992, 11931750523546798403878912, 81518169251298322113626112, 9181455418798553086033920, 44198900256269462929408, 19931782758342062080],[2607463187440438272, 3599912044335588704256, 458248100094721935802368, 8583245200058019838164992, 47558190650162502571130880, 64487870373562160930357248, 1368395251586130212028416, 539343802585525059584],[2035394160164675584, 2810102933548898451456, 357709942495846131040256, 6700108841271472236265472, 37124076759204563576160256, 32821641486709202022825984, 59126971666534206917312512, 129569347625520832970752],[1671368413988966144, 2307522235797006974976, 293734310021306020528128, 5501809186031731094847488, 30484517695980965558484992, 26951563461161425393680384, 24884429470553402786185216, 59066860654466241126203392],[1421157155638910464, 1962075931165983768576, 249760982108755518816256, 4678163969263872459669504, 25920850302804851299450880, 22916794973450194762334208, 21159120101872535699718144, 21152465708778621105078272]],[[21709730342597910006333440, 21929400060829185272184832, 24236649378375311470624768, 26572329879898457018204160, 3131082259386431063457792, 119594408833611817025536, 619738690942468751360, 267452418467544736],[58921569078586144230211584, 25940844567305359326183424, 28670148413213778292768768, 31433084229097051798896640, 3703836766755557075845120, 141471265153899019894784, 733104645338664927232, 316376261884574016],[211936223624802005417984, 59529715800322961873829888, 35200666177435138850291712, 38592946535487338625105920, 4547500756647056731275264, 173695744668229005475840, 900092023304619819008, 388440792860734400],[1346467804178379177984, 2030985414946226903711744, 66784615822514977272496128, 50061118111022969077628928, 5898823306459409398366208, 225310684200353176485888, 1167560840372957478912, 503868767642804160],[69859733739596193792, 92465304189422673068032, 12619132383153177099239424, 85185933410465019129233408, 8379957212595982209908736, 320079750663519474810880, 1658654510758792003584, 715803558480298496],[14870230848618539008, 19682016308703988285440, 2421921891511382080225280, 48090751106197625457606656, 14173108922403066285654016, 541354216366498084028416, 2805299651206339100672, 1210646014532833024],[6661874101291156480, 8817557443657735340032, 1085022747034804973207552, 19776158451434361293111296, 38475419933339772832972800, 1347121253900045657309184, 6980787568374646308864, 3012606030988129280],[4129916098022637056, 5466295501553169072128, 672641488200940317048832, 12259894723887957851242496, 81195287681173338403635200, 8935018752099736950407168, 41499825965274132119552, 17909530230419544064],[2975941994615703552, 3938912547361348648960, 484693152245004697075712, 8834255876494489766854656, 47325253800421716224114688, 64319742774688783815147520, 1323147056940436261175296, 498922028298075701248],[2325330818066906112, 3077773274015894339584, 378727786448958523441152, 6902878981333793258864640, 36978836057310111838765056, 32637869658048121605718016, 59101951359390838417260544, 124243987098406681051136],[1910700222333861632, 2528974386467785146368, 311196695175445591621632, 5672024084445230075478016, 30385126162430156720832512, 26818199082734492632219648, 24803344756925149101424640, 59080732236137601257439232],[1625423676510812928, 2151386594822869221376, 264733562323155048988672, 4825164163814027901796352, 25848483661060832017514496, 22814115600621129145778176, 21100088519025650546245632, 21108177056036395954470912]],[[21758507700251339530436608, 21999156609989079621173248, 24353597078936871361314816, 26605469565826962424856576, 3020311155938611311935488, 112118155689113421873152, 560755056676775788544, 231552412650596128],[58911480618330586450231296, 26036387854176783490351104, 28822909461157837744898048, 31488040061673578464018432, 3574591248675771263221760, 132693804529362980044800, 663663448815943811072, 274046343285898560],[220596795180266039541760, 59572695682188386093760512, 35413254888544589758595072, 38687766415374073123045376, 4391919947648160013221888, 163034183910602238328832, 815409801179227488256, 336706917777871872],[1450748034327075880960, 2097447040006058802151424, 66999849256258590627332096, 50239037660862153303785472, 5703245550141285305679872, 211712416208080452190208, 1058872287188958838784, 437239807056764224],[77363193538417033216, 98181237980866130477056, 12948484287485734358614016, 85465999871227819355799552, 8117763924427798428516352, 301342700316458114613248, 1507155036189164568576, 622349064378131712],[16746765048429889536, 21253234896683279581184, 2528419242848974771585024, 48857053880953317254758400, 13784301469887629495369728, 511692464277329536876544, 2559212065551074983936, 1056774649121786112],[7559741077749949440, 9594029200200010039296, 1141366392653303448076288, 20245200129200229474893824, 37771305666528809871998976, 1285050760556794594983936, 6427136690213406900224, 2653955571749581824],[4702201112085917696, 5967539669757118644224, 709936261789173311078400, 12592627390654156296421376, 80870966329083492919410688, 8694292854370308154458112, 38956748680159675023360, 16086398220593160192],[3394010397890456576, 4307321445040176758784, 512426201456759164370944, 9089255708520925842374656, 47089510082999347799130112, 64155075045686881032339456, 1279251209800714670833664, 461410446071400300544],[2654606742466449920, 3368948002363495415808, 400791361820538672513024, 7109111835025108497334272, 36830803772277229870907392, 32456317396651800631705600, 59078117554949952175603712, 119119700444074542628864],[2182682037202510080, 2770030743685950865408, 329540376778681226362880, 5845284144933639492206592, 30283179999304903915732992, 26686371221070064874684416, 24723246367027681457864704, 59094839898740300112199680],[1857666204476867584, 2357554792773459378176, 280469628886917757009920, 4974882564903897265078272, 25773813633844957614702592, 22712593539755425967112192, 21041790997577921600684032, 21064196239680602615316480]],[[21807674700581339872100352, 22069833415622982300073984, 24471536184951452957933568, 26634892817638391856234496, 2912296404342535169769472, 105057128611198187601920, 507071399757693321216, 200317239050978464],[58901746015238729513304064, 26133175380462516318502912, 28977062713031753973366784, 31538721300471467611258880, 3448487864013427004407808, 124399505662818329296896, 600429807091516833792, 237198235313525792],[229577881861085735157760, 59617266519427763056672768, 35627992414535988809826304, 38777612982561606331269120, 4239998397264577718910976, 152952170757241142509568, 738242824138875469824, 291640909645787776],[1562712658865723801600, 2165851658576178070945792, 67218799619072487969521664, 50411256538881114519896064, 5512037242340586173759488, 198839240612604765274112, 959722518567323041792, 379135887502873792],[85639376405126004736, 104225463696358652248064, 13284851609926696838365184, 85740788397385762098642944, 7860913850189775827369984, 283571766984128356941824, 1368694678002817040384, 540699276536415424],[18849360317376049152, 22940187118651991654400, 2638797871707053245857792, 49625741708899187658063872, 13401961003833014504914944, 483457500659107944726528, 2333468226509659701248, 921830560293804672],[8572849545976708096, 10433392402365258137600, 1200147737402755124297728, 20718926458614948055482368, 37073366270768185587269632, 1225489067332103621836800, 5914976593921525678080, 2336696135715241984],[5349970225508200448, 6511060109516737609728, 748963880315510126018560, 12929847778572611386081280, 80545446801446056178483200, 8459180540878303801638912, 36561254592992358957056, 14443428637087156224],[3867987128102818816, 4707446141258131046400, 541495097423489853816832, 9348180021150853191696384, 46851152543119533766868992, 63993835856505538646900736, 1236672049303529684205568, 426608683979915198464],[3028277084836445696, 3685496048862448058368, 423940706308173617692672, 7318762551534658590343168, 36680130244925217375780864, 32276977292034647844192256, 59055444577541498131709952, 114189670121836703121408],[2491533432730188288, 3032264341963853004800, 348799800570135787339776, 6021556506394509814267904, 30178800770823386589822976, 26556079836043398000672768, 24644118158811353730514944, 59109175469881605620760576],[2121515249438639616, 2581942091283177668608, 296999464743218354061312, 5127293812659753928622080, 25696940367729642604331008, 22612230523328916885602304, 20984214699296695760453632, 21020513247252801701019648]],[[21857240188521673536831488, 22141445754664634418200576, 24590445187889842018582528, 26660506263597204698562560, 2807021034788841444081664, 98391843684413966647296, 458242900107555373056, 173162121557918080],[58892375027617832053506048, 26231227006294649676496896, 29132584974650598175539200, 31585010285781635905355776, 3325510302753283584819200, 116565955803043411787776, 542885666542877933568, 205147169241213632],[238889947152435078234112, 59663460227853974536978432, 35844858195069915577188352, 38862332874642066872729600, 4091722218682557008969728, 143423254742707243843584, 667968865457633886208, 252413961787800672],[1682897332712535752704, 2236248521534238661541888, 67441467979536122997899264, 50577563677481340835463168, 5325190892001702317129728, 186658861241811509182464, 869331183391280332800, 328505323305952320],[94764099006978277376, 110615070044924900540416, 13628318381917841102209024, 86010002160109637309825024, 7609416417581913652330496, 266725650221090916532224, 1242228328218098925568, 469416749769835200],[21203842558685302784, 24750560121695659622400, 2753156109088417806024704, 50396500857179983333818368, 13026144836574236964290560, 456593089501790614847488, 2126502905804506267648, 803568925087018112],[9715197711052603392, 11340236298022979371008, 1261443809307587111813120, 21197157053138425528451072, 36381787097294772199489536, 1168354787972166241484800, 5441409230140523675648, 2056215091024463616],[6082643480864176128, 7100073147369351282688, 789784540816096129712128, 13271448816264705275330560, 80218965330007746911666176, 8229584683045368161632256, 34305342890369104216064, 12963399878697250816],[4404947606926251520, 5141752975971326099456, 571948616419804820013056, 9610958933819328062029824, 46610371362572965853003776, 63835992666986832845602816, 1195374712997204952350720, 394329479785710747648],[3452007755727421952, 4029417086182548832256, 448216695393668997054464, 7531781927974594588704768, 36526964177267918674853888, 32099840689443421244358656, 59033907130250974103339008, 109447276249373288169472],[2841986868051566080, 3317359419553299300352, 369010168136731142914048, 6200804530875481636995072, 30072108716832910317977600, 26427323506033579893194752, 24565943456288271593635840, 59123732176210298841071616],[2421044706009927168, 2826007238431741575168, 314354061264105796272128, 5282369581380508888072192, 25617964820983923706167296, 22513028609509184482836480, 20927347702264890124140544, 20977124706644834771795968]],[[21907211640786220111364096, 22214008265427547949367296, 24710299826674105015336960, 26682217046757052684173312, 2704465711942003735920640, 92103497617498032832512, 413859048811382177792, 149572696834542656],[58883377222504994700263424, 26330563044644220276047872, 29289451037564967422263296, 31626791064714466570534912, 3205639616205345718796288, 109171515634307995533312, 490552701976085856256, 177290531123496096],[248543745778449437949952, 59711309182246747579088896, 36063829116983929122848768, 38941774190768208121692160, 3947074295834080761085952, 134421873569028974313472, 604012987278272233472, 218296184872048096],[1811872762829562707968, 2308687884382262066675712, 67667852478024090717782016, 50737748837843397597200384, 5142694918964772956274688, 175140023822401748860928, 786976450872278908928, 284420965157851584],[104820203913148137472, 117367913292844016599040, 13978966630984020760985600, 86273342887991823745155072, 7363275642085619668090880, 250764296091159939252224, 1126787535117740015616, 407232005367891648],[23838811598298451968, 26692483588295925694464, 2871592600103758409498624, 51169011135184348039348224, 12656902922123174238748672, 431044484307988214972416, 1936860867238178586624, 700000408685368576],[11002379945632577536, 12319441551019091165184, 1325332544583038897487872, 21679704172997133704626176, 35696744700287173066227712, 1113568086093413421678592, 5003721257267179290624, 1808393666411956480],[6910744528661734400, 7738008841320589688832, 832459402092387565043712, 13617317138372198267879424, 79891752632649755442282496, 8005408298912158853365760, 32181408321702637600768, 11630674850374985728],[5012808201927777280, 5612876300879990358016, 603836431989869373292544, 9877517358133709618806784, 46367353697073858292482048, 63681511818774341910265856, 1155325126228827543961600, 364397871783129907200],[3932144086238075392, 4402849154452665401344, 473661021818259802947584, 7748116405403814270599168, 36371452545170602056482816, 31924897835974832999628800, 59013480173430383124152320, 104886091070556688351232],[3239345697777630720, 3627117967613710827520, 390207418543471308308480, 6382987752551418530103296, 29963222542244389178048512, 26300099434020094781423616, 24488705078716384843661312, 59138504477062317022904320],[2760822287437806592, 3091311968038511181824, 332565103680496513056768, 5440078488620827274117120, 25536988119187099677097984, 22414989770646430576279552, 20871178651353903448195072, 20934028620893446891110400]],[[21957594293925842773868544, 22287534379203871228559360, 24831072812233511011352576, 26699932760926257776951296, 2604608824742988809764864, 86173958253124582899712, 373541277138829246464, 129096927008847296],[58874763335964168365801472, 26431203466455404660129792, 29447633220609170391171072, 31663949153712036594581504, 3088854272796699714912256, 102195307266623299125248, 442989580237662846976, 153098457936596192],[258550323758766898544640, 59760846212981680695672832, 36284879434321934803795968, 39015786730624533854683136, 3806034394648028901277696, 125923342468410528235520, 545844326067436912640, 188645350415536192],[1950246781462436118528, 2383221018468095153405952, 67897948205663520859095040, 50891602898280225504755712, 4964533776210831029043200, 164252505909264130244608, 711991094227993493504, 246066145692218752],[115898163535337897984, 124502643569045146697728, 14336876216931836881797120, 86530511208490828877004800, 7122490256867036135161856, 235648889853589126643712, 1021475502073333940224, 353024836619265280],[26785917240360226816, 28774550045650036195328, 2994206185138616023384064, 51942946171557860889067520, 12294277965475981308198912, 406758429935742704680960, 1763190022661782896640, 609363482937653120],[12451755415410774016, 13376195264915735314432, 1391892715343685997297664, 22166372849981220085301248, 35018406835501275996487680, 1061050705229652214939648, 4599373680576740982784, 1589556615739556352],[7846020506436959232, 8428522633583352872960, 877050538097684923809792, 13967333129514642837602304, 79564033786974280500641792, 7786554639369961098706944, 30182224155734314057728, 10431062448151791616],[5700418973637892096, 6123627933523423264768, 637209082503630476541952, 10147775004830228138688512, 46122283523030847741493248, 63530358627285507174825984, 1116489986608119116988416, 336650464676532649984],[4475786479639114240, 4808076605939946356736, 500316171383609424347136, 7967708053580705834205184, 36213740421034653027139584, 31752137886862140319465472, 58994139024130617586483200, 100499882086043825995776],[3689548265189700096, 3963466707146241474560, 412428222519584594329600, 6568062073639628007538688, 29852260324364661139963904, 26174404384451852062687232, 24412387160148217547456512, 59153485027569883473248256],[3145964735368697344, 3379526596286136975360, 351664906015451291582464, 5600385244539002447462400, 25454107522474355577585664, 22318112474544796401139712, 20815694386381781525856256, 20891215294731152753950720]],[[22008398942262725919637504, 22362039575168563535675392, 24952737346490010299269120, 26713565444308955828322304, 2507426961489523688603648, 80585766627826684919808, 336940776622388740096, 111337890355305648],[58866544473472559237562368, 26533168289213628538683392, 29607101671806014884675584, 31696372111148479412174848, 2975130301441281523449856, 95617204345963750096896, 399789397544377974784, 132105435724374080],[268921028238786391179264, 59812104530833587082100736, 36507980731708936554545152, 39084222262823687227965440, 3668579279503524920033280, 117903842550265543655424, 492973063830511616000, 162896819669862272],[2098666619543543349248, 2459900224344704610729984, 68131747082269732934516736, 51038918145942428772728832, 4790688076108424613462016, 153967105410180218617856, 643758795654289293312, 212722089989562560],[128096736566493986816, 132038731686542047182848, 14702124664237740397690880, 86781206998529245928488960, 6887053848862759682310144, 221341846738393490259968, 925462359668307787776, 305807530218252160],[30080161528887308288, 31005835774269671342080, 3121095775771194401226752, 52717973705940124454354944, 11938305541645356301811712, 383683161697846051209216, 1604234939855561031680, 530099489970489216],[14082633495242811392, 14516006538176318406656, 1461203852629783267508224, 22656961026791530620256256, 34346932472606782304288768, 1010725994949578007248896, 4225991957904293363712, 1396426499541366016],[8901574153081112576, 9175507453903162572800, 923620887481426292768768, 14321370980192254898995200, 79236028116285826258698240, 7572927270798223950741504, 28300925653851549204480, 9351689008936677376],[6477666025331346432, 6677006996425507078144, 672117935573670498926592, 10421646400872521471623168, 45875341497979024516841472, 63382497467240254548213760, 1078836746622095364980736, 310934689762830778368],[5090873960496820224, 5247538375586280898560, 528225395260301674283008, 8190494551622615958552576, 36053970758551762104221696, 31581548857179445097660416, 58975859542290688114688000, 96282604071741716168704],[4199238596354686976, 4328464199585845215232, 435709955611491836100608, 6755979643434337797406720, 29739338812147439574712320, 26050234188234922490068992, 24336974095087783525744640, 59168666726156135062044672],[3582200202960164352, 3692437326071995564032, 371686498780556048728064, 5763252336010171709915136, 25369424262116262644023296, 22222398669430820704354304, 20760885942165710607220736, 20848685214549228967165952]],[[22059631927002639674376192, 22437537933949997284327424, 25075262980470406123618304, 26723027308383768242290688, 2412894555479687364083712, 75322110259294894030848, 303736330450721112064, 95947325588451392],[58858731065922286526660608, 26636478143254962024480768, 29767824628612779103748096, 31723950057120202810720256, 2864441423038924797771776, 89417820686547513507840, 360577267932837773312, 113902819839852064],[279667518549166739423232, 59865117672151426061565952, 36733101873322229795651584, 39146934779785031486275584, 3534682830048515669884928, 110340408059655939424256, 444947579523494969344, 140554573168719136],[2257821317887459852288, 2538778843770021369348096, 68369237733763145147613184, 51179488572915038503829504, 4621134720431880524529664, 144255627808082313084928, 581710667511270342656, 183756690321359360],[141523676925935927296, 139996496269824801898496, 15074786991260487238287360, 87025129743551714149007360, 6656955000604877658259456, 207806800926301896048640, 837980706312852340736, 264709880264008416],[33760228573686960128, 33395922267183886893056, 3252360225599355176878080, 53493755895037766502711296, 11589014223959417017073664, 361768401852137037889536, 1458830700219665481728, 460830299637513792],[15916477085803194368, 15744722532453127815168, 1533346164779136319488000, 23151259710850600554987520, 33682471820899518152441856, 962518933178320448126976, 3881356586353069916160, 1226082449745398784],[10092009038961588224, 9983106265090996830208, 972234199275840395542528, 14679298754725746604769280, 78907949087649157127077888, 7364430154223101071589376, 26530994238865801216000, 8380880675829410816],[7355584176726359040, 7276210137603762028544, 708615149338136814813184, 10699040917308734940643328, 45626704836071536514301952, 63237891846801467302215680, 1042333600354687969656832, 287108109571953688576],[5786276243279753216, 5723836591190469246976, 557432680495572886487040, 8416409193111003624112128, 35892284271240115086426112, 31413117694984535991648256, 58958618106214276348772352, 92228389738079305334784],[4775844267856349184, 4724308177635304800256, 460090662790685863706624, 6946688666573104423632896, 29624572503975611879915520, 25927583089958502010978304, 24262449416856385194295296, 59184044688257810903859200],[4075935015120357888, 4031951639010683650048, 392663482605604905680896, 5928637951156224968884224, 25283033868925539266330624, 22127845433544406428811264, 20706740334131424366952448, 20806430778268644081139712]],[[22111299718379365805850624, 22514043968943522716844032, 25198617790420035632627712, 26728233296899364800692224, 2320984221077870143864832, 70366819221358986133504, 273632378836076789760, 82619942316217920],[58851333835426998259810304, 26741153736310017105068032, 29929767979739753232728064, 31746575456558716316286976, 2756759112712416646922240, 83578495863699510657024, 325008049188380278784, 98132196162123936],[290801767848856902434816, 59919919522596011804459008, 36960208903183168721387520, 39203780718559397054251008, 3404316156763295683969024, 103210912594686447190016, 401351771298396045312, 121183247151646912],[2428444175535863496704, 2619911268035255313891328, 68610405369427295280824320, 51313110177306935025467392, 4455847033847000235769856, 135090872165916806742016, 525321978722889629696, 158614531526355680],[156296492105134833664, 148397131008258095448064, 15454935536869734692683776, 87261978904364380577595392, 6432177437345544228831232, 195008592830158960852992, 758321404037477433344, 228965851648216672],[37868842538138247168, 35954918191529778479104, 3388098196146749205118976, 54269949632591497730719744, 11246425721170590450057216, 340965353586306351890432, 1325897089493356249088, 400338371932245248],[17977124598540400640, 17068545034311341965312, 1608400451185657159614464, 23649053142456220411494400, 33025166368080475224801280, 916356144775954104844288, 3563394146995782287360, 1075923178854169600],[11433588585293281280, 10855725041128740749312, 1022954974721040709582848, 15040978471303229569236992, 78580004222049525499428864, 7160967720557587619381248, 24866242308267537596416, 7508057028444383232],[8346480536911531008, 7924642127353578782720, 746753630581765871501312, 10979862807755346363285504, 45376547195924661531574272, 63096504473578394208960512, 1006949473969484962201600, 265037807765766602752],[6571894828299427840, 6239745528975981543424, 587982719318734019756032, 8645380922247449768099840, 35728819413665052278915072, 31246830466953512463892480, 58942391388608364646760448, 88331551488168473657344],[5427662226141989888, 5153343441000398323712, 485609048630553556811776, 7140133658291271198834688, 29508074700334024099889152, 25806444844771190559997952, 24188797644271385105661952, 59199612735627634671616000],[4634329120696467456, 4400106082974498816000, 414630104375881252208640, 6096497526855973912707072, 25195033180361950914150400, 22034451272547125694562304, 20653247134201536181174272, 20764449834696109532905472]],[[22163413352703308626657280, 22591573089662684509503488, 25322769047990407343898624, 26729101997382273243021312, 2231666901640124657827840, 65704354753899130781696, 246357171814944669696, 71088343770645928],[58844364562227409132191744, 26847215447110177840431104, 30092894976839452909895680, 31764143080406420350304256, 2652052686934508954451968, 78081281055122226413568, 292764210903177625600, 84479468225347040],[302336066672867844030464, 59976544374149304681496576, 37189264922405802684186624, 39254619170392080780361728, 3277447717758397042393088, 96494054456197067571200, 361802538687517556736, 104401033092840656],[2611315335843530932224, 2703352943947773183524864, 68855231658374783714721792, 51439581268839153979621376, 4294794900447396446076928, 126446615992218347896832, 474109072649627631616, 136807986928084720],[172543259844522835968, 157262732056409495568384, 15842639784773125859704832, 87491454291114074920976384, 6212700179029729516453888, 182913254770495216156672, 685829612078360952832, 197901651786041824],[42453157244810436608, 38693481847712854835200, 3528408017964215232888832, 55046206882772200791736320, 10910555022892261376524288, 321226692594310571884544, 1204433097249261879296, 347548859386627072],[20291032740970921984, 18494047509978344849408, 1686448011467232492126208, 24150118977121360552132608, 32375148931739394724855808, 872165916404644258512896, 3270168763145597222912, 943633503785904000],[12944410421251360768, 11798046180069714427904, 1075848405214810991493120, 15406266194164740767350784, 78252395016822452830339072, 6962444941257629950279680, 23300798480716595724288, 6723632847076073472],[9464070194463408128, 8625926834210073477120, 786586989612013562363904, 11264011256687918606974976, 45125038575583282532974592, 62958297322106186398433280, 972654013710447065169920, 244599786814391943168],[7458774117794099200, 6798220901893843976192, 619920875369659803631616, 8877334370689200559226880, 35563712322096119544807424, 31082672457922441482600448, 58927156279711499104026624, 84586576712576379387904],[6163953106066642944, 5618069964605475520512, 512304454445720519311360, 7336255516474188184420352, 29389957594784520411807744, 25686812928788046865760256, 24116004050283748007084032, 59215363614488485383110656],[5265378300501743616, 4799073447398554468352, 437621232879592917696512, 6266783659557867965382656, 25105519511486644279574528, 21942215503095345107173376, 20600397542966531700293632, 20722739025785799695138816]],[[22215979288048523179720704, 22670138925331382062284800, 25447679928347025905549312, 26725552361938140568485888, 2144911667952821414658048, 61319787105157140971520, 221660998524829335552, 61118503471622448],[58837835068831865992380416, 26954683920087326425874432, 30257166540858235495120896, 31776550592764203533074432, 2550289446244779993071616, 72908925918388319944704, 263553839362295857152, 72669600665989808],[314283035923071100780544, 60035026937050383077343232, 37420229993007166590550016, 39299312113709127934410752, 3154043439538527201656832, 90169341293906412699648, 325947417156842422272, 89873358324853664],[2807264606518423584768, 2789160380592038789251072, 69103694604654271614943232, 51558702777480737997193216, 4137944902849898936795136, 118297599051154516344832, 427626467192406081536, 117909284418968784],[190403513195590647808, 166616325730240802324480, 16237966185532597941043200, 87713256443858609963532288, 5998497696647029347844096, 171487995149113922420736, 619901047187046662144, 170925081799268160],[47565181390468792320, 41622844153255203700736, 3673387546982009356156928, 55822175026521294839480320, 10581410552837611278303232, 302506556361619879755776, 1093511711455123865600, 301513571524146240],[22887542563341541376, 20028192667753663954944, 1767570550042025290366976, 24654228481912558097268736, 31732543723089517952892928, 829878207766387763445760, 2999873953770180182016, 827154113164363648],[14644597863131824128, 12815042363453972938752, 1130980306358454508847104, 15775012137898470981763072, 77925316880394020854956032, 6768767393983506182832128, 21829093218579831062528, 6018927635177533440],[10723625426078961664, 9383918589596918611968, 828169491781894111494144, 11551380436642141904568320, 44872345210664363835260928, 62823231708760426332291072, 939417569146976398737408, 225678377622973054976],[8459223686582661120, 7402409469938632753152, 653293145091520652640256, 9112189872348049520459776, 35397096634450365535748096, 30920628105665564712632320, 58912890093829068781780992, 80988117094075778203648],[6995044782654768128, 6121151025229187776512, 540216806580589403570176, 7534991222211959169482752, 29270330861053910425010176, 25568679387212318515396608, 24044052763478070805921792, 59231292621788871122747392],[5978003509440141312, 5231169127232615481344, 461672235981265224859648, 6439444688285259089838080, 25014584759162391465295872, 21851133174660728226840576, 20548178927695895552065536, 20681291267085732155490304]],[[22269005641160049303748608, 22749756727276490882809856, 25573313142757782211002368, 26717507753771607802249216, 2060686148615631750037504, 57198791978285600342016, 199314600944386539520, 52505787807911952],[58831756691917099090575360, 27063580335664604804808704, 30422541347807582949998592, 31783698882194731587076096, 2451434791071146154393600, 68044863967766092185600, 237108764695573299200, 62461969306381240],[326655636062657168015360, 60095402292202335258017792, 37653061083676833388429312, 39337724675743237818810368, 3034066841279989251309568, 84217074113481849962496, 293462360638749540352, 77307293917751888],[3017174405554667257856, 2877391158084160817463296, 69355768421770228240744448, 51670278563322896163274752, 3985260463357398234431488, 110619506214473270558720, 385464132637153427456, 101543478801406992],[210029191283728744448, 176481896550443182456832, 16640977976188758822748160, 87927087019168848148430848, 5789540072481150306615296, 160701181244056698617856, 559978466382826569728, 147516089607005440],[53262240421439692800, 44754832157607697842176, 3823134016156943974924288, 56597497220340646894632960, 10258994329299020511444992, 284760531312446755831808, 992275006171432091648, 261396709896175296],[25799169885593989120, 21678350533121558970368, 1851850076109890432008192, 25161146745562800832118784, 31097466422405255181369344, 789424659391864834621440, 2750824895429268209664, 724654528929525632],[16556509467778314240, 13911990867886814003200, 1188417048067105951318016, 16147060783753549387399168, 77598959079070315600412672, 6579841323512901373263872, 20445844997993633153024, 5386084079799307264],[12142139227745671168, 10202713946545113268224, 871556005590449027809280, 11841859574131394185527296, 44618629476373285203607552, 62691268370124741764186112, 907211177397954531033088, 208165725591291723776],[9586952406894090240, 8055658989906236014592, 688146115673363325124608, 9349863480967387034943488, 35229103309355681727905792, 30760680959937249135296512, 58899570733798821925486592, 77530989912755779141632],[7932446379860259840, 6665421948472222810112, 569386592569570554281984, 7736274008041682620121088, 29149302213189634059403264, 25452035429655623287963648, 23972928551752494640791552, 59247394804971568734666752],[6782152273727386624, 5698860661441959034880, 486819120924663681646592, 6614427106249444591403008, 24922324944380330715906048, 21761203504443961613746176, 20496583790086274697658368, 20640110248684485963939840]],[[22322502665405483014160384, 22830441952748592429006848, 25699629633078575094562816, 26704894734991349010923520, 1978956496861539397009408, 53327632417367575756800, 179107638287894577152, 45071413683581816],[58826141297825273023037440, 27173925777133803801673728, 30588975438779404913737728, 31785491884771018807443456, 2355452297997149391552512, 63473196365581482196992, 213182805616560734208, 53646234822917800],[339467167207530625499136, 60157705835093275113947136, 37887712026152381485940736, 39369725395021677906100224, 2917479159655565008830464, 78618330649603937927168, 264049666007701061632, 66446589567079720],[3241982767429900042240, 2968103936326108310405120, 69611423408630248073330688, 51774115726286269643227136, 3836701986753912674189312, 103388949463557518393344, 347244940832090488832, 87382205066079744],[231585654745596002304, 186884415470990956429312, 17051734997547996141322240, 88132649182221643328520192, 5585793163771194399260672, 150522320763211967627264, 505548365067331698688, 127218357166781872],[59607476451094790144, 48101893040400234446848, 3977743882497632447234048, 57371812767021014825566208, 9943302132282850864529408, 267945637999695565422592, 899929515641482510336, 226462120059589248],[29061921389276123136, 23452317015339849220096, 1939368799057708838813696, 25670632902102837857615872, 30470024265550228887699456, 750738597246019452272640, 2521451094470679855104, 634508759359198848],[18704967726908461056, 15094488317452733120512, 1248225480725905591500800, 16522251007819844249714688, 77273504695284736041418752, 6395573698821348223090688, 19146047141393853317120, 4817993355079849984],[13738504062363688960, 11086663826225185685504, 916801947379411393183744, 12135333025129058283814912, 44364049798735492137615360, 62562367535472940115034112, 876006553145435903492096, 191961302180926685184],[10857215228741928960, 8761528532046364803072, 724526922264886623862784, 9590267028215128054038528, 35059860585769318041518080, 30602813834929277218324480, 58887176531512167554351104, 74210177151691055431680],[8988973267854154752, 7253899282719861374976, 599854842965507828613120, 7940033621144122393886720, 29026978183676654394540032, 25336872272280830018060288, 23902617736287131290042368, 59263663072496426594336768],[7688905529969668096, 6204773854229320171520, 513098335240417259290624, 6791673153160240147988480, 24828830437501033124986880, 21672421479230952473362432, 20445601985549379842342912, 20599185858159632309026816]],[[22376477239076731542831104, 22912208137481632809484288, 25826586303369490749980672, 26687640899520674985410560, 1899687316017447914438656, 49693139956783244115968, 160847252549646581760, 38659305621024824],[58821001637597038665269248, 27285741005930158660517888, 30756422109671838550327296, 31781836707931916100173824, 2262303824497292385189888, 59178676210352397484032, 191550131189908504576, 46038679219170432],[352731274230150000017408, 60221973259810070157328384, 38124133444731164583526400, 39395186457361954931474432, 2804239472007320690491392, 73354948143221607235584, 237436030003743162368, 57067260421649624],[3482686544914679332864, 3061358460978733495877632, 69870625828641987721428992, 51870024914911720007270400, 3692227004378516335624192, 96583449146486253682688, 312622274432473825280, 75138119300449664],[255252778663380713472, 197849868048198377930752, 17470293509412065086799872, 88329648003688525820067840, 5387218769321609494790144, 140922042287958024781824, 456137876282641022976, 109631798398875264],[66670391167472156672, 51677118518665211281408, 4137312669620783227600896, 58144757497761112965251072, 9634323676741059821436928, 252020314512036961714176, 815741875261106290688, 196061878357873824],[32715639421066420224, 25358332929674139664384, 2030209019345933374062592, 26182440367719232871333888, 29850316141035318371418112, 713755034413225616605184, 2310289435899786690560, 555273304080263808],[21117509116168585216, 16368465855764588658688, 1310472857399157556510720, 16900416220898327447732224, 76949130596767567798337536, 6215872267345275540996096, 17924955174066186092544, 4308226030180443136],[15533707568556879872, 12040386039406477180928, 963963222716628628144128, 12431680361455466905075712, 44108760581153628851535872, 62436488988194660077797376, 845776080128073722232832, 176971411278285537280],[12286974063270623232, 9523799152586792108032, 762483203909466382663680, 9833308209899866616233984, 34889494013694634243391488, 30447009011079493160271872, 58875686000065880690524160, 71020812954529800650752],[10178883569198827520, 7889789805970412535808, 631663069857430462529536, 8146196032741894386614272, 28903462766741195344314368, 25223180105877930270261248, 23833105445050152556429312, 59280092594038851896344576],[8710599098700730368, 6751702729048246452224, 540546881156215075766272, 6971122848419227361083392, 24734193589476566520299520, 21584784657667482651197440, 20395225605791405221871616, 20558520164704166749405184]],[[22430939286051265395556352, 22995070514855962390560768, 25954139786438317954826240, 26665678986779022795472896, 1822842053873241698598912, 46282708210784573325312, 144356769313385021440, 33133334531324276],[58816350384638540900204544, 27399047035302721225752576, 30924832185664618272653312, 31772644154973505600880640, 2171949641978021471584256, 55146693217105844633600, 172003730526788321280, 39478974012002944],[366461960847085390528512, 60288240583466818421653504, 38362272657215966257610752, 39413983907689800816132096, 2694304818311264588529664, 68409505624387290660864, 213370729674830905344, 48973690663312864],[3740344869437521264640, 3157215566245673488613376, 70133337791865456661889024, 51957820634155587085533184, 3551790319177688445616128, 90181414576812061622272, 281277785239588339712, 64559985644602064],[281226132451835936768, 209405282446873118900224, 17896706004161741658783744, 88517790860702630702743552, 5193774798616360174747648, 131872074712186412335104, 411311857149896491008, 94405918229316896],[74527436154390953984, 55494269618149302206464, 4301934806042353109827584, 58915964165106602289922048, 9332042791364929542684672, 236944398229981727031296, 739034709887917228032, 169626158783162144],[36804378395820019712, 27405103452035108306944, 2124453014963982620950528, 26696317090510882843131904, 29238432697100037053743104, 678410670018969504579584, 2115977572998796541952, 485667510574082432],[23824657645364899840, 17740204723976479440896, 1375226752122747032174592, 17281384519885331489619968, 76626007416257167516237824, 6040645606733381304844288, 16778074522789854838784, 3850969778550871552],[17551046941787140096, 13068778175202880126976, 1013096164544618700996608, 12730776468747685048877056, 43852912147766136639848448, 62313592118101132615614464, 816492797133952510853120, 163108754121341796352],[13895074144648755200, 10346484875045340446720, 802063054625580697780224, 10078890651875058428936192, 34718126375766640778280960, 30293248234745320951513088, 58865077901642754802319360, 67958181469823520735232],[11518028202681860096, 8576500085484502908928, 664853226930378928816128, 8354683506654870149005312, 28778857498529856858619904, 25110948231464741513461760, 23764376472105031187824640, 59296679501280706333507584],[9860954067151763456, 7342617322311640940544, 569202212114012206792704, 7152713021273165023674368, 24638504690588618445553664, 21498289701656067198418944, 20345446347436980392951808, 20518111959178954581999616]],[[22485898582951247692693504, 23079044298571613999202304, 26082244341964887203774464, 26638944863632434359435264, 1748382926467027869630464, 43084273268874224336896, 129474441989324554240, 28374868804088536],[58812199912159537644175360, 27513865285652812958531584, 31094153981788432696868864, 31757828913880898371321856, 2084348540789727764152320, 51363257304524716507136, 154353980552384610304, 33827324375909404],[380673598767475908935680, 60356544171823185921048576, 38602073579060491079122944, 39425997863227107129163776, 2587630323793252250025984, 63765305815708817424384, 191623921268087717888, 41995188719603032],[4016082738569985654784, 3255737176641410621767680, 70399517138726116275519488, 52037321552288879206203392, 3415344151460905694003200, 84162124041176423071744, 252919295606175203328, 55428327943204648],[309718242294857007104, 221578757374060431147008, 18331021019168067962273792, 88696787841010000772202496, 5005415443024317085908992, 123345225755137104936960, 370670155604807057408, 81233924419961520],[83262651588719738880, 59567801812377227231232, 4471703459442914880389120, 59685062846063935431376896, 9036437602455323710324736, 222679106017144281759744, 669182762218719674368, 146654218331980448],[41376814050724888576, 29601818005698508750848, 2222182923566894452572160, 27212005812766745043140608, 28634456458439585985200128, 644643885419879141998592, 1937247654746153811968, 424555975680378880],[26860223025682776064, 19216352245583399878656, 1442554974331690209509376, 17664978850499151584559104, 76304299541814579684179968, 5869803173379573054177280, 15701148609968286466048, 3440972789966386688],[19816362951905615872, 14177030858829492912128, 1064257468082099520012288, 13032491655207667479085056, 43596650698541936278503424, 62193635969817178781253632, 788130380378935771791360, 150292031883819220992],[15702436682865817600, 11233843967840602816512, 843314968916595411255296, 10326913951492616059092992, 34545877507408154578649088, 30141512577226582484058112, 58855331540241085047504896, 65017720176194741075968],[13024015449320783872, 9317646703333970280448, 699467694450124578095104, 8565415009430196721811456, 28653262640299484936929280, 25000166114349190970605568, 23696417640245773796900864, 59313417149286745471188992],[11155220105521852416, 7980672339159512252416, 599102183090543344484352, 7336377179306660361928704, 24541851377375029399388160, 21412931884591570598494208, 20296256213600997019222016, 20477955770254964505444352]],[[22541362205430991571386368, 23164143404702035496402944, 26210850619120434385256448, 26607376446931461837160448, 1676270937623889541332992, 40086297006443258183680, 116052293440767000576, 24280608336058388],[58808563190584173278527488, 27630217052467106871771136, 31264332942658416404332544, 31737309408824822402646016, 1999457913729246577033216, 47814981446404874960896, 138427309880757649408, 28961937714262960],[395380928788124537978880, 60426920726838192721887232, 38843476658012151485562880, 39431112746618927393538048, 2484169323013091866181632, 59406356729988974116864, 171985053704696659968, 35982931528975632],[4311094694597292457984, 3356986309747138749267968, 70669117324037439866535936, 52108350806923631589851136, 3282838285066243401580544, 78505704278227547062272, 227278838656674267136, 47551567494989104],[340959937417822208000, 234399490048597168226304, 18773282948504181406695424, 88866352149475407744204800, 4822091348688537613500416, 115315359621834923311104, 333845053109039071232, 69847486328294448],[92968355666269569024, 63912890540351039733760, 4646710367164662005366784, 60451681354723980837126144, 8747480722388630246522880, 209187012925762048098304, 605609258549273427968, 126706338802609040],[46486687491736453120, 31958170583421656498176, 2323480620421125802819584, 27729244345348298033332224, 28038461952203723838062592, 612394737669320894054400, 1772920401855982075904, 370932659856858368],[30261625025154437120, 20803938221180883828736, 1512525479491222514958336, 18051017181187203500343296, 75984165117771126679797760, 5703255346667715223879680, 14690147522006711533568, 3073491335721131008],[22358294900836458496, 15370641380339139739648, 1117504122378875513602048, 13336691769248089487966208, 43340118267896399493332992, 62076579292895205954420736, 760663130465663243517952, 138445537442977513472],[17732268978054318080, 12190390570042481704960, 886287785808094279237632, 10577273749120412981133312, 34372864213284576259211264, 29991782460010907295547392, 58846426789876969727066112, 62195009817556128104448],[14716389645186703360, 10117066111380371800064, 735549207485168173973504, 8778305927374928311484416, 28526775880166785612251136, 24890822340978623817711616, 23629215292594694098255872, 59330300456445006929985536],[12610335382950381568, 8669218458599027638272, 630285173244585868001280, 7522047493119005375332352, 24444324995215149951352832, 21328710726264033176977408, 20247651554470571091689472, 20438057101048181994553344]],[[22597341206723755390271488, 23250383017739875778560000, 26339908673901367398498304, 26570916954057432172068864, 1606466177764718104543232, 37277757068039281442816, 103955057640321531904, 20760682239797088],[58805453943608752788733952, 27748123366023594548133888, 31435311615105505934966784, 31711007987567525529387008, 1917233864489384745631744, 44489065025009763745792, 124064956767586942976, 24776794924761772],[410599066835621079154688, 60499407236129537474428928, 39086418833944653160513536, 39429217531695482902937600, 2383873484303071436603392, 55317352994284725338112, 154261389936498769920, 30807271632918484],[4626648747915545673728, 3461027079509207934828544, 70942087301520340268613632, 52170736309760421051498496, 3154220213612679729774592, 73193109503095607394304, 204110829505678508032, 40762615780852408],[375201796359657422848, 247897804143027692765184, 19223531854394231776870400, 89026200516108969838641152, 4643749790693562928594944, 107757373904442236076032, 300498873764326604800, 60012103049600008],[103745891229689085952, 68545457069316523425792, 4827045663203840799801344, 61215445663685175926587392, 8465139442191370679222272, 196432029532155344322560, 547782499766544891904, 109396682300178192],[52193288074801037312, 34484380486134707257344, 2428427592298899854852096, 28247765853731593327214592, 27450515842867506029002752, 581604950368636813443072, 1621899515818914611200, 323906707736140288],[34070246971446878208, 22510391721942329589760, 1585206276012435723780096, 18439312688040658614616064, 75665756056102238083350528, 5540913468531517419421696, 13741257239962318798848, 2744242383292344320],[25208558858574503936, 16655427685267913310208, 1172893338440750040350720, 13643238324561886897504256, 43083452682388042808295424, 61962380598130827616845824, 734065965090937621184512, 127498787781318918144],[20010293997564784640, 13220906697093002821632, 931030633748487232028672, 10829861853069236032765952, 34199200336734626322055168, 29844037894253133239943168, 58838343772502419245629440, 59485768345418385588224],[16616826629355503616, 10978824923572605026304, 773140795907364450467840, 8993268007667592255766528, 28399491927868458242408448, 24782904422547312563191808, 23562754793930325858713600, 59347326419520731631058944],[14245093404024991744, 9411808282722340700160, 662789779169152572850176, 7709651525781334838476800, 24346009268981033368289280, 21245620249689226565648384, 20199623573294373585027072, 20398410745817571509927936]],[[22653845726867697141022720, 23337777735218013948346368, 26469365698652851606126592, 26529512731693389495402496, 1538927759659650456223744, 34648127734345080242176, 93059167642093092864, 17736970202890852],[58802885836367891057868800, 27867605425389067804082176, 31607029920301654946611200, 31678851402333859419783168, 1837631331952201929064448, 41373277412447192350720, 111121812645918507008, 21179689543025288],[426343517259483165229056, 60574040924484541922410496, 39330833495963649842348032, 39420205979185413944770560, 2286692932750201573081088, 51483656933107495337984, 138276627761820942336, 26355366037663432],[4964090588945128095744, 3567924697811307431198720, 71218371410533139808780288, 52224311049181224459304960, 3029435286486514571149312, 68206100065626831716352, 183190357322795712512, 34915871177657500],[412715702787536060416, 262105177469848265949184, 19681803278787215280308224, 89176053604835901784981504, 4470334848097016000544768, 100647175840414203641856, 270321746705871896576, 51523013669710664],[115706434676406648832, 73482194620724925169664, 5012797701964426679156736, 61975980333547834329530368, 8189375927712526444265472, 184379378061715003408384, 495212658656354369536, 94386962544774336],[58561978584853700608, 37191213434082330411008, 2537104807469309231104000, 28767299155240836476698624, 26870677075471119805317120, 552217902149399025287168, 1483166384201084960768, 282689805089173408],[38331821027013828608, 24343558253706802626560, 1660665328542073617383424, 18829673950505125657182208, 75349218057533778963726336, 5382689879064562460786688, 12850869234483853262848, 2449360879413085696],[28402251289762033664, 18037542706919092781056, 1230482473979181914914816, 13951988632881181237444608, 42826787520939021486260224, 61850998219625982593073152, 708314409510289287413760, 117386199935594283008],[22565001127844884480, 14330454560547260071936, 977592872123561712549888, 11084566361474529822244864, 34024996781163920855400448, 29698258613971983322316800, 58831062714758979790045184, 56885854024984564858880],[18749348545005125632, 11907231284491420958720, 812285777904937860071424, 9210209962057923492315136, 28271504188205119752372224, 24676400359047615800672256, 23497023329792612714414080, 59364489018203757636222976],[16080337971871129600, 10212210995185108123648, 696655129489037930266624, 7899116528037495507517440, 24246994034393750347710464, 21163661060021072038985728, 20152170917781756417409024, 20359024424349183516868608]],[[22710883387280595653492736, 23426341534245733944786944, 26599165892628184978948096, 26483113299575861818687488, 1473613911376102107906048, 32187364874675474661376, 83251825983720783872, 15141622111225878],[58800872351518298285801472, 27988684664772974683881472, 31779425115374723648192512, 31640770967149211667136512, 1760604190920517670141952, 38455940905255301021696, 99465343396392075264, 18090493812904284],[442630181430466977988608, 60650859243082359970463744, 39576650417655575851565056, 39403976848723577508200448, 2192576370873694832033792, 47891279472925236789248, 123869614065693556736, 22529078072268072],[5324847944607206473728, 3677745472692191691276288, 71497909266495323815018496, 52268913389468649101721600, 2908426854197206173351936, 63527220830814559272960, 164311591036689350656, 29884557973038768],[453796505297125113856, 277054269194948115955712, 20148128055307367704690688, 89315636422283118279393280, 4301787579406043330904064, 93961658045416029028352, 243029512828913188864, 44201565571069784],[128971868188993388544, 78740594673405332029440, 5204052879012098614493184, 62732908949730985817145344, 7920147418861560230051840, 172995567471303927529472, 447448771751037304832, 81380800191832224],[65664764208920469504, 40090003002225212784640, 2649592581929015059677184, 29287569026988935080837120, 26298997026641328193142784, 524178613074801715052544, 1355775064221734404096, 246584785951514176],[43096846606080229376, 26311717260221017489408, 1738970457713002663641088, 19221905157616652322340864, 75034690641506035247874048, 5228497949477149517807616, 12015570356135843069952, 2185360184400431616],[31978179271639896064, 19523489019573464727552, 1290328954995667537756160, 14262795946328095255953408, 42570252086442148707172352, 61742390373261659200290816, 683384580823880950611968, 108046756445787832320],[25427919047795675136, 15524389118692418387968, 1026024025131248328376320, 11341271735257881666125824, 33850361357449310402248704, 29554423941247504887054336, 58824564254481271180230656, 54391258071407043543040],[21140556519938269184, 12906845620529952456704, 853027683992964087939072, 9429037259263349654290432, 28142903717460416024018944, 24571297736545325209878528, 23432007968414078748065792, 59381782925691785486270464],[18139163254895132672, 11074418953716582318080, 731920581480446706057216, 8090366307100710687211520, 24147364546262197562507264, 21082831031788384903233536, 20105289921209110521446400, 20319895899533250907865088]],[[22768465453293190206455808, 23516089599720240518791168, 26729252678096952515100672, 26431673715000333167493120, 1410482192259265761116160, 29885893520917797011456, 74430147924695416832, 12915758367061712],[58799427531553353739796480, 28111382330448753979293696, 31952431472709378250899456, 31596702431550807109271552, 1686105336890766582087680, 35725913336526671970304, 88974586372041261056, 15439634213184986],[459475360163682167291904, 60729899886418433752956928, 39823795678817927320043520, 39380434094137884473819136, 2101471197478439545208832, 44526860948537213976576, 110893149127441268736, 19243131427626176],[5710435053066147332096, 3790556803719145891823616, 71780635655637855199297536, 52304387365325103033221120, 2791136412748377667665920, 59139779354563841097728, 147286294870626140160, 25558382569029300],[498763783678499291136, 292778946514987283120128, 20622532121758739353042944, 89444678725827858981191680, 4138046198078149417238528, 87678673817436042559488, 218361771834100776960, 37892009625805776],[143675718431814615040, 84338973395401333276672, 5400895449051976792276992, 63485854565817858580807680, 7657406431368879131328512, 162248367622223946579968, 404075922783105384448, 70118723744769864],[73580907863580942336, 43192672348885017952256, 2765970442014016529235968, 29808296524002883132194816, 25735519662747769452363776, 497433729164370243485696, 1238847552559304146944, 214975464762886016],[48421044009130278912, 28423599944632738250752, 1820189236439195750236160, 19615806324405778486657024, 74722307184195126457008128, 5078252113218242391048192, 11232133175186821218304, 1949096193979709440],[35979219037340798976, 21120133800602411991040, 1352490194447424982876160, 14575509611208961182138368, 42313971395225108862730240, 61636515199110972174237696, 659253172850532624105472, 99423695780656775168],[28633912252832575488, 16808370892844973424640, 1076373712015021156859904, 11599858874494391970430976, 33675398644486334150868992, 29412512679927801637240832, 58818829678910982800277504, 51998098342099048988672],[23819883244315623424, 13982491412961356152832, 895410166835029550825472, 9649651839442984026243072, 28013778097615627471552512, 24467582765904678348652544, 23367694605217399155195904, 59399205798832301240483840],[20447140039793164288, 12002660008598232367104, 768625810905247317491712, 8283322822055559629373440, 24047206190329699051241472, 21003129449388564979646464, 20058978421484169604366336, 20281033691464404993835008]],[[22826602475934359335469056, 23607036019540989363355648, 26859566130827695482732544, 26375152137562649171853312, 1349489431599900474212352, 27734589316915229884416, 66500351372470157312, 11008328247971436],[58798566115093705230647296, 28235719401907938006138880, 32125980233150295542071296, 31546586124679088900669440, 1614086787301640408924160, 33172571136475881537536, 79539221269755150336, 13166755336693976],[476895761256548023664640, 60811200796116629296513024, 40072191597979579304640512, 39349487059257339674624000, 2013323625524004332240896, 41377651879608250793984, 99212876654477443072, 16423490855269766],[6122457420235619172352, 3906427176414525521920000, 72066480433658653694754816, 52330582970570592516833280, 2677503746705317129355264, 55027823909176334090240, 131942448593994629120, 21841475330385736],[547963740704606715904, 309314310865454765178880, 21105036333364559426355200, 89562915430097170345230336, 3979046247640895282216960, 81777012081152594280448, 196080063614666342400, 32458681173930612],[159964169725120380928, 90296498191772269150208, 5603407341357125922193408, 64234440152588705664598016, 7401100960540689489199104, 152106782629833117532160, 364712611224808914944, 60373758298660184],[82397596981368913920, 46511756224032506118144, 2886316983540618448863232, 30329199306960234199646208, 25180281704571238701072384, 471931505115559775698944, 1131569339473964826624, 187317607609310304],[54365847049730818048, 30688407399330765340672, 1904388882841941139521536, 20011173518031513565790208, 74412194964514021002182656, 4931867895037969163091968, 10497506863009199292416, 1737735199113214720],[40452705853023510528, 22834724095943686225920, 1417023508102492289236992, 14889975233132147987447808, 42058066182379163350990848, 61533330787199311358722048, 635897447468950787981312, 91464246600918089728],[32221503902867312640, 18188379147036839116800, 1128691580302942202232832, 11860205268620015717842944, 33500210061752739645358080, 29272503299688152002723840, 58813840647955002387595264, 49702622548728072896512],[26819870277424414720, 15139267575798357295104, 939476998286610136039424, 9871952833949145877184512, 27884213313914375042498560, 24365242030905069634846720, 23304071183895655104905216, 59416752300414753493221376],[23032562787412262912, 13001410051133795205120, 806810872928799255691264, 8477907280323420155281408, 23946607022590204986785792, 20924559332402943861194752, 20013239333122803874398208, 20242446696415921895899136]],[[22885303222146615274897408, 23699194372385397614313472, 26990043499476674437709824, 26313510497107168389496832, 1290591852378394290290688, 25724764330560474578944, 59377016786640429056, 9375106269116938],[58798302871086128991043584, 28361716954617681744494592, 32299999835307821118783488, 31490367354888175881289728, 1544499793788032415432704, 30785792681532612149248, 71058708462872330240, 11219542160217040],[494908513198088837398528, 60894800129590286090240000, 40321756690844417397882880, 39311050683075345361403904, 1928078799124455586004992, 38431493757551182348288, 88706252879715516416, 14005933482155112],[6562616905655932420096, 4025426157035154915196928, 72355368427981260596445184, 52347356440333386315202560, 2567467070684816964845568, 51176121403621439963136, 118122964339388891136, 18650572282608256],[601771230754793324544, 326696723705781972631552, 21595656277084478283710464, 89670087011060350342660096, 3824720776047149195460608, 76236372027834472857600, 175966173430466838528, 27783503869996776],[177997157953067024384, 96633214351688930951168, 5811667972929240113872896, 64978289051877944823119872, 7151174686505377908916224, 142541023452148757692416, 329008290748401254400, 51947501846889368],[92210666101547892736, 50060423241433882820608, 3010709727658349281935360, 30849991978942613635989504, 24633312797901541259345920, 447621785224161999716352, 1033185218484058587136, 163130816318616544],[60998938000778190848, 33115829032555712086016, 1991636149917028091691008, 20407799093172770132983808, 74104475218341050961625088, 4789261937020512585646080, 9808808468579428073472, 1548724182233362176],[45450857923256098816, 24674902378633664397312, 1483986027486983508459520, 15206034850939816520974336, 41802652913083029420769280, 61432795202318137301139456, 613295227119965459972096, 84119355018436493312],[36233227250050990080, 19670725396811336384512, 1183027239235537042669568, 12122185179795757274759168, 33324894003370105904300032, 29134374157813207521034240, 58809578857507327745982464, 47501201066226450694144],[30176468573447475200, 16382560202471526891520, 985272000751003085307904, 10095836553424937710256128, 27754293308354160813408256, 24264262195387884929810432, 23241125708773951019155456, 59434416929626328687181824],[25926710960765440000, 14075401239645241999360, 846515963888613002838016, 8674038036978797578813440, 23845651083214123903746048, 20847121693013252876795904, 19968073705761578195877888, 20204138476580226048458752]],[[22944579226539607571038208, 23792579579584779223302144, 27120621288611368144994304, 26246716641604958886559744, 1233745254969266751406080, 23848153998689740783616, 52982402579478134784, 7977812110417810],[58798652443262483051839488, 28489396209779883108204544, 32474415931327289707462656, 31427996577979980668993536, 1477294938667123088556032, 28555941396261816500224, 63441488308732542976, 9552686346624366],[513531173955753213952000, 60980736210101935095676928, 40572405647350740578992128, 39265045706804757373386752, 1845680908907755417370624, 35676799866736086089728, 79261588691130400768, 11934794032839492],[7032716991202335916032, 4147624387126232482840576, 72647219343945382852820992, 52354570526456822087286784, 2460963169030509338558464, 47570135247738088980480, 105684492669510434816, 15913416237351898],[660591919376388325376, 344963831779068806692864, 22094402087556265118007296, 89765939906811931901558784, 3675000508908488179580928, 71037337512512690585600, 157820551413287419904, 23763790334895424],[197949546598729252864, 103370071735194433355776, 6025754059750340418338816, 65717025434386155805081600, 6907567180476143816933376, 133522479792956970631168, 296641064050045747200, 44666654549605552],[103125377179824504832, 53852498376300261539840, 3139224973645898626105344, 31370386430600846925365248, 24094635689520616506916864, 424455982543393739767808, 942995325576042774528, 141991286959150944],[68394826616877015040, 35716061265018065256448, 2081997212087645796040704, 20805471936204843903877120, 73799263201183682497871872, 4650352020763783978811392, 9163314440339756941312, 1379763796178322688],[51031235862098386944, 26648722376182495969280, 1553434609746617848299520, 15523527116256295719534592, 41547843790293491561529344, 61334866524619414406430720, 591424881281255595835392, 77343426110645878784],[40716006764142690304, 21262067088801860157440, 1239430184466158821834752, 12385669764629012802437120, 33149545767860877360365568, 28998103410465833245212672, 58806026246794711813586944, 45390319231634769969152],[33929363250128506880, 17718053783699690881024, 1032838932254056425455616, 10321196058703915374346240, 27624098464514393786810368, 24164628665033142661283840, 23178844262400923334082560, 59452197867391000774705152],[29164150176642396160, 15229639813051539521536, 887781757249045970026496, 8871634567367560152481792, 23744428982480334569340928, 20770824791330411356618752, 19923488985225980974989312, 20166133177378022285639680]],[[23004441072221660500721664, 23887205493456068874862592, 27251232694858470972719104, 26174741922064172681527296, 1178904969031682350907392, 22096899531067164196864, 47245800608458153984, 6783340399448321],[58799629950730427627995136, 28618778151088175926214656, 32649151155478991869050880, 31359429316030951262781440, 1412422218211166993252352, 26473848758898922618880, 56604238890749485056, 8126983044052924],[532781733340882344607744, 61069047486867132785885184, 40824049307500018495651840, 39211398867803956429455360, 1766073304775182088404992, 33102536171486932107264, 70777161356664545280, 10161867759797988],[7534668192016733569024, 4273093575928111465234432, 72941947675824258843410432, 52352094766009864186494976, 2357927533445548171329536, 44196003220581083250688, 94496313969958387712, 13567357434866212],[724864575627928666112, 364154591608150526263296, 22601278265337151381045248, 89850226914133589668921344, 3529814021259367976796160, 66161351287869808836608, 141460841894948519936, 20310313962468612],[220012388404190117888, 110528951395724388466688, 6245739426536292213587968, 66450274760548969070198784, 6670214111562043507081216, 125023691430324300939264, 267315529418313498624, 38379966192773920],[115257260619697438720, 57902485625651509329920, 3271937648913337917898752, 31890092193063050776936448, 23564266408048857505071104, 402387056436708267524096, 860351408536046534656, 123525401032150832],[76635475720278491136, 38499826453016026808320, 2175537548813741766737920, 21203977717662872057675776, 73496668258914213451268096, 4515057085842682330218496, 8558452479005478092800, 1228784266748211968],[57257239820382035968, 28764665131192278843392, 1625425744407734473719808, 15842287477377826792931328, 41293746758168516208099328, 61239502904219196618440704, 570265310962536142602240, 71094105801483780096],[45721570711952842752, 22969421420368368762880, 1297949715059648426409984, 12650527154439808870252544, 32974257374051638758604800, 28863668813889890703900672, 58803165405257554771050496, 43366582088553927278592],[38122328889199345664, 19151744442431975718912, 1082221479897908799078400, 10547921895369703224770560, 27493707344618310319734784, 24066327082336553275490304, 23117215157332031693651968, 59470090414156860142649344],[32783036474587508736, 16469411888057722863616, 930648973523934926340096, 9070613425324436850999296, 23643025936844500336902144, 20695673678349681540726784, 19879491357843427692642304, 20128440006130208568508416]],[[23059114720775607764910080, 23973899415503659824316416, 27369375807900845753761792, 26105137089555221039808512, 1130978795662840042618880, 20614210044098900918272, 42568801354969006080, 5853449163401272],[58801068627523882572578816, 28737322350016839060291584, 32807452866919243823710208, 31292019981062735403155456, 1355695277547490686009344, 24710089450243043098624, 51026883252896038912, 7016482907211898],[550755318603804718399488, 61151026974959686404538368, 41052506474332662586671104, 39156220328303584784416768, 1696403844105157629444096, 30920142177825189789696, 63850779992029290496, 8779840700946482],[8017945642813159899136, 4389492521963587299704832, 73211010398701608184578048, 52341402149969258126245888, 2267638578713367924441088, 41331966739750202638336, 85351428844021104640, 11736300620638004],[788108855696392585216, 382347138363796911816704, 23066885301473961345810432, 89916319761990183416758272, 3402300269119055822061568, 62013304448921599213568, 128058850317528793088, 17608810828538152],[241966206002465472512, 117388715755565427458048, 6449916171727063891312640, 67108651677747532703727616, 6460798722140929435631616, 117760175895077531418624, 243177377376087212032, 33438254563257008],[127388014562262237184, 61801669246170928513024, 3395689128592473369608192, 32359464761080124599697408, 23091575209134578076745728, 383327080470919807762432, 791578930632755773440, 108846546808805552],[84894206290574426112, 41186006989079429775360, 2262962762799739446493184, 21565067061603526143639552, 73225233437453831133724672, 4395695656734090139271168, 8044179105333108539392, 1106119786219110528],[63504694655008006144, 30808990532854618259456, 1692798196090872461787136, 16131642650317736770535424, 41064549624775962911571968, 61155396981389942174253056, 551716220203861350023168, 65860850445649911808],[50748313712762601472, 24620295006985610330112, 1352760679730999535337472, 12891230583311627681005568, 32815788787783691183063040, 28743600924006774015524864, 58801158976296062545821696, 41607933258966476259328],[42335322917128437760, 20538773866166364405760, 1128501737617410152726528, 10754138800210203660779520, 27375629128770853158256640, 23978523381218668949012480, 23062008448414047862259712, 59486370595029413435277312],[36420998974748766208, 17669468670087584022528, 970847930207632422338560, 9251765457971584750845952, 23551202441133863120928768, 20628678732246478795833344, 19840202652983748594761728, 20094631150866245670141952]]]
def panels : List Panel := [MovingPanels.panel_twelve_0,MovingPanels.panel_twelve_1,MovingPanels.panel_twelve_2,MovingPanels.panel_twelve_3,MovingPanels.panel_twelve_4,MovingPanels.panel_twelve_5,MovingPanels.panel_twelve_6,MovingPanels.panel_twelve_7,MovingPanels.panel_twelve_8,MovingPanels.panel_twelve_9,MovingPanels.panel_twelve_10,MovingPanels.panel_twelve_11,MovingPanels.panel_twelve_12,MovingPanels.panel_twelve_13,MovingPanels.panel_twelve_14,MovingPanels.panel_twelve_15,MovingPanels.panel_twelve_16,MovingPanels.panel_twelve_17,MovingPanels.panel_twelve_18,MovingPanels.panel_twelve_19,MovingPanels.panel_twelve_20,MovingPanels.panel_twelve_21,MovingPanels.panel_twelve_22,MovingPanels.panel_twelve_23,MovingPanels.panel_twelve_24,MovingPanels.panel_twelve_25,MovingPanels.panel_twelve_26,MovingPanels.panel_twelve_27,MovingPanels.panel_twelve_28,MovingPanels.panel_twelve_29,MovingPanels.panel_twelve_30,MovingPanels.panel_twelve_31]
theorem table_eq : Rows.Twelve.matrix = vec (vec (vec (fun x => x) 0 8) [] 12) [] 32 table := by krfl
theorem panels_eq (k : Fin 32) : MovingPanels.twelve k = vec (fun x => x) ⟨[],[],[],[]⟩ 32 panels k := by krfl
def rowsOk (P : Panel) (M : List (List ℤ)) : Bool := all2 (all2 one) P.lifts M
theorem agree : all2 rowsOk panels table = true := by decide +kernel
end Reg

theorem twelve_register : ∀ k : Fin 32, ∀ i : Fin 12, ∀ j : Fin 8,
    component (MovingPanels.twelve k) i.val j.val * 2^87 =
      Rows.Twelve.matrix k i j * MovingPanels.D := by
  intro k i j
  rw [Reg.table_eq,Reg.panels_eq,Reg.vec_eq,Reg.vec_eq,Reg.vec_eq,Reg.vec_eq]
  exact Reg.one_ok (Reg.all2_ok (r := Reg.one) (a := 0) (b := 0) rfl (Reg.all2_ok (r := Reg.all2 Reg.one) (a := []) (b := []) rfl
    (Reg.all2_ok (r := Reg.rowsOk) (a := ⟨[],[],[],[]⟩) (b := []) rfl Reg.agree k.val) i.val) j.val)

theorem wide_register : ∀ k : Fin 4, ∀ i : Fin 13, ∀ j : Fin 11,
    component (MovingPanels.thirteen k) i.val j.val * 2^105 =
      Lift.matrix i j * MovingPanels.D := by decide +kernel

theorem twelve_shift (k : Fin 32) (i : Fin 12) (v : Fin 8 → ℝ) :
    Rows.Twelve.translate k i v = ∑ j, qentry (MovingPanels.twelve k) i j * v j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extraction _ _ _ (twelve_register k i j),div_mul_eq_mul_div]

theorem wide_shift (k : Fin 4) (i : Fin 13) (v : Fin 11 → ℝ) :
    Lift.shift v i = ∑ j, qentry (MovingPanels.thirteen k) i j * v j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extraction _ _ _ (wide_register k i j),div_mul_eq_mul_div]

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end

-- V14NewGramAbstractGeometry
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters
set_option maxHeartbeats 15500000
set_option maxRecDepth 28000
set_option Elab.async false
variable {θ : ℝ}

def wide (θ : ℝ) := fun i => Wide13.location i (Wide13.argument θ)

def shortTrial (k : Fin 32) (θ : ℝ) (v : Fin 8 → ℝ) :=
  state (short θ) Arc.cells (Arc.argument θ) shortSel v
    (fun i => Rows.Twelve.translate k i v)
def wideTrial (θ : ℝ) (v : Fin 11 → ℝ) :=
  state (wide θ) Wide13.cells (Wide13.argument θ) longSel v (Lift.shift v)
def localTrial (θ : ℝ) (v : Fin 11 → ℝ) :=
  state (refcut θ) Local13.cells (Local13.argument θ) longSel v (Lift.shift v)

theorem wide_ends (θ : ℝ) : wide θ 0 = -49.4 ∧ wide θ 13 = 49.4 := by
  change evaluate (Wide13.argument θ) ordinate 0 ((-39520000000000000000000:ℤ)::List.replicate 20 0) = -49.4 ∧
    evaluate (Wide13.argument θ) ordinate 0 ((39520000000000000000000:ℤ)::List.replicate 20 0) = 49.4
  constructor <;> rw [evaluate,zero_tail,cheb] <;> norm_num [ordinate,scale]

theorem short_width (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (i : Fin 12) :
    1 < short θ i.succ - short θ i.castSucc := by
  have haux : ∀ i : Fin 12, Outer.lower phaseA 10454 10000
      (minus (Arc.cuts i.succ) (Arc.cuts i.castSucc)) = true := by decide +kernel
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  refine lt_of_eq_of_lt ?_ (lower12 ht (haux i))
  norm_num

theorem short_grid (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {v : Fin 8 → ℝ} (hv : ∀ i, |v i| ≤ 0.415) :
    Grid (shortTrial k θ v) shortSel (shortCuts θ) v := by
  have hs : Function.Injective shortSel := by
    have h : ∀ i j, shortSel i = shortSel j → i = j := by decide +kernel
    exact fun i j => h i j
  have e : shortCuts θ = fun i => short θ (idx shortSel i) := by
    have h : ∀ i, Rows.Twelve.free i = idx shortSel i := by decide +kernel
    funext i
    exact congrArg (short θ) (h i)
  rw [e]
  exact grid hs (fun i => (hv i).trans (by norm_num)) (short_width hl hr) _ _ _

theorem long_inj : Function.Injective longSel := by
  have h : ∀ i j, longSel i = longSel j → i = j := by decide +kernel
  exact fun i j => h i j

theorem long_indices : ∀ i, Rows.Thirteen.free i = idx longSel i := by decide +kernel

theorem wide_grid (hθ : |θ-phase| ≤ 0.12) {v : Fin 11 → ℝ} (hv : ∀ i, |v i| ≤ 0.45) :
    Grid (wideTrial θ v) longSel (wideCuts θ) v := by
  have ht : |Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have e : wideCuts θ = fun i => wide θ (idx longSel i) := by
    funext i
    exact congrArg (wide θ) (long_indices i)
  rw [e]
  have ha (i : Fin 13) : 1 < wide θ i.succ - wide θ i.castSucc :=
    lt_trans (by norm_num) (Wide13.nominal_width ht i)
  exact grid long_inj hv ha _ _ _

theorem local_grid (hθ : |θ-phase| ≤ 0.002) {v : Fin 11 → ℝ} (hv : ∀ i, |v i| ≤ 0.45) :
    Grid (localTrial θ v) longSel (localCuts θ) v := by
  have ht := small_argument (hθ.trans (by norm_num))
  have e : localCuts θ = fun i => refcut θ (idx longSel i) := by
    funext i
    exact congrArg (refcut θ) (long_indices i)
  rw [e]
  have ha (i : Fin 13) : 1 < refcut θ i.succ - refcut θ i.castSucc :=
    lt_trans (by norm_num) (Local13.nominal_width ht i)
  exact grid long_inj hv ha _ _ _

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial

end
end

-- V14NewGramAbstractQuote
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters MovingPanels Zone Trial
set_option maxHeartbeats 14000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {p : Parameters} {n m : ℕ} {s : Bool} {c v l : Fin n → ℝ}
    {θ L : ℝ} {P : Panel} {ρ di dout dw d speed : ℝ}
    {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}

def Allowance (p : Parameters) (P : Panel) (l : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) :=
  ∀ t ∈ Icc (0:ℝ) 1,
    (∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
      (∑ j : Fin n, (qentry P i j/l j)^2)*dens p x) ≤ raw P

def Controls (p : Parameters) (c v : Fin n → ℝ) (C : Fin (m+1) → V13.Flow.Cell) :=
  ∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤
    2.8*total p c v

theorem controls (hp : p.σ = 5) (hL : 0 < L)
    (e : Entry n s P ρ di dout dw) (r : Grid C sel c v)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L)
    (hl : ∀ j, 0 < l j) (hu : ∀ i, l i^2 < 1.12*dens p (c i))
    (hq : ∀ i, (C i).q = ∑ j, qentry P i j * v j) (h : Allowance p P l C) :
    Controls p c v C := by
  intro t ht
  have R := canonical_rows hp hL r h₀ h₁
  have b := partition r h₀ h₁
  have hv : (∑ i, dens p (c i)*(v i)^2) = total p c v ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  rw [R.lifted t ht]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),
    lift_bound e (fun i => (hu i).le) hv (R.velocity t ht)
      (normalized (edges C) (qentry P) l t) (columns _ _ _ _ _ _)
      (.of_forall (column_identity r b ht (qentry P) l hl hq)) ?_⟩
  rw [columns_integral r b ht]
  exact (h t ht).trans (le_add_of_nonneg_right (by norm_num))

/-- The remaining analytic inclusions in the moving comparison.
    Both concern the differentiated rows, at their indicated times. -/
def Forms (p : Parameters) (P : Panel) (l v : Fin n → ℝ) (C : Fin (m+1) → V13.Flow.Cell) :=
  (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    form (MovingPanels.lower P) (magnitude l v) ≤ V13.Flow.gram C (dens p) 0.04 t a) ∧
  (∀ a ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) 1
    (V13.Flow.gfield C (dens p) 0.04 a)^2 ≤ form (MovingPanels.upper P) (magnitude l v))

def Price (p : Parameters) (L : ℝ) (c v : Fin n → ℝ) (sel : Fin n → Fin m)
    (C : Fin (m+1) → V13.Flow.Cell) (di dout dw d : ℝ) :=
  ∀ η ζ β : ℝ, 0 ≤ ζ → 0 ≤ β →
    V13.Flow.fieldNorm C (dens p) 0 (V13.Flow.Gfield C (dens p) 0.04 0) ≤ η →
    (∑ j, dens p (c j)*(contrast p C sel j)^2) ≤ ζ^2 →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (V13.Flow.left (C i) t) (V13.Flow.right (C i) t) \
      Icc (V13.Flow.left (C i) 0) (V13.Flow.right (C i) 0),
        |V13.Flow.Gfield C (dens p) 0.04 0 i x| ≤ β) →
    ∀ T : ℝ → ℝ, Measurable T →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |T x| ≤ K) →
      Curved p L (signal C (edges C) 1) T →
      let W := norm p L (signal C (edges C) 1) T
      let V := total p c v
      let A := Real.sqrt (η^2 + 2.3*β^2*V)
      fittedJ (mu p L) 0.04 (signal C (edges C) 0) + di*contribution p c v false ^ 2 +
        dout*contribution p c v true ^ 2 + dw*W^2 - 5.6*A*V - 2*A*W - d*ζ*V ≤
        fittedJ (mu p L) 0.04 T

theorem settle (e : Comparison p L c l sel P speed di dout dw d)
    (hv : ∀ i, |v i| ≤ speed) (r : Grid C sel c v)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L)
    (hq : ∀ i, (C i).q = ∑ j, qentry P i j * v j)
    (h : Allowance p P l C) (f : Forms p P l v C) :
    Price p L c v sel C di dout dw d := by
  intro η ζ β hz hb he hj hi
  exact (e v C (qentry P) η ζ β hv hz hb r h₀ h₁ hq
    (fun t ht => (h t ht).trans (le_add_of_nonneg_right (by norm_num))) f.1 f.2 he hj hi).2

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end
