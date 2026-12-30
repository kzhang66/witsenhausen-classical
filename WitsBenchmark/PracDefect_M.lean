/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracCubic
public import WitsBenchmark.LocalGeometry




public import WitsBenchmark.PracMass_M

/- Source module: PracBandStats -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

theorem band_arithmetic (hw : 0 < w) (hw' : w ≤ 0.52) (hm : 0 ≤ m)
    (ht : m ≤ t) (ht' : t ≤ 2*w) (hv : 0 ≤ v) (hv' : v ≤ t*(2*w-t))
    (hj : 0 ≤ t*(t*j+t^2*v-v^2)) :
    1-2*w^2 ≤ (1-v)^2+m*j := by
  have hh : v ≤ w^2 := by linarith only [hv',sq_nonneg (w-t)]
  by_cases hn : 0 ≤ m*j
  · linarith only [hh,sq_nonneg v,hn]
  have h0 : 0 < m := hm.lt_of_ne (by intro h;subst m;norm_num at hn)
  have hj' : j < 0 := lt_of_not_ge (fun h => hn (mul_nonneg hm h))
  have h1 := nonneg_of_mul_nonneg_right hj (h0.trans_le ht)
  linarith only [single_packet hw hw' (hm.trans ht) ht' hv hv',h1,
    mul_le_mul_of_nonpos_right ht hj'.le]

theorem Band.var_bounds (hs : Band μ w b) (y : ℝ) :
    0 ≤ deriv (post μ) y ∧
    deriv (post μ) y ≤ (post μ y+b)*(2*w-b-post μ y) ∧ deriv (post μ) y ≤ w^2 := by
  have h0 : 0 ≤ deriv (post μ) y := by
    rw [(posterior_variance μ y).deriv]
    exact div_nonneg (loss_nonneg _ _ _) (Zpos _ _).le
  have he := hs.cubic y 0 (-1) (2*w-2*b-2*post μ y) ((post μ y+b)*(2*w-b-post μ y)) (by
    filter_upwards [hs.span] with u hu
    have h1 := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
    unfold moments
    linarith only [h1])
  refine ⟨h0,by linarith only [he],?_⟩
  linarith only [he,sq_nonneg (post μ y+b-w)]

theorem Band.third_bounds (hs : Band μ w b) (y : ℝ) :
    |deriv (deriv (post μ)) y| ≤ 2*w*deriv (post μ) y := by
  have h2 (u : ℝ) (hu : -b ≤ u ∧ u ≤ 2*w-b) : |u-post μ y| ≤ 2*w := by
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2,(hs.mean y).1,(hs.mean y).2]
  rw [abs_le]
  constructor
  · have he := hs.cubic y 1 (2*w) 0 0 (by
      filter_upwards [hs.span] with u hu
      unfold moments
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h2 u hu)).1 (sq_nonneg (u-post μ y))])
    linarith only [he]
  have he := hs.cubic y (-1) (2*w) 0 0 (by
    filter_upwards [hs.span] with u hu
    unfold moments
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h2 u hu)).2 (sq_nonneg (u-post μ y))])
  linarith only [he]

theorem Band.inner (hs : Band μ w b) (y : ℝ) :
    1-2*w^2 ≤ (1-deriv (post μ) y)^2+post μ y*deriv (deriv (post μ)) y := by
  obtain ⟨hv,hv',_⟩ := hs.var_bounds y
  let o := post μ y
  let v := deriv (post μ) y
  have h0 := hs.mean y
  rcases le_total 0 o with hm|hm
  · let t := o+b
    have he := hs.cubic y (t^2) (t^3-2*t*v) (v^2-2*t^2*v) (t*v^2) (by
      filter_upwards [hs.span] with u hu
      have hp : 0 ≤ u-o+t := by unfold t;linarith [hu.1]
      change 0 ≤ moments _ _ _ _ (u-o)
      unfold moments
      linarith only [mul_nonneg hp (sq_nonneg (t*(u-o)-v))])
    refine band_arithmetic hs.pos hs.cap hm (t := t) (by unfold t;linarith [hs.back])
      (by unfold t o;linarith [h0.2]) hv ?_ ?_
    · unfold t o;linarith only [hv']
    unfold v at he
    linarith only [he]
  let t := 2*w-b-o
  have he := hs.cubic y (-t^2) (t^3-2*t*v) (-v^2+2*t^2*v) (t*v^2) (by
    filter_upwards [hs.span] with u hu
    have hp : 0 ≤ t-(u-o) := by unfold t;linarith [hu.2]
    change 0 ≤ moments _ _ _ _ (u-o)
    unfold moments
    linarith only [mul_nonneg hp (sq_nonneg (-t*(u-o)-v))])
  rw [← neg_mul_neg (post μ y)]
  refine band_arithmetic hs.pos hs.cap (neg_nonneg.mpr hm) (t := t)
    (by unfold t;linarith [hs.front]) (by unfold t o;linarith [h0.1]) hv ?_ ?_
  · unfold t o;linarith only [hv']
  unfold v at he
  linarith only [he]

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracOuterMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

structure Side where
  dist : ℝ
  ratio : ℝ
  back : ℝ
  far : 4.2 ≤ dist
  mass : 0 ≤ ratio
  nonneg : 0 ≤ back

def Far (σ : Measure ℝ) (e : ℝ) (s : Side) := ∀ᵐ u ∂σ, s.dist ≤ e*u

def distance (σ : Measure ℝ) (e z t : ℝ) := e*(M σ z-t*Z σ z)
def pull (μ ν σ : Measure ℝ) (m e z : ℝ) :=
  m*distance σ e z (post ν z)/Z μ z

theorem distance_id (σ : Measure ℝ) [IsProbabilityMeasure σ] (e z t : ℝ) :
    distance σ e z t = ∫ u, (e*(u-t))*W z u ∂σ := by
  have he : (fun u => (e*(u-t))*W z u) = (fun u => e*(u*W z u-t*W z u)) := by
    ext;ring
  rw [he,integral_const_mul,integral_sub (Mint σ z) ((Zint σ z).const_mul t),integral_const_mul]
  rfl

theorem distance_int (σ : Measure ℝ) [IsProbabilityMeasure σ] (e z t : ℝ) :
    Integrable (fun u => (e*(u-t))*W z u) σ := by
  have he : (fun u => (e*(u-t))*W z u) = (fun u => e*(u*W z u-t*W z u)) := by
    ext;ring
  rw [he]
  exact ((Mint σ z).sub ((Zint σ z).const_mul t)).const_mul e

variable {s : Side}

theorem Far.lo (he : Far σ e s) (z t : ℝ) :
    (s.dist-e*t)*Z σ z ≤ distance σ e z t := by
  rw [distance_id,Z,← integral_const_mul]
  apply integral_mono_ae ((Zint σ z).const_mul _) (distance_int σ e z t)
  filter_upwards [he] with u hu
  exact mul_le_mul_of_nonneg_right (by linarith) (Wpos z u).le

theorem Far.dist_nn (he : Far σ e s) (hs : Band ν w b) (h1 : |e|=1) (z : ℝ) :
    0 ≤ distance σ e z (post ν z) := by
  have h2 := le_abs_self (e*post ν z)
  rw [abs_mul,h1,one_mul] at h2
  exact le_trans (mul_nonneg (by linarith [s.far,hs.abs_mean z,hs.cap]) (Zpos σ z).le)
    (he.lo _ _)

theorem Far.squared (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b) (z : ℝ) :
    (s.dist-e*post ν z)*distance σ e z (post ν z) ≤ loss σ z (post ν z) := by
  rw [distance_id,← integral_const_mul]
  apply integral_mono_ae ((distance_int _ _ _ _).const_mul _) (loss_int _ _ _)
  filter_upwards [he] with u hu
  have h2 := le_abs_self (e*post ν z)
  rw [abs_mul,h1,one_mul] at h2
  have h3 : s.dist-e*post ν z ≤ e*(u-post ν z) := by linarith
  have h4 : 0 ≤ s.dist-e*post ν z := by linarith [s.far,hs.abs_mean z,hs.cap]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Wpos _ _).le
  refine le_trans (mul_le_mul_of_nonneg_right h3 (h4.trans h3)) (le_of_eq ?_)
  rw [← sq,mul_pow,← sq_abs e,h1,one_pow,one_mul]

theorem Far.debit (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b) (z : ℝ) :
    (s.dist-e*post ν z-w^2/(s.dist-2*w))*distance σ e z (post ν z) ≤
      loss σ z (post ν z)-deriv (post ν) z*Z σ z := by
  have h0 := le_abs_self (e*post ν z)
  rw [abs_mul,h1,one_mul] at h0
  have hp : 0 < s.dist-2*w := by linarith [s.far,hs.cap]
  have hl : (s.dist-2*w)*Z σ z ≤ distance σ e z (post ν z) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [hs.abs_mean z]) (Zpos σ z).le)
      (he.lo _ _)
  have ht := mul_le_mul_of_nonneg_left hl (div_nonneg (sq_nonneg w) hp.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (hs.var_bounds z).2.2 (Zpos σ z).le,
    he.squared h1 hs z]

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracDefect_M -/
@[expose] public section

/-! ### PracDefect -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

variable {p q : Side}

structure Population (μ ν σ τ : Measure ℝ) (a m n w b : ℝ) (p q : Side) : Prop where
  mix : Mix μ ν σ τ a m n
  inside : Band ν w b
  forward : Far σ 1 p
  reverse : Far τ (-1) q
  massPos : m ≤ p.ratio*a
  massNeg : n ≤ q.ratio*a
  backPos : b ≤ p.back
  backNeg : 2*w-b ≤ q.back

def extCoeff (s : Side) (w t : ℝ) := s.dist-t-w^2/(s.dist-2*w)

theorem Mix.delta (hs : Mix μ ν σ τ a m n) (z : ℝ) :
    post μ z-post ν z = pull μ ν σ m 1 z-pull μ ν τ n (-1) z := by
  have hz := Zpos μ z
  have hn := Zpos ν z
  have he : post μ z * Z μ z = M μ z := div_mul_cancel₀ _ hz.ne'
  have he' : post ν z * Z ν z = M ν z := div_mul_cancel₀ _ hn.ne'
  apply (mul_right_cancel₀ hz.ne')
  rw [sub_mul,sub_mul,he,pull,pull,div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne',
    hs.first,hs.normal,← he',distance,distance]
  ring

theorem post_mismatch (μ : Measure ℝ) [IsProbabilityMeasure μ] (z t : ℝ) :
    (deriv (post μ) z+(post μ z-t)^2)*Z μ z = loss μ z t := by
  rw [(posterior_variance μ z).deriv,add_mul,div_mul_cancel₀ _ (Zpos _ _).ne',projection μ z t,
    sub_sq_comm]

theorem Population.variance (h : Population μ ν σ τ a m n w b p q) (z : ℝ) :
    extCoeff p w (post ν z)*pull μ ν σ m 1 z +
    extCoeff q w (-post ν z)*pull μ ν τ n (-1) z ≤
    (post μ z-post ν z)^2 + (deriv (post μ) z-deriv (post ν) z) := by
  have h1 := h.forward.debit (by norm_num) h.inside z
  have h2 := h.reverse.debit (by norm_num) h.inside z
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  have hz := Zpos μ z
  have hv : deriv (post ν) z*Z ν z = loss ν z (post ν z) := by
    rw [(posterior_variance ν z).deriv,div_mul_cancel₀ _ (Zpos _ _).ne']
  have hd := post_mismatch μ z (post ν z)
  rw [h.mix.error,← hv] at hd
  have he := congrArg (fun y => deriv (post ν) z*y) (h.mix.normal z)
  apply le_of_mul_le_mul_right _ hz
  unfold pull extCoeff
  rw [add_mul,mul_assoc _ (_ / _),mul_assoc _ (_ / _),
    div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith only [hd,he,mul_le_mul_of_nonneg_left h1 h.mix.pos,
    mul_le_mul_of_nonneg_left h2 h.mix.neg]

theorem Population.growth (h : Population μ ν σ τ a m n w b p q) (z : ℝ) :
    |post μ z| ≤ 2*|z|+4 ∧ 0 ≤ deriv (post μ) z ∧ deriv (post μ) z ≤ (|z|+4)^2 := by
  have hh := local_loss h.inside h.mix.mass (h.mix.major z).1
  rw [projection μ z z] at hh
  have hz := Zpos μ z
  have hl : (post μ z-z)^2 ≤ (|z|+4)^2 := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hh,loss_nonneg μ z (post μ z)]
  have ht : |post μ z-z| ≤ |z|+4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs]
  rw [(posterior_variance μ z).deriv]
  refine ⟨?_,div_nonneg (loss_nonneg _ _ _) hz.le,(div_le_iff₀ hz).mpr ?_⟩
  · linarith only [ht,
      show |post μ z| ≤ |post μ z-z|+|z| from by simpa using abs_add_le (post μ z-z) z]
  linarith only [hh,mul_nonneg (sq_nonneg (z-post μ z)) hz.le]

end Wits.Gaussian.Local.Scatter
end
end

/-! ### PracLinear -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

theorem lin_dist (σ : Measure ℝ) [IsProbabilityMeasure σ] (z t : ℝ)
    (he : |e|=1) : 2*(|z|+4)*distance σ e z t ≤
      loss σ z z + ((|z|+4)^2+2*(|z|+4)*e*(z-t))*Z σ z := by
  rw [distance_id,← integral_const_mul,loss,Z,← integral_const_mul,
    ← integral_add (loss_int _ _ _) ((Zint _ _).const_mul _)]
  apply integral_mono ((distance_int σ e z t).const_mul _)
    ((loss_int σ z z).add ((Zint σ z).const_mul _))
  intro u
  simp only [Pi.add_apply]
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Wpos z u).le
  have h1 := sq_nonneg (u-z-(|z|+4)*e)
  have h2 : ((|z|+4)*e)^2 = (|z|+4)^2 := by rw [mul_pow,← sq_abs e,he,one_pow,mul_one]
  linarith only [h1,h2]

theorem linear_pull (hs : Band ν w b) (ha : 0.034 ≤ a) (hn : a*Z ν z ≤ Z μ z)
    (hm : 0 ≤ m) (hl : m*loss σ z z ≤ loss μ z z) (hz : m*Z σ z ≤ Z μ z)
    (he : |e|=1) : pull μ ν σ m e z ≤ 2*|z|+6 := by
  have h1 := mul_le_mul_of_nonneg_left (lin_dist σ z (post ν z) he) hm
  have h2 : e*(z-post ν z) ≤ |z|+2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,he,one_mul]
    linarith [hs.abs_mean z,hs.cap,abs_sub z (post ν z)]
  have h3 := mul_le_mul_of_nonneg_left h2
    (by have := Zpos σ z; positivity : 0 ≤ 2*(|z|+4)*(m*Z σ z))
  have h4 := mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ (|z|+4)^2+2*(|z|+4)*(|z|+2))
  rw [pull,div_le_iff₀ (Zpos μ z)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(|z|+4))
  linarith only [h1,h3,h4,hl,local_loss hs ha hn]

def L (s : Side) (w z : ℝ) :=
  min (2*z+6) ((max s.dist (z+1)+2*w)*s.ratio*
    exp (((z+2*w)^2-(max (s.dist-z) 0)^2)/2))

def N (s : Side) (w z : ℝ) :=
  (s.dist+2*w)*s.ratio*exp (((z+2*w)^2-(s.dist+z)^2)/2)

end Wits.Gaussian.Local.Scatter
end
end

/-! ### PracPeak -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

theorem descending (hw : 0 < w) (hx : 1 ≤ x) (ht : y+1 ≤ x) (hz : x ≤ z) :
    (z+2*w)*W y z ≤ (x+2*w)*W y x := by
  have h1 : z-x ≤ ((z-y)^2-(x-y)^2)/2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ z+x-2*y-2)]
  let a := ((z-y)^2-(x-y)^2)/2
  have h2 : 1+(z-x) ≤ exp a := by unfold a;linarith only [h1,Real.add_one_le_exp (((z-y)^2-(x-y)^2)/2)]
  have h3 : z+2*w ≤ (x+2*w)*exp a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by linarith))
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ x+2*w-1)]
  apply le_trans (mul_le_mul_of_nonneg_right h3 (Wpos y z).le)
  rw [mul_assoc,W,W,← Real.exp_add]
  unfold a
  exact le_of_eq (by ring_nf)

theorem kernel_peak (hw : 0 < w) (hd : 4.2 ≤ D) (hz : D ≤ z) (y : ℝ) :
    (z+2*w)*W y z ≤ (max D (y+1)+2*w)*exp (-((max (D-y) 0)^2)/2) := by
  have hi (u : ℝ) (hu : D ≤ u) : W y u ≤ exp (-((max (D-y) 0)^2)/2) := by
    apply Real.exp_le_exp.mpr
    have ht : max (D-y) 0 ≤ |u-y| := max_le (by linarith [le_abs_self (u-y)]) (abs_nonneg _)
    have hh := pow_le_pow_left₀ (le_max_right _ _) ht 2
    rw [sq_abs] at hh
    linarith
  have h1 := le_max_left D (y+1)
  rcases le_total z (max D (y+1)) with h|h
  · exact mul_le_mul (add_le_add h le_rfl) (hi _ hz) (Wpos _ _).le (by linarith)
  exact le_trans (descending hw (by linarith) (le_max_right _ _) h)
    (mul_le_mul_of_nonneg_left (hi _ h1) (by linarith))

theorem Far.kernel {s : Side} (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b) (z : ℝ) :
    distance σ e z (post ν z) ≤
      (max s.dist (e*z+1)+2*w)*exp (-((max (s.dist-e*z) 0)^2)/2) := by
  rw [distance_id]
  refine le_trans (integral_mono_ae (distance_int _ _ _ _)
    (integrable_const (μ := σ) ((max s.dist (e*z+1)+2*w)*exp (-((max (s.dist-e*z) 0)^2)/2))) ?_)
      (le_of_eq (by rw [integral_const,probReal_univ,one_smul]))
  filter_upwards [he] with u hu
  have ht : W (e*z) (e*u) = W z u := by
    rw [W,W,← mul_sub,mul_pow,← sq_abs e,h1,one_pow,one_mul]
  have hi := kernel_peak hs.pos s.far hu (e*z)
  rw [ht] at hi
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Wpos _ _).le) hi
  have hh := neg_le_abs (e*post ν z)
  rw [abs_mul,h1,one_mul] at hh
  linarith only [hh,hs.abs_mean z]

end Wits.Gaussian.Local.Scatter
end
end
end
