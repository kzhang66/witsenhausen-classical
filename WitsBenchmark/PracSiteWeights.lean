/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracVol







public import WitsBenchmark.PracMoveCost


/- Source module: PracSixth -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem product_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ) :
    (∫ v : ℝ × ℝ, charge ((v.1-v.2)/w) ∂(μ.prod μ)) ≤ 1/6 := by
  have hp := pair_int μ w
  have hs := sq_int μ w
  have he (v : ℝ × ℝ) : charge ((v.1-v.2)/w) = ∫ t, pairDiff w v t ∂uniform := by
    rw [sub_div]
    exact (wave_distance _ _).symm
  simp_rw [he]
  rw [integral_integral_swap hp]
  have ht := integral_mono hp.integral_prod_right (hs.integral_prod_right.const_mul (2:ℝ))
    (fun t => pair_limit μ w t)
  refine ht.trans ?_
  erw [integral_const_mul,← integral_integral_swap hs]
  have hw (x : ℝ) : (∫ t, sqWave w x t ∂uniform) = 1/12 := wave_area _
  simp_rw [hw]
  rw [integral_const,probReal_univ,one_smul]
  norm_num

theorem gaussian_limit (p : Parameters) (w : ℝ) :
    (∫ x, charge (x/w) ∂p.source) ≤ 1/6 := by
  have hm : Measurable (fun x => charge (x/w)) := by
    have hh := fract_meas.comp (measurable_id.div_const w)
    exact hh.mul (measurable_const.sub hh)
  rw [← difference p,integral_map (by fun_prop) hm.aestronglyMeasurable]
  exact product_limit _ _

def left (h x : ℝ) := h*⌊x/h⌋
def right (h x : ℝ) := left h x+h

theorem hat_length (hw : 0 < w) (x : ℝ) :
    left w x ≤ x ∧ x < right w x ∧
    (x-left w x)*(right w x-x) = w^2*charge (x/w) := by
  have he : w*Int.fract (x/w) = x-left w x := by
    rw [Int.fract,mul_sub,mul_div_cancel₀ _ hw.ne',left]
  have h0 := mul_nonneg hw.le (Int.fract_nonneg (x/w))
  have h1 := mul_lt_mul_of_pos_left (Int.fract_lt_one (x/w)) hw
  unfold right charge
  refine ⟨by linarith,by linarith,?_⟩
  rw [show left w x+w-x=w*(1-Int.fract (x/w)) by linarith,← he]
  ring

theorem interpolation_debit (p : Parameters) (hw : 0 < w) :
    (∫ x, (x-left w x)*(right w x-x) ∂p.source) ≤ w^2/6 := by
  simp_rw [fun x => (hat_length hw x).2.2]
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (gaussian_limit p w) (sq_nonneg w)]

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracHats -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def hat (w a x : ℝ) := max (1-|x-a|/w) 0
def product (w x : ℝ) := (x-left w x)*(right w x-x)
def tabulate (f : ℝ → ℝ) (w x : ℝ) (i : ℤ) := hat w (w*i) x*f (w*i)

theorem hat_nonneg (w a x : ℝ) : 0 ≤ hat w a x := le_max_right _ _
theorem hat_top (hw : 0 < w) (a x : ℝ) : hat w a x ≤ 1 :=
  max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hw.le)) zero_le_one

theorem hat_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : 0 < w) (a : ℝ) :
    Integrable (hat w a) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable;unfold hat;fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (hat_nonneg _ _ _)]
  exact hat_top hw _ _

theorem product_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : 0 < w) :
    Integrable (product w) μ := by
  apply (integrable_const (w^2)).mono'
  · apply Measurable.aestronglyMeasurable
    have hl : Measurable (left w) := (Wide.floor_real.comp (measurable_id.div_const w)).const_mul _
    exact (measurable_id.sub hl).mul ((hl.add_const _).sub measurable_id)
  filter_upwards with x
  obtain ⟨h1,h2,_⟩ := hat_length hw x
  rw [Real.norm_eq_abs,product,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h1)
    (sub_nonneg.mpr h2.le))]
  unfold right at *
  nlinarith [sq_nonneg (2*(x-left w x)-w),sq_nonneg w]

theorem edge_weight (hw : 0 < w) (x : ℝ) :
    hat w (left w x) x = (right w x-x)/w ∧ hat w (right w x) x = (x-left w x)/w := by
  obtain ⟨h1,h2,_⟩ := hat_length hw x
  unfold hat
  rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_neg (sub_neg.mpr h2)]
  rw [show 1-(x-left w x)/w=(right w x-x)/w by
        unfold right;field_simp [hw.ne'];ring,
    show 1- -(x-right w x)/w = (x-left w x)/w by
        unfold right;field_simp [hw.ne'];ring]
  exact ⟨max_eq_left (div_nonneg (sub_nonneg.mpr h2.le) hw.le),
    max_eq_left (div_nonneg (sub_nonneg.mpr h1) hw.le)⟩

theorem outside_hat (hw : 0 < w) (i : ℤ) (h1 : i ≠ ⌊x/w⌋) (h2 : i ≠ ⌊x/w⌋+1) :
    hat w (w*i) x = 0 := by
  have h : w ≤ |x-w*i| := by
    rw [le_abs]
    by_cases ht : i < ⌊x/w⌋
    · have hu := (Int.le_floor.mp (by omega : i+1 ≤ ⌊x/w⌋))
      rw [le_div_iff₀ hw] at hu
      push_cast at hu
      exact Or.inl (by linarith)
    have hh : ⌊x/w⌋+2 ≤ i := by omega
    have hh' : (⌊x/w⌋:ℝ)+2 ≤ i := by exact_mod_cast hh
    have ht' := Int.lt_floor_add_one (x/w)
    rw [div_lt_iff₀ hw] at ht'
    exact Or.inr (by linarith [mul_le_mul_of_nonneg_right hh' hw.le])
  exact max_eq_right (sub_nonpos.mpr ((one_le_div hw).mpr h))

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracHatPrice_M -/
@[expose] public section

/-! ### PracHatPrice -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {T : ℝ → ℝ}

theorem sum_two (hw : 0 < w) (hf : ∀ x, 0 ≤ f x) (x : ℝ) (S : Finset ℤ) :
    (∑ i ∈ S, tabulate f w x i) ≤
      hat w (left w x) x*f (left w x)+hat w (right w x) x*f (right w x) := by
  let j := ⌊x/w⌋
  let U : Finset ℤ := {j,j+1}
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ S ∪ U from Finset.subset_union_left)
    (fun i _ _ => mul_nonneg (hat_nonneg _ _ _) (hf _))) ?_
  have he : ∑ i ∈ U, tabulate f w x i = ∑ i ∈ S ∪ U, tabulate f w x i := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    simp only [U,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [tabulate,outside_hat hw i hi.1 hi.2,zero_mul]
  rw [← he]
  have hne : j ∉ ({j+1} : Finset ℤ) := by simp
  unfold U
  rw [Finset.sum_insert hne,Finset.sum_singleton]
  unfold tabulate
  rw [Int.cast_add,Int.cast_one,mul_add,mul_one]
  exact le_rfl

theorem segment_price (hw : 0 < w) (hf : ∀ x y, f x ≤ row k h x y)
    (he : f x = row k h x u) :
    hat w (left w x) x*f (left w x)+hat w (right w x) x*f (right w x)
      ≤ f x+k*product w x := by
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hf _ u) (hat_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left (hf _ u) (hat_nonneg _ _ _)))
  rw [he,(edge_weight hw x).1,(edge_weight hw x).2]
  unfold product row right
  apply le_of_eq;field_simp [hw.ne'];ring

def mass (p : Parameters) (w y : ℝ) := ∫ x, hat w y x ∂p.source

theorem interpolation (ht : T ∈ p.canonical) (hw : 0 < w) (S : Finset ℤ) :
    (∑ i ∈ S, mass p w (w*i)*Remote.score p T (p.fit T) (w*i)) ≤
      p.optimum+p.k^2*w^2/6 := by
  let g := Remote.score p T (p.fit T)
  have hi : Integrable g p.source := row_int ht.1 _
  have he : (∫ x, g x ∂p.source) = p.optimum := (J_row ht.1 (p.k^2)).symm.trans ht.2.1
  have hj (i : ℤ) (_ : i ∈ S) : Integrable (fun x => tabulate g w x i) p.source :=
    (hat_int p.source hw (w*i)).mul_const _
  have hp := (product_int p.source hw).const_mul (p.k^2)
  have hh : (∫ x, ∑ i ∈ S, tabulate g w x i ∂p.source) ≤
      ∫ x, (g x+p.k^2*product w x) ∂p.source := by
    apply integral_mono (integrable_finsetSum _ hj) (hi.add hp)
    intro x
    exact (sum_two hw (Central.nonnegative p T) x S).trans
      (segment_price hw (Remote.canonical_policy ht).opt (u := T x) rfl)
  erw [integral_finsetSum S hj,integral_add hi hp,he,integral_const_mul] at hh
  simp only [tabulate,integral_mul_const] at hh
  have hv := mul_le_mul_of_nonneg_left (interpolation_debit p hw) (sq_nonneg p.k)
  unfold product at hh
  exact hh.trans (by linarith only [hv])

end Wits.Gaussian.Local.Sites
end
end

/-! ### PracPaired -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

open Central

theorem both_exp (x : ℝ) : 2+x^2 ≤ exp x+exp (-x) := by
  have aux (t : ℝ) (ht : 0 ≤ t) : 2+t^2 ≤ exp t+exp (-t) := by
    have h := Real.sum_le_exp_of_nonneg ht 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h,cubic_floor ht]
  rcases le_total 0 x with h|h
  · exact aux x h
  simpa only [neg_sq,neg_neg,add_comm (exp (-x))] using aux (-x) (neg_nonneg.mpr h)

theorem gaussian_pair (hs : p.σ=5) (x y : ℝ) :
    dens p (x+y)+dens p (x-y) =
      dens p x*exp (-(y^2/50))*(exp (x*y/25)+exp (-(x*y/25))) := by
  have hc_ : ∀ (m v x : ℝ) (h : 0 ≤ v), ProbabilityTheory.gaussianPDFReal m (⟨v,h⟩ : NNReal) x = (Real.sqrt (2*Real.pi*v))⁻¹*Real.exp (-(x-m)^2/(2*v)) := fun _ _ _ _ => rfl
  simp only [dens,hc_,NNReal.coe_mk,sub_zero,hs]
  rw [mul_add]
  simp only [mul_assoc,← Real.exp_add]
  ring_nf

def lower (x y : ℝ) := (1-y^2/50)*(1+x^2*y^2/1250)

theorem density_lower (hs : p.σ=5) (x y : ℝ) :
    dens p x*(2*lower x y) ≤ dens p (x+y)+dens p (x-y) := by
  rw [gaussian_pair hs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ dens p x from gaussianPDFReal_nonneg ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (both_exp (x*y/25)) (Real.exp_pos _).le)
  unfold lower
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(y^2/50)))
    (show 0 ≤ 2+(x*y/25)^2 by positivity)]

def area (x y : ℝ) := (1-y/0.04)*lower x y
def primitive (x y : ℝ) :=
  y-y^2/(2*0.04)+(x^2/1250-1/50)*(y^3/3-y^4/(4*0.04))
    -x^2/(50*1250)*(y^5/5-y^6/(6*0.04))
def factor (x : ℝ) := 0.04*(1-0.04^2/300+x^2/1250*(0.04^2/6-0.04^4/750))

theorem area_eq (x : ℝ) : (∫ y in Icc (0:ℝ) 0.04, area x y) = factor x/2 := by
  have hd (y : ℝ) : HasDerivAt (primitive x) (area x y) y := by
    have h := hasDerivAt_id' y
    unfold primitive
    convert (((h.sub ((h.pow 2).div_const (2*0.04))).add
      ((((h.pow 3).div_const 3).sub ((h.pow 4).div_const (4*0.04))).const_mul
        (x^2/1250-1/50))).sub
      ((((h.pow 5).div_const 5).sub ((h.pow 6).div_const (6*0.04))).const_mul
        (x^2/(50*1250)))) using 1
    unfold area lower;ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 0.04),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (area x) by unfold area lower;fun_prop).intervalIntegrable _ _)]
  unfold primitive factor
  ring

end Wits.Gaussian.Local.Sites
end
end
end

/- Source module: PracMassSite -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

open Central

theorem pair_integral (hf : Integrable f) (x : ℝ) :
    Integrable (fun t => f (x+t)+f (x-t)) ∧
    (∫ t in Ici (0:ℝ), f (x+t)+f (x-t)) = ∫ t, f t := by
  let g := fun t => f (x+t)
  have hi : Integrable g :=
    ((measurePreserving_add_left volume x).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hj : Integrable (fun t => g (-t)) :=
    ((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hv : (fun t => f (x+t)+f (x-t)) = fun t => g t+g (-t) := by
    ext t;rw [sub_eq_add_neg]
  rw [hv]
  refine ⟨hi.add hj,?_⟩
  have he : (fun t => (Iic (0:ℝ)).indicator g (-t)) =
      (Ici 0).indicator (fun t => g (-t)) := by ext; simp [indicator]
  have hu : (∫ t in Ici 0, g (-t)) = ∫ t in Iic 0, g t := by
    rw [← integral_indicator measurableSet_Ici,← he,integral_neg_eq_self _ volume,
      integral_indicator measurableSet_Iic]
  rw [integral_add hi.integrableOn hj.integrableOn,hu,integral_Ici_eq_integral_Ioi,
    add_comm,← setIntegral_union
      (disjoint_left.mpr fun _ hx hy => not_lt_of_ge (mem_Iic.mp hx) (mem_Ioi.mp hy))
      measurableSet_Ioi hi.integrableOn hi.integrableOn]
  simpa [g] using (integral_add_left_eq_self (μ:=volume) f x)

set_option backward.isDefEq.respectTransparency false in
theorem mass_site (hs : p.σ=5) (x : ℝ) :
    dens p x*factor x ≤ mass p 0.04 x := by
  let F := fun y => dens p y*hat 0.04 x y
  have hi : Integrable F := by
    have ht := hat_int p.source (by norm_num : (0:ℝ) < 0.04) x
    rw [source,gaussianReal_of_var_ne_zero _ p.Vpos,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at ht
    simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at ht
    exact ht
  have hm : mass p 0.04 x = ∫ y, F y := by
    rw [mass,source,integral_gaussianReal_eq_integral_smul p.Vpos]
    simp only [F,dens,smul_eq_mul]
  have hn (t : ℝ) : 0 ≤ F t := mul_nonneg (gaussianPDFReal_nonneg ..) (hat_nonneg ..)
  obtain ⟨hj,he⟩ := pair_integral hi x
  have hc : Continuous (fun y => 2*dens p x*area x y) := by unfold area lower;fun_prop
  have hq : (∫ y in Icc (0:ℝ) 0.04, 2*dens p x*area x y) = dens p x*factor x := by
    rw [integral_const_mul,area_eq];ring
  rw [hm,← he,← hq]
  refine le_trans ?_ (setIntegral_mono_set hj.integrableOn
    (.of_forall fun y => add_nonneg (hn _) (hn _))
    (Filter.Eventually.of_forall (fun _ h => h.1) :
      (Icc (0:ℝ) 0.04: Set ℝ) ≤ᵐ[volume] Ici 0))
  apply setIntegral_mono_on (hc.continuousOn.integrableOn_compact isCompact_Icc)
    hj.integrableOn measurableSet_Icc
  intro y hy
  have hy' : 0 ≤ 1-y/0.04 := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hy.2)
  simp only [F,hat,add_sub_cancel_left,sub_sub_cancel_left,abs_neg,abs_of_nonneg hy.1,
    max_eq_left hy',area]
  linarith only [mul_le_mul_of_nonneg_right (density_lower hs x y) hy']

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracSiteWeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

open Central
variable {T : ℝ → ℝ}

def site (i : ℤ) := (0.04:ℝ)*i
def siteMass (p : Parameters) (i : ℤ) := dens p (site i)*factor (site i)

theorem mass_sum (p : Parameters) (hw : 0 < w) (S : Finset ℤ) :
    ∑ i ∈ S, mass p w (w*i) ≤ 1 := by
  have hj (i : ℤ) (_ : i ∈ S) : Integrable (hat w (w*i)) p.source := hat_int p.source hw _
  have hh : (∫ x, ∑ i ∈ S, hat w (w*i) x ∂p.source) ≤ ∫ _ : ℝ, (1:ℝ) ∂p.source := by
    apply integral_mono (integrable_finsetSum _ hj) (integrable_const _)
    intro x
    have he := sum_two hw (f := fun _ => 1) (fun _ => zero_le_one) x S
    rw [(edge_weight hw x).1,(edge_weight hw x).2,mul_one,mul_one,← add_div,
      show right w x-x+(x-left w x)=w by unfold right;ring,div_self hw.ne'] at he
    simpa only [tabulate,mul_one] using he
  rw [integral_finsetSum _ hj,integral_const,probReal_univ,one_smul] at hh
  exact hh

theorem site_budget (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (S : Finset ℤ) {Q : ℤ → ℝ} (hQ : ∀ i ∈ S, 0 ≤ Q i ∧ Q i ≤ siteMass p i) :
    ∑ i ∈ S, Q i ≤ 1 ∧
    ∑ i ∈ S, Q i*Remote.score p T (p.fit T) (site i) ≤ p.optimum+0.04*0.04^2/6 := by
  have hh (i : ℤ) (hi : i ∈ S) : Q i ≤ mass p 0.04 (0.04*i) :=
    (hQ i hi).2.trans (mass_site hs (site i))
  have he := interpolation ht (by norm_num : (0:ℝ) < 0.04) S
  rw [hk] at he
  exact ⟨(Finset.sum_le_sum hh).trans (mass_sum p (by norm_num) S),
    le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hh i hi)
      (Central.nonnegative p T (site i))) he⟩

def Quote (x m : ℝ) (f : ℝ → ℝ) :=
    (∃ W a : ℝ, Local.poly W |x-a| ≤ m ∧ f = roundedG W a x) ∨
    (∃ r a : ℝ, profileD r |x-a| ≤ m ∧ f = roundedD r a x) ∨
    (∃ c : ℝ, c ≤ m ∧ f = fun _ => c)

theorem quote_avg (h : Quote x m f) :
    Integrable f uniform ∧ (∫ t, f t ∂uniform) ≤ m + 0.04*0.04^2/4 := by
  rcases h with ⟨W,a,he,rfl⟩|⟨r,a,he,rfl⟩|⟨c,he,rfl⟩
  · exact ⟨(move_g W a x).1,(move_g W a x).2.trans (by linarith)⟩
  · exact ⟨(move_d r a x).1,(move_d r a x).2.trans (by linarith)⟩
  exact ⟨integrable_const _,by rw [integral_const,probReal_univ,one_smul];linarith⟩

end Wits.Gaussian.Local.Sites
end
end
