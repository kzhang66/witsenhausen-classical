/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoTranslated
public import WitsBenchmark.PracOverlap
public import WitsBenchmark.PracJoin


public import WitsBenchmark.PracFarGrid_M

/- Source module: V14GeoPressure -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {P₀ : ℝ → ℝ} {M N D β G V : ℝ}

theorem source_halves (p : Parameters) (r : ℝ) :
    p.source (Iic r) ≠ 0 ∧ p.source (Iic r)ᶜ ≠ 0 := by
  constructor
  · intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h
  rw [compl_Iic]
  intro hh
  have h := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
  simp at h

theorem density_data (ht : T ∈ p.canonical) (r : ℝ) :
    Continuous (Packet.P p.source (Iic r) T) ∧ ∀ y, 0 < Packet.P p.source (Iic r) T y := by
  obtain ⟨ha,hb⟩ := source_halves p r
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept p.source (Iic r) T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  refine ⟨?_,P_pos ha hb ht.1.sig⟩
  unfold Packet.P
  simp_rw [density_eq]
  exact continuous_const.mul (continuous_const.mul
    (continuous_iff_continuousAt.mpr fun y => (Zderiv _ y).continuousAt))

theorem retained_overlap (hp : Continuous P₀) (hh : ∀ y, 0 < P₀ y)
    (hm : 0 < M) (hn : 0 < N)
    (hb : ∀ y ∈ Ici (a+1), M*φ (a-β) y ≤ P₀ y)
    (hd : d ≤ u-a) (hu : u-a ≤ D) (hx : 0 ≤ u-a+β) :
    M*(overlap (D+β) N - N*TableBound.Q (d-1)) ≤
    ∫ y in Ici (a+1), harm (P₀ y) (M*N*φ u y) := by
  let f := fun y => harm (M*φ (a-β) y) (M*N*φ u y)
  have hi : Integrable f := integrated (by unfold φ gaussianPDFReal; fun_prop)
    (fun y => mul_pos hm (phi_pos _ _)) u (mul_pos hm hn).le
  have hl : (∫ y in Iio (a+1), f y) ≤ M*N*TableBound.Q (d-1) := by
    have h1 : TableBound.Q (u-a-1) ≤ TableBound.Q (d-1) :=
      measureReal_mono (Ici_subset_Ici.mpr (by linarith))
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 (mul_pos hm hn).le)
    rw [← below_one,← integral_const_mul]
    exact setIntegral_mono_on hi.integrableOn
      (((integrable_gaussianPDFReal u 1).const_mul (M*N)).integrableOn)
      measurableSet_Iio (fun y _ => (sum_harm (mul_pos hm (phi_pos _ _))
        (mul_pos (mul_pos hm hn) (phi_pos u y)).le).2)
  have ht := integral_add_compl measurableSet_Iio (s:=Iio (a+1)) hi
  rw [compl_Iio] at ht
  have he : (∫ y, f y) = M*overlap (u-a+β) N := by
    rw [show u-a+β = u-(a-β) by ring]
    exact shifted_overlap hm _ _ _
  have hj := overlap_decreases hn hx (show u-a+β ≤ D+β by linarith)
  have hk : (∫ y in Ici (a+1), f y) ≤ ∫ y in Ici (a+1), harm (P₀ y) (M*N*φ u y) := by
    exact setIntegral_mono_on hi.integrableOn (integrated hp hh u (mul_pos hm hn).le).integrableOn
      measurableSet_Ici (fun y hy => lower_harm (mul_pos hm (phi_pos _ _))
        (mul_pos (mul_pos hm hn) (phi_pos u y)).le (hb y hy))
  linarith only [ht,he,hk,hl,mul_le_mul_of_nonneg_left hj hm.le]

theorem pressure_product {A B' : ℝ} (hA : 0 ≤ A) (hh : B' ≤ A) (hv : d ≤ v)
    (hx : 0 ≤ x) (hz : z ≤ x) :
    (max z 0)^2*B' - v ≤ x^2*A - d := by
  refine sub_le_sub ?_ hv
  exact le_trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) (max_le hz hx) 2) hA)

/-- The lower envelope for P is an explicit hypothesis of the pressure calculation. -/
theorem pressure (ht : T ∈ p.canonical)
    (hc : ComparisonAt p T a r) (hx : OutCut (R (p.fit T)) T a r)
    (ho : Outgoing (R (p.fit T)) a r u) (hm : 0 < M) (hn : 0 < N)
    (hb : ∀ y ∈ Ici (a+1), M*φ (a-β) y ≤ Packet.P p.source (Iic r) T y)
    (hβ : 0 ≤ β) (hd : d ≤ u-a) (hu : u-a ≤ D)
    (hG : gamma (r-a) ≤ G) (hv : R (p.fit T) u ≤ V) :
    M*((max (d-G) 0)^2*(overlap (D+β) N-N*TableBound.Q (d-1))-N*V) ≤
      Packet.L p.source (Iic r) T (p.fit T) := by
  obtain ⟨hp,hh⟩ := density_data ht r
  have hu' := ho.1
  have hm' := mul_pos hm hn
  have h1 := retained_overlap hp hh hm hn hb hd hu (by linarith)
  have h2 := hc.2.2 u ho.2.1 (by linarith only [hu',hx.2.2.2.2.2.2.2.1]) (M*N) hm'.le
  have h3 := gamma_spec (show r-a ∈ Icc (0:ℝ) 4.2 from
    ⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩)
  have h4 := pressure_product (setIntegral_nonneg measurableSet_Ici
    (fun y _ => (sum_harm (hh y) (mul_pos hm' (phi_pos u y)).le).1)) h1
    (mul_le_mul_of_nonneg_left hv hm'.le)
    (show 0 ≤ u-(a+gamma (r-a)) by linarith only [hu',h3.1.2])
    (show d-G ≤ u-(a+gamma (r-a)) by linarith)
  exact (le_of_eq (by ring)).trans (h4.trans h2)

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoWeights -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central
variable {A Q L U : ℝ}

def tail (p : Parameters) (x : ℝ) := p.source.real (Ioi x)

theorem tpos (p : Parameters) (x : ℝ) : 0 < tail p x := by
  have h := (source_halves p x).2
  rw [compl_Iic] at h
  exact ENNReal.toReal_pos h (measure_ne_top _ _)

theorem span (p : Parameters) (hx : x ≤ y) :
    p.source.real (Ioc x y) = tail p x - tail p y := by
  rw [← Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hx) measurableSet_Ioi]
  rfl

theorem shift_density (hp : p.σ=5) (a x : ℝ) :
    dens p (a+x) = dens p a * exp (-a*x/25-x^2/50) := by
  rw [Numbers.source_density hp,Numbers.source_density hp]
  rw [div_eq_mul_inv (unitFactor/5),div_eq_mul_inv (unitFactor/5),← exp_neg,← exp_neg,
    mul_assoc,← exp_add]
  ring_nf

theorem density_int (p : Parameters) (a : ℝ) : Integrable (fun x => dens p (a+x)) := by
  have hi : Integrable (dens p) := integrable_gaussianPDFReal .. 
  exact ((measurePreserving_add_left volume a).integrable_comp hi.aestronglyMeasurable).mpr hi

theorem translate (p : Parameters) {S U : Set ℝ} (hs : MeasurableSet S) (hu : MeasurableSet U)
    (he : ∀ x, a+x ∈ S ↔ x ∈ U) :
    p.source.real S = ∫ x in U, dens p (a+x) := by
  rw [← integral_indicator_one hs,source,integral_gaussianReal_eq_integral_smul p.Vpos,
    ← integral_add_left_eq_self _ a,← integral_indicator hu]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ U <;> simp [indicator,he z,h,dens]

theorem tslide (p : Parameters) (a s : ℝ) :
    tail p (a+s) = ∫ x in Ioi s, dens p (a+x) :=
  translate p measurableSet_Ioi measurableSet_Ioi (by simp)

theorem bslide (p : Parameters) (a L U : ℝ) :
    p.source.real (Ioc (a+L) (a+U)) = ∫ x in Ioc L U, dens p (a+x) :=
  translate p measurableSet_Ioc measurableSet_Ioc (by simp)

theorem mills_ratio (hp : p.σ=5) (r : ℝ) :
    tail p r / dens p r = ∫ z in Ioi (0:ℝ), exp (-r*z/25-z^2/50) := by
  have hd : 0 < dens p r := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [div_eq_iff hd.ne',mul_comm,← integral_const_mul,← add_zero r,
    tslide p r 0,add_zero]
  exact integral_congr_ae (.of_forall fun z => shift_density hp r z)

theorem product_order (hp : p.σ=5) (ha : a ≤ A) (hx : x ≤ y) :
    dens p (a+x)*dens p (A+y) ≤ dens p (A+x)*dens p (a+y) := by
  rw [shift_density hp,shift_density hp,shift_density hp,shift_density hp,
    mul_mul_mul_comm,mul_mul_mul_comm (dens p A),mul_comm (dens p A),← exp_add,← exp_add]
  have hs (z) : 0 ≤ dens p z := gaussianPDFReal_nonneg ..
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hs _) (hs _))
  rw [exp_le_exp]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx)]

theorem normalized (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q) (hx : x ≤ Q) :
    dens p (a+x) / tail p (a+q) ≤ dens p (A+x) / tail p (A+Q) := by
  rw [div_le_div_iff₀ (tpos p _) (tpos p _)]
  have hq' : tail p (a+Q) ≤ tail p (a+q) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq' (gaussianPDFReal_nonneg ..))
  rw [tslide p A Q,tslide p a Q,← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on ((density_int p A).const_mul _).integrableOn
      ((density_int p a).const_mul _).integrableOn measurableSet_Ioi
  exact fun _ hy => product_order hp ha (hx.trans (le_of_lt hy))

theorem block_mono (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q) (hu : U ≤ Q) :
    p.source.real (Ioc (a+L) (a+U))/tail p (a+q) ≤
      p.source.real (Ioc (A+L) (A+U))/tail p (A+Q) := by
  rw [bslide,bslide,← integral_div,← integral_div]
  apply setIntegral_mono_on ((density_int p a).div_const _).integrableOn
      ((density_int p A).div_const _).integrableOn measurableSet_Ioc
  exact fun _ hy => normalized hp ha hq (hy.2.trans hu)

theorem excess_order (hp : p.σ=5) (ha : a ≤ A) (hs : 0 ≤ s) :
    tail p (A+s) / tail p A ≤ tail p (a+s) / tail p a := by
  have h := block_mono (L:=0) hp ha (q:=s) le_rfl le_rfl
  rw [add_zero,add_zero,span p (by linarith),span p (by linarith),
    div_le_div_iff₀ (tpos p _) (tpos p _)] at h
  rw [div_le_div_iff₀ (tpos p _) (tpos p _)]
  linarith only [h]

end Wits.Gaussian.V14.Geo
end
end
