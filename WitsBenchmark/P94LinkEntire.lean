/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Bridge
public import Wits.RemoteIrregular
import WitsBenchmark.V14Names
public import WitsBenchmark.CP90CutSource
public import WitsBenchmark.CP91CutFilter
public import WitsBenchmark.WarmReplayGeoSeed
public import WitsBenchmark.P94Bare
public import WitsBenchmark.V14CP98SlabSound

public import WitsBenchmark.P94Voucher
public import WitsBenchmark.CP95AtlasBooks

public import WitsBenchmark.CP85TallyTrialBins_M
public import WitsBenchmark.E17SharpMoment_M

public import WitsBenchmark.Main80Entry_T
public import WitsBenchmark.Main85Offset
public import WitsBenchmark.Main96Chain_M
public import WitsBenchmark.P94Cover

public import WitsBenchmark.P94LinkPeak
public import WitsBenchmark.P94AllVouchers

/- Source module: Main93Facets -/
@[expose] public section

/-! Every half-risk that faces another packet has a true mass ratio
and a true gap. At a negative cut the positive-direction pair is
obtained from the reflected policy, including the posterior law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {Φ : Measure ℝ} {T S : ℝ → ℝ} {a p q g r : ℝ}

def facingPacket (Φ : Measure ℝ) (g r : ℝ) :=
  IsProbabilityMeasure Φ ∧ (∀ z, |post Φ z| ≤ 2*|z|+11) ∧
  ∃ U V : Measure ℝ, ∃ _ : IsProbabilityMeasure U, ∃ _ : IsProbabilityMeasure V,
    Narrow U 0.0102 ∧ Narrow V 0.0102 ∧ Facing (post Φ) U V r g

def absentPacket (Φ : Measure ℝ) (r : ℝ) :=
  IsProbabilityMeasure Φ ∧ (∀ z, |post Φ z| ≤ 2*|z|+11) ∧
  ∀ z ≥ 0, max (post Φ z) 0 ≤ min (2*z+11) (capB z+r*0.9949⁻¹*unknownPrice z)

theorem twin_packets (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    facingPacket (signal T a p) (μ T p q-μ T a p) (weight p q/weight a p) ∧
    facingPacket (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) ∧
    absentPacket (signal T p q) (Q₀ q/weight p q) := by
  obtain ⟨w,v⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have hl := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have hr := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  letI : IsProbabilityMeasure (signal T a p) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (signal T p q) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (past T a p) :=
    part_probability ht (Saving.split_mass classical a).1 _
  letI : IsProbabilityMeasure (past T p q) :=
    part_probability ht (Saving.split_mass classical p).1 _
  letI : IsProbabilityMeasure (future T p q) :=
    part_probability ht (part_right classical q) _
  letI := w.probability ht
  letI := v.probability ht
  obtain ⟨_,h₁,_,h₂⟩ := w.law_bounds ht hₐ (hn.1.le.trans hw.2) hw.1 hl
  obtain ⟨h₃,_,_,h₄⟩ := v.law_bounds ht w.jump hw.2 (hw.1.trans hm.1.le) hr
  obtain ⟨h₅,h₆⟩ := both_facing (four_cells ht w v hₐ) (w.narrow ht) (v.narrow ht) h₃ h₁
  rw [signal_reverse ht] at h₆
  refine ⟨⟨inferInstance,h₂,_,_,w.probability ht,v.probability ht,w.narrow ht,v.narrow ht,h₅⟩,
    ⟨inferInstance,?_,Adjacent.turn (centered T p q) 0,Adjacent.turn (centered T a p) 0,
      inferInstance,inferInstance,narrow_turn_tight (v.narrow ht),narrow_turn_tight (w.narrow ht),h₆⟩,
    inferInstance,h₄,?_⟩
  · intro z
    rw [posterior_reverse,abs_neg,←abs_neg z]
    exact h₄ _
  have hs : Blend (signal T p q) (centered T p q) (future T p q) (past T p q)
      (weight p q) (Q₀ q) (backMass p) := part_blend ht v.order _
  obtain ⟨hr',hl'⟩ := v.tail_support ht w.jump
  intro z hz
  exact (hs.unknown (v.narrow ht) hr' hl' (v.exp_mass hw.2 (hw.1.trans hm.1.le))
    (v.mean_risk ht hr) le_rfl hz).2

theorem weight_mirror (h : a < p) : weight (-p) (-a) = weight a p := by
  have hm := reverse_int (p:=classical) rfl h (fun _ => 1)
  simpa only [weight,setIntegral_const,smul_eq_mul,mul_one] using hm

theorem signal_mirror (ht : T ∈ classical.canonical) (hs : S ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] S) (h : a < p) :
    signal S (-p) (-a) = Adjacent.turn (signal T a p) 0 := by
  unfold signal Adjacent.OneSided.LaterVerified.Restored.law
  rw [mirror_mean he h]
  have hm : classical.source.map (fun x => -x) = classical.source := Remote.reflect_map _
  conv_lhs => rw [←hm]
  rw [Adjacent.turn,Measure.map_map (hs.1.sig.fun_sub measurable_const) measurable_neg,
    Measure.map_map (by fun_prop) (ht.1.sig.fun_sub measurable_const)]
  apply Measure.map_congr
  have hv : flipLaw T =ᵐ[classical.source.map (fun x => -x)] S := by rwa [hm]
  filter_upwards [ae_of_ae_map measurable_neg.aemeasurable hv] with x hx
  simp only [flipLaw,neg_neg] at hx
  simp only [Function.comp_apply,←hx]
  ring

theorem previous_packet (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (-34.5:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    facingPacket (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) := by
  rcases le_total 0 p with h|h
  · exact (twin_packets ht ho hc he ⟨h,hw.2⟩ ha hp hq hn hm).2.1
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  have h₁ := (twin_packets hu ho hc he ⟨neg_nonneg.mpr h,by linarith only [hw.1]⟩
    (hj q hq) (hj p hp) (hj a ha) (mirror_next ht hu hf hm) (mirror_next ht hu hf hn)).1
  rw [signal_mirror ht hu hf hm.1,mirror_mean hf hn.1,mirror_mean hf hm.1,neg_sub_neg,
    weight_mirror hn.1,weight_mirror hm.1] at h₁
  exact h₁

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end


/-! Sharp endpoint bounds for the odds ratio. The lower exponent is
the smaller endpoint of a concave quadratic. The upper exponent uses
the distance from the knot to the closed interval of mean gaps. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {U V : Measure ℝ} {A B C : Span} {x y z g r f F b d : ℝ}

def oddsBox (A B : Span) (z : ℝ) : Span :=
  ⟨B.lo*Real.exp (min (A.lo*(z-A.lo/2)) (A.hi*(z-A.hi/2))),
    B.hi*Real.exp ((z^2-(max 0 (max (A.lo-z) (z-A.hi)))^2)/2)⟩

theorem odds_range (hg : A.has g) (hr : B.has r) (hp : 0 ≤ B.lo) (z : ℝ) :
    (oddsBox A B z).has (odds r g z) := by
  have hp' := hp.trans hr.1
  constructor
  · refine mul_le_mul hr.1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hp'
    rcases le_total z ((A.lo+A.hi)/2) with h|h
    · apply min_le_of_right_le
      have h₁ : 0 ≤ g+A.hi-2*z := by linarith only [h,hg.1]
      linarith only [mul_nonneg (sub_nonneg.mpr hg.2) h₁]
    apply min_le_of_left_le
    have h₁ : 0 ≤ 2*z-(A.lo+g) := by linarith only [h,hg.2]
    linarith only [mul_nonneg (sub_nonneg.mpr hg.1) h₁]
  refine mul_le_mul hr.2 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hp'.trans hr.2)
  have hd : max 0 (max (A.lo-z) (z-A.hi)) ≤ |z-g| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith only [hg.1] : A.lo-z ≤ -(z-g)) (neg_le_abs _)
    exact (sub_le_sub_left hg.2 _).trans (le_abs_self _)
  have h := pow_le_pow_left₀ (le_max_left _ _) hd 2
  rw [sq_abs] at h
  linarith only [h]

theorem capA_increases (hx : 0 ≤ x) (hy : x ≤ y) : capA x ≤ capA y := by
  have h₁ := Real.add_one_le_exp (0.5*x)
  have h₂ := Real.add_one_le_exp (0.5*(y-x))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (0.5*x)).le
  rw [←Real.exp_add,show 0.5*x+0.5*(y-x)=0.5*y by ring] at h₃
  unfold capA
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num))
  linarith only [h₃,mul_le_mul_of_nonneg_right
    (show 1 ≤ Real.exp (0.5*x) by linarith only [hx,h₁]) (sub_nonneg.mpr hy)]

theorem capB_increases (hy : x ≤ y) : capB x ≤ capB y := by
  have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (max_le_max hy (le_refl (0:ℝ))) (by norm_num : (0:ℝ) ≤ 0.5))
  unfold capB
  apply min_le_min_left
  unfold capD
  gcongr

theorem share_bounds (hx : 0 ≤ x) (hy : x ≤ y) (hf : 0 < f) (hF : f ≤ F)
    (hb : 0 < b) (hd : b ≤ d) : share x F b ≤ share y f d := by
  have h₁ := hf.trans_le hF
  have h₂ := hb.trans_le hd
  have h₃ := hx.trans hy
  have h₄ := mul_le_mul hy hd hb.le h₃
  rw [Adjacent.share,Adjacent.share,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul h₄ hF hf.le (mul_nonneg h₃ h₂.le)]

def shareBox (A B : Span) (z : ℝ) : Span :=
  ⟨share (oddsBox A B z).lo (capA z) 0.9949,
    share (oddsBox A B z).hi 0.9949 (capA (max (A.hi-z) (z-A.lo)))⟩

theorem share_range [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hg : A.has g) (hr : B.has r) (hp : 0 ≤ B.lo) (hz : 0 ≤ z)
    (hu : Narrow U 0.0102) (hv : Narrow V 0.0102) :
    (shareBox A B z).has (doubleP U V r g z) := by
  have h := odds_range hg hr hp z
  have h₁ : |z-g| ≤ max (A.hi-z) (z-A.lo) := by
    rw [abs_le]
    exact ⟨by linarith only [hg.2,le_max_left (A.hi-z) (z-A.lo)],
      (sub_le_sub_left hg.1 _).trans (le_max_right _ _)⟩
  have h₂ := hu.upper z
  rw [abs_of_nonneg hz] at h₂
  exact ⟨share_bounds (mul_nonneg hp (Real.exp_pos _).le) h.1 (F_positive U z)
    h₂ (by norm_num) (hv.plain _),share_bounds (odds_nn (hp.trans hr.1) _ _) h.2
    (by norm_num) (hu.plain z) (F_positive V _) ((hv.upper _).trans (capA_increases (abs_nonneg _) h₁))⟩

def coreFacing (A B : Span) (z : ℝ) : Span :=
  let P := shareBox A B z
  ⟨max (P.lo*(A.lo-capB (A.hi-z))-capB 0-8*cab A.hi*Real.exp (-4.2*(z+1.65))/0.9949) 0,
  (1-P.hi)*capB z+P.hi*(A.hi+capB (z-A.lo)+8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949)⟩

theorem core_encloses (hg : A.has g) (hl : 4.2 ≤ A.lo) (z : ℝ)
    (hp : (shareBox A B z).has x) (hn : 0 ≤ x)
    (h : y ∈ Icc (facingFloor x g z) (facingRoof x g z)) :
    (coreFacing A B z).has y := by
  have h₁ : 0 ≤ g := (by norm_num : (0:ℝ)≤4.2).trans (hl.trans hg.1)
  have h₂ : cab g ≤ cab A.hi := by unfold cab; exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hg.2 le_rfl) (by norm_num))
  constructor
  · refine le_trans ?_ h.1
    apply max_le_max _ le_rfl
    have hu : 0 ≤ A.lo-capB (A.hi-z) :=
      sub_nonneg.mpr ((min_le_left _ _).trans ((by norm_num : (0.5:ℝ)≤4.2).trans hl))
    exact sub_le_sub (sub_le_sub_right (mul_le_mul hp.1
      (sub_le_sub hg.1 (capB_increases (sub_le_sub_right hg.2 _))) hu hn) _)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (Real.exp_pos _).le) (by norm_num))
  refine h.2.trans ?_
  let Y := A.hi+capB (z-A.lo)+8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949
  have h₃ : 0 ≤ 8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cab_pos (h₁.trans hg.2)))
      (Real.exp_pos _).le) (by norm_num)
  have hu : capB z ≤ Y := by
    unfold Y
    have h' : capB z ≤ 0.5 := min_le_left _ _
    linarith only [h',hl,hg.1,hg.2,capB_pos (z-A.lo),h₃]
  have hv : g+capB (z-g)+8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949 ≤ Y := by
    refine add_le_add (add_le_add hg.2 (capB_increases (sub_le_sub_left hg.1 _))) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [hg.1])) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (cab_pos (h₁.trans hg.2)))) (by norm_num)
  change (1-x)*capB z+x*_ ≤ (1-(shareBox A B z).hi)*capB z+(shareBox A B z).hi*Y
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hn)) ?_
  linarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hu)]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end




/-! Endpoint quadrature of each positive half-risk, with an analytic
tail bound. The endpoint data used for weighing a whole row are common
to the two incident directions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {Φ : Measure ℝ} {A B : Span} {n : ℕ} {z : ℝ} {D : ℕ → Span}

def posPost (Φ : Measure ℝ) (z : ℝ) := (max (post Φ z) 0)^2

theorem paid_integrable [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) :
    Integrable (posPost Φ) noise := by
  have hi : Integrable (fun z => (post Φ z)^2) noise := by
    simpa only [zero_add,zero_sub,neg_sq] using!
      R_integrable (post_cont Φ) (by norm_num : (0:ℝ) ≤ 11) h 0
  have hc := post_cont Φ
  refine hi.mono' (Continuous.aestronglyMeasurable (by unfold posPost;fun_prop)) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,posPost,abs_of_nonneg (sq_nonneg _)]
  rcases le_total 0 (post Φ z) with hz|hz
  · rw [max_eq_left hz]
  rw [max_eq_right hz]
  simpa using sq_nonneg (post Φ z)

theorem bell_eight : bell 8 ≤ 1e-13 := by
  have hx : (10^13:ℝ) ≤ Real.exp (8^2/2) := by
    calc
      _ ≤ (2.7:ℝ)^32 := by norm_num
      _ ≤ Real.exp 1 ^ 32 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul];norm_num
  rw [bell_eq,Quad.shape,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [V13.Fin.factor,hx]

theorem paid_tail [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) :
    (∫ z in Ioi (8:ℝ), posPost Φ z ∂noise) ≤ 1e-11 := by
  have hi : Integrable (fun z : ℝ => 12*(z^2-1)) noise :=
    ((noise_int 2).sub (integrable_const 1)).const_mul _
  have hu (z : ℝ) (hz : z ∈ Ioi (8:ℝ)) : posPost Φ z ≤ 12*(z^2-1) := by
    have h₀ : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 8).trans (le_of_lt hz)
    have h₁ := h z
    rw [abs_of_nonneg h₀] at h₁
    refine le_trans (pow_le_pow_left₀ (le_max_right _ _) (max_le
      ((le_abs_self _).trans h₁) (by linarith only [h₀])) 2) ?_
    nlinarith only [sq_nonneg (z-8),show (8:ℝ)<z from hz]
  have he := setIntegral_mono_on (paid_integrable h).integrableOn hi.integrableOn measurableSet_Ioi hu
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have he₁ := Resolution.tail_two 8
  rw [integral_Ici_eq_integral_Ioi] at he₁
  rw [integral_const_mul,he₁] at he
  linarith only [he,bell_eight]

def noiseKnot (i : ℕ) := (i:ℝ)/200
def noiseStrip (i : ℕ) := noise.real (Ioc (noiseKnot i) (noiseKnot (i+1)))
def halfLower (D : ℕ → Span) (n : ℕ) :=
  ∑ i ∈ Finset.range n, noiseStrip i * (D i).lo^2
def halfUpper (D : ℕ → Span) (n : ℕ) :=
  ∑ i ∈ Finset.range n, noiseStrip i * (D (i+1)).hi^2

theorem pay_rows [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11)
    (hh : ∀ i ≤ n, 0 ≤ (D i).lo ∧ (D i).has (max (post Φ (noiseKnot i)) 0)) :
    (∫ z in Ioc 0 (noiseKnot n), posPost Φ z ∂noise) ∈
      Icc (halfLower D n) (halfUpper D n) := by
  induction n with
  | zero => simp [halfLower,halfUpper,noiseKnot]
  | succ n ih =>
      have hs := ih (fun i hi => hh i (by omega))
      have h₁ := hh n (by omega)
      have h₂ := hh (n+1) le_rfl
      have hf := paid_integrable h
      have h₃ := rectangles Φ (noiseKnot n) (noiseKnot (n+1))
      have h₄ : 0 ≤ noiseStrip n := measureReal_nonneg
      have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.1 h₁.2.1 2) h₄
      have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) h₂.2.2 2) h₄
      have h₇ : 0 ≤ noiseKnot n := by unfold noiseKnot;positivity
      have h₈ : noiseKnot n ≤ noiseKnot (n+1) := by unfold noiseKnot;push_cast;linarith
      rw [← Ioc_union_Ioc_eq_Ioc h₇ h₈,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc hf.integrableOn hf.integrableOn]
      simp only [halfLower,halfUpper,Finset.sum_range_succ]
      exact ⟨add_le_add hs.1 (h₅.trans h₃.1),add_le_add hs.2 (h₃.2.trans h₆)⟩

def halfTotal (D : ℕ → Span) : Span := ⟨halfLower D 1600,halfUpper D 1600 + 1e-11⟩

theorem pay_half [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11)
    (hh : ∀ i ≤ 1600, 0 ≤ (D i).lo ∧ (D i).has (max (post Φ (noiseKnot i)) 0)) :
    (halfTotal D).has (halfPaid Φ) := by
  have h₀ := pay_rows h hh
  rw [show noiseKnot 1600=8 by norm_num [noiseKnot]] at h₀
  have h₁ := paid_integrable h
  have h₂ : 0 ≤ ∫ z in Ioi (8:ℝ), posPost Φ z ∂noise :=
    integral_nonneg fun _ => sq_nonneg _
  change (∫ z in Ioi 0, posPost Φ z ∂noise) ∈ Icc (halfLower D 1600) (halfUpper D 1600+1e-11)
  rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 8),setIntegral_union
    Ioc_disjoint_Ioi_same measurableSet_Ioi h₁.integrableOn h₁.integrableOn]
  exact ⟨h₀.1.trans (le_add_of_nonneg_right h₂),add_le_add h₀.2 (paid_tail h)⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end


/-! Independent finite expressions for the facing and outward
half-risk bounds. The relevant data are two endpoints of a gap and
two endpoints of a positive mass ratio. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {Φ : Measure ℝ} {A B : Span} {r g t z : ℝ}

def faceEdge (A B : Span) (z : ℝ) : Span :=
  if z ≤ A.lo+1.65 then coreFacing A B z else ⟨0,2*z+11⟩

def outerEdge (t z : ℝ) : Span :=
  ⟨0,min (2*z+11) (capB z+t*0.9949⁻¹*unknownPrice z)⟩

def faceCharge (A B : Span) := halfTotal (fun i => faceEdge A B (noiseKnot i))
def outerCharge (t : ℝ) := halfTotal (fun i => outerEdge t (noiseKnot i))

theorem face_covered (h : facingPacket Φ g r) (hg : A.has g) (hl : 4.2 ≤ A.lo)
    (hr : B.has r) (hp : 0 ≤ B.lo) (hz : 0 ≤ z) :
    0 ≤ (faceEdge A B z).lo ∧ (faceEdge A B z).has (max (post Φ z) 0) := by
  obtain ⟨_,h₀,U,V,hU,hV,hu,hv,h⟩ := h
  letI := hU
  letI := hV
  unfold faceEdge
  split
  · next h₁ =>
      have h₂ := h z ⟨hz,h₁.trans (add_le_add hg.1 le_rfl)⟩
      exact ⟨le_max_right _ _,core_encloses hg hl z (share_range hg hr hp hz hu hv)
        (doubleP_in U V (hp.trans hr.1) g z).1 h₂⟩
  have hu' := h₀ z
  rw [abs_of_nonneg hz] at hu'
  exact ⟨le_rfl,le_max_right _ _,max_le ((le_abs_self _).trans hu') (show 0 ≤ 2*z+11 by linarith only [hz])⟩

theorem face_paid (h : facingPacket Φ g r) (hg : A.has g) (hl : 4.2 ≤ A.lo)
    (hr : B.has r) (hp : 0 ≤ B.lo) : (faceCharge A B).has (halfPaid Φ) := by
  letI := h.1
  refine pay_half h.2.1 ?_
  intro i _
  exact face_covered h hg hl hr hp (by unfold noiseKnot;positivity)

theorem outer_paid (h : absentPacket Φ r) (ht : r ≤ t) :
    (outerCharge t).has (halfPaid Φ) := by
  letI := h.1
  refine pay_half h.2.1 ?_
  intro i _
  refine ⟨le_rfl,le_max_right _ _,le_trans (h.2.2 _ (by unfold noiseKnot;positivity)) ?_⟩
  exact min_le_min le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by norm_num)) (unknown_positive _)))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
end

/- Source module: P94Transport -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
set_option Elab.async false

def route (v : Isolated.Route) : Route := ⟨v.w,v.a,v.b,v.c,v.e,v.steps,v.code⟩
def billSet (s : Isolated.BillSet) : BillSet :=
  ⟨s.w,s.j₀,s.j₁,s.d,s.D,s.K,s.l,s.z,s.n,s.B,s.fine⟩
def restore (A : Isolated.Book) : Book :=
  ⟨A.W,A.tokens,A.routes,A.plans,fun i => route (A.r i),fun i => billSet (A.b i),
    A.floorIndex,A.routeId,A.planId⟩

theorem inspect_eq (g : ℕ → Bool) (n : ℕ) : inspectAll g n = Bare.inspectAll g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inspectAll,Bare.inspectAll,ih]

theorem walk_eq (P : ℕ → ℕ) (w H A k K m j q : ℕ) :
    walk P w H A k K m j q = Bare.walk P w H A k K m j q := by
  induction m generalizing j q with
  | zero => rfl
  | succ n ih => rw [walk,Bare.walk,ih]; rfl

theorem quick_eq (f : ℕ → ℕ → ℕ) (w a b d D K z n l B : ℕ) :
    Quick.meterBands f w a b d D K z n l B = Isolated.Quick.meterBands f w a b d D K z n l B := by
  induction n generalizing l B with
  | zero => rfl
  | succ n ih => rw [Quick.meterBands,Isolated.Quick.meterBands,ih]; rfl

private theorem tiny_center : Tiny.centerNat = Isolated.Tiny.centerNat := rfl

private theorem tiny_meet : Tiny.meetCode = Isolated.Tiny.meetCode := by
  funext D T n
  unfold Tiny.meetCode Isolated.Tiny.meetCode
  rw [tiny_center]
  rfl

private theorem tiny_overlap : Tiny.overlapCode = Isolated.Tiny.overlapCode := by
  funext D T
  unfold Tiny.overlapCode Isolated.Tiny.overlapCode
  rw [tiny_meet]
  rfl

private theorem tiny_rebate : Tiny.rebate = Isolated.Tiny.rebate := by
  funext m s d D K T
  unfold Tiny.rebate Isolated.Tiny.rebate
  rw [tiny_overlap]
  rfl

theorem tiny_eq (f : ℕ → ℕ → ℕ) (w a b d D K z n l B : ℕ) :
    Tiny.meterBands f w a b d D K z n l B = Isolated.Tiny.meterBands f w a b d D K z n l B := by
  induction n generalizing l B with
  | zero => rfl
  | succ n ih => 
    rw [Tiny.meterBands,Isolated.Tiny.meterBands,ih]
    refine congrArg (· && _) (decide_eq_decide.mpr ?_)
    unfold Tiny.meter Isolated.Tiny.meter
    rw [tiny_rebate]
    exact Iff.rfl

theorem locked_eq (A : Isolated.Book) : (restore A).locked = A.locked := by
  unfold Book.locked Isolated.Book.locked
  rw [inspect_eq]
  rfl

theorem routes_eq (A : Isolated.Book) : (restore A).routesOK = A.routesOK := by
  unfold Book.routesOK Isolated.Book.routesOK
  rw [inspect_eq]
  apply congrArg (fun g => Bare.inspectAll g A.routes)
  funext h
  unfold Route.approved Isolated.Route.approved verify Isolated.verify
  rw [walk_eq]
  rfl

theorem payments_eq (A : Isolated.Book) (f : ℕ → ℕ → ℕ) :
    (restore A).paymentsOK f = A.paymentsOK f := by
  unfold Book.paymentsOK Isolated.Book.paymentsOK
  rw [inspect_eq]
  apply congrArg (fun g => Bare.inspectAll g A.plans)
  funext h
  unfold BillSet.approved Isolated.BillSet.approved
  rw [quick_eq,tiny_eq]
  rfl

theorem span_eq (A : Isolated.Book) (j t k l fuel n : ℕ) :
    (restore A).span j t k l fuel n = A.span j t k l fuel n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [Book.span,Isolated.Book.span]
    simp only [ih]
    rfl

theorem crossing_eq (A : Isolated.Book) (j t k : ℕ) :
    (restore A).crossing j t k = A.crossing j t k := by
  unfold Book.crossing Isolated.Book.crossing
  rw [span_eq,span_eq,span_eq,span_eq]
  rfl

theorem sweep_eq (A : Isolated.Book) (j t : ℕ) :
    sweep (restore A) j t = Isolated.sweep A j t := by
  unfold sweep Isolated.sweep
  rw [inspect_eq]
  exact congrArg (fun g => Bare.inspectAll g 32) (funext (crossing_eq A j t))

theorem book_ready {j : ℕ} (h : Isolated.Voucher j) :
    ∃ A f, verified (restore A) f j = true ∧ Debit.Covered A f j := by
  obtain ⟨A,f,b,hl,hr,hp,hb,hs,hf⟩ := h
  have hu : right j ≤ b := by
    unfold right
    by_contra! h
    have hl : b ≤ Nat.sqrt (6400+(j+1)^2) := by omega
    have hs := Nat.le_sqrt.mp hl
    rw [← sq] at hs
    exact (Nat.not_le.mpr hb) hs
  rw [← inspect_eq] at hs
  have hc : (restore A).crossings j (j+1) (182-j) (right j) 0 32 = true := by
    apply of_sweeps
    intro t ht h
    rw [sweep_eq]
    have ha := inspect_spec _ hs (show t-(182-j) < b-(182-j) by omega)
    rwa [Nat.add_sub_of_le ht] at ha
  refine ⟨A,f,?_,hf⟩
  rw [verified,Book.dealt,locked_eq,routes_eq,payments_eq,hl,hr,hp,hc]
  rfl

end Wits.Gaussian.V14.P1B94
end
end

/- Source module: Main96Index -/
@[expose] public section

namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option Elab.async false

def old96 (i m j : Nat) : Prop :=
  i < 2760 ∧ m < 5 ∧ j < 3950 ∧ firstCandidate i ≤ j ∧
  j ≤ lastCandidate i ∧ j ≤ pressureLast i

def test96 (i m j : Nat) : Prop :=
  (5*i+m < 2580 → 821 ≤ j ∧ j ≤ 1686) ∧
  (j=0 → 5*i+m < 4363)

theorem old_zero96 (i m : Nat) :
    old96 i m 0 ↔ m < 5 ∧ 516 ≤ i ∧ i < 1240 := by
  unfold old96 firstCandidate
  split
  · omega
  split
  · omega
  · have h : 200 ≤ max (max 200 ((103*i+320-120896)/320))
        (if i < 2571 then 0 else (23*i+80-20080)/80) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    omega

/-- Exact characterization on the pressure-filtered index set before
    live-book and signed tests. The last subcell is included. -/
theorem removed96 (i m j : Nat) :
    old96 i m j ∧ ¬test96 i m j ↔
      m < 5 ∧ j=0 ∧ 4363 ≤ 5*i+m ∧ 5*i+m < 6200 := by
  constructor
  · rintro ⟨h,hn⟩
    have hc : 5*i+m < 2580 → 821 ≤ j ∧ j ≤ 1686 := by
      intro ht
      have hi : i < 516 := by omega
      have h₁ := h.2.2.2.1
      have h₂ := h.2.2.2.2.1
      rw [firstCandidate,if_pos hi] at h₁
      rw [lastCandidate,if_pos hi] at h₂
      exact ⟨h₁,h₂⟩
    have h0 : j=0 := by
      apply Classical.byContradiction
      intro hj
      exact hn ⟨hc,fun he => (hj he).elim⟩
    subst j
    have ho := (old_zero96 i m).mp h
    have hge : 4363 ≤ 5*i+m := Nat.le_of_not_gt (fun hz => hn ⟨hc,fun _ => hz⟩)
    omega
  · rintro ⟨hm,rfl,hl,hu⟩
    exact ⟨(old_zero96 i m).mpr (by omega), fun ht => (Nat.not_lt_of_ge hl) (ht.2 rfl)⟩

def decode96 (n : Fin 1837) : Nat × Nat × Nat :=
  ((4363+n.val)/5,(4363+n.val)%5,0)

theorem decode_removed96 (n : Fin 1837) :
    old96 (decode96 n).1 (decode96 n).2.1 (decode96 n).2.2 ∧
      ¬test96 (decode96 n).1 (decode96 n).2.1 (decode96 n).2.2 := by
  rw [removed96]
  refine ⟨Nat.mod_lt _ (by decide),rfl,?_,?_⟩ <;> simp only [decode96,Nat.div_add_mod] <;> omega

theorem decode_complete96 (i m j : Nat) (h : old96 i m j) (hn : ¬test96 i m j) :
    ∃ n : Fin 1837, decode96 n = (i,m,j) ∧ ∀ k : Fin 1837, decode96 k = (i,m,j) → k=n := by
  obtain ⟨hm,hj,hl,hu⟩ := (removed96 i m j).mp ⟨h,hn⟩
  refine ⟨⟨5*i+m-4363,by omega⟩,?_,?_⟩
  · simp only [decode96,Prod.mk.injEq]
    omega
  · intro k hk
    simp only [decode96,Prod.mk.injEq] at hk
    apply Fin.ext
    simp only
    omega

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end

/- Source module: Main93Ratio_M -/
@[expose] public section

/-! ### Main93Ratio -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false

theorem shift_ratio {a p q d c : ℝ} (hd : 0 ≤ d) (ha : a ≤ p - d) (hp : p < q)
    (hc : 1 + c ≤ Real.exp (p*d/25 - d^2/50)) : c ≤ weight a p / weight p q := by
  have h : (1+c)*weight p q ≤ classical.source.real (Ioc (-d+p) (-d+q)) := by
    have he : weight p q = ∫ x in Ioc p q, dens classical (0+x) := by
      simpa only [zero_add] using! Geo.bslide classical 0 p q
    rw [he,Geo.bslide,← integral_const_mul]
    refine setIntegral_mono_on ((Geo.density_int classical 0).const_mul _).integrableOn
      (Geo.density_int classical (-d)).integrableOn measurableSet_Ioc ?_
    intro x hx
    rw [zero_add,add_comm (-d),Geo.shift_density (p:=classical) (by rfl),mul_comm (1+c)]
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hx.1.le hd]
  have h' := h.trans (measureReal_mono (Ioc_subset_Ioc
    (by linarith only [ha] : a ≤ -d+p) (by linarith only [hd] : -d+q ≤ q)))
  have hap : a ≤ p := by linarith only [hd,ha]
  have hpos : 0 < weight p q := Outer.interval_mass_pos classical hp
  rw [le_div_iff₀ hpos]
  unfold weight at *
  rw [Geo.span classical hp.le,Geo.span classical (hap.trans hp.le)] at h'
  rw [Geo.span classical hap,Geo.span classical hp.le]
  linarith only [h']

theorem pilot_ratio {a p q : ℝ} (hp : 831/80 ≤ p) (ha : 4.569 ≤ p-a)
    (hq : p < q) : 3.39 ≤ weight a p / weight p q := by
  refine shift_ratio (d:=4.569) (by norm_num) (by linarith only [ha]) hq ?_
  have h := lower_exp (x:=p*4.569/25 - 4.569^2/50) 37022607 25000000 4390000
    (by decide) (by norm_num;linarith only [hp]) (by decide +kernel)
  exact le_trans (by norm_num) h

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/-! ### Main93Row -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false

theorem exp17 : Real.exp 1.7 ≤ 5.56 := by
  have h := lower_exp (x:=-1.7) (-17) 10 180000 (by decide) (by norm_num) (by decide +kernel)
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
  exact h.trans (by norm_num)

theorem exp10 : Real.exp (-10) ≤ 0.00005 := by
  have h := lower_exp (x:=10) 10 1 20000000000 (by decide) (by norm_num) (by decide +kernel)
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact le_trans (by norm_num) h

def gapBox : Span := ⟨4.2,4.202⟩
def logFloor (x : ℝ) := min (4.2*(x-4.2/2)) (4.202*(x-4.202/2))
def price (e : ℝ) := Adjacent.share (3.39*e) 1.15 0.9949 * 4.1 - 0.004

theorem price_floor {x e : ℝ} (hx : 1.4 ≤ x) (hx' : x ≤ 3.4)
    (he : 0 ≤ e) (h : e ≤ Real.exp (logFloor x)) (r : ℝ) :
    price e ≤ (faceEdge gapBox ⟨3.39,r⟩ x).lo := by
  have hA : capA x ≤ 1.15 := by
    refine (capA_increases (by linarith) hx').trans ?_
    unfold capA
    rw [show (0.5:ℝ)*3.4=1.7 by norm_num]
    norm_num
    linarith only [exp17]
  have hB : capB (4.202-x) ≤ 0.1 := by
    refine (capB_increases (show 4.202-x ≤ 3.4 by linarith)).trans ?_
    refine (min_le_right _ _).trans ?_
    unfold capD
    rw [max_eq_left (by norm_num : (0:ℝ) ≤ 3.4),show (0.5:ℝ)*3.4=1.7 by norm_num]
    norm_num
    linarith only [exp17]
  have h₀ : capB 0 ≤ 0.003 := by
    refine (min_le_right _ _).trans ?_
    norm_num [capD]
  have h₁ : 8*cab 4.202*Real.exp (-4.2*(x+1.65))/0.9949 ≤ 0.001 := by
    have hf := (Real.exp_le_exp.mpr (show -4.2*(x+1.65) ≤ -10 by linarith)).trans exp10
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf
      (by norm_num [cab] : (0:ℝ) ≤ 8*cab 4.202)) (by norm_num : (0:ℝ) ≤ 0.9949)) (by norm_num [cab])
  have h₂ : 0 < capA x := by
    have h₃ := Real.add_one_le_exp (0.5*x)
    unfold capA
    have : 0 ≤ Real.exp (0.5*x)-1-0.5*x := by linarith
    positivity
  have hs := share_bounds (show 0 ≤ 3.39*e by positivity)
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3.39)) h₂ hA
    (by norm_num : (0:ℝ) < 0.9949) le_rfl
  have hs' : 0 ≤ Adjacent.share (3.39*e) 1.15 0.9949 := by unfold Adjacent.share; positivity
  have hw := mul_le_mul hs (show 4.1 ≤ 4.2-capB (4.202-x) by linarith) (by norm_num) (hs'.trans hs)
  rw [faceEdge,if_pos (show x ≤ gapBox.lo+1.65 by change x ≤ 4.2+1.65;linarith)]
  refine le_trans ?_ (le_max_left _ _)
  change price e ≤ Adjacent.share (3.39*Real.exp (logFloor x)) (capA x) 0.9949 *
    (4.2-capB (4.202-x)) - capB 0 - 8*cab 4.202*Real.exp (-4.2*(x+1.65))/0.9949
  unfold price
  linarith only [hw,h₀,h₁]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end
end

/- Source module: Main93Step -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false

variable {Φ : Measure ℝ} {g r : ℝ}

def acc (Φ : Measure ℝ) (x : ℝ) := ∫ z in Ioc 0 x, posPost Φ z ∂noise

theorem step (hf : facingPacket Φ g r) (hg : gapBox.has g) (hr : 3.39 ≤ r)
    {x y a : ℝ} (b e d : ℝ) (h : a ≤ acc Φ x)
    (hx : 1.4 ≤ x) (hy : y ≤ 3.4) (hxy : x ≤ y)
    (he : e ≤ Real.exp (logFloor x)) (hd : d ≤ Real.exp (-(y^2/2)))
    (he' : 0 ≤ e) (hd' : 0 ≤ d) (hp : 0 ≤ price e)
    (hb : b ≤ a + (0.398*((y-x)*d))*(price e)^2) :
    b ≤ acc Φ y := by
  letI := hf.1
  have hx' : 0 ≤ x := by linarith
  have hs := (face_covered hf hg (by norm_num [gapBox])
    (show (Span.mk 3.39 r).has r from ⟨hr,le_rfl⟩)
    (by norm_num) hx').2.1
  have hc := (price_floor hx (hxy.trans hy) he' he r).trans hs
  have h₁ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (sub_nonneg.mpr hxy)) (by norm_num : (0:ℝ) ≤ 0.398)).trans (lower_noise hx' hxy)
  have h₂ := (mul_le_mul h₁ (pow_le_pow_left₀ hp hc 2) (sq_nonneg _) measureReal_nonneg).trans
    (rectangles Φ x y).1
  have hi := paid_integrable hf.2.1
  unfold acc
  rw [← Ioc_union_Ioc_eq_Ioc hx' hxy,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn]
  exact hb.trans (add_le_add h h₂)

theorem capped (hf : facingPacket Φ g r) (x : ℝ) : acc Φ x ≤ halfPaid Φ := by
  letI := hf.1
  exact setIntegral_mono_set (paid_integrable hf.2.1).integrableOn
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun _ h => h.1))
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/- Source module: Main93Cells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false

variable {Φ : Measure ℝ} {g r : ℝ}


theorem pilot_paid (hf : facingPacket Φ g r) (hg : gapBox.has g) (hr : 3.39 ≤ r) :
    0.3 < halfPaid Φ := by
  have h14 : 0 ≤ acc Φ 1.4 := integral_nonneg (fun _ => sq_nonneg _)
  have h15 : 381940/100000000 ≤ acc Φ (15/10) := by
    refine step hf hg hr _ (((52570:ℕ):ℝ)/1000000) (((324652:ℕ):ℝ)/1000000) h14
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-1472801) 500000 52570 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-9) 8 324652 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h16 : 1047191/100000000 ≤ acc Φ (16/10) := by
    refine step hf hg hr _ (((80026:ℕ):ℝ)/1000000) (((278037:ℕ):ℝ)/1000000) h15
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-1262701) 500000 80026 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-32) 25 278037 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h17 : 2131968/100000000 ≤ acc Φ (17/10) := by
    refine step hf hg hr _ (((121821:ℕ):ℝ)/1000000) (((235746:ℕ):ℝ)/1000000) h16
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-1052601) 500000 121821 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-289) 200 235746 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h18 : 3765963/100000000 ≤ acc Φ (18/10) := by
    refine step hf hg hr _ (((185444:ℕ):ℝ)/1000000) (((197898:ℕ):ℝ)/1000000) h17
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-842501) 500000 185444 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-81) 50 197898 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h19 : 6013636/100000000 ≤ acc Φ (19/10) := by
    refine step hf hg hr _ (((282295:ℕ):ℝ)/1000000) (((164474:ℕ):ℝ)/1000000) h18
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-632401) 500000 282295 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-361) 200 164474 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h20 : 8818787/100000000 ≤ acc Φ (20/10) := by
    refine step hf hg hr _ (((429728:ℕ):ℝ)/1000000) (((135335:ℕ):ℝ)/1000000) h19
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-422301) 500000 429728 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-2) 1 135335 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h21 : 11996728/100000000 ≤ acc Φ (21/10) := by
    refine step hf hg hr _ (((654160:ℕ):ℝ)/1000000) (((110250:ℕ):ℝ)/1000000) h20
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-212201) 500000 654160 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-441) 200 110250 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h22 : 15289394/100000000 ≤ acc Φ (22/10) := by
    refine step hf hg hr _ (((995806:ℕ):ℝ)/1000000) (((88921:ℕ):ℝ)/1000000) h21
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-2101) 500000 995806 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-121) 50 88921 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h23 : 18447861/100000000 ≤ acc Φ (23/10) := by
    refine step hf hg hr _ (((1515882:ℕ):ℝ)/1000000) (((71005:ℕ):ℝ)/1000000) h22
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (207999) 500000 1515882 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-529) 200 71005 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h24 : 21292321/100000000 ≤ acc Φ (24/10) := by
    refine step hf hg hr _ (((2307576:ℕ):ℝ)/1000000) (((56134:ℕ):ℝ)/1000000) h23
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (418099) 500000 2307576 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-72) 25 56134 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h25 : 23729428/100000000 ≤ acc Φ (25/10) := by
    refine step hf hg hr _ (((3512745:ℕ):ℝ)/1000000) (((43936:ℕ):ℝ)/1000000) h24
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (628199) 500000 3512745 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-25) 8 43936 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h26 : 25738226/100000000 ≤ acc Φ (26/10) := by
    refine step hf hg hr _ (((5347333:ℕ):ℝ)/1000000) (((34047:ℕ):ℝ)/1000000) h25
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (838299) 500000 5347333 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-169) 50 34047 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h27 : 27344852/100000000 ≤ acc Φ (27/10) := by
    refine step hf hg hr _ (((8140063:ℕ):ℝ)/1000000) (((26121:ℕ):ℝ)/1000000) h26
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1048399) 500000 8140063 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-729) 200 26121 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h28 : 28599625/100000000 ≤ acc Φ (28/10) := by
    refine step hf hg hr _ (((12391341:ℕ):ℝ)/1000000) (((19841:ℕ):ℝ)/1000000) h27
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1258499) 500000 12391341 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-98) 25 19841 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h29 : 29560785/100000000 ≤ acc Φ (29/10) := by
    refine step hf hg hr _ (((18862918:ℕ):ℝ)/1000000) (((14920:ℕ):ℝ)/1000000) h28
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1468599) 500000 18862918 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-841) 200 14920 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h30 : 30285179/100000000 ≤ acc Φ (30/10) := by
    refine step hf hg hr _ (((28714378:ℕ):ℝ)/1000000) (((11108:ℕ):ℝ)/1000000) h29
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1678699) 500000 28714378 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-9) 2 11108 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h31 : 30823479/100000000 ≤ acc Φ (31/10) := by
    refine step hf hg hr _ (((43710921:ℕ):ℝ)/1000000) (((8188:ℕ):ℝ)/1000000) h30
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1888799) 500000 43710921 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-961) 200 8188 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h32 : 31218454/100000000 ≤ acc Φ (32/10) := by
    refine step hf hg hr _ (((66539649:ℕ):ℝ)/1000000) (((5976:ℕ):ℝ)/1000000) h31
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (2098899) 500000 66539649 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-128) 25 5976 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h33 : 31504781/100000000 ≤ acc Φ (33/10) := by
    refine step hf hg hr _ (((101291044:ℕ):ℝ)/1000000) (((4317:ℕ):ℝ)/1000000) h32
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (2308999) 500000 101291044 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-1089) 200 4317 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h34 : 31710067/100000000 ≤ acc Φ (34/10) := by
    refine step hf hg hr _ (((154191910:ℕ):ℝ)/1000000) (((3088:ℕ):ℝ)/1000000) h33
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (2519099) 500000 154191910 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-289) 50 3088 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  exact lt_of_lt_of_le (by norm_num) (h34.trans (capped hf _))
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/- Source module: Main88Combined_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option Elab.async false
variable {T : ℝ → ℝ} {a p q : ℝ}

theorem orientations_of_passages (h : ∀ V ∈ classical.canonical, Passage classical V) :
    Orientations classical := by
  intro V hv
  obtain ⟨U,hu,hf,_⟩ := Geo.reflected hv
  exact ⟨h V hv,U,hu,hf,h U hu⟩

theorem offset_after_central (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    let e := p-(μ T a p+μ T p q)/2
    ∃ C ∈ creditRange classical a p p, ∃ D ∈ creditRange classical p q p,
      |0.08*g*e-(paidMean T p q-paidMean T a p+C-D)| < 0.000118 :=
  offset_from_halves ht (orientations_of_passages hpast) canonical_main he hw ha hp hq hn hm

namespace Sweep
open Outer.Ranking
end Sweep
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData
end
end

/- Source module: Main93Final -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q : ℝ}

/-- A local mass-ratio constraint on the reflected side of a small mean gap. -/
theorem small_gap_ratio (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hg : μ T p q - μ T a p ∈ Icc (4.2:ℝ) 4.202) :
    weight a p / weight p q < 3.39 := by
  refine lt_of_not_ge ?_
  intro hr
  have ho := orientations_of_passages hpast
  have hc := canonical_main
  obtain ⟨l,r⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hs := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht)
    (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  have h₁ := (r.mean_residual ht l.jump hw.2 (hw.1.trans hm.1.le) hs).1
  have h₂ := r.mean_risk ht hs
  rw [shift_mean_risk ht] at h₂
  have hf := (twin_packets ht ho hc he hw ha hp hq hn hm).2.1
  have hh := pilot_paid hf hg hr
  have hn' : 0 ≤ halfPaid (signal T p q) :=
    integral_nonneg (fun _ => sq_nonneg _)
  unfold paidMean at h₁
  linarith only [hh,hn',h₁,h₂]

/-- Covers the P2B pilot k=0,row=831,sub=0,gap=0 without a C++ tie assumption.
    The conclusion holds through 34.5 whenever the preceding source width is at least 4.569. -/
theorem exclude_pilot_region (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (831/80:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hl : 4.569 ≤ p-a) :
    μ T p q - μ T a p ∉ Icc (4.2:ℝ) 4.202 := by
  intro hg
  exact not_lt_of_ge (pilot_ratio hw.1 hl hm.1)
    (small_gap_ratio ht hpast he ⟨(by norm_num : (0:ℝ) ≤ 831/80).trans hw.1,hw.2⟩ ha hp hq hn hm hg)
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/- Source module: Main94Barrier -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q : ℝ}

/-- A continuous exclusion test. The best nonnegative left shift stops
    at the previous switch or at zero, whichever is to the right. -/
theorem small_gap_barrier (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hg : μ T p q - μ T a p ∈ Icc (4.2:ℝ) 4.202) :
    p^2 - (max a 0)^2 < 73.9665 := by
  have hr := small_gap_ratio ht hpast he hw ha hp hq hn hm hg
  refine lt_of_not_ge ?_
  intro hb
  have hd := sub_nonneg.mpr (max_le hn.1.le hw.1)
  apply (not_le_of_gt hr)
  refine shift_ratio hd (by rw [sub_sub_cancel];exact le_max_left _ _) hm.1 ?_
  have hl : (147933:ℝ)/100000 ≤ p*(p-max a 0)/25 - (p-max a 0)^2/50 := by
    linarith only [hb]
  have h := lower_exp (x:=p*(p-max a 0)/25 - (p-max a 0)^2/50)
    147933 100000 4390000 (by decide) (by norm_num;exact hl) (by decide +kernel)
  exact le_trans (by norm_num) h

/-- Entire rectangles of source coordinates can be discarded using
    only the upper endpoint of the previous and lower of the next. -/
theorem exclude_rectangle {A P : ℝ} (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ≤ 34.5) (hA : a ≤ A) (hP : P ≤ p) (h0 : 0 ≤ P)
    (hb : 73.9665 ≤ P^2 - (max A 0)^2)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    μ T p q - μ T a p ∉ Icc (4.2:ℝ) 4.202 := by
  intro hg
  have r := small_gap_barrier ht hpast he ⟨h0.trans hP,hw⟩ ha hp hq hn hm hg
  exact (not_le_of_gt r) (hb.trans (sub_le_sub (pow_le_pow_left₀ h0 hP 2)
    (pow_le_pow_left₀ (le_max_right a 0) (max_le_max hA le_rfl) 2)))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/- Source module: Main106Rows_T -/
@[expose] public section

namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- A smaller central gap range only changes a contiguous prefix of the
original row ordering. The old keys outside that prefix are unchanged. -/
def rows106 (n i m j : Nat) :=
  (old96 i m j ∧ test96 i m j) ∧ (i < n → 866 ≤ j ∧ j ≤ 1682)

def size106 (n : Nat) := 29694758 - 245*n


variable {n i m j : Nat}








theorem counts106 : size106 492 = 29574218 ∧ size106 516 = 29568338 := by decide

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end

/- Source module: Main96Gate_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q : ℝ} {d : Mark} {s : Run}

/-- The previous switch may lie left of zero. The shift stops at zero
    in that case. -/
theorem shift_floor96 {w P : ℝ} (h0 : 0 ≤ w) (hw : w ≤ p-a)
    (hP : w ≤ P) (hp : P ≤ p) :
    2 * P * w - w^2 ≤ p^2 - (max a 0)^2 := by
  have h : max a 0 ≤ p-w := max_le (by linarith only [hw]) (by linarith only [hP,hp])
  have sq := pow_le_pow_left₀ (le_max_right a 0) h 2
  linarith only [sq,mul_le_mul_of_nonneg_right hp h0]

theorem origin_gap96 (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hg : μ T p q - μ T a p ∈ Icc (4.2:ℝ) 4.202) :
    p < (4363:ℝ)/400 := by
  have barrier := small_gap_barrier ht hpast he hw ha hp hq hn hm hg
  have width := (pair ht (hpast T ht) (canonical_main T ht) (he T ht) hw ha hp hq hn hm).1.growth
  apply lt_of_not_ge
  intro H
  have floor := shift_floor96 (by norm_num : (0:ℝ) ≤ 4.2) width.le (by norm_num) H
  linarith only [floor,barrier]

/-- Tests use the closed split interval. Cells meeting either endpoint
    of the central gap enclosure are retained. -/
def keep96 (d : Mark) : Prop := test96 d.row d.sub d.gap

theorem keep_actual96
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∀ d : Mark, d.tracks y → keep96 d) := by
  have hz : Actual (fun y => y.c ≤ 6.45 → central.holds y) :=
    close_stats (orientations_of_passages hpast) canonical_main he
  intro T ht a p q hw ha hp hq hn hm d hd
  have hc : (5*(d.row:ℝ)+d.sub)/400 ≤ p ∧ p ≤ (5*(d.row:ℝ)+d.sub+1)/400 := hd.2.1
  have hg : (2100+(d.gap:ℝ))/500 ≤ μ T p q - μ T a p ∧
      μ T p q - μ T a p ≤ (2101+(d.gap:ℝ))/500 := hd.2.2
  constructor
  · intro hl
    have lo : 5*(d.row:ℝ)+d.sub+1 ≤ 2580 := by
      exact_mod_cast (show 5*d.row+d.sub+1 ≤ 2580 by omega)
    have hz' := hz T ht a p q hw ha hp hq hn hm (by change p ≤ 6.45; linarith only [lo,hc.2])
    have H : 5.843 ≤ μ T p q - μ T a p ∧ μ T p q - μ T a p ≤ 7.572 := hz'.1
    constructor
    · by_contra he'
      have bad : (d.gap:ℝ) ≤ 820 := by exact_mod_cast (show d.gap ≤ 820 by omega)
      linarith only [H.1,hg.2,bad]
    · by_contra he'
      have bad : (1687:ℝ) ≤ d.gap := by exact_mod_cast (show 1687 ≤ d.gap by omega)
      linarith only [H.2,hg.1,bad]
  · intro h0
    rw [h0,Nat.cast_zero] at hg
    have hcut := origin_gap96 ht hpast he hw ha hp hq hn hm
      ⟨by linarith only [hg.1],by linarith only [hg.2]⟩
    have hlt : 5*(d.row:ℝ)+d.sub < 4363 := by linarith only [hc.1,hcut]
    exact_mod_cast hlt

def restrict96 (s : Run) : Run := {s with admitted := fun d => s.admitted d ∧ keep96 d}



def admitted96 (d : Mark) : Prop := old96 d.row d.sub d.gap ∧ keep96 d

theorem covered96
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∃ d : Mark, d.tracks y ∧ admitted96 d) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,m,j,hi,hj⟩ := pressure_bins (orientations_of_passages hpast) canonical_main he
    T ht a p q hw ha hp hq hn hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hi
  have htk : Mark.tracks ⟨i,m,j⟩ (stats T a p q) := by
    refine ⟨⟨h₁,h₂,h₅⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      dsimp [splitCell,gapCell] <;> linarith only [h₃,h₄,h₆,h₇]
  exact ⟨⟨i,m,j⟩,htk,⟨h₁,h₂,h₅,h₈.1,h₈.2,hj⟩,
    keep_actual96 hpast he T ht a p q hw ha hp hq hn hm _ htk⟩



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/- Source module: Main106Sweep_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b r : ℝ}

theorem first_length106 (h : Passage classical T)
    (u : Anchor95 T (R (classical.fit T)) a b r) : 2.45 < r-a := by
  obtain ⟨x,i,j,l,s,hx,hj,e,_,_,hen,_⟩ := h
  obtain ⟨h₁,_,h₂⟩ := anchor95_unique u (anchor95_of_junction hx hj e)
  rw [h₁,h₂]
  exact hen.1.1

/-- Only the first outgoing distance is used for the central gap. -/
theorem sharp_cells106
    (exit : ∀ T ∈ classical.canonical, ∀ {i j r}, Anchor95 T (R (classical.fit T)) i j r → 2.45 < r-i) :
    Actual (fun y => ∀ d : Mark, d.tracks y → d.row < 516 → 866 ≤ d.gap ∧ d.gap ≤ 1682) := by
  intro T ht a p q hw ha hp hq hn hm d hd hi
  have hc : (5*(d.row:ℝ)+d.sub)/400 ≤ p ∧ p ≤ (5*(d.row:ℝ)+d.sub+1)/400 := hd.2.1
  have cap : 5*(d.row:ℝ)+d.sub+1 ≤ 2580 := by
    have hs := hd.1.2.1
    exact_mod_cast (show 5*d.row+d.sub+1 ≤ 2580 by omega)
  obtain ⟨l,a₀,b₀,r,w,_,_⟩ := cover645_105 ht (exit T ht)
    (show p ∈ Icc (0:ℝ) 6.45 from ⟨hw.1,by linarith only [hc.2,cap]⟩)
    ((Wits.Gaussian.V14.Staircase.irremovable_iff (S:=T) ht Filter.EventuallyEq.rfl).mpr hp)
  obtain ⟨_,_,m⟩ := identify105 ht ha hq hn hm w
  apply gap_keys106 (p:=p) (i:=d.row) (m:=d.sub) m.gap
  exact ⟨by rw [abs_of_nonneg hw.1];exact hc,hd.2.2⟩

def reduced106 (d : Mark) := rows106 516 d.row d.sub d.gap

theorem covered106 (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∃ d : Mark, d.tracks y ∧ reduced106 d) := by
  have first := sharp_cells106 (fun V hv _ _ _ => first_length106 (hpast V hv))
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨d,hd,u⟩ := covered96 hpast he T ht a p q hw ha hp hq hn hm
  exact ⟨d,hd,u,first T ht a p q hw ha hp hq hn hm d hd⟩



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/- Source module: P94LinkMap -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters}
namespace Identical
theorem Geo_Bare_tableBase : @Geo.Bare.tableBase = @Geo.tableBase := by
  rfl
theorem Geo_Bare_priceEffort : @Geo.Bare.priceEffort = @Geo.priceEffort := by
  rfl
theorem Geo_Bare_feeR : @Geo.Bare.feeR = @Geo.feeR := by
  rfl
theorem Geo_Bare_feeL : @Geo.Bare.feeL = @Geo.feeL := by
  rfl
theorem Geo_Bare_r40 : @Geo.Bare.r40 = @Geo.r40 := by
  rfl
theorem Geo_Bare_a40 : @Geo.Bare.a40 = @Geo.a40 := by
  rfl
theorem Geo_Bare_qLower40 : @Geo.Bare.qLower40 = @Geo.qLower40 := by
  rfl
theorem Geo_Bare_qUpper40 : @Geo.Bare.qUpper40 = @Geo.qUpper40 := by
  rfl
theorem Geo_Bare_signalN : @Geo.Bare.signalN = @Geo.signalN := by
  rfl
theorem Geo_Bare_q40 : @Geo.Bare.q40 = @Geo.q40 := by
  rfl
theorem Debit_rightMark : @Debit.rightMark = @Geo.rightMark := by
  unfold Debit.rightMark Geo.rightMark
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40]; done) | rfl
theorem Debit_leftMark : @Debit.leftMark = @Geo.leftMark := by
  unfold Debit.leftMark Geo.leftMark
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark]; done) | rfl
theorem Debit_stagePrice : @Debit.stagePrice = @Geo.stagePrice := by
  unfold Debit.stagePrice Geo.stagePrice
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark]; done) | rfl
theorem Debit_rawR : @Debit.rawR = @Geo.Opening.FrontObs.rawR := by
  unfold Debit.rawR Geo.Opening.FrontObs.rawR
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice]; done) | rfl
theorem Debit_rawS : @Debit.rawS = @Geo.Opening.FrontObs.rawS := by
  unfold Debit.rawS Geo.Opening.FrontObs.rawS
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR]; done) | rfl
theorem Debit_rCode : @Debit.rCode = @Geo.Opening.FrontObs.rCode := by
  unfold Debit.rCode Geo.Opening.FrontObs.rCode
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS]; done) | rfl
theorem Debit_sCode : @Debit.sCode = @Geo.Opening.FrontObs.sCode := by
  unfold Debit.sCode Geo.Opening.FrontObs.sCode
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode]; done) | rfl
theorem Debit_dCode : @Debit.dCode = @Geo.Opening.FrontObs.dCode := by
  unfold Debit.dCode Geo.Opening.FrontObs.dCode
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode]; done) | rfl
theorem Debit_vCode : @Debit.vCode = @Geo.Opening.FrontObs.vCode := by
  unfold Debit.vCode Geo.Opening.FrontObs.vCode
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode]; done) | rfl
theorem Debit_capCost : @Debit.capCost = @Geo.Opening.FrontObs.capCost := by
  unfold Debit.capCost Geo.Opening.FrontObs.capCost
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode]; done) | rfl
theorem Debit_debitCost : @Debit.debitCost = @Geo.Opening.FrontObs.debitCost := by
  unfold Debit.debitCost Geo.Opening.FrontObs.debitCost
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost]; done) | rfl
theorem Debit_endsCost : @Debit.endsCost = @Geo.Opening.FrontObs.endsCost := by
  unfold Debit.endsCost Geo.Opening.FrontObs.endsCost
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost]; done) | rfl
theorem Debit_RangePrice_cut : @Debit.RangePrice.cut = @Geo.Opening.FrontObs.RangePrice.cut := by
  unfold Debit.RangePrice.cut Geo.Opening.FrontObs.RangePrice.cut
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost]; done) | rfl
theorem Debit_RangePrice_mark : @Debit.RangePrice.mark = @Geo.Opening.FrontObs.RangePrice.mark := by
  unfold Debit.RangePrice.mark Geo.Opening.FrontObs.RangePrice.mark
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut]; done) | rfl
theorem Debit_RangePrice_rawT : @Debit.RangePrice.rawT = @Geo.Opening.FrontObs.RangePrice.rawT := by
  unfold Debit.RangePrice.rawT Geo.Opening.FrontObs.RangePrice.rawT
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark]; done) | rfl
theorem Debit_RangePrice_mixed : @Debit.RangePrice.mixed = @Geo.Opening.FrontObs.RangePrice.mixed := by
  unfold Debit.RangePrice.mixed Geo.Opening.FrontObs.RangePrice.mixed
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT]; done) | rfl
theorem Debit_RangePrice_first : @Debit.RangePrice.first = @Geo.Opening.FrontObs.RangePrice.first := by
  unfold Debit.RangePrice.first Geo.Opening.FrontObs.RangePrice.first
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed]; done) | rfl
theorem Debit_RangePrice_second : @Debit.RangePrice.second = @Geo.Opening.FrontObs.RangePrice.second := by
  unfold Debit.RangePrice.second Geo.Opening.FrontObs.RangePrice.second
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first]; done) | rfl
theorem Debit_Weighted_span : @Debit.Weighted.span = @Geo.Opening.FrontObs.Weighted.span := by
  unfold Debit.Weighted.span Geo.Opening.FrontObs.Weighted.span
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second]; done) | rfl
theorem Debit_Weighted_weightSum : @Debit.Weighted.weightSum = @Geo.Opening.FrontObs.Weighted.weightSum := by
  unfold Debit.Weighted.weightSum Geo.Opening.FrontObs.Weighted.weightSum
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span]; done) | rfl
theorem Debit_Weighted_mixed : @Debit.Weighted.mixed = @Geo.Opening.FrontObs.Weighted.mixed := by
  unfold Debit.Weighted.mixed Geo.Opening.FrontObs.Weighted.mixed
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum]; done) | rfl
theorem Debit_Weighted_first : @Debit.Weighted.first = @Geo.Opening.FrontObs.Weighted.first := by
  unfold Debit.Weighted.first Geo.Opening.FrontObs.Weighted.first
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed]; done) | rfl
theorem Debit_Weighted_second : @Debit.Weighted.second = @Geo.Opening.FrontObs.Weighted.second := by
  unfold Debit.Weighted.second Geo.Opening.FrontObs.Weighted.second
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first]; done) | rfl
theorem Debit_Wide_cutN : @Debit.Wide.cutN = @Geo.Opening.FrontObs.Wide.cutN := by
  unfold Debit.Wide.cutN Geo.Opening.FrontObs.Wide.cutN
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second]; done) | rfl
theorem Debit_Wide_price : @Debit.Wide.price = @Geo.Opening.FrontObs.Wide.price := by
  unfold Debit.Wide.price Geo.Opening.FrontObs.Wide.price
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN]; done) | rfl
theorem Debit_Wide_endsCost : @Debit.Wide.endsCost = @Geo.Opening.FrontObs.Wide.endsCost := by
  unfold Debit.Wide.endsCost Geo.Opening.FrontObs.Wide.endsCost
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price]; done) | rfl
theorem Debit_Wide_packed : @Debit.Wide.packed = @Geo.Opening.FrontObs.Wide.packed := by
  rfl
theorem Debit_Wide_lookup : @Debit.Wide.lookup = @Geo.Opening.FrontObs.Wide.lookup := by
  unfold Debit.Wide.lookup Geo.Opening.FrontObs.Wide.lookup
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed]; done) | rfl
theorem Debit_Wide_total460 : @Debit.Wide.total460 = @Geo.Opening.FrontObs.Wide.total460 := by
  rfl
theorem Debit_Wide_term : @Debit.Wide.term = @Geo.Opening.FrontObs.Wide.term := by
  unfold Debit.Wide.term Geo.Opening.FrontObs.Wide.term
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460]; done) | rfl
theorem Debit_Wide_middle : @Debit.Wide.middle = @Geo.Opening.FrontObs.Wide.middle := by
  unfold Debit.Wide.middle Geo.Opening.FrontObs.Wide.middle
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term]; done) | rfl
theorem Debit_Wide_full : @Debit.Wide.full = @Geo.Opening.FrontObs.Wide.full := by
  unfold Debit.Wide.full Geo.Opening.FrontObs.Wide.full
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle]; done) | rfl
theorem Debit_Wide_settled : @Debit.Wide.settled = @Geo.Opening.FrontObs.Wide.settled := by
  unfold Debit.Wide.settled Geo.Opening.FrontObs.Wide.settled
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full]; done) | rfl
theorem Debit_wordDb : @Debit.wordDb = @Geo.Opening.FrontObs.wordDb := by
  rfl
theorem Debit_look : @Debit.look = @Geo.Opening.FrontObs.look := by
  unfold Debit.look Geo.Opening.FrontObs.look
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb]; done) | rfl
theorem Debit_Drop_price : @Debit.Drop.price = @Geo.Opening.FrontObs.Drop.price := by
  unfold Debit.Drop.price Geo.Opening.FrontObs.Drop.price
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look]; done) | rfl
theorem Debit_Drop_readFast : @Debit.Drop.readFast = @Geo.Opening.FrontObs.Drop.readFast := by
  unfold Debit.Drop.readFast Geo.Opening.FrontObs.Drop.readFast
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price]; done) | rfl
theorem Debit_Drop_term : @Debit.Drop.term = @Geo.Opening.FrontObs.Drop.term := by
  unfold Debit.Drop.term Geo.Opening.FrontObs.Drop.term
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast]; done) | rfl
theorem Debit_Drop_middle : @Debit.Drop.middle = @Geo.Opening.FrontObs.Drop.middle := by
  unfold Debit.Drop.middle Geo.Opening.FrontObs.Drop.middle
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term]; done) | rfl
theorem Debit_Drop_full : @Debit.Drop.full = @Geo.Opening.FrontObs.Drop.full := by
  unfold Debit.Drop.full Geo.Opening.FrontObs.Drop.full
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle]; done) | rfl
theorem Debit_Drop_settled : @Debit.Drop.settled = @Geo.Opening.FrontObs.Drop.settled := by
  unfold Debit.Drop.settled Geo.Opening.FrontObs.Drop.settled
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full]; done) | rfl
theorem Debit_Peak_part : @Debit.Peak.part = @Geo.Opening.FrontObs.Peak.part := by
  unfold Debit.Peak.part Geo.Opening.FrontObs.Peak.part
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled]; done) | rfl
theorem Debit_Peak_span : @Debit.Peak.span = @Geo.Opening.FrontObs.Peak.span := by
  unfold Debit.Peak.span Geo.Opening.FrontObs.Peak.span
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part]; done) | rfl
theorem Debit_Peak_weightSum : @Debit.Peak.weightSum = @Geo.Opening.FrontObs.Peak.weightSum := by
  unfold Debit.Peak.weightSum Geo.Opening.FrontObs.Peak.weightSum
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span]; done) | rfl
theorem Debit_Peak_mixed : @Debit.Peak.mixed = @Geo.Opening.FrontObs.Peak.mixed := by
  unfold Debit.Peak.mixed Geo.Opening.FrontObs.Peak.mixed
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum]; done) | rfl
theorem Debit_Peak_left : @Debit.Peak.left = @Geo.Opening.FrontObs.Peak.left := by
  unfold Debit.Peak.left Geo.Opening.FrontObs.Peak.left
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed]; done) | rfl
theorem Debit_Peak_center : @Debit.Peak.center = @Geo.Opening.FrontObs.Peak.center := by
  unfold Debit.Peak.center Geo.Opening.FrontObs.Peak.center
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left]; done) | rfl
theorem Debit_Peak_right : @Debit.Peak.right = @Geo.Opening.FrontObs.Peak.right := by
  unfold Debit.Peak.right Geo.Opening.FrontObs.Peak.right
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center]; done) | rfl
theorem Debit_Peak_cutN : @Debit.Peak.cutN = @Geo.Opening.FrontObs.Peak.cutN := by
  unfold Debit.Peak.cutN Geo.Opening.FrontObs.Peak.cutN
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right]; done) | rfl
theorem Debit_Peak_price : @Debit.Peak.price = @Geo.Opening.FrontObs.Peak.price := by
  unfold Debit.Peak.price Geo.Opening.FrontObs.Peak.price
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN]; done) | rfl
theorem Debit_Peak_endsCost : @Debit.Peak.endsCost = @Geo.Opening.FrontObs.Peak.endsCost := by
  unfold Debit.Peak.endsCost Geo.Opening.FrontObs.Peak.endsCost
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price]; done) | rfl
theorem Debit_Peak_fast : @Debit.Peak.fast = @Geo.Opening.FrontObs.Peak.fast := by
  unfold Debit.Peak.fast Geo.Opening.FrontObs.Peak.fast
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost]; done) | rfl
theorem Debit_Peak_total640 : @Debit.Peak.total640 = @Geo.Opening.FrontObs.Peak.total640 := by
  rfl
theorem Debit_Peak_shift : @Debit.Peak.shift = @Geo.Opening.FrontObs.Peak.shift := by
  unfold Debit.Peak.shift Geo.Opening.FrontObs.Peak.shift
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640]; done) | rfl
theorem Debit_Peak_half : @Debit.Peak.half = @Geo.Opening.FrontObs.Peak.half := by
  unfold Debit.Peak.half Geo.Opening.FrontObs.Peak.half
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift]; done) | rfl
theorem Debit_Peak_term : @Debit.Peak.term = @Geo.Opening.FrontObs.Peak.term := by
  unfold Debit.Peak.term Geo.Opening.FrontObs.Peak.term
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half]; done) | rfl
theorem Debit_Peak_middle : @Debit.Peak.middle = @Geo.Opening.FrontObs.Peak.middle := by
  unfold Debit.Peak.middle Geo.Opening.FrontObs.Peak.middle
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half, Debit_Peak_term]; done) | rfl
theorem Debit_Peak_full : @Debit.Peak.full = @Geo.Opening.FrontObs.Peak.full := by
  unfold Debit.Peak.full Geo.Opening.FrontObs.Peak.full
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half, Debit_Peak_term, Debit_Peak_middle]; done) | rfl
theorem Debit_Peak_settled : @Debit.Peak.settled = @Geo.Opening.FrontObs.Peak.settled := by
  unfold Debit.Peak.settled Geo.Opening.FrontObs.Peak.settled
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half, Debit_Peak_term, Debit_Peak_middle, Debit_Peak_full]; done) | rfl
theorem Debit_swiftTerm : @Debit.swiftTerm = @Geo.Opening.FrontObs.swiftTerm := by
  unfold Debit.swiftTerm Geo.Opening.FrontObs.swiftTerm
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half, Debit_Peak_term, Debit_Peak_middle, Debit_Peak_full, Debit_Peak_settled]; done) | rfl
theorem Debit_packedCost : @Debit.packedCost = @Geo.Opening.FrontObs.packedCost := by
  unfold Debit.packedCost Geo.Opening.FrontObs.packedCost
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half, Debit_Peak_term, Debit_Peak_middle, Debit_Peak_full, Debit_Peak_settled, Debit_swiftTerm]; done) | rfl
theorem Debit_swiftMidCost : @Debit.swiftMidCost = @Geo.Opening.FrontObs.swiftMidCost := by
  unfold Debit.swiftMidCost Geo.Opening.FrontObs.swiftMidCost
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half, Debit_Peak_term, Debit_Peak_middle, Debit_Peak_full, Debit_Peak_settled, Debit_swiftTerm, Debit_packedCost]; done) | rfl
theorem Debit_shortFull : @Debit.shortFull = @Geo.Opening.FrontObs.shortFull := by
  unfold Debit.shortFull Geo.Opening.FrontObs.shortFull
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half, Debit_Peak_term, Debit_Peak_middle, Debit_Peak_full, Debit_Peak_settled, Debit_swiftTerm, Debit_packedCost, Debit_swiftMidCost]; done) | rfl
theorem Debit_settled : @Debit.settled = @Geo.Opening.FrontObs.settled := by
  unfold Debit.settled Geo.Opening.FrontObs.settled
  first | (simp only [Geo_Bare_tableBase, Geo_Bare_priceEffort, Geo_Bare_feeR, Geo_Bare_feeL, Geo_Bare_r40, Geo_Bare_a40, Geo_Bare_qLower40, Geo_Bare_qUpper40, Geo_Bare_signalN, Geo_Bare_q40, Debit_rightMark, Debit_leftMark, Debit_stagePrice, Debit_rawR, Debit_rawS, Debit_rCode, Debit_sCode, Debit_dCode, Debit_vCode, Debit_capCost, Debit_debitCost, Debit_endsCost, Debit_RangePrice_cut, Debit_RangePrice_mark, Debit_RangePrice_rawT, Debit_RangePrice_mixed, Debit_RangePrice_first, Debit_RangePrice_second, Debit_Weighted_span, Debit_Weighted_weightSum, Debit_Weighted_mixed, Debit_Weighted_first, Debit_Weighted_second, Debit_Wide_cutN, Debit_Wide_price, Debit_Wide_endsCost, Debit_Wide_packed, Debit_Wide_lookup, Debit_Wide_total460, Debit_Wide_term, Debit_Wide_middle, Debit_Wide_full, Debit_Wide_settled, Debit_wordDb, Debit_look, Debit_Drop_price, Debit_Drop_readFast, Debit_Drop_term, Debit_Drop_middle, Debit_Drop_full, Debit_Drop_settled, Debit_Peak_part, Debit_Peak_span, Debit_Peak_weightSum, Debit_Peak_mixed, Debit_Peak_left, Debit_Peak_center, Debit_Peak_right, Debit_Peak_cutN, Debit_Peak_price, Debit_Peak_endsCost, Debit_Peak_fast, Debit_Peak_total640, Debit_Peak_shift, Debit_Peak_half, Debit_Peak_term, Debit_Peak_middle, Debit_Peak_full, Debit_Peak_settled, Debit_swiftTerm, Debit_packedCost, Debit_swiftMidCost, Debit_shortFull]; done) | rfl
end Identical
end Wits.Gaussian.V14.P1B94
end
end

/- Source module: P94LinkMapped -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

open Identical
theorem read_using_map {i j u : ℕ} {p : Parameters} (hp : p.σ = 5) (hi : i < 74) (hu : j < 167)
    (h : Debit.Amount i j u) : Geo.Opening.testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  have h73 : i ≤ 73 := by omega
  have h166 : j ≤ 166 := by omega
  simp only [Debit.Amount, Debit.Point, Debit_RangePrice_mark, Debit_Wide_settled,
    Debit_Peak_settled, Debit_Drop_settled, Debit_Weighted_first, Debit_Weighted_second,
    Debit_RangePrice_first, Debit_RangePrice_second, Debit_dCode, Debit_rCode, Debit_sCode,
    Debit_vCode, Debit_settled] at h
  split at h
  · rcases h with ⟨hm,hx⟩ | ⟨hm,hx⟩
    · exact FrontObs.Wide.lower_columns_weighted (i:=i) (j:=j) (u:=u) hp h73 hm h166 hx
    · exact FrontObs.Peak.upper_debit_weighted (i:=i) (j:=j) (u:=u) hp h73 h166 hm hx
  split at h
  · exact FrontObs.Drop.upper_debit_weighted (i:=i) (j:=j) (u:=u) hp h73 h166 h
  split at h
  · exact FrontObs.RangePrice.upper_debit_range (i:=i) (j:=j) (u:=u) hp h73 h166 h
  exact FrontObs.upper_debit (i:=i) (j:=j) hp h73 (by omega) h166
    (FrontObs.rCode i j) (FrontObs.sCode i j) (FrontObs.dCode j) (FrontObs.vCode i j)
    u rfl rfl rfl rfl h

end Wits.Gaussian.V14.P1B94
end
end

/- Source module: P94LinkRead -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem read_amount {i j u : ℕ} {p : Parameters} (hp : p.σ = 5) (hi : i < 74) (hu : j < 167)
    (h : Debit.Amount i j u) : Geo.Opening.testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 :=
  read_using_map hp hi hu h

theorem close_voucher {j : ℕ} (hu : j < 167) (h : Isolated.Voucher j) : ClosedColumn j := by
  obtain ⟨A,f,ha,hf⟩ := book_ready h
  refine ⟨restore A,f,ha,?_⟩
  intro p hp i hi hl
  exact read_amount hp hi hu (hf i hi hl)
end Wits.Gaussian.V14.P1B94
end
end

/- Source module: P94LinkEntire -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters}

theorem linked_columns (j : ℕ) (hl : 86 ≤ j) (hu : j < 167) : ClosedColumn j :=
  close_voucher hu (Isolated.all_vouchers j hl hu)

theorem linked_payment (hp : p.σ=5) : PaidRange p 86 167 :=
  by_columns hp linked_columns

theorem linked_entire (hp : p.σ=5) : Opening.Entire p :=
  (entire_iff_paid p).mpr (linked_payment hp)
end Wits.Gaussian.V14.P1B94
end
end
