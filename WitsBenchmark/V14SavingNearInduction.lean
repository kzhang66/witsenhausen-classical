/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracWayHeight

public import WitsBenchmark.PracRoad000_M

public import WitsBenchmark.PracWayTransport

public import WitsBenchmark.PracBoundCover
public import WitsBenchmark.PracInStop


public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracFarGrid_M


public import Mathlib.Tactic.Linarith

public import WitsBenchmark.V14SavingCone_M
public import WitsBenchmark.V14CP61Drop

public import WitsBenchmark.V14SavingNearLimits

/- Source module: PracWayPoint -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem sharp_exp_abs (x : ℝ) : x*exp (-(x^2)/2) ≤ 0.607 := by
  rcases le_or_gt x 0 with hx|hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le).trans (by norm_num)
  have he := Real.add_one_le_exp (x^2/2-1/2)
  have h1 : x ≤ exp (x^2/2-1/2) := by linarith only [he,sq_nonneg (x-1)]
  apply le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  rw [← Real.exp_add,show x^2/2-1/2+ -(x^2)/2 = -(1/2) by ring, Real.exp_neg,
    inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have h2 : exp 1 = exp ((1:ℝ)/2)^2 := by
    rw [sq,← Real.exp_add];norm_num
  nlinarith only [h2,Real.exp_one_gt_d9,Real.exp_pos (1/2)]

theorem right_unbounded (hy : 0 ≤ y) (hc : 0 ≤ c) (d : ℝ) :
    heightScore c y d ≤ (y+0.607)*exp (y^2/2) := by
  have he : likelihood d y = exp (-(d-y)^2/2)*exp (y^2/2) := by
    rw [likelihood,← Real.exp_add]
    ring_nf
  rw [heightScore,he,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h1 := sharp_exp_abs (d-y)
  have h2 := Real.exp_le_one_iff.mpr (show -(d-y)^2/2 ≤ 0 by nlinarith [sq_nonneg (d-y)])
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hy,mul_nonneg hc (Real.exp_pos (-(d-y)^2/2)).le]

theorem right_inside (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : d ≤ b) (hb : 0 ≤ b) :
    heightScore c y d ≤ b*exp (b*y) := by
  unfold heightScore likelihood
  apply le_trans (mul_le_mul_of_nonneg_right (show d-c ≤ b by linarith) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [sq_nonneg d,mul_le_mul_of_nonneg_right hd hy])) hb

theorem left_inside (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : d ∈ Icc (-0.46:ℝ) 0) :
    heightScore c y d ≤ -(c*exp (-0.46*y-0.46^2/2)) := by
  rw [heightScore,← neg_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (show d-c ≤ -c by linarith only [hd.2])
    (show 0 ≤ likelihood d y from (Real.exp_pos _).le))
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hd.1 hy,
    mul_nonneg (sub_nonneg.mpr hd.1) (show 0 ≤ 0.46-d by linarith only [hd.2])]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracWayEnvelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def shortRight (x : ℝ) := 0.2 * min 4.55 (x-25)
def meanPart (y x : ℝ) := shortRight x*exp (shortRight x*y)
def lastPart (y : ℝ) := (y+0.607)*exp (y^2/2)
def beforePart (y : ℝ) := exp (-0.46*y-0.46^2/2)
def signEnvelope (c y x : ℝ) :=
  (Ioi 25).indicator (meanPart y) x +
  (Ici 29.55).indicator (fun _ => lastPart y) x -
  (Ioc 22.5 25).indicator (fun _ => c*beforePart y) x

theorem mean_part_pos (y : ℝ) (hx : 25 < x) : 0 ≤ meanPart y x := by
  have : 0 ≤ shortRight x := by
    apply mul_nonneg (by norm_num) (le_min (by norm_num) (by linarith))
  exact mul_nonneg this (Real.exp_pos _).le

theorem sign_envelope (hy : 0 ≤ y) (hc : 0 ≤ c) :
    (∀ x ≤ 25, signEnvelope c y x ≤ 0) ∧ (∀ x > 25, 0 ≤ signEnvelope c y x) := by
  constructor
  · intro x hx
    rw [signEnvelope,indicator_of_notMem (show x ∉ Ioi 25 from not_lt.mpr hx),
      indicator_of_notMem (show x ∉ Ici 29.55 from not_le.mpr (show x < (29.55:ℝ) by linarith only [hx])),zero_add]
    exact sub_nonpos.mpr (indicator_nonneg (fun _ _ => mul_nonneg hc (Real.exp_pos _).le) _)
  intro x hx
  rw [signEnvelope,indicator_of_mem (show x ∈ Ioi 25 from hx),
    indicator_of_notMem (show x ∉ Ioc 22.5 25 from fun h => not_lt.mpr h.2 hx),sub_zero]
  exact add_nonneg (mean_part_pos _ hx) (indicator_nonneg (fun _ _ =>
    mul_nonneg (by linarith only [hy]) (Real.exp_pos _).le) _)

structure FarSignals (T : ℝ → ℝ) (a : ℝ) : Prop where
  before : ∀ s, s ≤ 0 → T (a+s) ≤ a
  inside : ∀ s ∈ Ioc (-2.5:ℝ) 0, -0.46 ≤ T (a+s)-a
  after : ∀ s ∈ Ioo (0:ℝ) 4.55, T (a+s)-a ≤ 0.2*s

theorem score_envelope (ht : FarSignals T a) (hy : 0 ≤ y) (hc : 0 ≤ c) (x : ℝ) :
    heightScore c y (T (a-25+x)-a) ≤ signEnvelope c y x := by
  rw [show a-25+x=a+(x-25) by ring,signEnvelope]
  rcases le_or_gt x 25 with hx|hx
  · have hu := sub_nonpos.mpr (ht.before (x-25) (by linarith))
    rw [indicator_of_notMem (show x ∉ Ioi 25 from not_lt.mpr hx),
      indicator_of_notMem (show x ∉ Ici 29.55 from not_le.mpr (show x < (29.55:ℝ) by linarith only [hx])),zero_add,zero_sub]
    by_cases h : x ∈ Ioc (22.5:ℝ) 25
    · rw [indicator_of_mem h]
      exact left_inside hy hc ⟨ht.inside _ ⟨by linarith only [h.1],by linarith⟩,hu⟩
    rw [indicator_of_notMem h,neg_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu,hc]) (Real.exp_pos _).le
  rw [indicator_of_mem (show x ∈ Ioi 25 from hx),
    indicator_of_notMem (show x ∉ Ioc 22.5 25 from fun h => not_lt.mpr h.2 hx),sub_zero]
  rcases le_or_gt 29.55 x with hu|hu
  · rw [indicator_of_mem (show x ∈ Ici 29.55 from hu)]
    exact (right_unbounded hy hc _).trans (le_add_of_nonneg_left (mean_part_pos _ hx))
  rw [indicator_of_notMem (show x ∉ Ici 29.55 from not_le.mpr hu),add_zero,meanPart,shortRight,
    min_eq_right (by linarith)]
  exact right_inside hy hc (ht.after _ ⟨by linarith,by linarith⟩)
    (by linarith only [hx])

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracWayAverage -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def rightQ (p : Parameters) (x : ℝ) := p.source.real (Ioi x)
def outMean (p : Parameters) (y : ℝ) :=
  ∫ x, meanPart y x ∂ProbabilityTheory.cond p.source (Ioi 25)
def upperFar (p : Parameters) (y : ℝ) :=
  (outMean p y+lastPart y*rightQ p 29.55/rightQ p 25) /
    ((rightQ p 22.5/rightQ p 25-1)*beforePart y)

theorem rightQ_pos (p : Parameters) (x : ℝ) : 0 < rightQ p x := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at h'

theorem spanQ (p : Parameters) :
    p.source.real (Ioc 22.5 25) = rightQ p 22.5 - rightQ p 25 := by
  rw [← Ioi_diff_Ioi, measureReal_diff (Ioi_subset_Ioi (by norm_num)) measurableSet_Ioi]
  rfl

theorem rightQ_drop (p : Parameters) : 0 < rightQ p 22.5 - rightQ p 25 := by
  rw [← spanQ]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  norm_num at h'

theorem mean_integral (p : Parameters) (y : ℝ) :
    (∫ x, (Ioi 25).indicator (meanPart y) x ∂p.source) = rightQ p 25*outMean p y := by
  have h := (rightQ_pos p 25).ne'
  unfold rightQ Measure.real at h
  rw [integral_indicator measurableSet_Ioi,outMean,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,rightQ,Measure.real,
    ← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem far_pos (p : Parameters) (hy : 0 ≤ y) : 0 ≤ upperFar p y := by
  have hp := rightQ_pos p 25
  have h1 : 0 < rightQ p 22.5/rightQ p 25-1 := by
    rw [sub_pos,lt_div_iff₀ hp,one_mul]
    exact sub_pos.mp (rightQ_drop p)
  have h2 : 0 ≤ outMean p y := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_cond_mem measurableSet_Ioi] with x hx
    exact mean_part_pos _ hx
  have h3 := rightQ_pos p 29.55
  unfold upperFar lastPart beforePart
  positivity

theorem env_int (p : Parameters) (hy : 0 ≤ y) (c : ℝ) :
    Integrable (signEnvelope c y) p.source ∧
    (∫ x, signEnvelope c y x ∂p.source) =
      rightQ p 25*outMean p y + rightQ p 29.55*lastPart y -
        (rightQ p 22.5-rightQ p 25)*(c*beforePart y) := by
  have hi : Integrable ((Ioi 25).indicator (meanPart y)) p.source := by
    have hc : Continuous (meanPart y) := by unfold meanPart shortRight;fun_prop
    apply (integrable_const (0.91*exp (0.91*y))).mono'
      (hc.measurable.indicator measurableSet_Ioi).aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ Ioi (25:ℝ)
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (mean_part_pos _ hx)]
      have hu : shortRight x ≤ 0.91 := by
        unfold shortRight;linarith only [min_le_left (4.55:ℝ) (x-25)]
      exact mul_le_mul hu (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu hy))
        (Real.exp_pos _).le (by norm_num)
    rw [indicator_of_notMem hx,norm_zero]
    positivity
  have hj : Integrable ((Ici 29.55).indicator (fun _ => lastPart y)) p.source :=
    (integrable_const _).indicator measurableSet_Ici
  have hk : Integrable ((Ioc 22.5 25).indicator (fun _ => c*beforePart y)) p.source :=
    (integrable_const _).indicator measurableSet_Ioc
  refine ⟨(hi.add hj).sub hk,?_⟩
  unfold signEnvelope
  rw [integral_sub (f:=fun x => (Ioi 25).indicator (meanPart y) x +
      (Ici 29.55).indicator (fun _ => lastPart y) x) (hi.add hj) hk,
    integral_add hi hj,mean_integral,integral_indicator measurableSet_Ici,
    integral_indicator measurableSet_Ioc,setIntegral_const,setIntegral_const,smul_eq_mul,
    smul_eq_mul,spanQ,measureReal_congr Ioi_ae_eq_Ici.symm]
  rfl

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracPanel000_M -/
@[expose] public section

/-! ### PracPanel000 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum0 : Data := ⟨0,300000,1700000,0,0,989220,[-11915861751457316472381739838545592320, 44696959635889445525039522909324836864, 2180736125787852398371475799955996672, -2692767096459988603416394163516604416],1022755036,1046027862⟩
theorem checked0 : certified datum0 0 = true := PV.cert 2536 11 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel001 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum1 : Data := ⟨300000,500000,1870000,210000,0,1004729,[-35612530272140384023000466549312061440, 74707925783256047467805185971161399296, 24524756887872879882021577299939295232, -14206029350195245615907320631947952128, -5263904639956435207278616581624561664, 1294082139023367704094865079792566272, 471072587817540075796139522985558016, -52398572432281200732059404307791872, -18052830238023179659389140876656640, 747558814594624654176540803727360, 241238808883129936623170612101120],1173510873,1133148455⟩
theorem checked1 : certified datum1 0 = true := PV.cert 3136 25 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel002 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum2 : Data := ⟨500000,575000,2211250,490000,0,1253731,[-36030629872559550634059192908956827648, 70486998077931205300416605989873123328, 19009577254353021121234562376846540800, -10824067186311181404874872088720048128, -3219402249815413515756217736731033600, 690131807354653286453422271838027776, 197916996472264234356540580917411840, -14386734868428248666604273498324992, -3877630096772046860072535399071744],1334966572,1179761738⟩
theorem checked2 : certified datum2 0 = true := PV.cert 2960 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel003 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum3 : Data := ⟨575000,612500,2408125,625000,0,1376453,[-36750929577972175558415006272311001088, 71401178908277559590308427041154793472, 18269275339781843322513562722396798976, -10928891326461039336690770827014045696, -3113020182077252671697106485626535936, 697709554536400428483197031629717504, 191836534276827100844414965439791104, -14547246468828661262619592353644544, -3765239379025805517740194345779200],1422675230,1206324492⟩
theorem checked3 : certified datum3 0 = true := PV.cert 2968 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel004 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum4 : Data := ⟨612500,650000,2630000,749375,0,1496406,[-36599351336324192057067758592672661504, 71527109044462809918793194721450655744, 17246622632351718919393525226174152704, -10917715009102871852437902879971344384, -2964397782109012979014964803958472704, 698927167391253004410396522007494656, 183704452347304792005593494447980544, -14603944739953733070692137801089024, -3622598481511704396029748949549056],1489553729,1235221124⟩
theorem checked4 : certified datum4 0 = true := PV.cert 2968 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel005 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum5 : Data := ⟨650000,700000,2910000,902500,0,1613906,[-35585014128655837092641183721301475328, 89852200566634963409362882411544707072, 23942659495795742136606347769646415872, -24461009999773764246627238286685372416, -8072356055011611157706621158862880768, 3988825419724584625017773146637336576, 1325398262936070032627422380129517568, -371883149542816486780019060651327488, -118130933399415683923887754508763136, 19785484289307859040662610266554368, 5914501827796427701363847016218624, -585862388633408034922552140759040, -164300292504869974257590920544256, 8878977987158463567452042166272, 2339923809418892837650968870912, -53128447315546871815399800832, -13202539626113764802225504256],1577158804,1277621315⟩
theorem checked5 : certified datum5 0 = true := PV.cert 3640 37 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel006 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum6 : Data := ⟨700000,725000,3237500,1071250,0,1800366,[-35946847024258498664154021491478888448, 78856924375665648568193369164425986048, 17021385985754471215875673775245623296, -14897127835747377770212398229169897472, -3778580368187557326708092378917371904, 1377268062874499691241695012720738304, 342326910638884024486854412059279360, -56044422386965227763574181621399552, -13215757390956915725422150790676480, 797976720968595111553621880209408, 177423032244886637272905468084224],1661392745,1300582839⟩
theorem checked6 : certified datum6 0 = true := PV.cert 3136 25 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel007 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum7 : Data := ⟨725000,750000,3572500,1233750,0,1966709,[-35453948424410807357132842907578925056, 78561676525972191045916185966980104192, 15652782078743910076042014643456049152, -14789275527205930773383113507459825664, -3515888375668660848373216713430269952, 1369164138974595394597528637750116352, 321115513050928360052387169911701504, -55758169936995820059515130895925248, -12475486892633494740153111450484736, 793796860125051830239363818586112, 168309112071006354643854299234304],1722723131,1324784761⟩
theorem checked7 : certified datum7 0 = true := PV.cert 3136 25 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel008 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum8 : Data := ⟨750000,775000,3907500,1396250,0,2109376,[-35249213647997351179094728295890026496, 78834356320906818819835638369082146816, 14583363371685193433005741693814702080, -14838700867934445692761062197996552192, -3322706095572581326369009091362160640, 1376944270615659245547922989214859264, 306302420763632685816128261861670912, -56127075935428531649793122046574592, -11980223285126799187662581553692672, 798757688695226236542646407397376, 162405737256736688926412668665856],1788551824,1350280707⟩
theorem checked8 : certified datum8 0 = true := PV.cert 3136 25 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel009 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum9 : Data := ⟨775000,800000,4242500,1558750,0,2225052,[-35242613058036364138841062661232263168, 79556431366320975621363696943161671680, 13728595963830157118393633511519027200, -15013204114969798338979186909110075392, -3179775308665715999409912661856485376, 1397284681370468027086692546955444224, 296135296239335702612567680572456960, -57005215117003081690142866206097408, -11662395421734105151377500163538944, 810618719809467548496165980864512, 158802019313970018147805738041344],1859218534,1377127767⟩
theorem checked9 : certified datum9 0 = true := PV.cert 3136 25 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel010 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum10 : Data := ⟨800000,850000,4807500,1817500,0,2283500,[-35355411234438165172319319491650519040, 81245410705163316994246564779583864832, 12652594941230661262992053173529608192, -15502198613298275440440181215392169984, -3029736799247276983032920115989446656, 1455662719918119934425296364843827200, 288137979406871040092341730694660096, -59624272493188264273361458520129536, -11504345398969362421132592897064960, 848103465759996859355520271646720, 157983028563912503058787832168448],1975111810,1435122199⟩
theorem checked10 : certified datum10 0 = true := PV.cert 3136 25 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel011 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum11 : Data := ⟨850000,900000,5602500,2172500,0,2285222,[-36279461064593697262708505228412452864, 83839563911416922097584454501660622848, 11746289436618000425281435493361254400, -16136707742635141853108410962115821568, -2916306139487961216107430645348696064, 1518266450644685580105301296886579200, 282180944353104967146438476601229312, -61847208844954579075303308282298368, -11334438712160581014091820951404544, 869951689550628677490691037724672, 155301664397977292139933705699328],2150337946,1499302503⟩
theorem checked11 : certified datum11 0 = true := PV.cert 3136 25 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel012 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum12 : Data := ⟨150000,174375,537109,965125,1000000,244997,[332777251379452769550864671483887616, 74877194939232341263896944984717262848, 5078728756334168965009788439797694464, -18024043601570007879207700208698785792, -877014359436685762150717317351211008, 2339983027046777051528179735590862848, 46782426821537731013247079884521472, -153336907938625077112283202249031680, 717373386170520397809414853099520, 4702700551821291712263298995978240, -112453201042661430048496860266496, -52905275011673340422042521960448, 2046254432738522652456416968704],1026653811,1015319480⟩
theorem checked12 : certified datum12 1 = true := PV.cert 4024 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel013 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum13 : Data := ⟨174375,198750,616328,955375,1000000,289428,[790341681722144649183558135925702656, 71180327945308416047379179850459774976, 4615549744060098095686953151502483456, -14713429588232172823443513274873675776, -548641998044619926537676015890595840, 1485520048269112663019439599269183488, 6761278223631901599684931943923712, -66241843373504578558745334926802944, 1444250479269228996709112413683712, 1029568987432293616070212043407360, -42857895689288827251926383984640],1035418371,1019947120⟩
theorem checked13 : certified datum13 1 = true := PV.cert 3856 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel014 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum14 : Data := ⟨198750,223125,695000,944531,1000000,334061,[1846514161614366427480898644618510336, 66014466219654989237304619699466665984, 3517255044838164187145706136127143936, -11016747427994440685706814554254606336, -189285976158043611888134855143194624, 769653181475100501593438953173680128, -13974086729988702634129917621567488, -17529408885006208289352003404955648, 784064460330511479746303344246784],1045499363,1025204787⟩
theorem checked14 : certified datum14 1 = true := PV.cert 3688 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel015 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum15 : Data := ⟨223125,247500,773000,932344,1000000,378473,[1137635917953662462822808377293275136, 65090387570894623501148146792606466048, 5202927633981463342689276672763494400, -10563745932307233885652688586724605952, -578154051707013739829392901635309568, 716457807237699204504858828935790592, 17567207394529230768620472954257408, -15834237424627419969065176700813312],1056933694,1031101993⟩
theorem checked15 : certified datum15 1 = true := PV.cert 3600 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracPanel016_M -/
@[expose] public section

/-! ### PracPanel016 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum16 : Data := ⟨247500,271875,851000,920156,1000000,425180,[1003476589413388618831436592430710784, 64726031644489054575417196373426044928, 5845834701556766307529178619874115584, -10433057747323342166684674603769397248, -647369730992262433100018408138735616, 706030080055192128494064071381876736, 19617550709317445128914876936224768, -15598362328968764901193028143677440],1069763503,1037649448⟩
theorem checked16 : certified datum16 1 = true := PV.cert 3600 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel017 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum17 : Data := ⟨271875,296250,929000,907969,1000000,473712,[769020479608360743357377187701325824, 64316854879923826618549795602554683392, 6532396385558294445214586631454982144, -10291381675918574570314069989564350464, -721163796123156502343329393246470144, 695177916499422654832559697231347712, 21805819934834494810871627067162624, -15365768602889015621124285750312960],1084036426,1044859089⟩
theorem checked17 : certified datum17 1 = true := PV.cert 3600 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel018 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum18 : Data := ⟨296250,320625,1004469,893250,1000000,518866,[737259037876693894041374899941933056, 63994807562039046325740410313669345280, 7118921588749386422840326565885116416, -10167111525304980954618632775277740032, -782958910911214423491266700965314560, 685352099226561111306451816596635648, 23599125394401045326738576333864960, -15145778696897256156908678117588992],1099805882,1052744114⟩
theorem checked18 : certified datum18 1 = true := PV.cert 3600 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel019 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum19 : Data := ⟨320625,345000,1075156,873750,1000000,557253,[1103903452480461899595419992174100480, 63819949095510832951918826938737623040, 7512522822509732787262245391445262336, -10070296632436460764793393311817662464, -821601631489490398220762053508857856, 676559246067482224307421933060751360, 24622378324059515117684260503289856, -14914092006330551975440433989812224],1117131413,1061319029⟩
theorem checked19 : certified datum19 1 = true := PV.cert 3600 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel020 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum20 : Data := ⟨345000,393750,1181188,844500,1000000,595448,[-5140201884994144286903232641368064, 69207547754741758752250813170950602752, 10380687242140249019807638105442222080, -14000675067523886509627430865670766592, -1386774239816670425930203549558374400, 1451179664288914630994010899786760192, 44489473505203772407279843777970176, -67631095877212763114470169919881216, 1536229892454618303013776340811776, 1105771325468494755041634039103488, -66318889220954097822682390200320],1146183689,1080603339⟩
theorem checked20 : certified datum20 1 = true := PV.cert 3856 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel021 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum21 : Data := ⟨393750,442500,1318937,803687,1000000,682176,[-61688149796933214175365971706904576, 68576500161673381468557664388426760192, 11834016251181522995450258404595990528, -13770710280964673864497326131404341248, -1598641649081731216990988566181969920, 1442515032563742692417238357927526400, 54217261072878065908705845508571136, -68340756179134641921385030223921152, 1557960646395046615591992728485888, 1137182506479614026108442867924992, -72609108438528348305380935204864],1191041956,1102855942⟩
theorem checked21 : certified datum21 1 = true := PV.cert 3856 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel022 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum22 : Data := ⟨442500,491250,1450563,759812,1000000,769232,[-195146943120534657840530719634358272, 67868994229454911339149589014594453504, 13357780644652940345264375832690819072, -13510426733069954480557628090973421568, -1828905768232677604469167406203273216, 1432246327110251442659058121736978432, 65910396189965897248344226263990272, -69106116753862123695287356604022784, 1500688474042314641561682838552576, 1171983039333422955291858790514688, -77974234241914620462007981178880],1243552580,1128244949⟩
theorem checked22 : certified datum22 1 = true := PV.cert 3856 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel023 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum23 : Data := ⟨491250,540000,1579063,712812,1000000,859612,[-2266729616140096425362973480414347264, 68563206683680805267104321642801659904, 18891865602375431768987315431328972800, -15072803397131916977721989678992719872, -3605704465583910907566912952040685568, 2034626813087512299039703344464527360, 268489630457438867709528054414966784, -146425784903219002384055020369739776, -5871918552625902696097439341871104, 5020249402986564626644886588751872, -115647198281405968763903497207808, -63200016088219781494614958014464, 4034054018442892376863724797952],1304564335,1156964774⟩
theorem checked23 : certified datum23 1 = true := PV.cert 4024 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel024 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum24 : Data := ⟨540000,570000,1677500,669500,1000000,948566,[2610202543063140563128585943150231552, 60378016282156195734349614047930875904, 11740165284341240609940375401469575168, -8702977060406769493270638838375514112, -1210750881158523743225913940107067392, 566940621389176680690706259126517760, 34189198453010494020577058220933120, -12295848382399914238929854833623040],1360735009,1176389499⟩
theorem checked24 : certified datum24 2 = true := PV.cert 3584 21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel025 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum25 : Data := ⟨570000,600000,1752500,636500,1000000,1006620,[7369001890459106687689610811578253312, 54168897338275658644384877517727596544, 7350729370363962983740899806402314240, -5598359252328879414777339849461465088, -382487825948616956421367145064038400, 186798923485825164330894710095740928],1408077082,1197217365⟩
theorem checked25 : certified datum25 2 = true := PV.cert 3416 17 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel026 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum26 : Data := ⟨600000,675000,1865000,578750,1000000,1056793,[7842269983548143002893580850595627008, 53909850533615990181995679798716792832, 8040545382243528695940130773594537984, -5479783673150401260479889264261201920, -412264445080201687633162268028436480, 182081359331754348020554390592028672],1501412381,1255849833⟩
theorem checked26 : certified datum26 3 = true := PV.cert 3432 17 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel027 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum27 : Data := ⟨675000,750000,2012500,493750,1000000,1186652,[9418979201501513016565916081158356992, 53345639822043287892835394870631727104, 8626211518246684548428550195923386368, -5230749758594875605007342254004633600, -422911563616404856889744813360939008, 169380721205331867587728087541874688],1661392745,1324784761⟩
theorem checked27 : certified datum27 3 = true := PV.cert 3432 17 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel028 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum28 : Data := ⟨750000,825000,2147500,396250,1000000,1322747,[10095233589934402722950708074383409152, 59385482303079428756377567292330868736, 9424486910016183565570227471298592768, -7627126475587883066301813827951394816, -131614694320045120078474239593676800, 346767519647856849747391016643592192, -31074257027456868468330683592343552],1859218534,1405386708⟩
theorem checked28 : certified datum28 3 = true := PV.cert 3520 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel029 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum29 : Data := ⟨825000,900000,2257500,305000,1000000,1447368,[2565328643448191993586578845448798208, 60146258952770773336422844639450497024, 20083534322919030931144402907424620544, -9847649378448606467293135942134530048, -1954225069022074477029605459256934400, 896054267627917129790942216703705088, 17990251222749439633521733644845056, -27372341092157807474483625398894592, 2095840511006044706977509736972288],2104138801,1499302503⟩
theorem checked29 : certified datum29 3 = true := PV.cert 3688 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel030 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum30 : Data := ⟨900000,945000,2334750,230750,1000000,1569044,[11365729323988495549218523727945269248, 60337848286194082037481646198035054592, 12241219566637248779408298285719355392, -8076397689190969957852324270180401152, -286263446382948795168825425935728640, 398741150511270626199727817564880896, -35810435920964779783370363704967168],2342002356,1562852227⟩
theorem checked30 : certified datum30 4 = true := PV.cert 3520 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel031 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum31 : Data := ⟨945000,990000,2384250,172250,1000000,1642019,[19995133488637068062150861556111376384, 53226650745023863479149000649747726336, 8257852674068386934904145527097524224, -4548733297570010674090789027513892864, -219442700447955822691294330941865984, 104518228477268588832602042019086336],2549905451,1632397843⟩
theorem checked31 : certified datum31 4 = true := PV.cert 3440 17 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracPanel032_M -/
@[expose] public section

/-! ### PracPanel032 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum32 : Data := ⟨990000,1080000,2448000,91500,1000000,1713723,[10502925601580880959886223757988069376, 61124616983396445351848798734199554048, 15901643350043179258221326084268359680, -8688262125432819788045351689494986752, -525381261046063822327141560175558656, 471934332341378365259273774441693184, -41314556481670066825043986048090112],2918953178,1791762918⟩
theorem checked32 : certified datum32 4 = true := PV.cert 3520 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel033 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum33 : Data := ⟨1080000,1170000,2530000,15000,1000000,1838332,[9609710417082212249044431311472689152, 61964847136686132189878021281862909952, 19004310108427108793050806188815417344, -9155182788580875488225150529041334272, -750422869099391667398034881047953408, 532916691600985008238057189346902016, -45363572765801786532284777048834048],3545308212,1982681080⟩
theorem checked33 : certified datum33 4 = true := PV.cert 3528 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel034 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum34 : Data := ⟨1170000,1260000,2635000,0,1000000,1935541,[-3885993839513917926729948391574339584, 54794958030786001519651181667433840640, 35924840035203330760252642387495485440, -8709490844075637267081554393451986944, -4292691971392139928364690947669229568, 1102831480983350498231226075713634304, 102647805998266248674057190782271488, -44213775267133929024814226736152576, 2962763189939885892766981397938176],4376394367,2211785297⟩
theorem checked34 : certified datum34 4 = true := PV.cert 3696 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel035 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum35 : Data := ⟨1260000,1320000,2300000,0,800000,1738587,[-6575251516326704715464411952692854784, 49826791123021076679239560354383003648, 38557933054829014284356168819851395072, -7524434013032963969450527992773083136, -4779035229895518716603252763489468416, 1078929407833120434401771933558374400, 125937166463953539539132993694072832, -46556607406175691254709537501872128, 3008080049414118908590498143797248],5280919821,2389776921⟩
theorem checked35 : certified datum35 4 = true := PV.cert 3696 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel036 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum36 : Data := ⟨1320000,1380000,2300000,0,800000,1718892,[-15217291404673154509644059006904303616, 27274196458727174626336747061531115520, 53753537092062164249399547084912197632, 6238305631443084542391711595275223040, -11966345715438526179496078793754279936, -555332096260617161832080123174584320, 1256902385440623890166890953623732224, -63821228016915963911190749405773824, -55632879381152411474645807504818176, 7034940361279494615899748853350400, 645492394269644445716901500289024, -155760706957769428590360210178048, 7257240158654106014461785538560],6187309977,2591404567⟩
theorem checked36 : certified datum36 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel037 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum37 : Data := ⟨1380000,1435000,1930000,0,600000,1479563,[-9557198670136834875256489877954363392, 34349538939086727875473890336588169216, 46797229868897414420033366408401256448, -277327500875467226653697307846901760, -8468186905323057284432193311670796288, 583825422064114006314313197151059968, 588734746948014221375755927920050176, -86886750433350079479558140277555200, -10265003818043620725412446326489088, 2734321359010764812597137535664128, -143738696940895321853304523194368],7250401371,2799980755⟩
theorem checked37 : certified datum37 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel039 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum39 : Data := ⟨1490000,1522500,1600000,35000,400000,1238862,[-4103494194064263518057184869704794112, 43947464626350975748202906506833690624, 37605427656189783366504237980914286592, -5278793725687665565724320344066490368, -4632155107292071940619051637695053824, 871086563254021382956479739968094208, 129874546775176716465703016399372288, -39976815063762535082845561069502464, 2416501940819553249285034263707648],9667696304,3186755119⟩
theorem checked39 : certified datum39 4 = true := PV.cert 3696 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel040 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum40 : Data := ⟨1522500,1555000,1600000,35000,400000,1228410,[-7227049001601337932879012509641605120, 32944273828418053253214985098985734144, 44235953415589854319332611750616891392, 601512881929504738817866911772049408, -7733734332141876810692694415085928448, 425994750065687324576962901174124544, 526876028289840164693053631669207040, -71943847703053202277306240063242240, -9175257716059737515165117247913984, 2274236097361025246822155522408448, -115505084342461196401136040411136],10673379351,3350174998⟩
theorem checked40 : certified datum40 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel041 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum41 : Data := ⟨1555000,1587500,1600000,35000,400000,1217195,[-8459436454125812701579455832491294720, 32694532311436468064000207524741513216, 45502366489288257607012446891782701056, 822258409025083392397417432571969536, -7903217190198365670895161260824854528, 417620082981844458047953564514385920, 533753431313403882786770522386464768, -71897980808973597519283119533850624, -9213947622691756445282903854678016, 2256443843019007191331706016628736, -113707144169605345105397852143616],11808598339,3525697264⟩
theorem checked41 : certified datum41 4 = true := PV.cert 3864 27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/-! ### PracPanel042 -/
section
namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum42 : Data := ⟨1587500,1620000,1600000,35000,400000,1205171,[-10091157610116810719707945530132791296, 22255988229540977521063457323889983488, 48413014161240131882942134963763412992, 8501180888890242680812825590617866240, -10134041933366495955454613007403843584, -869089835581371913424312725640577024, 1029343662074411974103113911941201920, -28901268396035924972565997593559040, -44024350299035688267852725446770688, 4787712116507614470711784106885120, 503715734225781516700432715481088, -105756198000373518762235557576704, 4610264450996871755901129719808],13092187510,3714336693⟩
theorem checked42 : certified datum42 4 = true := PV.cert 4040 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracPanel038 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Probe
set_option Elab.async false
set_option maxHeartbeats 650000000
set_option maxRecDepth 80000
def datum38 : Data := ⟨1435000,1490000,1930000,0,600000,1460544,[-10178769163971457122439267884011094016, 5089519163406605423402704038487130112, 42803950548318055994224519274123231232, 29114323788692391429244601846617604096, -9380172450534806605710062315016028160, -8099124708820733558065786445178601472, 1726536965814841042044251424799326208, 974190354457550914538812526460665856, -222147951574421845471958055245578240, -55276204700693366184023624421212160, 16032732557599268722023834755006464, 1180610391646375306994320773480448, -596088696220013946391966515200000, 11872653767405870196690272649216, 10158368421333860340992401473536, -808211642629848829872062857216, -48603545904458553747686031360, 8107790478873525390424408064, -266498057436648551795916800],8490153098,3034510295⟩
theorem checked38 : certified datum38 4 = true := PV.cert 4552 43 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Wits.Gaussian.Local.Low.Probe
end

/- Source module: PracFarMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Central
theorem moved_source (p : Parameters) {F : ℝ → ℝ} (z : ℝ) :
    (∫ x, (Ioi (25+z)).indicator F x ∂p.source) =
      ∫ s in Ioi z, dens p (s+25)*F (s+25) := by
  rw [source,integral_gaussianReal_eq_integral_smul p.Vpos,
    ← integral_add_right_eq_self _ 25,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  have he : s+25 ∈ Ioi (25+z) ↔ s ∈ Ioi z := by
    rw [mem_Ioi,mem_Ioi,add_comm s,add_lt_add_iff_left]
  simp only [indicator,he,smul_eq_mul,dens]
  split <;> simp

theorem moved_density (hs : p.σ=5) (s : ℝ) :
    dens p (s+25) = dens p 25 * exp (-s-s^2/50) := by
  rw [source_slide hs 25 s,mul_comm]
  congr 2
  ring

theorem offset_mass (p : Parameters) :
    rightQ p 22.5-rightQ p 25 = ∫ s in (0:ℝ)..2.5, dens p (25-s) := by
  have h := (source_integral (p:=p) ((integrable_const (1:ℝ)).indicator
    (measurableSet_Ioc (a:=(22.5:ℝ)) (b:=25)))).2
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [← spanQ,h,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_of_le (by norm_num),show (25:ℝ)-2.5=22.5 by norm_num,sub_zero,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc (22.5:ℝ) 25 <;> simp [hx]

theorem half_exp_lower {n : ℕ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.range n, x^k/(k.factorial:ℝ) ≤ exp x :=
  Real.sum_le_exp_of_nonneg hx n

theorem mass_floor (hs : p.σ=5) : 10*dens p 25 ≤ rightQ p 22.5-rightQ p 25 := by
  have hd : 0 ≤ dens p 25 := gaussianPDFReal_nonneg ..
  have he : 10.5 ≤ exp 2.375 := le_trans
    (by norm_num [Finset.sum_range_succ,Nat.factorial])
    (half_exp_lower (n:=7) (x:=2.375) (by norm_num))
  have hi : (10:ℝ) ≤ ∫ s in (0:ℝ)..2.5, exp (0.95*s) := by
    rw [intervalIntegral.integral_comp_mul_left exp (by norm_num : (0.95:ℝ)≠0),integral_exp,
      mul_zero,Real.exp_zero,smul_eq_mul,show (0.95:ℝ)*2.5 = 2.375 by norm_num]
    linarith only [he]
  rw [offset_mass,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left hi hd)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold dens gaussianPDFReal;fun_prop) _ _)
  intro s hx
  rw [show (25:ℝ)-s = -s+25 by ring,moved_density hs]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hd
  linarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracFarLast_M -/
@[expose] public section

/-! ### PracFarLast -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Central
theorem last_mass (hs : p.σ=5) : rightQ p 29.55 ≤ dens p 25 * 0.0071 := by
  have hd : 0 ≤ dens p 25 := gaussianPDFReal_nonneg ..
  have h0 := moved_source (F:=fun _ => (1:ℝ)) p 4.55
  rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one,
    show (25:ℝ)+4.55=29.55 by norm_num] at h0
  simp only [mul_one] at h0
  rw [rightQ,h0]
  let f := fun s : ℝ => exp (-s)
  have hg : Integrable f (volume.restrict (Ioi 4.55)) := integrableOn_exp_neg_Ioi _
  apply le_trans (integral_mono_of_nonneg (g:=fun s => dens p 25*exp (-(4.55^2)/50)*f s)
    (.of_forall fun _ => gaussianPDFReal_nonneg ..) (hg.const_mul _) ?_)
  · rw [integral_const_mul,show (∫ x in Ioi 4.55, f x)=exp (-4.55) from integral_exp_neg_Ioi _,
      mul_assoc,← Real.exp_add,show -((4.55:ℝ)^2)/50 + -4.55 = -4.96405 by norm_num,
      Real.exp_neg,inv_eq_one_div]
    apply mul_le_mul_of_nonneg_left _ hd
    rw [div_le_iff₀ (Real.exp_pos _)]
    have hh : 141 ≤ exp 4.96405 :=
      le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial])
      (half_exp_lower (n:=12) (x:=4.96405) (by norm_num))
    linarith only [hh]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hx
  have h1 : 4.55 < s := hx
  change dens p (s+25) ≤ dens p 25*exp (-(4.55^2)/50)*exp (-s)
  rw [moved_density hs,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [pow_le_pow_left₀ (by norm_num) h1.le 2])) hd

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFarMean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Central
theorem linear_exp (hr : 0 < r) :
    (∫ s in Ioi (0:ℝ), s*exp (-(r*s))) = 1/r^2 := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(2:ℕ)) (by norm_num) hr
  have hh : Real.Gamma (2:ℝ) = 1 := by
    simp
  norm_num [hh,Real.rpow_natCast] at he
  convert he using 1
  norm_num [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_pow]

theorem first_mean_mass (hs : p.σ=5) (hy : 0 ≤ y) (hu : y ≤ 3.5) :
    rightQ p 25*outMean p y ≤ dens p 25*(0.2/(1-0.2*y)^2) := by
  have hd : 0 ≤ dens p 25 := gaussianPDFReal_nonneg ..
  let r := 1-0.2*y
  have hr : 0 < r := by unfold r;linarith only [hu]
  let f := fun s : ℝ => s*exp (-(r*s))
  have hi : Integrable f (volume.restrict (Ioi 0)) := by
    by_contra hn
    have ha : (∫ s in Ioi (0:ℝ), f s)=1/r^2 := linear_exp hr
    rw [integral_undef hn] at ha
    exact (by positivity : 0 < 1/r^2).ne ha
  have he := moved_source (F:=meanPart y) p 0
  rw [add_zero,mean_integral] at he
  rw [he]
  apply le_trans (integral_mono_of_nonneg (g:=fun s => dens p 25*0.2*f s)
    ?_ (hi.const_mul _) ?_)
  · rw [integral_const_mul,show (∫ s in Ioi (0:ℝ), f s)=1/r^2 from linear_exp hr]
    unfold r
    ring_nf
    exact le_rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hx
    have h1 : 0 < s := hx
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (mean_part_pos _ (by linarith only [h1] : 25 < s+25))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hx
  have h1 : 0 < s := hx
  have h2 : shortRight (s+25) ≤ 0.2*s := by
    unfold shortRight
    rw [add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  change dens p (s+25)*meanPart y (s+25) ≤ dens p 25*0.2*(s*exp (-(r*s)))
  rw [moved_density hs,meanPart]
  calc
    _ = dens p 25*(shortRight (s+25)*exp (-s-s^2/50+shortRight (s+25)*y)) := by
      rw [Real.exp_add];ring
    _ ≤ dens p 25*(0.2*s*exp (-(r*s))) := by
      apply mul_le_mul_of_nonneg_left _ hd
      exact mul_le_mul h2 (Real.exp_le_exp.mpr (by unfold r; linarith only [mul_le_mul_of_nonneg_right h2 hy,sq_nonneg s])) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end Wits.Gaussian.Local.Low
end
end
end

/- Source module: PracBoundBundle -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem region0 : Incoming 0 0 900000 :=
  (unite (i:=0) (n:=0) (j:=700000) (k:=900000) (unite (i:=0) (n:=0) (j:=575000) (k:=700000) (unite (i:=0) (n:=0) (j:=300000) (k:=575000) (direct (v:=datum0) (n:=0) checked0)
      (unite (i:=300000) (n:=0) (j:=500000) (k:=575000) (direct (v:=datum1) (n:=0) checked1)
      (direct (v:=datum2) (n:=0) checked2)))
      (unite (i:=575000) (n:=0) (j:=612500) (k:=700000) (direct (v:=datum3) (n:=0) checked3)
      (unite (i:=612500) (n:=0) (j:=650000) (k:=700000) (direct (v:=datum4) (n:=0) checked4)
      (direct (v:=datum5) (n:=0) checked5))))
      (unite (i:=700000) (n:=0) (j:=775000) (k:=900000) (unite (i:=700000) (n:=0) (j:=725000) (k:=775000) (direct (v:=datum6) (n:=0) checked6)
      (unite (i:=725000) (n:=0) (j:=750000) (k:=775000) (direct (v:=datum7) (n:=0) checked7)
      (direct (v:=datum8) (n:=0) checked8)))
      (unite (i:=775000) (n:=0) (j:=800000) (k:=900000) (direct (v:=datum9) (n:=0) checked9)
      (unite (i:=800000) (n:=0) (j:=850000) (k:=900000) (direct (v:=datum10) (n:=0) checked10)
      (direct (v:=datum11) (n:=0) checked11)))))

theorem region1 : Incoming 1 150000 540000 :=
  (unite (i:=150000) (n:=1) (j:=296250) (k:=540000) (unite (i:=150000) (n:=1) (j:=223125) (k:=296250) (unite (i:=150000) (n:=1) (j:=174375) (k:=223125) (direct (v:=datum12) (n:=1) checked12)
      (unite (i:=174375) (n:=1) (j:=198750) (k:=223125) (direct (v:=datum13) (n:=1) checked13)
      (direct (v:=datum14) (n:=1) checked14)))
      (unite (i:=223125) (n:=1) (j:=247500) (k:=296250) (direct (v:=datum15) (n:=1) checked15)
      (unite (i:=247500) (n:=1) (j:=271875) (k:=296250) (direct (v:=datum16) (n:=1) checked16)
      (direct (v:=datum17) (n:=1) checked17))))
      (unite (i:=296250) (n:=1) (j:=393750) (k:=540000) (unite (i:=296250) (n:=1) (j:=320625) (k:=393750) (direct (v:=datum18) (n:=1) checked18)
      (unite (i:=320625) (n:=1) (j:=345000) (k:=393750) (direct (v:=datum19) (n:=1) checked19)
      (direct (v:=datum20) (n:=1) checked20)))
      (unite (i:=393750) (n:=1) (j:=442500) (k:=540000) (direct (v:=datum21) (n:=1) checked21)
      (unite (i:=442500) (n:=1) (j:=491250) (k:=540000) (direct (v:=datum22) (n:=1) checked22)
      (direct (v:=datum23) (n:=1) checked23)))))

theorem region2 : Incoming 2 540000 600000 :=
  (unite (i:=540000) (n:=2) (j:=570000) (k:=600000) (direct (v:=datum24) (n:=2) checked24)
      (direct (v:=datum25) (n:=2) checked25))

theorem region3 : Incoming 3 600000 900000 :=
  (unite (i:=600000) (n:=3) (j:=750000) (k:=900000) (unite (i:=600000) (n:=3) (j:=675000) (k:=750000) (direct (v:=datum26) (n:=3) checked26)
      (direct (v:=datum27) (n:=3) checked27))
      (unite (i:=750000) (n:=3) (j:=825000) (k:=900000) (direct (v:=datum28) (n:=3) checked28)
      (direct (v:=datum29) (n:=3) checked29)))

theorem region4 : Incoming 4 900000 2550000 :=
  (unite (i:=900000) (n:=4) (j:=1925000) (k:=2550000) (unite (i:=900000) (n:=4) (j:=1490000) (k:=1925000) (unite (i:=900000) (n:=4) (j:=1170000) (k:=1490000) (unite (i:=900000) (n:=4) (j:=990000) (k:=1170000) (unite (i:=900000) (n:=4) (j:=945000) (k:=990000) (direct (v:=datum30) (n:=4) checked30)
      (direct (v:=datum31) (n:=4) checked31))
      (unite (i:=990000) (n:=4) (j:=1080000) (k:=1170000) (direct (v:=datum32) (n:=4) checked32)
      (direct (v:=datum33) (n:=4) checked33)))
      (unite (i:=1170000) (n:=4) (j:=1320000) (k:=1490000) (unite (i:=1170000) (n:=4) (j:=1260000) (k:=1320000) (direct (v:=datum34) (n:=4) checked34)
      (direct (v:=datum35) (n:=4) checked35))
      (unite (i:=1320000) (n:=4) (j:=1380000) (k:=1490000) (direct (v:=datum36) (n:=4) checked36)
      (unite (i:=1380000) (n:=4) (j:=1435000) (k:=1490000) (direct (v:=datum37) (n:=4) checked37)
      (direct (v:=datum38) (n:=4) checked38)))))
      (unite (i:=1490000) (n:=4) (j:=1670000) (k:=1925000) (unite (i:=1490000) (n:=4) (j:=1555000) (k:=1670000) (unite (i:=1490000) (n:=4) (j:=1522500) (k:=1555000) (direct (v:=datum39) (n:=4) checked39)
      (direct (v:=datum40) (n:=4) checked40))
      (unite (i:=1555000) (n:=4) (j:=1587500) (k:=1670000) (direct (v:=datum41) (n:=4) checked41)
      (unite (i:=1587500) (n:=4) (j:=1620000) (k:=1670000) (direct (v:=datum42) (n:=4) checked42)
      (direct (v:=datum43) (n:=4) checked43))))
      (unite (i:=1670000) (n:=4) (j:=1770000) (k:=1925000) (unite (i:=1670000) (n:=4) (j:=1720000) (k:=1770000) (direct (v:=datum44) (n:=4) checked44)
      (direct (v:=datum45) (n:=4) checked45))
      (unite (i:=1770000) (n:=4) (j:=1820000) (k:=1925000) (direct (v:=datum46) (n:=4) checked46)
      (unite (i:=1820000) (n:=4) (j:=1872500) (k:=1925000) (direct (v:=datum47) (n:=4) checked47)
      (direct (v:=datum48) (n:=4) checked48))))))
      (unite (i:=1925000) (n:=4) (j:=2327500) (k:=2550000) (unite (i:=1925000) (n:=4) (j:=2115000) (k:=2327500) (unite (i:=1925000) (n:=4) (j:=2003750) (k:=2115000) (unite (i:=1925000) (n:=4) (j:=1977500) (k:=2003750) (direct (v:=datum49) (n:=4) checked49)
      (direct (v:=datum50) (n:=4) checked50))
      (unite (i:=2003750) (n:=4) (j:=2030000) (k:=2115000) (direct (v:=datum51) (n:=4) checked51)
      (unite (i:=2030000) (n:=4) (j:=2072500) (k:=2115000) (direct (v:=datum52) (n:=4) checked52)
      (direct (v:=datum53) (n:=4) checked53))))
      (unite (i:=2115000) (n:=4) (j:=2200000) (k:=2327500) (unite (i:=2115000) (n:=4) (j:=2157500) (k:=2200000) (direct (v:=datum54) (n:=4) checked54)
      (direct (v:=datum55) (n:=4) checked55))
      (unite (i:=2200000) (n:=4) (j:=2242500) (k:=2327500) (direct (v:=datum56) (n:=4) checked56)
      (unite (i:=2242500) (n:=4) (j:=2285000) (k:=2327500) (direct (v:=datum57) (n:=4) checked57)
      (direct (v:=datum58) (n:=4) checked58)))))
      (unite (i:=2327500) (n:=4) (j:=2460000) (k:=2550000) (unite (i:=2327500) (n:=4) (j:=2392500) (k:=2460000) (unite (i:=2327500) (n:=4) (j:=2370000) (k:=2392500) (direct (v:=datum59) (n:=4) checked59)
      (direct (v:=datum60) (n:=4) checked60))
      (unite (i:=2392500) (n:=4) (j:=2415000) (k:=2460000) (direct (v:=datum61) (n:=4) checked61)
      (unite (i:=2415000) (n:=4) (j:=2437500) (k:=2460000) (direct (v:=datum62) (n:=4) checked62)
      (direct (v:=datum63) (n:=4) checked63))))
      (unite (i:=2460000) (n:=4) (j:=2505000) (k:=2550000) (unite (i:=2460000) (n:=4) (j:=2482500) (k:=2505000) (direct (v:=datum64) (n:=4) checked64)
      (direct (v:=datum65) (n:=4) checked65))
      (unite (i:=2505000) (n:=4) (j:=2527500) (k:=2550000) (direct (v:=datum66) (n:=4) checked66)
      (unite (i:=2527500) (n:=4) (j:=2538750) (k:=2550000) (direct (v:=datum67) (n:=4) checked67)
      (direct (v:=datum68) (n:=4) checked68)))))))

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundDone -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {ρ L : ℝ}
theorem rectangles_checked (hb : LocalBox ρ L) : LocalChecks ρ L := by
  constructor
  · intro d hd
    apply certify_curve hb region0
    norm_num [num];constructor <;> linarith only [hd.1,hd.2.le]
  intro d hd
  by_cases hu : 0.90 ≤ d
  · obtain ⟨μ,ℓ,θ,c,ht,hs⟩ := certify_shift hb (by decide : 4 ≠ 0) region4
      (d:=d) (by norm_num [num];constructor <;> linarith only [hu,hd.2])
    exact ⟨μ,ℓ,θ,c,ht,fun h => (not_lt.mpr hu h).elim,fun _ => hs⟩
  have hu' := lt_of_not_ge hu
  rcases le_total d 0.54 with hh|hh
  · obtain ⟨μ,ℓ,θ,c,ht,hs⟩ := certify_shift hb (by decide : 1 ≠ 0) region1
      (d:=d) (by norm_num [num];constructor <;> linarith only [hd.1,hh])
    rw [need] at hs
    refine ⟨μ,ℓ,θ,c,ht,fun _ => lt_of_le_of_lt ?_ hs,fun h => (hu h).elim⟩
    apply max_le (by linarith only [hd.1])
    apply le_trans (min_le_right _ _)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  rcases le_total d 0.60 with ht|ht
  · obtain ⟨μ,ℓ,θ,c,hq,hs⟩ := certify_shift hb (by decide : 2 ≠ 0) region2
      (d:=d) (by norm_num [num];constructor <;> linarith only [hh,ht])
    rw [need] at hs
    exact ⟨μ,ℓ,θ,c,hq,fun _ =>
      lt_of_le_of_lt (max_le (by linarith only [ht]) (min_le_left _ _)) hs,fun h => (hu h).elim⟩
  obtain ⟨μ,ℓ,θ,c,hq,hs⟩ := certify_shift hb (by decide : 3 ≠ 0) region3
    (d:=d) (by norm_num [num];constructor <;> linarith only [ht,hu'.le])
  rw [need] at hs
  exact ⟨μ,ℓ,θ,c,hq,fun _ =>
    lt_of_le_of_lt (max_le le_rfl (le_trans (min_le_left _ _) (by linarith only [ht]))) hs,
    fun h => (hu h).elim⟩

open Parameters
theorem three_rectangles {T : ℝ → ℝ} {p : Parameters} (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ ρ) (hb : LocalBox ρ L) :
    NearConclusion (R (p.fit T)) a L :=
  lemma_S4_6_boxes ht ha hr hb (rectangles_checked hb)

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracWayPhysical -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def Reaches (f : ℝ → ℝ) (a : ℝ) :=
  ∃ w, Opt 0.04 f (a+4.55) w ∧ w-a < 0.9

theorem known_signals (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hl : r ≤ a-2.5) (hw : a-T r ≤ 0.46) (hx : Reaches (R (p.fit T)) a) :
    FarSignals T a := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hm := mono_choice (by norm_num : (0:ℝ)<0.04) ho
  have hc : T a = a := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha (ho a)
  refine ⟨fun s hs => (hm (show a+s ≤ a by linarith)).trans hc.le,?_,?_⟩
  · intro s hs
    have h1 := hm (show r ≤ a+s by linarith only [hs.1,hl])
    linarith only [hw,h1]
  intro s hs
  obtain ⟨w,h1,h2⟩ := hx
  have h3 := ordered (by norm_num : (0:ℝ)<0.04)
    (show a+s < a+4.55 by linarith only [hs.2]) (ho _) h1
  have hb := Probe.three_rectangles ht ha hr (L:=4.55) (Or.inl ⟨rfl,rfl⟩)
  rw [show (0.2:ℝ) = 0.20 by norm_num]
  exact (hb.2.1 s ⟨hs.1.le,hs.2.le⟩ _ (ho _) (by linarith only [h2,h3])).1

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracWayUpper -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Trace
theorem envelope_zero (p : Parameters) (hy : 0 ≤ y) :
    (∫ x, signEnvelope (upperFar p y) y x ∂p.source) = 0 := by
  rw [(env_int p hy _).2]
  have h1 := rightQ_pos p 25
  have h2 := rightQ_drop p
  have h3 : 0 < beforePart y := Real.exp_pos _
  unfold upperFar
  rw [div_sub_one h1.ne']
  field_simp
  ring

theorem far_score (ht : T ∈ p.canonical) (hs : p.σ=5) (hb : 25 ≤ a)
    (hf : FarSignals T a) (hy : 0 ≤ y) :
    p.fit T (a+y)-a ≤ upperFar p y := by
  have hc := far_pos p hy
  have hi := score_int (ν:=p.source) ht.1.sig a y (upperFar p y)
  have hj := (env_int p hy (upperFar p y)).1
  have he := sign_envelope hy hc
  have hq := signed_shift hs (sub_nonneg.mpr hb) hi hj
    (score_envelope hf hy hc) he.1 he.2 (envelope_zero p hy).le
  simp_rw [height_score] at hq
  rw [integral_neg,neg_nonpos,(term_formula ht.1.sig _ _ _).2,le_div_iff₀ (Wpos _ _),zero_mul] at hq
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hm := nonneg_of_mul_nonneg_left hq (Zpos _ _)
  change post (p.source.map T) (a+y)-a ≤ _
  linarith only [hm]

theorem eq_S4_19 (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hb : 25 ≤ a) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hl : r ≤ a-2.5) (hw : a-T r ≤ 0.46) (hx : Reaches (R (p.fit T)) a) (y : ℝ) :
    p.fit T (a+y)-a ≤ upperFar p (max 0 y) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  apply le_trans _ (far_score ht hs hb (known_signals ht hk ha hr hl hw hx) (le_max_left 0 y))
  exact sub_le_sub (post_mono _ (add_le_add le_rfl (le_max_right 0 y))) le_rfl

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracWayLower -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Trace
theorem eq_S4_20 (ht : T ∈ p.canonical)
    (hj : 4.2 ≤ T r-leftSignal T r) (hr : R (p.fit T) (T r) ≤ 0.24)
    (ha : T r ≤ a) (hw : a-T r ≤ 0.46) (hy : -1.45 ≤ y) :
    -0.46-4.2/(1+1.30*exp (4.2*(y+1.45))) ≤ p.fit T (a+y)-a := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let H := fun w => p.fit T (T r+w)-T r
  have hs := empty_of_jump (mono_choice p.Kpos (Remote.canonical_policy ht).opt) hj
  have hm : Monotone (p.fit T) := post_mono _
  have h1 : Monotone H := fun _ _ h =>
    sub_le_sub (hm (add_le_add le_rfl h)) le_rfl
  have h2 : Differentiable ℝ H := by
    intro z
    have h3 : DifferentiableAt ℝ (p.fit T) (T r+z) :=
      (posterior_variance _ _).differentiableAt
    exact ((h3.comp z ((differentiableAt_id (x:=z)).const_add (T r))).sub_const (T r))
  have h4 := trace_noise (post_cont _) hm (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hr
  have h5 := ratio_after_gap (g:=4.2) (q:=1.30) h1 h2
    (gap_ineq ht (by norm_num) hs) (by norm_num) (by norm_num) h4 hy
  rw [sub_neg_eq_add,neg_div] at h5
  have h6 := hm (add_le_add ha (le_refl y))
  unfold H at h5
  linarith only [h5,h6,hw]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracFarEstimate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Central
def topField (y : ℝ) :=
  (0.2/(1-0.2*y)^2+0.0071*((y+0.607)*exp (y^2/2)))*
    exp (0.46*y+0.46^2/2)/10

theorem far_estimate (hs : p.σ=5) (hy : 0 ≤ y) (hu : y ≤ 3.5) :
    upperFar p y ≤ topField y := by
  have hd : 0 < dens p 25 := by
    rw [Numbers.source_density hs]
    have := norm_pos
    positivity
  have h0 := rightQ_pos p 25
  have h1 := rightQ_drop p
  have h2 : 0 < beforePart y := Real.exp_pos _
  have h3 : 0 ≤ lastPart y := by unfold lastPart; positivity
  have h4 : 0 ≤ 0.2/(1-0.2*y)^2+0.0071*lastPart y := by
    have : 0 < 1-0.2*y := by linarith only [hu]
    positivity
  have he : topField y =
      (0.2/(1-0.2*y)^2+0.0071*lastPart y)/(10*beforePart y) := by
    unfold topField lastPart beforePart
    rw [show -0.46*y-0.46^2/2= -(0.46*y+0.46^2/2) by ring,Real.exp_neg]
    field_simp
  rw [upperFar,he,div_sub_one h0.ne',div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ h0
  have h5 := mul_le_mul_of_nonneg_left (last_mass hs) h3
  have h6 := first_mean_mass hs hy hu
  have h7 := mul_le_mul_of_nonneg_left (mass_floor hs) h4
  have h8 : (rightQ p 25*outMean p y + lastPart y*rightQ p 29.55)*10 ≤
      (0.2/(1-0.2*y)^2+0.0071*lastPart y)*(rightQ p 22.5-rightQ p 25) := by
    linarith only [h5,h6,h7]
  convert mul_le_mul_of_nonneg_right h8 h2.le using 1 <;> field_simp <;> ring

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracFarDiv -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def knot (i : ℕ) : ℝ := (i:ℝ)/40
def wall (j : ℕ) : ℝ := (j:ℝ)/40-4

theorem floor_above (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ) / b ≤ 1+((a/b:ℕ):ℝ) := by
  apply le_of_lt
  rw [div_lt_iff₀ (by positivity)]
  exact_mod_cast show a < (1+a/b)*b by
    have h1 := Nat.mod_lt a hb
    have h2 := Nat.mod_add_div a b
    rw [add_mul,one_mul,mul_comm (a/b)]
    omega

theorem floor_below (a b : ℕ) : ((a/b:ℕ):ℝ)*b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

theorem low_round (n : ℕ) :
    0.46+4.2/(1+1.30*(1+(21*(n:ℝ))/12800)^64) ≤ (floorH n:ℝ)/10000 := by
  let A := 12800^64
  let B := (12800+21*n)^64
  have he : (1+21*(n:ℝ)/12800)^64 = (B:ℝ)/A := by
    unfold A B
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
    simp only [Nat.cast_ofNat]
    rw [← div_pow]
    congr 1
    ring
  rw [he]
  have ha : 0 < (A:ℝ) := by unfold A; positivity
  have h1 := floor_above (420000*A) (b:=10*A+13*B) (by unfold A;positivity)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at h1
  have h2 : 10000* (4.2/(1+1.30*(B:ℝ)/A)) =
      ((420000:ℕ):ℝ)*A/(((10:ℕ):ℝ)*A+((13:ℕ):ℝ)*B) := by
    norm_num
    field_simp
    ring
  change _ ≤ ((4601+420000*A/(10*A+13*B):ℕ):ℝ)/10000
  rw [Nat.cast_add,← mul_div_assoc]
  norm_num only [Nat.cast_ofNat] at h1 h2 ⊢
  linarith only [h1,h2]

end Wits.Gaussian.Local.Low.Far
end
end

/- Source module: PracFarDensity_M -/
@[expose] public section

/-! ### PracFarDensity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem density_round (n : ℕ) (hn : n ≤ 160) (hz : |z| ≤ (n:ℝ)/40) :
    40*((density n:ℝ)/10^9) ≤ TableBound.bell z := by
  have hb : 0.39894 ≤ unitFactor := by
    have h := TableBound.normal_box.1
    norm_num [TableBound.prec,TableBound.cLow] at h
    linarith only [h]
  have hh : exp (z^2/2) ≤ amount (expUpper (n*n) 3200) := by
    apply le_trans _ (exp_upper _ _ (by decide) ((Nat.mul_le_mul hn hn).trans (by decide)))
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply Real.exp_le_exp.mpr
    have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at h
    linarith only [h]
  have h1 := floor_below (9973500*unit) (expUpper (n*n) 3200)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h1
  change (density n:ℝ)*_ ≤ _ at h1
  rw [TableBound.bell_eq,Quad.shape,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  apply le_trans _ hb
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [amount,← mul_div_assoc,div_le_iff₀ unit_r]
  linarith only [h1]

theorem wall_eq (i : ℕ) : (edge i:ℝ) = 40*wall i := by
  rw [edge,wall,Int.ofNat_eq_natCast]
  push_cast
  ring

theorem weight_floor (hn : n < 320) (hz : z ∈ Icc (wall n) (wall (n+1))) :
    40*((weight n:ℝ)/10^9) ≤ TableBound.bell z := by
  apply density_round
  · unfold edge
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [Nat.cast_max,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,wall_eq,wall_eq,abs_le]
  have h1 := (abs_le.mp (le_max_left |40*wall n| |40*wall (n+1)|)).1
  have h2 := (abs_le.mp (le_max_right |40*wall n| |40*wall (n+1)|)).2
  constructor <;> linarith only [h1,h2,hz.1,hz.2]

end Wits.Gaussian.Local.Low.Far
end
end

/-! ### PracFarHigh -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem rise_cost (n : ℕ) (hn : n ≤ 140) :
    topField (knot n) ≤ (ceilH n:ℝ)/10000 := by
  let E := expUpper (n*n) 3200
  let F := expUpper (115*n+1058) 10000
  let k := (200-n)^2
  have he : exp (knot n ^ 2 / 2) ≤ amount E := by
    have h := exp_upper (n*n) 3200 (by decide)
      ((Nat.mul_le_mul hn hn).trans (by decide))
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    rwa [show knot n^2/2 = (n:ℝ)*n/3200 by unfold knot;ring]
  have hf : exp (0.46*knot n+0.46^2/2) ≤ amount F := by
    have h := exp_upper (115*n+1058) 10000 (by decide) (by omega)
    push_cast at h
    rwa [show 0.46*knot n+0.46^2/2 = (115*(n:ℝ)+1058)/10000 by unfold knot;ring]
  have hp : 0 ≤ knot n := by unfold knot;positivity
  have hg : (n:ℝ) ≤ 140 := by exact_mod_cast hn
  have hr : 0 < 1-0.2*knot n := by unfold knot;linarith only [hg]
  have h1 := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ knot n+0.607)
  have h2 := add_le_add (le_refl (0.2/(1-0.2*knot n)^2))
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 0.0071))
  unfold topField
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul h2 hf (Real.exp_pos _).le (by have := amount_nonneg E;positivity)) (by norm_num))
  let v := (8000*10000000*unit+71*(25*n+607)*E*k)*F*1000
  let w := k*10000000*unit^2
  have hk : 0 < k := pow_pos (by omega) _
  have hw : 0 < w := Nat.mul_pos (Nat.mul_pos hk (by decide)) (pow_pos unit_pos _)
  have h3 := floor_above v hw
  have h4 : (ceilH n:ℝ) = 1 + ((v/w:ℕ):ℝ) := by
    change ((1+v/w:ℕ):ℝ) = _
    rw [Nat.cast_add,Nat.cast_one]
  rw [h4]
  apply le_trans _ (div_le_div_of_nonneg_right h3 (by norm_num))
  have hk' : (k:ℝ) = (200-(n:ℝ))^2 := by
    unfold k
    rw [Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_ofNat]
  unfold v w amount knot
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,hk']
  have h5 : 0 < 200-(n:ℝ) := by linarith only [hg]
  have h6 := unit_r
  apply le_of_eq
  rw [show 1-0.2*((n:ℝ)/40) = (200-n)/200 by ring,div_pow]
  field_simp
  ring

end Wits.Gaussian.Local.Low.Far
end
end

/-! ### PracFarLow -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def limits (h : ℝ → ℝ) (a : ℝ) :=
  Monotone h ∧ (∀ y ∈ Icc (0:ℝ) 3.5, h (a+y)-a ≤ topField y) ∧
    ∀ y, -1.45 ≤ y → -0.46-4.2/(1+1.30*exp (4.2*(y+1.45))) ≤ h (a+y)-a

theorem actual_limits (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hb : 25 ≤ a) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hl : r ≤ a-2.5) (hw : a-T r ≤ 0.46) (hx : Reaches (R (p.fit T)) a)
    (hj : 4.2 ≤ T r-Trace.leftSignal T r) (hu : R (p.fit T) (T r) ≤ 0.24) :
    limits (p.fit T) a := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have htr : T r ≤ a := ordered (by norm_num) (by linarith only [hl] : r < a) (ho r) (basic_center ht ha)
  refine ⟨post_mono _,?_,fun _ hy => eq_S4_20 ht hj hu htr hw hy⟩
  intro y hy
  have h1 := eq_S4_19 ht hs hk hb ha hr hl hw hx y
  rw [max_eq_right hy.1] at h1
  exact h1.trans (far_estimate hs hy.1 hy.2)

theorem exp_down (n : ℕ) (hy : (n:ℝ)/40 ≤ y+1.45) :
    (1+21*(n:ℝ)/12800)^64 ≤ exp (4.2*(y+1.45)) := by
  rw [add_comm]
  apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 64).trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [hy]

theorem low_field {h : ℝ → ℝ} (hs : limits h a) (n : ℕ) (hy : (n:ℝ)/40 ≤ y+1.45) :
    -((floorH n:ℝ)/10000) ≤ h (a+y)-a := by
  apply le_trans _ (hs.2.2 y (by linarith only [hy,Nat.cast_nonneg (α:=ℝ) n]))
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4.2)
    (by positivity) (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (exp_down n hy)
      (show (0:ℝ) ≤ 1.30 by norm_num)))
  linarith only [low_round n,hh]

end Wits.Gaussian.Local.Low.Far
end
end
end

/- Source module: PracFarBatch -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800

def bendOk (i : Nat) : Bool := bendPass i && (List.range 320).all (fun j => decide (0 ≤ gain i j))
def chunk (f : Nat → Bool) (start count : Nat) : Bool := (List.range count).all (fun i => f (start+i))

end Wits.Gaussian.Local.Low.Far
end

/- Source module: BWFar -/
@[expose] public section

/-! The two tests of family PracFar in natural numbers. The three one-variable tables (`ceilH`, `floorH`, `density`) are evaluated
once and packed; the four products of a cell are reduced to one difference `X-Y`. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Far
open Wits.Gaussian.Local Wits.Gaussian.Local.Low.Far Wits.Gaussian.Local.Numbers
open BW
noncomputable section
theorem frc {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
/-! packed tables: entry `i` in the bits `256 i ... 256 i + 255` -/
def tab (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (Nat.shiftLeft (f i) (Nat.mul 256 i))) n
def at' (T i : Nat) : Nat := raw% (T >>> (256*i)) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639935
theorem dv (a b : Nat) : Nat.div a b = a/b := rfl
def okT (T : Nat) (f : Nat → Nat) (n : Nat) : Bool := all (fun i => Nat.beq (at' T i) (f i)) 0 n
theorem okT_of {T n : Nat} {f : Nat → Nat} (h : okT T f n = true) {i : Nat} (hi : i < n) : at' T i = f i := by
  have := (all_iff _ _ _).mp h i hi
  rw [Nat.zero_add] at this
  exact Nat.eq_of_beq_eq_true this
def S₀ : Nat := 200000000
/-- the vertex, shifted by `S₀` -/
def vr (j g : Nat) : Nat := pick (Nat.ble g 1600)
  (pick (Nat.ble 1600 g) S₀ (force (raw% 1600-g) fun a => raw% 2*S₀-(800000*j+S₀*a-127600000)/a))
  (force (raw% g-1600) fun a => raw% (800000*j+S₀*a-127600000)/a)
theorem vr_eq {j g : Nat} (hj : j < 320) : (400000*(((j:Int)-160)+((j:Int)-159)))/((g:Int)-1600) = (vr j g : Int)-S₀ := by
  unfold vr
  simp only [pick_ble,frc,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,dv]
  have key : ∀ a : Nat, 0 < a → (400000*(((j:Int)-160)+((j:Int)-159)))/(a:Int) = (((800000*j+S₀*a-127600000)/a : Nat) : Int)-S₀ ∧ (800000*j+S₀*a-127600000)/a ≤ 2*S₀ := fun a ha => by
    have h₁ : 127600000 ≤ S₀*a := by unfold S₀; omega
    constructor
    · rw [Int.natCast_ediv,Nat.cast_sub (by omega)]
      push_cast
      have : (800000*(j:Int)+(S₀:Int)*a-127600000) = 400000*(((j:Int)-160)+((j:Int)-159))+(S₀:Int)*a := by ring
      rw [this,Int.add_mul_ediv_right _ _ (by omega)]; ring
    · apply Nat.div_le_of_le_mul
      have : a*(2*S₀) = S₀*a+S₀*a := by ring
      omega
  split
  · split
    · have : g = 1600 := by omega
      subst this; simp
    · obtain ⟨a,ha⟩ : ∃ a, 1600 = g+a := ⟨1600-g,by omega⟩
      have h := key a (by omega)
      have e : (g:Int)-1600 = -(a:Int) := by omega
      have e' : 1600-g = a := by omega
      rw [e,Int.ediv_neg,h.1,e',Nat.cast_sub h.2]; push_cast; ring
  · obtain ⟨a,ha⟩ : ∃ a, g = 1600+a := ⟨g-1600,by omega⟩
    have h := key a (by omega)
    have e : (g:Int)-1600 = (a:Int) := by omega
    have e' : g-1600 = a := by omega
    rw [e,e',h.1]
def s₅ : Nat := 1600000000000
/-- `X` and `Y` of one endpoint: `y`, vertex `P` shifted -/
def xx (j g y P : Nat) : Nat := force (raw% (y-S₀)+(S₀-y)) fun u => raw% s₅+(g-1600)*(u*u)+1600000*(pick (Nat.ble S₀ y) (raw% 159-j) (raw% j-160))*u
def yy (j g y P : Nat) : Nat := force (raw% (y-S₀)+(S₀-y)) fun u => force (raw% (y-P)+(P-y)) fun d => raw% (g-1600)*(d*d)+(1600-g)*(u*u)+1600000*(pick (Nat.ble S₀ y) (raw% j-159) (raw% 160-j))*u
theorem half_eq (j g y P : Nat) : min (val ((g:Int)-1600) ((P:Int)-S₀) ((y:Int)-S₀) ((j:Int)-160)) (val ((g:Int)-1600) ((P:Int)-S₀) ((y:Int)-S₀) ((j:Int)-159)) = (xx j g y P : Int)-yy j g y P := by
  have hs : (5*Low.Far.scale : Int) = (s₅ : Int) := by unfold Low.Far.scale s₅; norm_num
  have hd : ((((y-P)+(P-y) : Nat) : Int))^2 = ((y:Int)-P)^2 := by
    rcases le_total y P with h|h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h; simp
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h; simp
  have hA : ∀ u : Int, (if 0 ≤ (g:Int)-1600 then ((g:Int)-1600)*((P:Int)-S₀)*(2*((y:Int)-S₀)-((P:Int)-S₀)) else ((g:Int)-1600)*((y:Int)-S₀)^2) = (((g-1600 : Nat) : Int))*((y:Int)-S₀)^2-(((g-1600 : Nat) : Int))*((y:Int)-P)^2-(((1600-g : Nat) : Int))*((y:Int)-S₀)^2 := fun u => by
    split
    · have h₁ : ((g-1600 : Nat) : Int) = (g:Int)-1600 := by omega
      have h₂ : ((1600-g : Nat) : Int) = 0 := by omega
      rw [h₁,h₂]; ring
    · have h₁ : ((g-1600 : Nat) : Int) = 0 := by omega
      have h₂ : ((1600-g : Nat) : Int) = 1600-(g:Int) := by omega
      rw [h₁,h₂]; ring
  unfold val xx yy
  simp only [frc,pick_ble,hs,hA 0,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  rw [← hd]
  generalize (y-P)+(P-y) = d
  generalize g-1600 = a
  generalize 1600-g = b
  generalize s₅ = s
  by_cases h : S₀ ≤ y
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    have e₁ : ((S₀+u : Nat) : Int)-S₀ = u := by push_cast; ring
    have e₂ : (S₀+u-S₀)+(S₀-(S₀+u)) = u := by omega
    have e₃ : ((159-j : Nat) : Int) = ((j-159 : Nat) : Int)-((j:Int)-159) := by omega
    rw [e₁,e₂,if_pos h,if_pos h,min_eq_right (by nlinarith)]
    push_cast [e₃]; ring
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    have e₁ : (y:Int)-S₀ = -u := by omega
    have e₂ : (y-S₀)+(S₀-y) = u := by omega
    have e₃ : ((160-j : Nat) : Int) = ((j-160 : Nat) : Int)-((j:Int)-160) := by omega
    rw [e₁,e₂,if_neg h,if_neg h,min_eq_left (by nlinarith)]
    push_cast [e₃]; ring
def gp (j : Nat) : Nat := raw% (j-160)+(159-j)
def wp (j : Nat) : Nat := raw% (j-159)+(160-j)
theorem gp_eq (j : Nat) : gap j = gp j := by unfold gap edge gp; show min (Int.natAbs ((j:Int)-160)) (Int.natAbs (((j+1 : Nat):Int)-160)) = (j-160)+(159-j); omega
theorem wp_eq (j : Nat) : weight j = density (wp j) := by unfold weight edge wp; congr 1; show max (Int.natAbs ((j:Int)-160)) (Int.natAbs (((j+1 : Nat):Int)-160)) = (j-159)+(160-j); omega
/-- the two differences of a cell -/
def cel {α : Type} (F C i j : Nat) (κ : Nat → Nat → Nat → Nat → α) : α := force (raw% i+j) fun k => force (gp j) fun h =>
  pick (both (Nat.ble 102 k) (Nat.ble k 298))
    (force (raw% h*h) fun g => force (raw% (at' F (58-(58-(k-102))))+250*(i+1)) fun B => force (raw% (S₀+at' C ((k+2)-160))-250*i) fun t => force (raw% S₀-B) fun b =>
      force (vr j g) fun r => force (raw% t-(t-r)) fun q => force (raw% b+(q-b)) fun P => pick (Nat.ble B S₀) (κ (xx j g b P) (yy j g b P) (xx j g t P) (yy j g t P)) (κ 0 1 0 1))
    (force (pick (Nat.ble 80 h) 745600000000 377600000000) fun c => κ c 0 c 0)
def ceY (_ _ _ _ : Nat) : Bool := true
def cK (x y x' y' : Nat) : Bool := both (Nat.ble y x) (Nat.ble y' x')
def cV (x y x' y' : Nat) : Nat := force (raw% x-y) fun a => raw% a-(a-(x'-y'))
def Sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
theorem tab_eq {f : Nat → Int} {g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i = (g i : Int)) : tabSum f n = (Sm g n : Int) := by
  unfold tabSum
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih fun i hi => h i (by omega)]
    show (Sm g n : Int)+(f n+0) = ((Sm g n+g n : Nat) : Int)
    rw [h n (by omega)]; push_cast; ring
theorem cel_spec {α : Type} {F C i j : Nat} (hi : i ≤ 200) (hj : j < 320) (hF : ∀ n < 59, at' F n = floorH n) (hC : ∀ n < 141, at' C n = ceilH n) :
    ∃ x y x' y' : Nat, (∀ κ : Nat → Nat → Nat → Nat → α, cel F C i j κ = κ x y x' y') ∧ (cK x y x' y' = true → gain i j = min ((x:Int)-y) ((x':Int)-y')) := by
  unfold cel
  simp only [frc]
  by_cases h : 102 ≤ i+j ∧ i+j ≤ 298
  · have hb : both (Nat.ble 102 (Nat.add i j)) (Nat.ble (Nat.add i j) 298) = true := both_iff.mpr ⟨ble_iff.mpr h.1,ble_iff.mpr h.2⟩
    rw [hb]
    generalize hB : Nat.add (at' F (Nat.sub 58 (Nat.sub 58 (Nat.sub (Nat.add i j) 102)))) (Nat.mul 250 (Nat.add i 1)) = B
    generalize ht : Nat.sub (Nat.add S₀ (at' C (Nat.sub (Nat.add (Nat.add i j) 2) 160))) (Nat.mul 250 i) = t
    generalize hg : Nat.mul (gp j) (gp j) = g
    generalize hP : Nat.add (Nat.sub S₀ B) (Nat.sub (Nat.sub t (Nat.sub t (vr j g))) (Nat.sub S₀ B)) = P
    by_cases hS : B ≤ S₀
    · refine ⟨_,_,_,_,fun κ => by rw [ble_iff.mpr hS]; rfl,fun _ => ?_⟩
      have g₁ : coeff j = (g:Int)-1600 := by
        unfold coeff; rw [gp_eq,← hg]; show ((gp j^2 : Nat) : Int)-1600 = ((gp j*gp j : Nat) : Int)-1600; rw [Nat.pow_two]
      have b₁ : bottom i j = ((S₀-B : Nat) : Int)-S₀ := by
        have e : min 58 ((i+j)-102) = 58-(58-((i+j)-102)) := by omega
        have := hF (58-(58-((i+j)-102))) (by omega)
        unfold bottom
        rw [e,← this]
        simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at hB
        show -((at' F (58-(58-((i+j)-102))) : Nat) : Int)-((250*(i+1) : Nat) : Int) = _
        omega
      have t₁ : top i j = (t:Int)-S₀ := by
        have := hC ((i+j+2)-160) (by omega)
        unfold top
        rw [← this]
        simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at ht
        show ((at' C ((i+j+2)-160) : Nat) : Int)-((250*i : Nat) : Int) = _
        unfold S₀ at *
        omega
      have e₁ : edge j = (j:Int)-160 := rfl
      have e₂ : edge (j+1) = (j:Int)-159 := by show ((j+1 : Nat) : Int)-160 = _; push_cast; ring
      have p₁ : vertex i j = (P:Int)-S₀ := by
        unfold vertex
        rw [b₁,t₁,g₁,e₁,e₂,vr_eq hj,← hP]
        simp only [Nat.add_eq,Nat.sub_eq]
        omega
      have r₁ : gain i j = raw i j := by unfold gain; rw [if_neg (by omega)]
      rw [r₁]
      unfold raw
      simp only [g₁,p₁,b₁,t₁,e₁,e₂]
      rw [half_eq,half_eq]
      rfl
    · refine ⟨0,1,0,1,fun κ => by rw [show Nat.ble B S₀ = false from by rw [Bool.eq_false_iff]; exact fun h => hS (ble_iff.mp h)]; rfl,fun h => absurd h (by decide)⟩
  · have hb : both (Nat.ble 102 (Nat.add i j)) (Nat.ble (Nat.add i j) 298) = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h ⟨ble_iff.mp (both_iff.mp h').1,ble_iff.mp (both_iff.mp h').2⟩
    rw [hb]
    refine ⟨_,_,_,_,fun κ => rfl,fun _ => ?_⟩
    unfold gain
    rw [if_pos (by omega),gp_eq,pick_ble]
    split <;> norm_num
def bT (F C D i : Nat) : Bool := both (Nat.ble i 200) (both (all (fun j => cel F C i j cK) 0 320)
  (Nat.ble (raw% 1+4031600000*320000000000) (Sm (fun j => raw% cel F C i j cV*at' D (wp j)) 320)))
theorem bT_ok {F C D i : Nat} (hF : ∀ n < 59, at' F n = floorH n) (hC : ∀ n < 141, at' C n = ceilH n) (hD : ∀ n < 161, at' D n = density n) (h : bT F C D i = true) : bendOk i = true := by
  have h' := both_iff.mp h
  have hi := ble_iff.mp h'.1
  have h₂ := both_iff.mp h'.2
  have hk : ∀ j < 320, 0 ≤ gain i j ∧ max 0 (gain i j) = ((cel F C i j cV : Nat) : Int) := fun j hj => by
    have a := (all_iff _ _ _).mp h₂.1 j hj
    rw [Nat.zero_add] at a
    obtain ⟨x,y,x',y',e,s⟩ := cel_spec (α := Bool) (F := F) (C := C) hi hj hF hC
    obtain ⟨u,v,u',v',e',s'⟩ := cel_spec (α := Nat) (F := F) (C := C) hi hj hF hC
    obtain ⟨p,q,p',q',e₂,_⟩ := cel_spec (α := Nat×Nat×Nat×Nat) (F := F) (C := C) hi hj hF hC
    have hc : cel F C i j (fun a b c d => cK a b c d) = cK x y x' y' := e _
    have key : ∀ {α β : Type} (f : α → β) (κ : Nat → Nat → Nat → Nat → α), f (cel F C i j κ) = cel F C i j (fun a b c d => f (κ a b c d)) := by
      intro α β f κ
      unfold cel
      simp only [frc]
      cases both (Nat.ble 102 (Nat.add i j)) (Nat.ble (Nat.add i j) 298)
      · rfl
      · show f (pick _ _ _) = pick _ _ _
        cases Nat.ble (Nat.add (at' F (Nat.sub 58 (Nat.sub 58 (Nat.sub (Nat.add i j) 102)))) (Nat.mul 250 (Nat.add i 1))) S₀ <;> rfl
    have k₁ : cK u v u' v' = true := by
      have t₁ := key (fun z : Nat×Nat×Nat×Nat => cK z.1 z.2.1 z.2.2.1 z.2.2.2) (fun a b c d => (a,b,c,d))
      have t₂ := key (fun z : Nat×Nat×Nat×Nat => z.1) (fun a b c d => (a,b,c,d))
      have t₃ := key (fun z : Nat×Nat×Nat×Nat => z.2.1) (fun a b c d => (a,b,c,d))
      have t₄ := key (fun z : Nat×Nat×Nat×Nat => z.2.2.1) (fun a b c d => (a,b,c,d))
      have t₅ := key (fun z : Nat×Nat×Nat×Nat => z.2.2.2) (fun a b c d => (a,b,c,d))
      rw [e₂] at t₁ t₂ t₃ t₄ t₅
      rw [e'] at t₂ t₃ t₄ t₅
      (try dsimp only at t₁ t₂ t₃ t₄ t₅)
      rw [t₂,t₃,t₄,t₅] at t₁
      exact t₁.trans a
    have g := s' k₁
    have w := both_iff.mp k₁
    have w₁ := ble_iff.mp w.1
    have w₂ := ble_iff.mp w.2
    rw [e',g]
    unfold cV
    rw [frc]
    simp only [Nat.sub_eq]
    omega
  have hs : tabSum (bendCell i) 320 = (Sm (fun j => Nat.mul (cel F C i j cV) (at' D (wp j))) 320 : Int) := tab_eq 320 fun j hj => by
    unfold bendCell
    have hw : wp j < 161 := by unfold wp; simp only [Nat.add_eq,Nat.sub_eq]; omega
    rw [(hk j hj).2,wp_eq,← hD _ hw]
    show _ = ((_*_ : Nat) : Int)
    push_cast; rfl
  unfold bendOk
  rw [Bool.and_eq_true]
  constructor
  · unfold bendPass
    apply decide_eq_true
    rw [hs]
    have := ble_iff.mp h₂.2
    generalize Sm _ 320 = z at *
    unfold Low.Far.scale
    simp only [Nat.mul_eq,Nat.add_eq] at this
    omega
  · rw [List.all_eq_true]
    intro j hj
    exact decide_eq_true (hk j (List.mem_range.mp hj)).1
def rC (C D i j : Nat) : Nat := force (raw% i+j) fun k => pick (Nat.ble k 298) (raw% Nat.pow (250*i-at' C ((k+2)-160)) 2*at' D (wp j)) 0
def rT (C D i : Nat) : Bool := both (Nat.ble i 200) (Nat.ble (raw% 1+(22000000000000000+2500000000000*(i+1)*(459-i))) (Sm (rC C D i) 320))
theorem rT_ok {C D i : Nat} (hC : ∀ n < 141, at' C n = ceilH n) (hD : ∀ n < 161, at' D n = density n) (h : rT C D i = true) : riskPass i = true := by
  have h' := both_iff.mp h
  have hi := ble_iff.mp h'.1
  have h₂ := ble_iff.mp h'.2
  have hs : tabSum (riskCell i) 320 = (Sm (rC C D i) 320 : Int) := tab_eq 320 fun j hj => by
    unfold riskCell rC
    rw [frc,pick_ble]
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq]
    by_cases hk : i+j ≤ 298
    · have hw : wp j < 161 := by unfold wp; simp only [Nat.add_eq,Nat.sub_eq]; omega
      rw [if_pos (by omega),if_pos hk,wp_eq,← hD _ hw,hC _ (by omega)]
      have : max 0 (Int.ofNat (250*i)-Int.ofNat (ceilH ((i+j+2)-160))) = ((250*i-ceilH ((i+j+2)-160) : Nat) : Int) := by
        show max 0 (((250*i : Nat) : Int)-((ceilH ((i+j+2)-160) : Nat) : Int)) = _
        omega
      rw [this,Nat.cast_mul,Nat.cast_pow]; rfl
    · rw [if_neg (by omega),if_neg hk]; rfl
  unfold riskPass
  apply decide_eq_true
  rw [hs]
  generalize Sm _ 320 = z at *
  unfold riskTarget
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at h₂
  have e : (460:Int)-Int.ofNat (i+1) = ((459-i : Nat) : Int) := by show (460:Int)-((i+1 : Nat) : Int) = _; omega
  rw [e]
  show (22000000000000000:Int)+2500000000000*((i+1 : Nat) : Int)*((459-i : Nat) : Int) < (z:Int)
  have : (1+(22000000000000000+2500000000000*(i+1)*(459-i)) : Nat) ≤ z := h₂
  exact_mod_cast (by omega : (22000000000000000+2500000000000*(i+1)*(459-i) : Nat) < z)
/-- all rows with one set of tables -/
def whole (a b : Nat) : Bool := force (tab floorH 59) fun F => force (tab ceilH 141) fun C => force (tab density 161) fun D =>
  both (both (okT F floorH 59) (both (okT C ceilH 141) (okT D density 161))) (both (all (bT F C D) 0 a) (all (rT C D) a b))
theorem whole_ok {a b : Nat} (h : whole a b = true) : (∀ i < a, bendOk i = true) ∧ ∀ i < b, riskPass (a+i) = true := by
  unfold whole at h
  rw [frc,frc,frc] at h
  have h₁ := both_iff.mp h
  have h₂ := both_iff.mp h₁.1
  have h₃ := both_iff.mp h₂.2
  have h₄ := both_iff.mp h₁.2
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · have := (all_iff _ _ _).mp h₄.1 i hi
    rw [Nat.zero_add] at this
    exact bT_ok (fun n hn => okT_of h₂.1 hn) (fun n hn => okT_of h₃.1 hn) (fun n hn => okT_of h₃.2 hn) this
  · exact rT_ok (fun n hn => okT_of h₃.1 hn) (fun n hn => okT_of h₃.2 hn) ((all_iff _ _ _).mp h₄.2 i hi)
theorem chunk_of {f : Nat → Bool} {s n : Nat} (h : ∀ i, s ≤ i → i < s+n → f i = true) : chunk f s n = true := by
  unfold chunk
  rw [List.all_eq_true]
  intro i hi
  have := List.mem_range.mp hi
  exact h _ (by omega) (by omega)
end
end BW.Far
end

/- Source module: V14SavingNearChoice -/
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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

structure Candidate (T f : ℝ → ℝ) (a q u : ℝ) : Prop where
  chosen : Opt 0.04 f (a+q) u
  spread : 2.55 < u-a
  low : f a+0.032*q^2 ≤ f u+0.04*(u-(a+q))^2
  high : f u+0.04*(u-(a+q))^2 ≤ f a+0.04*q^2
  gap : u-a-rate q*q ≤ u-leftSignal T (a+q)

theorem outercell (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (h : NearConclusion (R (p.fit T)) a L)
    (hc : FirstDeparture (R (p.fit T)) a L q)
    (hu : Opt 0.04 (R (p.fit T)) (a+q) u) (hne : u ≠ leftSignal T (a+q)) :
    Candidate T (R (p.fit T)) a q u := by
  obtain ⟨hl,_,h₁,_,_⟩ := departure_signals ht hk hc
  have hq : q ∈ Icc 0 L := ⟨by linarith only [hc.1.1],hc.1.2⟩
  have hm := h.2.1 q hq _ hl h₁
  have h₂ := h.1 q hq u hu
  have h₃ := departure_bill ht ha h hc q ⟨hq.1,le_rfl⟩ u hu
  have h₄ := hu a
  unfold row at h₃ h₄
  refine ⟨hu,h₂.resolve_left (fun hv => hne (same_small ht ha hr h hq hu hl hv h₁)),
    by linarith only [h₃],by linarith only [h₄],?_⟩
  unfold rate
  split
  · rename_i hq'
    linarith only [hm.2 ⟨by linarith only [hc.1.1],hq'⟩]
  linarith only [hm.1]

def PassOne (T f : ℝ → ℝ) (a q : ℝ) :=
  ∀ u, Candidate T f a q u →
    4.2 < u-leftSignal T (a+q) ∧ 2.30 < q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.85 ∧ f u < 0.27

theorem exit_unique (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (h : NearConclusion (R (p.fit T)) a L) (hL : L ≤ 5.75)
    (hc : FirstDeparture (R (p.fit T)) a L q)
    (hp : PassOne T (R (p.fit T)) a q) :
    let r := a+q
    let f := R (p.fit T)
    Reach T f a q ∧ 4.2 < T r-leftSignal T r ∧ 2.30 < q ∧
      T r-r ∈ Ico (1.9:ℝ) 5.85 ∧ f (T r) < 0.27 ∧
      ∀ u, Opt 0.04 f r u ↔ u=leftSignal T r ∨ u=T r := by
  obtain ⟨hl,hu,h₁,_,h₂⟩ := departure_signals ht hk hc
  have how {w : ℝ} (hw : Opt 0.04 (R (p.fit T)) (a+q) w) (hn : w ≠ leftSignal T (a+q)) :=
    outercell ht hk ha hr h hc hw hn
  obtain ⟨hg,hq,hd,hv⟩ := hp _ (how hu (by linarith only [h₂]))
  refine ⟨keep ht hk ha hr h (by linarith only [hq]) hL hc.1.2 hc.2.2.1 h₁,hg,hq,hd,hv,?_⟩
  intro v
  refine ⟨fun hv' => or_iff_not_imp_left.mpr (fun hn => ?_),?_⟩
  · obtain ⟨_,_,hw,hr'⟩ := hp _ (how hv' hn)
    exact (trace_after_pass ht hk hv' hw.1 hr').1.symm
  rintro (rfl|rfl)
  · exact hl
  · exact hu

end Near
end Wits.Gaussian.V14.Saving
end
end

/- Source module: BWFarRows -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Far
set_option maxRecDepth 25000
set_option Elab.async false
private theorem rows : (∀ i < 36, bendOk i = true) ∧ ∀ i < 66, riskPass (36+i) = true := BW.Far.whole_ok (by decide +kernel)
theorem block0 : chunk bendOk 0 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block1 : chunk bendOk 3 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block2 : chunk bendOk 6 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block3 : chunk bendOk 9 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block4 : chunk bendOk 12 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block5 : chunk bendOk 15 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block6 : chunk bendOk 18 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block7 : chunk bendOk 21 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block8 : chunk bendOk 24 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block9 : chunk bendOk 27 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block10 : chunk bendOk 30 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block11 : chunk bendOk 33 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block12 : chunk riskPass 36 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block13 : chunk riskPass 39 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block14 : chunk riskPass 42 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block15 : chunk riskPass 45 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block16 : chunk riskPass 48 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block17 : chunk riskPass 51 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block18 : chunk riskPass 54 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block19 : chunk riskPass 57 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block20 : chunk riskPass 60 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block21 : chunk riskPass 63 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block22 : chunk riskPass 66 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block23 : chunk riskPass 69 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block24 : chunk riskPass 72 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block25 : chunk riskPass 75 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block26 : chunk riskPass 78 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block27 : chunk riskPass 81 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block28 : chunk riskPass 84 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block29 : chunk riskPass 87 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block30 : chunk riskPass 90 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block31 : chunk riskPass 93 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block32 : chunk riskPass 96 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block33 : chunk riskPass 99 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
end Wits.Gaussian.Local.Low.Far
end

/- Source module: PracFarFrame -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem grid_edge (hz : z ∈ Icc (wall n) (wall (n+1))) :
    40*z ∈ Icc (edge n:ℝ) (edge (n+1):ℝ) := by
  rw [wall_eq,wall_eq]
  exact ⟨mul_le_mul_of_nonneg_left hz.1 (by norm_num),
    mul_le_mul_of_nonneg_left hz.2 (by norm_num)⟩

theorem grid_dist (hz : z ∈ Icc (wall n) (wall (n+1))) : (gap n:ℝ) ≤ |40*z| := by
  obtain ⟨hl,hu⟩ := grid_edge hz
  rw [gap,Nat.cast_min,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]
  by_cases h : 160 ≤ n
  · have he : (0:ℝ) ≤ edge n := by
      exact_mod_cast (show (0:ℤ) ≤ edge n by rw [edge,Int.ofNat_eq_natCast];omega)
    exact min_le_of_left_le (by rwa [abs_of_nonneg he,abs_of_nonneg (he.trans hl)])
  have he : (edge (n+1):ℝ) ≤ 0 := by
    exact_mod_cast (show edge (n+1) ≤ (0:ℤ) by rw [edge,Int.ofNat_eq_natCast];omega)
  exact min_le_of_right_le (by rwa [abs_of_nonpos he,abs_of_nonpos (hu.trans he),neg_le_neg_iff])

theorem grid_coeff (hz : z ∈ Icc (wall n) (wall (n+1))) : (coeff n:ℝ) ≤ 1600*(z^2-1) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (grid_dist hz) 2
  rw [sq_abs] at h
  rw [coeff,Int.ofNat_eq_natCast]
  push_cast
  linarith only [h]

theorem top_bound {h : ℝ → ℝ} (hs : limits h a) (hd : d ∈ Icc (knot i) (knot (i+1)))
    (hz : z ∈ Icc (wall n) (wall (n+1))) (hu : i+n+2 ≤ 300) :
    h (a+(d+z))-a ≤ (ceilH (i+n+2-160):ℝ)/10000 := by
  let m := i+n+2-160
  have h1 : m ≤ 140 := by unfold m;omega
  have h2 : (i:ℝ)+n+2 ≤ m+160 := by
    exact_mod_cast (show i+n+2 ≤ m+160 by unfold m;omega)
  have h3 : d+z ≤ knot m := by
    have h4 := hd.2
    have h5 := hz.2
    unfold knot at h4 ⊢
    unfold wall at h5
    push_cast at h4 h5
    linarith only [h4,h5,h2]
  have h6 : knot m ∈ Icc (0:ℝ) 3.5 := by
    unfold knot
    exact ⟨by positivity,by linarith only [show (m:ℝ) ≤ 140 by exact_mod_cast h1]⟩
  exact (sub_le_sub (hs.1 (add_le_add le_rfl h3)) le_rfl).trans
    ((hs.2.1 _ h6).trans (rise_cost m h1))

theorem field_bounds {h : ℝ → ℝ} (hs : limits h a) (hd : d ∈ Icc (knot i) (knot (i+1)))
    (hz : z ∈ Icc (wall n) (wall (n+1))) (hl : 102 ≤ i+n) (hu : i+n+2 ≤ 300) :
    10000*(h (a+d+z)-(a+d)) ∈ Icc (bottom i n:ℝ) (top i n:ℝ) := by
  have h1 : ((min 58 (i+n-102):ℕ):ℝ)+102 ≤ (i:ℝ)+n :=
    by exact_mod_cast (show min 58 (i+n-102)+102 ≤ i+n by omega)
  have h2 := top_bound hs hd hz hu
  have h3 := low_field hs (min 58 (i+n-102)) (y:=d+z) (by
    have h4 := hd.1
    have h5 := hz.1
    unfold knot at h4
    unfold wall at h5
    linarith only [h1,h4,h5])
  rw [add_assoc]
  have h4 := hd.1
  have h5 := hd.2
  unfold knot at h4 h5
  push_cast at h5
  simp only [mem_Icc,bottom,top,Int.ofNat_eq_natCast,Int.cast_sub,Int.cast_neg,
    Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  constructor <;> linarith only [h2,h3,h4,h5]

end Wits.Gaussian.Local.Low.Far
end
end

/- Source module: PracFarCorner_M -/
@[expose] public section

/-! ### PracFarCorner -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def plane (A P v w : ℝ) :=
  5*(scale:ℝ)+(if 0 ≤ A then A*P*(2*v-P) else A*v^2)-1600000*w*v

theorem cast_plane (A P v w : ℤ) :
    (val A P v w:ℝ) = plane A P v w := by
  unfold val plane
  split <;> rename_i h
  · rw [if_pos (by exact_mod_cast h)];push_cast;rfl
  rw [if_neg (by exact_mod_cast h)];push_cast;rfl

theorem along_z {A P v z₀ z₁ : ℝ} (hz : z ∈ Icc z₀ z₁)
    (h₁ : b ≤ plane A P v z₀) (h₂ : b ≤ plane A P v z₁) : b ≤ plane A P v z := by
  unfold plane at *
  rcases le_total 0 v with h|h
  · linarith only [h₂,mul_le_mul_of_nonneg_right hz.2 h]
  linarith only [h₁,mul_le_mul_of_nonpos_right hz.1 h]

theorem along_v {A P v : ℝ} (hv : v ∈ Icc l u)
    (h₁ : b ≤ plane A P l z) (h₂ : b ≤ plane A P u z) : b ≤ plane A P v z := by
  rcases (hv.1.trans hv.2).eq_or_lt with he|he
  · rwa [le_antisymm (hv.2.trans_eq he.symm) hv.1]
  have h := mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)
  have hf := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hv.2)
  have hg := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hv.1)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  by_cases ha : 0 ≤ A
  · simp only [plane,if_pos ha] at hf hg ⊢
    linarith only [hf,hg]
  simp only [plane,if_neg ha] at hf hg ⊢
  linarith only [hf,hg,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (mul_nonneg (sub_nonneg.mpr he.le) h)]

theorem plane_lower (P : ℝ) {A : ℝ} (ha : A ≤ b) (v w : ℝ) :
    plane A P v w ≤ 5*(scale:ℝ)+b*v^2-1600000*w*v := by
  unfold plane
  split
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg v),mul_nonneg h (sq_nonneg (v-P))]
  exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (sq_nonneg v))) le_rfl

theorem box_floor (i n : ℕ) {v w : ℝ}
    (hv : v ∈ Icc (bottom i n:ℝ) (top i n:ℝ)) (hw : w ∈ Icc (edge n:ℝ) (edge (n+1):ℝ))
    (ha : (coeff n:ℝ) ≤ b) :
    (raw i n:ℝ) ≤ 5*(scale:ℝ)+b*v^2-1600000*w*v := by
  apply le_trans _ (plane_lower (vertex i n) ha _ _)
  apply along_v hv <;> apply along_z hw <;>
    simp only [raw,Int.cast_min,cast_plane] <;>
    first | exact le_trans (min_le_left _ _) (min_le_left _ _) | exact le_trans (min_le_left _ _) (min_le_right _ _) | exact le_trans (min_le_right _ _) (min_le_left _ _) | exact le_trans (min_le_right _ _) (min_le_right _ _)

end Wits.Gaussian.Local.Low.Far
end
end

/-! ### PracFarIntegral -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def GoodCell (f : ℝ → ℝ) (g : ℕ → ℤ) (B : ℝ) (n : ℕ) :=
  ∃ v : ℝ, 0 ≤ v ∧ (∀ z ∈ Icc (wall n) (wall (n+1)), v ≤ f z) ∧
    (g n:ℝ)/B ≤ v*((weight n:ℝ)/10^9)

theorem add_row (g : ℕ → ℤ) (n : ℕ) : tabSum g (n+1) = tabSum g n + g n := by
  simp [tabSum,List.range_succ]

theorem partial_integral {f : ℝ → ℝ} {g : ℕ → ℤ} {B : ℝ}
    (hi : Integrable (fun z => f z * TableBound.bell z))
    (hc : ∀ n < 320, GoodCell f g B n) (hn : n ≤ 320) :
    (tabSum g n:ℝ)/B ≤ ∫ z in (wall 0)..(wall n), f z*TableBound.bell z := by
  induction n with
  | zero => simp [tabSum]
  | succ n ih =>
    rw [add_row,Int.cast_add,add_div,← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=wall n)) hi.intervalIntegrable]
    apply add_le_add (ih (by omega))
    obtain ⟨v,hv,h1,h2⟩ := hc n hn
    have he : wall (n+1)-wall n = 1/40 := by
      unfold wall
      push_cast
      ring
    apply h2.trans
    have hh : v*((weight n:ℝ)/10^9) = ∫ _z in (wall n)..(wall (n+1)), v*(40*((weight n:ℝ)/10^9)) := by
      rw [intervalIntegral.integral_const,he,smul_eq_mul];ring
    rw [hh]
    apply intervalIntegral.integral_mono_on (by linarith only [he])
      intervalIntegrable_const hi.intervalIntegrable
    intro z hz
    exact mul_le_mul (h1 z hz) (weight_floor hn hz) (by positivity) (hv.trans (h1 z hz))

theorem integrate_rows {f : ℝ → ℝ} {g : ℕ → ℤ} {B : ℝ}
    (hi : Integrable f noise) (hc : ∀ n < 320, GoodCell f g B n)
    (ht : ∀ z, 4 ≤ |z| → 0 ≤ f z) :
    (tabSum g 320:ℝ)/B ≤ ∫ z, f z ∂noise := by
  have hI := (Resolution.unit_pdf _).1.mp hi
  rw [(Resolution.unit_pdf _).2]
  apply le_trans (partial_integral hI hc le_rfl)
  rw [show wall 0 = -4 by norm_num [wall],show wall 320 = 4 by norm_num [wall],
    intervalIntegral.integral_of_le (by norm_num),← integral_indicator measurableSet_Ioc]
  apply integral_mono (hI.indicator measurableSet_Ioc) hI
  intro z
  by_cases hz : z ∈ Ioc (-4:ℝ) 4
  · exact le_of_eq (indicator_of_mem hz _)
  rw [indicator_of_notMem hz]
  apply mul_nonneg _ (gaussianPDFReal_nonneg ..)
  apply ht z
  exact le_of_not_gt (fun h => hz ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩)

end Wits.Gaussian.Local.Low.Far
end
end
end

/- Source module: PracFarOutside -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem unrestricted (hc : 0 < c) (hz : z^2 ≤ c*((z^2-1)/2)) (v : ℝ) :
    5-c ≤ 4+bend z v := by
  apply le_of_mul_le_mul_left _ hc
  unfold bend
  linarith only [sq_nonneg (c-z*v),mul_le_mul_of_nonneg_right hz (sq_nonneg v)]

theorem tail_four (hz : 4 ≤ |z|) (v : ℝ) : 0 ≤ 4+bend z v := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hz 2
  rw [sq_abs] at h
  exact le_trans (by norm_num : (0:ℝ) ≤ 5-5) (unrestricted (by norm_num) (by linarith only [h]) v)

theorem outside_slab (hi : i < 36) (hz : z ∈ Icc (wall n) (wall (n+1)))
    (h : i+n < 102 ∨ 300 < i+n+2) (v : ℝ) :
    (gain i n:ℝ) / (scale:ℝ) ≤ 4+bend z v := by
  have hl : 58 ≤ gap n := by
    unfold gap edge
    simp only [Int.ofNat_eq_natCast]
    omega
  have hg := grid_dist hz
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<40)] at hg
  rw [gain,if_pos h]
  split
  · rename_i h80
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith only [hg,show (80:ℝ) ≤ gap n by exact_mod_cast h80] : (2:ℝ) ≤ |z|) 2
    rw [sq_abs] at h2
    apply le_trans _ (unrestricted (c:=2.67) (by norm_num) (by linarith only [h2]) v)
    norm_num [scale]
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.45)
    (by linarith only [hg,show (58:ℝ) ≤ gap n by exact_mod_cast hl] : (1.45:ℝ) ≤ |z|) 2
  rw [sq_abs] at h2
  apply le_trans _ (unrestricted (c:=3.82) (by norm_num) (by linarith only [h2]) v)
  norm_num [scale]

theorem curve_interior {h : ℝ → ℝ} (hs : limits h a) (hi : i < 36)
    (hd : d ∈ Icc (knot i) (knot (i+1))) (hz : z ∈ Icc (wall n) (wall (n+1))) :
    (gain i n:ℝ) / (scale:ℝ) ≤ 4+bend z (h (a+d+z)-(a+d)) := by
  by_cases ho : i+n < 102 ∨ 300 < i+n+2
  · exact outside_slab hi hz ho _
  rw [gain,if_neg ho,div_le_iff₀ (by norm_num [scale])]
  push_neg at ho
  have h0 := box_floor i n (field_bounds hs hd hz ho.1 ho.2) (grid_edge hz) (grid_coeff hz)
  unfold bend
  norm_num only [scale,Int.cast_ofNat] at h0 ⊢
  linarith only [h0]

end Wits.Gaussian.Local.Low.Far
end
end

/- Source module: PracFarAll -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem chunk_iff {s : ℕ} {f : ℕ → Bool} :
    chunk f s n = true ↔ ∀ i, s ≤ i → i < s+n → f i = true := by
  simp only [chunk,List.all_eq_true,List.mem_range]
  constructor
  · intro h i hi hi'
    have hh := h (i-s) (by omega)
    rwa [Nat.add_sub_of_le hi] at hh
  intro h i hi
  exact h _ (by omega) (by omega)

theorem fuse {s : ℕ} {f : ℕ → Bool} (hl : chunk f s m = true) (hr : chunk f (s+m) n = true) :
    chunk f s (m+n) = true := by
  rw [chunk_iff] at *
  intro i hi hu
  by_cases hh : i < s+m
  · exact hl i hi hh
  exact hr i (by omega) (by omega)

theorem all_bend : chunk bendOk 0 36 = true :=
  (fuse (s:=0) (m:=18) (n:=18) (f:=bendOk)
    (fuse (s:=0) (m:=9) (n:=9) (f:=bendOk)
    (fuse (s:=0) (m:=3) (n:=6) (f:=bendOk)
    block0 (fuse (s:=3) (m:=3) (n:=3) (f:=bendOk)
    block1 block2)) (fuse (s:=9) (m:=3) (n:=6) (f:=bendOk)
    block3 (fuse (s:=12) (m:=3) (n:=3) (f:=bendOk)
    block4 block5))) (fuse (s:=18) (m:=9) (n:=9) (f:=bendOk)
    (fuse (s:=18) (m:=3) (n:=6) (f:=bendOk)
    block6 (fuse (s:=21) (m:=3) (n:=3) (f:=bendOk)
    block7 block8)) (fuse (s:=27) (m:=3) (n:=6) (f:=bendOk)
    block9 (fuse (s:=30) (m:=3) (n:=3) (f:=bendOk)
    block10 block11))))

theorem all_risk : chunk riskPass 36 66 = true :=
  (fuse (s:=36) (m:=33) (n:=33) (f:=riskPass)
    (fuse (s:=36) (m:=15) (n:=18) (f:=riskPass)
    (fuse (s:=36) (m:=6) (n:=9) (f:=riskPass)
    (fuse (s:=36) (m:=3) (n:=3) (f:=riskPass)
    block12 block13) (fuse (s:=42) (m:=3) (n:=6) (f:=riskPass)
    block14 (fuse (s:=45) (m:=3) (n:=3) (f:=riskPass)
    block15 block16))) (fuse (s:=51) (m:=9) (n:=9) (f:=riskPass)
    (fuse (s:=51) (m:=3) (n:=6) (f:=riskPass)
    block17 (fuse (s:=54) (m:=3) (n:=3) (f:=riskPass)
    block18 block19)) (fuse (s:=60) (m:=3) (n:=6) (f:=riskPass)
    block20 (fuse (s:=63) (m:=3) (n:=3) (f:=riskPass)
    block21 block22)))) (fuse (s:=69) (m:=15) (n:=18) (f:=riskPass)
    (fuse (s:=69) (m:=6) (n:=9) (f:=riskPass)
    (fuse (s:=69) (m:=3) (n:=3) (f:=riskPass)
    block23 block24) (fuse (s:=75) (m:=3) (n:=6) (f:=riskPass)
    block25 (fuse (s:=78) (m:=3) (n:=3) (f:=riskPass)
    block26 block27))) (fuse (s:=84) (m:=9) (n:=9) (f:=riskPass)
    (fuse (s:=84) (m:=3) (n:=6) (f:=riskPass)
    block28 (fuse (s:=87) (m:=3) (n:=3) (f:=riskPass)
    block29 block30)) (fuse (s:=93) (m:=3) (n:=6) (f:=riskPass)
    block31 (fuse (s:=96) (m:=3) (n:=3) (f:=riskPass)
    block32 block33)))))

theorem pass_bend (hi : i < 36) :
    4031600000*scale < tabSum (bendCell i) 320 ∧ ∀ n < 320, 0 ≤ gain i n := by
  have hh := chunk_iff.mp all_bend i (by omega) hi
  simpa only [bendOk,bendPass,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] using hh

theorem pass_risk (hi : 36 ≤ i) (hu : i < 102) :
    riskTarget i < tabSum (riskCell i) 320 :=
  of_decide_eq_true (chunk_iff.mp all_risk i hi hu)

end Wits.Gaussian.Local.Low.Far
end
end

/- Source module: PracFarCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {h : ℝ → ℝ}

theorem bend_row (hs : limits h a) (hi : i < 36)
    (hd : d ∈ Icc (knot i) (knot (i+1))) (n : ℕ) (hn : n < 320) :
    GoodCell (fun z => 4+bend z (h (a+d+z)-(a+d))) (bendCell i)
      ((scale:ℝ)*10^9) n := by
  have hg := (pass_bend hi).2 n hn
  refine ⟨(gain i n:ℝ)/(scale:ℝ),div_nonneg (by exact_mod_cast hg) (by norm_num [scale]),
    fun z hz => curve_interior hs hi hd hz,?_⟩
  rw [bendCell,max_eq_right hg,Int.cast_mul,Int.ofNat_eq_natCast,Int.cast_natCast]
  exact le_of_eq (by rw [div_mul_div_comm])

theorem risk_row (hs : limits h a) (hd : d ∈ Icc (knot i) (knot (i+1))) (n : ℕ) :
    GoodCell (fun z => (a+d-h (a+d+z))^2) (riskCell i) (10^17) n := by
  by_cases hu : i+n+2 ≤ 300
  · let w := max 0 (Int.ofNat (250*i) - Int.ofNat (ceilH ((i+n+2)-160)))
    refine ⟨((w:ℝ)/10000)^2,sq_nonneg _,?_,?_⟩
    · intro z hz
      unfold w
      rw [Int.cast_max,Int.cast_zero,Int.cast_sub,Int.ofNat_eq_natCast,Int.ofNat_eq_natCast,
        Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
      rcases le_total ((250:ℝ)*i - ceilH (i+n+2-160)) 0 with hw|hw
      · rw [max_eq_left hw,zero_div]
        simpa only [zero_pow (by decide : (2:ℕ)≠0)] using sq_nonneg (a+d-h (a+d+z))
      rw [max_eq_right hw]
      have hin := top_bound hs hd hz hu
      rw [← add_assoc a d z] at hin
      have hl := hd.1
      unfold knot at hl
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hl,hin]) 2
    rw [riskCell,if_pos hu]
    change ((w^2*Int.ofNat (weight n):ℤ):ℝ)/_ ≤ _
    rw [Int.cast_mul,Int.cast_pow,Int.ofNat_eq_natCast,Int.cast_natCast]
    exact le_of_eq (by ring)
  refine ⟨0,le_rfl,fun _ _ => sq_nonneg _,?_⟩
  rw [riskCell,if_neg hu,Int.cast_zero,zero_div,zero_mul]

theorem grid_covered {i n : ℕ} (hd : d ∈ Icc (knot i) (knot (i+n+1))) :
    ∃ j, i ≤ j ∧ j < i+n+1 ∧ d ∈ Icc (knot j) (knot (j+1)) := by
  induction n with
  | zero => exact ⟨i,le_rfl,by omega,hd⟩
  | succ n ih =>
    rcases le_total d (knot (i+n+1)) with hu|hu
    · obtain ⟨j,hg,hk,hc⟩ := ih ⟨hd.1,hu⟩
      exact ⟨j,hg,by omega,hc⟩
    exact ⟨i+n+1,by omega,by omega,hu,hd.2⟩

end Wits.Gaussian.Local.Low.Far
end
end

/- Source module: PracFarInequalities -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {h : ℝ → ℝ} {B : ℝ}
theorem field_curve (hs : limits h a) (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B) (hd : d ∈ Icc (0:ℝ) 0.90) :
    0.0316 < deriv (deriv (R h)) (a+d)/2 := by
  obtain ⟨i,_,hi,hx⟩ := grid_covered (i:=0) (n:=35) (d:=d)
    (by norm_num [knot];constructor <;> linarith only [hd.1,hd.2])
  obtain ⟨hv,hq,hw⟩ := turn_growth hc hb hg (by norm_num : |(1:ℝ)|=1) (a+d)
  have h0 := (avg_const 4).plus (avg_bend hv hq hw)
  have hf := forced hc hs.1 hb hg
  rw [(turn_right_formula hc hf (a+d) 0).2.2,add_zero] at h0
  simp only [turn,one_mul] at h0
  have h1 := integrate_rows h0.1 (bend_row hs hi hx) (fun z hz => tail_four hz _)
  rw [h0.2] at h1
  have h2 : (4031600000:ℝ)*(scale:ℝ) < tabSum (bendCell i) 320 := by
    exact_mod_cast (pass_bend hi).1
  rw [div_le_iff₀ (by norm_num [scale])] at h1
  norm_num only [scale,Int.cast_ofNat] at h1 h2
  linarith only [h1,h2]

theorem right_endpoint (hi : i < 102) (hd : d ∈ Icc (0.90:ℝ) 2.55)
    (hu : d ≤ knot (i+1)) :
    0.22+0.04*d*(11.5-d) ≤ (riskTarget i:ℝ)/10^17 := by
  have h1 : (i:ℝ) ≤ 101 := by exact_mod_cast (show i ≤ 101 by omega)
  have h2 : knot (i+1) ≤ 2.55 := by unfold knot;push_cast;linarith only [h1]
  have h3 := mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hd.2,h2] : 0 ≤ 11.5-d-knot (i+1))
  unfold knot at h3
  unfold riskTarget
  rw [Int.ofNat_eq_natCast]
  push_cast at h3 ⊢
  linarith only [h3]

theorem field_height (hs : limits h a) (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B) (hd : d ∈ Icc (0.90:ℝ) 2.55) :
    0.22+0.04*d*(11.5-d) < R h (a+d) := by
  obtain ⟨i,hl,hi,hx⟩ := grid_covered (i:=36) (n:=65) (d:=d)
    (by norm_num [knot];constructor <;> linarith only [hd.1,hd.2])
  have he := integrate_rows (R_integrable hc hb hg (a+d))
    (fun n _ => risk_row hs hx n) (fun _ _ => sq_nonneg _)
  have h1 : (riskTarget i:ℝ) < tabSum (riskCell i) 320 := by exact_mod_cast pass_risk hl hi
  exact lt_of_le_of_lt (right_endpoint hi hd hx.2)
    (lt_of_lt_of_le (div_lt_div_of_pos_right h1 (by norm_num)) he)

end Wits.Gaussian.Local.Low.Far
end
end

/- Source module: PracFarDone -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem long_rectangle (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hb : 25 ≤ a) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hl : r ≤ a-2.5) (hw : a-T r ≤ 0.46) (hx : Reaches (R (p.fit T)) a)
    (hj : 4.2 ≤ T r-Trace.leftSignal T r) (hu : R (p.fit T) (T r) ≤ 0.24) :
    NearConclusion (R (p.fit T)) a 5.75 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hm := actual_limits ht hs hk hb ha hr hl hw hx hj hu
  have hg := (Remote.canonical_policy ht).recv
  have hh : 0 ≤ 2*p.σ := by have := p.hs;positivity
  apply near_full ht ha hr (by norm_num) le_rfl
  · intro x hxi u ho
    by_contra! hn
    have h1 := field_height hm (post_cont _) hh hg (d:=u-a) ⟨hn.1,hn.2⟩
    rw [add_sub_cancel] at h1
    have h2 := ho a
    unfold row at h2
    linarith only [h1,h2,hr,mul_le_mul_of_nonneg_left hxi.2 (by linarith only [hn.1] : 0 ≤ u-a)]
  · intro x hxi u ho hd
    rcases le_total x 4.55 with hx'|hx'
    · exact (Probe.three_rectangles ht ha hr (L:=4.55) (Or.inl ⟨rfl,rfl⟩)).2.1 x ⟨hxi.1,hx'⟩ u ho hd
    exact ⟨by linarith only [hx',hd],fun h => by linarith only [hx',h.2]⟩
  intro x _ d hd _
  exact (field_curve hm (post_cont _) hh hg (d:=d) ⟨hd.1,hd.2.le⟩).le

theorem lemma_S4_6 (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) :
    (∀ ρ L, LocalBox ρ L → R (p.fit T) a ≤ ρ → NearConclusion (R (p.fit T)) a L) ∧
    (25 ≤ a → R (p.fit T) a ≤ 0.22 →
      (∃ r, r ≤ a-2.5 ∧ a-T r ≤ 0.46 ∧ 4.2 ≤ T r-Trace.leftSignal T r ∧
        R (p.fit T) (T r) ≤ 0.24) →
      Reaches (R (p.fit T)) a → NearConclusion (R (p.fit T)) a 5.75) := by
  refine ⟨fun _ _ hb hr => Probe.three_rectangles ht ha hr hb,?_⟩
  rintro hb hr ⟨r,hl,hw,hj,hu⟩ hx
  exact long_rectangle ht hs hk hb ha hr hl hw hx hj hu

end Wits.Gaussian.Local.Low.Far
end
end

/- Source module: V14SavingNearArtificial_M -/
@[expose] public section

/-! ### V14SavingNearArtificial -/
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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def goal (a ρ : ℝ) :=
  if 25 ≤ a then (5.75:ℝ) else if 0.20 ≤ ρ then 4.55 else if 0.16 ≤ ρ then 4.95 else 5.45

theorem goal_bounds (a ρ : ℝ) : goal a ρ ∈ Icc (4.55:ℝ) 5.75 := by
  unfold goal
  split_ifs <;> norm_num

def LimitTest (T f : ℝ → ℝ) (a : ℝ) := ¬ Reach T f a (goal a (f a))

theorem find_exit (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (h : IncomingData T (R (p.fit T)) r a)
    (hn : LimitTest T (R (p.fit T)) a) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q := by
  let f := R (p.fit T)
  let L₀ := goal a (f a)
  have he := Far.lemma_S4_6 ht hs hk h.center
  have hl : 4.55 ≤ L₀ := (goal_bounds a (f a)).1
  have hu : L₀ ≤ 5.75 := (goal_bounds a (f a)).2
  have hm := (Remote.canonical_policy ht).opt
  rw [hk] at hm
  have ho (x : ℝ) : Opt 0.04 f x (leftSignal T x) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      ((mono_choice (by norm_num : (0:ℝ)<0.04) hm).tendsto_nhdsLT x) (.of_forall hm)
  have h₁ : (∃ L q, 1.2 < q ∧ q < L ∧ L ≤ L₀ ∧
      NearConclusion f a L ∧ FirstDeparture f a L q) ∨ NearConclusion f a L₀ := by
    have hv : f a < 0.22 := h.risk
    by_cases hb : 25 ≤ a
    · have hb' : L₀ = 5.75 := if_pos hb
      by_cases hx : Reaches f a
      · right
        rw [hb']
        have h₂ : 2.5 ≤ a-r := by simpa only [minLength,if_neg (not_lt.mpr hb)] using h.length.1
        exact he.2 hb hv.le ⟨r,by linarith only [h₂],h.offset.2.le,h.jump.le,h.traceRisk.le⟩ hx
      have hz : NearConclusion f a 4.55 := he.1 0.22 4.55 (.inl ⟨rfl,rfl⟩) hv.le
      left
      rcases hz.2.2.2.2 with hf|⟨q,hc,_⟩
      · exact (hx ⟨_,ho _,by linarith only [hf 4.55 ⟨by norm_num,le_rfl⟩ _ (ho _)]⟩).elim
      have hlt : q < 4.55 := by
        refine lt_of_le_of_ne hc.1.2 ?_
        intro heq
        subst q
        obtain ⟨v,_,ho',_,hl',_⟩ := hc.2.1
        exact hx ⟨v,ho',by linarith only [hl']⟩
      exact ⟨4.55,q,by linarith only [hc.1.1],hlt,hl,hz,hc⟩
    right
    unfold L₀ goal
    rw [if_neg hb]
    split
    · exact he.1 0.22 4.55 (.inl ⟨rfl,rfl⟩) hv.le
    rename_i hh
    split
    · exact he.1 0.20 4.95 (.inr (.inl ⟨rfl,rfl⟩)) (le_of_not_ge hh)
    rename_i hg
    exact he.1 0.16 5.45 (.inr (.inr ⟨rfl,rfl⟩)) (le_of_not_ge hg)
  rcases h₁ with hp|hp
  · exact hp
  rcases hp.2.2.2.2 with hb|⟨q,hc,_⟩
  · exact (hn (keep ht hk h.center h.risk.le hp (by linarith only [hl]) hu le_rfl
      (fun x hx => hb x (Ico_subset_Icc_self hx)) (hb L₀ ⟨by linarith only [hl],le_rfl⟩ _ (ho _)))).elim
  have hlt : q < L₀ := by
    refine lt_of_le_of_ne hc.1.2 ?_
    intro heq
    subst q
    exact hn (keep ht hk h.center h.risk.le hp (by linarith only [hl]) hu le_rfl hc.2.2.1
      (departure_signals ht hk hc).2.2.1)
  exact ⟨L₀,q,by linarith only [hc.1.1],hlt,le_rfl,hp,hc⟩

end Near
end Wits.Gaussian.V14.Saving
end
end

/-! ### V14SavingNearNext -/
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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

theorem carry (h : LastPass T f r) (hd : T r-r ∈ Ico (1.9:ℝ) 5.85)
    (hp : TraceProfile f r (T r) b 0.074 0.080) (hw : b-T r < 0.396)
    (hg : 4.2 < T r-leftSignal T r) (hb : 10.134 < b) :
    IncomingData T f r b ∧ (25 ≤ b → 2.5 ≤ T r-r) := by
  obtain ⟨hv,hl,h₂⟩ := bounds_after h hd hp
  obtain ⟨hc,hu,ht,hf,hg₁,hg₂,ho,hA,hB⟩ := hp
  have hs : 0.074 ≤ boundSlope b := by unfold boundSlope;split <;> norm_num
  refine ⟨⟨hc,hb,hl,hg,by linarith only [h.price],hv,
    ⟨by linarith only [ht],by linarith only [hw]⟩,0.080,hc,hu,ht,hf,hg₁,hg₂,ho,?_,hB⟩,h₂⟩
  intro x hx
  obtain ⟨h₁,h₂',h₃⟩ := hA x hx
  exact ⟨h₁,h₂',h₃.trans_le hs⟩

theorem consecutive (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a)
    (hout : Reach T (R (p.fit T)) a q)
    (hin : IncomingData T (R (p.fit T)) (a+q) b) :
    4.2 < b-a ∧ Geo.Next (R (p.fit T)) a b := by
  have h₀ : 0 < q := by linarith only [hout.lower]
  have h₁ := (hout.slab q ⟨h₀.le,le_rfl⟩).2.1
  rw [sideValue,if_pos rfl] at h₁
  have h₂ : 4.2 < b-a := by linarith only [hin.offset.1,hin.jump,h₁]
  refine ⟨h₂,ha,hin.center,by linarith only [h₂],?_⟩
  intro x hx hax
  have hu := Geo.own ht hk hx
  rcases lt_trichotomy x (a+q) with hd|hd|hd
  · have hv := (hout.slab (x-a) ⟨by linarith,by linarith⟩).2.2.2.1
    rw [sideValue,if_neg (by linarith : x-a ≠ q),add_sub_cancel,hu.1] at hv
    linarith only [hv,hax]
  · subst x
    have hv := (hout.slab q ⟨h₀.le,le_rfl⟩).1
    rw [sideValue,if_pos rfl] at hv
    linarith only [hu.2.2 _ hv,hu.1,hin.jump]
  · by_contra! h
    obtain ⟨_,_,_,_,_,_,_,ho,_⟩ := hin.profile
    have hv := (ho x ⟨hd,h.le⟩).2 x hu.2.1
    have he := same_center (actual ht) hin.center hv hx (mem_connectedComponentIn hx.1)
    exact h.ne he

theorem one_cut (hou : Reach T f a q) (hin : IncomingData T f (a+q) b)
    (hc : ∀ u, Opt 0.04 f (a+q) u ↔ u=leftSignal T (a+q) ∨ u=T (a+q)) :
    ∀ y ∈ Icc a b, Tie f y ↔ y=a+q := by
  intro y hy
  constructor
  · rintro ⟨u,v,huv,h₁,h₂⟩
    rcases lt_trichotomy y (a+q) with he|he|he
    · have h₃ : y-a ∈ Ico 0 q := ⟨by linarith only [hy.1],by linarith only [he]⟩
      have h₄ := hou.unique _ h₃
      rw [add_sub_cancel] at h₄
      exact (huv.ne ((h₄ u h₁).trans (h₄ v h₂).symm)).elim
    · exact he
    · obtain ⟨_,_,_,_,_,_,_,ho,_⟩ := hin.profile
      exact (huv.ne ((ho y ⟨he,hy.2⟩).1.unique h₁ h₂)).elim
  rintro rfl
  exact ⟨_,_,(by linarith only [hin.jump] : leftSignal T (a+q) < T (a+q)),
    (hc _).mpr (.inl rfl),(hc _).mpr (.inr rfl)⟩

end Near
end Wits.Gaussian.V14.Saving
end
end
end

/- Source module: V14SavingNearStep -/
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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def JoinTwo (T f : ℝ → ℝ) (r : ℝ) :=
  r ∈ Icc (12.4:ℝ) 72 → T r-r ∈ Icc (1.5:ℝ) 6.1 →
    f (T r) ≤ 0.24 → 4.2 ≤ T r-leftSignal T r → Incoming.Joins T f r 0.074 0.080 0.396

structure ExteriorTests (T f : ℝ → ℝ) (r a : ℝ) : Prop where
  cap : LimitTest T f a
  reject : ∀ L q, 1.2 < q → q < L → L ≤ goal a (f a) →
    NearConclusion f a L → FirstDeparture f a L q → PassOne T f a q
  improve : ∀ L q, 1.2 < q → q < L → L ≤ goal a (f a) →
    NearConclusion f a L → FirstDeparture f a L q → PassOne T f a q →
    IncomingData T f r a → LastPass T f (a+q)

structure Step (T f : ℝ → ℝ) (a q b : ℝ) : Prop where
  next : Geo.Next f a b
  growth : 4.2 < b-a
  reached : Reach T f a q
  advance : q ∈ Ioo (2.30:ℝ) 5.75
  displacement : T (a+q)-(a+q) ∈ Ico (1.9:ℝ) 5.85
  beyond : 25 ≤ b → 2.5 ≤ T (a+q)-(a+q)
  nextRisk : f (T (a+q)) < 0.22
  incoming : IncomingData T f (a+q) b
  ties : ∀ u, Opt 0.04 f (a+q) u ↔ u=leftSignal T (a+q) ∨ u=T (a+q)
  unique : ∀ y ∈ Icc a b, Tie f y ↔ y=a+q

theorem propagate (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (ha : a ≤ 41) (hi : IncomingData T (R (p.fit T)) r a)
    (h : ExteriorTests T (R (p.fit T)) r a) :
    ∃ q b, Step T (R (p.fit T)) a q b := by
  obtain ⟨L,q,hq,hq',hm,h₁,h₂⟩ := find_exit ht hs hk hi h.cap
  have hp := h.reject L q hq hq' hm h₁ h₂
  have hL := hm.trans (goal_bounds a _).2
  obtain ⟨hz,hg,hw,hd,_,hn⟩ := exit_unique ht hk hi.center hi.risk.le h₁ hL h₂ hp
  have hy := h.improve L q hq hq' hm h₁ h₂ hp hi
  obtain ⟨b,hb,hprof,_⟩ := hj (a+q)
    ⟨by linarith only [hi.first,hw],by linarith only [ha,hq',hL]⟩
    ⟨by linarith only [hd.1],by linarith only [hd.2]⟩ (by linarith only [hy.price]) hg.le
  have h₀ : 10.134 < b := by linarith only [hi.first,hq,hd.1,hprof.2.2.1]
  obtain ⟨hi',hD⟩ := carry hy hd hprof hb hg h₀
  obtain ⟨h₃,h₄⟩ := consecutive ht hk hi.center hz hi'
  exact ⟨q,b,h₄,h₃,hz,⟨hw,hq'.trans_le hL⟩,hd,hD,hy.price,hi',hn,one_cut hz hi' hn⟩

theorem no_skip (h : Step T f a q b) (hc : Center f x) (hx : a < x) : b ≤ x :=
  h.next.2.2.2 x hc hx

theorem step_unique {q' : ℝ} (h : Step T f a q b) (h' : Step T f a q' c) :
    b=c ∧ q=q' := by
  have hb := Geo.next_unique h.next h'.next
  subst c
  have hy : a+q ∈ Icc a b := by
    constructor
    · linarith only [h.advance.1]
    linarith only [h.incoming.length.1,(limits b).1]
  have eq' := (h'.unique _ hy).mp ((h.unique _ hy).mpr rfl)
  exact ⟨rfl,by linarith only [eq']⟩

end Near
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingNearInduction -/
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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def Advances (T f : ℝ → ℝ) :=
  ∀ r a, IncomingData T f r a → a ≤ 41 → ∃ q b, Step T f a q b

theorem using_checks (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (hn : ∀ r a, IncomingData T (R (p.fit T)) r a → a ≤ 41 →
      ExteriorTests T (R (p.fit T)) r a) : Advances T (R (p.fit T)) :=
  fun r a hi ha => propagate ht hs hk hj ha hi (hn r a hi ha)

inductive Chain (T f : ℝ → ℝ) : ℕ → ℝ → ℝ → Prop
| start (a : ℝ) : Chain T f 0 a a
| add {n : ℕ} {a q b c : ℝ} : Step T f a q b → Chain T f n b c → Chain T f (n+1) a c

theorem chain_gain {n : ℕ} (h : Chain T f n a b) : a + 4.2*n ≤ b := by
  induction h with
  | start => simp
  | add hs _ ih =>
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hs.growth,ih]

theorem through {n : ℕ} (h : Advances T f) (ha : IncomingData T f r a)
    (hd : 41 < a+4.2*n) :
    ∃ k ≤ n, ∃ b, Chain T f k a b ∧ 41 < b := by
  induction n generalizing r a with
  | zero =>
    exact ⟨0,le_rfl,a,.start a,by simpa using hd⟩
  | succ n ih =>
    rcases lt_or_ge 41 a with hv|hv
    · exact ⟨0,Nat.zero_le _,a,.start a,hv⟩
    obtain ⟨q,b,hb⟩ := h r a ha hv
    rw [Nat.cast_succ] at hd
    obtain ⟨k,hn,c,hc,he⟩ := ih hb.incoming (by linarith only [hd,hb.growth])
    exact ⟨k+1,Nat.succ_le_succ hn,c,.add hb hc,he⟩

theorem reaches_41 (h : Advances T f) (ha : IncomingData T f r a) :
    ∃ k ≤ 8, ∃ b, Chain T f k a b ∧ 41 < b :=
  through h ha (by norm_num; linarith only [ha.first])

theorem each_center {n : ℕ} (h : Chain T f n a b)
    (hc : Center f x) (ha : a ≤ x) (hb : x < b) : ∃ q y, Step T f x q y := by
  induction h with
  | start => exact (not_lt_of_ge ha hb).elim
  | @add n a q b c hs _ ih =>
    rcases ha.eq_or_lt with he|he
    · subst x
      exact ⟨q,b,hs⟩
    exact ih (no_skip hs hc he) hb

theorem all_after (h : Advances T f) (ha : IncomingData T f r a)
    (hc : Center f x) (hx : x ∈ Icc a 41) :
    ∃! z : ℝ × ℝ, Step T f x z.1 z.2 := by
  obtain ⟨_,_,b,chain,hb⟩ := reaches_41 h ha
  obtain ⟨q,y,hy⟩ := each_center chain hc hx.1 (hx.2.trans_lt hb)
  refine ⟨(q,y),hy,?_⟩
  rintro ⟨v,w⟩ hw
  obtain ⟨rfl,rfl⟩ := step_unique hw hy
  rfl

end Near
end Wits.Gaussian.V14.Saving
end
end
