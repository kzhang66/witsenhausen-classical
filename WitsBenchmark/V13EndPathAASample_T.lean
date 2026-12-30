/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathZRealRule
public import WitsBenchmark.V13EndPathWMeasures
public import WitsBenchmark.V13EndPathWResponse
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V11WeightedNoise_T
public import WitsBenchmark.V13EndPathXFast
public import WitsBenchmark.PracRuleNode
public import WitsBenchmark.PracRuleWeights
public import WitsBenchmark.PracPrimitive


public import WitsBenchmark.V13EndPathYTight
public import WitsBenchmark.V13EndPathYGaussianTail

public import WitsBenchmark.V13EndPathWRefit





/- Source module: V13EndPathWRowControl -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

def rowPart (force : Bool) (h : ℝ → ℝ) (u y : ℝ) :=
  (if force then forceFactor u y (h y) else lossFactor u (h y))*gauss (y-u)
def row0 (force : Bool) (h : ℝ → ℝ) (x u : ℝ) :=
  if force then rowSlope 0.04 h x u else rowPrice 0.04 h x u
def shortRow (force : Bool) (h : ℝ → ℝ) (x u : ℝ) :=
  0.04*(if force then u-x else (u-x)^2) + ∫ y in (-60:ℝ)..60, rowPart force h u y

theorem real_row (force : Bool) (h : ℝ → ℝ) (x u : ℝ) :
    row0 force h x u = 0.04*(if force then u-x else (u-x)^2) + ∫ y, rowPart force h u y := by
  cases force <;> rfl

theorem part_cast (force : Bool) (h : ℝ → ℝ) (u y : ℝ) :
    (rowPart force h u y:ℂ) = integrandC force h u y := by
  rw [integrandC,←Complex.ofReal_sub y u,real_phi]
  unfold rowPart
  cases force <;> simp [integrandFactor,forceFactor,lossFactor]

theorem real_major (force : Bool) (hh : |h y| ≤ 45) (hu : |u| ≤ 45) :
    |rowPart force h u y| ≤ gauss (y-u)*8200+gauss (y-u)*(y-u)^2*1050 := by
  have he := (abs_sub _ _).trans ((add_le_add hu hh).trans (by norm_num : (45:ℝ)+45≤90))
  have hb : |if force then forceFactor u y (h y) else lossFactor u (h y)| ≤
      8200+(y-u)^2*1050 := by
    split
    · rw [forceFactor,abs_mul]
      refine (mul_le_mul he (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
      rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hx : |y-u| ≤ 1+(y-u)^2/4 := by
        nlinarith [sq_nonneg (|y-u|-2),sq_abs (y-u)]
      linarith [mul_le_mul he hx (abs_nonneg _) (by norm_num),sq_nonneg (y-u)]
    · rw [lossFactor,abs_pow]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) he 2,sq_nonneg (y-u)]
  rw [rowPart,abs_mul,abs_of_pos (bell_positive (y-u))]
  exact (mul_le_mul_of_nonneg_right hb (bell_positive _).le).trans_eq (by ring)

def realBase (u y : ℝ) :=
  gauss (y-u)*8200+gauss (y-u)*(y-u)^2*1050

theorem real_base_integral (u : ℝ) :
    Integrable (realBase u) ∧ (∫ y, realBase u y) = 9250 := by
  have hp : Integrable (fun y => gauss (y-u)) := by
    simp_rw [gauss_eq]
    exact integrable_gaussianPDFReal _ _
  have hm : Integrable (fun y => gauss (y-u)*(y-u)^2) :=
    shift_integrable u (Growth.id.sub (Growth.con u)).sq
  have h₁ : (∫ y, gauss (y-u)) = 1 := by
    simp_rw [gauss_eq]
    exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  have h₂ : (∫ y, gauss (y-u)*(y-u)^2) = 1 := by
    rw [integral_sub_right_eq_self (fun y => gauss y*y^2) u]
    have he := unit_second.2
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at he
    simp only [smul_eq_mul,←gauss_eq,sub_zero] at he
    exact he
  refine ⟨(hp.mul_const _).add (hm.mul_const _),?_⟩
  unfold realBase
  rw [integral_add (hp.mul_const _) (hm.mul_const _),integral_mul_const,
    integral_mul_const,h₁,h₂]
  norm_num

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAMachin -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def d430 : ℕ := 2^430
def c430 : ℕ := 1106135170572500695891942218396651242823468309379380347383926950216250597869443342636461845530322797379299938479018464551288855599
def rad430 : ℝ := 20/(257*5^257)
def pi430 : ℝ := 16*angle 128 (1/5)-4*angle 128 (1/239)

theorem angle128 (hx : 0 ≤ x) :
    angle 128 x ≤ Real.arctan x ∧ Real.arctan x ≤ angle 128 x + x^257/257 := by
  constructor
  · have he := diff_estimate (f:=fun x => Real.arctan x-angle 128 x)
      (fun x => (Real.hasDerivAt_arctan x).sub (angle_deriv 128 x)) (by
        intro t _
        apply sub_nonneg.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        norm_num
        positivity) hx
    simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he
  have he := diff_estimate (f:=fun x => angle 129 x-Real.arctan x)
    (fun x => (angle_deriv 129 x).sub (Real.hasDerivAt_arctan x)) (by
      intro t _
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num
      positivity) hx
  have h : Real.arctan x ≤ angle 129 x := by
    simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he
  rw [show 129=128+1 by rfl,angle] at h
  norm_num at h
  exact h

set_option exponentiation.threshold 1000 in
theorem pi430_bounds : pi430-rad430 ≤ Real.pi ∧ Real.pi ≤ pi430+rad430 := by
  obtain ⟨hl,hu⟩ := angle128 (by norm_num : (0:ℝ) ≤ 1/5)
  obtain ⟨ll,lu⟩ := angle128 (by norm_num : (0:ℝ) ≤ 1/239)
  rw [four_angles,pi430,rad430]
  constructor <;> linarith only [hl,hu,ll,lu]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAAt5_M -/
@[expose] public section

/-! ### V13EndPathAAAt5 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem atan430_5 : angle 128 (1/5) = 8883029244805039525045318170017284014440053017250095988280933871895530391506907009036690980113776544343687702817048588840340897428807540342620176154505738335514881835504811123236585624879872374815161495575602432369603534246979383906097924307832162423320813857557796926150958376758912/45001160368351646774679427163824124784272535018295292263801681729737940605195908098965532765595842281134783188643961930559125677283682752148678609351315867637333441679089513053050868383900228175677634334721631175816568698087147469853979480313398153779047561329207383096218109130859375 := by
  norm_num [angle]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathAAAt239 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem atan430_239 : angle 128 (1/239) = 3535729409064508329100273576219552462003016544547519917737538144537492496405228235360563968528633457292164819473730835877359798096568174316551232991160304350817607038634520196362483908895234534742526547154427200995487219908797642979451072535094023363085879742105654401014094515647441942118882080693744934228446291262730478354718570032492827053100727262557106266268957376769403723177709625999812389688664113570261489723975749786630058891029042066880107814128680732525090712808323530863717394851370599069753754680378259862225800634612669009748282366736149782358416316637158152676435478457820603459088353431131337864682832441094932335173629545801437714981727026532623589727168263524530358750984515853188075192192/845044260025696195822906888767702786640137319779881882594535137602742405920566747643856174468805269131638262409095004242031250103291218050634861473391695484943923539394818271524190242475106433058450760241654533829283530901053420411617622403020419295784213982915671278226424724552172603749439357276614924674301819455922548776712452541328653740714393966343754971862469046136768930450309987621675265620436262204418918153873397622019268588923754899936223783742055699071893191376460807461755956988524174374425729507650180422381059571613466524632374781352162071159742987638408824948816674773740206520951648692251071584859622270220577122247503881142491889120503462350785601770937005289999920100361220986775084522897875 := by
  norm_num [angle]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathAAFixed -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def eps430 : ℝ := 1/(d430:ℝ)
def val430 (j : ℤ) : ℝ := (j:ℝ)/d430
def sf430 (x : ℝ) := ⌊x*d430⌋
def prod430 (j k : ℤ) := j*k/(d430:ℤ)

theorem d430_pos : (0:ℝ) < d430 := by norm_num [d430]
theorem eps430_pos : 0 < eps430 := one_div_pos.mpr d430_pos
set_option exponentiation.threshold 2000 in
theorem eps430_tiny : eps430 < 1/10^129 := by
  have h : ((10^129:ℕ):ℝ) < ((2^430:ℕ):ℝ) := Nat.cast_lt.mpr (by decide +kernel)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  change 1/((2^430:ℕ):ℝ) < 1/10^129
  exact one_div_lt_one_div_of_lt (by positivity) h
theorem val430_d : val430 d430 = 1 := by
  rw [val430,Int.cast_natCast,div_self d430_pos.ne']

theorem phase_round (x : ℝ) :
    val430 (sf430 x) ≤ x ∧ x < val430 (sf430 x)+eps430 := by
  unfold val430 sf430 eps430
  rw [←add_div,div_le_iff₀ d430_pos,lt_div_iff₀ d430_pos]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem phase_width (x : ℝ) : |val430 (sf430 x)-x| ≤ eps430 := by
  have hh := phase_round x
  rw [abs_le];constructor <;> linarith only [hh.1,hh.2,eps430_pos]

theorem phase_floor_I (hx : x ∈ Icc (0:ℝ) 1) : val430 (sf430 x) ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr
    (mul_nonneg hx.1 d430_pos.le))) d430_pos.le, (phase_round x).1.trans hx.2⟩

theorem prod430_eq (j k : ℤ) : prod430 j k = sf430 (val430 j*val430 k) := by
  have hs := d430_pos
  have he : val430 j*val430 k*d430= ((j*k:ℤ):ℝ)/((d430:ℤ):ℝ) := by
    unfold val430
    push_cast
    field_simp
  rw [sf430,he,floor_divided (by norm_num [d430] : (0:ℤ)<d430),prod430]

theorem unit_product (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*b ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ha.1 hb.1,mul_le_one₀ ha.2 hb.1 hb.2⟩

theorem product_gap (ha : a ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (b x : ℝ) :
    |a*b-x*y| ≤ |b-y|+|a-x| := by
  refine (abs_sub_le _ (a*y) _).trans ?_
  rw [←mul_sub,←sub_mul,abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hy.1]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha.2)
    (mul_le_of_le_one_right (abs_nonneg _) hy.2)

theorem prod430_bound {j k : ℤ} (hj : val430 j ∈ Icc (0:ℝ) 1)
    (hk : val430 k ∈ Icc (0:ℝ) 1) (x : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    val430 (prod430 j k) ∈ Icc (0:ℝ) 1 ∧
    |val430 (prod430 j k)-x*y| ≤ eps430+ (|val430 k-y|+|val430 j-x|) := by
  rw [prod430_eq]
  exact ⟨phase_floor_I (unit_product hj hk),(abs_sub_le _ (val430 j*val430 k) _).trans
    (add_le_add (phase_width _) (product_gap hj hy _ _))⟩

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathAAStageBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem phase_argument (hx : x ∈ Icc (-100:ℝ) 0) :
    val430 (sf430 (x/1024)) ∈ Icc (-0.098:ℝ) 0 ∧ x/1024 ∈ Icc (-0.098:ℝ) 0 := by
  obtain ⟨hl,hu⟩ := phase_round (x/1024)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hl,hu,eps430_tiny,hx.1,hx.2]

theorem stage_interval (ha : a ∈ Icc (-0.098:ℝ) 0) (hu : u ∈ Icc (0:ℝ) 1) (hr : 1 ≤ r) :
    a*u/r ∈ Icc (-0.098:ℝ) 0 := by
  have hp : 0 < r := by linarith
  refine ⟨(le_div_iff₀ hp).mpr ?_,div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg ha.2 hu.1) hp.le⟩
  exact (mul_le_mul_of_nonpos_left hr (by norm_num : (-0.098:ℝ) ≤ 0)).trans
    ((mul_le_mul_of_nonpos_left hu.2 (by norm_num : (-0.098:ℝ) ≤ 0)).trans
      (mul_le_mul_of_nonneg_right ha.1 hu.1))

theorem stage_gap (ha : a ∈ Icc (-0.098:ℝ) 0) (hy : y ∈ Icc (0:ℝ) 1)
    (hax : |a-x| ≤ eps430) (huy : |u-y| ≤ 3*eps430) (hr : 1 ≤ r) :
    |val430 (sf430 (a*u/r))-y*x/r| ≤ 3*eps430 := by
  refine (abs_sub_le _ (a*u/r) _).trans ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←sub_div,abs_div,abs_of_pos (by linarith : 0 < r)]
  have h1 : |a| ≤ 0.098 := abs_le.mpr ⟨ha.1,ha.2.trans (by norm_num)⟩
  have h2 : |y| ≤ 1 := by rw [abs_of_nonneg hy.1];exact hy.2
  have h3 : |a*u-y*x| ≤ 0.098*(3*eps430)+eps430 := by
    rw [mul_comm y x]
    refine (abs_sub_le _ (a*y) _).trans ?_
    rw [←mul_sub,←sub_mul,abs_mul,abs_mul]
    exact add_le_add (mul_le_mul h1 huy (abs_nonneg _) (by norm_num))
      ((mul_le_of_le_one_right (abs_nonneg _) h2).trans hax)
  have hh := (div_le_self (abs_nonneg (a*u-y*x)) hr).trans h3
  linarith only [hh,eps430_pos]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAHorner -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

open Local.Numbers (partialSum tailValue next_value)

def phaseStage (a : ℤ) : ℕ → ℤ
  | 0 => d430
  | j+1 => d430 + a*phaseStage a j/(((82-j:ℕ):ℤ)*(d430:ℤ))

def exactStage (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => 1+exactStage x j*x/((82-j:ℕ):ℝ)

theorem phaseStage_identity (x : ℝ) (j n : ℕ) (he : n+j=82) :
    tailValue x n (exactStage x j) = tailValue x 82 1 := by
  induction j generalizing n with
  | zero => rw [show n=82 by omega,exactStage]
  | succ j ih =>
    rw [exactStage,show 82-j=n+1 by omega,←next_value]
    exact ih _ (by omega)

theorem phaseStage_exact (x : ℝ) : exactStage x 82 = partialExp x 83 := by
  have ht := phaseStage_identity x 82 0 rfl
  simp only [tailValue,partialSum,Finset.range_zero,Finset.sum_empty,Nat.factorial_zero,
    Nat.cast_one,pow_zero,div_one,one_mul,zero_add,mul_one] at ht
  rw [ht,partialExp,show 83=82+1 by rfl,Finset.sum_range_succ _ 82]

theorem phaseStage_step (a : ℤ) (j : ℕ) (hj : j < 82) :
    val430 (phaseStage a (j+1)) =
      1+val430 (sf430 (val430 a*val430 (phaseStage a j)/((82-j:ℕ):ℝ))) := by
  have hs := d430_pos
  have hn : 0 < (82-j:ℕ) := by omega
  have hb : (0:ℤ) < ((82-j:ℕ):ℤ)*(d430:ℤ) := by
    have : (0:ℤ) < d430 := by norm_num [d430]
    exact mul_pos (by exact_mod_cast hn) this
  have he : val430 a*val430 (phaseStage a j)/((82-j:ℕ):ℝ)*d430 =
      ((a*phaseStage a j:ℤ):ℝ)/((((82-j:ℕ):ℤ)*(d430:ℤ):ℤ):ℝ) := by
    unfold val430
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    field_simp
  rw [phaseStage,sf430,he,floor_divided hb,val430,Int.cast_add,add_div,Int.cast_natCast,
    div_self hs.ne',val430]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAANormal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def radicand430 : ℝ := (d430:ℝ)^2/(2*(pi430+rad430))
def normalizer430 := Nat.sqrt ⌊radicand430⌋₊

set_option exponentiation.threshold 1000 in
theorem phase_radicand :
    (c430:ℝ)^2 ≤ radicand430 ∧ radicand430 < ((c430:ℝ)+1)^2 ∧
    (d430:ℝ)^2 < ((c430:ℝ)+2)^2*(2*(pi430-rad430)) := by
  norm_num [radicand430,pi430,rad430,atan430_5,atan430_239,d430,c430]

theorem normalizer430_eq : normalizer430 = c430 := by
  obtain ⟨hl,hu,_⟩ := phase_radicand
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [normalizer430,Nat.sqrt_lt,Nat.floor_lt ((sq_nonneg _).trans hl)]
    simpa only [Nat.cast_mul,Nat.cast_succ,pow_two] using hu
  rw [normalizer430,←not_lt,Nat.sqrt_lt,not_lt]
  exact Nat.le_floor (by simpa only [Nat.cast_mul,pow_two] using hl)

theorem normalizer430_bounds :
    (c430:ℝ) ≤ d430*unitFactor ∧ (d430:ℝ)*unitFactor ≤ c430+2 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hu := Real.pi_pos.trans_le pi430_bounds.2
  have hr := phase_radicand
  rw [unitFactor,← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hp]
    apply le_of_sq_le_sq _ d430_pos.le
    rw [mul_pow,hs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pi430_bounds.2 (by norm_num))
      (sq_nonneg _)).trans ((le_div_iff₀ (by positivity : 0 < 2*(pi430+rad430))).mp hr.1)
  rw [div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs]
  exact hr.2.2.le.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left pi430_bounds.1 (by norm_num)) (sq_nonneg _))

set_option exponentiation.threshold 1000 in
theorem phase_constant : val430 normalizer430 ∈ Icc (0:ℝ) 1 ∧
    |val430 normalizer430-unitFactor| ≤ 2*eps430 := by
  rw [normalizer430_eq]
  obtain ⟨hl,hu⟩ := normalizer430_bounds
  have hh : val430 c430 ≤ unitFactor := by
    rw [val430,div_le_iff₀ d430_pos,mul_comm]
    exact hl
  refine ⟨⟨by norm_num [val430,d430,c430],hh.trans (by linarith only [normal_hull.2])⟩,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub,sub_le_iff_le_add,val430,eps430,
    ← mul_div_assoc,mul_one,←add_div,le_div_iff₀ d430_pos,mul_comm,add_comm]
  exact hu

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAARecursion -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem stage_control (hx : x ∈ Icc (-100:ℝ) 0) (j : ℕ) (hj : j ≤ 82) :
    val430 (phaseStage (sf430 (x/1024)) j) ∈ Icc (0:ℝ) 1 ∧
    exactStage (x/1024) j ∈ Icc (0:ℝ) 1 ∧
    |val430 (phaseStage (sf430 (x/1024)) j)-exactStage (x/1024) j| ≤ 3*eps430 := by
  induction j with
  | zero =>
    rw [phaseStage,val430_d,exactStage,sub_self,abs_zero]
    exact ⟨⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩,mul_nonneg (by norm_num) eps430_pos.le⟩
  | succ j ih =>
    obtain ⟨hu,hy,hc⟩ := ih (by omega)
    obtain ⟨ha,hx'⟩ := phase_argument hx
    have hr : (1:ℝ) ≤ ((82-j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 82-j by omega)
    have h1 := stage_interval ha hu hr
    have h2 := stage_interval hx' hy hr
    rw [mul_comm (x/1024)] at h2
    obtain ⟨hl,hh⟩ := phase_round (val430 (sf430 (x/1024))*
      val430 (phaseStage (sf430 (x/1024)) j)/((82-j:ℕ):ℝ))
    rw [phaseStage_step _ _ (by omega),exactStage,add_sub_add_left_eq_sub]
    exact ⟨⟨by linarith only [h1.1,hh,eps430_tiny],by linarith only [hl,h1.2]⟩,
      ⟨by linarith only [h2.1],by linarith only [h2.2]⟩,stage_gap ha hy (phase_width _) hc hr⟩

theorem rounded_horner (hx : x ∈ Icc (-100:ℝ) 0) :
    val430 (phaseStage (sf430 (x/1024)) 82) ∈ Icc (0:ℝ) 1 ∧
    |val430 (phaseStage (sf430 (x/1024)) 82)-Real.exp (x/1024)| ≤ 4*eps430 := by
  obtain ⟨hu,_,he⟩ := stage_control hx 82 le_rfl
  rw [phaseStage_exact] at he
  have hf : |partialExp (x/1024) 83-Real.exp (x/1024)| ≤ eps430 := by
    rw [abs_sub_comm,eps430,d430,Nat.cast_pow,Nat.cast_ofNat]
    exact (series_430 hx).2.le
  exact ⟨hu,(abs_sub_le _ (partialExp (x/1024) 83) _).trans
    ((add_le_add he hf).trans (by linarith))⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAASquare -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def phaseSquare (j : ℤ) : ℕ → ℤ
  | 0 => j
  | k+1 => prod430 (phaseSquare j k) (phaseSquare j k)
def expa430 (x : ℝ) := phaseSquare (phaseStage (sf430 (x/1024)) 82) 10

theorem square_bound {j : ℤ} (hj : val430 j ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (he : |val430 j-x| ≤ 4*eps430) (k : ℕ) :
    val430 (phaseSquare j k) ∈ Icc (0:ℝ) 1 ∧
    |val430 (phaseSquare j k)-x^(2^k:ℕ)| ≤ (5*(2:ℝ)^k-1)*eps430 := by
  induction k with
  | zero => norm_num [phaseSquare,hj,he]
  | succ k ih =>
    have hp : x^(2^k:ℕ) ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩
    obtain ⟨hv,hg⟩ := prod430_bound ih.1 ih.1 (x^(2^k:ℕ)) hp
    rw [phaseSquare,pow_succ (2:ℕ),pow_mul,pow_two]
    refine ⟨hv,hg.trans ?_⟩
    rw [pow_succ]
    linarith only [ih.2]

theorem expa_check (hx : x ∈ Icc (-100:ℝ) 0) :
    val430 (expa430 x) ∈ Icc (0:ℝ) 1 ∧
    |val430 (expa430 x)-Real.exp x| ≤ 5119*eps430 := by
  have hr := rounded_horner hx
  have he : Real.exp (x/1024) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith [hx.2])⟩
  have ht := square_bound hr.1 he hr.2 10
  rw [←phase_power,show (5*(2:ℝ)^10-1)=5119 by norm_num] at ht
  exact ht

set_option exponentiation.threshold 1000 in
theorem phase_exp_error (hx : x ∈ Icc (-100:ℝ) 0) :
    |val430 (expa430 x)-Real.exp x| < 10^5/(d430:ℝ) := by
  refine (expa_check hx).2.trans_lt ?_
  norm_num [eps430,d430]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAARay -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def start430 (z : ℝ) := prod430 normalizer430 (expa430 (-(z^2/2)))
def ratioArg (z : ℝ) := -z/135-1/(2*135^2)
def ratio430 (z : ℝ) : ℕ → ℤ
  | 0 => expa430 (ratioArg z)
  | n+1 => prod430 (ratio430 z n) (expa430 (-(1/135^2)))
def ray430 (z : ℝ) : ℕ → ℤ
  | 0 => start430 z
  | n+1 => prod430 (ray430 z n) (ratio430 z n)

theorem phaseFactor (hx : x ≤ 0) : Real.exp x ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr hx⟩

theorem start_error (hz : z ∈ Icc (0:ℝ) (1/135)) :
    val430 (start430 z) ∈ Icc (0:ℝ) 1 ∧
    |val430 (start430 z)-gauss z| ≤ 5122*eps430 := by
  have hx : -(z^2/2) ∈ Icc (-100:ℝ) 0 := by
    constructor <;> nlinarith [hz.1,hz.2]
  have he := expa_check hx
  obtain ⟨hp,hq⟩ := prod430_bound phase_constant.1 he.1 unitFactor (phaseFactor hx.2)
  refine ⟨hp,hq.trans ?_⟩
  linarith only [he.2,phase_constant.2]

theorem gaussian_step (z : ℝ) :
    gauss (z+1/135) = gauss z*Real.exp (ratioArg z) := by
  rw [gauss,gauss,mul_assoc,←Real.exp_add,ratioArg]
  congr 2
  ring

theorem ratio_step (z : ℝ) :
    Real.exp (ratioArg (z+1/135)) = Real.exp (ratioArg z)*Real.exp (-(1/135^2)) := by
  rw [←Real.exp_add,ratioArg,ratioArg]
  congr 1
  ring

theorem ratio_unit (hz : 0 ≤ z) : Real.exp (ratioArg z) ∈ Icc (0:ℝ) 1 :=
  phaseFactor (by unfold ratioArg;linarith)

theorem ratio_error (hz : z ∈ Icc (0:ℝ) (1/135)) (n : ℕ) :
    val430 (ratio430 z n) ∈ Icc (0:ℝ) 1 ∧
    |val430 (ratio430 z n)-Real.exp (ratioArg (z+n/135))| ≤
      ((n:ℝ)+1)*5120*eps430 := by
  induction n with
  | zero =>
    have hr := expa_check (show ratioArg z ∈ Icc (-100:ℝ) 0 by
      rw [ratioArg,mem_Icc];constructor <;> linarith [hz.1,hz.2])
    rw [ratio430,Nat.cast_zero,zero_div,add_zero]
    exact ⟨hr.1,hr.2.trans (by linarith only [eps430_pos])⟩
  | succ n ih =>
    have he := expa_check (by norm_num : -(1/135^2:ℝ) ∈ Icc (-100:ℝ) 0)
    obtain ⟨h1,h2⟩ := prod430_bound ih.1 he.1 (Real.exp (ratioArg (z+n/135)))
      (phaseFactor (by norm_num : -(1/135^2:ℝ) ≤ 0))
    rw [ratio430,Nat.cast_succ,add_div,←add_assoc,ratio_step]
    exact ⟨h1,h2.trans (by linarith only [ih.2,he.2])⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAASource -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def source430 (x : ℝ) :=
  (normalizer430:ℤ)*expa430 (-(x^2/50))/(5*(d430:ℤ))
def weight430 (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  ⌊(source430 (nodePoint θ i j):ℝ)*phaseLength θ i*ruleCoeff j/2⌋

theorem source430_eq (x : ℝ) :
    source430 x = sf430 (val430 normalizer430*val430 (expa430 (-(x^2/50)))/5) := by
  have hd := d430_pos
  have he : val430 normalizer430*val430 (expa430 (-(x^2/50)))/5*d430 =
      (((normalizer430:ℤ)*expa430 (-(x^2/50)):ℤ):ℝ)/((5*(d430:ℤ):ℤ):ℝ) := by
    unfold val430
    push_cast
    field_simp
  rw [sf430,he,floor_divided (by norm_num [d430] : (0:ℤ)<5*d430),source430]

theorem phase_source (hx : |x| ≤ 50) :
    |val430 (source430 x)-sourcePdf x| ≤ 1026*eps430 := by
  have he : -(x^2/50) ∈ Icc (-100:ℝ) 0 := by
    rw [mem_Icc]
    constructor <;> nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have hg := (product_gap phase_constant.1 (phaseFactor he.2)
    (val430 (expa430 (-(x^2/50)))) unitFactor).trans
    (add_le_add (expa_check he).2 phase_constant.2)
  rw [source430_eq,sourcePdf,sourceShape,div_mul_eq_mul_div]
  refine (abs_sub_le _ (val430 normalizer430*val430 (expa430 (-(x^2/50)))/5) _).trans
    ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<5)]
  linarith only [hg,eps430_pos]

theorem weight430_eq (θ : ℝ) (i : Fin 13) (j : Fin 48) :
    weight430 θ i j = sf430 (ruleCoeff j*(phaseLength θ i/2)*
      val430 (source430 (nodePoint θ i j))) := by
  have hs := d430_pos
  rw [weight430,sf430,val430]
  congr 1
  field_simp

theorem node_scale (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    ruleCoeff j*(phaseLength θ i/2) ∈ Icc (0:ℝ) 10 := by
  refine ⟨(by norm_num : (0:ℝ) ≤ 0.00658).trans (grid_weight ht i j).le,?_⟩
  have hw := (le_abs_self (ruleCoeff j)).trans
    ((Finset.single_le_sum (f:=fun l => |ruleCoeff l|) (fun l _ => abs_nonneg _)
    (Finset.mem_univ j)).trans weights_norm)
  exact (mul_le_mul hw (show phaseLength θ i/2 ≤ 9.04/2 by linarith [(lengths ht i).2])
    (by linarith [(lengths ht i).1]) (by norm_num)).trans (by norm_num)

theorem node_weight_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    |val430 (weight430 θ i j)-nodeWeight θ i j| ≤ 10261*eps430 := by
  have hx : |nodePoint θ i j| < 50 := cell_radius ht (phase_point ht i (nodes_checked j).2.le)
  rw [weight430_eq,nodeWeight]
  refine (abs_sub_le _ (ruleCoeff j*(phaseLength θ i/2)*
      val430 (source430 (nodePoint θ i j))) _).trans
    ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←mul_sub,abs_mul,abs_of_nonneg (node_scale ht i j).1]
  have hh := mul_le_mul (node_scale ht i j).2 (phase_source hx.le) (abs_nonneg _) (by norm_num)
  linarith only [hh]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAALikelihood -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem ray_error (hz : z ∈ Icc (0:ℝ) (1/135)) (n : ℕ) :
    val430 (ray430 z n) ∈ Icc (0:ℝ) 1 ∧
    |val430 (ray430 z n)-gauss (z+n/135)| ≤ ((n:ℝ)+2)^2*5120*eps430 := by
  induction n with
  | zero =>
    rw [ray430,Nat.cast_zero,zero_div,add_zero]
    exact ⟨(start_error hz).1,(start_error hz).2.trans (by linarith only [eps430_pos])⟩
  | succ n ih =>
    have he := ratio_error hz n
    have hz' : 0 ≤ z+n/135 := add_nonneg hz.1 (by positivity)
    obtain ⟨h1,h2⟩ := prod430_bound ih.1 he.1 (gauss (z+n/135)) (ratio_unit hz')
    rw [ray430,Nat.cast_succ,add_div,←add_assoc,gaussian_step]
    refine ⟨h1,h2.trans ?_⟩
    linarith only [ih.2,he.2,eps430_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) eps430_pos.le]

theorem ray_budget (hz : z ∈ Icc (0:ℝ) (1/135)) {n : ℕ} (hn : n ≤ 23*135) :
    |val430 (ray430 z n)-gauss (z+n/135)| ≤ 5*10^10*eps430 := by
  refine (ray_error hz n).2.trans (mul_le_mul_of_nonneg_right ?_ eps430_pos.le)
  have hi : (n:ℝ) ≤ 23*135 := by exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

set_option exponentiation.threshold 2000 in
private theorem last_step : (0.3989422804014328:ℝ)*((2.718:ℝ)^264)⁻¹ < 1/10^115 := by
  have h : ((3989422804014328*10^115*1000^264:ℕ):ℝ) < ((10^16*2718^264:ℕ):ℝ) := Nat.cast_lt.mpr (by decide +kernel)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [show (2.718:ℝ) = 2718/1000 by norm_num,show (0.3989422804014328:ℝ) = 3989422804014328/10^16 by norm_num,
    div_pow,inv_div,div_mul_div_comm,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_right_comm]
  exact h

set_option exponentiation.threshold 2000 in
theorem phase_omitted (hz : 23-eps430 ≤ |z|) : gauss z < 1/10^115 := by
  have hu : -(z^2/2) ≤ -(264:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22.99)
      (show (22.99:ℝ) ≤ |z| by linarith only [hz,eps430_tiny]) 2
    rw [sq_abs] at h
    linarith only [h]
  rw [gauss]
  refine (mul_le_mul normal_hull.2.le (Real.exp_le_exp.mpr hu) (by positivity)
    (by norm_num)).trans_lt ?_
  rw [Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (show (2.718:ℝ)^264 ≤ Real.exp 264 by simpa using exp_lower_nat 264)) (by norm_num)).trans_lt ?_
  exact last_step

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAMesh -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def grid135 (k : ℤ) := (k:ℝ)/135
def left135 (u : ℤ) := u*135/(d430:ℤ)
def distance135 (u k : ℤ) : ℕ :=
  if k ≤ left135 u then (left135 u-k).toNat else (k-left135 u-1).toNat
def offset135 (u k : ℤ) : ℝ :=
  if k ≤ left135 u then val430 u-grid135 (left135 u)
  else grid135 (left135 u+1)-val430 u
def mesh430 (u k : ℤ) : ℤ :=
  if distance135 u k < 23*135 then ray430 (offset135 u k) (distance135 u k) else 0

theorem phase_left (u : ℤ) :
    grid135 (left135 u) ≤ val430 u ∧ val430 u < grid135 (left135 u+1) := by
  have hf : ⌊val430 u*135⌋ = left135 u := by
    rw [val430,div_mul_eq_mul_div,left135,←floor_divided (by norm_num [d430] : (0:ℤ)<d430)]
    push_cast
    rfl
  have h := Int.floor_eq_iff.mp hf
  rw [grid135,grid135,Int.cast_add,Int.cast_one]
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem phase_indices (u k : ℤ) :
    offset135 u k ∈ Icc (0:ℝ) (1/135) ∧
    |grid135 k-val430 u| = offset135 u k+(distance135 u k:ℝ)/135 := by
  obtain ⟨hl,hr⟩ := phase_left u
  unfold grid135 at hl hr
  rw [Int.cast_add,Int.cast_one] at hr
  unfold offset135 distance135 grid135
  split
  next h =>
    have hn : (k:ℝ) ≤ left135 u := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith only [hn,hl] : (k:ℝ)/135-val430 u ≤ 0)]
    have he : (((left135 u-k).toNat:ℕ):ℝ) = (left135 u:ℝ)-k := by
      have hi := Int.toNat_of_nonneg (show (0:ℤ) ≤ left135 u-k by omega)
      exact_mod_cast hi
    rw [he]
    exact ⟨⟨by linarith only [hl],by linarith only [hr]⟩,by ring⟩
  next h =>
    have hn : (left135 u:ℝ)+1 ≤ k := by exact_mod_cast (show left135 u+1 ≤ k by omega)
    rw [Int.cast_add,Int.cast_one,abs_of_nonneg (by linarith only [hn,hr] : 0 ≤ (k:ℝ)/135-val430 u)]
    have he : (((k-left135 u-1).toNat:ℕ):ℝ) = (k:ℝ)-left135 u-1 := by
      have hi := Int.toNat_of_nonneg (show (0:ℤ) ≤ k-left135 u-1 by omega)
      exact_mod_cast hi
    rw [he]
    exact ⟨⟨by linarith only [hr],by linarith only [hl]⟩,by ring⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAACoverage_M -/
@[expose] public section

/-! ### V13EndPathAACoverage -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem cross_nodes {n : ℕ} (f : Fin (n+2) → ℝ) (hl : f 0 ≤ x) (hr : x ≤ f (Fin.last (n+1))) :
    ∃ i : Fin (n+1), x ∈ Icc (f i.castSucc) (f i.succ) := by
  by_contra h
  have hh : ∀ i, f i ≤ x := by
    intro i
    induction i using Fin.induction with
    | zero => exact hl
    | succ i ih => exact le_of_not_ge fun hi => h ⟨i,ih,hi⟩
  apply h
  exact ⟨Fin.last n,hh _,by rw [Fin.succ_last];exact hr⟩

theorem grid_resolution (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ phaseCell θ i) : ∃ j, |x-nodePoint θ i j| < 0.5 := by
  let f := nodePoint θ i
  have hp := width_pos ht i
  have hu := (lengths ht i).2
  have he (j : Fin 48) : f j-phaseCut θ i.castSucc =
      phaseLength θ i/2*(ruleNode j+1) := (point_identity _ _ _).1
  have hb (j : Fin 48) : phaseCut θ i.succ-f j =
      phaseLength θ i/2*(1-ruleNode j) := (point_identity _ _ _).2
  by_cases hl : x ≤ f 0
  · refine ⟨0,?_⟩
    change |x-f 0| < 0.5
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    have hn := extreme_nodes.1
    rw [sub_neg_eq_add] at hn
    have hh := mul_le_mul_of_nonneg_left hn.le hp.le
    linarith only [hh,hx.1,hu,he 0]
  by_cases hr : f 47 ≤ x
  · refine ⟨47,?_⟩
    change |x-f 47| < 0.5
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    have hh := mul_le_mul_of_nonneg_left extreme_nodes.2.le hp.le
    linarith only [hh,hx.2,hu,hb 47]
  obtain ⟨j,hj,hk⟩ := cross_nodes (n:=46) f (le_of_not_ge hl) (le_of_not_ge hr)
  refine ⟨j.castSucc,?_⟩
  change |x-f j.castSucc| < 0.5
  rw [abs_of_nonneg (sub_nonneg.mpr hj)]
  have hh := mul_le_mul_of_nonneg_left (rule_steps j).2.le hp.le
  linarith only [he j.castSucc,he j.succ,hk,hh,hu]

theorem central_grid (ht : |θ-pinned| ≤ 0.000000035)
    (hy : |y| ≤ 44) : ∃ i j, |y-nodePoint θ i j| < 0.5 ∧ |y-nodeSignal θ i j| < 5.06 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  obtain ⟨i,hi⟩ := cross_nodes (n:=12) (phaseCut θ)
    (show phaseCut θ 0 ≤ y by linarith only [hl,(anchored_switches θ).1])
    (show y ≤ phaseCut θ 13 by linarith only [hr,(anchored_switches θ).2.1])
  obtain ⟨j,hj⟩ := grid_resolution ht hi
  have hh : |nodeSignal θ i j-nodePoint θ i j| < 4.55 :=
    (original_geometry ht (phase_point ht i (nodes_checked j).2.le)).2.2.1
  refine ⟨i,j,hj,(abs_sub_le _ (nodePoint θ i j) _).trans_lt ?_⟩
  rw [abs_sub_comm (nodePoint θ i j)]
  linarith only [hh,hj]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathAAMass -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem node_positive (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    0 < nodeWeight θ i j :=
  mul_pos (lt_trans (by norm_num) (grid_weight ht i j)) (sourcePdf_pos _)

theorem phase_pdf_bound (x : ℝ) : sourcePdf x ≤ 0.08 := by
  rw [sourcePdf,sourceShape]
  exact (mul_le_of_le_one_right (div_nonneg norm_pos.le (by norm_num))
    (Real.exp_le_one_iff.mpr (by nlinarith))).trans (by linarith only [normal_hull.2])

theorem phase_cell_sum (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    ∑ j, nodeWeight θ i j ≤ 2.01*(9.04/2*0.08) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right weights_norm (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : 0 ≤ ruleCoeff j := (by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le
  rw [nodeWeight,mul_assoc,abs_of_nonneg hj]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (by linarith only [(lengths ht i).2]) (phase_pdf_bound _) (sourcePdf_pos _).le
    (by norm_num)) hj

theorem phase_total (ht : |θ-pinned| ≤ 0.000000035) :
    ∑ i, ∑ j, nodeWeight θ i j ≤ 9.5 := by
  refine (Finset.sum_le_sum fun i _ => phase_cell_sum ht i).trans ?_
  norm_num

theorem node_bounded (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j ≤ 1 := by
  refine (mul_le_mul (node_scale ht i j).2 (phase_pdf_bound _) (sourcePdf_pos _).le
    (by norm_num)).trans ?_
  norm_num

theorem phase_cell_tail (ht : |θ-pinned| ≤ 0.000000035)
    (f : Fin 13 → Fin 48 → ℝ) (hf : ∀ i j, f i j ≤ 1/10^115) :
    ∑ i, ∑ j, nodeWeight θ i j*f i j < 1/10^114 := by
  refine lt_of_le_of_lt ?_ ((mul_le_mul_of_nonneg_right (phase_total ht)
    (by norm_num : (0:ℝ)≤1/10^115)).trans_lt (by norm_num : (9.5:ℝ)*(1/10^115)<1/10^114))
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hf i j) (node_positive ht i j).le

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathAAPerturb -/
@[expose] public section

set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem phase_exp_lip (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a-Real.exp b| ≤ |a-b| := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact Reference.Rule.exp_move h ha
  rw [abs_sub_comm,abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact Reference.Rule.exp_move h hb

theorem gauss_width (hy : |y| ≤ 60) (hu : |u| ≤ 45) :
    |gauss (y-val430 (sf430 u))-gauss (y-u)| ≤ 106*eps430 := by
  let v := val430 (sf430 u)
  have hv : |v| ≤ 46 := by
    have h := (abs_sub_abs_le_abs_sub v u).trans (phase_width u)
    linarith only [h,hu,eps430_tiny]
  have he : |y-v+(y-u)| ≤ 211 := (abs_add_le _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add hy hv))
      ((abs_sub _ _).trans (add_le_add hy hu))).trans (by norm_num))
  have hd : |-( (y-v)^2/2)- -( (y-u)^2/2)| ≤ 106*eps430 := by
    rw [show -((y-v)^2/2)- -((y-u)^2/2) = (v-u)*(y-v+(y-u))/2 by ring,abs_div,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (show |v-u| ≤ eps430 from phase_width _) he (abs_nonneg _) eps430_pos.le
    linarith only [h,eps430_pos]
  rw [gauss,gauss,←mul_sub,abs_mul,abs_of_pos norm_pos]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [normal_hull.2])).trans ?_
  exact (phase_exp_lip (by nlinarith) (by nlinarith)).trans hd

theorem kept_gaussian {k : ℤ} (hk : |grid135 k| ≤ 60) (hu : |u| ≤ 45)
    (hn : distance135 (sf430 u) k < 23*135) :
    |val430 (mesh430 (sf430 u) k)-gauss (grid135 k-u)| < 10^14*eps430 := by
  obtain ⟨ha,he⟩ := phase_indices (sf430 u) k
  have hg := ray_budget ha hn.le
  rw [←he,gauss,sq_abs,←gauss] at hg
  rw [mesh430,if_pos hn]
  refine (abs_sub_le _ (gauss (grid135 k-val430 (sf430 u))) _).trans_lt ?_
  exact (add_le_add hg (gauss_width hk hu)).trans_lt (by linarith only [eps430_pos])

theorem removed_gaussian {k : ℤ} (hn : ¬distance135 (sf430 u) k < 23*135) :
    gauss (grid135 k-u) < 1/10^115 := by
  obtain ⟨ha,he⟩ := phase_indices (sf430 u) k
  have hn' : (23:ℝ)*135 ≤ distance135 (sf430 u) k := by exact_mod_cast le_of_not_gt hn
  have hh := abs_sub_le (grid135 k) u (val430 (sf430 u))
  rw [abs_sub_comm u] at hh
  exact phase_omitted (by linarith only [he,hn',ha.1,hh,phase_width u])

theorem kernel430_unit (u k : ℤ) : val430 (mesh430 u k) ∈ Icc (0:ℝ) 1 := by
  rw [mesh430]
  split
  · exact (ray_error (phase_indices u k).1 _).1
  norm_num [val430]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAEdge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem terminal_band (ht : |θ-pinned| ≤ 0.000000035) (j : Fin 48) :
    nodeSignal θ 0 j < -44.5 ∧ 44.5 < nodeSignal θ 12 j := by
  have hh (i : Fin 13) : |nodeSignal θ i j-phaseCenter pinned i| < 0.21 := by
    have h1 : |nodeSignal θ i j-phaseCenter θ i| < 0.195 :=
      (original_geometry ht (phase_point ht i (nodes_checked j).2.le)).2.2.2.1
    have hd := center_drift ht i
    rw [←center_zero] at hd
    exact (abs_sub_le _ (phaseCenter θ i) _).trans_lt (by linarith only [hd,h1])
  exact ⟨by linarith only [(abs_lt.mp (hh 0)).2,(amplitude_start 0).2.1],
    by linarith only [(abs_lt.mp (hh 12)).1,(amplitude_start 0).2.2]⟩

theorem mesh_witness (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 60) :
    ∃ i j, |y-nodeSignal θ i j| ≤ 15.5 := by
  rcases le_or_gt |y| 44 with hc|hc
  · obtain ⟨i,j,_,hh⟩ := central_grid ht hc
    exact ⟨i,j,hh.le.trans (by norm_num)⟩
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have h := terminal_band ht 0
  rcases lt_abs.mp hc with ha|ha
  · obtain ⟨_,hv⟩ := abs_lt.mp (grid_amplitude ht 12 0)
    refine ⟨12,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hu,h.2,hv,ha]
  obtain ⟨hv,_⟩ := abs_lt.mp (grid_amplitude ht 0 0)
  refine ⟨0,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,h.1,hv,ha]

theorem signal_contribution (ht : |θ-pinned| ≤ 0.000000035)
    {j : Fin 48} (y B : ℝ) (hb : (y-nodeSignal θ i j)^2/2 ≤ B) :
    Real.exp (-(59+B)) < singleDensity θ y i j := by
  let x := nodePoint θ i j
  have hx : |x| < 50 := cell_radius ht (phase_point ht i (nodes_checked j).2.le)
  let d := -(x^2/50)-((y-nodeSignal θ i j)^2/2)
  have hg : -(59+B) ≤ -9+d := by
    unfold d
    nlinarith only [hb,(abs_lt.mp hx).1,(abs_lt.mp hx).2]
  have he : Real.exp (-9) < 0.00658*(unitFactor/5)*unitFactor := by
    have hh : (2.718:ℝ)^9 ≤ Real.exp 9 := by simpa using exp_lower_nat 9
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) hh).trans_lt ?_
    nlinarith only [normal_hull.1]
  have he' : Real.exp (-9) < ruleCoeff j*(phaseLength θ i/2)*(unitFactor/5)*unitFactor :=
    he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (grid_weight ht i j).le
      (div_nonneg norm_pos.le (by norm_num))) norm_pos.le)
  refine (Real.exp_le_exp.mpr hg).trans_lt ?_
  rw [Real.exp_add]
  refine (mul_lt_mul_of_pos_right he' (Real.exp_pos _)).trans_eq ?_
  rw [singleDensity,nodeWeight,sourcePdf,sourceShape,gauss]
  unfold d x
  rw [sub_eq_add_neg (-(nodePoint θ i j ^ 2 / 50)),Real.exp_add]
  ring

theorem central_witness (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 44) :
    ∃ i j, |y-nodePoint θ i j| < 0.5 ∧ |y-nodeSignal θ i j| < 5.06 ∧
    Real.exp (-80) < singleDensity θ y i j := by
  obtain ⟨i,j,ha,hb⟩ := central_grid ht hy
  refine ⟨i,j,ha,hb,?_⟩
  rw [show (-80:ℝ) = -(59+21) by norm_num]
  exact signal_contribution ht y 21 (by nlinarith only [(abs_lt.mp hb).1,(abs_lt.mp hb).2])

theorem phase_density (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 60) :
    Real.exp (-182) < gridDensity θ y := by
  obtain ⟨i,j,h⟩ := mesh_witness ht hy
  refine lt_of_lt_of_le ?_ (retain_one ht y i j)
  rw [show (-182:ℝ) = -(59+123) by norm_num]
  exact signal_contribution ht y 123 (by nlinarith only [(abs_le.mp h).1,(abs_le.mp h).2])

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAColumn -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def entry430 (θ : ℝ) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  mesh430 (sf430 (nodeSignal θ i j)) k * weight430 θ i j
def column430 (θ : ℝ) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  val430 (mesh430 (sf430 (nodeSignal θ i j)) k)*val430 (weight430 θ i j)
def mass430 (θ : ℝ) (k : ℤ) := ∑ i, ∑ j, entry430 θ k i j
def mean430 (θ : ℝ) (k : ℤ) :=
  ∑ i, ∑ j, entry430 θ k i j * sf430 (nodeSignal θ i j)
def fit430 (θ : ℝ) (k : ℤ) := mean430 θ k / mass430 θ k
def approxMass (θ : ℝ) (k : ℤ) := ∑ i, ∑ j, column430 θ k i j
def approxMean (θ : ℝ) (k : ℤ) :=
  ∑ i, ∑ j, column430 θ k i j * val430 (sf430 (nodeSignal θ i j))

theorem likelihood_budget {k : ℤ} (hk : |grid135 k| ≤ 60) (hu : |u| ≤ 45) :
    |val430 (mesh430 (sf430 u) k)-gauss (grid135 k-u)| ≤ 1/10^115 := by
  by_cases hn : distance135 (sf430 u) k < 23*135
  · exact (kept_gaussian hk hu hn).le.trans (by linarith only [eps430_tiny])
  rw [mesh430,if_neg hn,val430,Int.cast_zero,zero_div,zero_sub,abs_neg]
  have hp : 0 < gauss (grid135 k-u) := mul_pos norm_pos (Real.exp_pos _)
  rw [abs_of_pos hp]
  exact (removed_gaussian hn).le

theorem omitted_density (ht : |θ-pinned| ≤ 0.000000035) (k : ℤ) :
    ∑ i, ∑ j, nodeWeight θ i j*
      (if distance135 (sf430 (nodeSignal θ i j)) k < 23*135 then 0 else
        gauss (grid135 k-nodeSignal θ i j)) < 1/10^114 := by
  refine phase_cell_tail ht (fun i j =>
    if distance135 (sf430 (nodeSignal θ i j)) k < 23*135 then 0 else
        gauss (grid135 k-nodeSignal θ i j)) ?_
  intro i j
  split
  · norm_num
  next h => exact (removed_gaussian h).le

theorem column430_error (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) :
    |column430 θ k i j-singleDensity θ (grid135 k) i j| ≤ 2/10^115 := by
  rw [singleDensity,mul_comm (nodeWeight θ i j)]
  refine (product_gap (kernel430_unit _ _) ⟨(node_positive ht i j).le,node_bounded ht i j⟩
    (val430 (weight430 θ i j)) (gauss (grid135 k-nodeSignal θ i j))).trans ?_
  exact (add_le_add (node_weight_error ht i j)
    (likelihood_budget hk (grid_amplitude ht i j).le)).trans (by linarith only [eps430_tiny])

theorem column430_range (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) : |column430 θ k i j| ≤ 2 := by
  have he : gauss (grid135 k-nodeSignal θ i j) ≤ 1 := by
    refine (mul_le_of_le_one_right norm_pos.le (Real.exp_le_one_iff.mpr ?_)).trans
      (by linarith only [normal_hull.2])
    nlinarith
  have hl := (mul_le_of_le_one_right (node_positive ht i j).le he).trans (node_bounded ht i j)
  have hu : singleDensity θ (grid135 k) i j ≤ 1 := hl
  obtain ⟨hl',hu'⟩ := abs_le.mp (column430_error ht hk i j)
  exact abs_le.mpr ⟨by linarith only [hl',single_pos ht (grid135 k) i j],
    by linarith only [hu,hu']⟩

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAASum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem norm624 {f : Fin 13 → Fin 48 → ℝ} {c : ℝ} (h : ∀ i j, |f i j| ≤ c) :
    |∑ i, ∑ j, f i j| ≤ 624*c := by
  have he (i) : |∑ j, f i j| ≤ 48*c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h i j).trans ?_)
    norm_num
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
  norm_num
  linarith

theorem scaled_mass (θ : ℝ) (k : ℤ) :
    approxMass θ k = (mass430 θ k:ℝ)/(d430:ℝ)^2 := by
  unfold approxMass mass430 column430 entry430 val430
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div,div_mul_div_comm,pow_two]

theorem scaled_mean (θ : ℝ) (k : ℤ) :
    approxMean θ k = (mean430 θ k:ℝ)/(d430:ℝ)^3 := by
  unfold approxMean mean430 column430 entry430 val430
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div,div_mul_div_comm,pow_succ,pow_zero,one_mul]

theorem mass430_error (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |approxMass θ k-gridDensity θ (grid135 k)| ≤ 624*(2/10^115) := by
  unfold approxMass gridDensity
  simp only [←Finset.sum_sub_distrib]
  exact norm624 (column430_error ht hk)

theorem exp182 : 8/10^80 < Real.exp (-182) := by
  rw [Real.exp_neg,←one_div,lt_div_iff₀ (Real.exp_pos _)]
  have h : Real.exp 182 ≤ (2.72:ℝ)^182 := by
    rw [show (182:ℝ)=(182:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8/10^80)).trans_lt ?_
  norm_num

theorem computed_positive (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    7/10^80 < approxMass θ k ∧ (d430:ℤ)^2 < mass430 θ k*10^80 := by
  have hp : 7/10^80 < approxMass θ k := by
    linarith only [exp182,phase_density ht hk,(abs_le.mp (mass430_error ht hk)).1]
  refine ⟨hp,?_⟩
  rw [scaled_mass,lt_div_iff₀ (pow_pos d430_pos _)] at hp
  have he : (d430:ℝ)^2 < (mass430 θ k:ℝ)*10^80 := by linarith only [hp,sq_nonneg (d430:ℝ)]
  exact_mod_cast he

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAPosterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem scaled_fit (θ : ℝ) (k : ℤ) (hp : 0 < approxMass θ k) :
    fit430 θ k = sf430 (approxMean θ k/approxMass θ k) := by
  rw [scaled_mass,lt_div_iff₀ (pow_pos d430_pos _),zero_mul] at hp
  have hs := d430_pos
  rw [fit430,sf430,scaled_mean,scaled_mass,←floor_divided (Int.cast_pos.mp hp)]
  congr 1
  field_simp

theorem phase_orthogonal (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    ∑ i, ∑ j, singleDensity θ y i j*(nodeSignal θ i j-gridFit θ y) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  change (∑ i, ∑ j, singleDensity θ y i j * nodeSignal θ i j) - gridDensity θ y * gridFit θ y = 0
  rw [gridFit,mul_div_cancel₀ _ (grid_pos ht y).ne',sub_self]

theorem centered_mean (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) :
    |column430 θ k i j*(val430 (sf430 (nodeSignal θ i j))-gridFit θ (grid135 k))-
      singleDensity θ (grid135 k) i j*(nodeSignal θ i j-gridFit θ (grid135 k))| ≤ 181/10^115 := by
  have he : |nodeSignal θ i j-gridFit θ (grid135 k)| ≤ 90 := (abs_sub _ _).trans
    ((add_le_add (grid_amplitude ht i j).le (grid_fit_range ht _)).trans (by norm_num))
  refine (abs_sub_le _ (column430 θ k i j*(nodeSignal θ i j-gridFit θ (grid135 k))) _).trans ?_
  rw [←mul_sub,sub_sub_sub_cancel_right,←sub_mul,abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (column430_range ht hk i j) (phase_width _) (abs_nonneg _)
    (by norm_num)) (mul_le_mul (column430_error ht hk i j) he (abs_nonneg _)
    (by norm_num))).trans ?_
  linarith only [eps430_tiny]

theorem mean430_error (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |approxMean θ k/approxMass θ k-gridFit θ (grid135 k)| ≤ 2/10^31 := by
  have hm := (computed_positive ht hk).1
  have hp : 0 < approxMass θ k := lt_trans (by norm_num) hm
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hh := norm624 (centered_mean ht hk)
  simp only [Finset.sum_sub_distrib] at hh
  rw [phase_orthogonal ht _,sub_zero] at hh
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at hh
  exact hh.trans (by linarith only [hm])

theorem posterior430 (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |val430 (fit430 θ k)-gridFit θ (grid135 k)| < 1/10^30 := by
  have hp := (computed_positive ht hk).1
  rw [scaled_fit θ k (lt_trans (by norm_num) hp)]
  refine (abs_sub_le _ (approxMean θ k/approxMass θ k) _).trans_lt ?_
  exact (add_le_add (phase_width _) (mean430_error ht hk)).trans_lt
    (by linarith only [eps430_tiny])

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAAPairGap -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def rowAtom (q : Bool) (e t : ℝ) :=
  if q then e*(1+e*t/2) else e^2

theorem tightened_fit (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |val430 (fit430 θ k)-gridFit θ (grid135 k)| ≤ 2/10^31+eps430 := by
  have hp := (computed_positive ht hk).1
  rw [scaled_fit θ k (lt_trans (by norm_num) hp)]
  exact (abs_sub_le _ (approxMean θ k/approxMass θ k) _).trans
    ((add_le_add (phase_width _) (mean430_error ht hk)).trans (le_of_eq (add_comm _ _)))

theorem rowAtom_bound (q : Bool) (ha : |a| ≤ 90) (ht : |t| ≤ 105) :
    |rowAtom q a t| ≤ 500000 := by
  cases q
  · rw [rowAtom,if_neg (by decide),abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by norm_num)
  rw [rowAtom,if_pos rfl,abs_mul]
  have h : |1+a*t/2| ≤ 4726 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul ha ht (abs_nonneg _) (by norm_num)]
  exact (mul_le_mul ha h (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem rowAtom_gap (q : Bool) (ha : |a| ≤ 90) (ht : |t| ≤ 105)
    (he : |b-a| ≤ 2/10^31+2*eps430) (hz : |z-t| ≤ eps430) :
    |rowAtom q b z-rowAtom q a t| ≤ 3/10^27 := by
  have hh : |b| ≤ 91 := by
    linarith only [abs_sub_abs_le_abs_sub b a,ha,he,eps430_tiny]
  have hw : |b+a| ≤ 181 := (abs_add_le _ _).trans (by linarith only [hh,ha])
  have hd : |b^2-a^2| ≤ (2/10^31+2*eps430)*181 := by
    rw [show b^2-a^2 = (b-a)*(b+a) by ring,abs_mul]
    exact mul_le_mul he hw (abs_nonneg _) (by linarith only [eps430_pos])
  cases q
  · simp only [rowAtom,Bool.false_eq_true,if_false]
    linarith only [hd,eps430_tiny]
  rw [rowAtom,rowAtom,if_pos rfl,if_pos rfl,
    show b*(1+b*z/2)-a*(1+a*t/2) =
      (b-a)+((b^2-a^2)*t+b^2*(z-t))/2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := mul_le_mul hd ht (abs_nonneg _) (by linarith only [eps430_pos])
  have h2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh 2) hz (abs_nonneg _) (by norm_num)
  have h3 := abs_add_le ((b^2-a^2)*t) (b^2*(z-t))
  rw [abs_mul,abs_mul,abs_pow] at h3
  linarith only [h3,h1,h2,eps430_tiny,he]

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAASample_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def retained135 : Finset ℤ := Finset.Icc (-8100:ℤ) 8100
def meshAtom (q : Bool) (θ u : ℝ) (k : ℤ) :=
  rowAtom q (val430 (sf430 u)-val430 (fit430 θ k)) (grid135 k-val430 (sf430 u)) *
    val430 (mesh430 (sf430 u) k)
def mesh135 (q : Bool) (θ x u : ℝ) :=
  0.04*(if q then u-x else (u-x)^2)+
    (∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135

theorem mesh135_size : retained135.card = 16201 := by
  rw [retained135,Int.card_Icc];rfl

theorem mesh135_range {k : ℤ} (hk : k ∈ retained135) : |grid135 k| ≤ 60 := by
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
  have h₁ : (-8100:ℝ) ≤ k := by exact_mod_cast hl
  have h₂ : (k:ℝ) ≤ 8100 := by exact_mod_cast hr
  rw [grid135,abs_le]
  constructor <;> linarith

theorem mesh135_sum {f : ℤ → ℝ} {c : ℝ} (hf : ∀ k ∈ retained135, |f k| ≤ c) :
    |(∑ k ∈ retained135, f k)/135| ≤ 16201*c/135 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<135)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hf).trans ?_)) (by norm_num)
  rw [Finset.sum_const,mesh135_size,nsmul_eq_mul]
  norm_num

theorem row_part_real (q : Bool) (θ u y : ℝ) : rowPart q (gridFit θ) u y =
    rowAtom q (u-gridFit θ y) (y-u)*gauss (y-u) := by
  cases q <;> rfl

theorem mesh_atom_error (ht : |θ-pinned| ≤ 0.000000035) (q : Bool)
    (hu : |u| ≤ 45) {k : ℤ} (hk : k ∈ retained135) :
    |meshAtom q θ u k-rowPart q (gridFit θ) u (grid135 k)| ≤ 3.1/10^27 := by
  have hy := mesh135_range hk
  have he : |u-gridFit θ (grid135 k)| ≤ 90 := (abs_sub _ _).trans
    ((add_le_add hu (grid_fit_range ht _)).trans (by norm_num))
  have hz : |grid135 k-u| ≤ 105 := (abs_sub _ _).trans ((add_le_add hy hu).trans (by norm_num))
  have hg : |(val430 (sf430 u)-val430 (fit430 θ k))-(u-gridFit θ (grid135 k))| ≤
      2/10^31+2*eps430 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (phase_width _) (tightened_fit ht hy)).trans
      (by linarith))
  have hd : |grid135 k-val430 (sf430 u)-(grid135 k-u)| ≤ eps430 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact phase_width _
  have hh := rowAtom_gap q he hz hg hd
  rw [meshAtom,row_part_real]
  refine (abs_sub_le _
    (rowAtom q (u-gridFit θ (grid135 k)) (grid135 k-u)*val430 (mesh430 (sf430 u) k)) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (kernel430_unit _ _).1]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (kernel430_unit _ _).2).trans hh)
    (mul_le_mul (rowAtom_bound q he hz) (likelihood_budget hy hu) (abs_nonneg _)
    (by norm_num))).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
end
end
