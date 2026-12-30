/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingMultiplier
public import WitsBenchmark.V14SavingPureBase
public import WitsBenchmark.V14SavingPureAgree
public import WitsBenchmark.V14SavingRows
public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.Suffix
public import Wits.TraceCheck
public import Wits.TracePosterior
public import Wits.V11SwapAverage
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracVol
public import WitsBenchmark.V14SavingOuterTiltPrice
public import WitsBenchmark.V14SavingNearLimits
public import WitsBenchmark.V14SavingCaps
public import WitsBenchmark.V14SavingPureCheck15

public import WitsBenchmark.V14SavingFirstGrid
public import WitsBenchmark.V14GeoPosition

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Lean.Expr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Wits.ClipError
public import Wits.Entire
public import Wits.I94
public import Wits.JointSeries
public import Wits.Uniform
public import Wits.V11Growth



public import WitsBenchmark.V14PacketCentral_T
public import WitsBenchmark.V14PacketJoin
public import WitsBenchmark.V14GeoMix
public import WitsBenchmark.V14GeoSharp
public import WitsBenchmark.V14AdjacentTrace_M
public import WitsBenchmark.V14GeoEnvelope
public import WitsBenchmark.V14GeoTableRows
public import WitsBenchmark.V14GeoPermitted

public import WitsBenchmark.V14GeoCertFlight
public import WitsBenchmark.V14GeoEffortBound

/- Source module: V14SavingRawBridge -/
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

set_option exponentiation.threshold 2048

theorem exponent_equal (a b c : ℕ) : Pure.exponent64 a b c = exponent64 a b c := by
  induction b generalizing c with
  | zero => rfl
  | succ b ih =>
    rw [Pure.exponent64,exponent64,ih]

theorem rounding_equal (x : ℤ) (d : ℕ) : Pure.round64 x d = round64 x d := by
  simp only [Pure.round64,round64,Pure.spacing64,spacing64,exponent_equal,Pure.tie64,tie64]; ring

theorem add_equal (x y : ℤ) : Pure.add64 x y = add64 x y := rounding_equal _ _
theorem times_equal (x y : ℤ) : Pure.mul64 x y = mul64 x y := rounding_equal _ _
theorem one_equal : Pure.one64 = one64 := rfl
theorem literal_equal : Pure.literal025 = literal025 := rounding_equal _ _

theorem steps_equal (j : ℕ) (x : ℤ) : Pure.repeat64 j x = repeat64 j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Pure.repeat64,repeat64,ih,times_equal]

theorem stage_equal (x : ℤ) (j : ℕ) : Pure.eeStage x j = eeStage x j := by
  induction j with
  | zero => simp only [Pure.eeStage,eeStage,add_equal,one_equal]
  | succ j ih =>
    simp only [Pure.eeStage,eeStage,ih,add_equal,times_equal,rounding_equal]

theorem input_equal (m j : ℕ) : Pure.feeInput m j = feeInput m j := by
  simp only [Pure.feeInput,feeInput,times_equal,add_equal,rounding_equal,literal_equal,one_equal]

theorem from_pure {m j : ℕ} (h : Pure.valid m j) : validFee m j := by
  simp only [Pure.valid,Pure.codeOK,Pure.feeCode,Pure.applyEE,input_equal,one_equal,
    steps_equal,stage_equal,rounding_equal] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  exact ⟨abs_lt.mpr ⟨h₁,h₂⟩,h₃⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingFeeSound -/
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

set_option exponentiation.threshold 2048
def asReal (c : ℤ) : ℝ := (c:ℝ)/(one64:ℝ)

theorem exponent_minor (j : ℕ) :
    (1024000+137*(j:ℝ))^512 ≤ 1024000^512 * exp (2.74*(j/40:ℝ)) := by
  let x : ℝ := 137*j/1024000
  have h := Real.add_one_le_exp x
  have h₀ : 0 ≤ x := by unfold x;positivity
  have hp := pow_le_pow_left₀ (by positivity) h 512
  rw [← Real.exp_nat_mul] at hp
  have he : (512:ℕ)*x = 2.74*(j/40:ℝ) := by unfold x;norm_num;ring
  rw [he] at hp
  have h₁ : 1024000+137*(j:ℝ) = 1024000*(x+1) := by unfold x;ring
  rw [h₁,mul_pow]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem fee_sound {c : ℤ} {j : ℕ} (h : codeOK c j) :
    1/16 < asReal c ∧ asReal c < 1 ∧ exp (-2.74*(j/40:ℝ)) < asReal c := by
  have h₀ : 0 < (one64:ℝ) := by unfold one64; positivity
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hm : (one64:ℝ) < 16*(c:ℝ) := by exact_mod_cast h₁
  have hp : (c:ℝ) < (one64:ℝ) := by exact_mod_cast h₂
  have hc : 0 < (c:ℝ) := by linarith only [h₀,hm]
  have he : (one64:ℝ)*1024000^512 < (c:ℝ)*(1024000+137*(j:ℝ))^512 := by exact_mod_cast h₃
  have h₄ := he.trans_le (mul_le_mul_of_nonneg_left (exponent_minor j) hc.le)
  rw [←mul_assoc (c:ℝ),mul_right_comm (c:ℝ)] at h₄
  unfold asReal
  refine ⟨(lt_div_iff₀ h₀).mpr (by linarith), (div_lt_iff₀ h₀).mpr (by linarith),?_⟩
  rw [neg_mul,Real.exp_neg,←one_div,div_lt_div_iff₀ (Real.exp_pos _) h₀,one_mul]
  exact lt_of_mul_lt_mul_right h₄ (by positivity)

theorem gap_covers {m : ℕ} (hm : 35 ≤ m) (hm' : m ≤ 104) (h : m ≤ 56 ∨ m%2=0) :
    ∃ i : Fin 46, gapIndex i = m := by
  by_cases hx : m ≤ 56
  · exact ⟨⟨m-35,by omega⟩,by unfold gapIndex;simp;split_ifs <;> omega⟩
  exact ⟨⟨22+(m-58)/2,by omega⟩,by unfold gapIndex;simp;omega⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingValidity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

set_option exponentiation.threshold 2048

theorem scale_link (w : ℕ) :
    asReal (((w*(2^1012:ℕ)):ℕ):ℤ) = asDyadic w := by
  unfold asReal asDyadic one64
  push_cast
  ring

theorem selected_valid (n : ℕ) (h : Sound n) :
    asDyadic (L n) = asReal (feeCode (gap (row n)) (choice n)) ∧
    1/16 < asDyadic (L n) ∧ asDyadic (L n) < 1 ∧
    exp (-2.74*((choice n:ℝ)/40)) < asDyadic (L n) := by
  obtain ⟨ht,ht',hg,hg',_,_,_,_,_,⟨hl,_⟩,_⟩ := h
  have hh := all_lines (gap (row n)-53) (choice n-18) (by omega) (by omega)
  unfold Valid at hh
  dsimp only at hh
  rw [Nat.sub_add_cancel hg,Nat.sub_add_cancel ht] at hh
  obtain ⟨he,hc⟩ := hh.resolve_left (Nat.ne_of_gt hl)
  simp only [Pure.feeCode,Pure.applyEE,input_equal,steps_equal,stage_equal,rounding_equal] at he
  have he' : feeCode (gap (row n)) (choice n) = ((L n * (2^1012:ℕ):ℕ):ℤ) := he
  have hc' : codeOK ((L n * (2^1012:ℕ):ℕ):ℤ) (choice n) := by
    simp only [Pure.codeOK,one_equal] at hc
    exact hc
  have hv := fee_sound hc'
  rw [scale_link] at hv
  exact ⟨by rw [he',scale_link],hv⟩

end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingHardSummary -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard
theorem increasing {f : ℕ → ℕ} {n : ℕ} (h : Checked f n) :
    StrictMonoOn (fun i => key (f i)) (Iio n) := by
  intro i _ j hj hij
  change j < n at hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hu := (h (j+1) hj).2.resolve_left (by omega)
    rw [Nat.add_sub_cancel] at hu
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl|hh
    · exact hu
    exact (ih hh (by omega)).trans hu



theorem residual_inputs (i : ℕ) (hi : i < 11963) :
    let u := row i
    Good u ∧ (1.5:ℝ) ≤ (D u:ℝ)/40 ∧
    (R u:ℝ)/2000 = 4+(I u:ℝ)/10+(J u:ℝ)/40 ∧
    (G u:ℝ)/20000 = ((J u:ℝ)+D u)/40-min 0.175 (0.042*((J u:ℝ)+1)/40) := by
  let u := row i
  have hh : Good u := (checked11963 i hi).1
  refine ⟨hh,?_⟩
  obtain ⟨_,_,h₁,h₂,h₃,h₄,_,_,h₅,h₆,_⟩ := hh
  have hd : (102:ℝ) ≤ D u := by exact_mod_cast h₃
  have hr : (R u:ℝ) = 8000 + 200*(I u:ℝ)+50*(J u:ℝ) := by exact_mod_cast h₅
  have hg : (G u:ℝ) = 500*((J u:ℝ)+D u)-min 3500 (21*((J u:ℝ)+1)) := by
    rw [h₆,Nat.cast_sub (by omega)]
    push_cast; rfl
  change (1.5:ℝ) ≤ (D u:ℝ)/40 ∧ (R u:ℝ)/2000 = 4+(I u:ℝ)/10+(J u:ℝ)/40 ∧
    (G u:ℝ)/20000 = ((J u:ℝ)+D u)/40-min 0.175 (0.042*((J u:ℝ)+1)/40)
  refine ⟨by linarith only [hd],by linarith only [hr],?_⟩
  rw [hg]
  have hj : (J u:ℝ) ≤ 142 := by exact_mod_cast h₂
  rw [min_eq_right (by linarith only [hj] : 21*((J u:ℝ)+1) ≤ 3500),
    min_eq_right (by linarith only [hj] : 0.042*((J u:ℝ)+1)/40 ≤ 0.175)]
  ring

theorem unique_cases :
    ((Finset.range 11963).image (fun i => key (row i))).card = 11963 := by
  rw [Finset.card_image_of_injOn,Finset.card_range]
  simpa only [Finset.coe_range] using (increasing checked11963).injOn

end Hard
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingEntryJump -/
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

open PacketEstimate
variable {i j : ℝ}

def gapMin (j α : ℝ) := (j+α)/40-min 0.175 (0.042*((j+1)/40))

theorem entry_jump (he : Geo.Exterior f T a b r)
    (hr : Regular f a l r) (hl : l ≤ a)
    (hc : EntryGrid a (r-a) (T r-r) V i j α k) :
    gapMin j α ≤ T r-leftSignal T r := by
  let F := inverseBranch f a
  have ha : a < r := by linarith only [he.distance.1]
  have hs : Icc a r ⊆ Icc l r := Icc_subset_Icc hl le_rfl
  have hd : ∀ x ∈ Icc a r, DifferentiableAt ℝ F x :=
    fun x hx => (hr x (hs hx)).1.differentiableAt
  obtain ⟨y,hy,hh⟩ := exists_hasDerivAt_eq_slope F (deriv F) ha
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).hasDerivAt)
  have hm : deriv F y < 0.042 := (hr y (hs (Ioo_subset_Icc_self hy))).2.2.2.2
  rw [hh,div_lt_iff₀ (sub_pos.mpr ha)] at hm
  unfold F at hm
  rw [he.left,he.fixed] at hm
  have hu := (abs_lt.mp (hr r ⟨hl.trans ha.le,le_rfl⟩).2.1).2
  rw [he.left] at hu
  have hv : leftSignal T r-a ≤ min 0.175 (0.042*((j+1)/40)) :=
    le_min hu.le (by linarith only [hm,hc.q_mem.2])
  unfold gapMin
  linarith only [hv,hc.q_mem.1,hc.D_mem.1]

def leftGrid (i j : ℝ) := 4+i/10+j/40

theorem entry_source (hc : EntryGrid a (r-a) (u-r) V i j α k) :
    r ∈ Ico (leftGrid i j) (leftGrid i j+0.125) ∧
    (α+1)/40 ≤ (201:ℝ)/40 ∧ u-r ≤ (α+1)/40 ∧
    V ∈ Ico (k/100) ((k+1)/100) := by
  unfold leftGrid
  exact ⟨⟨by linarith only [hc.a_mem.1,hc.q_mem.1],by linarith only [hc.a_mem.2,hc.q_mem.2]⟩,
    by linarith only [hc.D_index.2],by linarith only [hc.D_mem.2],
    by linarith only [hc.V_mem.1],by linarith only [hc.V_mem.2]⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingRowBridge -/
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

open PacketEstimate Hard.Price
def Matches (n : ℕ) (a q d v : ℝ) :=
  let u := Hard.row n
  EntryGrid a q d v (Hard.I u) (Hard.J u) (Hard.D u) (Hard.V u)

theorem bounds {n : ℕ} (hn : n < 11963)
    (he : Geo.Exterior f T a b r) (hr : Regular f a l r) (hl : l ≤ a)
    (hc : Matches n a (r-a) (T r-r) (f (T r))) :
    jump n ≤ T r-leftSignal T r ∧ 3.5 ≤ jump n ∧ jump n ≤ 10.4 ∧
    base n ≤ r ∧ r ≤ right n ∧ 0 ≤ dlo n ∧ dlo n ≤ T r-r ∧
    T r-r ≤ dhi n ∧ dhi n ≤ 32 ∧ vlo n ≤ f (T r) ∧ f (T r) ≤ vhi n ∧
    0.025 ≤ testAt n ∧ testAt n ≤ 1 := by
  let u := Hard.row n
  change EntryGrid a (r-a) (T r-r) (f (T r)) (Hard.I u) (Hard.J u) (Hard.D u) (Hard.V u) at hc
  have hg := entry_jump he hr hl hc
  have hm := Hard.residual_inputs n hn
  obtain ⟨_,hd,hR,hG⟩ := hm
  have hb : (Hard.G u:ℝ)/20000 ≤ T r-leftSignal T r := by
    rw [hG]
    unfold gapMin at hg
    rw [mul_div_assoc]
    exact hg
  obtain ⟨ht,ht',h₁,h₂,h₃,_,_,h₄,_⟩ := through11963 n hn
  obtain ⟨hrs,hD,hD',hv⟩ := entry_source hc
  unfold leftGrid at hrs
  have h₅ : (gap u:ℝ)*2000 ≤ Hard.G u := by exact_mod_cast h₃
  have h₆ : (12000:ℝ)+500*bucket u ≤ Hard.R u := by exact_mod_cast h₄
  have h₇ : (53:ℝ) ≤ gap u := by exact_mod_cast h₁
  have h₈ : (gap u:ℝ) ≤ 62 := by exact_mod_cast h₂
  have h₉ : (18:ℝ) ≤ choice n := by exact_mod_cast ht
  have h₀ : (choice n:ℝ) ≤ 31 := by exact_mod_cast ht'
  unfold jump base right dlo dhi vlo vhi testAt
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hD',?_,hv.1,hv.2.le,?_,?_⟩
  · linarith only [h₅,hb]
  · linarith only [h₇]
  · linarith only [h₈]
  · linarith only [h₆,hR,hrs.1]
  · linarith only [hR,hrs.2]
  · linarith only [hd]
  · linarith only [hc.D_mem.1]
  · linarith only [hD]
  · linarith only [h₉]
  · linarith only [h₀]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingReject -/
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

open PacketEstimate Hard.Price

theorem reject {n : ℕ} (hn : n < 11963)
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (he : Geo.Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hl : l ≤ a)
    (hc : Matches n a (r-a) (T r-r) (R (p.fit T) (T r)))
    (h₁ : TraceCap n) (h₂ : KnotCap p n) : False := by
  have hs := through11963 n hn
  obtain ⟨C,U,H,W,hC,hU,hH,hW,hg⟩ := charges n hs h₁ (means_proven hp n hn) h₂
  obtain ⟨_,hl₁,hl₂,hl₃⟩ := selected_valid n hs
  obtain ⟨h₃,h₄,h₅,ha,hb,hd,hD,hD',hD'',hv,hV,ht₁,ht₂⟩ := bounds hn he hr hl hc
  have ho := (Remote.canonical_policy ht).opt r
  have ho' := ho
  rw [hk] at ho'
  have hu := finite_gain ht hp hk ho h₃ h₄ h₅ ha hb he.positive.le hD' hD'' hv hV
    ht₁ ht₂ hl₁ hl₃ hl₂.le U H W hH hW
    (fun i hi => (integer_lower ht hk ho' hV hd hD C hC hi).trans (hU i hi))
  exact (not_lt.mpr hu) (lt_trans (by norm_num : (0:ℝ)<0.0012439) hg)

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingEntryODE -/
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

variable {q i j : ℝ}

theorem minimum_test (h : EntryPoint a q D V) (c : EntryGrid a q D V i j α k)
    (hw : 0 ≤ w) (hu : w ≤ reach) (hd : d ∈ Icc 0 w)
    (hs : (0.35-V)*freq*sin (freq*w) ≤ 0.08*D*cos (freq*w)) :
    (0.35-k/100-0.01)*freq*sin (freq*d) ≤ 0.08*((α+1)/40)*cos (freq*d) := by
  have h₁ := mul_nonneg freq_pos.le hd.1
  have h₂ := mul_le_mul_of_nonneg_left hd.2 freq_pos.le
  have h₃ := (mul_le_mul_of_nonneg_left hu freq_pos.le).trans reach_eq.le
  have h₄ := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [h₁,Real.pi_pos] : -(Real.pi/2) ≤ freq*d) h₃ h₂
  have h₅ := cos_monotone hd.1 (by linarith only [hu,reach_bounds.2]) hd.2
  have h₆ := Real.sin_nonneg_of_nonneg_of_le_pi h₁
    (by linarith only [h₂,h₃,Real.pi_pos])
  have h₇ := reach_cos hw hu
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ freq_pos.le) h₄ h₆
    (mul_nonneg (by linarith only [h.risk.2]) freq_pos.le)) (hs.trans ?_)
  · linarith only [c.V_mem.2]
  · exact mul_le_mul (by linarith only [c.D_mem.2]) h₅ h₇
      (by linarith only [c.D_index.1])

def lowRisk (k α : ℝ) :=
  0.35-Real.sqrt ((0.35-k/100)^2+(0.08*((α+1)/40)/freq)^2)

theorem minimum_risk (h : EntryPoint a q D V) (c : EntryGrid a q D V i j α k)
    (hx : 0.35-Real.sqrt ((0.35-V)^2+(0.08*D/freq)^2) ≤ x) : lowRisk k α ≤ x := by
  refine le_trans (sub_le_sub_left (Real.sqrt_le_sqrt (add_le_add ?_ ?_)) _) hx
  · apply pow_le_pow_left₀ <;> linarith only [h.risk.2,c.V_mem.1]
  · apply pow_le_pow_left₀
    · exact div_nonneg (mul_nonneg (by norm_num) h.pos.le) freq_pos.le
    · exact div_le_div_of_nonneg_right (by linarith only [c.D_mem.2]) freq_pos.le

def space (i : ℝ) :=
  if i < 12 then (6.134:ℝ) else if i < 25 then 5.8 else if i < 40 then 5.6 else 4.6

def minWidth (i j α : ℝ) := max 0 (space i-(j+α+2)/40)

def limit (i j α : ℝ) := 4+(i+1)/10+(j+α+2)/40+0.972

theorem entry_width (c : EntryGrid a q D V i j α k)
    (hw : 0 ≤ w) (ht : w ≤ reach) (hg : space i ≤ q+D+w) :
    minWidth i j α ∈ Icc 0 w ∧ minWidth i j α < 0.972 ∧ a+q+D+w < limit i j α := by
  have hu : minWidth i j α ≤ w := max_le hw (by linarith only [c.q_mem.2,c.D_mem.2,hg])
  refine ⟨⟨le_max_left _ _,hu⟩,hu.trans_lt (ht.trans_lt reach_bounds.2),?_⟩
  unfold limit
  linarith only [c.a_mem.2,c.q_mem.2,c.D_mem.2,ht,reach_bounds.2]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingEntryScreen -/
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

variable {q i j : ℝ}
open PacketEstimate

theorem space_lower {i : ℤ} (hm : Geo.Locations f) (he : Geo.Exterior f T a b r)
    (c : EntryGrid a q D V i j α k) : space i ≤ b-a := by
  obtain ⟨h₁,h₂,h₃⟩ := hm.bounds a b he.incoming.next
  obtain ⟨ha,hb⟩ := c.a_mem
  unfold space
  have hh (t : ℤ) (h : (i:ℝ) < t) : (i:ℝ)+1 ≤ t := by
    have ht : i < t := by exact_mod_cast h
    exact_mod_cast (show i+1 ≤ t by omega)
  split
  · rename_i hi
    have := hh 12 (by norm_num;assumption)
    norm_num at this
    by_cases h : a ≤ 5.20
    · exact (h₁ ⟨he.start.1,h⟩).le
    · linarith
  split
  · rename_i hi
    have := hh 25 (by norm_num;assumption)
    norm_num at this
    by_cases h : a ≤ 5.20
    · linarith only [h₁ ⟨he.start.1,h⟩]
    · linarith only [h₂ ⟨by linarith,by linarith⟩]
  split
  · rename_i hi
    have := hh 40 (by norm_num;assumption)
    norm_num at this
    rcases le_or_gt a 6.52 with h|h
    · linarith only [h₂ ⟨by linarith,h⟩]
    linarith only [h₃ ⟨h,by linarith⟩]
  linarith only [he.spacing.1]

structure Screen (i j α k : ℝ) : Prop where
  prices : retained j α k
  width : minWidth i j α < 0.972
  slope : (0.35-k/100-0.01)*freq*sin (freq*minWidth i j α) ≤
    0.08*((α+1)/40)*cos (freq*minWidth i j α)
  near : limit i j α ≤ 11.40 → lowRisk k α < 0.16
  mid : limit i j α ≤ 11.80 → lowRisk k α < 0.17
  far : limit i j α ≤ 12.92 → lowRisk k α < 0.22

theorem select_cell (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Geo.Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : Geo.Locations (R (p.fit T))) (hn : Location.Located (R (p.fit T))) :
    ∃ i j α k : ℤ,
      EntryGrid a (r-a) (T r-r) (R (p.fit T) (T r)) i j α k ∧ Screen i j α k := by
  obtain ⟨_,hl,hu,_,hw,hx,hy⟩ := first_input ht hk hj he hr hs
  have hp : EntryPoint a (r-a) (T r-r) (R (p.fit T) (T r)) :=
    ⟨he.start,he.distance,he.positive,by rw [show r-a+(T r-r)=T r-a by ring]; exact he.displacement,
      ⟨R_nn _ _,he.risk⟩,hl,hu⟩
  obtain ⟨i,j,α,k,c⟩ := entry_grid hp
  have hd := space_lower (i:=i) hm he c
  have hw₀ := he.incoming.length.1.le
  obtain ⟨h₁,h₂,h₃⟩ := entry_width c hw₀ hw.le (by linarith only [hd])
  have hb : |b| < limit i j α := by
    rw [abs_of_pos (by linarith only [he.start.1,he.spacing.1] : 0 < b)]
    linarith only [h₃]
  have h₄ := minimum_risk hp c hx
  obtain ⟨ht₁,ht₂,ht₃⟩ := hn.vertex b he.incoming.next.2.1
  exact ⟨i,j,α,k,c,entry_retain hp c,h₂,minimum_test hp c hw₀ hw.le h₁ hy,
    fun h => h₄.trans_lt (ht₁ (hb.le.trans h)),fun h => h₄.trans_lt (ht₂ (hb.le.trans h)),
    fun h => h₄.trans_lt (ht₃ (hb.le.trans h))⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingScreened -/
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

open PacketEstimate Hard.Price

def Direct (f T : ℝ → ℝ) (a r : ℝ) := ∀ i j α k : ℤ,
    EntryGrid a (r-a) (T r-r) (f (T r)) i j α k →
    Screen i j α k → scrutinize i j α k →
    ∃ n < 11963, Matches n a (r-a) (T r-r) (f (T r))

theorem screened (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Geo.Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : Geo.Locations (R (p.fit T))) (hn : Location.Located (R (p.fit T)))
    (hc : JoinOne T (R (p.fit T)) r)
    (hd : Direct (R (p.fit T)) T a r)
    (h₁ : ∀ n < 11963, TraceCap n) (h₂ : ∀ n < 11963, KnotCap p n) :
    Entered (R (p.fit T)) T a b r ∧ b < 19.70 := by
  have hv : b < 12.92 → R (p.fit T) b < 0.22 := by
    intro h
    apply (hn.vertex b he.incoming.next.2.1).2.2
    rw [abs_of_pos (by linarith only [he.start.1,he.spacing.1] : 0 < b)]
    exact h.le
  obtain ⟨i,j,α,k,c,cs⟩ := select_cell ht hk hj he hr hs hm hn
  have ht' : ¬scrutinize i j α k := by
    intro h
    obtain ⟨n,hN,hc'⟩ := hd i j α k c cs h
    exact reject hN ht hp hk he hr hj.cut.2 hc' (h₁ _ hN) (h₂ _ hN)
  have hv' := arrival ht hk hj he hr hs hv (entry_test c ht') hc
  exact ⟨hv',by linarith only [he.start.2,he.spacing.2]⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingFrontShape -/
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

namespace Front
open Geo PacketEstimate
variable {q A F : ℝ}

structure Window (T : ℝ → ℝ) (a q : ℝ) : Prop where
  remote : ∀ x ≤ a+(-4), T x-a ≤ -5.59
  prior : ∀ x ≤ a, T x-a ≤ 0
  split : ∀ x ≤ a, T x-a ≤ -5.843 ∨ -0.175 ≤ T x-a
  near : ∀ x ∈ Icc (a-2.7) a, -0.042*(a-x) ≤ T x-a
  active : ∀ x ∈ Ico a (a+q), 0 ≤ T x-a ∧ T x-a ≤ 0.042*(x-a)

theorem branch_step (hr : Regular f a l r) (hl : l ≤ x) (hu : y ≤ r) (h : x ≤ y) :
    inverseBranch f a y-inverseBranch f a x ≤ 0.042*(y-x) := by
  rcases h.eq_or_lt with h|h
  · rw [h];simp
  let G := inverseBranch f a
  have hd : ∀ t ∈ Icc x y, DifferentiableAt ℝ G t :=
    fun t ht => (hr t (Icc_subset_Icc hl hu ht)).1.differentiableAt
  obtain ⟨z,hz,hh⟩ := exists_hasDerivAt_eq_slope G (deriv G) h
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt)
  have hm : deriv G z < 0.042 := (hr z ⟨hl.trans hz.1.le,hz.2.le.trans hu⟩).2.2.2.2
  rw [hh,div_lt_iff₀ (sub_pos.mpr h)] at hm
  exact hm.le

theorem interior_choice (hj : Junction f b a l)
    (ho : ∀ t, Wits.Opt 0.04 f t (T t)) (hx : x ∈ Ioc l a) :
    T x=inverseBranch f a x := by
  have hh := (hj.higher x (Ioc_subset_Icc_self hx)).1
  have hn : ¬Tie f x := fun h =>
    (ne_of_gt hx.1) ((hj.unique x ⟨hj.cut.1.trans hx.1.le,hx.2⟩).mp h)
  exact le_antisymm (le_of_not_gt (fun h => hn ⟨_,_,h,hh,ho x⟩))
    (le_of_not_gt (fun h => hn ⟨_,_,h,ho x,hh⟩))

theorem window (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r)
    (hs : PacketEstimate.Separated (R (p.fit T)) x a l) : Window T a (r-a) := by
  let f := R (p.fit T)
  have ho : ∀ t, Wits.Opt 0.04 f t (T t) := by
    intro t;rw [← hk];exact (Remote.canonical_policy ht).opt t
  have hy : l ≤ a := hj.cut.2
  have hz : a ≤ r := by linarith only [he.distance.1]
  have hh : T a = a := (interior_choice hj ho ⟨by linarith only [hj.right.1],le_rfl⟩).trans he.fixed
  have h₁ := (hj.lower l ⟨hj.cut.1,le_rfl⟩).1
  have h₂ := (hj.higher l ⟨le_rfl,hy⟩).1
  have h₃ : inverseBranch f a l ≤ a := by
    have hm := ordered (by norm_num) (by linarith only [hj.right.1] : l < a) h₂ (ho a)
    rwa [hh] at hm
  have prior (z) (hu : z < l) : T z-a ≤ -5.843 := by
    have hm := ordered (by norm_num) hu (ho z) h₁
    unfold f at h₃
    linarith only [hs.1,hm,h₃]
  have near (z) (hu : z ∈ Ioc l a) : -0.042*(a-z) ≤ T z-a := by
    have hm := branch_step hr hu.1.le hz hu.2
    rw [he.fixed] at hm
    rw [interior_choice hj ho hu]
    linarith only [hm]
  refine ⟨fun z hu => (prior z (by linarith only [hu,hj.right.2])).trans (by norm_num),?_,?_,?_,?_⟩
  · intro z hu
    have hm := mono_choice (by norm_num) ho hu
    linarith only [hm,hh]
  · intro z hu
    rcases lt_trichotomy z l with h|h|h
    · exact Or.inl (prior z h)
    · subst z
      obtain ⟨u,hu,v,hv,_,hc⟩ := hj.count
      have hl := (physical_branch ht hu ((hc u).mpr (Or.inl rfl))).1
      have hh' := (physical_branch ht hv ((hc v).mpr (Or.inr rfl))).1
      rcases (hc (T l)).mp (ho l) with h|h
      · left
        unfold f at h₃
        linarith only [hs.1,h₃,h,hl]
      right
      rw [h,← hh']
      linarith only [(abs_lt.mp (hr l ⟨le_rfl,hy.trans hz⟩).2.1).1]
    exact Or.inr (by linarith only [near z ⟨h,hu⟩,hj.right.2,h])
  · exact fun z hu => near z ⟨by linarith only [hu.1,hs.2.2],hu.2⟩
  intro z hu
  rw [add_sub_cancel] at hu
  have hm := branch_step hr hy hu.2.le hu.1
  rw [he.fixed] at hm
  have hd := (he.preceding z hu).1.unique (ho z) (he.outgoing z (Ico_subset_Icc_self hu)).1
  exact ⟨by linarith only [mono_choice (by norm_num) ho hu.1,hh],by rwa [hd]⟩

end Front
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingFrontMean_M -/
@[expose] public section

/-! ### V14SavingFrontMean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
def stepWeight (p : Parameters) (A Q : ℝ) (i : ℕ) :=
  weight p A Q (-lag (i+1)) (-lag i)
def stepShift (i : ℕ) := 0.042 * lag (i+1)
def M₀ (p : Parameters) (A Q : ℝ) := (tail p (A-2.7) - tail p (A+Q)) / tail p (A+Q)
def meanShift (p : Parameters) (A Q : ℝ) :=
    (∑ i ∈ Finset.range 27, stepShift i *
      (tail p (A-lag (i+1))-tail p (A-lag i))) / (M₀ p A Q * tail p (A+Q))

theorem lag_range {i : ℕ} (hi : i ∈ Finset.range 27) :
    0 ≤ lag i ∧ lag i ≤ lag (i+1) ∧ lag (i+1) ≤ 2.7 := by
  have hi' : i ≤ (26:ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : (i:ℝ) ≤ 26 := by exact_mod_cast hi'
  unfold lag
  push_cast
  exact ⟨by positivity,by linarith,by linarith⟩

theorem M₀_pos (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) : 0 < M₀ p A Q := by
  have he := span p (show A-2.7 ≤ A+Q by linarith)
  unfold M₀
  rw [← he]
  apply div_pos _ (tpos p _)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hh := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at hh
  linarith

theorem total_weight (p : Parameters) (A Q : ℝ) :
    (∑ i ∈ Finset.range 27, stepWeight p A Q i) + weight p A Q 0 Q = M₀ p A Q := by
  unfold stepWeight weight M₀
  simp only [← sub_eq_add_neg]
  rw [← Finset.sum_div,Finset.sum_range_sub (fun j => tail p (A-lag j))]
  rw [show lag 27 = 2.7 by norm_num [lag],show lag 0=0 by norm_num [lag],sub_zero,add_zero]
  ring

theorem weighted_shift (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) :
    (∑ i ∈ Finset.range 27, stepWeight p A Q i * stepShift i) =
      M₀ p A Q * meanShift p A Q := by
  have hw := M₀_pos p A hq
  have he (x : ℝ) : M₀ p A Q * (x/(M₀ p A Q * tail p (A+Q))) = x / tail p (A+Q) := by
    rw [← mul_div_assoc,mul_div_mul_left _ _ hw.ne']
  rw [meanShift,he]
  simp only [stepWeight,weight,← sub_eq_add_neg]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem step_nonneg (p : Parameters) (A Q : ℝ) {i : ℕ} (hi : i ∈ Finset.range 27) :
    0 ≤ stepWeight p A Q i ∧ 0 ≤ stepShift i := by
  obtain ⟨hl,hm,_⟩ := lag_range hi
  exact ⟨weight_nn p A Q (neg_le_neg hm),
    mul_nonneg (by norm_num : (0:ℝ) ≤ 0.042) (hl.trans hm)⟩

theorem shift_nn (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) : 0 ≤ meanShift p A Q := by
  apply nonneg_of_mul_nonneg_right _ (M₀_pos p A hq)
  rw [← weighted_shift p A hq]
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (step_nonneg p A Q hi).1 (step_nonneg p A Q hi).2)

theorem shifted_jensen (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) (hy : 1 ≤ y) :
    M₀ p A Q * bell (y+meanShift p A Q) ≤
    (∑ i ∈ Finset.range 27, stepWeight p A Q i * bell (y+stepShift i)) +
    weight p A Q 0 Q * bell y := by
  let b := meanShift p A Q
  let m := stepWeight p A Q
  let P := weight p A Q 0 Q
  let D := deriv bell (y+b)
  have hb := shift_nn p A hq
  have hx : 1 ≤ y+b := by unfold b; linarith
  have h1 : (∑ i ∈ Finset.range 27, (m i*(bell (y+b)-D*b)+m i*stepShift i*D))
      ≤ ∑ i ∈ Finset.range 27, m i*bell (y+stepShift i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hm,hg⟩ := step_nonneg p A Q hi
    have hh := bell_tangent hx (show 1 ≤ y+stepShift i by linarith)
    unfold m D
    linarith only [mul_le_mul_of_nonneg_left hh hm]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at h1
  have hw : (∑ i ∈ Finset.range 27, m i) = M₀ p A Q - P :=
    eq_sub_of_add_eq (total_weight p A Q)
  have he : (∑ i ∈ Finset.range 27, m i*stepShift i) = M₀ p A Q*b := weighted_shift p A hq
  rw [hw,he] at h1
  have h2 := mul_le_mul_of_nonneg_left (bell_tangent hx hy) (weight_nn p A Q hq)
  unfold P D m b at h1
  unfold b at h2
  linarith only [h1,h2]

end Wits.Gaussian.V14.Geo.Opening
end
end

/-! ### V14SavingFrontPosterior -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
theorem remote_deficit (hy : 1.5 ≤ y) (hu : u-a ≤ -5.843 ∨ -0.175 ≤ u-a) :
    (a-0.175-u)*φ u (a+y) ≤ 5.59*bell (y+5.59) := by
  rcases hu with hu|hu
  · have h1 : 5.59 ≤ a-u := by linarith
    have ht := deficit_mono hy (show (5.59:ℝ) ∈ Ici (5.59:ℝ) from le_refl (5.59:ℝ)) h1 h1
    have he : φ u (a+y) = bell (y+(a-u)) := by
      rw [φ,bell,normalize,normalize]
      unfold W
      ring_nf
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (phi_pos 0 _).le) ht
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (phi_pos _ _).le)
    (mul_nonneg (by norm_num) (phi_pos 0 _).le)

theorem near_amount (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4)
    (hq : q ∈ Icc (1.5:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : 1.5 ≤ y) :
    0.005*bell y ≤ ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have he := (source_value hp).le.trans (slab_mass hp ha hq.1)
  apply le_trans (mul_le_mul_of_nonneg_right he (show 0 ≤ bell y from (phi_pos 0 y).le))
  apply le_trans _ (setIntegral_le_integral (s := Ioc a (a+q))
    (piece_int ht.1.sig p _ _) (.of_forall fun x => piece_nn T _ _ _))
  have hh (x) (hx : x ∈ Ioc a (a+q)) (hr : x<a+q) :
      -(0:ℝ) ≤ T x-a ∧ T x-a ≤ y := by
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx.1.le,hr⟩
    exact ⟨by linarith,by linarith [hx.2,hq.2]⟩
  simpa only [add_zero] using piece_lower ht.1.sig p measurableSet_Ioc (fun _ h => h.2) hh

theorem loss_cap (ht : T ∈ p.canonical) (hw : Saving.Front.Window T a q)
    (hy : 1.5 ≤ y) :
    (a-0.175)*(∫ x, piece T (a+q) (a+y) x ∂p.source) -
      (∫ x, T x*piece T (a+q) (a+y) x ∂p.source) ≤ 5.59*bell (y+5.59) := by
  have hi := (piece_int ht.1.sig p (a+q) (a+y)).const_mul (a-0.175)
  have hj := weighted_signal ht (a+q) (a+y)
  have hu : (∫ _x, 5.59*bell (y+5.59) ∂p.source) = 5.59*bell (y+5.59) := by
    rw [integral_const,probReal_univ,one_smul]
  rw [← integral_const_mul,← integral_sub hi hj,← hu]
  apply integral_mono_ae (hi.sub hj) (integrable_const _)
  filter_upwards [cutoff_ae p (a+q)] with x hx
  rw [Pi.sub_apply,← sub_mul]
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 5.59) (show 0 ≤ bell (y+5.59) from (phi_pos 0 _).le)
  rcases le_or_gt x a with h1|h1
  · by_cases haz : x ∈ Iic (a+q)
    · rw [piece,indicator_of_mem haz]
      exact remote_deficit hy (hw.split x h1)
    simpa [piece,haz] using h0
  rcases lt_or_gt_of_ne hx with h2|h2
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith [(hw.active x ⟨h1.le,h2⟩).1])
      (piece_nn T _ _ _)) h0
  simpa [piece,show x ∉ Iic (a+q) from not_le.mpr h2] using h0

theorem posterior_lower (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4)
    (hq : q ∈ Icc (1.5:ℝ) 4.2) (hw : Saving.Front.Window T a q)
    (hy : 1.5 ≤ y) : -0.176 ≤ Packet.H p.source (Iic (a+q)) T (a+y)-a := by
  have h1 := near_amount ht hp ha hq hw hy
  have h2 := loss_cap ht hw hy
  have h3 := negligible hy
  rw [le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ ((density_data ht (a+q)).2 (a+y))
  rw [retained_first ht,prefix_integral ht.1.sig,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  linarith only [h1,h2,h3]

end Wits.Gaussian.V14.Geo.Opening
end
end

/-! ### V14SavingFrontPrefix -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
theorem remote_prefix (ht : Measurable T) (p : Parameters) (a q : ℝ)
    (hs : ∀ x ≤ a+(-4), T x-a ≤ -5.59) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    accum p T (a+q) (a+z) (a+(-4)) ≤ 150*bell (y+5.59) := by
  have hφ : 0 ≤ bell (y+5.59) := (phi_pos 0 _).le
  have hu : p.source.real (Iic (a+(-4))) ≤ 150 := by
    apply le_trans (measureReal_mono (subset_univ _))
    rw [probReal_univ]
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hφ)
  rw [show y+5.59 = y-(-5.59) by ring]
  exact piece_upper ht p measurableSet_Iic (fun x hx _ => hs x hx) hy (by linarith)

def slab (p : Parameters) (A Q y : ℝ) (i : ℕ) :=
  weight p A Q (knot Q i) (knot Q (i+1))*bell (y-0.042 * (knot Q (i+1)))

def envelope (p : Parameters) (A Q y : ℝ) :=
  (150*bell (y+5.59) + (tail p (A-4)-tail p A)*bell y +
    ∑ i ∈ Finset.range 42, (tail p (A+knot Q i)-tail p (A+knot Q (i+1)))*
      bell (y-0.042 * (knot Q (i+1))))/tail p (A+Q)

theorem slab_control (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    (accum p T (a+q) (a+z) (a+Q)-accum p T (a+q) (a+z) a)/tail p (a+q) ≤
      ∑ i ∈ Finset.range 42, slab p A Q y i := by
  let F := fun i => accum p T (a+q) (a+z) (a+knot Q i)/tail p (a+q)
  have h' : F 42-F 0 ≤ ∑ i ∈ Finset.range 42, slab p A Q y i := by
    rw [← Finset.sum_range_sub F 42]
    apply Finset.sum_le_sum
    intro i _
    have hd := (knot_le hQ i).1
    have he := (knot_le hQ (i+1)).1
    have hh : knot Q (i+1) ∈ Icc (0:ℝ) 4.2 := ⟨he.1,he.2.trans hQ.2⟩
    unfold F slab
    rw [← sub_div]
    apply step_upper ht hp ha hq (knot_le hQ i).2 he.2 _ hy
      (by linarith only [hc,hh.2])
    intro x hx hr
    have hv := hw.active x ⟨by linarith [hx.1,hd.1],hr⟩
    linarith only [hv.2,hx.2]
  have h0 : knot Q 0 = 0 := by simp [knot,hQ.1]
  have h1 : knot Q 42 = Q := by unfold knot;exact min_eq_right (by norm_num; linarith [hQ.2])
  unfold F at h'
  rwa [h1,h0,add_zero,← sub_div] at h'

theorem envelope_sum (p : Parameters) (A Q y : ℝ) :
    envelope p A Q y = 150*bell (y+5.59)/tail p (A+Q) + weight p A Q (-4) 0*bell y +
      ∑ i ∈ Finset.range 42, slab p A Q y i := by
  unfold envelope slab weight
  rw [add_div,add_div,Finset.sum_div,add_zero,show A+(-4)=A-4 by ring]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem prefix_bound (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    Packet.P p.source (Iic (a+q)) T (a+z) ≤ envelope p A Q y := by
  have h0 := remote_prefix ht p a q hw.remote hy hc
  have h1 := step_upper ht hp ha hq (by norm_num : (-4:ℝ) ≤ 0) hQ.1
    (c:=0) (fun x hx _ => hw.prior x (by linarith [hx.2])) hy (by linarith)
  rw [add_zero,sub_zero] at h1
  have h2 := slab_control ht hp ha hq hQ hw hy hc
  have hφ : 0 ≤ bell (y+5.59) := (phi_pos 0 _).le
  have h3 : tail p (A+Q) ≤ tail p (a+q) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h4 := (div_le_div_of_nonneg_right h0 (tpos p (a+q)).le).trans
    (div_le_div_of_nonneg_left (by positivity) (tpos p _) h3)
  rw [prefix_integral ht,envelope_sum,← piece_whole T p (by linarith : a+q ≤ a+Q)]
  unfold accum at h1 h2 h4
  rw [sub_div] at h1 h2
  linarith only [h1,h2,h4]

end Wits.Gaussian.V14.Geo.Opening
end
end

/-! ### V14SavingFrontSwitch -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}

theorem cap (ht : T ∈ p.canonical)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : PacketEstimate.Regular (R (p.fit T)) a l r) (hl : l ≤ a) :
    ∀ x < r, T x ≤ a+0.175 := by
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hh := (hr r ⟨hl.trans (by linarith only [he.distance.1]),le_rfl⟩).2.1
  rw [he.left] at hh
  intro x hx
  have hb : BddAbove (T '' Iio r) :=
    ⟨T r,by rintro _ ⟨y,hy,rfl⟩;exact hm (le_of_lt hy)⟩
  have hv : T x ≤ leftSignal T r := le_csSup hb (mem_image_of_mem T hx)
  linarith only [(abs_lt.mp hh).2,hv]

theorem no_margin (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hh : ∀ x < r, T x ≤ a+0.175) (v : ℝ) : margin p T r v ≤ 0 := by
  have h := lemma_S3_6 p ht.1 ht.2.1 hh
  dsimp only at h
  rw [hk] at h
  exact sub_nonpos.mpr (h.1 v)

variable {M N D V β : ℝ}

theorem pressure (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hc : ∀ x < r, T x ≤ a+0.175) (hu' : 4.60 < u-a)
    (hm : 0 < M) (hn : 0 < N)
    (hb : ∀ y ∈ Ici (a+1), M*φ (a-β) y ≤ Packet.P p.source (Iic r) T y)
    (hβ : 0 ≤ β) (hd : d ≤ u-a) (hu : u-a ≤ D) (hv : R (p.fit T) u ≤ V) :
    M*((max (d-0.175) 0)^2*(overlap (D+β) N-N*TableBound.Q (d-1))-N*V) ≤
      Packet.L p.source (Iic r) T (p.fit T) := by
  obtain ⟨hp,hh⟩ := density_data ht r
  have hm' := mul_pos hm hn
  have h1 := retained_overlap hp hh hm hn hb hd hu (by linarith)
  have h := lemma_S3_6 p ht.1 ht.2.1 hc
  dsimp only at h
  rw [hk] at h
  have h2 := h.2 u (a+1) (M*N) (by linarith only [hu']) hm'.le
  have h4 := pressure_product (setIntegral_nonneg measurableSet_Ici
    (fun y _ => (sum_harm (hh y) (mul_pos hm' (phi_pos u y)).le).1)) h1
    (mul_le_mul_of_nonneg_left hv hm'.le)
    (show 0 ≤ u-(a+0.175) by linarith only [hu'])
    (show d-0.175 ≤ u-(a+0.175) by linarith)
  exact (le_of_eq (by ring)).trans (h4.trans h2)


end Wits.Gaussian.V14.Geo.Opening
end
end
end

/- Source module: V14SavingFrontRisk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
theorem active_cost (ht : T ∈ p.canonical) (hw : Saving.Front.Window T a q) (hu : q ≤ 4.2)
    (hθ : 0.5 ≤ θ) (z : ℝ) :
    (∫ x in Ioi a, fee T (a+q) (a+z) (a+θ) x ∂p.source) ≤
      θ^2*(∫ x in Ioi a, piece T (a+q) (a+z) x ∂p.source) := by
  rw [← integral_const_mul]
  apply integral_mono_ae (fee_int ht _ _ _).integrableOn
    ((piece_int ht.1.sig p _ _).const_mul (θ^2)).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (cutoff_ae p (a+q))] with x hx hn
  by_cases hh : x ∈ Iic (a+q)
  · have hx' : a < x := hx
    have hxr := lt_of_le_of_ne (show x ≤ a+q from hh) hn
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx'.le,hxr⟩
    exact mul_le_mul_of_nonneg_right (active_fee hθ ⟨h1,by linarith⟩) (piece_nn T _ _ _)
  simp [fee,piece,hh]

theorem active_total (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) :
    (∫ x in Ioi a, fee T (a+q) (a+z) (a+θ) x ∂p.source)/tail p (a+q)
      ≤ θ^2 * ∑ i ∈ Finset.range 42, slab p A Q y i := by
  have hi := piece_int ht.1.sig p (a+q) (a+z)
  have he := integral_add_compl (s:=Iic a) measurableSet_Iic hi
  have hh := slab_control ht.1.sig hp ha hq hQ hw hy hc
  rw [compl_Iic] at he
  unfold accum at hh
  rw [piece_whole T p (by linarith : a+q ≤ a+Q),← he,add_sub_cancel_left] at hh
  apply le_trans (div_le_div_of_nonneg_right (active_cost ht hw (hq.trans hQ.2) hθ z) (tpos p _).le)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem old_cost (ht : T ∈ p.canonical) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Iic (a+(-4)), fee T (a+q) (a+z) (a+θ) x ∂p.source)
      ≤ θ^2*(150*bell (y+5.59)) := by
  have hn : 0 ≤ θ^2*(150*bell (y+5.59)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (phi_pos 0 _).le)
  have h1 : p.source.real (Iic (a+(-4))) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  apply le_trans _ (mul_le_of_le_one_left hn h1)
  rw [mass_const]
  apply setIntegral_mono_on (fee_int ht _ _ _).integrableOn (integrable_const _) measurableSet_Iic
  intro x hx
  by_cases h : x ∈ Iic (a+q)
  · rw [fee,piece,indicator_of_mem h]
    exact earlier_fee hθ hc hy hh (hw.remote x hx)
  simpa [fee,piece,h] using hn

theorem recent_cost (ht : T ∈ p.canonical) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Ioc (a+(-4)) a, fee T (a+q) (a+z) (a+θ) x ∂p.source)
      ≤ p.source.real (Ioc (a+(-4)) a)*(θ^2*bell y) := by
  rw [mass_const]
  apply setIntegral_mono_on (fee_int ht _ _ _).integrableOn (integrable_const _) measurableSet_Ioc
  intro x hx
  by_cases h : x ∈ Iic (a+q)
  · rw [fee,piece,indicator_of_mem h]
    exact left_fee hθ hc hy hh (hw.prior x hx.2)
  have hn : 0 ≤ θ^2*bell y := mul_nonneg (sq_nonneg _) (phi_pos 0 _).le
  simpa [fee,piece,h] using hn

theorem past_total (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : 0 ≤ Q) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Iic a, fee T (a+q) (a+z) (a+θ) x ∂p.source)/tail p (a+q)
      ≤ θ^2*(150*bell (y+5.59)/tail p (A+Q) + weight p A Q (-4) 0*bell y) := by
  have hd : Disjoint (Iic (a+(-4))) (Ioc (a+(-4)) a) :=
    disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx hy.1)
  have hu : Iic a = Iic (a+(-4)) ∪ Ioc (a+(-4)) a := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt x (a+(-4)) with hx|hx
      · exact Or.inl hx
      exact Or.inr ⟨hx,h⟩
    rintro (h|⟨_,h⟩) <;> linarith
  have hi := fee_int ht (a+q) (a+z) (a+θ)
  rw [hu,setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn,add_div,mul_add]
  apply add_le_add
  · have hs : tail p (A+Q) ≤ tail p (a+q) := measureReal_mono (Ioi_subset_Ioi (by linarith))
    have hn : 0 ≤ θ^2*(150*bell (y+5.59)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (phi_pos 0 _).le)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (old_cost ht hw hy hc hθ hh) (tpos p _).le).trans
      (div_le_div_of_nonneg_left hn (tpos p _) hs)
  have hb := block_mono (L:=-4) hp ha hq hQ
  rw [add_zero,add_zero] at hb
  have hp' := div_le_div_of_nonneg_right (recent_cost ht hw hy hc hθ hh) (tpos p (a+q)).le
  rw [weight_eq p A Q (by norm_num : (-4:ℝ) ≤ 0),add_zero]
  have hn : 0 ≤ θ^2*bell y := mul_nonneg (sq_nonneg _) (phi_pos 0 _).le
  refine hp'.trans ?_
  convert mul_le_mul_of_nonneg_right hb hn using 1 <;> ring

theorem retained_cost (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    Packet.P p.source (Iic (a+q)) T (a+z) *
      (a+θ-Packet.H p.source (Iic (a+q)) T (a+z))^2 ≤ θ^2*envelope p A Q y := by
  apply le_trans (conditional_jensen ht _ _ _)
  have hi := fee_int ht (a+q) (a+z) (a+θ)
  rw [← integral_add_compl (s:=Iic a) measurableSet_Iic hi,compl_Iic,add_div,envelope_sum,mul_add]
  exact add_le_add (past_total ht hp ha hq hQ.1 hw hy hc hθ hh)
    (active_total ht hp ha hq hQ hw hy hc hθ)

end Wits.Gaussian.V14.Geo.Opening
end
end

/- Source module: V14SavingFrontMix -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
theorem crude_mix {P H : ℝ} (hp : 0 < P) (hq : 0 < q)
    (ha : P ≤ A) (hb : q ≤ B) (hl : -0.176 ≤ H) (hu : H ≤ v) :
    harm P q*(v-H)^2 ≤ (v+0.176)^2 * harm A B := by
  have h1 : harm P q ≤ harm A B := by
    apply le_trans (lower_harm hp hq.le ha)
    rw [show harm A q = harm q A by unfold harm;ring,show harm A B = harm B A by unfold harm;ring]
    exact lower_harm hq (hp.le.trans ha) hb
  rw [mul_comm (harm P q)]
  exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) 2)
    h1 (sum_harm hp hq.le).1 (sq_nonneg _)

theorem branch_mix (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ≤ 4.2) (h0 : a ∈ Icc (4:ℝ) 11.4) (h1 : 1.5 ≤ q)
    (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hv : 6.19 ≤ v) (hB : φ (a+v) (a+z) ≤ B) :
    let P := Packet.P p.source (Iic (a+q)) T (a+z)
    let H := Packet.H p.source (Iic (a+q)) T (a+z)
    let U := envelope p A Q y
    let θ := v*B/(U+B)
    let F := harm P (φ (a+v) (a+z))*(a+v-H)^2
    F ≤ (v+0.176)^2*harm U B ∧ (max (2/y) 0.5 ≤ θ → F ≤ v^2*harm U B) := by
  have h2 : Q ∈ Icc (0:ℝ) 4.2 := ⟨by linarith,hQ⟩
  have hu := prefix_bound ht.1.sig hp ha hq h2 hw hy hc
  have hP := (density_data ht (a+q)).2 (a+z)
  have hφ := phi_pos (a+v) (a+z)
  have hl := posterior_lower ht hp h0 ⟨h1,hq.trans hQ⟩ hw (hc.trans hy)
  have hT (x) (h : x<a+q) : T x ≤ a+0.72 := by
    rcases le_total x a with hx|hx
    · linarith [hw.prior x hx]
    linarith only [(hw.active x ⟨hx,h⟩).2,h,hq,hQ]
  have hh := kept_upper (source_halves p (a+q)).1 ht.1.sig hT (a+z)
  dsimp only
  constructor
  · rw [show a+v-Packet.H p.source (Iic (a+q)) T (a+z) =
      v-(Packet.H p.source (Iic (a+q)) T (a+z)-a) by ring]
    exact crude_mix hP hφ hu hB hl (by linarith)
  intro h
  have h3 := (le_max_right _ _).trans h
  have h4 := (div_le_iff₀ (by linarith : 0 < y)).mp ((le_max_left _ _).trans h)
  exact sharp_mix hP hφ (hP.trans_le hu) hB rfl (retained_cost ht hp ha hq h2 hw hy hc h3 h4)

theorem observation_box (hz : z ∈ Icc y (y+0.005)) :
    φ (a+v) (a+z) ≤ bell (max 0 (max (y-v) (v-(y+0.005)))) := by
  apply displaced_pdf (le_max_left _ _)
  exact max_le (abs_nonneg _) (max_le (by linarith [hz.1,le_abs_self (z-v)])
    (by linarith [hz.2,neg_le_abs (z-v)]))

end Wits.Gaussian.V14.Geo.Opening
end
end

/- Source module: V14SavingFrontObservations -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
def obs (n : ℕ) : ℝ := 1.5+(n:ℝ)*0.005

theorem obs_lo (n : ℕ) : 1.5 ≤ obs n := by
  unfold obs
  exact le_add_of_nonneg_right (by positivity)

theorem next_obs (n : ℕ) : obs (n+1) = obs n+0.005 := by
  unfold obs
  rw [Nat.cast_succ]
  ring

def obsCap (p : Parameters) (A Q v y : ℝ) :=
  let U := envelope p A Q y
  let B := bell (max 0 (max (y-v) (v-(y+0.005))))
  if max (2/y) 0.5 ≤ v*B/(U+B) then v^2*harm U B else (v+0.176)^2*harm U B

def obsTable (p : Parameters) (A Q v : ℝ) :=
  (∑ i ∈ Finset.range 2500, 0.005*obsCap p A Q v (obs i)) + debit (v-1.5) + debit (14-v)

theorem obs_point (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ≤ 4.2) (h0 : a ∈ Icc (4:ℝ) 11.4) (h1 : 1.5 ≤ q)
    (hw : Saving.Front.Window T a q) (hc : 1.5 ≤ y) (hv : 6.19 ≤ v)
    (hz : z ∈ Icc y (y+0.005)) :
    observation_loss p T (a+q) a v z ≤ obsCap p A Q v y := by
  have hb := branch_mix ht hp ha hq hQ h0 h1 hw hz.1 hc hv (observation_box hz)
  dsimp only [obsCap,observation_loss]
  split
  · exact hb.2 (by assumption)
  exact hb.1

theorem obs_sum {C : ℝ → ℝ} (hi : Integrable f)
    (hb : ∀ y, 1.5 ≤ y → ∀ z ∈ Icc y (y+0.005), f z ≤ C y) (n : ℕ) :
    (∫ x in (1.5:ℝ)..obs n, f x) ≤ ∑ i ∈ Finset.range n, 0.005*C (obs i) := by
  induction n with
  | zero => simp [obs]
  | succ n ih =>
    rw [next_obs,Finset.sum_range_succ,← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=obs n)) hi.intervalIntegrable]
    refine add_le_add ih ?_
    have hh := intervalIntegral.integral_mono_on (by linarith : obs n ≤ obs n+0.005)
      hi.intervalIntegrable intervalIntegrable_const (hb _ (obs_lo n))
    rwa [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hh

theorem obs_total {C : ℝ → ℝ} (h0 : ∀ z, 0 ≤ f z)
    (hb : ∀ y, 1.5 ≤ y → ∀ z ∈ Icc y (y+0.005), f z ≤ C y)
    (hl : (∫ x in Iio (1.5:ℝ), f x) ≤ l) (hu : (∫ x in Ioi (14:ℝ), f x) ≤ u) :
    (∫ x, f x) ≤ (∑ i ∈ Finset.range 2500, 0.005*C (obs i)) + l + u := by
  by_cases hi : Integrable f
  · have hh := obs_sum hi hb 2500
    rw [show obs 2500=14 by norm_num [obs],intervalIntegral.integral_of_le (by norm_num)] at hh
    have he := integral_add_compl (s:=Iic (1.5:ℝ)) measurableSet_Iic hi
    have hs : Ioi (1.5:ℝ) = Ioc 1.5 14 ∪ Ioi 14 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · intro h
        rcases le_or_gt x 14 with h1|h1
        · exact Or.inl ⟨h,h1⟩
        exact Or.inr h1
      rintro (⟨h,_⟩|h) <;> linarith
    have hd : Disjoint (Ioc (1.5:ℝ) 14) (Ioi 14) :=
      disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
    rw [compl_Iic,integral_Iic_eq_integral_Iio,hs,setIntegral_union hd measurableSet_Ioi
      hi.integrableOn hi.integrableOn] at he
    linarith only [he,hl,hh,hu]
  rw [integral_undef hi]
  have hh : 0 ≤ (∑ i ∈ Finset.range 2500, 0.005*C (obs i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num)
      ((h0 (obs i)).trans (hb _ (obs_lo i) _ ⟨le_rfl,by linarith⟩))
  exact add_nonneg (add_nonneg hh ((integral_nonneg h0).trans hl)) ((integral_nonneg h0).trans hu)

theorem obs_upper (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5) (ha : a ≤ A)
    (hq : q ≤ Q) (hQ : Q ≤ 4.2) (h0 : a ∈ Icc (4:ℝ) 11.4) (h1 : 1.5 ≤ q)
    (hw : Saving.Front.Window T a q) (hv : v ∈ Icc (6.19:ℝ) 7.4) :
    (∫ z, harm (Packet.P p.source (Iic (a+q)) T z) (φ (a+v) z) *
      (a+v-Packet.H p.source (Iic (a+q)) T z)^2) ≤ obsTable p A Q v := by
  rw [← integral_add_left_eq_self _ a]
  have hr : 5.5 ≤ a+q := by linarith [h0.1]
  have he : |a| ≤ 11.4 := abs_le.mpr ⟨by linarith [h0.1],h0.2⟩
  exact obs_total (C:=obsCap p A Q v) (loss_nonnegative ht (a+q) a v)
    (fun _ hc _ hz => obs_point ht hp ha hq hQ h0 h1 hw hc hv.1 hz)
    (below_tail ht hk hp hr he hv) (above_tail ht hk hp hr he hv)

end Wits.Gaussian.V14.Geo.Opening
end
end

/- Source module: V14SavingFrontTable -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
def testDebit (p : Parameters) (i j : ℝ) :=
  let v := sendTo i j
  0.04*(rightEffort p (rLeft i j) (v-(j+1)/40)+leftEffort p (rRight i j) (v-j/40)) +
    obsTable p ((i+1)/10) ((j+1)/40) v

def tableDelta (p : Parameters) (i j : ℝ) (q : ℕ → ℝ) (gain : ℝ) :=
  lowerTable p (rLeft i j) (rRight i j) q + gain - testDebit p i j

theorem table_upper (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hw : Saving.Front.Window T a (r-a))
    (hi : aCell a i) (hj : j ∈ Icc (60:ℝ) 167) (hr : 40*(r-a) ∈ Icc j (j+1))
    {q : ℕ → ℝ} (hq : ∀ n ≤ 80, q n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)))
    (hl : l ≤ Packet.L p.source (Iic r) T (p.fit T)) :
    tableDelta p i j q l ≤ margin p T r (testSignal a i j) := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hi
  obtain ⟨h5,h6⟩ := hj
  obtain ⟨h7,h8⟩ := hr
  have hA : a ∈ Icc (4:ℝ) 11.4 := by constructor <;> linarith
  have hu : a ≤ (i+1)/10 := by linarith
  have hQ : (j+1)/40 ≤ 4.2 := by linarith
  have hq' : r-a ∈ Icc (j/40) ((j+1)/40) := by constructor <;> linarith
  have hv : sendTo i j ∈ Icc (6.19:ℝ) 7.4 ∧ 0 < sendTo i j-(j+1)/40 :=
    offset_le (by constructor <;> linarith) (by constructor <;> linarith)
  have hR : r ∈ Icc (rLeft i j) (rRight i j) := by
    unfold rLeft rRight
    constructor <;> linarith
  have hz := source_table ht hp (by rw [hk];norm_num) hR (by constructor <;> linarith) hq
  have he := trial_upper hp hR hq' (sub_pos.mp hv.2).le
  have ho := obs_upper ht hk hp hu hq'.2 hQ hA (by linarith) hw hv.1
  rw [add_sub_cancel] at ho
  rw [sub_sub_cancel] at he
  exact sub_le_sub (add_le_add hz hl) (add_le_add
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 0.04)) ho)

end Wits.Gaussian.V14.Geo.Opening
end
end

/- Source module: V14SavingFrontIncome -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
theorem negative_income (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hw : Saving.Front.Window T a q) (hy : 1 ≤ y) :
    (∑ i ∈ Finset.range 27, stepWeight p A Q i * bell (y+stepShift i)) ≤
      (accum p T (a+q) (a+y) a-accum p T (a+q) (a+y) (a-2.7))/tail p (a+q) := by
  let F := fun i => -accum p T (a+q) (a+y) (a+(-lag i))/tail p (a+q)
  have h' : (∑ i ∈ Finset.range 27, stepWeight p A Q i * bell (y+stepShift i)) ≤ F 27-F 0 := by
    rw [← Finset.sum_range_sub F 27]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h0,h1,h2⟩ := lag_range hi
    unfold F stepWeight stepShift
    rw [← sub_div,neg_sub_neg]
    apply step_lower ht hp ha hq (neg_le_neg h1) (by linarith)
    intro x hx _
    have he : x ∈ Icc (a-2.7) a := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact ⟨by linarith only [hw.near x he,hx.1],by linarith [hw.prior x he.2]⟩
  unfold F at h'
  rw [show lag 27 = 2.7 by norm_num [lag],show lag 0=0 by norm_num [lag],
    neg_zero,add_zero,← sub_div,neg_sub_neg,show a+(-2.7) = a-2.7 by ring] at h'
  exact h'

theorem positive_income (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hu : q ≤ 4.2) (hw : Saving.Front.Window T a q) (hy : 1 ≤ y) :
    weight p A Q 0 Q * bell y ≤
      (accum p T (a+q) (a+y) (a+Q)-accum p T (a+q) (a+y) a)/tail p (a+q) := by
  have he (x) (hx : x ∈ Ioc (a+0) (a+Q)) (h : x<a+q) :
      -(0:ℝ) ≤ T x-a ∧ T x-a ≤ y := by
    have hx' : a ≤ x := by linarith [hx.1]
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx',h⟩
    exact ⟨by linarith,by linarith⟩
  simpa only [add_zero] using step_lower ht hp ha hq hQ le_rfl he

theorem lower_envelope (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hu : q ≤ 4.2) (hw : Saving.Front.Window T a q) :
    ∀ y ∈ Ici (a+1), M₀ p A Q * φ (a-meanShift p A Q) y ≤ Packet.P p.source (Iic (a+q)) T y := by
  intro z hz
  let y := z-a
  have hy : 1 ≤ y := by unfold y;linarith [show a+1 ≤ z from hz]
  have hs : φ (a-meanShift p A Q) z = bell (y+meanShift p A Q) := by
    unfold φ bell y
    rw [normalize,normalize]
    unfold W
    ring_nf
  have h1 := negative_income ht hp ha hq hQ hw hy
  have h2 := positive_income ht hp ha hq hQ hu hw hy
  have h3 := shifted_jensen p A hQ hy
  have h4 : 0 ≤ accum p T (a+q) (a+y) (a-2.7) :=
    integral_nonneg (fun x => piece_nn T _ _ x)
  have h5 : accum p T (a+q) (a+y) (a+Q) ≤ ∫ x, piece T (a+q) (a+y) x ∂p.source :=
    setIntegral_le_integral (piece_int ht p _ _) (.of_forall fun x => piece_nn T _ _ _)
  rw [hs,prefix_integral ht]
  rw [show z = a+y by unfold y;ring]
  refine le_trans (h3.trans (add_le_add h1 h2)) ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h4,h5]) (tpos p _).le

end Wits.Gaussian.V14.Geo.Opening
end
end

/- Source module: V14SavingFrontPrices -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}

variable {M N D : ℝ}

theorem pressure_bound (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hx : 4.60 < u-a) (hc : ∀ x < r, T x ≤ a+0.175)
    (hw : Saving.Front.Window T a (r-a))
    (ha : A ≤ a) (hq : Q ≤ r-a) (hQ : 0 ≤ Q)
    (hu : r-a ≤ 4.2) (hd : d ≤ u-a) (hD : u-a ≤ D)
    (hm : R (p.fit T) u ≤ M) (hn : 0 < N) :
    M₀ p A Q * ((max (d-0.175) 0)^2 *
      (overlap (D+meanShift p A Q) N-N*TableBound.Q (d-1))-N*M)
      ≤ Packet.L p.source (Iic r) T (p.fit T) := by
  have h1 := lower_envelope ht.1.sig hp ha hq hQ hu hw
  rw [add_sub_cancel] at h1
  exact pressure ht hk hc hx (M₀_pos p A hQ) hn h1 (shift_nn p A hQ) hd hD hm

def press (p : Parameters) (i j α k N : ℝ) :=
  max 0 (M₀ p (i/10) (j/40) * ((max ((j+α)/40-0.175) 0)^2 *
      (overlap ((j+α+2)/40+meanShift p (i/10) (j/40)) N-N*TableBound.Q ((j+α)/40-1))-
      N*((k+1)/100)))

variable {i j α k : ℝ}

theorem first_price (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (he : Exterior (R (p.fit T)) T a b r) (hc : ∀ x < r, T x ≤ a+0.175)
    (hw : Saving.Front.Window T a (r-a))
    (hm : Saving.EntryGrid a (r-a) (T r-r) (R (p.fit T) (T r)) i j α k) (hn : 0 < N) :
    press p (i+40) j α k N ≤ Packet.L p.source (Iic r) T (p.fit T) := by
  refine max_le (cap_nonneg ht r) (pressure_bound ht hp hk he.displacement.1 hc hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn)
  all_goals linarith only [he.distance.2,hm.a_mem.1,hm.q_mem.1,hm.q_mem.2,hm.q_index.1,
    hm.D_mem.1,hm.D_mem.2,hm.V_mem.2]


end Wits.Gaussian.V14.Geo.Opening
end
end

/- Source module: V14SavingFrontFlight -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}

variable {i j α k : ℝ}

theorem future_rows (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hg : Saving.EntryGrid a (r-a) (T r-r) (R (p.fit T) (T r)) i j α k) :
    ∀ n ≤ 80, certLine α k n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hm : Monotone (p.fit T) := post_mono _
  obtain ⟨B,hb,hw⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |p.fit T y| ≤ 2*|y|+B :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  intro n hn
  let d := (n:ℝ)/10
  let e := T (r+d)-T r
  have h : 0 ≤ e := sub_nonneg.mpr (mono_choice (by norm_num) ho
    (le_add_of_nonneg_right (by unfold d;positivity)))
  have he := later_risks hc hm hb hw (ho r) h
  have hl := flight_bound (cert_flight α k) (Ico_subset_Icc_self hg.D_mem) hg.V_mem h he hn
  rw [costAt,sourceKnot,show (n:ℝ)*0.1=d by unfold d;ring,row]
  apply Icc_subset_Icc le_rfl _ hl
  refine le_of_eq ?_
  change R (p.fit T) (T r+e)+0.04*(T r-r+e-d)^2 = _
  unfold e
  rw [add_sub_cancel]
  unfold d
  ring


end Wits.Gaussian.V14.Geo.Opening
end
end

/- Source module: V14SavingFrontComparison -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}

variable {i j α k : ℝ}

theorem real_debit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (he : Exterior (R (p.fit T)) T a b r) (hc : ∀ x < r, T x ≤ a+0.175)
    (hw : Saving.Front.Window T a (r-a))
    (hg : Saving.EntryGrid a (r-a) (T r-r) (R (p.fit T) (T r)) i j α k)
    (N : ℝ) (hn : 0 < N) :
    tableDelta p (i+40) j (certLine α k) (press p (i+40) j α k N) ≤ 0 := by
  have hK : p.k^2=0.04 := by rw [hk];norm_num
  have h1 : aCell a (i+40) := by
    unfold aCell
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hg.a_index.1,hg.a_index.2,hg.a_mem.1,hg.a_mem.2]
  exact (table_upper ht hk hp hw h1 ⟨by linarith only [hg.q_index.1],by linarith only [hg.q_index.2]⟩
    (Ico_subset_Icc_self hg.q_mem) (future_rows ht hK hg)
    (first_price ht hp hK he hc hw hg hn)).trans (no_margin ht hK hc _)

def costCheck (p : Parameters) (i j t k : ℕ) : Prop :=
  ∃ N > 0, 0.0005002 < tableDelta p ((i:ℝ)+40) j (certLine t k) (press p ((i:ℝ)+40) j t k N)

def CaseId (i j t k : ℕ) : Prop :=
  ∃ n < 11963, let v := Saving.Hard.row n
               Saving.Hard.I v = i ∧ Saving.Hard.J v = j ∧
                 Saving.Hard.D v = t ∧ Saving.Hard.V v = k

def Entire (p : Parameters) : Prop :=
  ∀ i j t k : ℕ, i ≤ 73 → 86 ≤ j → j ≤ 166 → t ≤ 200 → k ≤ 31 →
    Saving.Screen i j t k → Saving.scrutinize i j t k → costCheck p i j t k ∨ CaseId i j t k

theorem direct_test (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hj : PacketEstimate.Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : PacketEstimate.Regular (R (p.fit T)) a l r)
    (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hc : Entire p) : Saving.Direct (R (p.fit T)) T a r := by
  have hK : p.k^2=0.04 := by rw [hk];norm_num
  have hw := Saving.Front.window ht hK hj he hr hs
  have hf := cap ht he hr hj.cut.2
  intro i j t k hg h₁ h₂
  have hi : (0:ℤ) ≤ i ∧ i ≤ 73 := by
    exact ⟨by exact_mod_cast hg.a_index.1,by exact_mod_cast hg.a_index.2⟩
  have hj' : (86:ℤ) ≤ j ∧ j ≤ 166 := by
    exact ⟨by exact_mod_cast hg.q_index.1,by exact_mod_cast hg.q_index.2⟩
  have ht' : (0:ℤ) ≤ t ∧ t ≤ 200 := by
    exact ⟨by exact_mod_cast hg.D_index.1,by exact_mod_cast hg.D_index.2⟩
  have hk' : (0:ℤ) ≤ k ∧ k ≤ 31 := by
    exact ⟨by exact_mod_cast hg.V_index.1,by exact_mod_cast hg.V_index.2⟩
  lift i to ℕ using hi.1
  lift j to ℕ using (show 0 ≤ j by omega)
  lift t to ℕ using ht'.1
  lift k to ℕ using hk'.1
  simp only [Int.cast_natCast] at hg h₁ h₂
  rcases hc i j t k (by omega) (by omega) (by omega) (by omega) (by omega) h₁ h₂ with h|h
  · obtain ⟨N,hN,hf'⟩ := h
    have hh := real_debit ht hp hk he hf hw hg N hN
    exact False.elim (by linarith only [hf',hh])
  obtain ⟨n,hn,hi',hj'',ht'',hk''⟩ := h
  refine ⟨n,hn,?_⟩
  unfold Saving.Matches
  dsimp only
  rwa [hi',hj'',ht'',hk'']


end Wits.Gaussian.V14.Geo.Opening
end
end
