/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Central
public import Wits.GainInverse
public import Wits.GaussianRisk
public import Wits.Projection
public import Wits.Suffix
public import Wits.TraceCheck
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterWide13Rates
public import WitsBenchmark.V14OuterControl12
public import WitsBenchmark.V14OuterPhase12
public import WitsBenchmark.V14OuterNominalStart
public import WitsBenchmark.V14OuterGapCheck
public import Wits.Central
public import Wits.GainInverse
public import Wits.GaussianRisk
public import Wits.Projection
public import Wits.Suffix
public import Wits.TraceCheck

public import WitsBenchmark.V14OuterStart
public import WitsBenchmark.V14InlineTransferCutSpeed_M


public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13



public import WitsBenchmark.V14InlineTransferXLift
public import Mathlib.Lean.Expr.Basic
public import Mathlib.Tactic.Linarith
public import Wits.BoxActual
public import Wits.BoxMoment
public import Wits.TracePosterior
public import Wits.V11Growth
public import WitsBenchmark.V14OuterE22Interior
public import WitsBenchmark.PracRebase
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.V14OuterE22Restriction
public import Wits.Packets
public import WitsBenchmark.V14InlineTransferZZMass
public import WitsBenchmark.V14InlineTransferRow
public import WitsBenchmark.V13ActTriangle_T_M
public import WitsBenchmark.V14InlineTransferZEnvSixth_M



/- Source module: V14OuterE22Alignment -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Align

def basis : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k+2 => -basis k

def val (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | c::C => basis k*c+val (k+1) C

theorem zero_basis (k : ℕ) : cheb k 0 = (basis k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basis,cheb]
  | one => simp [basis,cheb]
  | more k ih _ => rw [basis,cheb,ih];simp

theorem zero_curve (k : ℕ) (C : List ℤ) : evaluate 0 ordinate k C = ordinate (val k C) := by
  induction C generalizing k with
  | nil => simp [val,ordinate,evaluate]
  | cons c C ih =>
    rw [val,evaluate,ih,zero_basis]
    unfold ordinate
    push_cast
    ring

theorem zero_profile (z : ℝ) (B : Polynomial) (k : ℕ) :
    evaluate z (evaluate 0 ordinate 0) k B = evaluate z ordinate k (B.map (val 0)) := by
  induction B generalizing k with
  | nil => rfl
  | cons b B ih => rw [List.map_cons,evaluate,evaluate,ih,zero_curve]

theorem match_cuts : ∀ i, val 0 (Wide13.cuts i) = val 0 (Local13.cuts i) := by decide +kernel
theorem match_cells : ∀ i, (Wide13.cells i).map (val 0) =
    (Local13.cells i).map (val 0) := by decide +kernel
theorem match_values : ∀ i, val 0 (Wide13.constant i) = val 0 (Local13.constant i) := by decide +kernel

theorem arguments : Wide13.argument phase = 0 ∧ Local13.argument phase = 0 := by
  simp [Wide13.argument,Local13.argument,phase]

theorem cuts (i : Fin 14) :
    Wide13.location i (Wide13.argument phase) = Local13.location i (Local13.argument phase) := by
  rw [arguments.1,arguments.2,Wide13.location,Local13.location,curve,curve,zero_curve,
    zero_curve,match_cuts]

theorem cells (i : Fin 13) (z : ℝ) : trial (Wide13.cells i) (Wide13.argument phase) z =
    trial (Local13.cells i) (Local13.argument phase) z := by
  rw [arguments.1,arguments.2,trial,trial,zero_profile,zero_profile,match_cells]

theorem values (i : Fin 13) :
    Wide13.value i (Wide13.argument phase) = Local13.value i (Local13.argument phase) := by
  rw [arguments.1,arguments.2,Wide13.value,Local13.value,curve,curve,zero_curve,
    zero_curve,match_values]

theorem sixth (alt : Bool) : |nominal alt phase-40.37166311| < 1e-8 := by
  have h₁ : val 0 (Local13.cuts 1) = -32297330490771480672000 := by decide +kernel
  have h₂ : val 0 (Local13.cuts 12) = 32297330490771661380800 := by decide +kernel
  unfold nominal
  rw [arguments.2]
  cases alt <;> norm_num [Local13.location,curve,zero_curve,h₁,h₂,ordinate,scale,abs_lt]
end Debit.Align

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22Geometry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Align
variable {θ : ℝ}

theorem movement (hθ : |θ-phase| ≤ 0.00026) (j : Fin 14) (i : Fin 13) :
    |Local13.location j (Local13.argument θ)-Local13.location j (Local13.argument phase)| ≤
        1.34*|θ-phase| ∧
      |Local13.value i (Local13.argument θ)-Local13.value i (Local13.argument phase)| ≤
        1.39*|θ-phase| ∧
      |Wide13.location j (Wide13.argument θ)-Wide13.location j (Wide13.argument phase)| ≤
        1.34*|θ-phase| ∧
      |Wide13.value i (Wide13.argument θ)-Wide13.value i (Wide13.argument phase)| ≤
        1.39*|θ-phase| := by
  have h₀ : phase ∈ Icc (phase-0.003) (phase+0.003) := ⟨by linarith,by linarith⟩
  have h₁ : θ ∈ Icc (phase-0.003) (phase+0.003) :=
    ⟨by linarith only [(abs_le.mp hθ).1],by linarith only [(abs_le.mp hθ).2]⟩
  have he (x : ℝ) (hx : x ∈ Icc (phase-0.003) (phase+0.003)) : |x-phase| ≤ 0.003 :=
    abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hl := drift h₀ h₁ (curve_diff (Local13.cuts j) Local13.rate)
    (curve_diff (Local13.constant i) Local13.rate) (curve_diff (Local13.constant i) Local13.rate)
    (fun x hx => Local13.cut_speed (he x hx) j) (fun x hx => Local13.value_speed (he x hx) i)
    (fun x hx => Local13.value_speed (he x hx) i)
  have hw := drift h₀ h₁ (curve_diff (Wide13.cuts j) Wide13.rate)
    (curve_diff (Wide13.constant i) Wide13.rate) (curve_diff (Wide13.constant i) Wide13.rate)
    (fun x hx => Wide13.cut_speed ((he x hx).trans (by norm_num)) j)
    (fun x hx => Wide13.value_speed ((he x hx).trans (by norm_num)) i)
    (fun x hx => Wide13.value_speed ((he x hx).trans (by norm_num)) i)
  exact ⟨hl.1,hl.2.1,hw.1,hw.2.1⟩

theorem change_family (hθ : |θ-phase| ≤ 0.00026) (j : Fin 14) (i : Fin 13) :
    |Local13.location j (Local13.argument θ)-Wide13.location j (Wide13.argument θ)| < 0.00070 ∧
    |Local13.value i (Local13.argument θ)-Wide13.value i (Wide13.argument θ)| < 0.001 := by
  obtain ⟨a,b,c,d⟩ := movement hθ j i
  rw [cuts,abs_sub_comm] at c
  rw [values,abs_sub_comm] at d
  exact ⟨(abs_sub_le _ _ _).trans_lt (lt_of_le_of_lt (add_le_add a c) (by linarith only [hθ])),
    (abs_sub_le _ _ _).trans_lt (lt_of_le_of_lt (add_le_add b d) (by linarith only [hθ]))⟩

theorem sixth_move (hθ : |θ-phase| ≤ 0.00026) (alt : Bool) :
    |nominal alt θ-40.37166311| < 0.00035 := by
  have h : |nominal alt θ-nominal alt phase| ≤ 1.34*|θ-phase| := by
    cases alt
    · change |-Local13.location 1 (Local13.argument θ)- -Local13.location 1 (Local13.argument phase)| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact (movement hθ 1 0).1
    exact (movement hθ 12 0).1
  exact (abs_sub_le _ _ _).trans_lt
    (lt_of_le_of_lt (add_le_add h (sixth alt).le) (by linarith only [hθ]))

theorem local_radius (hθ : |θ-phase| ≤ 0.00026) (alt : Bool)
    {c : ℝ} (hc : c ∈ Icc (39.93:ℝ) 40.81) : |c-nominal alt θ| < 0.45 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (sixth_move hθ alt)
  apply abs_lt.mpr
  constructor <;> linarith only [hc.1,hc.2,hl,hr]
end Debit.Align

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14InlineTransferZZMaps -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit
namespace Rebase

def sign (b : Bool) : ℤ := if b then 1 else -1
def cell (i : Fin 7) (b : Bool) : Fin 13 :=
  if b then ⟨6+i.val,by omega⟩ else ⟨6-i.val,by omega⟩
def L (j : Fin 14) : ℤ := packed₀ (cuts j) * (X / (Outer.scale:ℤ))
def coeff (i : Fin 7) (b : Bool) := (cells (cell i b)).map
  (fun c => sign b*packed₀ c*(Y / (Outer.scale:ℤ)))
def pad : ℤ := 21*10^29
def start (i : Fin 7) (b : Bool) :=
  let c := cell i b
  if i = 0 then -pad
  else min (boundaries i.castSucc) (if b then L c.castSucc else -L c.succ)-pad
def stop (i : Fin 7) (b : Bool) :=
  let c := cell i b
  if i = 6 then 494021*10^29
  else max (boundaries i.succ) (if b then L c.succ else -L c.castSucc)+pad
def refMap (i : Fin 7) (b : Bool) : Map :=
  ⟨start i b+stop i b-boundaries i.castSucc-boundaries i.succ,
    stop i b-start i b,boundaries i.succ-boundaries i.castSucc⟩
def arcMap (i : Fin 7) (b : Bool) : Map :=
  let j := cell i b
  ⟨sign b*(start i b+stop i b)-L j.castSucc-L j.succ,
    sign b*(stop i b-start i b),L j.succ-L j.castSucc⟩
def cost (i : Fin 7) : ℤ := if i = 6 then 7*10^62 else 3*10^57
def gap (i : Fin 7) (b : Bool) :=
  mass (residual (arcMap i b) (coeff i b) (refMap i b) (digits i))
def validate (i : Fin 7) (b : Bool) :=
  decide ((gap i b:ℤ) < cost i * units (arcMap i b) (coeff i b) * units (refMap i b) (digits i))

theorem ranges : ∀ i b, 0 < (refMap i b).d ∧ 0 < (arcMap i b).d ∧
    start i b < stop i b ∧ 1 ≤ cost i ∧ cost i ≤ 7*10^62 := by decide +kernel
set_option maxHeartbeats 25000000 in
theorem first_map : validate 0 false = true := by decide +kernel

end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZGeometry_M -/
@[expose] public section

/-! ### V14InlineTransferZZGeometry -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen
namespace Rebase

def argument0 (i : Fin 7) (b : Bool) (x : ℝ) :=
  (2*X*x-(start i b:ℝ)-stop i b)/((stop i b:ℝ)-start i b)
def support (i : Fin 7) (b : Bool) := Icc ((start i b:ℝ)/X) ((stop i b:ℝ)/X)
def continued94 (p : Reference.Piece) (x : ℝ) :=
  evaluate ((2*x-p.1-p.2.1)/(p.2.1-p.1)) id 0 p.2.2

variable (i : Fin 7) (b : Bool) (x : ℝ)
theorem X_pos : 0 < (X:ℝ) := by norm_num [X]
theorem Y_pos : 0 < (Y:ℝ) := by norm_num [Y]

theorem support_chart {x : ℝ} (hx : x ∈ support i b) : |argument0 i b x| ≤ 1 := by
  have hp : (start i b:ℝ) < stop i b := by exact_mod_cast (ranges i b).2.2.1
  have hl := (div_le_iff₀ X_pos).mp hx.1
  have hr := (le_div_iff₀ X_pos).mp hx.2
  rw [argument0,abs_div,abs_of_pos (sub_pos.mpr hp),div_le_iff₀ (sub_pos.mpr hp),abs_le]
  constructor <;> linarith only [hl,hr]

theorem rescale (i : Fin 7) (b : Bool) (x : ℝ) (l r s : ℤ) :
    point ⟨s*(start i b+stop i b)-l-r,s*(stop i b-start i b),r-l⟩ (argument0 i b x) =
      (2*(s:ℝ)*x-(l:ℝ)/X-(r:ℝ)/X)/((r:ℝ)/X-(l:ℝ)/X) := by
  have hp : (start i b:ℝ) < stop i b := by exact_mod_cast (ranges i b).2.2.1
  have hx := X_pos
  unfold point argument0
  dsimp
  push_cast
  rw [← sub_div,div_div_eq_mul_div]
  congr 1
  field_simp [(sub_pos.mpr hp).ne']
  ring

theorem ref_change : point (refMap i b) (argument0 i b x) =
    (2*x-(ref i).1-(ref i).2.1)/((ref i).2.1-(ref i).1) := by
  rw [←reference i]
  simpa only [Int.cast_one,one_mul,mul_one,refMap] using
    rescale i b x (boundaries i.castSucc) (boundaries i.succ) 1

theorem phase_cut (j : Fin 14) : (L j:ℝ)/X = refcut phase j := by
  unfold refcut location curve
  rw [show argument phase = 0 by norm_num [argument,phase],packed_value]
  simp only [L,Int.cast_mul,cheb,one_mul,zero_mul,add_zero]
  rw [show X/(Outer.scale:ℤ) = 1250000000000 by decide +kernel]
  norm_num [X,ordinate,Outer.scale]
  ring

theorem arc_change :
    point (arcMap i b) (argument0 i b x) =
      2*((sign b:ℝ)*x-refcut phase (cell i b).castSucc)/
        (refcut phase (cell i b).succ-refcut phase (cell i b).castSucc)-1 := by
  have h := rescale i b x (L (cell i b).castSucc) (L (cell i b).succ) (sign b)
  rw [phase_cut,phase_cut] at h
  apply h.trans
  have hp : refcut phase (cell i b).castSucc < refcut phase (cell i b).succ :=
    sub_pos.mp ((by norm_num : (0:ℝ) < 6.58).trans (nominal_width (small_argument (by norm_num)) _))
  field_simp [(sub_pos.mpr hp).ne']
  ring
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row0 : ∀ b, validate 0 b = true := by
  intro b
  cases b
  · exact first_map
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row1 : ∀ b, validate 1 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest2 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row2 : ∀ b, validate 2 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row3 : ∀ b, validate 3 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest4 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row4 : ∀ b, validate 4 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest5 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row5 : ∀ b, validate 5 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row6 : ∀ b, validate 6 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end
end

/- Source module: V14InlineTransferZZTested -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
theorem all_rows : ∀ i b, validate i b = true := by
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZValues -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen
namespace Rebase

theorem poly_ref (cs : List ℤ) (k : ℕ) (x : ℝ) :
    val x k cs / (Y:ℝ) = evaluate x id k (cs.map fun z : ℤ => (z:ℝ)/Y) := by
  induction cs generalizing k with
  | nil => simp [nil,evaluate]
  | cons c cs ih =>
    rw [cons,List.map_cons,evaluate,←ih,add_div,mul_div_assoc];rfl

theorem poly_arc (C : Outer.Polynomial) (k : ℕ) (b : Bool) (x : ℝ) :
    val x k (C.map fun c => sign b*packed₀ c*(Y / (Outer.scale:ℤ))) / (Y:ℝ) =
      (sign b:ℝ)*evaluate x (evaluate (argument phase) ordinate 0) k C := by
  have h (c : List ℤ) : evaluate (argument phase) ordinate 0 c =
      (packed₀ c:ℝ)/(Outer.scale:ℝ) := by
    rw [show argument phase = 0 by norm_num [argument,phase],packed_value]
    simp [cheb,ordinate]
  induction C generalizing k with
  | nil => simp [nil,evaluate]
  | cons c C ih =>
    rw [List.map_cons,cons,evaluate,add_div,ih,h]
    have hc : Y / (Outer.scale:ℤ) = 125*10^47 := by decide +kernel
    rw [hc]
    norm_num [Y,Outer.scale]
    ring

variable (i : Fin 7) (b : Bool) (x : ℝ)

theorem ref_at : val (point (refMap i b) (argument0 i b x)) 0 (digits i)/(Y:ℝ) =
    continued94 (ref i) x := by
  rw [poly_ref,ref_change,continued94,←reference i]
  fin_cases i <;> rfl
theorem arc_at : val (point (arcMap i b) (argument0 i b x)) 0 (coeff i b)/(Y:ℝ) =
    (sign b:ℝ)*localPoly cells (argument phase) (refcut phase) (cell i b) ((sign b:ℝ)*x) := by
  rw [coeff,poly_arc,arc_change]
  rfl

theorem tested {x : ℝ} (hx : x ∈ support i b) (h : validate i b = true) :
    |(sign b:ℝ)*localPoly cells (argument phase) (refcut phase) (cell i b) ((sign b:ℝ)*x) -
      continued94 (ref i) x| < (cost i:ℝ)/Y := by
  obtain ⟨hr,ha,_⟩ := ranges i b
  have hu := mul_pos (units_pos (arcMap i b) (coeff i b) ha)
    (units_pos (refMap i b) (digits i) hr)
  have hh := max_error (refMap i b) (digits i) (ds:=coeff i b) ha hr (support_chart i b hx)
  rw [←arc_at,←ref_at,←sub_div,abs_div,abs_of_pos Y_pos,div_lt_div_iff_of_pos_right Y_pos]
  apply (mul_lt_mul_iff_of_pos_right hu).mp
  apply hh.trans_lt
  rw [←mul_assoc]
  exact_mod_cast of_decide_eq_true h

theorem cos_eq {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    cheb n x = Real.cos ((n:ℝ)*Real.arccos x) := by
  have hc := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simpa [cheb] using hc.symm
  | more n h₀ h₁ =>
    rw [recur,h₀,h₁]
    have h := Real.cos_add_cos ((n+2:ℕ)*Real.arccos x) ((n:ℝ)*Real.arccos x)
    push_cast at h ⊢
    rw [show (((n:ℝ)+2)*Real.arccos x+n*Real.arccos x)/2 =
        ((n:ℝ)+1)*Real.arccos x by ring,
      show (((n:ℝ)+2)*Real.arccos x-n*Real.arccos x)/2 = Real.arccos x by ring,hc] at h
    linarith only [h]

theorem continuation {p : Reference.Piece} {x : ℝ} (hx : x ∈ Ico p.1 p.2.1) :
    continued94 p x = Reference.branch p x := by
  have hp := sub_pos.mpr (hx.1.trans_lt hx.2)
  have hh : |(2*x-p.1-p.2.1)/(p.2.1-p.1)| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have he (y : ℝ) (hy : |y| ≤ 1) (n : ℕ) (C : List ℝ) :
      evaluate y id n C = Reference.cheb n C y := by
    induction C generalizing n with
    | nil => rfl
    | cons c cs ih =>
      rw [evaluate,Reference.cheb,cos_eq hy,ih,mul_comm]
      rfl
  exact he _ hh 0 p.2.2

end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZSpeedChart -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen
namespace Speed

def chart (l r x : ℝ) := 2*(x-l)/(r-l)-1
def z (i : Fin 13) (θ x : ℝ) := chart (refcut θ i.castSucc) (refcut θ i.succ) x
variable {l₀ r₀ l r x θ : ℝ}

theorem multiplier {t : ℝ} (ht : |t| ≤ 1.001) : |t-1|+|t+1| ≤ 2.002 := by
  have h := abs_le.mp ht
  rcases le_total t 1 with h₁|h₁ <;> rcases le_total (-1) t with h₂|h₂
  · rw [abs_of_nonpos (by linarith : t-1 ≤ 0),abs_of_nonneg (by linarith : 0 ≤ t+1)]
    linarith
  · rw [abs_of_nonpos (by linarith : t-1 ≤ 0),abs_of_nonpos (by linarith : t+1 ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ t-1),abs_of_nonneg (by linarith : 0 ≤ t+1)]
    linarith
  linarith

theorem change {e : ℝ} (hp : l < r) (hq : l₀ < r₀) (he : 0 ≤ e)
    (hl : |l-l₀| ≤ 1.34*e) (hr : |r-r₀| ≤ 1.34*e)
    (hu : |chart l₀ r₀ x| ≤ 1.001) :
    |chart l r x-chart l₀ r₀ x| * (r-l) ≤ 2.002*1.34*e := by
  have heq : (chart l r x-chart l₀ r₀ x)*(r-l) =
      (chart l₀ r₀ x-1)*(l-l₀)-(chart l₀ r₀ x+1)*(r-r₀) := by
    unfold chart
    field_simp [(sub_pos.mpr hp).ne',(sub_pos.mpr hq).ne']
    ring
  have he' := congrArg abs heq
  rw [abs_mul,abs_of_pos (sub_pos.mpr hp)] at he'
  rw [he']
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _))).trans ?_
  rw [←add_mul,mul_assoc (2.002:ℝ)]
  exact mul_le_mul_of_nonneg_right (multiplier hu) (by positivity)

theorem chart_bound (hp : 6.58 < r-l) (hl : l-0.0022 ≤ x) (hr : x ≤ r+0.0022) :
    |chart l r x| ≤ 1.001 := by
  have hh := within_cell (by linarith : l < r) hl hr
  rw [chart,show 2*(x-l)/(r-l)-1 = (2*x-r-l)/(r-l) by
    field_simp [show r-l ≠ 0 by linarith];ring]
  apply hh.trans
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (by linarith : 0 < r-l)]
  linarith only [hp]

theorem chart_speed (i : Fin 13) (hθ : |θ-phase| ≤ 3.45e-8)
    (hz : |z i phase x| ≤ 1.001) :
    |z i θ x-z i phase x| ≤ (speed i:ℝ)/1000*|θ-phase| := by
  have h := hθ.trans (by norm_num : (3.45e-8:ℝ) ≤ 0.00026)
  have h₀ := small_argument (h.trans (by norm_num))
  have hh : 6.58 < refcut θ i.succ-refcut θ i.castSucc := nominal_width h₀ i
  have hj : 6.58 < refcut phase i.succ-refcut phase i.castSucc :=
    nominal_width (small_argument (by norm_num)) i
  have hp : 0 < refcut θ i.succ-refcut θ i.castSucc := by linarith only [hh]
  have hc := change (sub_pos.mp hp) (by linarith only [hj] :
    refcut phase i.castSucc < refcut phase i.succ) (abs_nonneg _)
    (Align.movement h i.castSucc i).1 (Align.movement h i.succ i).1 hz
  apply (mul_le_mul_iff_of_pos_right hp).mp
  refine hc.trans ?_
  rw [mul_right_comm _ |θ-phase|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases hend : isEnd i
  · simp only [speed,hend,if_true]
    norm_num
    simp only [isEnd,Bool.or_eq_true,decide_eq_true_eq] at hend
    rcases hend with he|he
    · subst i
      change _ ≤ _*(location 1 (argument θ)-location 0 (argument θ))
      rw [(actual_ends _).1]
      linarith only [(last_cuts h₀).1.1]
    subst i
    change _ ≤ _*(location 13 (argument θ)-location 12 (argument θ))
    rw [(actual_ends _).2]
    linarith only [(last_cuts h₀).2.2]
  simp only [speed,hend,if_false]
  norm_num
  linarith only [hh]

theorem physical_speed (i : Fin 13) (hθ : |θ-phase| ≤ 3.45e-8)
    (hl : refcut phase i.castSucc-0.0021 ≤ x) (hr : x ≤ refcut phase i.succ+0.0021) :
    |localPoly cells (argument θ) (refcut θ) i x -
      localPoly cells (argument phase) (refcut phase) i x| ≤ 1.42*|θ-phase| := by
  have h := hθ.trans (by norm_num : (3.45e-8:ℝ) ≤ 0.00026)
  have h₀ := small_argument (h.trans (by norm_num))
  have h₁ : |argument phase| ≤ 0.75 := small_argument (by norm_num)
  have hz : |z i phase x| ≤ 1.001 := chart_bound (show 6.58 <
    refcut phase i.succ-refcut phase i.castSucc from nominal_width h₁ i)
    (by linarith only [hl]) (by linarith only [hr])
  have hw : |z i θ x| ≤ 1.001 := by
    have hw₁ : |refcut θ i.castSucc-refcut phase i.castSucc| ≤ 1.34*|θ-phase| :=
      (Align.movement h i.castSucc i).1
    have hw₂ : |refcut θ i.succ-refcut phase i.succ| ≤ 1.34*|θ-phase| :=
      (Align.movement h i.succ i).1
    refine chart_bound (show 6.58 < refcut θ i.succ-refcut θ i.castSucc from nominal_width h₀ i)
      ?_ ?_
    · linarith only [hl,(abs_le.mp hw₁).2,hθ]
    linarith only [hr,(abs_le.mp hw₂).1,hθ]
  refine trial_difference i (h₀.trans (by norm_num [phase_norm]))
    (h₁.trans (by norm_num [phase_norm])) (hw.trans_eq spot_norm.symm) (hz.trans_eq spot_norm.symm)
    (abs_nonneg _) ?_ (chart_speed i hθ hz)
  change |(θ-phase)/0.004-(phase-phase)/0.004| ≤ _
  rw [sub_self,zero_div,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
  exact le_of_eq (by ring)
end Speed
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZZone -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen
namespace Rebase
def index (k : Fin 4) : Fin 7 := ![6,5,5,6] k
def face (k : Fin 4) : Bool := ![false,false,true,true] k
def continuationAt (k : Fin 4) (x : ℝ) :=
  (sign (face k):ℝ)*continued94 (ref (index k)) ((sign (face k):ℝ)*x)

theorem row_eq : ∀ k, cell (index k) (face k) = LiftCost.row k := by decide +kernel
theorem check_zone : ∀ k,
    (start (index k) (face k) ≤ sign (face k)*L (LiftCost.row k).castSucc-pad ∧
      sign (face k)*L (LiftCost.row k).succ+pad ≤ stop (index k) (face k) ∧
      face k = true) ∨
    (start (index k) (face k) ≤ sign (face k)*L (LiftCost.row k).succ-pad ∧
      sign (face k)*L (LiftCost.row k).castSucc+pad ≤ stop (index k) (face k) ∧
      face k = false) := by decide +kernel

variable {k : Fin 4} {θ x : ℝ}
theorem zone (hx : refcut phase (LiftCost.row k).castSucc-0.0021 ≤ x)
    (hy : x ≤ refcut phase (LiftCost.row k).succ+0.0021) :
    (sign (face k):ℝ)*x ∈ support (index k) (face k) := by
  rw [←phase_cut,show (0.0021:ℝ) = (pad:ℝ)/X by norm_num [pad,X],←sub_div,div_le_iff₀ X_pos] at hx
  rw [←phase_cut,show (0.0021:ℝ) = (pad:ℝ)/X by norm_num [pad,X],←add_div,le_div_iff₀ X_pos] at hy
  rw [support,mem_Icc,div_le_iff₀ X_pos,le_div_iff₀ X_pos]
  rcases check_zone k with ⟨hl,hr,ht⟩|⟨hl,hr,ht⟩ <;>
    have h₁ := (Int.cast_le (R:=ℝ)).mpr hl <;>
    have h₂ := (Int.cast_le (R:=ℝ)).mpr hr <;>
    rw [ht] at h₁ h₂ ⊢ <;> norm_num only [sign,Bool.false_eq_true,if_false,if_true,
      Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one] at h₁ h₂ ⊢ <;>
    constructor <;> linarith only [hx,hy,h₁,h₂]

theorem zone_error (hθ : |θ-phase| ≤ 3.45e-8)
    (hx : refcut phase (LiftCost.row k).castSucc-0.0021 ≤ x)
    (hy : x ≤ refcut phase (LiftCost.row k).succ+0.0021) :
    |localPoly cells (argument θ) (refcut θ) (LiftCost.row k) x - continuationAt k x| ≤ 1.2e-7 := by
  have h := tested _ _ (zone hx hy) (all_rows _ _)
  have hs : (sign (face k):ℝ)*(sign (face k):ℝ) = 1 := by
    cases face k <;> norm_num [sign]
  have he : |(sign (face k):ℝ)| = 1 := by cases face k <;> norm_num [sign]
  rw [←mul_assoc,hs,one_mul,row_eq] at h
  have hc : (cost (index k):ℝ)/Y ≤ 7e-8 := by
    rw [div_le_iff₀ Y_pos]
    apply le_trans ((Int.cast_le (R:=ℝ)).mpr (ranges (index k) (face k)).2.2.2.2)
    norm_num [Y]
  have hd := mul_lt_mul_of_pos_left h (show 0 < |(sign (face k):ℝ)| by rw [he];norm_num)
  rw [←abs_mul,mul_sub,←mul_assoc,hs,one_mul,he,one_mul] at hd
  unfold continuationAt
  refine (abs_sub_le _ _ _).trans (le_trans
    (add_le_add (Speed.physical_speed _ hθ hx hy) hd.le) ?_)
  linarith only [hc,hθ]

end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferOff_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Outer.Debit Outer.Rows.Thirteen Outer.Local13
namespace Transport
variable {c : Fin 14 → ℝ} {θ : ℝ} {T h : ℝ → ℝ}

def W (θ : ℝ) (c : Fin 14 → ℝ) (T : ℝ → ℝ) :=
  Outer.Debit.norm classical 49.4 (anchorSignal θ c) T

theorem signal_lp (ha : Admissible classical.source T h) : MemLp T 2 classical.source :=
  (memLp_two_iff_integrable_sq ha.sig.aestronglyMeasurable).mpr (V11.signal_sq ha).2

theorem continued_lp (θ : ℝ) (c : Fin 14 → ℝ) : MemLp (continued θ c) 2 classical.source :=
  (anchor_lp classical θ c).sub (correction_lp _ θ c)



end Transport
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZLaw -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Debit Rows.Thirteen
namespace LiftCost
variable {c : Fin 14 → ℝ} {θ w b : ℝ} {T : ℝ → ℝ} {k : Fin 4}

theorem region_ne (hm : M k ≤ classical.source.real (region c k)) :
    classical.source (region c k) ≠ 0 := by
  intro hh
  have h := (M_pos _).trans_le hm
  rw [measureReal_def,hh,ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

theorem law_probability (hm : M k ≤ classical.source.real (region c k)) :
    IsProbabilityMeasure (law c k) := cond_isProbabilityMeasure (region_ne hm)

theorem restrict_lp (hm : M k ≤ classical.source.real (region c k))
    (ht : MemLp T 2 classical.source) : MemLp T 2 (law c k) :=
  (memLp_two_iff_integrable_sq
    (ht.aestronglyMeasurable.mono_ac (show law c k ≪ classical.source from cond_absolutelyContinuous))).mpr
      (Packet.cond_integrable (region_ne hm) ht.integrable_sq)

theorem localized (hc : Moved c (refcut θ)) (hθ : |θ-phase| ≤ 3.45e-8) (k : Fin 4) :
    region c k ⊆ Icc (-49.4) 49.4 := by
  have hd := (Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hc
  have hh : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith [cell_length hd j]
  intro x hx
  have hl : c 0 ≤ c (row k).castSucc := hh (Fin.zero_le _)
  have hu : c (row k).succ ≤ c 13 := hh (Fin.le_last _)
  rw [hc.1] at hl
  rw [hc.2.1] at hu
  exact ⟨hl.trans hx.1.le,hx.2.trans hu⟩

theorem energy (hc : Moved c (refcut θ)) (hθ : |θ-phase| ≤ 3.45e-8)
    (hm : M k ≤ classical.source.real (region c k))
    (ht : MemLp T 2 classical.source) :
    M k*(∫ x, (T x-(continued θ c x+∑ j, q k j * diffcut c θ j))^2 ∂law c k) ≤
      (Transport.W θ c T)^2 := by
  have hd := (Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hc
  have hq := (M_pos _).trans_le hm
  apply (mul_le_mul_of_nonneg_right hm (integral_nonneg fun _ => sq_nonneg _)).trans
  have hi : (∫ x, (T x-(continued θ c x+∑ j, q k j * diffcut c θ j))^2 ∂law c k) =
      ∫ x, (T x-anchorSignal θ c x)^2 ∂law c k := by
    apply integral_congr_ae
    filter_upwards [ae_cond_mem (show MeasurableSet (region c k) from measurableSet_Ioc)] with x hx
    rw [apply_q,continued,correction_eq hd (i:=row k) hx]
    change (T x - (anchorSignal θ c x - shift c (refcut θ) (row k) + shift c (refcut θ) (row k)))^2 = _
    rw [sub_add_cancel]
  rw [hi,law,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ←Measure.real,←mul_assoc,mul_inv_cancel₀ hq.ne',one_mul,Transport.W,norm_sq]
  exact setIntegral_mono_set (ht.sub (anchor_lp classical θ c)).integrable_sq.integrableOn
    (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (localized hc hθ k))

end LiftCost
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferPacket -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f q v : ι → ℝ} {V W F M b : ℝ} {t p r : Ω → ℝ}

theorem packet_error (hf : ∀ i, 0 < f i) (hF : 0 < F) (hM : 0 < M)
    (hv : 0 ≤ V) (hw : 0 ≤ W) (hb : Fine.size V W ≤ Fine.rad b)
    (hs : (∑ i, f i * v i^2) ≤ V^2) (hr : (∑ i, q i^2 / f i) ≤ 0.16/F)
    (ht : MemLp t 2 ν) (hp : MemLp p 2 ν) (hi : MemLp r 2 ν)
    (hc : ∀ᵐ x ∂ν, |p x-r x| ≤ 1.2e-7)
    (hu : M*(∫ x, (t x - (p x+∑ i, q i * v i))^2 ∂ν) ≤ W^2) :
    sqrt (∫ x, (t x-r x)^2 ∂ν) ≤ packetError b F M := by
  let l := ∑ i, q i * v i
  let u := fun x => p x+l
  have hL : MemLp u 2 ν := hp.add (memLp_const l)
  have h₁ : sqrt (∫ x, (t x-u x)^2 ∂ν) ≤ sqrt (1/M)*W := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1/M),div_mul_eq_mul_div,one_mul,
      le_div_iff₀ hM,mul_comm]
    exact hu
  have h₂ : sqrt (∫ x, (u x-p x)^2 ∂ν) ≤ sqrt (0.16/F)*V := by
    simpa [u,l,Real.sqrt_sq_eq_abs] using weighted_row hf hF hv hs hr
  have h₃ : sqrt (∫ x, (p x-r x)^2 ∂ν) ≤ 1.2e-7 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    have h : Integrable (fun x => (p x-r x)^2) ν :=
      (memLp_two_iff_integrable_sq (hp.sub hi).aestronglyMeasurable).mp (hp.sub hi)
    refine le_trans (integral_mono_ae h (integrable_const ((1.2e-7:ℝ)^2)) ?_) (by simp)
    filter_upwards [hc] with x hx
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₄ := V13.Tail.rms_triangle (f:=t) (g:=u) (h:=r) (ht.sub hL) (hL.sub hi)
  have h₅ := V13.Tail.rms_triangle (f:=u) (g:=p) (h:=r) (hL.sub hp) (hp.sub hi)
  unfold packetError
  linarith only [h₁,h₂,h₃,h₄,h₅,pair_radius hF hM hb]

end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZPackets -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Debit Rows.Thirteen Rebase
namespace LiftCost
variable {c : Fin 14 → ℝ} {θ w b : ℝ} {T : ℝ → ℝ} {k : Fin 4}

theorem polynomial_continuous (k : Fin 4) : Continuous (continuationAt k) := by
  have hh (xs : List ℝ) (j : ℕ) : Continuous (fun z => evaluate z id j xs) := by
    induction xs generalizing j with
    | nil => exact continuous_const
    | cons d ds ih => exact ((cheb_cont j).mul continuous_const).add (ih (j+1))
  unfold continuationAt continued94
  exact continuous_const.mul ((hh _ 0).comp (by fun_prop))

theorem polynomial_lp (hm : M k ≤ classical.source.real (region c k)) :
    MemLp (continuationAt k) 2 (law c k) := by
  haveI := law_probability hm
  exact compose_sq (V:=id) (l:=c (row k).castSucc) (u:=c (row k).succ)
    (polynomial_continuous k) measurable_id
    ((ae_cond_mem (μ:=classical.source) (show MeasurableSet (region c k) from measurableSet_Ioc)).mono
      fun _ hx => Ioc_subset_Icc_self hx)

theorem uniform_cell (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002) (k : Fin 4) :
    ∀ᵐ x ∂law c k, |continued θ c x-continuationAt k x| ≤ 1.2e-7 := by
  have he := (Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hc
  have hh (j : Fin 14) : |c j-refcut phase j| ≤ 0.0021 := by
    have hm : |refcut θ j-refcut phase j| ≤ 1.34*|θ-phase| :=
      (Align.movement (hθ.trans (by norm_num)) j 0).1
    linarith only [hm,hd j,hθ,abs_sub_le (c j) (refcut θ j) (refcut phase j)]
  filter_upwards [ae_cond_mem (show MeasurableSet (region c k) from measurableSet_Ioc)] with x hx
  rw [continued_eq he (i:=row k) hx]
  refine zone_error hθ ?_ ?_
  · exact (show refcut phase (row k).castSucc - 0.0021 ≤ c (row k).castSucc by
      linarith only [(abs_le.mp (hh (row k).castSucc)).1]).trans hx.1.le
  exact hx.2.trans (by linarith only [(abs_le.mp (hh (row k).succ)).2])

theorem classical_packet_error (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002)
    (ht : MemLp T 2 classical.source) (hb : 0 ≤ b)
    (hr : Fine.size (V classical θ c) (Transport.W θ c T) ≤ Fine.rad b) (k : Fin 4) :
    M k ≤ classical.source.real (region c k) ∧
    sqrt (∫ x, (T x-continuationAt k x)^2 ∂law c k) ≤ packetError b (F k) (M k) := by
  have hm := lower_mass hc hθ hr hb k
  haveI := law_probability hm
  exact ⟨hm,packet_error (free_floor (θ:=θ)) (F_pos k) (M_pos k)
    (by unfold V;positivity) (Real.sqrt_nonneg _) hr (Lift13.squared classical θ c).symm.le
    (weighted (hθ.trans (by norm_num)) k) (restrict_lp hm ht)
    (restrict_lp hm (Transport.continued_lp θ c)) (polynomial_lp hm) (uniform_cell hθ hc hd k)
    (energy hc hθ hm ht)⟩
end LiftCost
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZCenters -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen Rebase
namespace LiftCost

def lo (k : Fin 4) : ℤ := if k = 0 ∨ k = 3 then 44700 else 36005
def hi (k : Fin 4) : ℤ := if k = 0 ∨ k = 3 then 44750 else 36007
def oriented (k : Fin 4) (v : ℝ) := (sign (face k):ℝ)*v
def center (θ : ℝ) (k : Fin 4) := value (row k) (argument θ)
def α (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then 44.609 else 35.9
def l (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then -0.119 else -0.6
def u (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then 0.591 else 0.6
def offset (k : Fin 4) (t : ℝ → ℝ) (x : ℝ) := oriented k (t x)-α k

theorem check_centers : ∀ k,
    (100*lo k + 1)*Outer.scale ≤ 100000*sign (face k)*packed₀ (constant (row k)) ∧
    100000*sign (face k)*packed₀ (constant (row k)) ≤ (100*hi k-1)*Outer.scale := by
  decide +kernel

theorem distance (k : Fin 4) (v w : ℝ) : |oriented k v-oriented k w| = |v-w| := by
  rw [oriented,oriented,←mul_sub,abs_mul,show |(sign (face k):ℝ)| = 1 by
    cases face k <;> norm_num [sign],one_mul]

variable {c : Fin 14 → ℝ} {θ b : ℝ} {T : ℝ → ℝ}

theorem center_range (hθ : |θ-phase| ≤ 3.45e-8) (k : Fin 4) :
    oriented k (center θ k) ∈ Ioo ((lo k:ℝ)/1000) ((hi k:ℝ)/1000) := by
  have hm : |center θ k-center phase k| ≤ 1.39*|θ-phase| :=
    (Align.movement (hθ.trans (by norm_num)) 0 (row k)).2.1
  rw [←distance k] at hm
  have he : center phase k = ordinate (packed₀ (constant (row k))) := by
    unfold center value curve
    rw [show argument phase = 0 by norm_num [argument,phase],packed_value]
    simp [Outer.cheb]
  rw [he,oriented,oriented,ordinate] at hm
  unfold oriented
  have h₁ := (Int.cast_le (R:=ℝ)).mpr (check_centers k).1
  have h₂ := (Int.cast_le (R:=ℝ)).mpr (check_centers k).2
  norm_num [Outer.scale] at hm h₁ h₂
  constructor <;> linarith only [hθ,(abs_le.mp hm).1,(abs_le.mp hm).2,h₁,h₂]

theorem expanded (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002) (k : Fin 4) :
    ∀ᵐ x ∂law c k, |continued θ c x-center θ k| < 0.17 := by
  have he := Local13.family (small_argument (hθ.trans (by norm_num)))
  filter_upwards [ae_cond_mem (show MeasurableSet (region c k) from measurableSet_Ioc)] with x hx
  rw [continued_eq (he.cuts _ hc) (i:=row k) hx]
  apply he.deviation
  have hl := he.lengths (row k)
  change 6.58 < refcut θ (row k).succ-refcut θ (row k).castSucc at hl
  apply le_trans _ (show 1.001 ≤ cellB.value by norm_num [cellB,Axis.value])
  apply Speed.chart_bound hl
  · exact (show refcut θ (row k).castSucc - 0.0022 ≤ c (row k).castSucc by
      linarith only [(abs_le.mp (hd (row k).castSucc)).1]).trans hx.1.le
  exact hx.2.trans (by linarith only [(abs_le.mp (hd (row k).succ)).2])

theorem range_reference (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002) (k : Fin 4) :
    ∀ᵐ x ∂law c k, offset k (continuationAt k) x ∈ Icc (l k) (u k) := by
  have hm := center_range hθ k
  filter_upwards [uniform_cell hθ hc hd k,expanded hθ hc hd k] with x hx hh
  have he : |oriented k (continuationAt k x)-oriented k (center θ k)| ≤ 0.170001 := by
    rw [distance]
    linarith only [hx,hh,abs_sub_le (continuationAt k x) (continued θ c x) (center θ k),
      abs_sub_comm (continuationAt k x) (continued θ c x)]
  unfold offset
  by_cases h : k = 0 ∨ k = 3 <;>
    norm_num [mem_Ioo,mem_Icc,lo,hi,l,u,α,h] at hm ⊢ <;>
    constructor <;> linarith only [hm.1,hm.2,(abs_le.mp he).1,(abs_le.mp he).2]
end LiftCost
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZRange -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Debit Rows.Thirteen Rebase
namespace LiftCost
variable {c : Fin 14 → ℝ} {θ b : ℝ} {T : ℝ → ℝ}

def Located (θ : ℝ) (c : Fin 14 → ℝ) (T : ℝ → ℝ) (k : Fin 4) :=
  ∀ᵐ x ∂law c k, if k = 0 ∨ k = 3 then
    oriented k (T x) ∈ Icc 44.49 45.20 else |T x-center θ k| ≤ 0.45

theorem offset_bound (hθ : |θ-phase| ≤ 3.45e-8)
    {k : Fin 4} (hT : Located θ c T k) :
    ∀ᵐ x ∂law c k, offset k T x ∈ Icc (l k) (u k) := by
  have hm := center_range hθ k
  filter_upwards [hT] with x hx
  by_cases h : k = 0 ∨ k = 3
  · rw [if_pos h] at hx
    norm_num [offset,l,u,α,h,mem_Icc]
    constructor <;> linarith only [hx.1,hx.2]
  rw [if_neg h,←distance k] at hx
  norm_num [offset,l,u,α,h,mem_Icc,lo,hi,mem_Ioo] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2,(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem packet_data (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002)
    (hT : Measurable T) (ht : MemLp T 2 classical.source) (hb : 0 ≤ b)
    (hr : Fine.size (V classical θ c) (Transport.W θ c T) ≤ Fine.rad b)
    (k : Fin 4) (hs : Located θ c T k) :
    PacketData (law c k) (offset k T) (offset k (continuationAt k))
      (l k) (u k) (packetError b (F k) (M k)) := by
  have hu := (polynomial_continuous k).measurable
  refine ⟨by unfold offset oriented;fun_prop,by unfold offset oriented;fun_prop,
    (offset_bound hθ hs).and (range_reference hθ hc hd k),?_⟩
  have he (x : ℝ) : (offset k T x-offset k (continuationAt k) x)^2 =
      (T x-continuationAt k x)^2 := by
    rw [offset,offset,sub_sub_sub_cancel_right,←sq_abs,distance,sq_abs]
  simp_rw [he]
  exact (classical_packet_error hθ hc hd ht hb hr k).2
end LiftCost
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZEnvPackets -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
open Reference Outer Local13 Debit Rows.Thirteen Rebase LiftCost
variable {θ b : ℝ} {c : Fin 14 → ℝ} {T : ℝ → ℝ}

def arc5 (t : ℝ) := continued94 (ref 5) t - 35.9
def arc6 (t : ℝ) := continued94 (ref 6) t - 44.609

structure Control (θ : ℝ) (c : Fin 14 → ℝ) (T : ℝ → ℝ) (b : ℝ) : Prop where
  phase_near : |θ-phase| ≤ 3.45e-8
  moved : Moved c (refcut θ)
  narrow : ∀ j, |c j-refcut θ j| ≤ 0.002
  meas : Measurable T
  square : MemLp T 2 classical.source
  pass : 0 ≤ b
  size : Fine.size (V classical θ c) (Transport.W θ c T) ≤ Fine.rad b
  located : ∀ k, Located θ c T k

theorem Control.packet (h : Control θ c T b) (k : Fin 4) :
    PacketData (LiftCost.law c k) (offset k T) (offset k (continuationAt k))
      (l k) (u k) (packetError b (F k) (LiftCost.M k)) :=
  packet_data h.phase_near h.moved h.narrow h.meas h.square h.pass h.size k (h.located k)

theorem Control.first (h : Control θ c T b) (k : Fin 4) :
    PacketData (LiftCost.law c k) (offset k T) (offset k (continuationAt k))
      (l k) (u k) (packetError 0 (F k) (LiftCost.M k)) := by
  have hr : Fine.size (V classical θ c) (Transport.W θ c T) ≤ Fine.rad 0 := h.size.trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (by norm_num;linarith only [h.pass])))
  exact packet_data h.phase_near h.moved h.narrow h.meas h.square le_rfl hr k (h.located k)

theorem raw0 (h : Control θ c T b) :
    PacketData (group (Ioc (c 0) (c 1))) (fun t => -T t-44.609) (fun t => arc6 (-t))
      (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16) := by
  have hp := h.packet 0
  have he : F 0 = 5.55e-16 := by
    change ((555:ℤ):ℝ)/10^18 = _
    norm_num
  rw [he] at hp
  have hs : offset 0 T = fun t => -T t-44.609 := by
    funext t
    change ((-1:ℤ):ℝ)*T t-44.609 = _
    simp
  have hr : offset 0 (continuationAt 0) = fun t => arc6 (-t) := by
    funext t
    change ((-1:ℤ):ℝ)*(((-1:ℤ):ℝ)*continued94 (ref 6) (((-1:ℤ):ℝ)*t)) - 44.609 = _
    simp [arc6]
  rw [hs,hr] at hp
  exact hp

theorem raw1 (h : Control θ c T b) :
    PacketData (group (Ioc (c 1) (c 2))) (fun t => -T t-35.9) (fun t => arc5 (-t))
      (-0.6) 0.6 (packetError 0 1.05e-10 8.05e-11) := by
  have hp := h.first 1
  have he : F 1 = 1.05e-10 := by
    change ((105000000:ℤ):ℝ)/10^18 = _
    norm_num
  rw [he] at hp
  have hs : offset 1 T = fun t => -T t-35.9 := by
    funext t
    change ((-1:ℤ):ℝ)*T t-35.9 = _
    simp
  have hr : offset 1 (continuationAt 1) = fun t => arc5 (-t) := by
    funext t
    change ((-1:ℤ):ℝ)*(((-1:ℤ):ℝ)*continued94 (ref 5) (((-1:ℤ):ℝ)*t)) - 35.9 = _
    simp [arc5]
  rw [hs,hr] at hp
  exact hp

theorem raw2 (h : Control θ c T b) :
    PacketData (group (Ioc (c 11) (c 12))) (fun t => T t-35.9) (fun t => arc5 t)
      (-0.6) 0.6 (packetError 0 1.05e-10 8.05e-11) := by
  have hp := h.first 2
  have he : F 2 = 1.05e-10 := by
    change ((105000000:ℤ):ℝ)/10^18 = _
    norm_num
  rw [he] at hp
  have hs : offset 2 T = fun t => T t-35.9 := by
    funext t
    change ((1:ℤ):ℝ)*T t-35.9 = _
    simp
  have hr : offset 2 (continuationAt 2) = fun t => arc5 t := by
    funext t
    change ((1:ℤ):ℝ)*(((1:ℤ):ℝ)*continued94 (ref 5) (((1:ℤ):ℝ)*t)) - 35.9 = _
    simp [arc5]
  rw [hs,hr] at hp
  exact hp

theorem raw3 (h : Control θ c T b) :
    PacketData (group (Ioc (c 12) (c 13))) (fun t => T t-44.609) (fun t => arc6 t)
      (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16) := by
  have hp := h.packet 3
  have he : F 3 = 5.55e-16 := by
    change ((555:ℤ):ℝ)/10^18 = _
    norm_num
  rw [he] at hp
  have hs : offset 3 T = fun t => T t-44.609 := by
    funext t
    change ((1:ℤ):ℝ)*T t-44.609 = _
    simp
  have hr : offset 3 (continuationAt 3) = fun t => arc6 t := by
    funext t
    change ((1:ℤ):ℝ)*(((1:ℤ):ℝ)*continued94 (ref 6) (((1:ℤ):ℝ)*t)) - 44.609 = _
    simp [arc6]
  rw [hs,hr] at hp
  exact hp

end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14BridgeQuadLine_M -/
@[expose] public section

/-! ### V14BridgeQuadLine -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
def S : ℤ := 10^24
theorem spos : 0 < (S:ℝ) := by norm_num [S]

structure Line where
  a : ℤ
  b : ℤ
  r : ℤ

def err (p q : Line) : ℤ :=
  |p.a| *q.r + |q.a| *p.r + (|p.b|+p.r)*(|q.b|+q.r)
def plus (p q : Line) : Line := ⟨p.a+q.a,p.b+q.b,p.r+q.r⟩
def neg (p : Line) : Line := ⟨-p.a,-p.b,p.r⟩
def times (p q : Line) : Line :=
  ⟨p.a*q.a/S,(p.a*q.b+p.b*q.a)/S,err p q/S+3⟩
def widen (p : Line) (e : ℤ) : Line := ⟨p.a,p.b,p.r+e⟩
def K (n : ℤ) : Line := ⟨n*10^12,0,0⟩
def Enc (p : Line) (t x : ℝ) : Prop :=
  |(S:ℝ)*x-((p.a:ℝ)+p.b*t)| ≤ (p.r:ℝ)
variable {p q : Line} {x y t : ℝ}

theorem Enc.plus (hp : Enc p t x) (hq : Enc q t y) : Enc (plus p q) t (x+y) := by
  simp only [Enc,CheckedQuad.plus,Int.cast_add]
  rw [show (S:ℝ)*(x+y)-((p.a+q.a:ℝ)+(p.b+q.b:ℝ)*t) =
    (S*x-(p.a+p.b*t))+(S*y-(q.a+q.b*t)) by ring]
  exact (abs_add_le ..).trans (add_le_add hp hq)
theorem Enc.neg (hp : Enc p t x) : Enc (neg p) t (-x) := by
  simp only [Enc,CheckedQuad.neg,Int.cast_neg]
  rw [show (S:ℝ)*(-x)-(-(p.a:ℝ)+ -p.b*t) = -(S*x-(p.a+p.b*t)) by ring,abs_neg]
  exact hp
theorem Enc.wider {e : ℤ} (hp : Enc p t x) (h : |y-x| ≤ e/(S:ℝ)) :
    Enc (widen p e) t y := by
  simp only [Enc,widen,Int.cast_add]
  have he : |(S:ℝ)*y-S*x| ≤ e := by
    rw [←mul_sub,abs_mul,abs_of_pos spos,mul_comm]
    exact (le_div_iff₀ spos).mp h
  rw [add_comm (p.r:ℝ)]
  exact (abs_sub_le _ ((S:ℝ)*x) _).trans (add_le_add he hp)
theorem const_ok (n : ℤ) (t : ℝ) : Enc (K n) t ((n:ℝ)/10^12) := by
  unfold Enc K S
  push_cast
  ring_nf; simp

theorem div_round (a : ℤ) :
    0 ≤ (a:ℝ)-((a/S:ℤ):ℝ)*S ∧ (a:ℝ)-((a/S:ℤ):ℝ)*S ≤ S := by
  have hu : 0 ≤ a%S ∧ a%S ≤ S :=
    ⟨Int.emod_nonneg _ (by norm_num [S]),(Int.emod_lt_of_pos _ (by norm_num [S])).le⟩
  have he : a-a/S*S=a%S := by rw [Int.emod_def,mul_comm]
  exact_mod_cast (show 0 ≤ a-a/S*S ∧ a-a/S*S ≤ S by rwa [he])

theorem prod_remainder (hp : Enc p t x) (hq : Enc q t y) (ht : |t| ≤ 1) :
    |(S:ℝ)^2*(x*y)-((p.a:ℝ)*q.a+(p.a*q.b+p.b*q.a)*t)| ≤ (err p q:ℝ) := by
  let u := (S:ℝ)*x-((p.a:ℝ)+p.b*t)
  let v := (S:ℝ)*y-((q.a:ℝ)+q.b*t)
  have hu : |u| ≤ p.r := hp
  have hv : |v| ≤ q.r := hq
  have ha : |(p.b:ℝ)*t+u| ≤ |(p.b:ℝ)|+p.r :=
    (abs_add_le ..).trans (add_le_add (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) ht) hu)
  have hb : |(q.b:ℝ)*t+v| ≤ |(q.b:ℝ)|+q.r :=
    (abs_add_le ..).trans (add_le_add (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) ht) hv)
  rw [show (S:ℝ)^2*(x*y)-((p.a:ℝ)*q.a+(p.a*q.b+p.b*q.a)*t) =
    (p.a*v+q.a*u)+(p.b*t+u)*(q.b*t+v) by dsimp [u,v];ring]
  simp only [err,Int.cast_add,Int.cast_mul,Int.cast_abs]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul];exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  · rw [abs_mul];exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem rounded (a b r : ℤ) (ht : |t| ≤ 1)
    (h : |(S:ℝ)^2*x-((a:ℝ)+b*t)| ≤ (r:ℝ)) :
    Enc ⟨a/S,b/S,r/S+3⟩ t x := by
  simp only [Enc,Int.cast_add,Int.cast_ofNat]
  apply le_of_mul_le_mul_right _ spos
  rw [←abs_of_pos spos,←abs_mul,abs_of_pos spos]
  have ha := div_round a
  have hb := div_round b
  have hc := (div_round r).2
  let A := (a:ℝ)-((a/S:ℤ):ℝ)*S
  let B := (b:ℝ)-((b/S:ℤ):ℝ)*S
  rw [show ((S:ℝ)*x-(((a/S:ℤ):ℝ)+((b/S:ℤ):ℝ)*t))*S =
      (S^2*x-(a+b*t))+(A+B*t) by dsimp [A,B]; ring]
  have hd : |A+B*t| ≤ (S:ℝ)+S := by
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (show 0 ≤ A from ha.1),abs_mul,abs_of_nonneg (show 0 ≤ B from hb.1)]
    exact add_le_add ha.2 ((mul_le_of_le_one_right hb.1 ht).trans hb.2)
  apply (abs_add_le ..).trans
  exact (add_le_add h hd).trans (by linarith only [hc])

theorem Enc.times (hp : Enc p t x) (hq : Enc q t y) (ht : |t| ≤ 1) :
    Enc (times p q) t (x*y) := by
  apply rounded _ _ _ ht
  push_cast
  exact prod_remainder hp hq ht
end Wits.Gaussian.V14.CheckedQuad
end
end

/-! ### V14BridgeQuadRef -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open InlineTransfer.Envelope InlineTransfer.Rebase

def signal (s : Bool) := if s then arc6 else arc5
def bias (s : Bool) : ℝ := if s then 44.609 else 35.9
def base (s : Bool) : ℤ := if s then 40 else 32
def which (s : Bool) : Fin 7 := if s then 6 else 5
def domain (s : Bool) : Set ℝ :=
  if s then Icc 40.36984 49.4 else Icc 31.972092 40.37349

def short (s : Bool) (t : ℝ) :=
  if s then -0.027759947997+t*(0.278618445061+t*(0.022889991007+t*(0.000507846651+t*(-0.000601352273))))
  else -0.021463651047+t*(0.291668975363+t*(0.021273278342+t*(0.000107778802+t*(-0.000536069855))))

def newDigits (s : Bool) : List ℤ :=
  let cs := if s then [356739676323233,2231994640394,89154554936,1015693302,-601352273]
    else [287111775695427,2333998475716,82948833948,215557604,-536069855]
  cs.map (fun z : ℤ => z * (10^58/8))

def loA (s : Bool) := (base s-10)*X
def hiA (s : Bool) := (base s+10)*X
def newMap (s : Bool) : Rebase.Map :=
  let i := which s
  ⟨1*(start i true+stop i true)-loA s-hiA s,1*(stop i true-start i true),hiA s-loA s⟩

theorem rebased (s : Bool) (x : ℝ) :
    point (newMap s) (argument0 (which s) true x) = (x-base s)/10 := by
  rw [newMap,rescale]
  cases s <;> norm_num [loA,hiA,base,X] <;> ring

theorem translated (s : Bool) (t : ℝ) :
    val t 0 (newDigits s)/(Y:ℝ) = short s t + bias s := by
  cases s <;> norm_num [val,Outer.evaluate,Outer.cheb,newDigits,short,bias,Y] <;> ring

def test (s : Bool) :=
  let i := which s
  decide ((Rebase.mass (residual (newMap s) (newDigits s) (refMap i true) (digits i)):ℤ) <
    10^63 * units (newMap s) (newDigits s) * units (refMap i true) (digits i))

set_option maxHeartbeats 75000000 in
theorem computed : ∀ s, test s = true := by decide +kernel

theorem inside {s : Bool} {x : ℝ} (hx : x ∈ domain s) : x ∈ support (which s) true := by
  have hd : ∀ s, start (which s) true ≤ (if s then 40369840 else 31972092)*10^27 ∧
      (if s then 49400000 else 40373490)*10^27 ≤ stop (which s) true := by decide +kernel
  have hh := hd s
  rw [support,mem_Icc,div_le_iff₀ X_pos,le_div_iff₀ X_pos]
  have h₁ := (Int.cast_le (R:=ℝ)).mpr hh.1
  have h₂ := (Int.cast_le (R:=ℝ)).mpr hh.2
  cases s <;> norm_num [domain,X,mem_Icc] at hx h₁ h₂ ⊢ <;>
    constructor <;> linarith only [hx.1,hx.2,h₁,h₂]

theorem approximate {s : Bool} {x : ℝ} (hx : x ∈ domain s) :
    |signal s x-short s ((x-base s)/10)| ≤ 1e-7 := by
  let i := which s
  have hm : 0 < (newMap s).d := by cases s <;> decide +kernel
  have hr := (ranges i true).1
  have hp := mul_pos (units_pos (newMap s) (newDigits s) hm)
    (units_pos (refMap i true) (digits i) hr)
  have he : signal s x = continued94 (ref i) x - bias s := by cases s <;> rfl
  have hd := max_error (refMap i true) (digits i) (ds:=newDigits s) hm hr
    (support_chart i true (inside hx))
  have hs : |val (point (newMap s) (argument0 i true x)) 0 (newDigits s) / (Y:ℝ) -
      continued94 (ref i) x| < ((10^63:ℤ):ℝ)/Y := by
    rw [←ref_at i true,←sub_div,abs_div,abs_of_pos Y_pos,div_lt_div_iff_of_pos_right Y_pos]
    apply (mul_lt_mul_iff_of_pos_right hp).mp
    apply hd.trans_lt
    rw [←mul_assoc]
    have ht := of_decide_eq_true (computed s)
    exact_mod_cast ht
  rw [rebased,translated] at hs
  rw [he,show continued94 (ref i) x-bias s-short s ((x-base s)/10) =
    -(short s ((x-base s)/10)+bias s-continued94 (ref i) x) by ring,abs_neg]
  exact hs.le.trans (by norm_num [Y])
end Wits.Gaussian.V14.CheckedQuad
end
end
end

/- Source module: V14BridgeQuadPower -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real
def rep : ℕ := 30
def truncSq (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => let z := truncSq m n; z*z/10^24

def lower (a : ℤ) : ℤ := truncSq (S+a/(2^rep:ℤ)).toNat rep
def upper (a : ℤ) := S*S / lower (-a) + 1
def centerExp (a : ℤ) : Line := ⟨lower a,0,upper a-lower a⟩

theorem trunc_le (m n : ℕ) : (truncSq m n:ℝ) / S ≤ ((m:ℝ) / S) ^ (2^n:ℕ) := by
  induction n with
  | zero => simp [truncSq]
  | succ n ih =>
    rw [pow_succ,pow_mul,sq]
    apply le_trans _ (mul_self_le_mul_self (div_nonneg (Nat.cast_nonneg _) spos.le) ih)
    rw [truncSq,div_mul_div_comm]
    let z := truncSq m n
    have h : ((z*z/10^24:ℕ):ℝ)*S ≤ (z:ℝ)*z := by
      have he : ((10^24:ℕ):ℝ) = S := by norm_num [S]
      rw [←he]
      exact_mod_cast Nat.div_mul_le_self (z*z) (10^24)
    rw [div_le_div_iff₀ spos (mul_pos spos spos)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h spos.le)
    ring

theorem init_le (a : ℤ) :
    ((S+a/(2^rep:ℤ)).toNat:ℝ)/S ≤ exp ((a:ℝ)/S/((2^rep:ℕ):ℝ)) := by
  rcases le_total 0 (S+a/(2^rep:ℤ)) with h|h
  · apply le_trans _ (Real.add_one_le_exp _)
    have hd : (((a/(2^rep:ℤ)):ℤ):ℝ)*((2^rep:ℕ):ℝ) ≤ a := by
      exact_mod_cast Int.ediv_mul_le a (by positivity : (2^rep:ℤ) ≠ 0)
    have hc : ((S+a/(2^rep:ℤ)).toNat:ℝ) = S+((a/(2^rep:ℤ)):ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    rw [hc,add_div,div_self spos.ne',add_comm,div_right_comm (a:ℝ)]
    exact add_le_add (div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hd) spos.le) le_rfl
  rw [Int.toNat_eq_zero.mpr h,Nat.cast_zero,zero_div]
  exact (exp_pos _).le

theorem lower_ok (a : ℤ) : (lower a:ℝ) ≤ S*exp ((a:ℝ)/S) := by
  rw [mul_comm,←div_le_iff₀ spos,lower,Int.cast_natCast]
  apply (trunc_le _ _).trans
  have hn := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) spos.le) (init_le a) (2^rep:ℕ)
  rwa [←exp_nat_mul,mul_div_cancel₀ _ (by positivity : ((2^rep:ℕ):ℝ) ≠ 0)] at hn

theorem upper_ok {a : ℤ} (h : 0 < lower (-a)) : (S:ℝ)*exp ((a:ℝ)/S) ≤ upper a := by
  have hh := lower_ok (-a)
  rw [Int.cast_neg,neg_div,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hh
  have he : (S:ℝ)*S ≤ (upper a:ℝ)*lower (-a) := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (S*S) h).le
  apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr h)
  rw [mul_assoc,mul_comm (exp _)]
  exact (mul_le_mul_of_nonneg_left hh spos.le).trans he

theorem center_ok {a : ℤ} (h : 0 < lower (-a)) (t : ℝ) :
    Enc (centerExp a) t (exp ((a:ℝ)/S)) := by
  simp only [Enc,centerExp,Int.cast_zero,Int.cast_sub,zero_mul,add_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr (lower_ok _))]
  exact sub_le_sub (upper_ok h) le_rfl
end Wits.Gaussian.V14.CheckedQuad
end
end
