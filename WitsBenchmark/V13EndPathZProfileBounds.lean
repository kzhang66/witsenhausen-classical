/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathZRemainder


/- Source module: V13EndPathZOperator -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

def phaseOp (a : ℕ → ℤ) (g : ℕ → ℂ) :=
  (∑ j ∈ Finset.range 21, (a j:ℂ)*g j)/(arcScale:ℂ)
def doubleOp (i : Fin 13) (g h : ℕ → ℂ) :=
  ∑ k : Fin 11, phaseOp (indexU i k) g*h k.val
def sArg (τ : ℂ) := (τ-(pinned:ℂ))/(0.004:ℂ)
def phaseT (τ : ℂ) (k : ℕ) := Tdisk k (sArg τ)
def phaseD (τ : ℂ) (k : ℕ) := Ddisk k (sArg τ)*250
def phaseS (τ : ℂ) (k : ℕ) := Sdisk k (sArg τ)*250*250
def rowT (z : ℂ) (k : ℕ) := Tdisk k z
def rowD (z : ℂ) (k : ℕ) := Ddisk k z
def rowS (z : ℂ) (k : ℕ) := Sdisk k z

def boundedZ (g : ℕ → ℂ) (G : ℕ → ℕ) := ∀ k, ‖g k‖ ≤ (G k:ℝ)
variable {g h : ℕ → ℂ} {G H : ℕ → ℕ}

theorem norm_phaseOp (a : ℕ → ℤ) (hg : boundedZ g G) :
    ‖phaseOp a g‖ ≤ (scaleVal G a:ℝ)/arcScale := by
  rw [phaseOp,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ arith_scale.le
  rw [scaleVal,Nat.cast_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul,Nat.cast_mul,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg _)

theorem norm_doubleOp (i : Fin 13) (hg : boundedZ g G) (hh : boundedZ h H) :
    ‖doubleOp i g h‖ ≤ (scaleU G H i:ℝ)/arcScale := by
  rw [doubleOp,scaleU,Nat.cast_sum,Finset.sum_div]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul,Nat.cast_mul,←div_mul_eq_mul_div]
  exact mul_le_mul (norm_phaseOp _ hg) (hh k.val) (norm_nonneg _)
    (div_nonneg (Nat.cast_nonneg _) arith_scale.le)

theorem normalized_arg (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) : ‖sArg τ‖ ≤ (↑(1:ℕ):ℝ) := by
  rw [sArg,norm_div,show ‖(0.004:ℂ)‖ = (0.004:ℝ) by norm_num,Nat.cast_one]
  exact (div_le_one (by norm_num : (0:ℝ)<0.004)).mpr ht

theorem phase_controls (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) :
    boundedZ (phaseT τ) tph ∧ boundedZ (phaseD τ) dph ∧ boundedZ (phaseS τ) sph := by
  refine ⟨T_major (normalized_arg ht),?_,?_⟩
  · intro k
    rw [phaseD,dph,norm_mul,show ‖(250:ℂ)‖ = (250:ℝ) by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_right (D_major (normalized_arg ht) k) (by norm_num)
  · intro k
    rw [phaseS,sph,norm_mul,norm_mul,show ‖(250:ℂ)‖ = (250:ℝ) by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (S_major (normalized_arg ht) k) (by norm_num)) (by norm_num)

theorem real_control (hx : |x| ≤ 1) : boundedZ (rowT x) oneT := by
  intro k
  rw [rowT,Treal,Complex.norm_real,Real.norm_eq_abs,oneT,Nat.cast_one]
  exact cheb_bounded k hx

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathZOpBounds_M -/
@[expose] public section

/-! ### V13EndPathZOpBounds -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

theorem numerical_limit {a : ℝ} {m n : ℕ} (ha : a ≤ (m:ℝ)/arcScale)
    (hw : 100*m < n*arcScale) : a < (n:ℝ)/100 := by
  have he : 100*(m:ℝ) < n*arcScale := by exact_mod_cast hw
  refine ha.trans_lt ?_
  rw [div_lt_div_iff₀ arith_scale (by norm_num)]
  linarith

theorem switch_control (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (j : Fin 14) :
    ‖phaseOp (indexCut j) (phaseD τ)‖ < 1.34 ∧
    ‖phaseOp (indexCut j) (phaseS τ)‖ < 0.02 := by
  obtain ⟨_,hd,hs⟩ := phase_controls ht
  obtain ⟨h₁,h₂⟩ := cut_disk_check j
  exact ⟨(numerical_limit (norm_phaseOp _ hd) h₁).trans_le (by norm_num),
    (numerical_limit (norm_phaseOp _ hs) h₂).trans_le (by norm_num)⟩

theorem span_control (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (i : Fin 13) :
    ‖phaseOp (intervalRow i) (phaseD τ)‖ < 1.34 ∧
    ‖phaseOp (intervalRow i) (phaseS τ)‖ < 0.02 := by
  obtain ⟨_,hd,hs⟩ := phase_controls ht
  obtain ⟨h₁,h₂⟩ := interval_disk_check i
  exact ⟨(numerical_limit (norm_phaseOp _ hd) h₁).trans_le (by norm_num),
    (numerical_limit (norm_phaseOp _ hs) h₂).trans_le (by norm_num)⟩

def offT (z : ℂ) (k : ℕ) := if k = 0 then 0 else rowT z k

theorem off_control (hz : ‖z‖ ≤ 3.5) : boundedZ (offT z) bandT := by
  intro k
  by_cases h : k = 0
  · simp [offT,bandT,h]
  · simp only [offT,bandT,if_neg h]
    exact T_major (hz.trans (by norm_num)) _

theorem off_constant (g : ℕ → ℂ) (i : Fin 13) (z : ℂ) :
    doubleOp i g (rowT z) - phaseOp (indexU i 0) g = doubleOp i g (offT z) := by
  unfold doubleOp
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n:=10)]
  simp only [offT,rowT,Fin.val_zero,Fin.val_succ,if_true,Nat.succ_ne_zero,if_false,
    Tdisk,mul_zero,mul_one,zero_add,add_sub_cancel_left]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathZOpDiff -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

theorem sArg_deriv (τ : ℂ) : HasDerivAt sArg 250 τ := by
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' τ).sub_const (pinned:ℂ)).div_const (0.004:ℂ))) (Eq.symm ?_)
  norm_num

theorem ph_first (τ : ℂ) (k : ℕ) : HasDerivAt (fun a => phaseT a k) (phaseD τ k) τ :=
  (first_T k (sArg τ)).comp τ (sArg_deriv τ)

theorem ph_second (τ : ℂ) (k : ℕ) : HasDerivAt (fun a => phaseD a k) (phaseS τ k) τ :=
  ((second_T k (sArg τ)).comp τ (sArg_deriv τ)).mul_const _

theorem phaseOp_diff {g : ℂ → ℕ → ℂ} {dg : ℕ → ℂ} (a : ℕ → ℤ)
    (hg : ∀ k, HasDerivAt (fun t => g t k) (dg k) τ) :
    HasDerivAt (fun t => phaseOp a (g t)) (phaseOp a dg) τ :=
  (HasDerivAt.sum (u:=Finset.range 21) (A:=fun j t => (a j:ℂ)*g t j)
    (fun j _ => (hg j).const_mul (a j:ℂ))).div_const _

theorem phase_diff {g : ℂ → ℕ → ℂ} {dg : ℕ → ℂ} (h : ℕ → ℂ)
    (hg : ∀ k, HasDerivAt (fun t => g t k) (dg k) τ) (i : Fin 13) :
    HasDerivAt (fun t => doubleOp i (g t) h) (doubleOp i dg h) τ :=
  HasDerivAt.sum (u:=Finset.univ) (A:=fun k : Fin 11 => fun t =>
    phaseOp (indexU i k) (g t)*h k.val)
    (fun k _ => (phaseOp_diff (g:=g) (indexU i k) hg).mul_const (h k.val))

theorem row_diff {h : ℂ → ℕ → ℂ} {dh : ℕ → ℂ} (g : ℕ → ℂ)
    (hh : ∀ k, HasDerivAt (fun t => h t k) (dh k) z) (i : Fin 13) :
    HasDerivAt (fun t => doubleOp i g (h t)) (doubleOp i g dh) z :=
  HasDerivAt.sum (u:=Finset.univ) (A:=fun k : Fin 11 => fun t =>
    phaseOp (indexU i k) g*h t k.val)
    (fun k _ => (hh k.val).const_mul _)

def signalDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseT τ) (rowT z)
def velocityDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseD τ) (rowT z)
def accelerationDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseS τ) (rowT z)
def slopeDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseT τ) (rowD z)
def curveDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseT τ) (rowS z)
def mixedDisk (i : Fin 13) (τ z : ℂ) := doubleOp i (phaseD τ) (rowD z)

theorem signal_calculus (i : Fin 13) (τ z : ℂ) :
    HasDerivAt (fun a => signalDisk i a z) (velocityDisk i τ z) τ ∧
    HasDerivAt (fun a => velocityDisk i a z) (accelerationDisk i τ z) τ ∧
    HasDerivAt (signalDisk i τ) (slopeDisk i τ z) z ∧
    HasDerivAt (slopeDisk i τ) (curveDisk i τ z) z ∧
    HasDerivAt (fun a => slopeDisk i a z) (mixedDisk i τ z) τ :=
  ⟨phase_diff (g:=phaseT) (rowT z) (ph_first τ) i,
    phase_diff (g:=phaseD) (rowT z) (ph_second τ) i,
    row_diff (h:=rowT) (phaseT τ) (dh:=rowD z) (fun k => first_T k z) i,
    row_diff (h:=rowD) (phaseT τ) (dh:=rowS z) (fun k => second_T k z) i,
    phase_diff (g:=phaseT) (rowD z) (ph_first τ) i⟩

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathZProfileBounds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

theorem analytic_velocity (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖velocityDisk i τ x‖ < 1.39 ∧ ‖accelerationDisk i τ x‖ < 0.02 := by
  obtain ⟨_,hd,hs⟩ := phase_controls ht
  obtain ⟨h₁,h₂,_⟩ := profile_disk_check i
  have hr := real_control hx
  exact ⟨(numerical_limit (norm_doubleOp _ hd hr) h₁).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ hs hr) h₂).trans_le (by norm_num)⟩

theorem analytic_cell (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (hz : ‖z‖ ≤ 3.5) (i : Fin 13) :
    ‖signalDisk i τ z-phaseOp (indexU i 0) (phaseT τ)‖ < 1.8 ∧
    ‖velocityDisk i τ z‖ < 2 ∧ ‖slopeDisk i τ z‖ < 0.5 ∧
    ‖mixedDisk i τ z‖ < 0.3 ∧ ‖curveDisk i τ z‖ < 0.04 := by
  obtain ⟨h₀,hd,_⟩ := phase_controls ht
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅⟩ := profile_disk_check i
  have hz₄ : ‖z‖ ≤ (↑(4:ℕ):ℝ) := hz.trans (by norm_num)
  have hb : boundedZ (rowT z) (majT 4) := T_major hz₄
  have hc : boundedZ (rowD z) (majD 4) := D_major hz₄
  have hs : boundedZ (rowS z) (majS 4) := S_major hz₄
  rw [signalDisk,off_constant]
  exact ⟨(numerical_limit (norm_doubleOp _ h₀ (off_control hz)) h₁).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ hd hb) h₂).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ h₀ hc) h₃).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ hd hc) h₄).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ h₀ hs) h₅).trans_le (by norm_num)⟩

theorem original_extension (a : List ℤ) (θ : ℝ) :
    phaseOp (atIndex a) (phaseT θ) = (arcSeries a (phaseVar θ):ℂ) := by
  have he : sArg θ = (phaseVar θ:ℂ) := by
    rw [sArg,phaseVar];push_cast;rfl
  unfold phaseOp arcSeries phaseT
  simp only [he,Treal,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.ofReal_natCast]

theorem profile_extension (i : Fin 13) (θ x : ℝ) :
    signalDisk i θ x = (cellSeries θ i x:ℂ) := by
  simp only [signalDisk,doubleOp,indexU,rowT,Treal,original_extension,cellSeries,
    Complex.ofReal_sum,Complex.ofReal_mul]

end Wits.Gaussian.V13.FixedPath
end
end
