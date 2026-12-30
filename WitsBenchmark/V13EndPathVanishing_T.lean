/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathSquare_M
public import WitsBenchmark.V14OuterArc_M

public import WitsBenchmark.V14PhaseEllipseTail



/- Source module: V13EndPathPoly -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {L : (ℝ × ℝ → ℝ) → ℝ}

theorem evaluate (h : Law L) (F : ℝ × ℝ → ℝ)
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ c₃ c₄ : ℝ)
    (he : ∀ p, F p =
      a₀ + a₁ * mon 1 0 p + a₂ * mon 2 0 p +
      b₀ * mon 0 1 p + b₁ * mon 1 1 p + b₂ * mon 2 1 p +
      c₀ * mon 0 2 p + c₁ * mon 1 2 p + c₂ * mon 2 2 p +
      c₃ * mon 3 2 p + c₄ * mon 4 2 p) :
    L F = a₀ + a₁ * mom L 1 0 + a₂ * mom L 2 0 +
      b₀ * mom L 0 1 + b₁ * mom L 1 1 + b₂ * mom L 2 1 +
      c₀ * mom L 0 2 + c₁ * mom L 1 2 + c₂ * mom L 2 2 +
      c₃ * mom L 3 2 + c₄ * mom L 4 2 := by
  have ha {A : ℝ × ℝ → ℝ} {z : ℝ} (c : ℝ) (i j : ℕ)
      (hh : Continuous A ∧ L A = z) :
      Continuous (fun p => A p+c*mon i j p) ∧
      L (fun p => A p+c*mon i j p) = z+c*mom L i j := by
    have hu := continuous_const (y:=c) |>.mul (mon_cont i j)
    exact ⟨hh.1.add hu,(h.add A (fun p => c*mon i j p) hh.1 hu).trans
      (congrArg₂ (·+·) hh.2 (h.scale c _))⟩
  have h₀ : Continuous (fun _ : ℝ × ℝ => a₀) ∧ L (fun _ => a₀) = a₀ :=
    ⟨continuous_const,h.const _⟩
  have h₁ := ha a₂ 2 0 (ha a₁ 1 0 h₀)
  have h₂ := ha b₂ 2 1 (ha b₁ 1 1 (ha b₀ 0 1 h₁))
  have h₃ := ha c₂ 2 2 (ha c₁ 1 2 (ha c₀ 0 2 h₂))
  rw [funext he]
  exact (ha c₄ 4 2 (ha c₃ 3 2 h₃)).2

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathDetTest_M -/
@[expose] public section

/-! ### V13EndPathDetTest -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {L : (ℝ × ℝ → ℝ) → ℝ}

def detTest (p q r : ℝ × ℝ) :=
  ((q.1-r.1)*p.1*p.2+(r.1-p.1)*q.1*q.2+(p.1-q.1)*r.1*r.2)^2

theorem detTest_r (h : Law L) (p q : ℝ × ℝ) :
    L (fun r : ℝ × ℝ => p.2^2*p.1^2*q.1^2 - 2*p.2^2*p.1^2*q.1*r.1 + p.2^2*p.1^2*r.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2*q.1*r.1 + 2*p.2*q.2*p.1*q.1^2*r.1 - 2*p.2*q.2*p.1*q.1*r.1^2 + 2*p.2*r.2*p.1^2*q.1*r.1 - 2*p.2*r.2*p.1^2*r.1^2 - 2*p.2*r.2*p.1*q.1^2*r.1 + 2*p.2*r.2*p.1*q.1*r.1^2 + q.2^2*p.1^2*q.1^2 - 2*q.2^2*p.1*q.1^2*r.1 + q.2^2*q.1^2*r.1^2 - 2*q.2*r.2*p.1^2*q.1*r.1 + 2*q.2*r.2*p.1*q.1^2*r.1 + 2*q.2*r.2*p.1*q.1*r.1^2 - 2*q.2*r.2*q.1^2*r.1^2 + r.2^2*p.1^2*r.1^2 - 2*r.2^2*p.1*q.1*r.1^2 + r.2^2*q.1^2*r.1^2) =
    -2*(mom L 1 0)*p.2^2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1*q.1^2 - 2*(mom L 1 0)*q.2^2*p.1*q.1^2 + 2*(mom L 1 1)*p.2*p.1^2*q.1 - 2*(mom L 1 1)*p.2*p.1*q.1^2 - 2*(mom L 1 1)*q.2*p.1^2*q.1 + 2*(mom L 1 1)*q.2*p.1*q.1^2 + (mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 0)*p.2*q.2*p.1*q.1 + (mom L 2 0)*q.2^2*q.1^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2*p.1*q.1 + 2*(mom L 2 1)*q.2*p.1*q.1 - 2*(mom L 2 1)*q.2*q.1^2 + (mom L 2 2)*p.1^2 - 2*(mom L 2 2)*p.1*q.1 + (mom L 2 2)*q.1^2 + p.2^2*p.1^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + q.2^2*p.1^2*q.1^2 := by
  refine (evaluate h _
      (p.2^2*p.1^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + q.2^2*p.1^2*q.1^2) (-2*p.2^2*p.1^2*q.1 + 2*p.2*q.2*p.1^2*q.1 + 2*p.2*q.2*p.1*q.1^2 - 2*q.2^2*p.1*q.1^2) (p.2^2*p.1^2 - 2*p.2*q.2*p.1*q.1 + q.2^2*q.1^2)
      0 (2*p.2*p.1^2*q.1 - 2*p.2*p.1*q.1^2 - 2*q.2*p.1^2*q.1 + 2*q.2*p.1*q.1^2) (-2*p.2*p.1^2 + 2*p.2*p.1*q.1 + 2*q.2*p.1*q.1 - 2*q.2*q.1^2)
      0 0 (p.1^2 - 2*p.1*q.1 + q.1^2)
      0 0
      (by intro r;simp only [mon];ring)).trans ?_
  ring

theorem detTest_q (h : Law L) (p : ℝ × ℝ) :
    L (fun q : ℝ × ℝ => -2*(mom L 1 0)*p.2^2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1*q.1^2 - 2*(mom L 1 0)*q.2^2*p.1*q.1^2 + 2*(mom L 1 1)*p.2*p.1^2*q.1 - 2*(mom L 1 1)*p.2*p.1*q.1^2 - 2*(mom L 1 1)*q.2*p.1^2*q.1 + 2*(mom L 1 1)*q.2*p.1*q.1^2 + (mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 0)*p.2*q.2*p.1*q.1 + (mom L 2 0)*q.2^2*q.1^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2*p.1*q.1 + 2*(mom L 2 1)*q.2*p.1*q.1 - 2*(mom L 2 1)*q.2*q.1^2 + (mom L 2 2)*p.1^2 - 2*(mom L 2 2)*p.1*q.1 + (mom L 2 2)*q.1^2 + p.2^2*p.1^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + q.2^2*p.1^2*q.1^2) =
    -2*(mom L 1 0)^2*p.2^2*p.1^2 + 4*(mom L 1 0)*(mom L 1 1)*p.2*p.1^2 + 4*(mom L 1 0)*(mom L 2 1)*p.2*p.1 - 4*(mom L 1 0)*(mom L 2 2)*p.1 - 2*(mom L 1 1)^2*p.1^2 - 4*(mom L 1 1)*(mom L 2 0)*p.2*p.1 + 4*(mom L 1 1)*(mom L 2 1)*p.1 + 2*(mom L 2 0)*(mom L 2 2) + 2*(mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 1)^2 - 4*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 2)*p.1^2 := by
  refine (evaluate h _
      ((mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 1)*p.2*p.1^2 + (mom L 2 2)*p.1^2) (-2*(mom L 1 0)*p.2^2*p.1^2 + 2*(mom L 1 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2*p.1 - 2*(mom L 2 2)*p.1) (-2*(mom L 1 1)*p.2*p.1 + (mom L 2 2) + p.2^2*p.1^2)
      0 (2*(mom L 1 0)*p.2*p.1^2 - 2*(mom L 1 1)*p.1^2 - 2*(mom L 2 0)*p.2*p.1 + 2*(mom L 2 1)*p.1) (2*(mom L 1 0)*p.2*p.1 + 2*(mom L 1 1)*p.1 - 2*(mom L 2 1) - 2*p.2*p.1^2)
      0 0 (-2*(mom L 1 0)*p.1 + (mom L 2 0) + p.1^2)
      0 0
      (by intro q;simp only [mon];ring)).trans ?_
  ring

theorem detTest_p (h : Law L) :
    L (fun p : ℝ × ℝ => -2*(mom L 1 0)^2*p.2^2*p.1^2 + 4*(mom L 1 0)*(mom L 1 1)*p.2*p.1^2 + 4*(mom L 1 0)*(mom L 2 1)*p.2*p.1 - 4*(mom L 1 0)*(mom L 2 2)*p.1 - 2*(mom L 1 1)^2*p.1^2 - 4*(mom L 1 1)*(mom L 2 0)*p.2*p.1 + 4*(mom L 1 1)*(mom L 2 1)*p.1 + 2*(mom L 2 0)*(mom L 2 2) + 2*(mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 1)^2 - 4*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 2)*p.1^2) =
    -6*(mom L 1 0)^2*(mom L 2 2) + 12*(mom L 1 0)*(mom L 1 1)*(mom L 2 1) - 6*(mom L 1 1)^2*(mom L 2 0) + 6*(mom L 2 0)*(mom L 2 2) - 6*(mom L 2 1)^2 := by
  refine (evaluate h _
      (2*(mom L 2 0)*(mom L 2 2) - 2*(mom L 2 1)^2) (-4*(mom L 1 0)*(mom L 2 2) + 4*(mom L 1 1)*(mom L 2 1)) (-2*(mom L 1 1)^2 + 2*(mom L 2 2))
      0 (4*(mom L 1 0)*(mom L 2 1) - 4*(mom L 1 1)*(mom L 2 0)) (4*(mom L 1 0)*(mom L 1 1) - 4*(mom L 2 1))
      0 0 (-2*(mom L 1 0)^2 + 2*(mom L 2 0))
      0 0
      (by intro p;simp only [mon];ring)).trans ?_
  ring

theorem detTest_moment (h : Law L) :
    triple L detTest = 6*((mom L 2 0-mom L 1 0^2)*(mom L 2 2-mom L 1 1^2) -
        (mom L 2 1-mom L 1 0*mom L 1 1)^2) := by
  unfold triple detTest
  have h₁ (p q : ℝ × ℝ) : L (fun r : ℝ × ℝ => ((q.1-r.1)*p.1*p.2+(r.1-p.1)*q.1*q.2+(p.1-q.1)*r.1*r.2)^2) =
      -2*(mom L 1 0)*p.2^2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1*q.1^2 - 2*(mom L 1 0)*q.2^2*p.1*q.1^2 + 2*(mom L 1 1)*p.2*p.1^2*q.1 - 2*(mom L 1 1)*p.2*p.1*q.1^2 - 2*(mom L 1 1)*q.2*p.1^2*q.1 + 2*(mom L 1 1)*q.2*p.1*q.1^2 + (mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 0)*p.2*q.2*p.1*q.1 + (mom L 2 0)*q.2^2*q.1^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2*p.1*q.1 + 2*(mom L 2 1)*q.2*p.1*q.1 - 2*(mom L 2 1)*q.2*q.1^2 + (mom L 2 2)*p.1^2 - 2*(mom L 2 2)*p.1*q.1 + (mom L 2 2)*q.1^2 + p.2^2*p.1^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + q.2^2*p.1^2*q.1^2 := by
    convert detTest_r h p q using 2
    funext r
    ring
  simp_rw [h₁,detTest_q h,detTest_p h]
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathNoise -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def μm (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ) (i j : ℕ) (y : ℝ) :=
  mom (expect μ U V a y) i j
def column (a : ℝ) (i j : ℕ) (y : ℝ) (p : ℝ × ℝ) :=
  mon i j (y-atTime a p,p.2)*bell y a p

theorem mass_diff (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (mass μ U V a) (-mass μ U V a y*μm μ U V a 1 0 y) y := by
  have hn := mass_pos h a y
  have he : HasDerivAt (mass μ U V a) (avg μ U V (fun p => -column a 1 0 y p)) y := by
    refine average_diff h (F:=fun x => bell x a) (G:=fun x p => -column a 1 0 x p) ?_ ?_ ?_ y
    · unfold Function.uncurry bell gauss atTime;fun_prop
    · unfold Function.uncurry column mon bell gauss atTime;fun_prop
    · intro x p
      refine HasDerivAt.congr_deriv ((gauss_deriv (x-atTime a p)).comp x ((hasDerivAt_id' x).sub_const (atTime a p))) ?_
      simp only [column,mon,bell,pow_one,pow_zero,mul_one,neg_mul]
  rw [show -mass μ U V a y*μm μ U V a 1 0 y = avg μ U V (fun p => -column a 1 0 y p) by
    rw [μm,mom,expect,neg_mul,mul_div_cancel₀ _ hn.ne',avg,integral_neg];rfl]
  exact he

theorem column_diff (a : ℝ) (i j : ℕ) (p : ℝ × ℝ) (y : ℝ) :
    HasDerivAt (fun x => column a i j x p)
      ((i:ℝ)*column a (i-1) j y p-column a (i+1) j y p) y := by
  have hx := (hasDerivAt_id' y).sub_const (atTime a p)
  have hg := (gauss_deriv (y-atTime a p)).comp y hx
  refine HasDerivAt.congr_deriv ((((hx.fun_pow i).mul_const (p.2^j)).fun_mul hg)) ?_
  unfold column mon bell
  simp only [pow_succ,Function.comp_apply]
  ring

theorem raw_diff (h : Data μ U V M) (a : ℝ) (i j : ℕ) (y : ℝ) :
    HasDerivAt (fun x => raw μ U V a x (mon i j))
      ((i:ℝ)*raw μ U V a y (mon (i-1) j) - raw μ U V a y (mon (i+1) j)) y := by
  have hi (k) := average_integrable h (F:=column a k j y)
    (by unfold column mon bell gauss atTime;fun_prop)
  have hd := average_diff h (F:=column a i j)
    (G:=fun x p => (i:ℝ)*column a (i-1) j x p-column a (i+1) j x p)
    (by unfold Function.uncurry column mon bell gauss atTime;fun_prop)
    (by unfold Function.uncurry column mon bell gauss atTime;fun_prop)
    (fun x p => column_diff a i j p x) y
  rw [integral_sub ((hi (i-1)).const_mul _) (hi (i+1)),integral_const_mul] at hd
  exact hd

theorem normalized_diff (h : Data μ U V M) (a : ℝ) (i j : ℕ) (y : ℝ) :
    HasDerivAt (μm μ U V a i j)
      ((i:ℝ)*μm μ U V a (i-1) j y-μm μ U V a (i+1) j y+
        μm μ U V a 1 0 y*μm μ U V a i j y) y := by
  have hn := mass_pos h a y
  refine HasDerivAt.congr_deriv ((raw_diff h a i j y).div (mass_diff h a y) hn.ne') ?_
  unfold μm mom expect
  field_simp
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathPairTest -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {L : (ℝ × ℝ → ℝ) → ℝ}

def pairTest (p q _ : ℝ × ℝ) :=
  (p.1^2*q.1^2+p.1*q.1-p.1^2-q.1^2)*(p.2-q.2)^2

theorem pairTest_r (h : Law L) (p q : ℝ × ℝ) :
    L (fun _ : ℝ × ℝ => p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2) =
    p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2 := by
  refine (evaluate h _
      (p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2) 0 0
      0 0 0
      0 0 0
      0 0
      (by intro r;simp only [mon];ring)).trans ?_
  ring

theorem pairTest_q (h : Law L) (p : ℝ × ℝ) :
    L (fun q : ℝ × ℝ => p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2) =
    2*(mom L 0 1)*p.2*p.1^2 - (mom L 0 2)*p.1^2 + (mom L 1 0)*p.2^2*p.1 - 2*(mom L 1 1)*p.2*p.1 + (mom L 1 2)*p.1 + (mom L 2 0)*p.2^2*p.1^2 - (mom L 2 0)*p.2^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2 + (mom L 2 2)*p.1^2 - (mom L 2 2) - p.2^2*p.1^2 := by
  refine (evaluate h _
      (-p.2^2*p.1^2) (p.2^2*p.1) (p.2^2*p.1^2 - p.2^2)
      (2*p.2*p.1^2) (-2*p.2*p.1) (-2*p.2*p.1^2 + 2*p.2)
      (-p.1^2) (p.1) (p.1^2 - 1)
      0 0
      (by intro q;simp only [mon];ring)).trans ?_
  ring

theorem pairTest_p (h : Law L) :
    L (fun p : ℝ × ℝ => 2*(mom L 0 1)*p.2*p.1^2 - (mom L 0 2)*p.1^2 + (mom L 1 0)*p.2^2*p.1 - 2*(mom L 1 1)*p.2*p.1 + (mom L 1 2)*p.1 + (mom L 2 0)*p.2^2*p.1^2 - (mom L 2 0)*p.2^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2 + (mom L 2 2)*p.1^2 - (mom L 2 2) - p.2^2*p.1^2) =
    4*(mom L 0 1)*(mom L 2 1) - 2*(mom L 0 2)*(mom L 2 0) + 2*(mom L 1 0)*(mom L 1 2) - 2*(mom L 1 1)^2 + 2*(mom L 2 0)*(mom L 2 2) - 2*(mom L 2 1)^2 - 2*(mom L 2 2) := by
  refine (evaluate h _
      (-(mom L 2 2)) ((mom L 1 2)) (-(mom L 0 2) + (mom L 2 2))
      (2*(mom L 2 1)) (-2*(mom L 1 1)) (2*(mom L 0 1) - 2*(mom L 2 1))
      (-(mom L 2 0)) ((mom L 1 0)) ((mom L 2 0) - 1)
      0 0
      (by intro p;simp only [mon];ring)).trans ?_
  ring

theorem pairTest_moment (h : Law L) :
    triple L pairTest = 2*(mom L 2 2*mom L 2 0+mom L 1 2*mom L 1 0-mom L 2 2-mom L 0 2*mom L 2 0-
      (mom L 2 1^2+mom L 1 1^2-2*mom L 2 1*mom L 0 1)) := by
  unfold triple pairTest
  have h₁ (p q : ℝ × ℝ) : L (fun _ : ℝ × ℝ => (p.1^2*q.1^2+p.1*q.1-p.1^2-q.1^2)*(p.2-q.2)^2) =
      p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2 := by
    convert pairTest_r h p q using 2
    funext r
    ring
  simp_rw [h₁,pairTest_q h,pairTest_p h]
  ring

end Wits.Gaussian.V13.FixedPath
end
end
end

/- Source module: V13EndPathResidual -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

theorem mon_weighted (h : Data μ U V M) (a y : ℝ) (F : ℝ × ℝ → ℝ) :
    mass μ U V a y*expect μ U V a y F = raw μ U V a y F := by
  rw [expect,mul_div_cancel₀ _ (mass_pos h a y).ne']

theorem noise_eq (h : Data μ U V M) (a y : ℝ) :
    μm μ U V a 1 0 y = y-post μ U V a y := by
  have hv : raw μ U V a y (mon 1 0) = -avg μ U V (factor y y a) := by
    rw [raw,avg,avg,←integral_neg]
    exact integral_congr_ae (.of_forall fun x => by simp only [mon,pow_one,pow_zero,factor];ring)
  rw [μm,mom,expect,hv,shift_first h,post,neg_div,sub_div,
    mul_div_cancel_right₀ _ (mass_pos h a y).ne',neg_sub]

def linearD (m : ℝ) (p : ℝ × ℝ) := p.2*(1+(m-p.1)*p.1)
def squareD (m : ℝ) (p : ℝ × ℝ) :=
  p.2^2*(2+4*(m-p.1)*p.1+(m-p.1)^2*(p.1^2-1))

theorem linearD_moment (h : Law L) (m : ℝ) :
    L (linearD m) = mom L 0 1 + m*mom L 1 1 - mom L 2 1 := by
  refine (evaluate h _ 0 0 0 1 m (-1) 0 0 0 0 0
    (by intro p;simp only [mon,linearD];ring)).trans ?_
  ring

theorem squareD_moment (h : Law L) (m : ℝ) :
    L (squareD m) = (2-m^2)*mom L 0 2+6*m*mom L 1 2+(m^2-5)*mom L 2 2-
      2*m*mom L 3 2+mom L 4 2 := by
  refine (evaluate h _ 0 0 0 0 0 0 (2-m^2) (6*m) (m^2-5) (-2*m) 1
    (by intro p;simp only [mon,squareD];ring)).trans ?_
  ring

def direct (L : (ℝ × ℝ → ℝ) → ℝ) :=
  let m := mom L 1 0
  L (squareD m) - 2*(L (linearD m))^2

theorem direct_formula (h : Data μ U V M) (a y : ℝ) :
    secondVar μ U V a y = mass μ U V a y*direct (expect μ U V a y) := by
  let b := post μ U V a y
  let m := μm μ U V a 1 0 y
  have he (p : ℝ × ℝ) : m-(y-atTime a p) = atTime a p-b := by
    unfold m b
    rw [noise_eq h]
    ring
  have hl : mass μ U V a y*expect μ U V a y (linearD m) =
      avg μ U V (l1 y b a) := by
    rw [mon_weighted h,raw]
    simp only [linearD,he,l1,Flow.D,bell,mul_assoc]
    rfl
  have hs : mass μ U V a y*expect μ U V a y (squareD m) =
      avg μ U V (diag y b a) := by
    rw [mon_weighted h,raw]
    simp only [squareD,he,diag]
    rfl
  change avg μ U V (diag y b a) - 2*(avg μ U V (l1 y b a)/mass μ U V a y)*
    avg μ U V (l1 y b a) = mass μ U V a y *
      (expect μ U V a y (squareD m)-2*(expect μ U V a y (linearD m))^2)
  rw [←hl,←hs,mul_div_cancel_left₀ _ (mass_pos h a y).ne']
  ring

theorem determinant (p q r : ℝ × ℝ) (y : ℝ) :
    detTest p q r = (Matrix.det !![(1:ℝ),y-p.1,p.1*p.2;1,y-q.1,q.1*q.2;1,y-r.1,r.1*r.2])^2 := by
  simp [Matrix.det_fin_three,detTest]
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathGrowth -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def Growth (g : ℝ → ℝ) : Prop := Continuous g ∧
  ∃ B : ℝ, ∃ n : ℕ, 0 ≤ B ∧ ∀ y, |g y| ≤ B*(1+|y|)^n

variable {g k : ℝ → ℝ}

theorem Growth.con (c : ℝ) : Growth (fun _ => c) :=
  ⟨continuous_const,|c|,0,abs_nonneg _,fun y => by simp⟩

theorem Growth.add (hg : Growth g) (hk : Growth k) : Growth (fun y => g y+k y) := by
  obtain ⟨hc,A,m,ha,hg⟩ := hg
  obtain ⟨hd,B,n,hb,hk⟩ := hk
  refine ⟨hc.add hd,A+B,m+n,add_nonneg ha hb,fun y => ?_⟩
  rw [add_mul]
  have hu : 1 ≤ 1+|y| := le_add_of_nonneg_right (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add
    ((hg y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.le_add_right m n)) ha))
    ((hk y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.le_add_left n m)) hb)))

theorem Growth.neg (hg : Growth g) : Growth (fun y => -g y) := by
  obtain ⟨hc,A,m,ha,hg⟩ := hg
  exact ⟨hc.neg,A,m,ha,fun y => by rw [abs_neg]; exact hg y⟩

theorem Growth.sub (hg : Growth g) (hk : Growth k) : Growth (fun y => g y-k y) := by
  simpa only [sub_eq_add_neg] using hg.add hk.neg

theorem Growth.mul (hg : Growth g) (hk : Growth k) : Growth (fun y => g y*k y) := by
  obtain ⟨hc,A,m,ha,hg⟩ := hg
  obtain ⟨hd,B,n,hb,hk⟩ := hk
  refine ⟨hc.mul hd,A*B,m+n,mul_nonneg ha hb,fun y => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hg y) (hk y) (abs_nonneg _) (by positivity)

theorem Growth.sq (hg : Growth g) : Growth (fun y => g y^2) := by
  simpa only [pow_two] using hg.mul hg

theorem Growth.id : Growth (fun y => y) :=
  ⟨continuous_id,1,1,zero_le_one,fun y => by rw [pow_one,one_mul];linarith⟩

theorem noise_growth (h : Data μ U V M) (a : ℝ) (i j : ℕ) : Growth (μm μ U V a i j) := by
  obtain ⟨R,hr,hm,hu⟩ := radius h a
  have h₀ := hu a (Metric.mem_ball_self zero_lt_one)
  have hm' := zero_lt_one.trans_le h.size
  refine ⟨continuous_iff_continuousAt.mpr fun y =>
    (normalized_diff h a i j y).continuousAt,(1+R)^i*M^j,i,by positivity,fun y => ?_⟩
  have he := mass_pos h a y
  rw [μm,mom,expect,abs_div,abs_of_pos he,div_le_iff₀ he]
  refine mass_bound h a y (F:=column a i j y)
    (by unfold column mon bell gauss atTime;fun_prop) ?_
  intro p hp
  rw [column,abs_mul,abs_of_pos (bell_pos _ _ _)]
  refine mul_le_mul_of_nonneg_right ?_ (bell_pos _ _ _).le
  have hz : |y-atTime a p| ≤ (1+R)*(1+|y|) := by
    exact (abs_sub _ _).trans (by linarith only [h₀ p hp,mul_nonneg (zero_le_one.trans hr) (abs_nonneg y)])
  simp only [mon,abs_mul,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz i)
    (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp.2) j)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow];ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathDomination -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem power_growth (n : ℕ) (y : ℝ) :
    (1+|y|)^n ≤ (2:ℝ)^n*(1+|y|^n) := by
  rcases le_total |y| 1 with h|h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+|y| ≤ 2) n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+|y| ≤ 2*|y|) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem gaussian_growth (n : ℕ) :
    Integrable (fun y : ℝ => (1+|y|^n)*Real.exp (-(y^2)/4)) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h₁ : Integrable (fun y : ℝ => y^n*Real.exp (-(1/4)*y^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0:ℝ)<1/4) (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (-1:ℝ)<(n:ℝ))
  refine (h₀.add h₁.abs).congr (.of_forall fun y => ?_)
  simp only [Pi.add_apply,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _),
    show -(y^2)/4 = -(1/4)*y^2 by ring]
  ring

theorem dominated (h : Data μ U V M) (a : ℝ) {g : ℝ → ℝ} (hg : Growth g) :
    Integrable (fun y => mass μ U V a y*g y) := by
  obtain ⟨R,_,_,hu⟩ := radius h a
  obtain ⟨hc,B,n,hb,hw⟩ := hg
  have hd := (observation_cont h a).1
  have hi := (gaussian_growth n).const_mul
    ((μ.real univ * unitFactor * Real.exp (R^2/2))*B*2^n)
  refine hi.mono' (hd.mul hc).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mass_pos h _ _)]
  have hp := upper_mass h (hu a (Metric.mem_ball_self zero_lt_one)) y
  refine (mul_le_mul hp ((hw y).trans (mul_le_mul_of_nonneg_left (power_growth n y) hb))
    (abs_nonneg _) ((mass_pos h _ _).le.trans hp)).trans_eq ?_
  unfold tail;ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathAntiderivative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def primitive (L : (ℝ × ℝ → ℝ) → ℝ) :=
  -mom L 3 2 + 2*mom L 1 0*mom L 2 2 + 3*mom L 1 2 - mom L 1 0*mom L 0 2 -
    2*mom L 0 1*mom L 1 1 - mom L 1 0*mom L 1 1^2

def flux (μ : Measure Ω) (U V : Ω → ℝ) (a y : ℝ) :=
  mass μ U V a y * primitive (expect μ U V a y)

def splitPart (μ : Measure Ω) (U V : Ω → ℝ) (a y : ℝ) :=
  mass μ U V a y * (triple (expect μ U V a y) pairTest / 2 +
    triple (expect μ U V a y) detTest / 6)

theorem flux_deriv (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (flux μ U V a) (secondVar μ U V a y - splitPart μ U V a y) y := by
  have d (i j) := normalized_diff h a i j y
  have dc := (((d 3 2).neg.add (((d 1 0).const_mul 2).mul (d 2 2))).add
    ((d 1 2).const_mul 3)).sub ((d 1 0).mul (d 0 2))
  have db := (dc.sub (((d 0 1).const_mul 2).mul (d 1 1))).sub
    ((d 1 0).mul ((d 1 1).pow 2))
  have hf := (mass_diff h a y).mul db
  rw [direct_formula h,splitPart,pairTest_moment (law h a y),detTest_moment (law h a y)]
  simp only [direct,linearD_moment (law h a y),squareD_moment (law h a y)]
  convert hf using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  simp only [μm,mom_one (law h a y),Nat.reduceSub,Nat.reduceAdd,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathIdentity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem flux_integrable (h : Data μ U V M) (a : ℝ) : Integrable (flux μ U V a) := by
  have g := noise_growth h a
  have hc := (((g 3 2).neg.add (((Growth.con 2).mul (g 1 0)).mul (g 2 2))).add
    ((Growth.con 3).mul (g 1 2))).sub ((g 1 0).mul (g 0 2))
  have hb := (hc.sub (((Growth.con 2).mul (g 0 1)).mul (g 1 1))).sub
    ((g 1 0).mul (g 1 1).sq)
  exact dominated h a hb

theorem pair_integrable (h : Data μ U V M) (a : ℝ) :
    Integrable (fun y => mass μ U V a y * triple (expect μ U V a y) pairTest) := by
  have g := noise_growth h a
  have hu := (((g 2 2).mul (g 2 0)).add ((g 1 2).mul (g 1 0))).sub (g 2 2)
  have hv := ((g 2 1).sq.add (g 1 1).sq).sub (((Growth.con 2).mul (g 2 1)).mul (g 0 1))
  simp_rw [pairTest_moment (law h a _)]
  exact dominated h a ((Growth.con 2).mul ((hu.sub ((g 0 2).mul (g 2 0))).sub hv))

theorem det_integrable (h : Data μ U V M) (a : ℝ) :
    Integrable (fun y => mass μ U V a y * triple (expect μ U V a y) detTest) := by
  have g := noise_growth h a
  have hu := ((g 2 0).sub (g 1 0).sq).mul ((g 2 2).sub (g 1 1).sq)
  have hv := ((g 2 1).sub ((g 1 0).mul (g 1 1))).sq
  simp_rw [detTest_moment (law h a _)]
  exact dominated h a ((Growth.con 6).mul (hu.sub hv))

theorem split_integrable (h : Data μ U V M) (a : ℝ) :
    Integrable (splitPart μ U V a) := by
  refine (((pair_integrable h a).div_const 2).add
    ((det_integrable h a).div_const 6)).congr (.of_forall fun y => ?_)
  simp only [Pi.add_apply,splitPart]
  ring

theorem pair_identity (h : Data μ U V M) (a : ℝ) :
    deriv (deriv (mmse μ U V)) a/2 =
      ∫ y, (triple (expect μ U V a y) pairTest/4+
        triple (expect μ U V a y) detTest/12)*mass μ U V a y := by
  have hi := (under_integral h a).2.2.1
  have hj := split_integrable h a
  have he := integral_eq_zero_of_hasDerivAt_of_integrable
    (f:=flux μ U V a) (f':=fun y => secondVar μ U V a y - splitPart μ U V a y)
    (flux_deriv h a) (hi.sub' hj) (flux_integrable h a)
  rw [integral_sub hi hj,sub_eq_zero] at he
  have hd : deriv (mmse μ U V) = mmseD μ U V :=
    funext fun t => (under_integral h t).2.2.2.1.deriv
  rw [hd,(under_integral h a).2.2.2.2.deriv,mmseDD,he,←integral_div]
  exact integral_congr_ae (.of_forall fun y => by unfold splitPart;ring)

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathPosterior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

theorem expect_nonneg (h : Data μ U V M) (a y : ℝ) {F : ℝ × ℝ → ℝ}
    (hf : ∀ p, 0 ≤ F p) : 0 ≤ expect μ U V a y F :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (hf _) (bell_pos _ _ _).le)
    (mass_pos h _ _).le

theorem det_nonneg (h : Data μ U V M) (a y : ℝ) :
    0 ≤ triple (expect μ U V a y) detTest :=
  expect_nonneg h a y (fun _ => expect_nonneg h a y (fun _ =>
    expect_nonneg h a y (fun _ => sq_nonneg _)))

theorem pair_enough (h : Data μ U V M) (a : ℝ)
    (hp : 0 ≤ ∫ y, mass μ U V a y * triple (expect μ U V a y) pairTest) :
    0 ≤ deriv (deriv (mmse μ U V)) a := by
  have hi := (pair_integrable h a).div_const (4:ℝ)
  have hj := (det_integrable h a).div_const (12:ℝ)
  have hd : 0 ≤ ∫ y, mass μ U V a y * triple (expect μ U V a y) detTest :=
    integral_nonneg fun y => mul_nonneg (mass_pos h a y).le (det_nonneg h a y)
  have he : deriv (deriv (mmse μ U V)) a/2 =
      (∫ y, mass μ U V a y*triple (expect μ U V a y) pairTest)/4 +
      (∫ y, mass μ U V a y*triple (expect μ U V a y) detTest)/12 := by
    rw [pair_identity h,←integral_div,←integral_div,←integral_add hi hj]
    exact integral_congr_ae (.of_forall fun y => by ring)
  linarith

def variance (μ : Measure Ω) (U V : Ω → ℝ) (a y : ℝ) :=
  μm μ U V a 2 0 y - μm μ U V a 1 0 y^2

theorem var_eq (h : Data μ U V M) (a y : ℝ) :
    variance μ U V a y = expect μ U V a y (fun p => (y-p.1-post μ U V a y)^2) := by
  have hi := law h a y
  let b := post μ U V a y
  refine Eq.symm ((evaluate hi _ ((y-b)^2) (-2*(y-b)) 1 0 0 0 0 0 0 0 0
    (by intro p;unfold mon b;ring)).trans ?_)
  rw [variance,noise_eq h]
  change _ = mom _ 2 0 - (y-b)^2
  rw [show mom (expect μ U V a y) 1 0 = y-b from noise_eq h a y]
  ring

theorem observation_derivative (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (post μ U V a) (variance μ U V a y) y := by
  have hd := (hasDerivAt_id' y).fun_sub (normalized_diff h a 1 0 y)
  have he : (fun z => z-μm μ U V a 1 0 z) = post μ U V a := by
    funext z
    rw [noise_eq h,sub_sub_cancel]
  simp only [he] at hd
  convert hd using 1
  simp only [variance,μm,Nat.reduceSub,Nat.reduceAdd,Nat.cast_one,mom_one (law h a y)]
  ring

theorem post_monotone (h : Data μ U V M) (a : ℝ) : Monotone (post μ U V a) := by
  intro x y hxy
  have he := slope_gives_increment hxy
    (fun z _ => observation_derivative h a z) (m:=0)
    (fun z _ => by rw [var_eq h];exact expect_nonneg h _ _ (fun p => sq_nonneg _))
  simpa using he

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathRatio -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def w (μ : Measure Ω) (U V : Ω → ℝ) (a u v y : ℝ) :=
  gauss (y-u)*gauss (y-v)/mass μ U V a y
def r (μ : Measure Ω) (U V : Ω → ℝ) (a u v y : ℝ) :=
  y-post μ U V a y-(y-u)-(y-v)
def prod (u v y : ℝ) := (y-u)*(y-v)
def sumZ (u v y : ℝ) := (y-u)+(y-v)

theorem w_pos (h : Data μ U V M) (a u v y : ℝ) : 0 < w μ U V a u v y :=
  div_pos (mul_pos (mul_pos norm_pos (Real.exp_pos _)) (mul_pos norm_pos (Real.exp_pos _)))
    (mass_pos h a y)

theorem first_weight (h : Data μ U V M) (a u v y : ℝ) :
    HasDerivAt (w μ U V a u v) (w μ U V a u v y*r μ U V a u v y) y := by
  have hd (x : ℝ) : HasDerivAt (fun t => gauss (t-x)) (-(y-x)*gauss (y-x)) y := by
    (have h_ := (gauss_deriv (y-x)).comp y ((hasDerivAt_id' y).sub_const x); simp only [mul_one] at h_ ⊢; exact h_)
  have hp := (mass_pos h a y).ne'
  refine HasDerivAt.congr_deriv (((hd u).fun_mul (hd v)).fun_div (mass_diff h a y) hp) (Eq.symm ?_)
  rw [w,r,noise_eq h]
  field_simp
  ring

theorem log_weight (h : Data μ U V M) (a u v y : ℝ) :
    HasDerivAt (fun t => Real.log (w μ U V a u v t)) (r μ U V a u v y) y := by
  convert (first_weight h a u v y).log (w_pos h a u v y).ne' using 1
  rw [mul_div_cancel_left₀ _ (w_pos h a u v y).ne']

theorem r_diff (h : Data μ U V M) (a u v y : ℝ) :
    HasDerivAt (r μ U V a u v) (-1-variance μ U V a y) y := by
  have hd := hasDerivAt_id' y
  refine HasDerivAt.congr_deriv ((((hd.sub (observation_derivative h a y)).sub (hd.sub_const u)).sub
    (hd.sub_const v))) (Eq.symm ?_)
  ring

theorem second_weight (h : Data μ U V M) (a u v y : ℝ) :
    HasDerivAt (deriv (w μ U V a u v))
      (w μ U V a u v y*(r μ U V a u v y^2-1-variance μ U V a y)) y := by
  rw [show deriv (w μ U V a u v) = fun z => w μ U V a u v z*r μ U V a u v z from
    funext fun z => (first_weight h a u v z).deriv]
  convert (first_weight h a u v y).mul (r_diff h a u v y) using 1
  ring

theorem pair_decouple (h : Data μ U V M) (a u v y : ℝ) :
    expect μ U V a y (fun p => (y-p.1-u)*(y-p.1-v)) =
      variance μ U V a y + ((y-u)-(y-post μ U V a y))*((y-v)-(y-post μ U V a y)) := by
  refine (evaluate (law h a y) _ ((y-u)*(y-v)) (-(y-u)-(y-v)) 1 0 0 0 0 0 0 0 0
    (by intro p;simp only [mon];ring)).trans ?_
  rw [variance,←noise_eq h]
  unfold μm
  ring

theorem product_diff (u v y : ℝ) : HasDerivAt (prod u v) (sumZ u v y) y ∧
    HasDerivAt (sumZ u v) 2 y := by
  have hd := hasDerivAt_id' y
  constructor
  · refine HasDerivAt.congr_deriv (by simpa only [] using! (hd.sub_const u).fun_mul (hd.sub_const v)) (Eq.symm ?_)
    unfold sumZ;ring
  · refine HasDerivAt.congr_deriv ((hd.sub_const u).add (hd.sub_const v)) (Eq.symm ?_)
    norm_num

theorem product_sum (u v y : ℝ) :
    HasDerivAt (fun t => (2+prod u v t)*sumZ u v t) (4+2*prod u v y+sumZ u v y^2) y := by
  convert ((product_diff u v y).1.const_add 2).mul (product_diff u v y).2 using 1
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathReciprocal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

theorem positive_mass (h : Data μ U V M) : 0 < μ.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.mpr h.nonzero).ne' (measure_ne_top _ _)

theorem w_decay (h : Data μ U V M) (a : ℝ) {R : ℝ}
    (hr : ∀ p ∈ squareBox M, |atTime a p| ≤ R) (u v y : ℝ) :
    w μ U V a u v y ≤ (unitFactor / μ.real univ) *
      Real.exp (5*R^2/2+7*(u^2+v^2)/2)*Real.exp (-(y^2)/4) := by
  have hp := positive_mass h
  have hn := norm_pos
  let c := unitFactor * Real.exp (-(5*y^2/8+5*R^2/2))
  have hc : μ.real univ*c ≤ mass μ U V a y := by
    have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
    rw [←smul_eq_mul,←integral_const]
    refine integral_mono_ae (integrable_const _) hi ?_
    filter_upwards [data_ae h] with x hx
    have hz := pow_le_pow_left₀ (abs_nonneg _) (hr _ hx) 2
    rw [sq_abs] at hz
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn.le
    linarith only [hz,sq_nonneg (y+4*atTime a (position U V x))]
  rw [w,div_le_iff₀ (mass_pos h a y)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  have he : -((y-u)^2/2) + -((y-v)^2/2) ≤
      (5*R^2/2+7*(u^2+v^2)/2) + (-(y^2)/4) + -(5*y^2/8+5*R^2/2) := by
    linarith only [sq_nonneg (y-8*u),sq_nonneg (y-8*v)]
  have hx := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (sq_nonneg unitFactor)
  simp only [Real.exp_add] at hx
  unfold c gauss
  simp only [Real.exp_add]
  convert hx using 1
  · ring
  · field_simp

theorem decay_integrable {k g : ℝ → ℝ} {B : ℝ} (hk : Continuous k)
    (hd : ∀ y, |k y| ≤ B*Real.exp (-(y^2)/4)) (hg : Growth g) :
    Integrable (fun y => k y*g y) := by
  obtain ⟨hc,C,n,hc',hw⟩ := hg
  have hi := (gaussian_growth n).const_mul (B*C*2^n)
  refine hi.mono' (hk.mul hc).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (hd y) ((hw y).trans (mul_le_mul_of_nonneg_left
    (power_growth n y) hc')) (abs_nonneg _) ((abs_nonneg _).trans (hd y))).trans_eq ?_
  ring

theorem w_integrable (h : Data μ U V M) (a u v : ℝ) {g : ℝ → ℝ} (hg : Growth g) :
    Integrable (fun y => w μ U V a u v y*g y) := by
  obtain ⟨R,_,_,hu⟩ := radius h a
  refine decay_integrable (k:=w μ U V a u v)
    (B:=unitFactor / μ.real univ * Real.exp (5*R^2/2+7*(u^2+v^2)/2))
    (continuous_iff_continuousAt.mpr fun y =>
      (first_weight h a u v y).continuousAt) ?_ hg
  intro y
  rw [abs_of_pos (w_pos h _ _ _ _)]
  exact w_decay h a (hu a (Metric.mem_ball_self zero_lt_one)) u v y

end Wits.Gaussian.V13.FixedPath
end
end

/- Source module: V13EndPathVanishing_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem var_growth (h : Data μ U V M) (a : ℝ) : Growth (variance μ U V a) :=
  (noise_growth h a 2 0).sub (noise_growth h a 1 0).sq

theorem r_growth (h : Data μ U V M) (a u v : ℝ) : Growth (r μ U V a u v) := by
  have he : r μ U V a u v = fun y => μm μ U V a 1 0 y-(y-u)-(y-v) := by
    funext y
    rw [noise_eq h,r]
  rw [he]
  exact ((noise_growth h a 1 0).sub (Growth.id.sub (Growth.con u))).sub
    (Growth.id.sub (Growth.con v))




end Wits.Gaussian.V13.FixedPath
end
end
