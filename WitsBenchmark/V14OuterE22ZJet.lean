/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterArc_M



/- Source module: V14OuterArcGeometry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

namespace Arc

def constant (i : Fin 12) := (cells i).headD []
def location (i : Fin 13) := curve (cuts i)
def value (i : Fin 12) := curve (constant i)

theorem nominal_width {t : ℝ} (ht : |t| ≤ phaseA.value) (i : Fin 10) :
    6.09 < location ⟨i.val+2,by omega⟩ t - location ⟨i.val+1,by omega⟩ t := by
  have hc : ∀ (i : Fin 10), lower phaseA 10454 60900 (minus (cuts ⟨i.val+2,by omega⟩) (cuts ⟨i.val+1,by omega⟩)) = true := by
    decide +kernel
  refine lt_of_eq_of_lt ?_ (lower12 ht (hc i))
  norm_num

theorem nominal_gap {t : ℝ} (ht : |t| ≤ phaseA.value) (i : Fin 11) :
    6.53 < value i.succ t - value i.castSucc t := by
  have hc : ∀ i : Fin 11, lower phaseA 10454 65300
      (minus (constant i.succ) (constant i.castSucc)) = true := by decide +kernel
  refine lt_of_eq_of_lt ?_ (lower12 ht (hc i))
  norm_num

theorem outer_cuts {t : ℝ} (ht : |t| ≤ phaseA.value) :
    (-34.07 < location 2 t ∧ location 2 t < -23.93) ∧
    (23.93 < location 10 t ∧ location 10 t < 34.07) := by
  have h0 := lower12 (C:=[]) (D:=(cuts 2)) (m:=239300) ht (by decide +kernel)
  have h1 := lower12 (C:=(cuts 2)) (D:=[]) (m:=-340700) ht (by decide +kernel)
  have h2 := lower12 (C:=(cuts 10)) (D:=[]) (m:=239300) ht (by decide +kernel)
  have h3 := lower12 (C:=[]) (D:=(cuts 10)) (m:=-340700) ht (by decide +kernel)
  change (-34.07 < location 2 t ∧ location 2 t < -23.93) ∧
    (23.93 < location 10 t ∧ location 10 t < 34.07)
  unfold location
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem offsets {t : ℝ} (ht : |t| ≤ phaseA.value) :
    (3.738 < location 2 t - value 1 t ∧ location 2 t - value 1 t < 4.046) ∧
    (3.738 < value 10 t - location 10 t ∧ value 10 t - location 10 t < 4.046) := by
  have h0 := lower12 (C:=(cuts 2)) (D:=(constant 1)) (m:=37380) ht (by decide +kernel)
  have h1 := lower12 (C:=(constant 1)) (D:=(cuts 2)) (m:=-40460) ht (by decide +kernel)
  have h2 := lower12 (C:=(constant 10)) (D:=(cuts 10)) (m:=37380) ht (by decide +kernel)
  have h3 := lower12 (C:=(cuts 10)) (D:=(constant 10)) (m:=-40460) ht (by decide +kernel)
  change (3.738 < location 2 t - value 1 t ∧ location 2 t - value 1 t < 4.046) ∧
    (3.738 < value 10 t - location 10 t ∧ value 10 t - location 10 t < 4.046)
  unfold location value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem end_values {t : ℝ} (ht : |t| ≤ phaseA.value) :
    (10.39 < location 2 t - value 0 t ∧ 10.39 < value 11 t - location 10 t) ∧
    (8 < value 1 t - value 0 t ∧ 8 < value 11 t - value 10 t) := by
  have h0 := lower12 (C:=(cuts 2)) (D:=(constant 0)) (m:=103900) ht (by decide +kernel)
  have h1 := lower12 (C:=(constant 11)) (D:=(cuts 10)) (m:=103900) ht (by decide +kernel)
  have h2 := lower12 (C:=(constant 11)) (D:=(constant 10)) (m:=80000) ht (by decide +kernel)
  have h3 := lower12 (C:=(constant 1)) (D:=(constant 0)) (m:=80000) ht (by decide +kernel)
  change (10.39 < location 2 t - value 0 t ∧ 10.39 < value 11 t - location 10 t) ∧
    (8 < value 1 t - value 0 t ∧ 8 < value 11 t - value 10 t)
  unfold location value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem abs_offsets {t : ℝ} (ht : |t| ≤ phaseA.value) :
    (3.738 < |value 1 t| - |location 2 t| ∧ |value 1 t| - |location 2 t| < 4.046) ∧
    (3.738 < |value 10 t| - |location 10 t| ∧ |value 10 t| - |location 10 t| < 4.046) := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := outer_cuts ht
  obtain ⟨⟨k₁,k₂⟩,⟨k₃,k₄⟩⟩ := offsets ht
  rw [abs_of_neg (by linarith : value 1 t < 0),abs_of_neg (by linarith : location 2 t < 0),
    abs_of_pos (by linarith : 0 < value 10 t),abs_of_pos (by linarith : 0 < location 10 t)]
  constructor <;> constructor <;> linarith

end Arc

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterE22ZJet -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.Align
variable {k : ℕ} {x : ℝ} {a : ℤ} {C : List ℤ}

structure Jet where
  val : ℤ
  slope : ℤ
  err : ℕ

def Jet.line (j : Jet) (d : ℝ) := (j.val:ℝ)+d*(j.slope:ℝ)
def Jet.step (a : ℤ) (j k : Jet) : Jet :=
  ⟨2*a*k.val-j.val,2*k.val+2*a*k.slope-j.slope,2*k.slope.natAbs+3*k.err+j.err⟩
def Jet.close (j : Jet) (a : ℤ) (x y : ℝ) :=
  |y-j.line (x-a)| ≤ (j.err:ℝ)*(x-a)^2

theorem Jet.next {j k : Jet} {y z : ℝ}
    (hx : |2*x| ≤ 3) (hy : j.close a x y) (hz : k.close a x z) :
    (step a j k).close a x (2*x*z-y) := by
  have he : 2*x*z-y - (step a j k).line (x-a) =
      2*(k.slope:ℝ)*(x-a)^2+2*x*(z-k.line (x-a))-(y-j.line (x-a)) := by
    unfold line step
    simp only
    push_cast
    ring
  unfold close
  rw [he]
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add (abs_add_le _ _) hy)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (x-a)),abs_mul (2*x)]
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul hx hz (abs_nonneg _)
    (by norm_num))) le_rfl) ?_
  simp only [step,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

def base (a : ℤ) : ℕ → Jet × Jet
  | 0 => (⟨1,0,0⟩,⟨a,1,0⟩)
  | k+1 =>
    let j := base a k
    (j.2,Jet.step a j.1 j.2)

theorem base_close (a : ℤ) (hx : |2*x| ≤ 3) (k : ℕ) :
    (base a k).1.close a x (cheb k x) ∧ (base a k).2.close a x (cheb (k+1) x) := by
  induction k with
  | zero => simp [base,Jet.close,Jet.line,cheb]
  | succ k ih =>
    rw [base,recur]
    exact ⟨ih.2,Jet.next hx ih.1 ih.2⟩

def assemble (c : ℤ) (j v : Jet) : Jet :=
  ⟨c*j.val+v.val,c*j.slope+v.slope,c.natAbs*j.err+v.err⟩
def summary (a : ℤ) (k : ℕ) : List ℤ → Jet
  | [] => ⟨0,0,0⟩
  | c::C => assemble c (base a k).1 (summary a (k+1) C)

theorem assemble_close {j v : Jet} {y z : ℝ}
    (hy : j.close a x y) (hz : v.close a x z) (c : ℤ) :
    (assemble c j v).close a x (c*y+z) := by
  unfold Jet.close
  have he : c*y+z-(assemble c j v).line (x-a) =
      c*(y-j.line (x-a))+(z-v.line (x-a)) := by
    simp only [Jet.line,assemble]
    push_cast
    ring
  rw [he]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) hz) ?_
  simp only [assemble,Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  exact le_of_eq (by ring)

theorem summary_close (a : ℤ) (hx : |2*x| ≤ 3) (k : ℕ) (C : List ℤ) :
    (summary a k C).close a x ((scale:ℝ)*evaluate x ordinate k C) := by
  induction C generalizing k with
  | nil => simp [Jet.close,Jet.line,summary,evaluate]
  | cons c C ih =>
    have hs : 0 < (scale:ℝ) := by norm_num [scale]
    rw [summary,evaluate,mul_add,show (scale:ℝ)*(cheb k x*ordinate c) = (c:ℝ)*cheb k x by
      unfold ordinate;field_simp]
    exact assemble_close (base_close a hx k).1 (ih _) c

theorem sum_abs (hx : |2*x| ≤ 3) (ha : |x-a| ≤ (k:ℝ)/1000)
    (he : k^2*(summary a 0 C).err ≤ 7*scale) :
    |(scale:ℝ)*curve C x-(summary a 0 C).line (x-a)| ≤ 7e-6*scale := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at hh
  apply le_trans (summary_close a hx 0 C)
  have hi := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hi
  exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans (by linarith only [hh])
end Debit.Fill.Align

end Wits.Gaussian.V14.Outer
end
end
