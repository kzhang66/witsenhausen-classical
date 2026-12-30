/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterArc_M






/- Source module: V14OuterLocal13Geometry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

namespace Local13

def constant (i : Fin 13) := (cells i).headD []
def location (i : Fin 14) := curve (cuts i)
def value (i : Fin 13) := curve (constant i)

theorem nominal_width {t : ℝ} (ht : |t| ≤ 0.75) (i : Fin 13) :
    6.58 < location i.succ t - location i.castSucc t := by
  have hc : ∀ (i : Fin 13), lower phaseB 7500 65800 (minus (cuts i.succ) (cuts i.castSucc)) = true := by
    decide +kernel
  refine lt_of_eq_of_lt ?_ (lower13 ht (hc i))
  norm_num

theorem nominal_gap {t : ℝ} (ht : |t| ≤ 0.75) (i : Fin 12) :
    6.53 < value i.succ t - value i.castSucc t := by
  have hc : ∀ i : Fin 12, lower phaseB 7500 65300
      (minus (constant i.succ) (constant i.castSucc)) = true := by decide +kernel
  refine lt_of_eq_of_lt ?_ (lower13 ht (hc i))
  norm_num

theorem outer_cuts {t : ℝ} (ht : |t| ≤ 0.75) :
    (-32.1195 < location 2 t ∧ location 2 t < -31.824) ∧
    (31.824 < location 11 t ∧ location 11 t < 32.1195) := by
  have h0 := lower13 (C:=[]) (D:=(cuts 2)) (m:=318240) ht (by decide +kernel)
  have h1 := lower13 (C:=(cuts 2)) (D:=[]) (m:=-321195) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 11)) (D:=[]) (m:=318240) ht (by decide +kernel)
  have h3 := lower13 (C:=[]) (D:=(cuts 11)) (m:=-321195) ht (by decide +kernel)
  change (-32.1195 < location 2 t ∧ location 2 t < -31.824) ∧
    (31.824 < location 11 t ∧ location 11 t < 32.1195)
  unfold location
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem last_cuts {t : ℝ} (ht : |t| ≤ 0.75) :
    (-40.531 < location 1 t ∧ location 1 t < -40.212) ∧
    (40.212 < location 12 t ∧ location 12 t < 40.531) := by
  have h0 := lower13 (C:=[]) (D:=(cuts 1)) (m:=402120) ht (by decide +kernel)
  have h1 := lower13 (C:=(cuts 1)) (D:=[]) (m:=-405310) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 12)) (D:=[]) (m:=402120) ht (by decide +kernel)
  have h3 := lower13 (C:=[]) (D:=(cuts 12)) (m:=-405310) ht (by decide +kernel)
  change (-40.531 < location 1 t ∧ location 1 t < -40.212) ∧
    (40.212 < location 12 t ∧ location 12 t < 40.531)
  unfold location
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem outer_gaps {t : ℝ} (ht : |t| ≤ 0.75) :
    (8.65 < value 1 t - value 0 t ∧ 8.65 < value 12 t - value 11 t) ∧
    (8.07 < value 2 t - value 1 t ∧ 8.07 < value 11 t - value 10 t) := by
  have h0 := lower13 (C:=(constant 1)) (D:=(constant 0)) (m:=86500) ht (by decide +kernel)
  have h1 := lower13 (C:=(constant 12)) (D:=(constant 11)) (m:=86500) ht (by decide +kernel)
  have h2 := lower13 (C:=(constant 2)) (D:=(constant 1)) (m:=80700) ht (by decide +kernel)
  have h3 := lower13 (C:=(constant 11)) (D:=(constant 10)) (m:=80700) ht (by decide +kernel)
  change (8.65 < value 1 t - value 0 t ∧ 8.65 < value 12 t - value 11 t) ∧
    (8.07 < value 2 t - value 1 t ∧ 8.07 < value 11 t - value 10 t)
  unfold value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem end_values {t : ℝ} (ht : |t| ≤ 0.75) :
    (value 0 t < -44.56 ∧ 44.56 < value 12 t) ∧
    (value 0 t < location 1 t ∧ location 12 t < value 12 t) := by
  have h0 := lower13 (C:=[]) (D:=(constant 0)) (m:=445600) ht (by decide +kernel)
  have h1 := lower13 (C:=(constant 12)) (D:=[]) (m:=445600) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 1)) (D:=(constant 0)) (m:=0) ht (by decide +kernel)
  have h3 := lower13 (C:=(constant 12)) (D:=(cuts 12)) (m:=0) ht (by decide +kernel)
  change (value 0 t < -44.56 ∧ 44.56 < value 12 t) ∧
    (value 0 t < location 1 t ∧ location 12 t < value 12 t)
  unfold location value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

end Local13

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

def aux : ℕ → ℝ → ℝ
  | 0,_ => 0
  | 1,_ => 1
  | k+2,x => 2*x*aux (k+1) x - aux k x

theorem aux_identity (k : ℕ) (x : ℝ) : cheb (k+1) x = x*aux (k+1) x - aux k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb,aux]
  | one => simp [cheb,aux];ring
  | more k h₀ h₁ =>
    have ha (i : ℕ) : aux (i+2) x = 2*x*aux (i+1) x - aux i x := by rw [aux]
    rw [recur (k+1),h₀,h₁,ha (k+1),ha k]
    ring

theorem aux_major {x y : ℝ} (hy : 1 ≤ y) (hx : |x| ≤ y) (k : ℕ) :
    |aux k x| ≤ (k:ℝ)*cheb k y := by
  induction k using Nat.twoStepInduction with
  | zero => simp [aux]
  | one => simpa [aux] using (cheb_progress hy 1).1
  | more k h₀ _ =>
    have hh : aux (k+2) x = aux k x + 2*cheb (k+1) x := by
      rw [aux,aux_identity];ring
    rw [hh]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    have hv := (cheb_progress hy (k+1)).2
    have ht := mul_le_mul_of_nonneg_left ((cheb_progress hy k).2.trans hv) (Nat.cast_nonneg k)
    linarith only [h₀,ht,hv,cheb_majorant hy hx (k+1)]

theorem cheb_derivative (k : ℕ) (x : ℝ) :
    HasDerivAt (cheb k) ((k:ℝ)*aux k x) x := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [cheb] using hasDerivAt_const x (1:ℝ)
  | one => simpa [cheb,aux] using hasDerivAt_id' x
  | more k h₀ h₁ =>
    rw [show cheb (k+2) = fun y => 2*y*cheb (k+1) y-cheb k y from funext (recur k)]
    convert (((hasDerivAt_id' x).const_mul 2).mul h₁).sub h₀ using 1
    rw [aux,aux_identity]
    push_cast
    ring

def slope (k : ℕ) (C : List ℤ) (x : ℝ) : ℝ :=
  match C with
  | [] => 0
  | c::cs => k*aux k x * ordinate c + slope (k+1) cs x

def charge (a : Axis) (k : ℕ) (C : List ℤ) : ℕ :=
  match C with
  | [] => 0
  | c::cs => k*k*a.weight k*c.natAbs + charge a (k+1) cs

theorem evaluate_derivative (k : ℕ) (C : List ℤ) (x : ℝ) :
    HasDerivAt (fun y => evaluate y ordinate k C) (slope k C x) x := by
  induction C generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons c C ih => exact ((cheb_derivative k x).mul_const (ordinate c)).add (ih (k+1))

theorem slope_bound {a : Axis} {k : ℕ} {C : List ℤ} {x : ℝ}
    (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |x| ≤ a.value)
    (hn : C.length+k ≤ a.depth+1) :
    |slope k C x| ≤ (charge a k C:ℝ)/((a.scale*scale:ℕ):ℝ) := by
  induction C generalizing k with
  | nil => simp [slope,charge]
  | cons c C ih =>
    simp only [List.length_cons] at hn
    rw [slope,charge,Nat.cast_add,add_div]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih (by omega))
    have hi := Axis.bound hd ha (x:=a.value) (by rw [abs_of_nonneg (zero_le_one.trans ha)])
      (k:=k) (by omega)
    rw [abs_of_nonneg (zero_le_one.trans (cheb_progress ha k).1)] at hi
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hu := (aux_major ha hx k).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k))
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
      (ordinate_le c) (abs_nonneg _) (by positivity)).trans_eq
    push_cast
    ring

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14InlineTransferZSpeedBasis_M -/
@[expose] public section

/-! ### V14InlineTransferZSpeedBasis -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13
namespace Speed
def spot : Axis := ⟨1001,1000,10⟩
def D := spot.scale*(phaseB.scale*Outer.scale)

theorem phase_norm : phaseB.value = 1 := by norm_num [phaseB,Axis.value]
theorem spot_norm : spot.value = 1.001 := by norm_num [spot,Axis.value]
theorem spot_hi : 1 ≤ spot.value := by norm_num [spot_norm]

theorem ellipse_upper {z : ℝ} (hz : |z| ≤ 1.001) (n : ℕ) :
    |cheb n z| ≤ 1.05^n := by
  have hh := cheb_majorant (y:=(1.05+1.05⁻¹)/2) (by norm_num) (hz.trans (by norm_num)) n
  rw [Outer.ellipse (by norm_num : (0:ℝ) < 1.05)] at hh
  have hc : (1:ℝ) ≤ 1.05^n := one_le_pow₀ (by norm_num)
  linarith only [hh,hc,inv_le_one_of_one_le₀ hc]

theorem aux_upper {z : ℝ} (hz : |z| ≤ 1.001) (n : ℕ) :
    |aux n z| ≤ n*1.05^(n-1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [aux]
  | one => simp [aux]
  | more n h₀ _ =>
    have hh : aux (n+2) z = aux n z + 2*cheb (n+1) z := by
      rw [aux,aux_identity];ring
    rw [hh,show n+2-1 = n+1 by omega]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hi := pow_le_pow_right₀ (a:=(1.05:ℝ)) (by norm_num)
      (by omega : n-1 ≤ n+1)
    push_cast
    linarith only [h₀,ellipse_upper hz (n+1),mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)]

theorem basis_derivative {z : ℝ} (hz : |z| ≤ 1.001) (n : ℕ) :
    |deriv (cheb n) z| ≤ (n:ℝ)^2*1.05^(n-1) := by
  rw [(cheb_derivative n z).deriv,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (aux_upper hz n) (Nat.cast_nonneg _)

theorem difference {f : ℝ → ℝ} {x y L B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hd : ∀ z, DifferentiableAt ℝ f z) (hb : ∀ z, |z| ≤ B → |deriv f z| ≤ L) :
    |f y-f x| ≤ L*|y-x| := by
  have hh (z) (hz : z ∈ Icc (-B) B) : ‖deriv f z‖ ≤ L := by
    rw [Real.norm_eq_abs]
    exact hb _ (abs_le.mpr hz)
  have hi := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hd z)
    hh (convex_Icc _ _) (abs_le.mp hx) (abs_le.mp hy)
  simpa only [Real.norm_eq_abs] using hi

theorem gap_cheb {z w : ℝ} (hz : |z| ≤ spot.value) (hw : |w| ≤ spot.value)
    {k : ℕ} (hk : k ≤ spot.depth) :
    |cheb k z-cheb k w| ≤ ((k:ℝ)*k*(spot.weight k:ℝ)/(spot.scale:ℝ))*|z-w| := by
  refine difference hw hz (fun y => (cheb_derivative k y).differentiableAt) ?_
  intro y hy
  have hi := Axis.bound (a:=spot) (by decide) spot_hi
    (x:=spot.value) (by rw [abs_of_nonneg (zero_le_one.trans spot_hi)]) hk
  rw [abs_of_nonneg (zero_le_one.trans (cheb_progress spot_hi k).1)] at hi
  rw [(cheb_derivative k y).deriv,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((aux_major spot_hi hy k).trans
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k))) (Nat.cast_nonneg _)

theorem gap_curve {t s : ℝ} (ht : |t| ≤ phaseB.value) (hs : |s| ≤ phaseB.value)
    {c : List ℤ} (hc : c.length ≤ phaseB.depth+1) :
    |curve c t-curve c s| ≤ ((charge phaseB 0 c:ℝ)/((phaseB.scale*Outer.scale:ℕ):ℝ))*|t-s| := by
  refine difference hs ht (fun y => (evaluate_derivative 0 c y).differentiableAt) ?_
  intro y hy
  rw [show deriv (curve c) y = slope 0 c y from (evaluate_derivative 0 c y).deriv]
  exact slope_bound (by decide) phase_norm.ge hy hc

theorem value_curve {t : ℝ} (ht : |t| ≤ phaseB.value)
    {c : List ℤ} (hc : c.length ≤ phaseB.depth+1) :
    |curve c t| ≤ (summed phaseB Int.natAbs 0 c:ℝ)/((phaseB.scale*Outer.scale:ℕ):ℝ) := by
  refine evaluate_bound (by decide) phase_norm.ge ht (fun v _ => ?_) hc
  exact ordinate_le v
end Speed
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZBasis -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer
namespace Rebase

def val (x : ℝ) (k : ℕ) := evaluate x (fun z : ℤ => (z:ℝ)) k
def mix (a b : ℤ) : List ℤ → List ℤ → List ℤ
  | [],ys => ys.map (fun v => b*v)
  | xs,[] => xs.map (fun v => a*v)
  | x::xs,y::ys => (a*x+b*y)::mix a b xs ys

def twice (cs : List ℤ) :=
  mix 1 1 (0::cs) (mix 1 1 cs.tail [0,cs.headD 0])

variable (x : ℝ) (k : ℕ) (a b : ℤ) (cs ds : List ℤ)

theorem nil : val x k [] = 0 := rfl
theorem cons (c : ℤ) :
    val x k (c::cs) = cheb k x*(c:ℝ)+val x (k+1) cs := rfl

theorem scalar : val x k (cs.map fun t => a*t) = (a:ℝ)*val x k cs := by
  induction cs generalizing k with
  | nil => simp [nil]
  | cons c cs ih => rw [List.map_cons,cons,cons,ih,Int.cast_mul];ring

theorem combine : val x k (mix a b cs ds) = (a:ℝ)*val x k cs + (b:ℝ)*val x k ds := by
  induction cs generalizing k ds with
  | nil => simp [mix,nil,scalar]
  | cons c cs ih =>
    cases ds with
    | nil => rw [mix,scalar,nil,mul_zero,add_zero];simp
    | cons d ds => rw [mix,cons,cons x k cs c,cons x k ds d,ih];push_cast;ring

theorem shift :
    val x (k+2) cs + val x k cs = 2*x*val x (k+1) cs := by
  induction cs generalizing k with
  | nil => simp [nil]
  | cons c cs ih =>
    rw [cons,cons,cons,recur]
    have hh := ih (k+1)
    linarith only [hh]

theorem double : val x 0 (twice cs) = 2*x*val x 0 cs := by
  cases cs with
  | nil => simp [twice,mix,cons,nil]
  | cons c cs =>
    simp only [twice,combine,List.tail_cons,List.headD_cons,cons,nil,Int.cast_one,Int.cast_zero]
    rw [show cheb 0 x = 1 from rfl,show cheb 1 x = x from rfl]
    linarith only [shift x 0 cs]

def transform (a b : ℤ) (cs : List ℤ) := mix (2*a) b cs (twice cs)

theorem transform_eq : val x 0 (transform a b cs) = 2*((a:ℝ)+(b:ℝ)*x)*val x 0 cs := by
  rw [transform,combine,double]
  push_cast
  ring

def mass : List ℤ → ℕ
  | [] => 0
  | c::cs => c.natAbs + mass cs

theorem abs_le_mass {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) (cs : List ℤ) :
    |val x k cs| ≤ (mass cs:ℝ) := by
  induction cs generalizing k with
  | nil => simp [nil,mass]
  | cons c cs ih =>
    rw [cons,mass,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (cheb_bounded k hx)) (ih _)

end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end
end

/- Source module: V14InlineTransferZSpeedSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13
namespace Speed

def W : ℕ → Outer.Polynomial → ℕ
  | _,[] => 0
  | k,c::cs => k*k*spot.weight k*summed phaseB Int.natAbs 0 c + W (k+1) cs

def U (k : ℕ) := summed spot (charge phaseB 0) k
variable {k : ℕ} {B : Outer.Polynomial} {t s z w : ℝ}

theorem joint (ht : |t| ≤ phaseB.value) (hs : |s| ≤ phaseB.value)
    (hz : |z| ≤ spot.value) (hw : |w| ≤ spot.value)
    (hc : ∀ c ∈ B, c.length ≤ phaseB.depth+1) (hn : B.length+k ≤ spot.depth+1) :
    |evaluate z (fun c => curve c t) k B - evaluate w (fun c => curve c s) k B| ≤
      (U k B:ℝ)/D*|t-s| + (W k B:ℝ)/D*|z-w| := by
  induction B generalizing k with
  | nil => simp [evaluate,U,summed,W]
  | cons c B ih =>
    simp only [List.length_cons] at hn
    have h₀ := hc c List.mem_cons_self
    have h₁ := ih (k:=k+1) (fun b hb => hc b (List.mem_cons_of_mem _ hb)) (by omega)
    have h₂ := mul_le_mul (Axis.bound (a:=spot) (by decide) spot_hi hz (k:=k) (by omega))
      (gap_curve ht hs h₀) (abs_nonneg _) (by positivity)
    have h₃ := mul_le_mul (gap_cheb hz hw (k:=k) (by omega)) (value_curve hs h₀)
      (abs_nonneg _) (by positivity)
    rw [evaluate,evaluate,add_sub_add_comm,show cheb k z*curve c t-cheb k w*curve c s =
      cheb k z*(curve c t-curve c s)+(cheb k z-cheb k w)*curve c s by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h₁).trans ?_)
    rw [abs_mul,abs_mul]
    refine (add_le_add (add_le_add h₂ h₃) le_rfl).trans_eq ?_
    simp only [U,summed,W,D]
    push_cast
    ring

def isEnd (i : Fin 13) : Bool := i = 0 || i = 12
def speed (i : Fin 13) : ℕ := if isEnd i then 304 else 408

theorem all_cells : ∀ i, (cells i).length ≤ spot.depth+1 ∧
    (cells i).all (fun c => c.length ≤ phaseB.depth+1) = true ∧
    250000*U 0 (cells i)+speed i*W 0 (cells i) < 1420*D := by decide +kernel

theorem trial_difference (i : Fin 13) (ht : |t| ≤ phaseB.value) (hs : |s| ≤ phaseB.value)
    (hz : |z| ≤ spot.value) (hw : |w| ≤ spot.value)
    {e : ℝ} (he : 0 ≤ e) (h₁ : |t-s| ≤ 250*e)
    (h₂ : |z-w| ≤ (speed i:ℝ)/1000*e) :
    |Outer.trial (cells i) t z-Outer.trial (cells i) s w| ≤ 1.42*e := by
  obtain ⟨hn,hc,hh⟩ := all_cells i
  simp only [List.all_eq_true,decide_eq_true_eq] at hc
  have hd : (0:ℝ) < D := by norm_num [D,phaseB,spot,Axis.scale,Outer.scale]
  have hl : (U 0 (cells i):ℝ)/D*250 + (W 0 (cells i):ℝ)/D*((speed i:ℝ)/1000) ≤ 1.42 := by
    have hu := (Nat.cast_lt (α:=ℝ)).mpr hh
    push_cast at hu
    refine le_trans (b:=(250000*(U 0 (cells i):ℝ)+(speed i:ℝ)*W 0 (cells i))/(D*1000:ℝ))
      (le_of_eq (by ring)) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  apply (joint ht hs hz hw hc (k:=0) hn).trans
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
  rw [←mul_assoc,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right hl he
end Speed
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14InlineTransferZZCompose -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer
namespace Rebase

structure Map where
  a : ℤ
  b : ℤ
  d : ℤ

def point (m : Map) (x : ℝ) := ((m.a:ℝ)+(m.b:ℝ)*x)/(m.d:ℝ)
def walk (m : Map) : List ℤ → List ℤ × List ℤ
  | [] => ([],[])
  | c::cs =>
    let r := walk m cs
    (mix 1 1 [c*m.d^(cs.length+1)]
      (mix 1 (-m.d) (transform m.a m.b r.1) r.2), r.1.map (fun v => m.d*v))
def full (m : Map) (cs : List ℤ) :=
  let r := walk m cs
  mix (2*m.d) (-1) r.1 (transform m.a m.b r.2)
def units (m : Map) (cs : List ℤ) := 2*m.d^(cs.length+1)
def prev : ℕ → ℝ → ℝ
  | 0,x => x
  | k+1,x => cheb k x

theorem next (k : ℕ) (x : ℝ) : cheb (k+1) x = 2*x*cheb k x-prev k x := by
  cases k with
  | zero => change x = 2*x*1-x;ring
  | succ k => rw [recur,prev]

variable (m : Map) (x : ℝ) (cs : List ℤ)

theorem walk_eq (hd : 0 < m.d) (k : ℕ) :
    cheb k (point m x)*val x 0 (walk m cs).1 - prev k (point m x)*val x 0 (walk m cs).2 =
      (m.d:ℝ)^cs.length*val (point m x) k cs := by
  have he : (m.a:ℝ)+(m.b:ℝ)*x = (m.d:ℝ)*point m x := by
    unfold point
    field_simp [show (m.d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
  induction cs generalizing k with
  | nil => simp [walk,nil]
  | cons c cs ih =>
    have h := ih (k+1)
    rw [next,prev] at h
    rw [walk]
    dsimp only
    rw [combine,combine,transform_eq,scalar,cons,cons,nil,List.length_cons]
    push_cast
    rw [he,pow_succ,show cheb 0 x = 1 from rfl]
    linear_combination (m.d:ℝ)*h

theorem full_eq (hd : 0 < m.d) :
    val x 0 (full m cs) = (units m cs:ℝ)*val (point m x) 0 cs := by
  have he : (m.a:ℝ)+(m.b:ℝ)*x = (m.d:ℝ)*point m x := by
    unfold point
    field_simp [show (m.d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
  have h := walk_eq m x cs hd 0
  rw [prev,show cheb 0 (point m x) = 1 from rfl] at h
  rw [full,combine,transform_eq,units]
  push_cast
  rw [he,pow_succ]
  linear_combination 2*(m.d:ℝ)*h

theorem units_pos (hd : 0 < m.d) : 0 < (units m cs:ℝ) := by
  unfold units
  positivity

def residual (n : Map) (ds : List ℤ) (m : Map) (cs : List ℤ) :=
  mix (units m cs) (-units n ds) (full n ds) (full m cs)
theorem max_error {n : Map} {ds : List ℤ} {x : ℝ} (hn : 0 < n.d) (hm : 0 < m.d)
    (hx : |x| ≤ 1) :
    |val (point n x) 0 ds - val (point m x) 0 cs| *
      ((units n ds:ℝ) * (units m cs:ℝ)) ≤ (mass (residual n ds m cs):ℝ) := by
  have hp := mul_pos (units_pos n ds hn) (units_pos m cs hm)
  have hh := abs_le_mass hx 0 (residual n ds m cs)
  rw [residual,combine,full_eq n x ds hn,full_eq m x cs hm,Int.cast_neg] at hh
  rw [← abs_of_pos hp,← abs_mul]
  apply le_trans _ hh
  exact le_of_eq (congrArg abs (by ring))

end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/- Source module: V14OuterDrift_M -/
@[expose] public section

/-! ### V14OuterDrift -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

theorem unit_drift {f : ℝ → ℝ} {a b lo hi r : ℝ} (ha : a ∈ Icc lo hi)
    (hb : b ∈ Icc lo hi) (hf : Differentiable ℝ f)
    (hd : ∀ x ∈ Icc lo hi, |deriv f x| < r) :
    |f b - f a| ≤ r*|b-a| := by
  have forall_le {u v : ℝ} (hu : lo ≤ u) (hv : v ≤ hi) (he : u < v) :
      |f v - f u| ≤ r*|v-u| := by
    obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f (deriv f) he
      hf.continuous.continuousOn (fun x _ => (hf x).hasDerivAt)
    rw [←(eq_div_iff (sub_pos.mpr he).ne').mp h,abs_mul]
    exact mul_le_mul_of_nonneg_right (hd z ⟨hu.trans hz.1.le,hz.2.le.trans hv⟩).le (abs_nonneg _)
  rcases lt_trichotomy a b with h|h|h
  · exact forall_le ha.1 hb.2 h
  · subst a;simp
  · rw [abs_sub_comm,abs_sub_comm b]
    exact forall_le hb.1 ha.2 h

theorem curve_diff (C : List ℤ) {θ : ℝ → ℝ} {d : ℝ} (hθ : ∀ x, HasDerivAt θ d x) :
    Differentiable ℝ (fun y => curve C (θ y)) :=
  fun y => ((evaluate_derivative 0 C (θ y)).comp y (hθ y)).differentiableAt

theorem drift {f g h : ℝ → ℝ} {a b lo hi : ℝ} (ha : a ∈ Icc lo hi)
    (hb : b ∈ Icc lo hi) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (hc : ∀ x ∈ Icc lo hi, |deriv f x| < 1.34)
    (hu : ∀ x ∈ Icc lo hi, |deriv g x-1| < 0.39) (hv : ∀ x ∈ Icc lo hi, |deriv h x-1| < 0.39) :
    |f b-f a| ≤ 1.34*|b-a| ∧ |g b-g a| ≤ 1.39*|b-a| ∧
    |(h b-g b)-(h a-g a)| ≤ 0.78*|b-a| := by
  refine ⟨unit_drift ha hb hf hc,
    unit_drift ha hb hg ?_,unit_drift ha hb (hh.sub hg) ?_⟩
  · intro x hx
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp (hu x hx)).1,(abs_lt.mp (hu x hx)).2]
  · intro x hx
    rw [deriv_sub (hh x) (hg x),abs_lt]
    constructor <;> linarith [(abs_lt.mp (hu x hx)).1,(abs_lt.mp (hu x hx)).2,
      (abs_lt.mp (hv x hx)).1,(abs_lt.mp (hv x hx)).2]

theorem allowance12 {d x y z : ℝ} (hd : d ≤ 3.356/1024)
    (h : x ≤ 1.34*d ∧ y ≤ 1.39*d ∧ z ≤ 0.78*d) :
    x < 0.0045 ∧ y < 0.0046 ∧ z < 0.0027 := by
  obtain ⟨hx,hy,hz⟩ := h
  exact ⟨by linarith,by linarith,by linarith⟩

theorem allowance13 {d x y z : ℝ} (hd : d ≤ 0.12/1024)
    (h : x ≤ 1.34*d ∧ y ≤ 1.39*d ∧ z ≤ 0.78*d) :
    x < 0.0002 ∧ y < 0.0002 ∧ z < 0.0002 := by
  obtain ⟨hx,hy,hz⟩ := h
  exact ⟨by linarith,by linarith,by linarith⟩

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterSpeed -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

def acceptable (a : Axis) (N D : ℕ) (b : ℤ) (r : ℕ) (C : List ℤ) : Bool :=
  C.tail.tail.length + 2 ≤ a.depth+1 &&
    100*((c1 C*(N:ℤ)-b*D*scale).natAbs*a.scale+N*charge a 2 C.tail.tail) <
      r*D*a.scale*scale

theorem slope_split (C : List ℤ) (t : ℝ) :
    slope 0 C t = ordinate (c1 C) + slope 2 C.tail.tail t := by
  cases C with
  | nil => simp [c1,slope,ordinate]
  | cons c C => cases C <;> simp [c1,ordinate,slope,aux]

theorem speed_limit {a : Axis} {N D r : ℕ} {b : ℤ} {C : List ℤ} {t : ℝ}
    (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value) (hD : 0 < D)
    (hc : acceptable a N D b r C = true) :
    |deriv (curve C) t * (N/(D:ℝ)) - b| < (r:ℝ)/100 := by
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hn,hi⟩ := hc
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hp : 0 < (a.scale:ℝ) := by unfold Axis.scale;positivity
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hb := slope_bound hd ha ht hn
  have he : deriv (curve C) t = slope 0 C t := (evaluate_derivative 0 C t).deriv
  rw [he,slope_split,add_mul,add_sub_right_comm]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (N/(D:ℝ)) from by positivity)]
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity)))
  have ht' := (Nat.cast_lt (α:=ℝ)).mpr hi
  rw [ordinate,show (c1 C:ℝ)/(scale:ℝ)*(N/(D:ℝ)) - b =
      ((c1 C:ℝ)*N-b*D*(scale:ℝ))/((D:ℝ)*scale) by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
    abs_div,abs_of_pos (mul_pos hD' hs),Nat.cast_mul]
  push_cast at ht'
  rw [Nat.cast_natAbs,Int.cast_abs] at ht'
  push_cast at ht'
  apply (mul_lt_mul_iff_of_pos_right (show (0:ℝ)<100*D*a.scale*scale by positivity)).mp
  convert ht' using 1 <;> field_simp [hs.ne',hp.ne',hD'.ne'] <;> ring

theorem physical_speed {θ : ℝ → ℝ} {t d b ε : ℝ} {C : List ℤ} (hd : HasDerivAt θ d t)
    (he : |deriv (curve C) (θ t) * d - b| < ε) :
    |deriv (fun x => curve C (θ x)) t - b| < ε := by
  have hf : DifferentiableAt ℝ (curve C) (θ t) := (evaluate_derivative 0 C (θ t)).differentiableAt
  exact ((hf.hasDerivAt.comp t hd).deriv.symm ▸ he :
    |deriv (curve C ∘ θ) t - b| < ε)

end Wits.Gaussian.V14.Outer
end
end
end

/- Source module: V14OuterLocal13Rates -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

namespace Local13

def argument (θ : ℝ) := (θ-3.29462462351828166)/0.004

theorem rate (θ : ℝ) : HasDerivAt argument ((250:ℕ)/((1:ℕ):ℝ)) θ := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_id' θ).sub_const 3.29462462351828166).div_const 0.004) (Eq.symm ?_)
  norm_num

theorem cut_speed {θ : ℝ} (h : |θ-3.29462462351828166| ≤ 0.003) (i : Fin 14) :
    |deriv (fun y => location i (argument y)) θ| < 1.34 := by
  have hc : ∀ i, acceptable phaseB 250 1 0 134 (cuts i) = true := by decide +kernel
  have ht : |argument θ| ≤ phaseB.value := by
    rw [argument,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),
      div_le_iff₀ (by norm_num : (0:ℝ) < 0.004)]
    exact h.trans (by norm_num [phaseB,Axis.value])
  have hh := speed_limit (by decide) (by norm_num [phaseB,Axis.value]) ht (by decide) (hc i)
  have he := physical_speed (rate θ) hh
  norm_num at he ⊢
  exact he

theorem value_speed {θ : ℝ} (h : |θ-3.29462462351828166| ≤ 0.003) (i : Fin 13) :
    |deriv (fun y => value i (argument y)) θ - 1| < 0.39 := by
  have hc : ∀ i, acceptable phaseB 250 1 1 39 (constant i) = true := by decide +kernel
  have ht : |argument θ| ≤ phaseB.value := by
    rw [argument,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),
      div_le_iff₀ (by norm_num : (0:ℝ) < 0.004)]
    exact h.trans (by norm_num [phaseB,Axis.value])
  have hh := speed_limit (by decide) (by norm_num [phaseB,Axis.value]) ht (by decide) (hc i)
  have he := physical_speed (rate θ) hh
  norm_num at he ⊢
  exact he

end Local13

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterStart -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Local13

def collapse (alt : Bool) : Polynomial → List ℤ
  | [] => []
  | c::C => minus c (if alt then collapse alt C else minus [] (collapse alt C))

def anchor (alt : Bool) := if alt then (-1:ℝ) else 1

theorem at_anchor (alt : Bool) (t : ℝ) (C : Polynomial) (k : ℕ) :
    evaluate (anchor alt) (evaluate t ordinate 0) k C =
      (anchor alt)^k * curve (collapse alt C) t := by
  have hc (i : ℕ) : cheb i (anchor alt) = anchor alt ^ i := by
    cases alt
    · simp [anchor,cheb_one]
    simp [anchor,cheb_mirror,cheb_one]
  have hz : curve [] t = 0 := rfl
  induction C generalizing k with
  | nil => simp [evaluate,collapse,hz]
  | cons c C ih =>
    rw [evaluate,collapse,curve_minus,hc,ih,pow_succ]
    change _ * curve c t + _ = _
    cases alt <;> simp only [Bool.false_eq_true,if_false,if_true,curve_minus,hz,anchor] <;> ring

theorem anchor_value (alt : Bool) (t : ℝ) (C : Polynomial) :
    trial C t (anchor alt) = curve (collapse alt C) t := by
  rw [trial,at_anchor,pow_zero,one_mul]

def terminal (alt : Bool) : Polynomial := cells (if alt then 12 else 0)
def start (alt : Bool) (θ : ℝ) := trial (terminal alt) (argument θ) (anchor alt)
def phase : ℝ := 3.29462462351828166

theorem start_speed (alt : Bool) {θ : ℝ} (h : |θ-phase| ≤ 0.003) :
    |deriv (start alt) θ| < 1.39 := by
  have hc : acceptable phaseB 250 1 1 39 (collapse alt (terminal alt)) = true := by
    cases alt <;> decide +kernel
  have ht : |argument θ| ≤ phaseB.value := by
    change |θ-3.29462462351828166| ≤ 0.003 at h
    rw [argument,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),
      div_le_iff₀ (by norm_num : (0:ℝ) < 0.004)]
    exact h.trans (by norm_num [phaseB,Axis.value])
  have hh := speed_limit (by decide) (by norm_num [phaseB,Axis.value]) ht (by decide) hc
  have he := physical_speed (rate θ) hh
  rw [show start alt = fun x => curve (collapse alt (terminal alt)) (argument x) from
    funext fun _ => anchor_value _ _ _]
  norm_num at he
  rw [abs_lt]
  constructor <;> linarith only [(abs_lt.mp he).1,(abs_lt.mp he).2]

theorem start_shift (alt : Bool) {θ : ℝ} (h : |θ-phase| ≤ 0.003) :
    |start alt θ-start alt phase| ≤ 1.39*|θ-phase| := by
  have hp : phase ∈ Icc (phase-0.003) (phase+0.003) := ⟨by linarith,by linarith⟩
  have hθ : θ ∈ Icc (phase-0.003) (phase+0.003) :=
    ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
  refine unit_drift hp hθ ?_ (fun x hx => start_speed alt (abs_le.mpr
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩))
  rw [show start alt = fun x => curve (collapse alt (terminal alt)) (argument x) from
    funext fun _ => anchor_value _ _ _]
  exact curve_diff _ rate

theorem start_values : -start false phase ∈ Icc (44.5916:ℝ) 44.5918 ∧
    start true phase ∈ Icc (44.5916:ℝ) 44.5918 := by
  let L := collapse false (terminal false)
  let R := collapse true (terminal true)
  have check : lower phaseB 0 445916 (minus [] L) = true ∧
      lower phaseB 0 (-445918) L = true ∧ lower phaseB 0 445916 R = true ∧
      lower phaseB 0 (-445918) (minus [] R) = true := by
    unfold L R
    decide +kernel
  have bound {C : List ℤ} {m : ℤ} (h : lower phaseB 0 m C = true) :
      (m:ℝ)/10000 < curve C 0 :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value]) (by norm_num [phaseB,Axis.value])
      (by norm_num) h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := check
  have h₅ := bound h₁
  have h₆ := bound h₂
  have h₇ := bound h₃
  have h₈ := bound h₄
  rw [curve_minus,show curve [] 0 = 0 from rfl] at h₅ h₈
  simp only [start,anchor_value,show argument phase = 0 by norm_num [argument,phase]]
  change -curve L 0 ∈ _ ∧ curve R 0 ∈ _
  norm_num at h₅ h₆ h₇ h₈
  constructor <;> constructor <;> linarith only [h₅,h₆,h₇,h₈]
end Debit

end Wits.Gaussian.V14.Outer
end
end
