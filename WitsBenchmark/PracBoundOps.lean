/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Wits.BoxPrice
public import Wits.CentralCurvature
public import Wits.RemoteReflect
public import Wits.ResolutionMoment
public import Wits.ResolutionScale
public import Wits.StateModulus
public import Wits.TraceRisk
import WitsBenchmark.V14Names
public import WitsBenchmark.CP85TallyTrialBins_M


public import WitsBenchmark.PracAvg


public import WitsBenchmark.PracBoundCalc




/- Source module: PracBoundArith -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

def pe (x : ℝ) : P → ℝ
  | [] => 0
  | a::p => a+x*pe x p
def be (x z : ℝ) : B → ℝ
  | [] => 0
  | p::f => pe x p+z*be x z f
def ev (x z : ℝ) (F : Q) := be x z F.num / den F

theorem pe_plus (p q : P) : pe x (plus p q) = pe x p + pe x q := by
  induction p generalizing q with
  | nil => simp [plus,pe]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,pe]
    | cons b q =>
      rw [plus,pe,pe,pe,ih]
      push_cast
      ring

theorem pe_scale (i : ℤ) (p : P) : pe x (scale i p) = i*pe x p := by
  induction p with
  | nil => simp [scale,pe]
  | cons a p ih =>
    rw [scale,pe,ih,pe]
    push_cast
    ring

theorem pe_times (p q : P) : pe x (times p q) = pe x p * pe x q := by
  induction p with
  | nil => simp [times,pe]
  | cons a p ih =>
    rw [times,pe_plus,pe_scale,pe,ih,pe]
    push_cast
    ring

theorem be_plus (f g : B) : be x z (bplus f g) = be x z f + be x z g := by
  induction f generalizing g with
  | nil => simp [bplus,be]
  | cons a f ih =>
    cases g with
    | nil => simp [bplus,be]
    | cons b g =>
      rw [bplus,be,be,be,ih,pe_plus]
      ring

theorem be_stretch (i : ℤ) (f : B) : be x z (stretch i f) = i*be x z f := by
  induction f with
  | nil => simp [stretch,be]
  | cons a f ih =>
    rw [stretch,be,ih,be,pe_scale]
    ring

theorem be_lift (p : P) (f : B) : be x z (liftP p f) = pe x p * be x z f := by
  induction f with
  | nil => simp [liftP,be]
  | cons a f ih =>
    rw [liftP,be,ih,be,pe_times]
    ring

theorem be_prod (f g : B) : be x z (prodB f g) = be x z f * be x z g := by
  induction f with
  | nil => simp [prodB,be]
  | cons a f ih =>
    rw [prodB,be_plus,be_lift,be,pe,ih,be]
    ring

theorem den_pos (F : Q) : 0 < den F := Nat.succ_pos _

theorem ev_mul (F G : Q) : ev x z (mulQ F G) = ev x z F * ev x z G := by
  have hd : den (mulQ F G) = den F * den G := Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (den_pos G))
  rw [ev,hd,ev,ev]
  simp only [mulQ,be_prod,Nat.cast_mul,div_mul_div_comm]

theorem ev_neg (F : Q) : ev x z (negQ F) = -ev x z F := by
  simp [ev,negQ,den,be_stretch,neg_div]

theorem ev_plus (F G : Q) : ev x z (plusQ F G) = ev x z F + ev x z G := by
  have h1 : (den F:ℝ) ≠ 0 := by exact_mod_cast (den_pos F).ne'
  have h2 : (den G:ℝ) ≠ 0 := by exact_mod_cast (den_pos G).ne'
  by_cases he : den F = den G
  · rw [ev,ev,ev,show den (plusQ F G) = den F by rw [plusQ,if_pos he];rfl]
    rw [show (plusQ F G).num = bplus F.num G.num by simp [plusQ,he],be_plus,he,add_div]
  have hd : den (plusQ F G) = den F * den G := by
    rw [plusQ,if_neg he];exact Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (den_pos G))
  rw [ev,hd,ev,ev,plusQ,if_neg he]
  simp only [be_plus,be_stretch,Nat.cast_mul,Int.cast_natCast,Int.ofNat_eq_natCast]
  field_simp

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundMove_M -/
@[expose] public section

/-! ### PracBoundMove -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem shifted (f : B) (p : P) (s : ℕ) :
    be x z (translate p (s+1) f) =
      (s+1:ℝ)^(f.length-1)*be x (pe x p/(s+1:ℝ)+z) f := by
  induction f with
  | nil => simp [be,translate]
  | cons a f ih =>
    rw [translate,be_plus,be_plus,be,be,pe_scale,be,pe,be_lift,be_stretch,ih,be]
    simp only [List.length_cons,Nat.add_sub_cancel,Int.ofNat_eq_natCast,
      Int.cast_natCast,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    cases f with
    | nil => simp [be]
    | cons b f =>
      simp only [List.length_cons,Nat.add_sub_cancel]
      push_cast
      have hs : (s:ℝ)+1 ≠ 0 := by positivity
      rw [pow_succ]
      generalize be x (pe x p/((s:ℝ)+1)+z) (b::f) = E
      field_simp
      ring

theorem gm_mean : ∀ n : ℕ, Avg (fun z => z^n) (gm n : ℝ)
  | 0 => by simpa [gm] using avg_base
  | 1 => by simpa [gm] using avg_one
  | n+2 => by
    rw [gm,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact (gm_mean n).rec_power

theorem normal_mean (x : ℝ) (f : B) (n : ℕ) :
    Avg (fun z => z^n * be x z f) (pe x (normal f n)) := by
  induction f generalizing n with
  | nil => simpa [be,pe,normal] using avg_const 0
  | cons p f ih =>
    rw [normal,pe_plus,pe_scale,Int.ofNat_eq_natCast,Int.cast_natCast]
    apply (((gm_mean n).scale (pe x p)).plus (ih (n+1))).congr
    · intro z
      rw [be,pow_succ]
      ring
    ring

theorem moment_mean (F : Q) (p : P) (s : ℕ) (x z₀ : ℝ) :
    Avg (fun z => ev x (pe x p/(s+1:ℝ)+z) F) (ev x z₀ (moment F p s)) := by
  have he := normal_mean x (translate p (s+1) F.num) 0
  let c : ℝ := (den F:ℝ)*(s+1:ℝ)^(F.num.length-1)
  have h : 0 < (den F:ℝ) := by exact_mod_cast den_pos F
  have hk := he.scale c⁻¹
  apply hk.congr
  · intro z
    rw [pow_zero,one_mul,shifted,ev]
    unfold c
    field_simp
  have hd : den (moment F p s) = den F*(s+1)^(F.num.length-1) :=
    Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (by positivity))
  rw [ev,hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  simp only [moment,be,mul_zero,add_zero]
  rw [div_eq_inv_mul]

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracBoundSign -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem ev_var : ev x z varZ = z := by simp [ev,varZ,den,be,pe]
theorem ev_const (v : ℤ) : ev x z (constQ v) = v := by simp [ev,constQ,den,be,pe]
theorem ev_p (p : P) : ev x z (polyQ p) = pe x p := by simp [ev,polyQ,den,be]
theorem ev_div (F : Q) (s : ℕ) : ev x z (divideQ F s) = ev x z F / (s+1:ℝ) := by
  have hd : den (divideQ F s) = den F*(s+1) := Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (Nat.succ_pos _))
  rw [ev,hd,ev,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_div]
  rfl
theorem ev_proxy (p : P) : ev x z (proxy p) = pe z p := by
  have h (l : P) : be x z (l.map fun i => [i]) = pe z l := by
    induction l with
    | nil => simp [be,pe]
    | cons a l ih => simp [be,pe,ih]
  simp [ev,proxy,h,den]
theorem pe_abs (hx : |x| ≤ 1) (p : P) : |pe x p| ≤ absMass p := by
  induction p with
  | nil => simp [pe,absMass]
  | cons v p ih =>
    rw [pe,absMass,Nat.cast_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (by rw [Nat.cast_natAbs,Int.cast_abs]) (le_trans (mul_le_of_le_one_left (abs_nonneg _) hx) ih)

theorem pos_eval (hs : pos F = true) (hx : |x| ≤ 1) (z : ℝ) : 0 < ev x z F := by
  apply div_pos _ (by exact_mod_cast den_pos F)
  unfold pos at hs
  split at hs
  · rename_i v p he
    rw [he,be,be,pe,mul_zero,add_zero]
    have h1 : (absMass p:ℝ) < (v:ℝ) := by exact_mod_cast (of_decide_eq_true hs)
    have h2 := pe_abs hx p
    have h3 := (mul_le_of_le_one_left (abs_nonneg _) hx).trans h2
    rw [← abs_mul] at h3
    linarith only [(abs_le.mp h3).1,h1]
  contradiction

end Wits.Gaussian.Local.Low.Probe
end
end
end

/- Source module: PracBoundMean -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

def mixN (x : ℝ) : ℕ → ℕ → ℝ
  | 0,k => gm k
  | n+1,k => x*mixN x n k+mixN x n (k+1)

theorem mix_succ (x : ℝ) (n k : ℕ) : mixN x (n+1) k = x*mixN x n k+mixN x n (k+1) := by rw [mixN]

theorem mix_mean (x : ℝ) (n k : ℕ) :
    Avg (fun z => z^k*(x+z)^n) (mixN x n k) := by
  induction n generalizing k with
  | zero => simpa [mixN] using gm_mean k
  | succ n ih =>
    apply (((ih k).scale x).plus (ih (k+1))).congr _ (by rw [mixN])
    intro z
    rw [pow_succ,pow_succ]
    ring

theorem mix_stein (x : ℝ) (n k : ℕ) :
    mixN x n (k+1) = (k:ℝ)*mixN x n (k-1)+(n:ℝ)*mixN x (n-1) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [mixN,gm]
    | succ k =>
      simp only [mixN,gm,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,zero_mul,add_zero]
  | succ n ih =>
    rw [mixN,ih k,ih (k+1),Nat.add_sub_cancel,Nat.add_sub_cancel]
    cases k with
    | zero =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        rw [mix_succ x n 0]
        ring
    | succ k =>
      rw [Nat.add_sub_cancel,mix_succ x n k]
      cases n with
      | zero => simp; ring
      | succ n =>
        simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        rw [mix_succ x n (k+1)]
        ring

theorem mix_next (x : ℝ) (n : ℕ) :
    mixN x (n+2) 0 = x*mixN x (n+1) 0+((n:ℝ)+1)*mixN x n 0 := by
  rw [mixN,mix_stein x (n+1) 0]
  simp

end Wits.Gaussian.Local.Low.Probe
end
end

/- Source module: PracBoundOps -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem q_add (F G : Q) : ev x z (F+G) = ev x z F + ev x z G := ev_plus F G
theorem q_mul (F G : Q) : ev x z (F*G) = ev x z F * ev x z G := ev_mul F G
theorem q_neg (F : Q) : ev x z (-F) = -ev x z F := ev_neg F
theorem q_sub (F G : Q) : ev x z (F-G) = ev x z F - ev x z G := by
  rw [show F-G=plusQ F (negQ G) from rfl,ev_plus,ev_neg,sub_eq_add_neg]
theorem q_dbl (F : Q) : ev x z (dbl F) = 2*ev x z F := by rw [dbl,q_add,two_mul]
theorem q_sqr (F : Q) : ev x z (sqr F) = (ev x z F)^2 := by rw [sqr,q_mul,sq]
theorem q_val (n : ℕ) : ev x z (val n) = (n:ℝ)/1000000 := by
  rw [val,ev_div,ev_const]
  norm_num
theorem q_wide (n : ℕ) : ev x z (wide n) = (n:ℝ)/10^9 := by
  rw [wide,ev_div,ev_const]
  norm_num
theorem q_unity : ev x z unity = 1 := by rw [unity,ev_const];norm_num
def disp (v : Data) (x : ℝ) := pe x (delta v) / 2000000
def center (v : Data) := ((v.left:ℝ)+v.right)/2000000
def profile (v : Data) (z : ℝ) := pe z v.pol/10^38
theorem q_arg (v : Data) : ev x z (arg v) = disp v x := by
  rw [arg,ev_div,ev_p]; norm_num [disp,S]
theorem q_mid (v : Data) : ev x z (mid v) = center v := by
  rw [mid,ev_div,ev_const]; norm_num [center,S]
theorem q_gap (v : Data) :
    ev x z (unitGap v) = 1+(center v)^2-(disp v x)^2 := by
  rw [unitGap,q_sub,q_add,q_unity,q_sqr,q_mid,q_sqr,q_arg]
theorem q_marker (v : Data) : ev x z (marker v) = profile v z := by
  rw [marker,ev_div,ev_proxy];norm_num [profile]
theorem pe_cont (p : P) : Continuous (fun x => pe x p) := by
  induction p with
  | nil => simp only [pe]; fun_prop
  | cons a p ih => simp only [pe]; fun_prop
theorem be_cont (x : ℝ) (f : B) : Continuous (fun z => be x z f) := by
  induction f with
  | nil => simp only [be]; fun_prop
  | cons a f ih => simp only [be]; fun_prop
theorem ev_cont (x : ℝ) (F : Q) : Continuous (fun z => ev x z F) :=
  (be_cont _ _).div_const _

end Wits.Gaussian.Local.Low.Probe
end
end
