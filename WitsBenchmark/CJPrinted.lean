/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.EQo

public import WitsBenchmark.EQc_M
public import WitsBenchmark.EQn
public import WitsBenchmark.EQq
public import WitsBenchmark.JoinSharpRoute_S
public import WitsBenchmark.CP48Integrated_T
public import WitsBenchmark.CP48Direct_T
public import WitsBenchmark.Main132Cover_T
public import Wits.GainMass
public import Wits.RemoteReflect

public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V14NewActionsWindows
public import WitsBenchmark.V14BridgeConcrete61


public import WitsBenchmark.BpRunB
public import WitsBenchmark.V14CP93RowTwo


/- Source module: V14PhaseHessianLedgerEncoding_T -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Phase.Hessian.LedgerGrid
open V13.FixedPath V11 V13.Flow Ellipse
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000

/-- Signed midpoint and radius in units of 2⁻¹¹². -/
structure Band where
  m : ℤ
  r : ℤ

def Band.plus (a b : Band) : Band := ⟨a.m+b.m,a.r+b.r⟩
def Band.minus (a b : Band) : Band := ⟨a.m-b.m,a.r+b.r⟩
def Band.mag (a : Band) := |a.m|+a.r
def Band.ratio (a : Band) (p q : ℤ) : Band := ⟨a.m*p/q,a.r*|p|/q+2⟩
def InBand (a : Band) (x : ℝ) := |x*matrixUnit-a.m| ≤ a.r

variable {x y : ℝ} {a b : Band}

theorem InBand.plus (hx : InBand a x) (hy : InBand b y) :
    InBand (a.plus b) (x+y) := by
  simp only [InBand,Band.plus,Int.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem InBand.minus (hx : InBand a x) (hy : InBand b y) :
    InBand (a.minus b) (x-y) := by
  simp only [InBand,Band.minus,Int.cast_add,Int.cast_sub,sub_mul]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem InBand.mag (hx : InBand a x) : |x| *matrixUnit ≤ (a.mag:ℝ) := by
  have hm := unit_positive
  rw [show |x| *(matrixUnit:ℝ) = |x*matrixUnit| by rw [abs_mul,abs_of_pos hm], Band.mag,Int.cast_add,Int.cast_abs]
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hx))

theorem round_bound (p : ℤ) {q : ℤ} (hq : 0 < q) :
    0 ≤ (p:ℝ)-((p/q:ℤ):ℝ)*q ∧ (p:ℝ)-((p/q:ℤ):ℝ)*q ≤ q := by
  have hr : 0 ≤ p%q ∧ p%q ≤ q :=
    ⟨Int.emod_nonneg _ hq.ne',(Int.emod_lt_of_pos _ hq).le⟩
  have hh : p-p/q*q=p%q := by rw [Int.emod_def,mul_comm]
  exact_mod_cast (show 0 ≤ p-p/q*q ∧ p-p/q*q ≤ q by rwa [hh])

theorem InBand.ratio (hx : InBand a x) (p : ℤ) {q : ℤ} (hq : 0 < q) :
    InBand (a.ratio p q) (x * p/q) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hm := round_bound (a.m*p) hq
  have hr := round_bound (a.r*|p|) hq
  rw [Int.cast_mul] at hm
  rw [Int.cast_mul,Int.cast_abs] at hr
  simp only [InBand,Band.ratio,Int.cast_add,Int.cast_ofNat]
  apply le_of_mul_le_mul_right _ hp
  have he (u : ℝ) : |u| *(q:ℝ) = |u*q| := by rw [abs_mul,abs_of_pos hp]
  rw [he,
    show (x*p/q*matrixUnit-((a.m*p/q:ℤ):ℝ))*q =
       (x*matrixUnit-a.m)*p + ((a.m:ℝ)*p-((a.m*p/q:ℤ):ℝ)*q) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hm.1]
  linarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg (p:ℝ)),hm.2,hr.2]

def digitCentre (z : ℤ) := decode64 (word64 z) * (matrixUnit:ℤ) / (d430:ℤ)
def inputBand (z r : ℤ) : Band := ⟨digitCentre z,r⟩

theorem in_input {r z : ℤ} {e : ℝ} (hr : e*matrixUnit+1 ≤ (r:ℝ))
    (hx : |x-rounded64 z| ≤ e) : InBand (inputBand z r) x := by
  have hp := d430_pos
  have hh := round_bound (decode64 (word64 z)*(matrixUnit:ℤ))
    (show (0:ℤ)<d430 by norm_num [d430])
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hh
  have he : |rounded64 z * matrixUnit - (digitCentre z:ℝ)| ≤ 1 := by
    rw [rounded64,val430,digitCentre,div_mul_eq_mul_div,div_sub' hp.ne',
      mul_comm (d430:ℝ) ((decode64 (word64 z) * (matrixUnit:ℤ) / (d430:ℤ):ℤ):ℝ),
      abs_div,abs_of_pos hp,abs_of_nonneg hh.1,div_le_iff₀ hp,one_mul]
    exact hh.2
  refine (abs_sub_le _ (rounded64 z*matrixUnit) _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_pos unit_positive]
  exact (add_le_add (mul_le_mul_of_nonneg_right hx unit_positive.le) he).trans hr

def uCode (k : Fin 11) (s : Bool) :=
  if s then edgeU7 3 (adjacent k).succ (-1) else edgeU7 3 (adjacent k).castSucc 1

def xBand (k : Fin 11) := inputBand (edgeX7 3 (adjacent k)) (200011*(matrixUnit:ℤ)/10^8+2)
def uBand (k : Fin 11) (s : Bool) := inputBand (uCode k s) (23301*(matrixUnit:ℤ)/10^7+2)

def sideCell (k : Fin 11) (s : Bool) : Fin 13 :=
  if s then (adjacent k).succ else (adjacent k).castSucc

theorem edge_codes (k : Fin 11) (s : Bool) :
    let i := sideCell k s
    let z : ℝ := if s then -1 else 1
    sourceX i z = edgeX7 3 (adjacent k) ∧ sourceU i z = uCode k s := by
  have hx : sf430 (seam (τ7 3) (adjacent k)) = edgeX7 3 (adjacent k) := by
    rw [seam,end_eq,scaled _ _ scale7_pos,edgeX7]
  have hp : phaseCut (τ7 3) = cutRef := by rw [anchor3];exact funext switch_zero
  have hu (i : Fin 13) (t : ℤ) : sourceU i t = edgeU7 3 i t := by
    have hh := edgeU_eq 3 i t
    rw [anchor3,from_cell (by norm_num : |pinned-pinned| ≤ 0.000000035)] at hh
    exact hh
  cases s
  · have ht := hu (adjacent k).castSucc 1
    rw [Int.cast_one] at ht
    exact ⟨by change sourceX (adjacent k).castSucc 1 = _; rw [sourceX,←hp,(phase_endpoints _ _).1]; exact hx,ht⟩
  have ht := hu (adjacent k).succ (-1)
  rw [Int.cast_neg,Int.cast_one] at ht
  exact ⟨by change sourceX (adjacent k).succ (-1) = _; rw [sourceX,←hp,(phase_endpoints _ _).2]; exact hx,ht⟩

end Wits.Gaussian.V14.Phase.Hessian.LedgerGrid
end
end

/- Source module: EQs -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem cs_0 : runN (fun l => chkSm 0 l) 11 = 0 := by decide +kernel
theorem cs_1 : runN (fun l => chkSm 1 l) 11 = 0 := by decide +kernel
theorem cs_2 : runN (fun l => chkSm 2 l) 11 = 0 := by decide +kernel
theorem cs_3 : runN (fun l => chkSm 3 l) 11 = 0 := by decide +kernel
theorem cs_4 : runN (fun l => chkSm 4 l) 11 = 0 := by decide +kernel
theorem cs_5 : runN (fun l => chkSm 5 l) 11 = 0 := by decide +kernel
theorem cs_6 : runN (fun l => chkSm 6 l) 11 = 0 := by decide +kernel
theorem cs_7 : runN (fun l => chkSm 7 l) 11 = 0 := by decide +kernel
theorem cs_8 : runN (fun l => chkSm 8 l) 11 = 0 := by decide +kernel
theorem cs_9 : runN (fun l => chkSm 9 l) 11 = 0 := by decide +kernel
theorem cs_10 : runN (fun l => chkSm 10 l) 11 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end

/- Source module: EQd0_M -/
@[expose] public section

/-! ### EQd0 -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem c2_0 : runN (chk2 0) 48 = 0 := by decide +kernel
theorem c2_4 : runN (chk2 4) 48 = 0 := by decide +kernel
theorem c2_8 : runN (chk2 8) 48 = 0 := by decide +kernel
theorem c2_12 : runN (chk2 12) 48 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end

/-! ### EQd1 -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem c2_1 : runN (chk2 1) 48 = 0 := by decide +kernel
theorem c2_5 : runN (chk2 5) 48 = 0 := by decide +kernel
theorem c2_9 : runN (chk2 9) 48 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end

/-! ### EQd2 -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem c2_2 : runN (chk2 2) 48 = 0 := by decide +kernel
theorem c2_6 : runN (chk2 6) 48 = 0 := by decide +kernel
theorem c2_10 : runN (chk2 10) 48 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end

/-! ### EQd3 -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
theorem c2_3 : runN (chk2 3) 48 = 0 := by decide +kernel
theorem c2_7 : runN (chk2 7) 48 = 0 := by decide +kernel
theorem c2_11 : runN (chk2 11) 48 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP
end
end

/- Source module: EQp -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 33: the gradient entries. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
variable {θ t : ℝ} {v w : Fin 14 → ℝ}
theorem c2_all (i j : ℕ) (hi : i < 13) (hj : j < 48) : chk2 i j = 0 := by
  interval_cases i
  · exact runN_zero c2_0 j hj
  · exact runN_zero c2_1 j hj
  · exact runN_zero c2_2 j hj
  · exact runN_zero c2_3 j hj
  · exact runN_zero c2_4 j hj
  · exact runN_zero c2_5 j hj
  · exact runN_zero c2_6 j hj
  · exact runN_zero c2_7 j hj
  · exact runN_zero c2_8 j hj
  · exact runN_zero c2_9 j hj
  · exact runN_zero c2_10 j hj
  · exact runN_zero c2_11 j hj
  · exact runN_zero c2_12 j hj
theorem uf_box : (NN0:ℝ)/2^184 ≤ unitFactor ∧ unitFactor ≤ ((NN0:ℝ)+1)/2^184 := by
  have h := normal_bracket
  rw [show (normalN:ℝ) = NN0 by norm_num [normalN,NN0],show (normalScale:ℝ) = 2^184 by norm_num [normalScale]] at h; exact h
theorem slots (i : Fin 13) (e p : Fin 2) (k : Fin 3) : Nat.add (Nat.mul 2 i) (Nat.div (mi e p k) 6) = 2*i+e ∧ fix' (mi e p k) = 3*p+k := by
  obtain ⟨h₁,h₂,h₃⟩ := mi_eq e p k
  constructor
  · change 2*(i:ℕ)+mi e p k/6 = _; rw [h₁]
  · change 3*(mi e p k/3%2)+mi e p k%3 = _; rw [h₂,h₃]
theorem TT_at (i : Fin 13) (e p : Fin 2) (k : Fin 3) (r : ℕ) : (TTi i (mi e p k) r).v = (TTt (54*(2*i+e)+(9*(sl6 p k:ℕ)+r)):ℝ)-H95 := by
  obtain ⟨h₁,h₂⟩ := slots i e p k
  unfold TTi P2.v; rw [h₁,h₂]; rfl
theorem TE_at (i : Fin 13) (e p : Fin 2) (k : Fin 3) (r : ℕ) : (TEi i (mi e p k) r).v = (TEt (12*(2*i+e)+(2*(sl6 p k:ℕ)+r)):ℝ)-H95 := by
  obtain ⟨h₁,h₂⟩ := slots i e p k
  unfold TEi P2.v; rw [h₁,h₂]; rfl
theorem RT_at (i : Fin 13) (e p : Fin 2) (k : Fin 3) (r : ℕ) : RTi i (mi e p k) r = RTt (18*(2*i+e)+(3*(sl6 p k:ℕ)+r)) := by
  obtain ⟨h₁,h₂⟩ := slots i e p k
  unfold RTi; rw [h₁,h₂]; rfl
/-- the polynomial of a functional -/
def polA (i : Fin 13) (d : ℝ) (m : ℕ) : ℝ := cc d*∑ r ∈ range 9, (TTi i m r).v/2^64*d^r
theorem polA_le (i : Fin 13) {d : ℝ} (hd : |d| ≤ 0.1375) (m : ℕ) : |polA i d m| ≤ (LcN i m:ℝ)/2^64 := by
  have hc := cc_le hd
  unfold polA; rw [abs_mul,abs_of_nonneg hc.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  have h₁ : ∀ r ∈ range 9, |(TTi i m r).v/2^64*d^r| ≤ (absN (TTi i m r):ℝ)*(11^r*80^(8-r))/80^8/2^64 := by
    intro r hr
    rw [abs_mul,abs_div,abs_pow d,absN_r,abs_of_pos (by positivity : (0:ℝ) < 2^64)]
    have h₂ : |d|^r ≤ (11/80)^r := pow_le_pow_left₀ (abs_nonneg _) (by norm_num at hd ⊢; linarith) r
    have h₃ : ((11:ℝ)/80)^r = 11^r*80^(8-r)/80^8 := by
      have := mem_range.mp hr
      rw [div_pow,div_eq_div_iff (by positivity) (by positivity),mul_assoc,← pow_add]; congr 2; omega
    refine (mul_le_mul_of_nonneg_left (h₂.trans_eq h₃) (by positivity)).trans (le_of_eq (by ring))
  refine (sum_le_sum h₁).trans ?_
  rw [← sum_div,← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hu := div_up (runN (fun r => Nat.mul (absN (TTi i m r)) (Nat.mul (Nat.pow 11 r) (Nat.pow 80 (Nat.sub 8 r)))) 9) 1677721600000000 (by norm_num)
  rw [runN_sum,Nat.cast_sum,div_le_iff₀ (by norm_num)] at hu
  unfold LcN; rw [div_le_iff₀ (by positivity),runN_sum]
  refine le_trans (le_of_eq ?_) (hu.trans (le_of_eq ?_))
  · exact sum_congr rfl fun r _ => by push_cast [Nat.mul_eq,Nat.pow_eq,Nat.sub_eq]; rfl
  · rw [show ((1677721600000000:ℕ):ℝ) = 80^8 by norm_num]
theorem near_N (h : Mot (mR θ w) (uR θ w) (UL θ w) (UR θ w)) (i : Fin 13) {d : ℝ} (ht : |t-Cr i-d| ≤ σr i) (hd : |d|+σr i ≤ 0.1375) (e p : Fin 2) (k : Fin 3) :
    |NN (mR θ w) (uR θ w) (UL θ w) (UR θ w) i t e p k-polA i d (mi e p k)| ≤ ((Nat.add (RTi i (mi e p k) 0) 2:ℕ):ℝ)/2^64 := by
  have g := (side_all h i e).node (sl6 p k) t d ht hd
  unfold polA; simp only [TT_at]; rw [RT_at,Nat.add_eq]; push_cast
  exact g
theorem sumP_flat (i : Fin 13) (l : Fin 11) (g : ℕ → P2) : (sumP (fun m => fp (Xh i l m) fun x => fp (g m) fun y => pmu x y) 12 ⟨0,0⟩).v =
    ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v*(g (mi e p k)).v := by
  have h0 : (⟨0,0⟩:P2).v = 0 := by simp [P2.v]
  rw [sumP_v,flatN,h0,zero_add]; simp only [fp_eq,pmu_v]
def Gv (i : Fin 13) (l : Fin 11) (r : ℕ) : ℝ := ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v*(TTi i (mi e p k) r).v
theorem W0_eq (i : Fin 13) (l : Fin 11) (d : ℝ) : ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v/Dr l*polA i d (mi e p k) =
    cc d*∑ r ∈ range 9, Gv i l r/(Dr l*2^64)*d^r := by
  unfold polA Gv
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun r _ => by field_simp; (try ring)
theorem c1_parts (i : Fin 13) (l : Fin 11) :
    (∀ r < 9, |(Dl1 l:ℝ)*(gP i l r).v-(NN0*2^112*(2^80*2^40))*Gv i l r| ≤ (Dl1 l:ℝ)) ∧
    |25*2^105*(LNt l:ℝ)*(qP i l).v-2^112*(2^80*2^40)*(QP i l).v| ≤ 25*2^105*(LNt l:ℝ) ∧
    ((NN0:ℝ)+1)*2^112*2^80*rrN i l (fun m => Nat.add (RTi i m 0) 2) (LcN i)+2^112*2^80*wwN i l (LcN i)*2^36*10000 ≤ ((GR (11*i+l):ℝ)-2)*(Dl1 l*2^36*10000) := by
  have h := c1_all i l i.2 l.2
  unfold chk1 at h; rw [bnd_eq] at h
  simp only [Nat.add_eq,Nat.add_eq_zero] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  have a₁ : (PU:ℝ) = 2^112 := by norm_num [PU]
  have a₂ : (T80:ℝ) = 2^80 := by norm_num [T80]
  have a₃ : (T40:ℝ) = 2^40 := by norm_num [T40]
  have a₄ : (T36:ℝ) = 2^36 := by norm_num [T36]
  refine ⟨fun r hr => ?_,?_,?_⟩
  · have := runN_zero h₁ r hr
    rw [sumK_eq] at this
    have := nearN_ok this
    rw [psc_v,psc_v,sumP_flat] at this
    push_cast [Nat.mul_eq,a₁,a₂,a₃] at this; exact this
  · have := nearN_ok h₂
    rw [psc_v,psc_v] at this
    push_cast [Nat.mul_eq,a₁,a₂,a₃,T105_r] at this
    rw [show (2:ℝ)^112*(2^80*2^40) = 2^112*(2^80*2^40) from rfl]; exact this
  · have := Nat.sub_eq_zero_iff_le.mp h₃
    have : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr this
    push_cast [Nat.mul_eq,a₁,a₂,a₄] at this
    linarith
theorem Dl1_eq (l : Fin 11) : (Dl1 l:ℝ) = 2^184*125*LNt l*Dr l*2^64 := by
  unfold Dl1 Dr; push_cast [Nat.mul_eq]; rw [show (D4:ℝ) = 2^184 by norm_num [D4],show (T64:ℝ) = 2^64 by norm_num [T64]]
theorem Z_ok (i : Fin 13) (j : Fin 48) (l : Fin 11) : |(ZP i j l).v-((qP i l).v/2^40-cc (dr i j)*∑ r ∈ range 9, (gP i l r).v/2^40*dr i j^r)| ≤ 1 := by
  have h := c2_all i j i.2 j.2
  unfold chk2 at h; rw [fp_eq,fp_eq] at h
  have h := runN_zero h l l.2
  rw [horK_eq,fp_eq] at h
  have h := nearN_ok h
  have hS := S_pos
  have h0 : (⟨0,0⟩:P2).v = 0 := by simp [P2.v]
  rw [psc_v,pad2_v,psc_v,png_v,pmu_v,c8_v,hor_v,h0,zero_mul,zero_add] at h
  have e₁ : ∑ r ∈ range 9, (gP i l r).v*(S:ℝ)^(8-r)*(dP2 i j).v^r = (S:ℝ)^8*∑ r ∈ range 9, (gP i l r).v*dr i j^r := by
    rw [mul_sum]; refine sum_congr rfl fun r hr => ?_
    have := mem_range.mp hr
    unfold dr; rw [show (S:ℝ)^8 = S^(8-r)*S^r by rw [← pow_add]; congr 1; omega,div_pow]; field_simp; (try ring)
  have e₂ : (dP2 i j).v/S = dr i j := rfl
  rw [e₁,e₂] at h
  have a₃ : (T40:ℝ) = 2^40 := by norm_num [T40]
  have e₃ : ((Nat.mul T40 S12:ℕ):ℝ) = 2^40*(8*(S:ℝ)^12) := by unfold S12; push_cast [Nat.mul_eq,Nat.pow_eq,a₃]; ring
  have e₄ : (S12:ℝ) = 8*(S:ℝ)^12 := by unfold S12; push_cast [Nat.mul_eq,Nat.pow_eq]; ring
  rw [e₃,e₄] at h
  have hp : (0:ℝ) < 2^40*(8*(S:ℝ)^12) := by positivity
  have e₅ : ∑ r ∈ range 9, (gP i l r).v/2^40*dr i j^r = (∑ r ∈ range 9, (gP i l r).v*dr i j^r)/2^40 := by
    rw [sum_div]; exact sum_congr rfl fun r _ => by ring
  rw [e₅]
  generalize ∑ r ∈ range 9, (gP i l r).v*dr i j^r = G at h ⊢
  rw [show (ZP i j l).v-((qP i l).v/2^40-cc (dr i j)*(G/2^40)) = (2^40*(8*(S:ℝ)^12)*(ZP i j l).v-(8*(S:ℝ)^12*(qP i l).v+-(8*(S:ℝ)^4*cc (dr i j)*(S^8*G))))/(2^40*(8*(S:ℝ)^12)) by field_simp; (try ring),
    abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact h
theorem node_ok (fit : Inputs θ w w) (ev : Inputs θ v w) (i : Fin 13) (j : Fin 48) (l : Fin 11) : |rawNodes θ v w i j l*2^112-(ZP i j l).v| ≤ (GR (11*i+l):ℝ) := by
  have hm := mot_ok fit
  have ht := test_ok ev i j
  have hd := d_ok i j
  have hd1 : |dr i j| ≤ 0.1375 := by have := σ_pos i; linarith
  have ht1 : |raised θ w i (moveX θ v i j)-Cr i| ≤ 0.1375 := by
    rw [show raised θ w i (moveX θ v i j)-Cr i = (raised θ w i (moveX θ v i j)-Cr i-dr i j)+dr i j by ring]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨g₁,g₂,g₃⟩ := c1_parts i l
  have C := comb_ok fit i l (fun c k => split_N hm i c k ht1) (ρ:=fun m => Nat.add (RTi i m 0) 2) (L:=LcN i) (A:=fun e p k => polA i (dr i j) (mi e p k))
    (fun e p k => ⟨near_N hm i ht hd e p k,polA_le i hd1 _⟩)
  rw [W0_eq] at C
  have hD := Dr_pos l
  have hn := LN_pos l
  have hDl : (0:ℝ) < Dl1 l := by rw [Dl1_eq]; positivity
  have hc := cc_le hd1
  have hrel : lam l*rawNodes θ v w i j l = qLift i l/25-unitFactor/125*WN θ w (raised θ w i (moveX θ v i j)) i l := by
    have := node_rel (θ:=θ) (w:=w) (t:=raised θ w i (moveX θ v i j)) (fun c => (m_ok c 0).2.1.ne') i l
    unfold rawNodes; rw [this]; norm_num; ring
  refine fin_node (T40:=2^40) (T80:=2^80) (T64:=2^64) (T36:=2^36) (T4:=10000) (E:=Dr l) (N:=NN0) (D:=2^184) (P:=2^112) (n:=LNt l) (Dl:=Dl1 l) (R1:=_) (w1:=_)
    (rr:=_) (w:=_) (a:=(qP i l).v/2^40) (g:=cc (dr i j)*∑ r ∈ range 9, (gP i l r).v/2^40*dr i j^r) (lam_real l) hn (by positivity) (by positivity) (by positivity) hD
    (by positivity) (by positivity) (by norm_num) (Nat.cast_nonneg _) hrel C.1 C.2 uf_box (Dl1_eq l) rfl rfl ?_ ?_ ?_ (by norm_num) (Z_ok i j l)
  · exact g₃
  · rw [q_real,lam_real]
    have hp : (0:ℝ) < 25*2^105*(LNt l:ℝ)*2^40 := by positivity
    have e : (QP i l).v = (QT (Nat.add (Nat.mul 11 i) l):ℝ)-O120 := rfl
    rw [← e]
    rw [show (QP i l).v/2^105*2^112/(25*((LNt l:ℝ)/2^80))-(qP i l).v/2^40 = -(25*2^105*(LNt l:ℝ)*(qP i l).v-2^112*(2^80*2^40)*(QP i l).v)/(25*2^105*(LNt l:ℝ)*2^40) by field_simp; (try ring),
      abs_div,abs_neg,abs_of_pos hp,div_le_div_iff₀ hp (by positivity)]
    nlinarith [g₂]
  · rw [show (NN0:ℝ)/2^184*2^112/(125*lam l)*(cc (dr i j)*∑ r ∈ range 9, Gv i l r/(Dr l*2^64)*dr i j^r)-cc (dr i j)*∑ r ∈ range 9, (gP i l r).v/2^40*dr i j^r =
      cc (dr i j)*∑ r ∈ range 9, ((NN0:ℝ)/2^184*2^112/(125*lam l)*(Gv i l r/(Dr l*2^64))-(gP i l r).v/2^40)*dr i j^r by
        rw [mul_left_comm,← mul_sub,mul_sum,← sum_sub_distrib]; congr 1; exact sum_congr rfl fun r _ => by ring]
    rw [abs_mul,abs_of_nonneg hc.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    have h₁ : ∀ r ∈ range 9, |((NN0:ℝ)/2^184*2^112/(125*lam l)*(Gv i l r/(Dr l*2^64))-(gP i l r).v/2^40)*dr i j^r| ≤ 1/2^40*0.1375^r := by
      intro r hr
      rw [abs_mul,abs_pow]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hd1 r) (by positivity) (by positivity)
      have g := g₁ r (mem_range.mp hr)
      have hp : (0:ℝ) < Dl1 l*2^40 := by positivity
      rw [show (NN0:ℝ)/2^184*2^112/(125*lam l)*(Gv i l r/(Dr l*2^64))-(gP i l r).v/2^40 = -((Dl1 l:ℝ)*(gP i l r).v-(NN0*2^112*(2^80*2^40))*Gv i l r)/(Dl1 l*2^40) by
        rw [Dl1_eq,lam_real]; field_simp; (try ring),abs_div,abs_neg,abs_of_pos hp,div_le_div_iff₀ hp (by positivity)]
      nlinarith [g]
    refine (sum_le_sum h₁).trans ?_
    rw [← mul_sum,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by norm_num [sum_range_succ]) (by positivity)
end Wits.Gaussian.V14.Red.EP
end
end

/- Source module: EQv -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 35: the seam entries. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
theorem side_alg {u x ur xr' q uf W W0 σ τ R1 w1 N D : ℝ} (h₁ : |u-ur| ≤ σ) (h₂ : |x-xr'| ≤ τ) (hW : |W-W0| ≤ R1) (hw : |W0| ≤ w1)
    (hN : 0 ≤ N) (hD : 0 < D) (hu : N/D ≤ uf ∧ uf ≤ (N+1)/D) :
    |(0.04*(u-x)*q-uf/125*W)-(0.04*(ur-xr')*q-N/D/125*W0)| ≤ 0.04*(σ+τ)*|q|+(N+1)/D/125*R1+1/D/125*w1 := by
  have hu0 : 0 ≤ uf := (div_nonneg hN hD.le).trans hu.1
  rw [show (0.04*(u-x)*q-uf/125*W)-(0.04*(ur-xr')*q-N/D/125*W0) = 0.04*((u-ur)-(x-xr'))*q+(-(uf/125*(W-W0)))+(-((uf-N/D)/125*W0)) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) (by norm_num)) (abs_nonneg _)
  · rw [abs_neg,abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [hu.2]) hW (abs_nonneg _) (by positivity)
  · have h : 0 ≤ uf-N/D := by linarith [hu.1]
    rw [abs_neg,abs_mul,abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ hw (abs_nonneg _) (by positivity)
    have := hu.2; rw [add_div] at this; linarith
variable {θ t : ℝ} {v w : Fin 14 → ℝ}
def eS (i s : ℕ) : ℝ := (edQ i s).v/S
theorem edge_near (h : Mot (mR θ w) (uR θ w) (UL θ w) (UR θ w)) (i : Fin 13) (s : Fin 2) {u : ℝ} (hu : |u-Cr i-eS i s| ≤ σr i) (e p : Fin 2) (k : Fin 3) :
    |NE (mR θ w) (uR θ w) (UL θ w) (UR θ w) i u e p k-(TEi i (mi e p k) (edo s)).v/2^64| ≤ (RE i s (mi e p k):ℝ)/2^64 ∧
    |(TEi i (mi e p k) (edo s)).v/2^64| ≤ (LE i s (mi e p k):ℝ)/2^64 := by
  refine ⟨?_,?_⟩
  · unfold RE; rw [TE_at,RT_at,Nat.add_eq]; push_cast
    fin_cases s
    · exact (side_all h i e).right (sl6 p k) u hu
    · exact (side_all h i e).left (sl6 p k) u hu
  · unfold LE; rw [absN_r,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^64)]
theorem slope_near (h : Mot (mR θ w) (uR θ w) (UL θ w) (UR θ w)) (i : Fin 13) (s : Fin 2) {u : ℝ} (hu : |u-Cr i-eS i s| ≤ σr i) (hu' : |u-Cr i| ≤ 0.1375) :
    |SS (mR θ w) (uR θ w) u-(SLv i s).v/2^64| ≤ (SRv i s:ℝ)/2^64+(SFt i:ℝ)/2^100 := by
  have g := split_S h i hu'
  have aux (e : Fin 2) : |∑ b ∈ Bk (2*i+e), bS (mR θ w) (uR θ w) b u-((SLt (2*(2*i+e)+edo s):ℝ)-H95)/2^64| ≤ ((SRt (2*(2*i+e)+edo s):ℝ)+1)/2^64 := by
    fin_cases s
    · exact (side_all h i e).sright u hu
    · exact (side_all h i e).sleft u hu
  have a₀ := aux 0; have a₁ := aux 1
  rw [Fin.sum_univ_two] at g
  have e₁ : (SLv i s).v = ((SLt (2*(2*i+((0:Fin 2):ℕ))+edo s):ℝ)-H95)+((SLt (2*(2*i+((1:Fin 2):ℕ))+edo s):ℝ)-H95) := by
    unfold SLv P2.v; push_cast [Nat.add_eq,Nat.mul_eq]; simp only [Fin.val_zero,Fin.val_one,add_zero]; ring
  have e₂ : (SRv i s:ℝ) = ((SRt (2*(2*i+((0:Fin 2):ℕ))+edo s):ℝ)+1)+((SRt (2*(2*i+((1:Fin 2):ℕ))+edo s):ℝ)+1) := by
    unfold SRv; push_cast [Nat.add_eq,Nat.mul_eq]; simp only [Fin.val_zero,Fin.val_one,add_zero]; ring
  rw [e₁,e₂,add_div,add_div]
  rw [abs_le] at g a₀ a₁ ⊢
  constructor <;> linarith [g.1,g.2,a₀.1,a₀.2,a₁.1,a₁.2]
def VP (i s l : ℕ) : P2 := sumP (fun m => fp (Xh i l m) fun x => fp (TEi i m (edo s)) fun y => pmu x y) 12 ⟨0,0⟩
def KK (l : Fin 11) : ℝ := 3125*S*2^184*Dr l*2^64
theorem KK_pos (l : Fin 11) : 0 < KK l := by have := Dr_pos l; have := S_pos; unfold KK; positivity
theorem rad0_r : (rad0:ℝ) = 2^36*10000*200 := by
  have h : rad0 = 68719476736*10000*200 := rfl
  rw [h]; norm_num
theorem Ass_v (i : Fin 13) (s k : ℕ) : (Ass i s k).v = 125*S*((Cr i+eS i s)-(Xp k).v/S) := by
  have hS := S_pos.ne'
  have h₁ : (⟨Nat.mul S (Pn i),Nat.mul S 7125⟩:P2).v = S*((Pn i:ℝ)-7125) := by unfold P2.v; push_cast [Nat.mul_eq]; ring
  unfold Ass Aus Cr eS yN; rw [pad2_v,pad2_v,png_v,psc_v,psc_v,h₁]; push_cast; field_simp; (try ring)
theorem Aus_v (i : Fin 13) (s : ℕ) : (Aus i s).v = 125*S*(Cr i+eS i s) := by
  have hS := S_pos.ne'
  have h₁ : (⟨Nat.mul S (Pn i),Nat.mul S 7125⟩:P2).v = S*((Pn i:ℝ)-7125) := by unfold P2.v; push_cast [Nat.mul_eq]; ring
  unfold Aus Cr eS yN; rw [pad2_v,psc_v,h₁]; push_cast; field_simp; (try ring)
theorem D4_r : (D4:ℝ) = 2^184 := by norm_num [D4]
theorem T64_r : (T64:ℝ) = 2^64 := by norm_num [T64]
theorem T36_r : (T36:ℝ) = 2^36 := by norm_num [T36]
theorem T100_r : (T100:ℝ) = 2^100 := by norm_num [T100]
theorem Dr_MM (l : Fin 11) : Dr l = 2^105*(MM l:ℝ) := by unfold Dr DD; push_cast [Nat.mul_eq,T105_r]; ring
theorem MM_pos (l : Fin 11) : (0:ℝ) < MM l := by
  have hD := Dr_pos l
  rw [Dr_MM] at hD; exact (mul_pos_iff_of_pos_left (by positivity)).mp hD
theorem side_ok' (fit : Inputs θ w w) (i : Fin 13) (s : Fin 2) (l : Fin 11) (k : ℕ) {u x : ℝ} (hu : |u-Cr i-eS i s| ≤ σr i) (hu' : |u-Cr i| ≤ 0.1375)
    (hx : |x-(Xp k).v/S| ≤ (xst i:ℝ)/S) :
    |lam l*rawB θ w i l x u-(Bs i s k l (VP i s l)).v/KK l| ≤ (radS i s l:ℝ)/(KK l*rad0) := by
  have hm := mot_ok fit
  have C := comb_ok fit i l (fun c k => split_E hm i c k hu') (ρ:=RE i s) (L:=LE i s) (A:=fun e p k => (TEi i (mi e p k) (edo s)).v/2^64) (edge_near hm i s hu)
  have hD := Dr_pos l
  have hS := S_pos
  have e₀ : ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v/Dr l*((TEi i (mi e p k) (edo s)).v/2^64) = (VP i s l).v/(Dr l*2^64) := by
    unfold VP; rw [sumP_flat]; simp only [sum_div]
    exact sum_congr rfl fun e _ => sum_congr rfl fun p _ => sum_congr rfl fun k _ => div_mul_div_comm _ _ _ _
  rw [e₀] at C
  have hr := edge_rel (θ:=θ) (w:=w) (x:=x) (t:=u) (fun c => (m_ok c 0).2.1.ne') i l
  have h₁ : |u-(Cr i+eS i s)| ≤ (sgt i:ℝ)/S := by rw [← sub_sub]; exact hu
  have g := side_alg (q:=qLift i l) h₁ hx C.1 C.2 (Nat.cast_nonneg NN0) (by positivity : (0:ℝ) < 2^184) uf_box
  rw [← sub_sub] at h₁
  have e₁ : (Bs i s k l (VP i s l)).v/KK l = 0.04*((Cr i+eS i s)-(Xp k).v/S)*qLift i l-(NN0:ℝ)/2^184/125*((VP i s l).v/(Dr l*2^64)) := by
    have hq : (QP i l).v = qLift i l*2^105 := by rw [q_real]; unfold QP P2.v; field_simp
    have hM := MM_pos l
    unfold Bs KK; rw [pad2_v,psc_v,pmu_v,png_v,psc_v,Ass_v,hq,Dr_MM]; push_cast [Nat.mul_eq,D4_r,T64_r]
    generalize (Cr i+eS i s)-(Xp k).v/S = z
    generalize (VP i s l).v = V
    generalize qLift i l = q
    generalize (MM l:ℝ) = M at hM ⊢
    generalize (NN0:ℝ) = N
    generalize (S:ℝ) = S' at hS ⊢
    field_simp; (try ring)
  have e₂ : (radS i s l:ℝ)/(KK l*rad0) = 0.04*((sgt i:ℝ)/S+(xst i:ℝ)/S)*|qLift i l|+((NN0:ℝ)+1)/2^184/125*((rrN i l (RE i s) (LE i s):ℝ)/(Dr l*(2^64*2^36)*10000))+1/2^184/125*((wwN i l (LE i s):ℝ)/(Dr l*2^64)) := by
    have hq : |(QP i l).v| = |qLift i l| *2^105 := by
      have : (QP i l).v = qLift i l*2^105 := by rw [q_real]; unfold QP P2.v; field_simp
      rw [this,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^105)]
    have hM := MM_pos l
    unfold radS drv KK; push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; rw [rad0_r,D4_r,T64_r,Dr_MM,hq]
    generalize |qLift i l| = q
    generalize (rrN i l (RE i s) (LE i s):ℝ) = r
    generalize (wwN i l (LE i s):ℝ) = w'
    generalize (MM l:ℝ) = M at hM ⊢
    generalize (NN0:ℝ) = N
    generalize (S:ℝ) = S' at hS ⊢
    field_simp; (try ring)
  rw [e₁,e₂,hr]
  exact g
theorem slope_ok' (fit : Inputs θ w w) (i : Fin 13) (s : Fin 2) (k : ℕ) {u x : ℝ} (hu : |u-Cr i-eS i s| ≤ σr i) (hu' : |u-Cr i| ≤ 0.1375)
    (hx : |x-(Xp k).v/S| ≤ (xst i:ℝ)/S) : |rawSlope θ w x u| ≤ (saN i s k:ℝ)/(3125*S*2^184*2^100) := by
  have hS := S_pos
  have h₁ : |u-(Cr i+eS i s)| ≤ (sgt i:ℝ)/S := by rw [← sub_sub]; exact hu
  have h₂ := slope_near (mot_ok fit) i s hu hu'
  have h₃ : |(-SS (mR θ w) (uR θ w) u)-(-((SLv i s).v/2^64))| ≤ (SRv i s:ℝ)/2^64+(SFt i:ℝ)/2^100 := by rw [neg_sub_neg,abs_sub_comm]; exact h₂
  have g := side_alg (q:=1) (w1:=|(SLv i s).v|/2^64) h₁ hx h₃ (by rw [abs_neg,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^64)]) (Nat.cast_nonneg NN0) (by positivity : (0:ℝ) < 2^184) uf_box
  rw [show 0.04*(u-x)*1-unitFactor/125*(-SS (mR θ w) (uR θ w) u) = rawSlope θ w x u by rw [slope_rel]; ring] at g
  have h₄ : |rawSlope θ w x u| ≤ |0.04*((Cr i+eS i s)-(Xp k).v/S)*1-(NN0:ℝ)/2^184/125*(-((SLv i s).v/2^64))|+
      (0.04*((sgt i:ℝ)/S+(xst i:ℝ)/S)*|1|+((NN0:ℝ)+1)/2^184/125*((SRv i s:ℝ)/2^64+(SFt i:ℝ)/2^100)+1/2^184/125*(|(SLv i s).v|/2^64)) := by
    have := abs_sub_abs_le_abs_sub (rawSlope θ w x u) (0.04*((Cr i+eS i s)-(Xp k).v/S)*1-(NN0:ℝ)/2^184/125*(-((SLv i s).v/2^64)))
    linarith
  refine h₄.trans (le_of_eq ?_)
  have hp : (0:ℝ) < 3125*S*2^184*2^100 := by positivity
  have e₁ : 0.04*((Cr i+eS i s)-(Xp k).v/S)*1-(NN0:ℝ)/2^184/125*(-((SLv i s).v/2^64)) =
      (2^184*2^100*(Ass i s k).v+NN0*(25*S)*2^36*(SLv i s).v)/(3125*S*2^184*2^100) := by
    rw [Ass_v]; generalize (Cr i+eS i s)-(Xp k).v/S = z
    generalize (S:ℝ) = S' at hS ⊢
    field_simp; (try ring)
  rw [e₁,abs_div,abs_of_pos hp,abs_one]
  unfold saN drv; push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; rw [pad2_v,psc_v,psc_v]; push_cast [D4_r,T100_r,T36_r]
  generalize |2^184*2^100*(Ass i s k).v+(NN0:ℝ)*(25*S)*2^36*(SLv i s).v| = z
  generalize |(SLv i s).v| = z'
  generalize (S:ℝ) = S' at hS ⊢
  field_simp; (try ring)
/-- the last estimate of a seam entry -/
theorem fin_seam {l raw b₀ b₁ B₀ B₁ r₀ r₁ d q A R₂ K R0 n T80 P Z R : ℝ} (hl : l = n/T80) (hn : 0 < n) (h8 : 0 < T80) (hK : 0 < K) (h0 : 0 < R0) (hP : 0 < P)
    (h : l*raw = b₀-b₁+q*d) (hb₀ : |b₀-B₀/K| ≤ r₀/(K*R0)) (hb₁ : |b₁-B₁/K| ≤ r₁/(K*R0)) (hq : 0 ≤ q) (hd : q ≠ 0 → |d-A/K| ≤ R₂/(K*R0))
    (h₁ : |K*n*Z-P*T80*(B₀-B₁+q*A)| ≤ K*n) (h₂ : P*T80*(r₀+r₁+q*R₂)+K*n*R0 ≤ R*(K*n)*R0) : |raw*P-Z| ≤ R := by
  have hd' : |q*d-q*A/K| ≤ q*R₂/(K*R0) := by
    by_cases h' : q = 0
    · rw [h']; simp
    · rw [mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg hq]; exact mul_le_mul_of_nonneg_left (hd h') hq
  have h₃ : |l*raw-(B₀-B₁+q*A)/K| ≤ (r₀+r₁+q*R₂)/(K*R0) := by
    rw [h,show b₀-b₁+q*d-(B₀-B₁+q*A)/K = (b₀-B₀/K)-(b₁-B₁/K)+(q*d-q*A/K) by ring,add_div,add_div]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hb₀ hb₁)) hd')
  have hp : 0 < n/T80 := by positivity
  have h₄ : |raw*P-P*T80*(B₀-B₁+q*A)/(K*n)| ≤ P*T80*(r₀+r₁+q*R₂)/(K*n*R0) := by
    have : raw = l*raw*(T80/n) := by rw [hl]; field_simp
    rw [show raw*P-P*T80*(B₀-B₁+q*A)/(K*n) = P*(T80/n)*(l*raw-(B₀-B₁+q*A)/K) by
      conv_lhs => rw [this]
      field_simp; (try ring),abs_mul,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans (le_of_eq ?_)
    rw [show P*(T80/n) = P*T80/n by ring,div_mul_div_comm]; congr 1; ring
  have h₅ : |P*T80*(B₀-B₁+q*A)/(K*n)-Z| ≤ 1 := by
    rw [show P*T80*(B₀-B₁+q*A)/(K*n)-Z = -(K*n*Z-P*T80*(B₀-B₁+q*A))/(K*n) by field_simp <;> ring,abs_div,abs_neg,abs_of_pos (by positivity : 0 < K*n),div_le_iff₀ (by positivity),one_mul]; exact h₁
  have h₆ : P*T80*(r₀+r₁+q*R₂)/(K*n*R0) ≤ R-1 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [show raw*P-Z = (raw*P-P*T80*(B₀-B₁+q*A)/(K*n))+(P*T80*(B₀-B₁+q*A)/(K*n)-Z) by ring]
  exact (abs_add_le _ _).trans (by linarith)
theorem cs_all (k l : Fin 11) : chkSm k l = 0 := by
  have h : ∀ k : Fin 11, runN (fun l => chkSm k l) 11 = 0 := by
    intro k; fin_cases k
    exacts [cs_0,cs_1,cs_2,cs_3,cs_4,cs_5,cs_6,cs_7,cs_8,cs_9,cs_10]
  exact runN_zero (h k) l l.2
theorem X_chk : ∀ k : Fin 11, nearN (psc S (zP (rawZ (edgeX7 3 (adjacent k))))) (psc (2^430) (Xp k)) (2^430) = 0 := by decide +kernel
theorem xst_chk : ∀ c : Fin 13, (if c.val < 2 ∨ 10 < c.val then 1890057 else 8207)*S+1000000000 ≤ 1000000000*xst c := by decide +kernel
theorem X_ok (k : Fin 11) : |rounded64 (edgeX7 3 (adjacent k))-(Xp k).v/S| ≤ 1/S := by
  have h := nearN_ok (X_chk k)
  rw [psc_v,psc_v,zP_v] at h
  have hS := S_pos
  have hp : (0:ℝ) < S*2^430 := by positivity
  rw [rounded_eq,show (rawZ (edgeX7 3 (adjacent k)):ℝ)/2^430-(Xp k).v/S = ((S:ℕ):ℝ)*rawZ (edgeX7 3 (adjacent k))/(S*2^430)-((2^430:ℕ):ℝ)*(Xp k).v/(S*2^430) by push_cast; field_simp; (try ring),
    ← sub_div,abs_div,abs_of_pos hp,div_le_div_iff₀ hp hS]
  refine (mul_le_mul_of_nonneg_right h hS.le).trans (le_of_eq ?_)
  push_cast; ring
theorem capX (c : Fin 13) : sourceCap c+1/S ≤ (xst c:ℝ)/S := by
  have h := xst_chk c
  have hS := S_pos
  have h : ((if c.val < 2 ∨ 10 < c.val then 1890057 else 8207:ℕ):ℝ)*S+1000000000 ≤ 1000000000*xst c := by exact_mod_cast h
  have hc : sourceCap c ≤ ((if c.val < 2 ∨ 10 < c.val then 1890057 else 8207:ℕ):ℝ)/1000000000 := by
    unfold sourceCap reachCap
    by_cases h₁ : c.val < 2 ∨ 10 < c.val
    · rw [if_pos h₁,if_pos h₁]; norm_num
    · rw [if_neg h₁,if_neg h₁]; norm_num
  rw [le_div_iff₀ hS,add_mul,div_mul_cancel₀ _ hS.ne']
  have := mul_le_mul_of_nonneg_right hc hS.le
  linarith
theorem x_in (fit : Inputs θ w w) (k : Fin 11) (s : Bool) : |seamPoint θ w (adjacent k)-(Xp k).v/S| ≤ (xst (LedgerGrid.sideCell k s):ℝ)/S := by
  let z : ℝ := if s then -1 else 1
  have hz : z = -1 ∨ z = 1 := by unfold z; split <;> simp
  have he : pointW (displaced θ w) (LedgerGrid.sideCell k s) z = seamPoint θ w (adjacent k) := by
    cases s <;> norm_num [z,LedgerGrid.sideCell,point_combo,seamPoint]; (try rfl)
  have h := (fit.point (LedgerGrid.sideCell k s) z (hz.imp_right Or.inl)).1
  have h₁ : sourceX (LedgerGrid.sideCell k s) z = _ := (LedgerGrid.edge_codes k s).1
  rw [he,h₁] at h
  refine le_trans ?_ (capX _)
  exact (abs_sub_le _ _ _).trans (add_le_add h.le (X_ok k))
theorem radD_ok (i : Fin 13) (s : ℕ) (k : Fin 11) : (radD i s k:ℝ)/(KK k*rad0) = 0.04*((sgt i:ℝ)/S)+0.065*((saN i s k:ℝ)/(3125*S*2^184*2^100)) := by
  have hD := Dr_pos k
  have hS := S_pos
  unfold radD KK; push_cast [Nat.mul_eq,Nat.add_eq]; rw [rad0_r,D4_r,T64_r,show (DD k:ℝ) = Dr k from rfl]
  generalize Dr k = D at hD ⊢
  generalize (S:ℝ) = S' at hS ⊢
  field_simp; (try ring)
theorem seam_ok (fit : Inputs θ w w) (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ i, |w i| ≤ 0.002) (k l : Fin 11) :
    |rawSeamColumn θ w k l*2^112-(SZp k l).v| ≤ (SRa (11*k+l):ℝ) := by
  obtain ⟨a₁,a₂⟩ := Ad_chk k
  have h := cs_all k l
  unfold chkSm at h
  rw [bnd_eq,bnd_eq,bnd_eq,bnd_eq] at h
  unfold Vs at h
  rw [sumK_eq,sumK_eq,fp_eq,fp_eq,← a₂,← a₁] at h
  change Nat.add (nearN (psc _ _) (psc _ (pad2 (pad2 (Bs (adjacent k).castSucc 0 k l (VP (adjacent k).castSucc 0 l)) (png (Bs (adjacent k).succ 1 k l (VP (adjacent k).succ 1 l)))) _)) _) _ = 0 at h
  rw [Nat.add_eq,Nat.add_eq_zero] at h
  obtain ⟨h₁,h₂⟩ := h
  have h₁ := nearN_ok h₁
  have h₂ : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_eq_zero_iff_le.mp h₂)
  have hS := S_pos
  have hD := Dr_pos l
  have hn := LN_pos l
  have eD : (Dl2 l:ℝ) = KK l*LNt l := by unfold Dl2 KK; push_cast [Nat.mul_eq,D4_r,T64_r]; rw [show (DD l:ℝ) = Dr l from rfl]; ring
  have hx₀ := x_in fit k false
  have hx₁ := x_in fit k true
  have u₀ : |raised θ w (adjacent k).castSucc (seamPoint θ w (adjacent k))-Cr (adjacent k).castSucc-eS (adjacent k).castSucc 0| ≤ σr (adjacent k).castSucc := by
    have := UR_ok fit (adjacent k).castSucc; unfold UR at this; rw [end_R] at this; exact this
  have u₁ : |raised θ w (adjacent k).succ (seamPoint θ w (adjacent k))-Cr (adjacent k).succ-eS (adjacent k).succ 1| ≤ σr (adjacent k).succ := by
    have := UL_ok fit (adjacent k).succ; unfold UL at this; rw [end_L] at this; exact this
  have tri {a c e s : ℝ} (g₁ : |a-c-e| ≤ s) (g₂ : |e|+s ≤ 0.1375) : |a-c| ≤ 0.1375 := by
    rw [show a-c = (a-c-e)+e by ring]; exact (abs_add_le _ _).trans (by linarith)
  have u₀' := tri u₀ (e_ok (adjacent k).castSucc).2
  have u₁' := tri u₁ (e_ok (adjacent k).succ).1
  have B₀ := side_ok' fit (adjacent k).castSucc 0 l k u₀ u₀' hx₀
  have B₁ := side_ok' fit (adjacent k).succ 1 l k u₁ u₁' hx₁
  have s₀ := slope_ok' fit (adjacent k).castSucc 0 k u₀ u₀' hx₀
  have s₁ := slope_ok' fit (adjacent k).succ 1 k u₁ u₁' hx₁
  have dv (i : Fin 13) (he : edgeOf θ w i (seamPoint θ w (adjacent k))) : |deriv (realSignal θ i) (seamPoint θ w (adjacent k))| ≤ 0.065 :=
    (extension_slope ht hw (edge_node ht hw he).1).le
  have d₀ := dv (adjacent k).castSucc (Or.inr rfl)
  have d₁ := dv (adjacent k).succ (Or.inl rfl)
  have eq' : (eqN k l:ℝ) = if k = l then 1 else 0 := by
    rw [eqN_r]; by_cases hkl : k = l
    · rw [if_pos hkl,if_pos (by rw [hkl])]
    · rw [if_neg hkl,if_neg (fun h => hkl (Fin.ext h))]
  refine fin_seam (l:=lam l) (n:=LNt l) (T80:=2^80) (P:=2^112) (K:=KK l) (R0:=rad0) (q:=(eqN k l:ℝ)) (d:=rawSeamDelta θ w (adjacent k))
    (A:=2^184*Dr l*2^64*((Aus (adjacent k).succ 1).v-(Aus (adjacent k).castSucc 0).v)) (R₂:=(radD (adjacent k).castSucc 0 k:ℝ)+radD (adjacent k).succ 1 k)
    (lam_real l) hn (by positivity) (KK_pos l) (by rw [rad0_r]; positivity) (by positivity) ?_ B₀ B₁ (Nat.cast_nonneg _) ?_ ?_ ?_
  · unfold rawSeamColumn rawSeamB; rw [eq',mul_add,mul_sub]; congr 1
    by_cases hkl : k = l
    · rw [if_pos hkl.symm,if_pos hkl,hkl,one_mul,mul_div_cancel₀ _ (lam_pos l).ne']
    · rw [if_neg (fun h => hkl h.symm),if_neg hkl]; ring
  · intro hq
    have hkl : k = l := by by_contra hc; exact hq (by rw [eq',if_neg hc])
    rw [← hkl,add_div,radD_ok,radD_ok]
    have hD := Dr_pos k
    have e₁ : 2^184*Dr k*2^64*((Aus (adjacent k).succ 1).v-(Aus (adjacent k).castSucc 0).v)/KK k =
        0.04*((Cr (adjacent k).succ+eS (adjacent k).succ 1)-(Cr (adjacent k).castSucc+eS (adjacent k).castSucc 0)) := by
      rw [Aus_v,Aus_v]; unfold KK
      generalize (Cr (adjacent k).succ+eS (adjacent k).succ 1) = z
      generalize (Cr (adjacent k).castSucc+eS (adjacent k).castSucc 0) = z'
      generalize (S:ℝ) = S' at hS ⊢
      field_simp; (try ring)
    rw [e₁]; unfold rawSeamDelta
    have m₀ := mul_le_mul s₀ d₀ (abs_nonneg _) ((abs_nonneg _).trans s₀)
    have m₁ := mul_le_mul s₁ d₁ (abs_nonneg _) ((abs_nonneg _).trans s₁)
    rw [← abs_mul] at m₀ m₁
    have u₀ : |_| ≤ (sgt (adjacent k).castSucc:ℝ)/S := u₀
    have u₁ : |_| ≤ (sgt (adjacent k).succ:ℝ)/S := u₁
    rw [abs_le] at m₀ m₁ u₀ u₁ ⊢
    simp only [Fin.val_zero,Fin.val_one] at m₀ m₁ ⊢
    constructor <;> linarith [m₀.1,m₀.2,m₁.1,m₁.2,u₀.1,u₀.2,u₁.1,u₁.2]
  · rw [psc_v,psc_v,pad2_v,pad2_v,png_v,psc_v,pad2_v,png_v] at h₁
    push_cast [Nat.mul_eq,D4_r,T64_r] at h₁
    rw [eD,show (PU:ℝ) = 2^112 by norm_num [PU],show (T80:ℝ) = 2^80 by norm_num [T80],show (DD l:ℝ) = Dr l from rfl] at h₁
    refine le_trans (le_of_eq ?_) h₁
    congr 1; simp only [Fin.val_zero,Fin.val_one]; ring
  · push_cast [Nat.mul_eq,Nat.add_eq] at h₂
    rw [eD,show (PU:ℝ) = 2^112 by norm_num [PU],show (T80:ℝ) = 2^80 by norm_num [T80]] at h₂
    refine le_trans (le_of_eq ?_) (h₂.trans (le_of_eq ?_))
    · simp only [Fin.val_zero,Fin.val_one] <;> ring
    · ring
end Wits.Gaussian.V14.Red.EP
end
end

/- Source module: EQz_T -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, last part: the uniform cover and the links to the later proof. -/
open Set MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Inward.Reach Inward.Reach.Joint Reference
variable {θ : ℝ} {v w : Fin 14 → ℝ}
theorem matrix_unit : ((matrixUnit:ℕ):ℝ) = 2^112 := uM
theorem bounds_of {Z z0 r : ℕ} {x : ℝ} (h : |x-((Z:ℝ)-z0)| ≤ r) : bounds ⟨Z,z0+r,Z+r,z0⟩ x := by
  rw [abs_le] at h
  simp only [bounds,below,above]; push_cast
  constructor <;> linarith [h.1,h.2]
theorem raw_cover (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ i, |w i| ≤ 0.002) (ev : NodeBudget.Inputs θ v w) (ew : NodeBudget.Inputs θ w w) : RawCover θ v w pc := by
  constructor
  · intro i j l
    rw [matrix_unit]
    exact bounds_of (node_ok ew ev i j l)
  · intro k l
    rw [matrix_unit]
    exact bounds_of (seam_ok ew ht hw k l)
/-- replaces Numeric.cover for the certificate EndpointTests centered candidate -/
theorem columns (b : Box θ v) (av : NodeBudget.Admissible v) : ColumnTests θ v := by
  intro x hx a ha
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hx.2⟩
  exact ⟨pc.padded,(raw_cover b.small (along_small b.smallV ha') (NodeBudget.path_inputs b av hx ha') (NodeBudget.path_inputs b av ha' ha')).pad,ledger⟩
theorem nodes (b : Box θ v) (av : NodeBudget.Admissible v) : allInclusions θ v :=
  inclusions_of_columns b.small b.smallV b.pin (columns b av)
/-- takes the place of AllRows.complete_numeric.earlier -/
theorem earlier {T : ℝ → ℝ} {d : Fin 14 → ℝ} {u : Bool → ℝ} (ht : T ∈ classical.canonical) (e : Inward.Reach.Joint.Earlier T θ d u) :
    allInclusions θ (moves θ d) := by
  obtain ⟨b,r⟩ := NodeBudget.input_of_earlier e ht
  exact nodes b r
open Inward.Jumps in
/-- takes the place of AllRows.prior_from_rows -/
theorem prior_from_rows (h : PriorGeometryAndRows) : PriorCover := by
  intro S hs
  obtain ⟨T,ht,he,θ,c,u,a,m,f,g⟩ := h S hs
  exact ⟨T,ht,he,θ,c,u,a,m,earlier ht a,f,g⟩
end Wits.Gaussian.V14.Red.EP
end
end

/- Source module: ClmSharp_S -/
@[expose] public section

/-! Consequences of Theorem 6.1. Everything here starts from `PriorGeometryAndRows`, the conclusion
of `geometry_from_tables`, or from `Body S h`, which is the conclusion of `sharp_from_tables` word by word.
E.30 (corollary new:actualtest), the diameter paragraph after Theorem 6.1, and the jump count on the closed interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Claims
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open V13.FixedPath SplitTotals
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option autoImplicit false
set_option Elab.async false
variable {S h S' h' U : ℝ → ℝ} {d : Fin 12 → ℝ}

/-- The conclusion of `sharp_from_tables`. -/
def Body (S h : ℝ → ℝ) : Prop :=
    (∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ (∃ d, ClosedSix U d) ∧
      ∀ s, Set.ncard {x : ℝ | mirror s x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = 6) ∧
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    Admissible classical.source I94 h ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (S w.1+w.2)) < 1.32e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (I94 w.1+w.2)) < 1.34e-7 ∧
    classical.act I94 (classical.fit I94) S h < 1.32e-4 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 ∧
    ⌊classical.optimum*10^24+1/2⌋ = 166922310095540647682618 ∧
    |classical.optimum-0.166922310095540647682618| < 5e-25

/-- Theorem 6.1 for every optimal pair. -/
def Sharp : Prop := ∀ S h, Admissible classical.source S h → classical.cost S h = classical.optimum → Body S h

theorem sharp_of_prior (g : PriorGeometryAndRows) : Sharp := fun _ _ hs hp =>
  p_all_comparisons sharp_facts sharp_anchor.2
    (Wits.Gaussian.V14.Red.EP.prior_from_rows g) sharp_anchor.1 hs hp

/-! ### E.30 -/

/-- The cost of a fixed measurable signal is the same for every optimal receiver of `S`. -/
theorem cost_receiver {V : ℝ → ℝ} (hv : Measurable V)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    classical.cost V h = classical.cost V (classical.fit S) :=
  same_cost (same_of_ae (μ:=classical.source) hv hs.recv hv
    (fitted_admissible classical.source_moment.1 hs).recv .rfl (arbitrary_receiver hs hp).2.1) _

/-! ### The diameter of the set of optimal pairs -/

/-! ### Exactly twelve jumps on the closed interval -/

/-- Everything about the jumps on `[-49.4,49.4]`: none at 0 and at the two endpoints, six on each side, twelve in all.
`signedCut d s i` is the i-th jump on side `s`, counted from the origin. -/
structure TwelveJumps (U : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop where
  zero : (0:ℝ) ∉ Gain.jumps U
  left_end : (-49.4:ℝ) ∉ Gain.jumps U
  right_end : (49.4:ℝ) ∉ Gain.jumps U
  positive : {x | x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = range (signedCut d true)
  negative : {x | x ∈ Gain.jumps U ∧ x ∈ Ico (-49.4:ℝ) 0} = range (signedCut d false)
  six_right : Set.ncard {x | x ∈ Gain.jumps U ∧ x ∈ Icc (0:ℝ) 49.4} = 6
  six_left : Set.ncard {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 0} = 6
  finite : {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 49.4}.Finite
  twelve : Set.ncard {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 49.4} = 12

theorem twelve_of_closed (hc : ClosedSix U d) : TwelveJumps U d := by
  obtain ⟨⟨hr,h₀,_⟩,hx⟩ := hc
  have hin (s : Bool) (i : Fin 6) : 0 < location d s i ∧ location d s i < 49.4 :=
    ⟨((hr s).2.2 i).1,((hr s).2.2 i).2.1⟩
  have hedge (s : Bool) : mirror s 49.4 ∉ Gain.jumps U := by
    intro hj
    obtain ⟨i,hi⟩ := (hx s 49.4).mp ⟨hj,by norm_num,le_rfl⟩
    exact (hin s i).2.ne hi
  have hl : (-49.4:ℝ) ∉ Gain.jumps U := hedge false
  have hr' : (49.4:ℝ) ∉ Gain.jumps U := hedge true
  have hp : {x | x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = range (signedCut d true) := by
    ext x
    exact hx true x
  have hn : {x | x ∈ Gain.jumps U ∧ x ∈ Ico (-49.4:ℝ) 0} = range (signedCut d false) := by
    ext x
    have h := hx false (-x)
    simp only [mirror,Bool.false_eq_true,if_false,neg_neg] at h
    constructor
    · rintro ⟨hj,h₁,h₂⟩
      obtain ⟨i,hi⟩ := h.mp ⟨hj,by linarith only [h₂],by linarith only [h₁]⟩
      exact ⟨i,by simp only [signedCut,mirror,Bool.false_eq_true,if_false,hi,neg_neg]⟩
    rintro ⟨i,hi⟩
    have hi' : location d false i = -x := by
      rw [← hi]
      simp only [signedCut,mirror,Bool.false_eq_true,if_false,neg_neg]
    obtain ⟨hj,h₁,h₂⟩ := h.mpr ⟨i,hi'⟩
    exact ⟨hj,by linarith only [h₂],by linarith only [h₁]⟩
  have hinj (s : Bool) : Function.Injective (signedCut d s) := by
    intro i j hij
    apply (hr s).1.injective
    cases s
    · exact neg_injective hij
    exact hij
  have hcard (s : Bool) : Set.ncard (range (signedCut d s)) = 6 := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ (hinj s),Set.ncard_univ]
    simp
  have hR : {x | x ∈ Gain.jumps U ∧ x ∈ Icc (0:ℝ) 49.4} = range (signedCut d true) := by
    rw [← hp]
    ext x
    refine ⟨fun h => ⟨h.1,lt_of_le_of_ne h.2.1 ?_,h.2.2⟩,fun h => ⟨h.1,h.2.1.le,h.2.2⟩⟩
    rintro rfl
    exact h₀ h.1
  have hL : {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 0} = range (signedCut d false) := by
    rw [← hn]
    ext x
    refine ⟨fun h => ⟨h.1,h.2.1,lt_of_le_of_ne h.2.2 ?_⟩,fun h => ⟨h.1,h.2.1,h.2.2.le⟩⟩
    rintro rfl
    exact h₀ h.1
  have hall : {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 49.4} =
      range (signedCut d false) ∪ range (signedCut d true) := by
    rw [← hL,← hR]
    ext x
    constructor
    · rintro ⟨hj,h₁,h₂⟩
      rcases le_total x 0 with h|h
      · exact Or.inl ⟨hj,h₁,h⟩
      exact Or.inr ⟨hj,h,h₂⟩
    rintro (⟨hj,h₁,h₂⟩|⟨hj,h₁,h₂⟩)
    · exact ⟨hj,h₁,h₂.trans (by norm_num)⟩
    exact ⟨hj,le_trans (by norm_num) h₁,h₂⟩
  have hdis : Disjoint (range (signedCut d false)) (range (signedCut d true)) := by
    rw [← hp,← hn,Set.disjoint_left]
    rintro x ⟨_,_,h₁⟩ ⟨_,h₂,_⟩
    exact lt_asymm h₁ h₂
  refine ⟨h₀,hl,hr',hp,hn,by rw [hR,hcard],by rw [hL,hcard],?_,?_⟩
  · rw [hall]
    exact (finite_range _).union (finite_range _)
  rw [hall,Set.ncard_union_eq hdis (finite_range _) (finite_range _),hcard,hcard]

/-- Every optimal signal has exactly one right-continuous canonical representative, and it has exactly twelve jumps on
the closed interval, six on each side of 0, none at 0 and none at the endpoints. -/
theorem twelve_from_sharp (g : Sharp)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃! U, (U ∈ classical.canonical ∧ S =ᵐ[classical.source] U) ∧ ∃ d, ClosedSix U d ∧ TwelveJumps U d := by
  obtain ⟨⟨U,hu,he,⟨d,hd⟩,_⟩,_⟩ := g _ _ hs hp
  refine ⟨U,⟨⟨hu,he⟩,d,hd,twelve_of_closed hd⟩,?_⟩
  rintro V ⟨⟨hv,he'⟩,_⟩
  exact canonical_identical hv hu (he'.symm.trans he)

/-- The same for each canonical signal itself. -/
theorem twelve_canonical (g : Sharp) (hu : U ∈ classical.canonical) :
    ∃ d, ClosedSix U d ∧ TwelveJumps U d := by
  obtain ⟨V,⟨⟨hv,he⟩,d,hd⟩,_⟩ := twelve_from_sharp g hu.1 hu.2.1
  rw [canonical_identical hu hv he]
  exact ⟨d,hd⟩

theorem twelve_from_prior (g : PriorGeometryAndRows)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃! U, (U ∈ classical.canonical ∧ S =ᵐ[classical.source] U) ∧ ∃ d, ClosedSix U d ∧ TwelveJumps U d :=
  twelve_from_sharp (sharp_of_prior g) hs hp

end Wits.Gaussian.V14.Inward.Jumps.Claims
end
end

/- Source module: CP48FinalPrior_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open Inward.Jumps V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Debit Outer.Rows.Thirteen SplitTotals
open Phase.Hessian Phase.Hessian.Tight
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000
set_option Elab.async false
theorem rows_iff_geometry :
    PriorGeometryAndRows ↔
      ∀ S ∈ classical.canonical, ∃ T ∈ classical.canonical,
        (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
          ∃ θ c u, Earlier T θ c u ∧ Middle T c := by
  constructor
  · intro h S hs
    obtain ⟨T,ht,hf,θ,c,u,a,m,_⟩ := h S hs
    exact ⟨T,ht,hf,θ,c,u,a,m⟩
  intro h
  refine rows_of_local (fun S hs => ?_)
  obtain ⟨T,ht,hf,θ,c,u,a,m⟩ := h S hs
  exact ⟨T,ht,hf,θ,c,u,exits_checked ht a m⟩


variable (h : Orientations classical)
  (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
  (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
  (hj : benchmark - Rule.centralOpt < 4.32112013e-23)
  (hp : PanelPrice)
include h hc he hj hp

theorem physical_prices {T : ℝ → ℝ} {θ : ℝ} (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (d : Comparisons T θ (grid ht θ)) :
    (radius T θ (moves θ (grid ht θ)) ≤ 4.276e-11 → TwoPass.comparisons T row1) ∧
    (radius T θ (moves θ (grid ht θ)) ≤ 3.263e-12 → TwoPass.comparisons T row2) := by
  obtain ⟨a,m⟩ := earlier_middle h hc he hj hp ht ho d
  exact listed_at_entry ht (exits_checked ht a m)

theorem geometry_no_ray_tests
    (d : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Comparisons T θ (grid ht θ)) :
    PriorGeometryAndRows :=
  geometry_rows_from_comparisons h hc he hj hp d
    (fun T ht θ ho => physical_prices h hc he hj hp ht ho (d T ht θ ho))



end Wits.Gaussian.V14.InnerPaper.Near
end
end

/- Source module: ClmReach_S -/
@[expose] public section

/-! Proposition E.22 (ph6:reach) for every optimal pair.
`AllComparisons` is the statement proved inside `geometry_from_tables`: for every canonical optimum and every nearest switch
`θ ≥ 0`, the numerical comparisons hold on the grid of its CONSECUTIVE switches with number seven equal to `θ`.
`geometry_of_all` recovers `PriorGeometryAndRows`, so `AllComparisons` is the only fact that remains to be supplied. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Claims
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 V13.FixedPath SplitTotals
open InnerPaper.Near Phase.Hessian Phase.Hessian.Tight
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option autoImplicit false
set_option Elab.async false
variable {S h T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

def AllComparisons : Prop := ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
  InnerPaper.Near.Comparisons T θ (grid ht θ)

def turns := Wits.Gaussian.V14.Inward.Reach.Joint.CutData.orientations_of_passages
  Wits.Gaussian.V14.Staircase.Central77.all_passages103

theorem geometry_of_all (d : AllComparisons) : PriorGeometryAndRows :=
  geometry_no_ray_tests turns Wits.Gaussian.V14.Staircase.Central77.canonical_main
    Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93.later132 sharp_anchor.2 sharp_panel d

theorem entry_of_all (d : AllComparisons) (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Earlier T θ (grid ht θ) (rayEnd T (grid ht θ)) ∧ Middle T (grid ht θ) :=
  earlier_middle turns Wits.Gaussian.V14.Staircase.Central77.canonical_main
    Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93.later132 sharp_anchor.2 sharp_panel ht ho (d T ht θ ho)

/-- The nominal polynomial of the local thirteen-cell family on cell `i`, at the same physical source value `x`. -/
def nominalPoly (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  Outer.Rows.Thirteen.localPoly Outer.Local13.cells (Outer.Local13.argument θ) (refcut θ) i x

/-- Every clause of proposition E.22 for the signal `T`, the switch `θ` and the cuts `c`.
`c 1, …, c 12` are the switches in source order, `c 0` and `c 13` the ends of the interval. -/
structure Reached (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  phase : |θ-3.29462462351828166| < 3.45e-8
  ends : c 0 = -49.4 ∧ c 13 = 49.4
  anchor : c 7 = θ
  increasing : StrictMono c
  switches : ∀ x ∈ Icc (-49.4:ℝ) 49.4, x ∈ Gain.jumps T ↔ ∃ i : Fin 14, 0 < i.val ∧ i.val < 13 ∧ x = c i
  shifts : ∀ i, |c i-refcut θ i| < 0.00189
  sixth : c 12 ∈ Ioo (40.369:ℝ) 40.382 ∧ -c 1 ∈ Ioo (40.369:ℝ) 40.382
  rightTrace : Tendsto T (𝓝[>] (c 12)) (𝓝 (T (c 12))) ∧ T (c 12) ∈ Ioo (44.49:ℝ) 44.66
  leftTrace : Tendsto T (𝓝[<] (c 1)) (𝓝 (leftSignal T (c 1))) ∧ -leftSignal T (c 1) ∈ Ioo (44.49:ℝ) 44.66
  rightRay : ∀ x ∈ Ioc (c 12) 48.5, T x ∈ Ioo (44.49:ℝ) 45.20
  leftRay : ∀ x ∈ Ico (-48.5) (c 1), -T x ∈ Ioo (44.49:ℝ) 45.20
  interior : Real.sqrt (∫ x in Ioc (c 1) (c 12), (T x-Outer.Debit.continued θ c x)^2 ∂classical.source) < 3.65e-10
  cells : ∀ i : Fin 13, ∀ x ∈ Ioc (c i.castSucc) (c i.succ), Outer.Debit.continued θ c x = nominalPoly θ i x
  rightEnd : Real.sqrt (∫ x in Ioc (c 12) 48.5, (T x-nominalPoly θ 12 x)^2 ∂classical.source) < 1.70e-10
  leftEnd : Real.sqrt (∫ x in Ico (-48.5) (c 1), (T x-nominalPoly θ 0 x)^2 ∂classical.source) < 1.70e-10

theorem cuts_of_moved (hθ : |θ-Outer.Debit.phase| ≤ 0.00026) (hc : Moved c (refcut θ)) : Cuts c :=
  (Outer.Local13.family (small_argument (hθ.trans (by norm_num)))).cuts c hc

theorem mono_of_cuts (hc : Cuts c) : StrictMono c :=
  Fin.strictMono_iff_lt_succ.mpr fun j => by linarith [cell_length hc j]

theorem cell_formula (hθ : |θ-Outer.Debit.phase| ≤ 0.00026) (hc : Moved c (refcut θ)) (i : Fin 13) {x : ℝ}
    (hx : x ∈ Ioc (c i.castSucc) (c i.succ)) : Outer.Debit.continued θ c x = nominalPoly θ i x := by
  have hh := cuts_of_moved hθ hc
  rw [Outer.Debit.continued,correction_eq hh hx,anchorSignal,piecewise_eq hh hx,add_sub_cancel_right]
  rfl

/-- The end value of the entry data is the outward right trace of the signal at the sixth switch. -/
theorem trace_value (ht : T ∈ classical.canonical) (a : Earlier T θ c u) (s : Bool) :
    u s = sideLaw s T (position s c) := by
  let b := a.region ht
  obtain ⟨hi,_⟩ := b.terminal s
  obtain ⟨hv,_⟩ := side_valid ht s
  have ho := (Remote.canonical_policy hv).opt
  rw [side_fit ht s] at ho
  have hr := (b.ray s).opt
  apply le_antisymm
  · apply ge_of_tendsto (hv.2.2 (position s c))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ordered classical.Kpos hy hi.first (ho y)
  have hl : Tendsto (fun y => u s+0.074*(y-position s c)) (𝓝[>] (position s c)) (𝓝 (u s)) := by
    have : ContinuousAt (fun y => u s+0.074*(y-position s c)) (position s c) := by fun_prop
    simpa only [sub_self,mul_zero,add_zero] using this.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT (by linarith : position s c < position s c+3.25)] with y hy
  exact (ordered classical.Kpos hy.1 (ho _) (hr y)).trans (hi.near y hy)

theorem reflected_integral (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in Ico (-b) (-a), f (-x) ∂classical.source = ∫ x in Ioc a b, f x ∂classical.source := by
  have hm : MeasurePreserving (fun x : ℝ => -x) classical.source classical.source :=
    ⟨measurable_neg,Remote.reflect_map _⟩
  have he := hm.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioc a b)
  rw [← he]
  congr 2
  ext x
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> simp only at * <;> linarith

/-- E.22 for any entry data at the actual switches. -/
theorem reached_of_entry (ht : T ∈ classical.canonical) (a : Earlier T θ c u) (m : Middle T c) :
    Reached T θ c := by
  obtain ⟨g,hp,hs,hin,hr⟩ := from_region (a.region ht) m a.bound47 a.bound485
  have d := exits_checked ht a m
  have w : Joint.Comparisons T θ c u :=
    ⟨d,Wits.Gaussian.V14.Red.EP.earlier ht a,(listed_at_entry ht d).1,(listed_at_entry ht d).2⟩
  obtain ⟨_,_,hθ,hv,_⟩ := p_single_v14 sharp_facts sharp_anchor.2 ht (Joint.witness w ht)
  have hc := Packet.exact_six ht d hθ hv
  have hj := twelve_of_closed hc
  have hm := mono_of_cuts (cuts_of_moved a.phaseBox a.layout)
  have hs' (s : Bool) (i : Fin 6) :
      signedCut (Arc.offset θ (moves θ c)) s i = c (Arc.rank (key s i)) := by
    rw [signed_exact,reroute]
  have h12 := hr true
  have h1 := hr false
  have e12 := trace_value ht a true
  have e1 := trace_value ht a false
  have hlt := mono_choice classical.Kpos (Remote.canonical_policy ht).opt
  have hed := edges (θ:=θ) (a.phaseBox.trans (by norm_num))
  refine ⟨hp,⟨a.layout.1,a.layout.2.1⟩,?_,hm,?_,hs,⟨h12.1,h1.1⟩,⟨ht.2.2 _,?_⟩,⟨hlt.tendsto_nhdsLT _,?_⟩,h12.2.2.1,
    ?_,hin,fun i x hx => cell_formula a.phaseBox a.layout i hx,?_,?_⟩
  · have h7 := a.layout.2.2 7
    rw [show displacement 7 = 0 by rfl] at h7
    have h0 : c 7-refcut θ 7 = 0 := abs_nonpos_iff.mp (h7.trans (by norm_num [Outer.Rows.coord]))
    rw [cuts_eq,(anchored_switches θ).2.2] at h0
    linarith only [h0]
  · intro x hx
    constructor
    · intro hh
      rcases lt_trichotomy x 0 with h0|h0|h0
      · obtain ⟨i,hi⟩ : x ∈ range (signedCut (Arc.offset θ (moves θ c)) false) := by
          rw [← hj.negative]
          exact ⟨hh,hx.1,h0⟩
        refine ⟨Arc.rank (key false i),?_,?_,by rw [← hi,hs']⟩
        · exact (by decide : ∀ i : Fin 6, 0 < (Arc.rank (key false i)).val) i
        exact (by decide : ∀ i : Fin 6, (Arc.rank (key false i)).val < 13) i
      · exact (hj.zero (h0 ▸ hh)).elim
      obtain ⟨i,hi⟩ : x ∈ range (signedCut (Arc.offset θ (moves θ c)) true) := by
        rw [← hj.positive]
        exact ⟨hh,h0,hx.2⟩
      refine ⟨Arc.rank (key true i),?_,?_,by rw [← hi,hs']⟩
      · exact (by decide : ∀ i : Fin 6, 0 < (Arc.rank (key true i)).val) i
      exact (by decide : ∀ i : Fin 6, (Arc.rank (key true i)).val < 13) i
    rintro ⟨i,h0,h13,rfl⟩
    obtain ⟨k,rfl⟩ := Arc.inner_rank i (by rintro rfl; exact absurd h0 (by decide))
      (by rintro rfl; exact absurd h13 (by decide))
    obtain ⟨s,j,rfl⟩ : ∃ s j, key s j = k := ⟨_,_,key_round k⟩
    rw [← hs']
    cases s
    · have : signedCut (Arc.offset θ (moves θ c)) false j ∈
          {x | x ∈ Gain.jumps T ∧ x ∈ Ico (-49.4:ℝ) 0} := by rw [hj.negative]; exact ⟨j,rfl⟩
      exact this.1
    have : signedCut (Arc.offset θ (moves θ c)) true j ∈
        {x | x ∈ Gain.jumps T ∧ x ∈ Ioc (0:ℝ) 49.4} := by rw [hj.positive]; exact ⟨j,rfl⟩
    exact this.1
  · have := h12.2.1
    rwa [e12] at this
  · have := h1.2.1
    rw [e1] at this
    change -leftSignal T (- -c 1) ∈ _ at this
    rwa [neg_neg] at this
  · intro x hx
    have := h1.2.2.1 (-x) ⟨neg_lt_neg hx.2,by linarith only [hx.1]⟩
    change -T (- -x) ∈ _ at this
    rwa [neg_neg] at this
  · have := h12.2.2.2
    unfold lastError at this
    simp only [fun x => (hed x).2] at this
    exact this
  have := h1.2.2.2
  unfold lastError at this
  rw [← reflected_integral] at this
  simp only [fun x => (hed x).1,neg_neg] at this
  have hq : ∀ x : ℝ, (orient false T (-x) - -nominalPoly θ 0 x)^2 = (T x-nominalPoly θ 0 x)^2 := by
    intro x
    change (-T (- -x) - -nominalPoly θ 0 x)^2 = _
    rw [neg_neg]
    ring
  change Real.sqrt (∫ x in Ico (-48.5) (- -c 1), (orient false T (-x) - -nominalPoly θ 0 x)^2
    ∂classical.source) < _ at this
  simp only [hq,neg_neg] at this
  exact this

/-- E.22 with the printed normalization: for every canonical optimum and every nearest switch `θ ≥ 0`. -/
theorem reached_oriented (d : AllComparisons) (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Reached T θ (grid ht θ) :=
  reached_of_entry ht (entry_of_all d ht ho).1 (entry_of_all d ht ho).2

/-- Proposition E.22 for every optimal pair, after the reflection that makes a nearest switch nonnegative. -/
theorem E22_from_all (d : AllComparisons)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
      ∃ θ, nearest T θ ∧ 0 ≤ θ ∧ ∃ c, Reached T θ c := by
  obtain ⟨⟨U,hu,he,_⟩,_⟩ := sharp_of_prior (geometry_of_all d) _ _ hs hp
  obtain ⟨T,ht,hf,θ,ho⟩ := choose_side hu
  exact ⟨T,ht,hf.imp he.trans he.trans,θ,ho.1,ho.2.1,_,reached_oriented d ht ho⟩

/-- The same clauses from `PriorGeometryAndRows` alone. `θ` is then the seventh cut `c 7`, one of the switches; that it is a
nearest one is not part of `PriorGeometryAndRows`. -/
theorem E22_from_prior (g : PriorGeometryAndRows)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
      ∃ θ c, Reached T θ c := by
  obtain ⟨⟨U,hu,he,_⟩,_⟩ := sharp_of_prior g _ _ hs hp
  obtain ⟨T,ht,hf,θ,c,u,a,m,_⟩ := g U hu
  exact ⟨T,ht,hf.imp he.trans he.trans,θ,c,reached_of_entry ht a m⟩

end Wits.Gaussian.V14.Inward.Jumps.Claims
end
end

/- Source module: V14BridgeRefinedWidth -/
@[expose] public section

/- Work directly with the displacements after the two-step estimate.
   The original printed ceilings in SixStripDensity are left untouched. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
variable {θ : ℝ} {v : Fin 14 → ℝ} {W : ℝ}

theorem speed_at_phase {θ : ℝ} (ht : |θ-pinned| ≤ 9.685e-10) (k : Fin 12) :
    |phaseCut θ (rank k)-cutRef (rank k)| ≤
    (speedCap (level k):ℝ)/100000*9.685e-10 := by
  let c := arcColumns (initial (rank k))
  have hs : (moment2 c:ℝ)*250*100000 ≤ (speedCap (level k):ℝ)*arcScale := by
    exact_mod_cast speed_data k
  have hp : |phaseVar θ| ≤ 250*9.685e-10 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
    linarith
  rw [←switch_zero,phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  refine (slope_estimate c (hp.trans (by norm_num))).trans ?_
  rw [div_le_iff₀ arith_scale]
  linarith only [hs,mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ moment2 c by positivity)]



def reduced : Fin 6 → ℝ := ![9.8e-10,1.018e-9,1.19e-9,3.98e-9,2.32e-7,1.01e-4]
def driftReduced (i : Fin 6) := driftCap i - 5e-11

theorem phase_saving (i : Fin 6) :
    5e-11 + (speedCap i:ℝ)/100000*9.685e-10 ≤ (speedCap i:ℝ)/100000*1.02e-9 := by
  fin_cases i <;> norm_num [speedCap,Matrix.cons_val]

theorem reduced_drift (ht : |θ-pinned| ≤ 9.685e-10) (k : Fin 12) :
    |phaseCut θ (rank k)-center k| ≤ driftReduced (level k) := by
  apply (abs_sub_le _ (cutRef (rank k)) _).trans
  unfold driftReduced
  linarith only [speed_at_phase ht k,center_data k,phase_saving (level k)]

theorem reduced_budget (i : Fin 6) :
    0 < 0.999 * lowD i ∧ 0 < reduced i ∧ driftReduced i ≤ reduced i ∧
    (2.344e-12:ℝ)^2 ≤ (0.999 * lowD i) * (reduced i - driftReduced i)^2 ∧
    reduced i ≤ width i := by
  fin_cases i <;> norm_num [lowD,driftReduced,driftCap,reduced,width,Matrix.cons_val]

def precise (d : Fin 12 → ℝ) := ∀ i, |d i| ≤ reduced (level i)
theorem precise.narrower {d : Fin 12 → ℝ} (hp : precise d) : narrow d :=
  fun i => (hp i).trans (reduced_budget _).2.2.2.2

theorem reduced_for_phase (ht : |θ-pinned| ≤ 9.685e-10)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) : precise (offset θ v) := by
  intro k
  obtain ⟨hl,_,hn,hw,_⟩ := reduced_budget (level k)
  have h₁ := mul_le_mul_of_nonneg_right (lower_at_cut (ht.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)) k) (sq_nonneg (v (rank k)))
  have h₂ : Vcost θ v ^ 2 ≤ (2.344e-12:ℝ)^2 := by
    unfold Fine.size at hs
    exact (le_add_of_nonneg_right (sq_nonneg W)).trans (Real.sqrt_le_iff.mp hs).2
  have h₃ := le_of_mul_le_mul_left (h₁.trans ((one_cut θ v k).trans (h₂.trans hw))) hl
  have h₄ := le_of_sq_le_sq (by rwa [sq_abs] : |v (rank k)|^2 ≤
    (reduced (level k)-driftReduced (level k))^2) (sub_nonneg.mpr hn)
  rw [offset,displaced,add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [reduced_drift ht k,h₄])


def reducedBill (j : ℕ) := 2 * ∑ i : Fin 6, highD i * (reduced i)^(j+1)
theorem small_bill :
    reducedBill 0 < 1.497e-10 ∧ reducedBill 1 < 1.478e-19 ∧ reducedBill 2 < 1.313e-27 := by
  norm_num [reducedBill,reduced,highD,Fin.sum_univ_succ,Matrix.cons_val]

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeRefinedSwitch -/
@[expose] public section

/- Estimates of the probability and the first two moments on the actual
   switching intervals. No uniform estimate of the local receiving risk. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 5600000
set_option maxRecDepth 6800
variable {d : Fin 12 → ℝ} {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ}

theorem bands (hd : precise d) : moved (align d) = ⋃ k, band d k := by
  ext x
  rw [mem_iUnion]
  refine ⟨in_band,?_⟩
  rintro ⟨i,hi⟩
  change x ≠ align d x
  rw [translate hd.narrower hi]
  intro h
  exact (nearby hd.narrower hi).2.2.1 (h ▸ hi : x+d i ∈ band d i)

theorem short_length (hd : precise d) (s : Bool) (i : Fin 6) :
    volume.real (patch d s i) ≤ reduced i := by
  rw [patch,band,Real.volume_real_Ioo]
  have h := hd (key s i)
  rw [level_key,abs_le] at h
  have hw := (reduced_budget i).2.1
  rw [max_le_iff,max_def,min_def]
  split <;> constructor <;> linarith [h.1,h.2]

theorem short_cost (hd : precise d) (s : Bool) (i : Fin 6) :
    classical.source.real (patch d s i) ≤ highD i * reduced i := by
  have H := covers hd.narrower
  let S := patch d s i
  have hf : Integrable (S.indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator (H.sets s i)
  obtain ⟨hi,he⟩ := Gain.to_density (p := classical) hf
  have h : (fun x => dens classical x * S.indicator (fun _ => (1:ℝ)) x) =
      S.indicator (dens classical) := by
    funext x;by_cases h : x ∈ S <;> simp [h]
  rw [h] at hi he
  rw [integral_indicator (H.sets s i),integral_indicator (H.sets s i),
    setIntegral_const,smul_eq_mul,mul_one] at he
  rw [← he]
  have hk : IntegrableOn (fun _ => highD i) S :=
    integrableOn_const (ne_of_lt ((lt_top_iff_ne_top.mpr (H.finite s i))))
  apply (setIntegral_mono_on ((integrable_indicator_iff (H.sets s i)).mp hi) hk
    (H.sets s i) (fun x hx => high_on (H.location s i x hx))).trans
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (short_length hd s i) (signs i).2.2.le


theorem short_move (hd : precise d) (x : ℝ) (h : x ≠ align d x) :
    ∃ s i, x ∈ patch d s i ∧ |x-align d x| ≤ reduced i := by
  obtain ⟨i,hx⟩ := in_band h
  refine ⟨side i,level i,by rwa [patch,key_round],?_⟩
  rw [translate hd.narrower hx,sub_add_cancel_left,abs_neg]
  exact hd i

theorem short_moments (hd : precise d) (j : ℕ) :
    Integrable (power (align d) j) classical.source ∧
    (∫ x, power (align d) j x ∂classical.source) ≤ reducedBill j := by
  have H := covers hd.narrower
  let f := fun s i => (patch d s i).indicator (fun _ => (reduced i)^j)
  let g := fun s x => ∑ i, f s i x
  have hf (s i) : Integrable (f s i) classical.source :=
    (integrable_const _).indicator (H.sets s i)
  have hg (s) : Integrable (g s) classical.source := integrable_finsetSum _ (fun i _ => hf s i)
  have hn (s i x) : 0 ≤ f s i x := indicator_nonneg (fun _ _ => pow_nonneg (reduced_budget i).2.1.le _) x
  have hg' (s x) : 0 ≤ g s x := Finset.sum_nonneg fun i _ => hn s i x
  have hu (s) : (∫ x, g s x ∂classical.source) ≤ ∑ i, highD i * (reduced i)^(j+1) := by
    unfold g
    rw [integral_finsetSum _ (fun i _ => hf s i)]
    apply Finset.sum_le_sum
    intro i _
    unfold f
    rw [integral_indicator (H.sets s i),setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (short_cost hd s i) (pow_nonneg (reduced_budget i).2.1.le j)).trans
      (le_of_eq (by ring))
  have h (x) : power (align d) j x ≤ g false x + g true x := by
    by_cases h : x ∈ moved (align d)
    · obtain ⟨s,i,hx,hxi⟩ := short_move hd x h
      have hl : power (align d) j x ≤ g s x := by
        rw [power,indicator_of_mem h]
        apply le_trans _ (Finset.single_le_sum (f := fun i => f s i x)
          (fun i _ => hn s i x) (Finset.mem_univ i))
        change |x-align d x|^j ≤ f s i x
        rw [show f s i x = (reduced i)^j from indicator_of_mem hx _]
        exact pow_le_pow_left₀ (abs_nonneg _) hxi _
      cases s
      · exact hl.trans (le_add_of_nonneg_right (hg' true x))
      exact hl.trans (le_add_of_nonneg_left (hg' false x))
    rw [power,indicator_of_notMem h]
    exact add_nonneg (hg' _ _) (hg' _ _)
  have hY := H.meas
  have hm : Measurable (power (align d) j) :=
    ((measurable_id.sub hY).abs.pow_const j).indicator H.moved_meas
  have hp : Integrable (power (align d) j) classical.source := by
    apply ((hg false).add (hg true)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    have hx : 0 ≤ power (align d) j x := indicator_nonneg (fun _ _ => by positivity) _
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact h x
  refine ⟨hp,?_⟩
  apply (integral_mono hp ((hg false).add (hg true)) h).trans
  change (∫ x, g false x + g true x ∂classical.source) ≤ _
  rw [integral_add (hg false) (hg true),reducedBill,two_mul]
  exact add_le_add (hu false) (hu true)

theorem short_budgets (hd : precise d) :
    classical.source.real (moved (align d)) < 1.497e-10 ∧
    Integrable (fun x => |x-align d x|) classical.source ∧
    (∫ x, |x-align d x| ∂classical.source) < 1.478e-19 ∧
    (∫ x, (x-align d x)^2 ∂classical.source) < 1.313e-27 := by
  have H := covers hd.narrower
  obtain ⟨h0,h1,h2⟩ := small_bill
  have h := (short_moments hd 0).2.trans_lt h0
  unfold power at h
  simp only [pow_zero,integral_indicator H.moved_meas,setIntegral_const,smul_eq_mul,mul_one] at h
  have h' := short_moments hd 1
  have h'' := (short_moments hd 2).2.trans_lt h2
  have he : power (align d) 1 = (fun x => |x-align d x|) ∧ power (align d) 2 = (fun x => (x-align d x)^2) := by
    constructor <;> funext x <;> by_cases hx : x ∈ moved (align d)
    · rw [power,indicator_of_mem hx,pow_one]
    · rw [power,indicator_of_notMem hx,sub_eq_zero.mpr (not_ne_iff.mp hx),abs_zero]
    · rw [power,indicator_of_mem hx,sq_abs]
    · rw [power,indicator_of_notMem hx,sub_eq_zero.mpr (not_ne_iff.mp hx)];norm_num
  rw [he.1] at h'
  rw [he.2] at h''
  exact ⟨h,h'.1,h'.2.trans_lt h1,h''⟩


def switchRegion (θ : ℝ) (v : Fin 14 → ℝ) :=
  ⋃ k, band (offset θ (interior v)) k

theorem switch_of_radius
    (ht : |θ-pinned| < 9.685e-10) (hs : radius T θ v ≤ 2.344e-12) :
    classical.source.real (switchRegion θ v) < 1.497e-10 ∧
    (∫ x, |x-align (offset θ (interior v)) x| ∂classical.source) < 1.478e-19 ∧
    (∫ x, (x-align (offset θ (interior v)) x)^2 ∂classical.source) < 1.313e-27 := by
  have hd := reduced_for_phase ht.le (v:=interior v)
    (W:=Wcost T θ (interior v) (label θ v)) hs
  obtain ⟨hp,_,h1,h2⟩ := short_budgets hd
  rw [bands hd] at hp
  exact ⟨hp,h1,h2⟩

theorem switch_of_tests (ht : T ∈ classical.canonical) (hc : Tests T θ v) :
    classical.source.real (switchRegion θ v) < 1.57e-10 := by
  obtain ⟨_,_,hθ,hr,_⟩ := from_tests ht hc
  exact (switch_of_radius hθ hr).1.trans (by norm_num)

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: CJStrip -/
@[expose] public section

/-! Jumps, strips and slopes of every canonical optimum from `PriorGeometryAndRows`.
The first part (strict 1.459e-9 bound, reversal and `StripData`) is the text of V14NewActionsSwitch.lean, which cannot be
imported beside CP48Prior because of repeated names; here it lives in its own namespace. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
section
open ClassicalBounds ClassicalBounds.Strips Central Reference Arc
set_option maxHeartbeats 6200000
set_option maxRecDepth 17000
set_option Elab.async false
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

/- Retain quantitative slack from V14BridgeBranchBudget.lean so that
   the strict inequality in main.tex line 743 follows without changing
   the meaning of the weak inequalities in Bound. -/
private theorem off_1459 {d : Fin 12 → ℝ} {g : ℝ → ℝ} (ht : T ∈ classical.canonical) (hd : narrow d)
    (hg : Bound classical.source g (5.8e-11))
    (he : ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align d) →
        |I94 x-T x| ≤ |g x| + (1.4e-9) + farCharge x) :
    Bound classical.source (offStrip T (align d)) 1.459e-9 := by
  have hg' : Bound classical.source (fun x => |g x|) (5.8e-11) :=
    ⟨hg.meas.abs,by simpa only [sq_abs] using hg.int,by simpa only [sq_abs] using hg.sq⟩
  have hc : Bound classical.source (fun _ => (1.4e-9:ℝ)) (1.4e-9) :=
    ⟨measurable_const,integrable_const _,by simp [Measure.real]⟩
  have hb := ((hg'.add hc (by norm_num) (by norm_num)).add far_bound (by norm_num) (by norm_num))
  have hf : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd).moved_meas)
  have hi : ∀ᵐ x ∂classical.source, (offStrip T (align d) x)^2 ≤
      (|g x| + (1.4e-9) + farCharge x)^2 := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ mid \ moved (align d)
    · rw [offStrip,indicator_of_mem h,firstError,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx h) 2
    rw [offStrip,indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have hint : Integrable (fun x => offStrip T (align d) x ^ 2) classical.source := by
    apply hb.int.mono' (hf.pow_const _).aestronglyMeasurable
    filter_upwards [hi] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact ⟨hf,hint,(integral_mono_ae hint hb.int hi).trans (hb.sq.trans (by norm_num))⟩

theorem strict_aligned (ht : T ∈ classical.canonical) (hl : labelsOk θ v l)
    (hm : Measurable l) (hp : polyCheck θ v l)
    (hθ : |θ-pinned| < 9.685e-10)
    (hs : Fine.size (Vcost θ v) (Wcost T θ v l) ≤ 2.344e-12) :
    Bound classical.source (offStrip T (align (offset θ v))) 1.459e-9 := by
  have hθ' := hθ.le.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)
  have hd := narrow_for_phase hθ' hs
  have hq := integrated_lift hθ' hs hl hm
  obtain ⟨ha,hi⟩ := residual_regular ht θ v hm
  have hw : Bound classical.source (residualD T θ v l) 2.344e-12 := by
    refine ⟨ha,hi,?_⟩
    have he : Wcost T θ v l ^ 2 = ∫ x, residualD T θ v l x ^ 2 ∂classical.source :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [← he]
    exact (le_add_of_nonneg_left (sq_nonneg (Vcost θ v))).trans (Real.sqrt_le_iff.mp hs).2
  have hg := (hw.add hq (by norm_num) (by norm_num)).weaken
    (b:=5.8e-11) (by norm_num) (by norm_num)
  apply off_1459 ht hd hg
  filter_upwards [hp] with x hx
  intro h
  rw [residualD,adjustment,indicator_of_mem h.1,indicator_of_mem h.1,raised,
    sub_add_eq_sub_sub,sub_add_cancel,abs_sub_comm (T x)]
  linarith only [abs_sub_le (I94 x) (realSignal θ (l x) x) (T x),hx h]

end

open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Central
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {S T U h : ℝ → ℝ} {θ x : ℝ} {z : Fin 14 → ℝ}

theorem precise_rev (hd : Arc.precise d) : Arc.precise (reversed d) := by
  intro k
  rw [reversed,abs_neg]
  have h := hd (key (!side k) (level k))
  rwa [level_key] at h

theorem band_rev (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) (x : ℝ) :
    x ∈ band (reversed d) (key s i) ↔ -x ∈ band d (key (!s) i) := by
  have he : reversed d (key s i) = -d (key (!s) i) := by
    rw [reversed,side_key,level_key]
  have hh : center (key s i) = -center (key (!s) i) := by
    cases s <;> simp [Strips.center,side_key,level_key]
  rw [band,band,hh,he,←neg_add,mem_Ioo,mem_Ioo,min_lt_iff,lt_max_iff,min_lt_iff,lt_max_iff,and_comm]
  apply and_congr <;> apply or_congr <;> constructor <;> intro h <;> linarith only [h]

theorem moved_rev (hd : Arc.precise d) (x : ℝ) :
    x ∈ moved (align (reversed d)) ↔ -x ∈ moved (align d) := by
  rw [Arc.bands (precise_rev hd),Arc.bands hd,mem_iUnion,mem_iUnion]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨key (!side k) (level k),(band_rev d (side k) (level k) x).mp (by rwa [key_round])⟩
  rintro ⟨k,hk⟩
  exact ⟨key (!side k) (level k),(band_rev d (!side k) (level k) x).mpr
    (by rwa [Bool.not_not,key_round])⟩

theorem rms_rev (ht : T ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (hd : Arc.precise d) :
    rms classical.source (offStrip U (align (reversed d))) =
      rms classical.source (offStrip T (align d)) := by
  have hm : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd.narrower).moved_meas)
  have ho : flipLaw I94 = I94 := Orient.mirrors _ _
  unfold rms
  congr 1
  refine Eq.trans ?_ (reflect_int _ (hm.pow_const 2))
  apply integral_congr_ae
  filter_upwards [he] with x hx
  have hv : x ∈ mid ↔ -x ∈ mid := by simp [mid,ClassicalBounds.outside]
  have hh : x ∈ mid \ moved (align (reversed d)) ↔ -x ∈ mid \ moved (align d) := by
    rw [mem_diff,mem_diff,hv,moved_rev hd]
  by_cases h : x ∈ mid \ moved (align (reversed d))
  · have hi : -I94 (-x) = I94 x := congrFun ho x
    change -T (-x) = U x at hx
    rw [offStrip,offStrip,indicator_of_mem h,indicator_of_mem (hh.mp h),firstError,firstError,
      ←hi,←hx]
    ring
  rw [offStrip,offStrip,indicator_of_notMem h,indicator_of_notMem (mt hh.mpr h)]

def StripData (T : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop :=
  Arc.precise d ∧ classical.source.real (⋃ k, band d k) < 1.57e-10 ∧
  rms classical.source (offStrip T (align d)) < 1.47e-9

theorem strip_data (hd : Arc.precise d)
    (he : rms classical.source (offStrip T (align d)) < 1.47e-9) : StripData T d := by
  have hm := (Arc.short_budgets hd).1
  rw [Arc.bands hd] at hm
  exact ⟨hd,hm.trans (by norm_num),he⟩

theorem strip_of_radius (ht : T ∈ classical.canonical) (b : Box θ z)
    (hθ : |θ-Arc.pinned| < 9.685e-10) (hr : radius T θ z ≤ 2.344e-12) :
    StripData T (Arc.offset θ z) := by
  have hm := b.interior_eq
  have hl := Arc.label_correct hθ.le z
  have hp := Arc.physical_match hθ.le hr hl
  have hd := Arc.reduced_for_phase hθ.le (v:=Arc.interior z)
    (W:=Arc.Wcost T θ (Arc.interior z) (Arc.label θ z)) hr
  have hb := (strict_aligned ht hl (Arc.index_meas _ _ _) hp hθ hr).sq
  rw [hm] at hd hb
  have hs : rms classical.source (offStrip T (align (Arc.offset θ z))) < 1.47e-9 :=
    (Real.sqrt_lt' (by norm_num)).mpr (hb.trans_lt (by norm_num))
  exact strip_data hd hs

theorem StripData.transfer (hd : StripData U d) (he : S =ᵐ[classical.source] U) :
    classical.source.real (⋃ k, band d k) < 1.57e-10 ∧
    rms classical.source ((mid \ ⋃ k, band d k).indicator (fun x => I94 x - S x)) < 1.47e-9 := by
  refine ⟨hd.2.1,Eq.trans_lt ?_ hd.2.2⟩
  rw [offStrip,Arc.bands hd.1]
  unfold rms
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hm : x ∈ mid \ ⋃ k, band d k
  · rw [indicator_of_mem hm,indicator_of_mem hm,firstError,hx]
  rw [indicator_of_notMem hm,indicator_of_notMem hm]



/-! ### Slopes on the inner cells and next to the sixth switch -/

/-- A signal has derivative bounded by `C` off the twelve switches of `d` on `(-b, b)`. -/
def SlopeOff (T : ℝ → ℝ) (d : Fin 12 → ℝ) (C : ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, (∀ s i, x ≠ signedCut d s i) → DifferentiableAt ℝ T x ∧ |deriv T x| ≤ C

/-- The slope bound of Proposition tie6:slopes on all thirteen minus two cells. -/
theorem inner_slopes (hh : Slopes T θ z) :
    SlopeOff T (Arc.offset θ z) 0.042 (signedCut (Arc.offset θ z) false 5)
      (signedCut (Arc.offset θ z) true 5) := by
  intro x hx hn
  rw [signed_exact,signed_exact] at hx
  change x ∈ Ioo (V13.FixedPath.displaced θ z 1) (V13.FixedPath.displaced θ z 12) at hx
  have hne (j : Fin 14) (h₁ : j ≠ 0) (h₂ : j ≠ 13) : x ≠ V13.FixedPath.displaced θ z j := by
    obtain ⟨k,hk⟩ := Arc.inner_rank j h₁ h₂
    have h := hn (side k) (level k)
    rwa [signed_exact,key_round,←hk] at h
  by_contra hbad
  have hs (n : ℕ) (h : n < 12) : V13.FixedPath.displaced θ z ⟨n+1,by omega⟩ < x := by
    induction n with
    | zero => exact hx.1
    | succ n ih =>
      let i : Fin 13 := ⟨n+1,by omega⟩
      have hi : Reach.Inner i := by
        constructor
        · intro e
          have he := congrArg Fin.val e
          change n+1=0 at he
          omega
        · intro e
          have he := congrArg Fin.val e
          change n+1=12 at he
          omega
      have hl : lo θ z i < x := ih (by omega)
      have hu : x ≠ Reach.hi θ z i := by
        apply hne i.succ
        · intro e
          have he := congrArg Fin.val e
          change n+1+1=0 at he
          omega
        · intro e
          have he := congrArg Fin.val e
          change n+1+1=13 at he
          omega
      change Reach.hi θ z i < x
      apply lt_of_not_ge
      intro hx'
      exact hbad (hh i hi x ⟨hl,lt_of_le_of_ne hx' hu⟩)
  exact (hs 11 (by decide)).not_gt hx.2

/-- Slope bounds on an open set pass to the canonical version of the reflected signal. -/
theorem flip_slopes (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) {G : Set ℝ} (hG : IsOpen G) {P : ℝ → Prop}
    (h : ∀ y ∈ G, DifferentiableAt ℝ T y ∧ P (deriv T y)) (hx : -x ∈ G) :
    DifferentiableAt ℝ U x ∧ P (deriv U x) := by
  have hc : ∀ y, -y ∈ G → U y = -T (-y) := by
    intro y hy
    rw [reflected_value ht hu he,
      ← Remote.contact_at_continuity ht (EventuallyEq.rfl : T =ᵐ[classical.source] T)
        (h (-y) hy).1.continuousAt]
  have hn : ∀ᶠ y in 𝓝 x, -y ∈ G := (continuous_neg.tendsto x).eventually (hG.mem_nhds hx)
  have hd : HasDerivAt (fun y => -T (-y)) (-(deriv T (-x) * (-1))) x :=
    ((h (-x) hx).1.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
  have hd' : HasDerivAt U (-(deriv T (-x) * (-1))) x :=
    hd.congr_of_eventuallyEq (hn.mono fun y hy => hc y hy)
  refine ⟨hd'.differentiableAt,?_⟩
  rw [hd'.deriv,mul_neg_one,neg_neg]
  exact (h (-x) hx).2

theorem neg_signed (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :
    signedCut (reversed d) s i = -signedCut d (!s) i := by
  rw [signedCut,signedCut,location_rev]
  cases s <;> simp [mirror]

theorem isOpen_off (d : Fin 12 → ℝ) (a b : ℝ) :
    IsOpen {y : ℝ | y ∈ Ioo a b ∧ ∀ s i, y ≠ signedCut d s i} := by
  have hf : (Set.range fun q : Bool × Fin 6 => signedCut d q.1 q.2).Finite := Set.finite_range _
  have he : {y : ℝ | y ∈ Ioo a b ∧ ∀ s i, y ≠ signedCut d s i} =
      Ioo a b ∩ (Set.range fun q : Bool × Fin 6 => signedCut d q.1 q.2)ᶜ := by
    ext y
    simp only [mem_setOf_eq,mem_inter_iff,mem_compl_iff,mem_range,Prod.exists,not_exists,
      and_congr_right_iff]
    exact fun _ => ⟨fun h s i he => h s i he.symm,fun h s i he => h s i he.symm⟩
  rw [he]
  exact isOpen_Ioo.inter hf.isClosed.isOpen_compl

theorem SlopeOff.rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) {C a b : ℝ} (h : SlopeOff T d C a b) :
    SlopeOff U (reversed d) C (-b) (-a) := by
  intro x hx hn
  refine flip_slopes (P:=fun r => |r| ≤ C) ht hu he (isOpen_off d a b)
    (fun y hy => h y hy.1 hy.2) ⟨⟨by linarith only [hx.2],by linarith only [hx.1]⟩,?_⟩
  intro s i hh
  have := hn (!s) i
  rw [neg_signed,Bool.not_not] at this
  exact this (by linarith only [hh])

end Wits.Gaussian.V14.Inward.Jumps.Printed
end
end

/- Source module: CJReference -/
@[expose] public section

/-! The benchmark signal: both one-sided limits at every switch, the jump heights and |iota'| < .04. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace Arc.Ledger
open Reach Remote MatrixProof Central
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option Elab.async false
variable {x y z : ℝ}

theorem cheb_diff (as : List ℝ) (n : ℕ) (hz : z ∈ Ioo (-1:ℝ) 1) :
    DifferentiableAt ℝ (Reference.cheb n as) z := by
  induction as generalizing n with
  | nil => exact differentiableAt_const _
  | cons a as ih =>
    have hc : DifferentiableAt ℝ Real.arccos z :=
      (Real.hasDerivAt_arccos hz.1.ne' hz.2.ne).differentiableAt
    exact ((Real.differentiable_cos.differentiableAt.comp z (hc.const_mul (n:ℝ))).const_mul a).add
      (ih (n+1))

theorem branch_diff (p : Piece) (hx : x ∈ Ioo p.1 p.2.1) :
    DifferentiableAt ℝ (Reference.branch p) x := by
  have hp : 0 < p.2.1-p.1 := sub_pos.mpr (hx.1.trans hx.2)
  have hz : (2*x-p.1-p.2.1)/(p.2.1-p.1) ∈ Ioo (-1:ℝ) 1 := by
    rw [mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith only [hx.1,hx.2]
  have hi : DifferentiableAt ℝ (fun x : ℝ => (2*x-p.1-p.2.1)/(p.2.1-p.1)) x := by fun_prop
  exact (cheb_diff p.2.2 0 hz).comp x hi

/-- The sum of the absolute degree-weighted coefficients, scaled to `x`, is below `.036` on every cell. -/
def steep (c : Piece) : Prop := 2*ClassicalBounds.charge 0 c.2.2 ≤ 0.036*(c.2.1-c.1)
theorem steep0 : steep pc0 := by norm_num [steep,pc0,ClassicalBounds.charge,abs_div]
theorem steep1 : steep pc1 := by norm_num [steep,pc1,ClassicalBounds.charge,abs_div]
theorem steep2 : steep pc2 := by norm_num [steep,pc2,ClassicalBounds.charge,abs_div]
theorem steep3 : steep pc3 := by norm_num [steep,pc3,ClassicalBounds.charge,abs_div]
theorem steep4 : steep pc4 := by norm_num [steep,pc4,ClassicalBounds.charge,abs_div]
theorem steep5 : steep pc5 := by norm_num [steep,pc5,ClassicalBounds.charge,abs_div]
theorem steep6 : steep pc6 := by norm_num [steep,pc6,ClassicalBounds.charge,abs_div]
theorem all_steep (j : Fin 7) : steep (sourcePiece j) := by
  fin_cases j
  · exact steep0
  · exact steep1
  · exact steep2
  · exact steep3
  · exact steep4
  · exact steep5
  exact steep6

theorem branch_lip {c : Piece} (hc : steep c)
    (hx : x ∈ Ioo c.1 c.2.1) (hy : y ∈ Ioo c.1 c.2.1) :
    |Reference.branch c x - Reference.branch c y| ≤ 0.036 * |x-y| := by
  have hp : 0 < c.2.1-c.1 := sub_pos.mpr (hx.1.trans hx.2)
  have hh (w : ℝ) (hw : w ∈ Ioo c.1 c.2.1) :
      (2*w-c.1-c.2.1)/(c.2.1-c.1) ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hw.1,hw.2]
  apply (cheb_change c.2.2 0 (hh x hx) (hh y hy)).trans
  rw [←sub_div,show 2*x-c.1-c.2.1-(2*y-c.1-c.2.1)=2*(x-y) by ring,
    abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2),←mul_div_assoc,div_le_iff₀ hp]
  have h : 2*ClassicalBounds.charge 0 c.2.2 ≤ 0.036*(c.2.1-c.1) := hc
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))]

theorem branch_slope (j : Fin 7) (hx : x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1) :
    |deriv (Reference.branch (sourcePiece j)) x| ≤ 0.036 := by
  have hd := (branch_diff _ hx).hasDerivAt
  have h := hd.le_of_lip' (C:=0.036) (by norm_num) (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simpa only [Real.norm_eq_abs] using branch_lip (all_steep j) hy hx)
  simpa only [Real.norm_eq_abs] using h

theorem reference_cell (j : Fin 7) (hx : x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1) :
    I94 x = Reference.branch (sourcePiece j) x := by
  have hp : 0 < x := (source_nonneg j).trans_lt hx.1
  rw [I94,Reference.odd,if_neg hp.ne',if_pos hp,chosen j hx]

theorem reference_odd (x : ℝ) : I94 (-x) = -I94 x := by
  have h : -I94 (- -x) = I94 (-x) := congrFun (Orient.mirrors _ _) (-x)
  rw [neg_neg] at h
  exact h.symm

theorem reference_outward (s : Bool) : outward I94 s = I94 := by
  funext x
  cases s
  · simp only [outward,mirror,Bool.false_eq_true,if_false,reference_odd,neg_neg]
  rfl

/-- The seven positive cells of the benchmark cover `(0, 49.4]` up to the six switches. -/
theorem in_cell (hx : x ∈ Ioc (0:ℝ) 49.4) (hn : ∀ i, x ≠ cut i) :
    ∃ j, x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1 := by
  have h0 : (sourcePiece 0).1 = 0 := by
    change pc0.1 = 0
    norm_num [pc0]
  have h6 : 49.4 < (sourcePiece 6).2.1 := by
    change 49.4 < pc6.2.1
    norm_num [pc6]
  by_contra! hbad
  have hs (n : ℕ) (h : n < 7) : (sourcePiece ⟨n,h⟩).1 < x := by
    induction n with
    | zero => exact h0.trans_lt hx.1
    | succ n ih =>
      let i : Fin 6 := ⟨n,by omega⟩
      have hl : (sourcePiece i.castSucc).1 < x := ih (by omega)
      obtain ⟨h₁,h₂,_,_⟩ := junction i
      change (sourcePiece i.succ).1 < x
      rw [h₁]
      apply lt_of_le_of_ne _ (hn i).symm
      rw [←h₂]
      exact le_of_not_gt fun hh => hbad i.castSucc ⟨hl,hh⟩
  exact hbad 6 ⟨hs 6 (by decide),hx.2.trans_lt h6⟩

/-- `|iota'| < .04` at every point of `D` except the twelve switches and the origin. -/
theorem reference_slope (hx : |x| ≤ 49.4) (h₀ : x ≠ 0) (hn : ∀ s i, x ≠ mirror s (cut i)) :
    DifferentiableAt ℝ I94 x ∧ |deriv I94 x| < 0.04 := by
  have pos (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 49.4) (hm : ∀ i, y ≠ cut i) :
      ∃ m, HasDerivAt I94 m y ∧ |m| < 0.04 := by
    obtain ⟨j,hj⟩ := in_cell hy hm
    have he : I94 =ᶠ[𝓝 y] Reference.branch (sourcePiece j) := by
      filter_upwards [isOpen_Ioo.mem_nhds hj] with w hw using reference_cell j hw
    exact ⟨_,(branch_diff _ hj).hasDerivAt.congr_of_eventuallyEq he,
      (branch_slope j hj).trans_lt (by norm_num)⟩
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have hh : ∃ m, HasDerivAt I94 m x ∧ |m| < 0.04 := by
    rcases lt_or_gt_of_ne h₀ with h|h
    · obtain ⟨m,hm,hb⟩ := pos (-x) ⟨neg_pos.mpr h,by linarith only [hl]⟩ (fun i he => hn false i
        (by simp only [mirror,Bool.false_eq_true,if_false,←he,neg_neg]))
      have hd : HasDerivAt (fun y => -I94 (-y)) (-(m*(-1))) x :=
        (hm.comp x (hasDerivAt_id' x).neg).neg
      refine ⟨m,?_,hb⟩
      convert hd using 1
      · funext y
        rw [reference_odd,neg_neg]
      ring
    exact pos x ⟨h,hr⟩ (hn true)
  obtain ⟨m,hm,hb⟩ := hh
  exact ⟨hm.differentiableAt,by rwa [hm.deriv]⟩

theorem piece_limit (j : Fin 7) {F : Filter ℝ} {r : ℝ}
    (hr : r ∈ Icc (sourcePiece j).1 (sourcePiece j).2.1) (hF : F ≤ 𝓝 r)
    (hs : Ioo (sourcePiece j).1 (sourcePiece j).2.1 ∈ F) :
    Tendsto I94 F (𝓝 (Reference.branch (sourcePiece j) r)) := by
  have hc : Continuous (Reference.branch (sourcePiece j)) := by
    unfold Reference.branch
    exact (cheb_cont _ _).comp (by fun_prop)
  refine ((hc.tendsto r).mono_left hF).congr' ?_
  filter_upwards [hs] with w hw using (reference_cell j hw).symm

/-- Both one-sided limits of the benchmark at its switches, on either side of zero. The left limit is
    the value of the inner Chebyshev branch at its endpoint and the right limit that of the outer one. -/
theorem reference_limits (s : Bool) (i : Fin 6) :
    Tendsto (outward I94 s) (𝓝[<] (cut i)) (𝓝 (Reference.branch (sourcePiece i.castSucc) (cut i))) ∧
    Tendsto (outward I94 s) (𝓝[>] (cut i)) (𝓝 (Reference.branch (sourcePiece i.succ) (cut i))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := junction i
  rw [reference_outward]
  refine ⟨piece_limit _ ⟨h₃.le,h₂.ge⟩ nhdsWithin_le_nhds ?_,
    piece_limit _ ⟨h₁.le,h₄.le⟩ nhdsWithin_le_nhds ?_⟩
  · rw [h₂]
    exact Ioo_mem_nhdsLT h₃
  rw [h₁]
  exact Ioo_mem_nhdsGT h₄

/-- The jump of the benchmark at `a_i` is the tabulated height up to `rounding i`. -/
theorem reference_height (s : Bool) (i : Fin 6) : ∃ u v : ℝ,
    Tendsto (outward I94 s) (𝓝[<] (cut i)) (𝓝 u) ∧ Tendsto (outward I94 s) (𝓝[>] (cut i)) (𝓝 v) ∧
    |(v-u)-target i| ≤ rounding i :=
  ⟨_,_,(reference_limits s i).1,(reference_limits s i).2,refHeight_error i⟩

/-! ### The origin -/
def alternate : ℕ → List ℝ → ℝ
| _, [] => 0
| n, a::as => a*(-1)^n + alternate (n+1) as

theorem cheb_left (as : List ℝ) (n : ℕ) : Reference.cheb n as (-1) = alternate n as := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih =>
    have h : Real.cos ((n:ℝ)*Real.pi) = (-1)^n := by
      simpa only [zero_add,Real.cos_zero,mul_one] using Real.cos_add_nat_mul_pi 0 n
    rw [Reference.cheb,alternate,ih,Real.arccos_neg_one,h]

theorem central_end : Reference.branch pc0 0 =
    1205398111879661672850163693885021/(2*10^68) := by
  have h : (2*(0:ℝ)-pc0.1-pc0.2.1)/(pc0.2.1-pc0.1) = -1 := by norm_num [pc0]
  rw [Reference.branch,h,cheb_left]
  norm_num [pc0,alternate]

/-- The stored decimals, extended by oddness, do not vanish at `0+`: the benchmark has one more
    (formal) discontinuity, at the origin, of size about 1.2e-35. -/
theorem reference_origin : I94 0 = 0 ∧
    Tendsto I94 (𝓝[>] 0) (𝓝 (1205398111879661672850163693885021/(2*10^68))) ∧
    Tendsto I94 (𝓝[<] 0) (𝓝 (-(1205398111879661672850163693885021/(2*10^68)))) ∧
    ¬ ContinuousAt I94 0 := by
  have h0 : (sourcePiece 0).1 = 0 := by
    change pc0.1 = 0
    norm_num [pc0]
  have h1 : 0 < (sourcePiece 0).2.1 := by
    change 0 < pc0.2.1
    norm_num [pc0]
  have hr : Tendsto I94 (𝓝[>] 0) (𝓝 (1205398111879661672850163693885021/(2*10^68))) := by
    rw [←central_end]
    refine piece_limit 0 ⟨h0.le,h1.le⟩ nhdsWithin_le_nhds ?_
    rw [h0]
    exact Ioo_mem_nhdsGT h1
  have hz : I94 0 = 0 := by rw [I94,Reference.odd,if_pos rfl]
  refine ⟨hz,hr,?_,?_⟩
  · have hn : Tendsto (fun y : ℝ => -y) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa only [neg_zero] using tendsto_neg_nhdsLT (a:=(0:ℝ))
    refine (hr.comp hn).neg.congr fun y => ?_
    simp only [Function.comp_apply,reference_odd,neg_neg]
  intro hc
  have hh := tendsto_nhds_unique hr (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hz] at hh
  norm_num at hh

end Wits.Gaussian.V14.Inward.Jumps.Printed
end
end

/- Source module: CJTrace -/
@[expose] public section

/-! The paragraph "Jump heights": a point of agreement on each side of the exceptional interval, for every length
`ell` in (0, .2], and the comparison of both one-sided limits of an optimum with those of the benchmark. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace Arc.Ledger
open Reach Remote MatrixProof Central
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T U : ℝ → ℝ} {x a b q ℓ r u v B : ℝ}

theorem off_int (ht : T ∈ classical.canonical) (hd : narrow d) :
    Integrable (fun x => offStrip T (align d) x ^ 2) classical.source := by
  have hm : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd).moved_meas)
  have hi := ((integrable_const (μ:=classical.source) (3*76^2:ℝ)).add
    (classical.source_moment.1.const_mul 3)).add (ht.1.effort.const_mul 3)
  apply hi.mono' (hm.pow_const _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hb : I94 x^2 ≤ 76^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (reference_bound x) 2
  simp only [Pi.add_apply]
  by_cases h : x ∈ mid \ moved (align d)
  · rw [offStrip,indicator_of_mem h,firstError]
    linarith only [hb,sq_nonneg (I94 x+x),sq_nonneg (I94 x+(T x-x)),sq_nonneg (x-(T x-x)),
      show 3*I94 x^2+3*x^2+3*(T x-x)^2-(I94 x-T x)^2 =
        (I94 x+x)^2+(I94 x+(T x-x))^2+(x-(T x-x))^2 by ring]
  rw [offStrip,indicator_of_notMem h,zero_pow two_ne_zero]
  linarith only [sq_nonneg x,sq_nonneg (T x-x)]

/-- On an interval of length `ell` outside the strips, where the source density is at least `q`,
    the two signals differ somewhere by less than `epsilon / sqrt (ell q)`. -/
theorem close_point (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9)
    (hl : 0 < ℓ) (hq : 0 < q) (hlen : b-a = ℓ)
    (hs : ∀ x ∈ Ioo a b, q ≤ dens classical x ∧ x ∈ mid \ moved (align d)) :
    ∃ x ∈ Ioo a b, |I94 x - T x| < 1.47e-9/Real.sqrt (ℓ*q) := by
  have hint := off_int ht hd
  obtain ⟨hi,heq⟩ := Gain.to_density (p:=classical) hint
  have hlt : ∫ x, offStrip T (align d) x ^ 2 ∂classical.source < 1.47e-9^2 :=
    (Real.sqrt_lt' (by norm_num)).mp hb
  have hA : 0 < ℓ*q := mul_pos hl hq
  let e := 1.47e-9/Real.sqrt (ℓ*q)
  have he : 0 < e := div_pos (by norm_num) (Real.sqrt_pos.mpr hA)
  have hsq : ℓ*(q*e^2) = 1.47e-9^2 := by
    have h : e^2 = 1.47e-9^2/(ℓ*q) := by
      rw [div_pow,Real.sq_sqrt hA.le]
    rw [h]
    field_simp
  by_contra! hn
  have hf : IntegrableOn (fun _ => q * e^2) (Ioo a b) :=
    integrableOn_const (ne_of_lt ((by rw [Real.volume_Ioo];finiteness)))
  have hu := setIntegral_mono_on hf hi.integrableOn measurableSet_Ioo (fun x hx => by
    have hh := hs x hx
    rw [offStrip,indicator_of_mem hh.2,firstError]
    exact mul_le_mul hh.1
      (by simpa only [sq_abs] using pow_le_pow_left₀ he.le (hn x hx) 2)
      (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  have hv := integral_mono_measure (Measure.restrict_le_self (s:=Ioo a b) (μ:=volume))
    (.of_forall fun x => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) hi
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,hlen,max_eq_left hl.le,hsq] at hu
  exact (not_le_of_gt hlt) (hu.trans (hv.trans heq.le))

theorem dens_pos (x : ℝ) : 0 < dens classical x :=
  gaussianPDFReal_pos _ _ _ classical.Vpos

/-- `epsilon / sqrt (ell f(a_i+w_i+ell))`. -/
def separation (i : Fin 6) (ℓ : ℝ) := 1.47e-9/Real.sqrt (ℓ*dens classical (cut i+width i+ℓ))
/-- The error of each one-sided limit in the paragraph on the jump heights. -/
def tolerance (i : Fin 6) (ℓ : ℝ) := separation i ℓ + 0.12*(ℓ+width i)

theorem ray_point (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9) (s : Bool) (i : Fin 6)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 0.2) (hlen : b-a = ℓ)
    (hs : ∀ x ∈ Ioo a b, |x-cut i| ≤ ℓ+width i ∧
      (x < min (cut i) (location d s i) ∨ max (cut i) (location d s i) < x)) :
    ∃ x ∈ Ioo a b, |outward I94 s x - outward T s x| < separation i ℓ := by
  have hx (y : ℝ) (hy : y ∈ Ioo a b) : dens classical (cut i+width i+ℓ) ≤ dens classical (mirror s y) ∧
      mirror s y ∈ mid \ moved (align d) := by
    obtain ⟨h₁,h₂⟩ := hs y hy
    have h₃ : |y-cut i| ≤ 0.21 := by linarith only [h₁,(cut_range i).2.2,hl']
    have hp : 0 < y := by linarith only [(abs_le.mp h₃).1,(cut_range i).1]
    refine ⟨Inward.dens_in ?_,no_overlap hd s i h₃ h₂⟩
    rw [mirror_abs,abs_of_pos hp]
    exact le_trans (by linarith only [(abs_le.mp h₁).2]) (le_abs_self _)
  cases s
  · have hlen' : -a- -b = ℓ := by linarith only [hlen]
    obtain ⟨y,hy,hu⟩ := close_point ht hd hb hl (dens_pos _) hlen' (fun y hy => by
      have hk : -y ∈ Ioo a b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
      simpa only [mirror,Bool.false_eq_true,if_false,neg_neg] using hx (-y) hk)
    refine ⟨-y,⟨by linarith only [hy.2],by linarith only [hy.1]⟩,?_⟩
    simp only [outward,mirror,Bool.false_eq_true,if_false,neg_neg]
    rwa [neg_sub_neg,abs_sub_comm]
  exact close_point ht hd hb hl (dens_pos _) hlen (fun y hy => hx y hy)

/-- Both intervals of the paragraph: immediately to the left and to the right of the interval
    between the two switches. -/
theorem both_points (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9) (s : Bool) (i : Fin 6)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 0.2) :
    (∃ x ∈ Ioo (left d s i - ℓ) (left d s i), |outward I94 s x - outward T s x| < separation i ℓ ∧
      |x-cut i| ≤ ℓ+width i ∧ |x-location d s i| ≤ ℓ+width i) ∧
    (∃ y ∈ Ioo (right d s i) (right d s i + ℓ), |outward I94 s y - outward T s y| < separation i ℓ ∧
      |y-cut i| ≤ ℓ+width i ∧ |y-location d s i| ≤ ℓ+width i) := by
  have hw := abs_le.mp (location_close hd s i)
  have hw' := (abs_nonneg _).trans (location_close hd s i)
  have hL (x : ℝ) (hx : x ∈ Ioo (left d s i - ℓ) (left d s i)) :
      |x-cut i| ≤ ℓ+width i ∧ |x-location d s i| ≤ ℓ+width i := by
    rw [mem_Ioo,left,min_def] at hx
    rw [abs_le,abs_le]
    split at hx <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hx.1,hx.2,hw.1,hw.2,hw',hl]
  have hR (x : ℝ) (hx : x ∈ Ioo (right d s i) (right d s i + ℓ)) :
      |x-cut i| ≤ ℓ+width i ∧ |x-location d s i| ≤ ℓ+width i := by
    rw [mem_Ioo,right,max_def] at hx
    rw [abs_le,abs_le]
    split at hx <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hx.1,hx.2,hw.1,hw.2,hw',hl]
  constructor
  · obtain ⟨x,hx,hh⟩ := ray_point ht hd hb s i hl hl' (by ring) (fun x hx => ⟨(hL x hx).1,.inl hx.2⟩)
    exact ⟨x,hx,hh,hL x hx⟩
  obtain ⟨x,hx,hh⟩ := ray_point ht hd hb s i hl hl' (by ring) (fun x hx => ⟨(hR x hx).1,.inr hx.1⟩)
  exact ⟨x,hx,hh,hR x hx⟩

/-- Off the switches the slope bound gives `slow` on both sides of switch `i`. -/
theorem slow_near (hd : narrow d) (h : SlopeOff T d 0.074 (-B) B) (hB : 41 ≤ B)
    (s : Bool) (i : Fin 6) (hl : 0 < ℓ) (hl' : ℓ ≤ 0.2) :
    slow (outward T s) (left d s i - ℓ) (location d s i) ∧
    slow (outward T s) (location d s i) (right d s i + ℓ) := by
  have hi := abs_le.mp (location_close hd s i)
  have hr := cut_range i
  have key (x : ℝ) (hx : |x-cut i| ≤ 0.21) (hu : x ≤ 40.9) (hn : x ≠ location d s i) :
      DifferentiableAt ℝ (outward T s) x ∧ |deriv (outward T s) x| ≤ 0.074 := by
    obtain ⟨ha,hb⟩ := abs_le.mp hx
    have hp : 0 < x := by linarith only [ha,hr.1]
    have hne : ∀ t j, mirror s x ≠ signedCut d t j := by
      intro t j he
      have hj := abs_le.mp (location_close hd t j)
      have hrj := cut_range j
      have hts : t = s := by
        cases t <;> cases s <;> simp only [signedCut,mirror,if_true,Bool.false_eq_true,if_false] at he ⊢ <;>
          first | rfl | linarith only [he,hj.1,hrj.1,hrj.2.2,hp]
      subst t
      have he' : x = location d s j := by
        cases s <;> simp only [signedCut,mirror,if_true,Bool.false_eq_true,if_false] at he
        · linarith only [he]
        exact he
      rcases cut_dist i j with h|h|h
      · subst j
        exact hn he'
      · linarith only [h,he',hj.1,hrj.2.2,hb]
      linarith only [h,he',hj.2,hrj.2.2,ha]
    have hm : mirror s x ∈ Ioo (-B) B := by
      cases s <;> simp only [mirror,if_true,Bool.false_eq_true,if_false,mem_Ioo] <;>
        constructor <;> linarith only [hp,hu,hB]
    obtain ⟨hD,hS⟩ := h _ hm hne
    cases s
    · have hh : HasDerivAt (outward T false) (-(deriv T (-x) * (-1))) x :=
        (hD.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
      refine ⟨hh.differentiableAt,?_⟩
      rw [hh.deriv,mul_neg_one,neg_neg]
      exact hS
    exact ⟨hD,hS⟩
  have hc : cut i ≤ 40.38 := by
    fin_cases i <;> norm_num [cut,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]
  constructor
  · intro x hx
    rw [mem_Ioo,left,min_def] at hx
    refine key x (abs_le.mpr ?_) ?_ hx.2.ne
    · split at hx <;> constructor <;> linarith only [hx.1,hx.2,hi.1,hi.2,hr.2.2,hl,hl']
    linarith only [hx.2,hi.2,hr.2.2,hc]
  intro x hx
  rw [mem_Ioo,right,max_def] at hx
  refine key x (abs_le.mpr ?_) ?_ hx.1.ne'
  · split at hx <;> constructor <;> linarith only [hx.1,hx.2,hi.1,hi.2,hr.2.2,hl,hl']
  split at hx <;> linarith only [hx.2,hi.2,hr.2.2,hc,hl']

/-- Each one-sided limit of the optimum at its switch differs from the corresponding one-sided limit
    of the benchmark at its own switch by less than
    `epsilon / sqrt (ell f(a_i+w_i+ell)) + .12 (ell+w_i)`, for every `ell` in `(0, .2]`. -/
theorem one_sided (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9)
    (h : SlopeOff T d 0.074 (-B) B) (hB : 41 ≤ B) (s : Bool) (i : Fin 6)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 0.2)
    (hu : Tendsto (outward T s) (𝓝[<] (location d s i)) (𝓝 u))
    (hv : Tendsto (outward T s) (𝓝[>] (location d s i)) (𝓝 v)) :
    |u-Reference.branch (sourcePiece i.castSucc) (cut i)| < tolerance i ℓ ∧
    |v-Reference.branch (sourcePiece i.succ) (cut i)| < tolerance i ℓ := by
  obtain ⟨⟨x,hx,hex,hxc,hxl⟩,⟨y,hy,hey,hyc,hyl⟩⟩ := both_points ht hd hb s i hl hl'
  obtain ⟨hs₁,hs₂⟩ := slow_near hd h hB s i hl hl'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := junction i
  have hp : ℓ+width i ≤ 0.21 := by linarith only [hl',(cut_range i).2.2]
  have hx₀ : x < cut i ∧ x < location d s i := lt_min_iff.mp hx.2
  have hy₀ : cut i < y ∧ location d s i < y := max_lt_iff.mp hy.1
  have hxl' : x ∈ Ioo (left d s i - ℓ) (location d s i) := ⟨hx.1,hx₀.2⟩
  have hyr : y ∈ Ioo (location d s i) (right d s i + ℓ) := ⟨hy₀.2,hy.2⟩
  have h₅ := hs₁.bound hxl' (Ioo_mem_nhdsLT (hxl'.1.trans hxl'.2)) nhdsWithin_le_nhds hu
  have h₆ := hs₂.bound hyr (Ioo_mem_nhdsGT (hyr.1.trans hyr.2)) nhdsWithin_le_nhds hv
  have fin (j : Fin 7) (w z : ℝ) (hz : z ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1)
      (he : cut i ∈ Icc (sourcePiece j).1 (sourcePiece j).2.1)
      (e₁ : |outward I94 s z - outward T s z| < separation i ℓ) (e₂ : |z-cut i| ≤ ℓ+width i)
      (e₃ : |z-location d s i| ≤ ℓ+width i)
      (e₄ : |w-outward T s z| ≤ 0.074*|location d s i-z|) :
      |w-Reference.branch (sourcePiece j) (cut i)| < tolerance i ℓ := by
    rw [reference_outward,reference_cell j hz,abs_sub_comm] at e₁
    have hk := branch_change (piece_safe j) (Ioo_subset_Icc_self hz) he
    have hm := abs_sub_le w (outward T s z) (Reference.branch (sourcePiece j) z)
    have hn := abs_sub_le w (Reference.branch (sourcePiece j) z) (Reference.branch (sourcePiece j) (cut i))
    rw [abs_sub_comm (location d s i)] at e₄
    unfold tolerance
    linarith only [e₁,e₂,e₃,e₄,hk,hm,hn,abs_nonneg (z-cut i)]
  constructor
  · refine fin i.castSucc u x ⟨?_,hx₀.1.trans_eq h₂.symm⟩ ⟨h₃.le,h₂.ge⟩ hex hxc hxl h₅
    linarith only [(piece_room i).1,(abs_le.mp hxc).1,hp]
  refine fin i.succ v y ⟨h₁.trans_lt hy₀.1,?_⟩ ⟨h₁.le,h₄.le⟩ hey hyc hyl h₆
  linarith only [(piece_room i).2,(abs_le.mp hyc).2,hp]

/-- The numerical evaluation with `ell = .0001` for `i ≤ 4`, `.01` for `i = 5` and `.2` for `i = 6`. -/
theorem separation_span (i : Fin 6) : separation i (span i) < probeError i := by
  obtain ⟨hl,_,he,hd,ht⟩ := sample_table i
  have hp := density_sample i (x:=cut i+width i+span i) (by
    have hw : 0 ≤ width i := by fin_cases i <;> norm_num [width,Matrix.cons_val]
    rw [abs_of_nonneg (by linarith only [(cut_range i).1,hl,hw])])
  have hA : 0 < span i*dens classical (cut i+width i+span i) := mul_pos hl (dens_pos _)
  rw [separation,div_lt_iff₀ (Real.sqrt_pos.mpr hA)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt hA.le]
  refine ht.trans_le ?_
  have := mul_le_mul_of_nonneg_left hp (show 0 ≤ span i*(probeError i)^2 by positivity)
  linarith only [this]

theorem tolerance_heights (i : Fin 6) : 2*tolerance i (span i) + rounding i < heightError i := by
  have h := (numerical_margin i).1
  have hs := separation_span i
  unfold traceError at h
  unfold tolerance
  linarith only [h,hs]

/-- The heights of the table, obtained only from the two limit comparisons above. -/
theorem heights (ht : T ∈ classical.canonical) (hd : narrow d)
    (hb : rms classical.source (offStrip T (align d)) < 1.47e-9)
    (h : SlopeOff T d 0.074 (-B) B) (hB : 41 ≤ B) (s : Bool) (i : Fin 6) :
    (∀ ℓ, 0 < ℓ → ℓ ≤ 0.2 → |gain T d s i - refHeight i| < 2*tolerance i ℓ) ∧
    |gain T d s i - target i| < heightError i := by
  obtain ⟨u,v,hu,hv,he⟩ := traces_actual ht s (location d s i)
  have hh : ∀ ℓ, 0 < ℓ → ℓ ≤ 0.2 → |gain T d s i - refHeight i| < 2*tolerance i ℓ := by
    intro ℓ hl hl'
    obtain ⟨h₁,h₂⟩ := one_sided ht hd hb h hB s i hl hl' hu hv
    rw [gain,signedCut,←he,refHeight,abs_lt]
    constructor <;> linarith only [(abs_lt.mp h₁).1,(abs_lt.mp h₁).2,(abs_lt.mp h₂).1,(abs_lt.mp h₂).2]
  refine ⟨hh,?_⟩
  have h₁ := hh (span i) (sample_table i).1 (sample_table i).2.1
  have h₂ := abs_sub_le (gain T d s i) (refHeight i) (target i)
  linarith only [h₁,h₂,refHeight_error i,tolerance_heights i]

end Wits.Gaussian.V14.Inward.Jumps.Printed
end
end

/- Source module: CJGeometry_S -/
@[expose] public section

/-! `PriorGeometryAndRows` gives, with one displacement vector, the six jumps per side, the exceptional strips and
the slope bounds of every canonical optimum. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace Arc.Ledger
open Reach Remote MatrixProof Joint Outer.Debit
set_option maxHeartbeats 9000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {d e : Fin 12 → ℝ} {S T U V h : ℝ → ℝ} {θ r x C C' : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

/-- `t' < .074` from the sixth switch up to its right trace (Lemma cont6:incoming, row [12.4,72]). -/
theorem terminal_right (hu : U ∈ classical.canonical) (hr : r ∈ Icc (40.34:ℝ) 40.40)
    (ha : U r ∈ Icc (44.49:ℝ) 44.66) (hv : R (classical.fit U) (U r) < 0.22)
    (hj : 4.2 ≤ U r-leftSignal U r) :
    ∀ x ∈ Ioo r 44.49, DifferentiableAt ℝ U x ∧ 0 < deriv U x ∧ deriv U x < 0.074 := by
  obtain ⟨y,_,hp,_,hs⟩ := Local.Low.Incoming.continuation_row2 hu rfl
    (show classical.k^2 = 0.04 by norm_num [classical])
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
    ⟨by linarith only [hr.2,ha.1],by linarith only [hr.1,ha.2]⟩ (hv.le.trans (by norm_num)) hj
  intro x hx
  have hy : U r < y := hp.2.2.1
  obtain ⟨h₁,h₂,h₃⟩ := hs x ⟨hx.1,by linarith only [hx.2,ha.1,hy]⟩
  exact ⟨h₁.differentiableAt,h₂,h₃⟩

/-- The right trace of the sixth jump, its risk and the slope beyond it, on either side. -/
theorem terminal_side (ht : T ∈ classical.canonical) (a : LocalData T θ c u) (s : Bool)
    (hu : V ∈ classical.canonical) (he : orient s T =ᵐ[classical.source] V)
    (hj : 4.2 ≤ V (Outer.Debit.position s c)-leftSignal V (Outer.Debit.position s c)) :
    V (Outer.Debit.position s c) = u s ∧
    ∀ x ∈ Ioo (Outer.Debit.position s c) 44.49,
      DifferentiableAt ℝ V x ∧ 0 < deriv V x ∧ deriv V x < 0.074 := by
  let r := Outer.Debit.position s c
  let b := a.start.region ht
  obtain ⟨h,hd,_⟩ := b.terminal s
  have hb := outer_band ht a s
  have hc : Outer.Debit.position s c ∈ Icc (40.34:ℝ) 40.40 := by
    have h₀ := ((Joint.enter a ht).cells ht).1.endpoints
    rw [hi,lo,reroute] at h₀
    cases s
    · exact ⟨by change 40.34 ≤ -(c 1); exact le_trans (by norm_num) h₀.1.1,
        by change -(c 1) ≤ 40.40; exact le_trans h₀.1.2 (by norm_num)⟩
    exact ⟨le_trans (by norm_num) h₀.2.1,le_trans h₀.2.2 (by norm_num)⟩
  have hf : classical.fit V = orient s (classical.fit T) := by
    have hfit : classical.fit V = classical.fit (orient s T) :=
      congrArg post (Measure.map_congr he.symm)
    rw [hfit]
    cases s
    · exact reflect_fit classical ht.1.sig
    rfl
  have hv (x : ℝ) : Opt (classical.k^2) (R (orient s (classical.fit T))) x (V x) := by
    rw [←hf]
    exact (Remote.canonical_policy hu).opt x
  have hn : ∀ x ∈ Ioo r 49.4, V x = orient s T x := fun x hx => (outer_analytic ht a s hx).2.2.2 _ (hv x)
  have hw : ∀ᶠ x in 𝓝[>] r, x ∈ Ioo r (r+3.25) :=
    Ioo_mem_nhdsGT (by linarith)
  have hlim : V r = u s := by
    apply tendsto_nhds_unique (hu.2.2 r)
    have hg : Tendsto (fun x : ℝ => u s+0.074*(x-r)) (𝓝[>] r) (𝓝 (u s)) := by
      have : Tendsto (fun x : ℝ => u s+0.074*(x-r)) (𝓝 r) (𝓝 (u s+0.074*(r-r))) :=
        Continuous.tendsto (by fun_prop) r
      rw [sub_self,mul_zero,add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · filter_upwards [hw] with x hx
      have hx' : x ∈ Ioo r 49.4 := ⟨hx.1,by linarith only [hx.2,hc.2,show r = Outer.Debit.position s c from rfl]⟩
      rw [hn x hx']
      exact (hb.band x hx').1
    filter_upwards [hw] with x hx
    have hx' : x ∈ Ioo r 49.4 := ⟨hx.1,by linarith only [hx.2,hc.2,show r = Outer.Debit.position s c from rfl]⟩
    rw [hn x hx']
    exact h.near x ⟨hx.1,hx.2.le⟩
  refine ⟨hlim,terminal_right hu hc ?_ ?_ hj⟩
  · rw [show V (Outer.Debit.position s c) = u s from hlim]
    exact hb.anchor
  rw [show V (Outer.Debit.position s c) = u s from hlim,hf]
  exact h.trace

theorem sixth_gain (hc : ClosedSix V e) (hl : location e true 5 = r) :
    4.2 ≤ V r-leftSignal V r := by
  have h := ((hc.1.1 true).2.2 5).2.2.2.2.2
  have he : signedCut e true 5 = r := hl
  rw [gain,he] at h
  have := (abs_lt.mp h).1
  change -(0.40:ℝ) < _-8.45 at this
  linarith only [this]

theorem SlopeOff.weaken (h : SlopeOff T d C x r) (hC : C ≤ C') : SlopeOff T d C' x r :=
  fun y hy hn => ⟨(h y hy hn).1,(h y hy hn).2.trans hC⟩

/-- The strict form of `SlopeOff`. -/
def StrictOff (T : ℝ → ℝ) (d : Fin 12 → ℝ) (C : ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, (∀ s i, x ≠ signedCut d s i) → DifferentiableAt ℝ T x ∧ |deriv T x| < C

theorem StrictOff.le (h : StrictOff T d C x r) : SlopeOff T d C x r :=
  fun y hy hn => ⟨(h y hy hn).1,(h y hy hn).2.le⟩

theorem StrictOff.rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) {a b : ℝ} (h : StrictOff T d C a b) :
    StrictOff U (reversed d) C (-b) (-a) := by
  intro x hx hn
  refine flip_slopes (P:=fun r => |r| < C) ht hu he (isOpen_off d a b)
    (fun y hy => h y hy.1 hy.2) ⟨⟨by linarith only [hx.2],by linarith only [hx.1]⟩,?_⟩
  intro s i hh
  have := hn (!s) i
  rw [neg_signed,Bool.not_not] at this
  exact this (by linarith only [hh])

/-- `|t'| < .074` at every point of `(-44.49, 44.49)` that is not one of the twelve switches. -/
theorem full_slopes (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (hc : ClosedSix T (Arc.offset θ (moves θ c))) :
    StrictOff T (Arc.offset θ (moves θ c)) 0.074 (-44.49) 44.49 := by
  let d := Arc.offset θ (moves θ c)
  intro x hx hn
  have hr := (terminal_side ht a true ht .rfl (sixth_gain hc (outer_edge θ c true))).2
  obtain ⟨U,hu,he⟩ := reflect_rep ht
  have hc' := closed_rev ht hu he hc
  have hl := (terminal_side ht a false hu he
    (sixth_gain hc' ((location_rev d true 5).trans (outer_edge θ c false)))).2
  have e₁ : signedCut d true 5 = Outer.Debit.position true c := outer_edge θ c true
  have e₂ : signedCut d false 5 = -Outer.Debit.position false c := congrArg Neg.neg (outer_edge θ c false)
  rcases lt_trichotomy x (signedCut d false 5) with h|h|h
  · exact flip_slopes (P:=fun m => |m| < 0.074) hu ht (unflip_ae he).symm
      (G:=Ioo (Outer.Debit.position false c) 44.49) isOpen_Ioo (fun y hy => ⟨(hl y hy).1,by
        change |deriv U y| < 0.074
        rw [abs_of_pos (hl y hy).2.1]
        exact (hl y hy).2.2⟩) (x:=x) ⟨by linarith only [h,e₂],by linarith only [hx.1]⟩
  · exact (hn false 5 h).elim
  rcases lt_trichotomy x (signedCut d true 5) with h'|h'|h'
  · obtain ⟨h₁,h₂⟩ := inner_slopes (Joint.enter a ht).smooth x ⟨h,h'⟩ hn
    exact ⟨h₁,h₂.trans_lt (by norm_num)⟩
  · exact (hn true 5 h').elim
  have hh := hr x ⟨by linarith only [h',e₁],hx.2⟩
  exact ⟨hh.1,by rw [abs_of_pos hh.2.1];exact hh.2.2⟩

/-- Everything needed for the table and the paragraph on the heights, for one displacement vector. -/
structure Geometry (U : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop where
  closed : ClosedSix U d
  strip : StripData U d
  inner : SlopeOff U d 0.042 (signedCut d false 5) (signedCut d true 5)
  outer : StrictOff U d 0.074 (-44.49) 44.49

theorem Geometry.rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (h : Geometry T d) : Geometry U (reversed d) := by
  refine ⟨closed_rev ht hu he h.closed,strip_data (precise_rev h.strip.1) ?_,?_,?_⟩
  · rw [rms_rev ht he h.strip.1]
    exact h.strip.2.2
  · rw [neg_signed,neg_signed]
    exact h.inner.rev ht hu he
  simpa only [neg_neg] using h.outer.rev ht hu he

theorem geometry_of_cover (ha : Bp.S.PhaseFacts)
    (hj : benchmark-Rule.centralOpt < 4.32112013e-23) (hw : Joint.Cover)
    (hu : U ∈ classical.canonical) : ∃ d, Geometry U d := by
  obtain ⟨T,ht,he,θ,c,u,a⟩ := hw U hu
  obtain ⟨_,_,hθ,hr,_⟩ := p_single_v14 ha hj ht (Joint.witness a ht)
  have hc := Packet.exact_six ht a.localData hθ hr
  have hn := Joint.enter a.localData ht
  have hh : Geometry T (Arc.offset θ (moves θ c)) :=
    ⟨hc,strip_of_radius ht (box_of_budget hn.price hn.zero hn.pin hn.last) hθ hr,
      inner_slopes hn.smooth,full_slopes ht a.localData hc⟩
  rcases he with h'|h'
  · rw [canonical_identical hu ht h']
    exact ⟨_,hh⟩
  exact ⟨_,hh.rev ht hu h'.symm⟩

/-- The only premise is `PriorGeometryAndRows`. -/
theorem geometry_of_prior (hg : PriorGeometryAndRows) (hu : U ∈ classical.canonical) :
    ∃ d, Geometry U d :=
  geometry_of_cover sharp_facts sharp_anchor.2
    (prior_to_cover (Wits.Gaussian.V14.Red.EP.prior_from_rows hg)) hu

end Wits.Gaussian.V14.Inward.Jumps.Printed
end
end

/- Source module: CJPrinted -/
@[expose] public section

/-! Section 6.3 of the manuscript: the table before Eq. (eq:reference), the exceptional set B and the paragraph "Jump heights".
`mirror s x` is `x` on the right side (`s = true`) and `-x` on the left side, so `r s i` is a distance to the origin.
`Gain.jumps U` is the set where the left limit `leftSignal U` is smaller than the value of the right-continuous version `U`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace Arc.Ledger
open Reach Remote MatrixProof Joint Outer.Debit
set_option maxHeartbeats 9000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {d e : Fin 12 → ℝ} {S T U V h : ℝ → ℝ} {x : ℝ} {r : Bool → Fin 6 → ℝ}

/-- The height of the jump of `U` at distance `x` from the origin on side `s`. -/
def jumpHeight (U : ℝ → ℝ) (s : Bool) (x : ℝ) := U (mirror s x) - leftSignal U (mirror s x)

/-- `B`: the union of the twelve closed intervals between a switch of the benchmark and the corresponding switch. -/
def exceptional (r : Bool → Fin 6 → ℝ) : Set ℝ :=
  ⋃ s : Bool, ⋃ i : Fin 6, uIcc (mirror s (cut i)) (mirror s (r s i))

/-- The table before Eq. (eq:reference), for a nondecreasing right-continuous version `U`. -/
structure Table (U : ℝ → ℝ) (r : Bool → Fin 6 → ℝ) : Prop where
  outwards : ∀ s, StrictMono (r s)
  all_jumps : ∀ s x, (mirror s x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4) ↔ x ∈ range (r s)
  exactly_six : ∀ s, Set.ncard {x : ℝ | mirror s x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = 6
  none_at_zero : (0:ℝ) ∉ Gain.jumps U
  distances : ∀ s i, |r s i - ![3.294624624,9.963610305,16.872317121,24.168841239,31.97209689,40.371663] i| <
    ![2e-9,2e-9,2e-9,5e-9,3e-7,0.00012] i
  heights : ∀ s i, |jumpHeight U s (r s i) - ![6.3347,6.5099,6.8376,7.2878,7.833,8.45] i| <
    ![0.0005,0.0005,0.0005,0.0005,0.006,0.40] i
  increasing : ∀ s, StrictMono fun i => jumpHeight U s (r s i)

/-- The comparison with the benchmark `I94` used for the table. `S` is the given optimal signal, `U` its version. -/
structure Comparison (S U : ℝ → ℝ) (r : Bool → Fin 6 → ℝ) : Prop where
  displacements : ∀ s i, |r s i - cut i| ≤ ![1.04e-9,1.08e-9,1.27e-9,4.56e-9,2.73e-7,1.19e-4] i
  probability : classical.source.real (exceptional r) < 1.57e-10
  distance : rms classical.source
    ((Icc (-49.4) 49.4 \ exceptional r).indicator (fun x => I94 x - S x)) < 1.47e-9
  /-- `|t'| ≤ .042` between the sixth switches of the two sides. -/
  inner_slope : ∀ x ∈ Ioo (-(r false 5)) (r true 5), (∀ s i, x ≠ mirror s (r s i)) →
    DifferentiableAt ℝ U x ∧ |deriv U x| ≤ 0.042
  /-- `|t'| < .074`, also beyond the sixth switches. -/
  slope : ∀ x ∈ Ioo (-44.49 : ℝ) 44.49, (∀ s i, x ≠ mirror s (r s i)) →
    DifferentiableAt ℝ U x ∧ |deriv U x| < 0.074
  /-- On either side of the interval between the switches, at distance less than `ell`, the signals differ
      somewhere by less than `epsilon / sqrt (ell f(a_i+w_i+ell))`, and both switches are within `ell+w_i`. -/
  agreement : ∀ s i ℓ, 0 < ℓ → ℓ ≤ 0.2 →
    (∃ x ∈ Ioo (min (cut i) (r s i) - ℓ) (min (cut i) (r s i)),
      |outward I94 s x - outward U s x| < separation i ℓ ∧ |x-cut i| ≤ ℓ+width i ∧ |x-r s i| ≤ ℓ+width i) ∧
    (∃ x ∈ Ioo (max (cut i) (r s i)) (max (cut i) (r s i) + ℓ),
      |outward I94 s x - outward U s x| < separation i ℓ ∧ |x-cut i| ≤ ℓ+width i ∧ |x-r s i| ≤ ℓ+width i)
  /-- Both one-sided limits of the benchmark at `a_i` and of the optimum at `r_i`, their differences and the heights. -/
  limits : ∀ s i, ∃ u v u' v' : ℝ,
    Tendsto (outward I94 s) (𝓝[<] (cut i)) (𝓝 u) ∧ Tendsto (outward I94 s) (𝓝[>] (cut i)) (𝓝 v) ∧
    Tendsto (outward U s) (𝓝[<] (r s i)) (𝓝 u') ∧ Tendsto (outward U s) (𝓝[>] (r s i)) (𝓝 v') ∧
    v'-u' = jumpHeight U s (r s i) ∧
    |(v-u) - ![6.3347,6.5099,6.8376,7.2878,7.833,8.45] i| ≤ rounding i ∧
    ∀ ℓ, 0 < ℓ → ℓ ≤ 0.2 → |u'-u| < tolerance i ℓ ∧ |v'-v| < tolerance i ℓ

theorem table_of_closed (h : ClosedSix U d) : Table U (location d) := by
  refine ⟨fun s => (h.1.1 s).1,h.2,exact_count h,h.1.2.1,fun s i => ((h.1.1 s).2.2 i).2.2.2.2.1,
    fun s i => ((h.1.1 s).2.2 i).2.2.2.2.2,fun s => (h.1.1 s).2.1⟩

theorem center_key (s : Bool) (i : Fin 6) : center (key s i) = mirror s (cut i) := by
  cases s <;> simp [Strips.center,side_key,level_key,mirror]

theorem center_moved (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :
    center (key s i)+d (key s i) = mirror s (location d s i) := by
  rw [center_key]
  cases s <;> simp only [location,mirror,Bool.false_eq_true,if_false,if_true] <;> ring

/-- The closed intervals and the open bands of the certificates differ by a null set. -/
theorem exceptional_ae (d : Fin 12 → ℝ) :
    exceptional (location d) =ᵐ[classical.source] ⋃ k, band d k := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have he : (⋃ k, band d k) = ⋃ s : Bool, ⋃ i : Fin 6, band d (key s i) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨side k,level k,by rwa [key_round]⟩
    rintro ⟨s,i,h⟩
    exact ⟨_,h⟩
  rw [he]
  refine EventuallyEq.countable_iUnion fun s => EventuallyEq.countable_iUnion fun i => ?_
  rw [band,center_moved,center_key]
  exact Ioo_ae_eq_Icc.symm

theorem mid_eq : mid = Icc (-49.4 : ℝ) 49.4 := by
  ext x
  rw [mem_Icc,← abs_le]
  exact (not_lt : ¬ (49.4:ℝ) < |x| ↔ |x| ≤ 49.4)

theorem comparison (hu : U ∈ classical.canonical) (he : S =ᵐ[classical.source] U) (g : Geometry U d) :
    Comparison S U (location d) := by
  have hd := g.strip.1.narrower
  obtain ⟨hp,hq⟩ := g.strip.transfer he
  have hb := g.strip.2.2
  have hs := g.outer.le
  have ha := exceptional_ae d
  refine ⟨fun s i => location_close hd s i,?_,?_,g.inner,g.outer,
    fun s i ℓ hl hl' => both_points hu hd hb s i hl hl',?_⟩
  · rwa [measureReal_congr ha]
  · refine Eq.trans_lt ?_ hq
    unfold rms
    congr 1
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    have hx' : x ∈ exceptional (location d) ↔ x ∈ ⋃ k, band d k := hx
    have hm : x ∈ Icc (-49.4 : ℝ) 49.4 \ exceptional (location d) ↔ x ∈ mid \ ⋃ k, band d k := by
      rw [mem_diff,mem_diff,mid_eq,hx']
    by_cases h : x ∈ mid \ ⋃ k, band d k
    · rw [indicator_of_mem h,indicator_of_mem (hm.mpr h)]
    rw [indicator_of_notMem h,indicator_of_notMem (mt hm.mp h)]
  intro s i
  obtain ⟨u,v,hl,hr,hh⟩ := traces_actual hu s (location d s i)
  exact ⟨_,_,u,v,(reference_limits s i).1,(reference_limits s i).2,hl,hr,hh,refHeight_error i,
    fun ℓ h₁ h₂ => one_sided hu hd hb hs (by norm_num) s i h₁ h₂ hl hr⟩

/-- `|iota'| < .04` in `D`, except at the twelve switches and at the origin. -/
theorem benchmark_slope (hx : |x| ≤ 49.4) (h₀ : x ≠ 0) (hn : ∀ s i, x ≠ mirror s (cut i)) :
    DifferentiableAt ℝ I94 x ∧ |deriv I94 x| < 0.04 := reference_slope hx h₀ hn

/-- The last sentence of the paragraph: with `ell = .0001` (`i ≤ 4`), `.01` (`i = 5`), `.2` (`i = 6`)
    twice the error of a one-sided limit, plus the rounding of the benchmark height, is below the printed radius. -/
theorem paragraph_evaluation (i : Fin 6) :
    2*(1.47e-9/Real.sqrt (![0.0001,0.0001,0.0001,0.0001,0.01,0.2] i *
        Central.dens classical (cut i+width i+![0.0001,0.0001,0.0001,0.0001,0.01,0.2] i)) +
      0.12*(![0.0001,0.0001,0.0001,0.0001,0.01,0.2] i+width i)) + rounding i <
    ![0.0005,0.0005,0.0005,0.0005,0.006,0.40] i := tolerance_heights i

/-- For every canonical optimum. The only premise is `PriorGeometryAndRows`. -/
theorem jumps_of_canonical (hg : PriorGeometryAndRows) (hu : U ∈ classical.canonical) :
    ∃ r, Table U r ∧ Comparison U U r := by
  obtain ⟨d,g⟩ := geometry_of_prior hg hu
  exact ⟨_,table_of_closed g.closed,comparison hu .rfl g⟩

/-- The table, the exceptional set and the one-sided limits for every optimal pair `(S,h)`. -/
theorem jumps_of_optimal (hg : PriorGeometryAndRows)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ ∃ r, Table U r ∧ Comparison S U r := by
  obtain ⟨q,hq,he⟩ := classical.exact_optimal_rep hs hp
  have hu := (classical.in_canonical hq).1
  obtain ⟨d,g⟩ := geometry_of_prior hg hu
  exact ⟨_,hu,he.1,_,table_of_closed g.closed,comparison hu he.1 g⟩

/-- The table alone follows from the first conclusion of `sharp_from_tables`. -/
theorem table_of_sharp {Q : Prop}
    (hc : (∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ (∃ d, ClosedSix U d) ∧
      ∀ s, Set.ncard {x : ℝ | mirror s x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = 6) ∧ Q) :
    ∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ ∃ r, Table U r := by
  obtain ⟨⟨U,hu,he,⟨d,hd⟩,_⟩,_⟩ := hc
  exact ⟨U,hu,he,_,table_of_closed hd⟩

end Wits.Gaussian.V14.Inward.Jumps.Printed
end
end
