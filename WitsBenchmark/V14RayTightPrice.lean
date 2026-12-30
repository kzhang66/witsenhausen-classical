/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14RayQuick
public import WitsBenchmark.V14RayLowFalse_M
public import Wits.CanonicalPoints
public import Wits.Central
public import Wits.GainInverse
public import Wits.GainMass
public import Wits.GaussianRisk
public import Wits.RemoteLog
public import Wits.SharpContact
public import Wits.Suffix
public import Wits.TraceCheck

public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterGapCheck
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast


/- Source module: V14RayBox -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

namespace Box
variable {a b l r v w d : ℕ} {u z : ℝ}

def spread (a b l r : ℕ) := max (r-a) (b-l)
def floorCode (l r : ℕ) :=
  10^13 * (33800000000 * smallQuick (spread 446058 446115 l r)) / (1000 * Rule.S)
def subtotal (a b l r w : ℕ) :=
  harmCode (normalQuick (spread a b l r)) (floorCode l r) w * (10000*a-4464310000)^2

theorem coord_add (a b : ℕ) : coord (a+b) = coord a + coord b := by
  rw [coord,coord,coord,Nat.cast_add,add_div]

theorem coord_mono (h : a ≤ b) : coord a ≤ coord b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem bound_gap (hv : u ∈ Icc (coord a) (coord b)) (hz : z ∈ Icc (coord l) (coord r)) :
    |z-u| ≤ coord (spread a b l r) := by
  have ha := coord_mono (show r ≤ a + spread a b l r by unfold spread; omega)
  have hb := coord_mono (show b ≤ l + spread a b l r by unfold spread; omega)
  rw [coord_add] at ha hb
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hz.1,hz.2,hv.1,hv.2]

theorem lower_normal (h : |z-u| ≤ coord d) : unit (smallQuick d) ≤ φ u z := by
  rw [smallQuick_eq]
  have hn := small_le (x:=0) (y:=coord d) (n:=d) (by rw [sub_zero];rfl)
  refine hn.trans ?_
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) (by positivity)

theorem lower_core {c : ℝ} (hc : c ∈ Icc (coord 446058) (coord 446115))
    (hz : z ∈ Icc (coord l) (coord r)) (i : Bool) :
    (floorCode l r:ℝ)/10^36 ≤ (rates i).A * φ c z := by
  have h := rescale (33800000000 * smallQuick (spread 446058 446115 l r))
  rw [u_mul] at h
  have ha : 3.38e-16 ≤ (rates i).A := by cases i <;> norm_num [rates]
  have hs := lower_normal (bound_gap hc hz)
  have hg := mul_le_mul ha hs (by exact unit_nonneg _) (rates_ok i).1.le
  rw [floorCode,div_le_iff₀ (by norm_num : (0:ℝ)<10^36)]
  push_cast at h
  linarith only [h,hg]

theorem loc_l (i : Bool) : (rates i).l ∈ Icc (coord 446058) (coord 446115) := by
  cases i <;> norm_num [rates,coord,mem_Icc]

theorem loc_u (i : Bool) : (rates i).u ∈ Icc (coord 446058) (coord 446115) := by
  cases i <;> norm_num [rates,coord,mem_Icc]

theorem mean_cap (i : Bool) : (rates i).G ≤ 44.6431 := by
  cases i <;> norm_num [rates]

theorem cap_upper (i : Bool) (z : ℝ) : upperMean (rates i) z ≤ 44.6431 := by
  have ha := (rates_ok i).2.2.2.2.2.2
  refine le_trans ?_ (mean_cap i)
  unfold upperMean
  split_ifs
  · refine le_trans (sub_le_self _ ?_) ha
    have hf : 0 < farUpper (rates i) z :=
      mul_pos (mul_pos (rates_ok i).2.2.1 (rates_ok i).2.1) (phi_pos ..)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (rates_ok i).2.2.2.2.2.1) (near_pos _))
      (add_nonneg (near_pos _) hf.le)
  · exact ha
  exact le_rfl

theorem subtotal_le (hv : u ∈ Icc (coord a) (coord b)) (hz : z ∈ Icc (coord l) (coord r))
    (hy : 0 < y) (hp : (floorCode l r:ℝ)/10^36 ≤ y) (hx : x ≤ 44.6431)
    (ht : 0 ≤ t) (hw : t ≤ (w:ℝ)/10^33) :
    (subtotal a b l r w:ℝ)/10^29 ≤ rate (φ u z) y t * (max 0 (u-x))^2 := by
  have ha := code_le (spread a b l r)
  rw [←smallQuick_eq] at ha
  have he : (normalQuick (spread a b l r):ℝ)/10^13 ≤ φ u z :=
    ha.trans (lower_normal (bound_gap hv hz))
  have hh := (raw_le _ _ w (phi_pos ..) hy he hp).trans (rate_down hy (phi_pos ..) ht hw)
  have hd : (↑(10000*a-4464310000:ℕ):ℝ)/10^8 ≤ max 0 (u-x) := by
    rcases le_total 4464310000 (10000*a) with h|h
    · rw [Nat.cast_sub h]
      push_cast
      refine le_trans ?_ (le_max_right _ _)
      have hb := hv.1
      unfold coord at hb
      linarith only [hx,hb]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  refine le_trans ?_ (mul_le_mul hh (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hd 2)
    (sq_nonneg _) (le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hh))
  unfold subtotal
  push_cast
  exact le_of_eq (by ring)
end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayBulk -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Box
variable {p : Row} {v N : ℕ}

def ordered (i : Bool) (m : ℕ) :=
  decide (H i m 0 + 6825 ≤ 102362000 ∧ H i m 200 + 6825 ≤ 3559300 ∧
    rises (H i m) 53900 0 = false ∧ rises (H i m) 55000 199 = true)

theorem ordered_ok (i : Bool) : scan (ordered i) 10 = true := by cases i <;> decide +kernel

theorem anchors (i : Bool) (hm : m ≤ 9) :
    H i m 0 + 6825 ≤ 102362000 ∧ H i m 200 + 6825 ≤ 3559300 ∧
    rises (H i m) 53900 0 = false ∧ rises (H i m) 55000 199 = true :=
  of_decide_eq_true (scan_elim (ordered_ok i) (show m < 10 by omega))

theorem lower_end (i : Bool) :
    L i 40 + 3725 ≤ 133460000 ∧ rises (L i) 44900 39 = true := by
  cases i <;> decide +kernel

theorem no_rise (h : ∀ x, x+2 ≤ N → curved p x = true) (hr : rises p v 0 = false)
    (hk : k < N) : rises p v k = false := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    have hx := h k (by omega)
    have ht := ih (by omega)
    simp only [curved,rises,decide_eq_true_eq,decide_eq_false_iff_not] at hx ht ⊢
    rw [show k+1+1=k+2 by omega]
    omega

theorem at_first (h : ∀ x, x+2 ≤ N → curved p x = true) (hr : rises p v 0 = false) :
    peak p v N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [peak,no_rise h hr (show N < N+1 by omega)]
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ih (fun x hx => h x (by omega))

theorem rise_le (p : Row) {s v : ℕ} (h : s ≤ v) (k : ℕ)
    (hr : rises p s k = true) : rises p v k = true := by
  simp only [rises,decide_eq_true_eq] at hr ⊢
  omega

theorem front_peak (i : Bool) (hm : m ≤ 9) (hn : n ≤ 4400) :
    peak (H i m) (49500+n) 200 = 0 := by
  apply at_first (high_shape i hm)
  have h := (anchors i hm).2.2.1
  simp only [rises,decide_eq_false_iff_not] at h ⊢
  omega

theorem rear_peak (i : Bool) (hm : m ≤ 9) (hn : 5500 ≤ n) :
    peak (H i m) (49500+n) 200 = 200 := by
  rw [show 200 = 199+1 by decide,peak,if_pos (rise_le _ (by omega : 55000 ≤ 49500+n) _ (anchors i hm).2.2.2)]

theorem low_peak (i : Bool) (hn : 410 ≤ n) : peak (L i) (44490+n) 40 = 40 := by
  rw [show 40 = 39+1 by decide,peak,if_pos (rise_le _ (by omega : 44900 ≤ 44490+n) _ (lower_end i).2)]
end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Box
open Finset

def credit (a b z s lo wid count w : ℕ) :=
  wid * fold (fun j => subtotal a b (z+s*(lo+j*wid)) (z+s*(lo+j*wid+wid)) w) count

def lowerBill (a b lo wid count : ℕ) :=
  credit (444900+10*a) (444900+10*b) 380000 20 lo wid count 63541143410104

def upperBill (a b lo wid count : ℕ) :=
  credit (495000+10*a) (495000+10*b) 470000 100 lo wid count 25426628016

theorem group_rows (f : ℕ → ℝ) (lo wid count : ℕ) :
    (∑ k ∈ range (count*wid), f (lo+k)) =
    ∑ j ∈ range count, ∑ k ∈ range wid, f (lo+j*wid+k) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    conv_rhs => rw [sum_range_succ]
    simp only [add_assoc]

theorem cover (f : ℕ → ℝ) (q : Row) {lo wid count N : ℕ} {c : ℝ}
    (hn : ∀ j, 0 ≤ f j) (hs : lo + count*wid ≤ N)
    (hq : ∀ j < count, ∀ k < wid, c * q j ≤ f (lo+j*wid+k)) :
    c * (↑(wid * fold q count:ℕ):ℝ) ≤ ∑ k ∈ range N, f k := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun k _ _ => hn k))
  rw [sum_range_add,group_rows]
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun k _ => hn k))
  rw [Nat.cast_mul,fold_eq,Nat.cast_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  refine le_trans ?_ (sum_le_sum (fun k hk => hq j (mem_range.mp hj) k (mem_range.mp hk)))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem vlow {a b n : ℕ} (ha : a ≤ n) (hb : n ≤ b) :
    node 44.49 n ∈ Icc (coord (444900+10*a)) (coord (444900+10*b)) := by
  have h : node 44.49 n = coord (444900+10*n) := by
    unfold node coord
    push_cast
    ring
  rw [h]
  exact ⟨coord_mono (by omega),coord_mono (by omega)⟩

theorem vhigh {a b n : ℕ} (ha : a ≤ n) (hb : n ≤ b) :
    node 49.5 n ∈ Icc (coord (495000+10*a)) (coord (495000+10*b)) := by
  have h : node 49.5 n = coord (495000+10*n) := by
    unfold node coord
    push_cast
    ring
  rw [h]
  exact ⟨coord_mono (by omega),coord_mono (by omega)⟩

theorem ylow {δ : ℝ} (hd : δ ∈ Icc (0:ℝ) 0.002) (u : ℕ) {k wid : ℕ} (hk : k < wid) :
    mesh 38 0.002 (u+k+1) - δ ∈
      Icc (coord (380000+20*u)) (coord (380000+20*(u+wid))) := by
  have hr : (k:ℝ)+1 ≤ wid := by exact_mod_cast hk
  unfold mesh coord
  push_cast
  constructor <;> linarith only [hd.1,hd.2,hr,Nat.cast_nonneg (α:=ℝ) k]

theorem yhigh (u : ℕ) {k wid : ℕ} (hk : k < wid) :
    mesh 47 0.01 (u+k+1) - 0.005 ∈
      Icc (coord (470000+100*u)) (coord (470000+100*(u+wid))) := by
  have hr : (k:ℝ)+1 ≤ wid := by exact_mod_cast hk
  unfold mesh coord
  push_cast
  constructor <;> linarith only [hr,Nat.cast_nonneg (α:=ℝ) k]

theorem lower_low {a b lo wid count n : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (hs : lo + count*wid ≤ 7500) (i : Bool) :
    (0.002*0.99992/10^29) * (lowerBill a b lo wid count:ℝ) ≤ lowBill i n := by
  unfold lowerBill credit lowBill bill
  refine cover _ _ ?_ hs ?_
  swap
  · intro j _ k hk
    let z := mesh 38 0.002 (lo+j*wid+k+1)
    have h₁ := ylow (δ:=0) (by norm_num) (lo+j*wid) hk
    rw [sub_zero] at h₁
    have h₂ := ylow (δ:=0.002) (by norm_num) (lo+j*wid) hk
    have hf : (floorCode (380000+20*(lo+j*wid)) (380000+20*(lo+j*wid+wid)):ℝ)/10^36 ≤
        floor (rates i) z := by
      unfold floor
      refine le_trans ?_ (le_add_of_nonneg_right (near_pos _))
      rw [mul_min_of_nonneg _ _ (rates_ok i).1.le]
      exact le_min (lower_core (loc_l i) h₁ i) (lower_core (loc_u i) h₂ i)
    have h₃ := subtotal_le (vlow ha hb)
      (ylow (δ:=0.001) (by norm_num) (lo+j*wid) hk) (floor_positive i z) hf
      (cap_upper i z) (by norm_num [shareAll] : 0 ≤ shareAll)
      (by norm_num [shareAll] : shareAll ≤ (↑(63541143410104:ℕ):ℝ)/10^33)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    conv_rhs => rw [lowTerm,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (by norm_num)
  intro j
  unfold lowTerm
  exact mul_nonneg (mul_nonneg (by norm_num)
    (harm_pos (fun _ => floor_positive i _) (by norm_num [shareAll]) _ _).le)
    (sq_nonneg _)

theorem upper_high {a b lo wid count n m : ℕ} (ha : a ≤ n) (hb : n ≤ b) (hm : m ≤ 9)
    (hs : lo + count*wid ≤ 600) (i : Bool) :
    0.99987*((0.01*0.99930/10^29) * (upperBill a b lo wid count:ℝ)) ≤ highBill i m n := by
  unfold upperBill credit highBill bill
  refine mul_le_mul_of_nonneg_left (cover _ _ ?_ hs ?_) (by norm_num)
  · intro j
    unfold highTerm
    exact mul_nonneg (mul_nonneg (by norm_num)
      (harm_pos (D:=(highWindow i).density) (fun _ => mul_pos (rates_ok i).1 (phi_pos ..))
        (by unfold amount; positivity) _ _).le) (sq_nonneg _)
  intro j _ k hk
  have h₁ := yhigh (lo+j*wid) hk
  have hw : amount (10*m) ≤ (↑(25426628016:ℕ):ℝ)/10^33 :=
    (level_order (a:=0) (b:=m) (by omega) (by omega)).trans_eq (by rfl)
  have h₃ := subtotal_le (vhigh ha hb) h₁ (mul_pos (rates_ok i).1 (phi_pos ..))
    (lower_core (loc_l i) h₁ i) (mean_cap i) (by unfold amount; positivity) hw
  rw [div_mul_eq_mul_div,mul_div_assoc]
  conv_rhs => rw [highTerm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by norm_num)
end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

namespace Box
variable {p : Row} {v g h e c u w a b lo wid count : ℕ}

def highGoal (n : ℕ) := ∀ i, ∀ m ≤ 9,
    request (H i m) (49500+n) (peak (H i m) (49500+n) 200) + 0.000062 ≤ highBill i m n
def lowGoal (n : ℕ) := ∀ i,
    request (L i) (44490+n) (peak (L i) (44490+n) 40) + 0.000031 ≤ lowBill i n

def span (p : ℕ → Prop) (a b : ℕ) := ∀ n, a ≤ n → n ≤ b → p n
theorem join {p : ℕ → Prop} {a b c : ℕ}
    (h₁ : span p a b) (h₂ : span p b c) : span p a c := by
  intro n ha hc
  rcases le_total n b with h|h
  · exact h₁ n ha h
  exact h₂ n h hc

def headOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 600 ∧ b ≤ 4400 ∧
    102362000*highDen ≤ 4*(100+a)^2*highDen + 99987*99930*upperBill a b lo wid count)
def tailOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 600 ∧ 5500 ≤ a ∧
    3559300*highDen ≤ 4*(a-4900)^2*highDen + 99987*99930*upperBill a b lo wid count)
def lowOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 7500 ∧ 410 ≤ a ∧ b ≤ 5010 ∧
    133460000*lowDen ≤ 4*(5910-b)^2*lowDen + 99992*lowerBill a b lo wid count)

theorem cap_charge (hp : p k + e ≤ c) (hd : g ≤ dist v (49400+25*k))
    (ht : c*u ≤ 4*g^2*u+w) : charge p v k e u w = true := by
  apply decide_eq_true
  exact (Nat.mul_le_mul_right u hp).trans (ht.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right u (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left hd 2))) w))

theorem pay_high (ha : a ≤ n) (hb : n ≤ b) (hm : m ≤ 9)
    (hs : lo + count*wid ≤ 600)
    (hc : charge p (49500+n) k 6825 highDen (99987*99930*upperBill a b lo wid count) = true)
    (i : Bool) :
    request p (49500+n) k + 0.000062 ≤ highBill i m n := by
  have he := real_charge hc (by norm_num [highDen])
  refine le_trans ?_ (upper_high ha hb hm hs i)
  unfold highDen at he
  push_cast at he
  linarith only [he]

theorem head_span (h : headOK a b lo wid count = true) : span highGoal a b := by
  intro n ha hb i m hm
  unfold headOK at h
  obtain ⟨hs,hb',ht⟩ := of_decide_eq_true h
  rw [front_peak i hm (hb.trans hb')]
  refine pay_high ha hb hm hs (cap_charge (anchors i hm).1 ?_ ht) i
  unfold dist
  omega

theorem tail_span (h : tailOK a b lo wid count = true) : span highGoal a b := by
  intro n ha hb i m hm
  unfold tailOK at h
  obtain ⟨hs,ha',ht⟩ := of_decide_eq_true h
  rw [rear_peak i hm (ha'.trans ha)]
  refine pay_high ha hb hm hs (cap_charge (anchors i hm).2.1 ?_ ht) i
  unfold dist
  omega

theorem low_span (h : lowOK a b lo wid count = true) : span lowGoal a b := by
  intro n ha hb i
  unfold lowOK at h
  obtain ⟨hs,ha',hb',ht⟩ := of_decide_eq_true h
  rw [low_peak i (ha'.trans ha)]
  have hc := cap_charge (v:=44490+n) (lower_end i).1 (by unfold dist;omega) ht
  have he := real_charge hc (by norm_num [lowDen])
  refine le_trans ?_ (lower_low ha hb hs i)
  unfold lowDen at he
  push_cast at he
  linarith only [he]

end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayMeanRect -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

namespace Box
variable {p : Row} {a b l r lo wid count : ℕ} {u z : ℝ}

def meanTop (r : ℕ) := max (meanQuick false r) (meanQuick true r)
def meanCharge (a b l r : ℕ) :=
  harmCode (normalQuick (spread a b l r)) (floorCode l r) 63541143410104 *
    (10000*a-meanTop r)^2
def meanBill (a b lo wid count : ℕ) :=
  wid * fold (fun j => meanCharge (444900+10*a) (444900+10*b)
    (380000+20*(lo+j*wid)) (380000+20*(lo+j*wid+wid))) count

theorem quick_eq (i : Bool) (r : ℕ) : meanQuick i r = meanCode i r := by
  simp only [meanQuick,meanCode,nearQuick,nearBase,upperQuick,upperM,largeQuick_eq,smallQuick_eq]

theorem meanTop_le (i : Bool) (hz : 38 ≤ z) (hr : z ≤ coord r) :
    upperMean (rates i) z ≤ (meanTop r:ℝ)/10^8 := by
  refine (mean_rise i hz hr).trans ((mean_bound i _).trans ?_)
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by norm_num)
  rw [←quick_eq,meanTop]
  cases i
  · exact le_max_left ..
  exact le_max_right ..

theorem join_units {r s : ℕ} {X Y : ℝ}
    (hr : (r:ℝ)/10^13 ≤ X) (hs : (s:ℝ)/10^8 ≤ Y) :
    (↑(r*s^2:ℕ):ℝ)/10^29 ≤ X*Y^2 := by
  refine le_trans ?_ (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hs 2)
    (sq_nonneg _) (le_trans (by positivity) hr))
  push_cast
  exact le_of_eq (by ring)

theorem meanCharge_le (hv : u ∈ Icc (coord a) (coord b))
    (hz : z ∈ Icc (coord l) (coord r)) (hz' : z-0.002 ∈ Icc (coord l) (coord r))
    (hc : z-0.001 ∈ Icc (coord l) (coord r)) (h₀ : 38 ≤ z) (i : Bool) :
    0.002*0.99992/10^29 * (meanCharge a b l r:ℝ) ≤ lowTerm i shareAll u z := by
  have ha := code_le (spread a b l r)
  rw [←smallQuick_eq] at ha
  have he : (normalQuick (spread a b l r):ℝ)/10^13 ≤ φ u (z-0.001) :=
    ha.trans (lower_normal (bound_gap hv hc))
  have hp : (floorCode l r:ℝ)/10^36 ≤ floor (rates i) z := by
    unfold floor
    refine le_trans ?_ (le_add_of_nonneg_right (near_pos _))
    rw [mul_min_of_nonneg _ _ (rates_ok i).1.le]
    exact le_min (lower_core (loc_l i) hz i) (lower_core (loc_u i) hz' i)
  have hh := raw_le _ _ 63541143410104 (phi_pos ..) (floor_positive i z) he hp
  have hd : (↑(10000*a-meanTop r:ℕ):ℝ)/10^8 ≤ max 0 (u-upperMean (rates i) z) := by
    rcases le_total (meanTop r) (10000*a) with h|h
    · rw [Nat.cast_sub h]
      push_cast
      refine le_trans ?_ (le_max_right _ _)
      have hb := hv.1
      unfold coord at hb
      linarith only [meanTop_le i h₀ hz.2,hb]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  rw [div_mul_eq_mul_div,mul_div_assoc]
  conv_rhs => rw [lowTerm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (join_units hh hd) (by norm_num)

theorem meanBill_le (ha : a ≤ n) (hb : n ≤ b) (hs : lo + count*wid ≤ 7500) (i : Bool) :
    (0.002*0.99992/10^29) * (meanBill a b lo wid count:ℝ) ≤ lowBill i n := by
  unfold meanBill lowBill bill
  refine cover _ _ ?_ hs ?_
  · intro j
    unfold lowTerm
    exact mul_nonneg (mul_nonneg (by norm_num)
      (harm_pos (fun _ => floor_positive i _) (by norm_num [shareAll]) _ _).le)
      (sq_nonneg _)
  intro j _ k hk
  have h₁ := ylow (δ:=0) (by norm_num) (lo+j*wid) hk
  rw [sub_zero] at h₁
  exact meanCharge_le (vlow ha hb) h₁
    (ylow (δ:=0.002) (by norm_num) (lo+j*wid) hk)
    (ylow (δ:=0.001) (by norm_num) (lo+j*wid) hk)
    (by unfold mesh; exact le_add_of_nonneg_right (by positivity)) i

theorem corner (i : Bool) :
    L i 0 + 3725 ≤ 93288851 ∧ L i 40 + 3725 ≤ 133459971 ∧
    rises (L i) 44850 0 = false := by cases i <;> decide +kernel

theorem left_peak (i : Bool) (hn : n ≤ 360) : peak (L i) (44490+n) 40 = 0 := by
  apply at_first (low_shape i)
  have h := (corner i).2.2
  simp only [rises,decide_eq_false_iff_not] at h ⊢
  omega

def beforeOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 7500 ∧ b ≤ 360 ∧
    93288851*lowDen ≤ 4*(4910-b)^2*lowDen + 99992*meanBill a b lo wid count)

def afterOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 7500 ∧ 410 ≤ a ∧ b ≤ 5010 ∧
    133459971*lowDen ≤ 4*(5910-b)^2*lowDen + 99992*meanBill a b lo wid count)

theorem before_span (h : beforeOK a b lo wid count = true) : span lowGoal a b := by
  intro n ha hb i
  unfold beforeOK at h
  obtain ⟨hs,hb',ht⟩ := of_decide_eq_true h
  rw [left_peak i (hb.trans hb')]
  have hc := cap_charge (v:=44490+n) (corner i).1 (by unfold dist;omega) ht
  have he := real_charge hc (by norm_num [lowDen])
  refine le_trans ?_ (meanBill_le ha hb hs i)
  unfold lowDen at he
  push_cast at he
  linarith only [he]

theorem after_span (h : afterOK a b lo wid count = true) : span lowGoal a b := by
  intro n ha hb i
  unfold afterOK at h
  obtain ⟨hs,ha',hb',ht⟩ := of_decide_eq_true h
  rw [low_peak i (ha'.trans ha)]
  have hc := cap_charge (v:=44490+n) (corner i).2.1 (by unfold dist;omega) ht
  have he := real_charge hc (by norm_num [lowDen])
  refine le_trans ?_ (meanBill_le ha hb hs i)
  unfold lowDen at he
  push_cast at he
  linarith only [he]
end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayMeanTests -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Box
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem before00 : beforeOK 81 150 1350 150 3 = true := by decide +kernel
theorem before01 : beforeOK 150 185 1100 100 9 = true := by decide +kernel
theorem before02 : beforeOK 185 210 1140 60 28 = true := by decide +kernel
theorem before03 : beforeOK 210 230 900 50 72 = true := by decide +kernel
theorem before04 : beforeOK 230 245 1190 35 82 = true := by decide +kernel
theorem before05 : beforeOK 245 257 990 30 117 = true := by decide +kernel
theorem before06 : beforeOK 257 267 1200 20 146 = true := by decide +kernel
theorem before07 : beforeOK 267 275 960 20 183 = true := by decide +kernel
theorem before08 : beforeOK 275 282 1040 16 217 = true := by decide +kernel
theorem before09 : beforeOK 282 288 686 14 319 = true := by decide +kernel
theorem before10 : beforeOK 288 293 900 12 326 = true := by decide +kernel
theorem before11 : beforeOK 293 298 1026 9 399 = true := by decide +kernel
theorem before12 : beforeOK 298 302 1024 8 452 = true := by decide +kernel
theorem before13 : beforeOK 302 306 1044 6 593 = true := by decide +kernel
theorem before14 : beforeOK 306 310 1076 4 871 = true := by decide +kernel

theorem before_range : span lowGoal 81 310 :=
  (join (join (join (before_span before00) (join (before_span before01) (before_span before02))) (join (join (before_span before03) (before_span before04)) (join (before_span before05) (before_span before06)))) (join (join (join (before_span before07) (before_span before08)) (join (before_span before09) (before_span before10))) (join (join (before_span before11) (before_span before12)) (join (before_span before13) (before_span before14)))))

theorem after00 : afterOK 480 484 1014 6 690 = true := by decide +kernel
theorem after01 : afterOK 484 489 1116 6 650 = true := by decide +kernel
theorem after02 : afterOK 489 495 1134 7 553 = true := by decide +kernel
theorem after03 : afterOK 495 501 1220 10 366 = true := by decide +kernel
theorem after04 : afterOK 501 508 812 14 333 = true := by decide +kernel
theorem after05 : afterOK 508 517 1218 14 264 = true := by decide +kernel
theorem after06 : afterOK 517 528 1206 18 209 = true := by decide +kernel
theorem after07 : afterOK 528 542 1320 20 175 = true := by decide +kernel
theorem after08 : afterOK 542 560 1050 30 139 = true := by decide +kernel
theorem after09 : afterOK 560 582 1320 40 88 = true := by decide +kernel
theorem after10 : afterOK 582 609 1320 60 59 = true := by decide +kernel
theorem after11 : afterOK 609 630 1500 100 31 = true := by decide +kernel

theorem after_range : span lowGoal 480 630 :=
  (join (join (join (after_span after00) (join (after_span after01) (after_span after02))) (join (after_span after03) (join (after_span after04) (after_span after05)))) (join (join (after_span after06) (join (after_span after07) (after_span after08))) (join (after_span after09) (join (after_span after10) (after_span after11)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Box
end

/- Source module: V14RayJet -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {g z p l : ℝ}
def q (p l z x : ℝ) := p/(p+l*φ x z)
def h (p l z x : ℝ) := φ x z*q p l z x
def f (g p l z x : ℝ) := (x-g)^2*h p l z x
def j1 (g p l z x : ℝ) :=
  (2*(x-g) - (x-g)^2*(x-z)*q p l z x) * h p l z x
def j2 (g p l z x : ℝ) :=
  (2 - 4*(x-g)*(x-z)*q p l z x +
    (x-g)^2*q p l z x*((2*q p l z x-1)*(x-z)^2-1)) * h p l z x

theorem gaussian_d (x z : ℝ) :
    HasDerivAt (fun v => φ v z) (-(x-z)*φ x z) x := by
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,mul_one]
  have he := (((((hasDerivAt_id' x).const_sub z).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2*Real.pi))⁻¹
  convert he using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem q_d (hp : 0 < p) (hl : 0 ≤ l) (x z : ℝ) :
    HasDerivAt (q p l z) ((x-z)*q p l z x*(1-q p l z x)) x := by
  have hd : 0 < p+l*φ x z := add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos ..).le)
  have he := (hasDerivAt_const x p).div (((gaussian_d x z).const_mul l).const_add p) hd.ne'
  unfold q
  convert he using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  field_simp
  ring

theorem h_d (hp : 0 < p) (hl : 0 ≤ l) (x z : ℝ) :
    HasDerivAt (h p l z) (-(x-z)*q p l z x*h p l z x) x := by
  convert (gaussian_d x z).mul (q_d hp hl x z) using 1
  try any_goals (funext _; rfl)
  unfold h
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem f_d (hp : 0 < p) (hl : 0 ≤ l) (x z g : ℝ) :
    HasDerivAt (f g p l z) (j1 g p l z x) x := by
  convert (((hasDerivAt_id' x).sub_const g).pow 2).mul (h_d hp hl x z) using 1
  try any_goals (funext _; rfl)
  unfold j1
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem j1_d (hp : 0 < p) (hl : 0 ≤ l) (x z g : ℝ) :
    HasDerivAt (j1 g p l z) (j2 g p l z x) x := by
  have hy := (hasDerivAt_id' x).sub_const g
  have hz := (hasDerivAt_id' x).sub_const z
  have hu := ((hy.const_mul 2).sub (((hy.pow 2).mul hz).mul (q_d hp hl x z))).mul (h_d hp hl x z)
  convert hu using 1
  try any_goals (funext _; rfl)
  unfold j2
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

def signal (d t q : ℝ) := t*q^2*(18*q*d^2-9*d^2-9-4*d)

theorem j2_lower (hp : 0 < p) (hl : 0 ≤ l) (hy : 9 ≤ x-g) (hd : z ≤ x) :
    (x-g)^2/9 * signal (x-z) (φ x z) (q p l z x) ≤ j2 g p l z x := by
  have hq : 0 < q p l z x := div_pos hp
    (add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos ..).le))
  have ht := phi_pos x z
  have hu : 0 ≤ (x-g)*(x-z)*φ x z*(q p l z x)^2*((x-g)-9) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hy])
      (sub_nonneg.mpr hd)) ht.le) (sq_nonneg _)) (sub_nonneg.mpr hy)
  unfold signal j2 h
  linarith only [hu,mul_pos ht hq]

end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayRatios -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {p l z K : ℝ} {P T : ℕ}

theorem higher_normal (h : coord k ≤ |z-x|) : φ x z ≤ unit (largeQuick k) := by
  rw [largeQuick_eq]
  have hn := le_large (x:=0) (y:=coord k) (n:=k) (by rw [sub_zero];rfl)
  refine le_trans ?_ hn
  have he := pow_le_pow_left₀ (by unfold coord; positivity) h 2
  rw [sq_abs] at he
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) (by positivity)

def quotient (P T : ℕ) := Rule.S*P/(P+T)
def excess (P T : ℕ) := quotient P T + 1

theorem unit_pos (n : ℕ) (hn : 0 < n) : 0 < unit n :=
  div_pos (Nat.cast_pos.mpr hn) Rule.positive

theorem quotient_le (P T : ℕ) (h : 0 < unit P + unit T) :
    unit (quotient P T) ≤ unit P / (unit P+unit T) := by
  have hs : 0 < (P:ℝ)+T := by
    rw [unit,unit,←add_div,lt_div_iff₀ Rule.positive,zero_mul] at h
    exact h
  rw [unit,unit,unit,←add_div,div_div_div_cancel_right₀ Rule.positive.ne']
  have hx := div_lower (Rule.S*P) (P+T)
  rw [Nat.cast_add,Nat.cast_mul] at hx
  rw [quotient,div_le_div_iff₀ Rule.positive hs]
  exact hx.trans_eq (mul_comm ..)

theorem le_excess (P T : ℕ) (h : 0 < unit P + unit T) :
    unit P / (unit P+unit T) ≤ unit (excess P T) := by
  have hs : 0 < (P:ℝ)+T := by
    rw [unit,unit,←add_div,lt_div_iff₀ Rule.positive,zero_mul] at h
    exact h
  have hn : 0 < P+T := by exact_mod_cast hs
  have hx : (Rule.S:ℝ)*P ≤ ((P:ℝ)+T)*excess P T := by
    exact_mod_cast (Nat.lt_mul_div_succ (Rule.S*P) hn).le
  rw [unit,unit,←add_div,div_div_div_cancel_right₀ Rule.positive.ne',unit,
    div_le_div_iff₀ hs Rule.positive]
  linarith only [hx]

theorem q_lo (hp : 0 < p) (hl : 0 ≤ l)
    (ha : unit P ≤ K*p) (hb : K*(l*φ x z) ≤ unit T)
    (hu : 0 < unit P+unit T) : unit (quotient P T) ≤ q p l z x := by
  have hc := add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos x z).le)
  refine (quotient_le _ _ hu).trans ?_
  rw [q,div_le_div_iff₀ hu hc]
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hl (phi_pos x z).le),
    mul_le_mul_of_nonneg_left hb hp.le]

theorem q_hi (hp : 0 < p) (hl : 0 ≤ l) (hx : 0 < K)
    (ha : K*p ≤ unit P) (hb : unit T ≤ K*(l*φ x z)) :
    q p l z x ≤ unit (excess P T) := by
  have hc := add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos x z).le)
  have hu := add_pos_of_pos_of_nonneg ((mul_pos hx hp).trans_le ha) (unit_nonneg T)
  refine le_trans ?_ (le_excess _ _ hu)
  rw [q,div_le_div_iff₀ hc hu]
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hl (phi_pos x z).le),
    mul_le_mul_of_nonneg_left hb hp.le]

theorem q_pos (hp : 0 < p) (hl : 0 ≤ l) (z x : ℝ) : 0 < q p l z x :=
  div_pos hp (add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos ..).le))

end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayWindow -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {a b l r : ℕ} {z : ℝ}

def pLo (r : ℕ) := 3380000000 * smallQuick (r-446058)
def pHi (l : ℕ) := 3400000000 * largeQuick (l-446083)
def qLo (a r : ℕ) := quotient (pLo r) (255 * largeQuick (a-r))
def qHi (b l : ℕ) := excess (pHi l) (212 * smallQuick (b-l))
def density (i : Bool) (z : ℝ) := (rates i).A * φ (rates i).l z

theorem pos (i : Bool) (z : ℝ) : 0 < density i z :=
  mul_pos (rates_ok i).1 (phi_pos ..)

theorem coord_gap (h : l ≤ a) : coord (a-l) = coord a - coord l := by
  rw [coord,coord,coord,Nat.cast_sub h,sub_div]

theorem share_bounds (hm : m ≤ 9) :
    2.12e-23 ≤ amount (10*m) ∧ amount (10*m) ≤ 2.55e-23 := by
  have h₀ : raw 0 = 25426628016 := by decide +kernel
  have h₉ : raw 90 = 21242634416 := by decide +kernel
  refine ⟨le_trans ?_ (level_order (b:=9) (by omega) hm),
    (level_order (a:=0) (by omega) (by omega)).trans ?_⟩
  · change 2.12e-23 ≤ amount 90
    norm_num [amount,h₉]
  change amount 0 ≤ 2.55e-23
  norm_num [amount,h₀]

theorem share_pos (hm : m ≤ 9) : 0 < amount (10*m) :=
  lt_of_lt_of_le (by norm_num) (share_bounds hm).1

theorem p_bounds (i : Bool) (hl : 470000 ≤ l) (hz : z ∈ Icc (coord l) (coord r)) :
    unit (pLo r) ≤ 10^25*density i z ∧ 10^25*density i z ≤ unit (pHi l) := by
  have ha : 3.38e-16 ≤ (rates i).A ∧ (rates i).A ≤ 3.40e-16 := by
    cases i <;> norm_num [rates]
  have hc : coord 446058 ≤ (rates i).l ∧ (rates i).l ≤ coord 446083 := by
    cases i <;> norm_num [rates,coord]
  have hx := Box.coord_mono (show 446083 ≤ l by omega)
  have hy : (rates i).l ≤ z := hc.2.trans (hx.trans hz.1)
  have hm : l ≤ r := by
    have h := hz.1.trans hz.2
    rw [coord,coord,div_le_div_iff_of_pos_right (by norm_num)] at h
    exact_mod_cast h
  have h₁ : unit (smallQuick (r-446058)) ≤ φ (rates i).l z := by
    apply Box.lower_normal
    rw [abs_of_nonneg (sub_nonneg.mpr hy),coord_gap (by omega)]
    exact sub_le_sub hz.2 hc.1
  have h₂ : φ (rates i).l z ≤ unit (largeQuick (l-446083)) := by
    apply higher_normal
    rw [abs_of_nonneg (sub_nonneg.mpr hy),coord_gap (by omega)]
    exact sub_le_sub hz.1 hc.2
  rw [pLo,pHi,u_mul,u_mul,density]
  push_cast
  constructor
  · linarith only [mul_le_mul ha.1 h₁ (unit_nonneg _) (rates_ok i).1.le]
  linarith only [mul_le_mul ha.2 h₂ (phi_pos ..).le (by norm_num)]

structure Panel (a b l r : ℕ) (x z : ℝ) : Prop where
  lo : 470000 ≤ l
  gap : r ≤ a
  signal : x ∈ Icc (coord a) (coord b)
  sample : z ∈ Icc (coord l) (coord r)

theorem distance (h : Panel a b l r x z) : coord (a-r) ≤ x-z ∧ x-z ≤ coord (b-l) := by
  have h₁ := h.signal
  have h₂ := h.sample
  have h₃ := Box.coord_mono h.gap
  have hh : l ≤ b := by
    have he := h₂.1.trans (h₂.2.trans (h₃.trans (h₁.1.trans h₁.2)))
    rw [coord,coord,div_le_div_iff_of_pos_right (by norm_num)] at he
    exact_mod_cast he
  rw [coord_gap h.gap,coord_gap hh]
  exact ⟨sub_le_sub h₁.1 h₂.2,sub_le_sub h₁.2 h₂.1⟩

theorem t_bounds (h : Panel a b l r x z) :
    unit (smallQuick (b-l)) ≤ φ x z ∧ φ x z ≤ unit (largeQuick (a-r)) := by
  have hv := distance h
  have hx : 0 ≤ x-z := le_trans (by unfold coord;positivity) hv.1
  have he : |z-x| = x-z := by rw [abs_sub_comm,abs_of_nonneg hx]
  exact ⟨Box.lower_normal (he.trans_le hv.2),higher_normal (hv.1.trans_eq he.symm)⟩

theorem q_bounds (h : Panel a b l r x z) (i : Bool) (hm : m ≤ 9) :
    unit (qLo a r) ≤ q (density i z) (amount (10*m)) z x ∧
    q (density i z) (amount (10*m)) z x ≤ unit (qHi b l) := by
  have hp := p_bounds i h.lo h.sample
  have hs := share_bounds hm
  have ht := t_bounds h
  have hw := (share_pos hm).le
  have hg : 10^25*(amount (10*m)*φ x z) ≤ unit (255*largeQuick (a-r)) := by
    rw [u_mul]
    push_cast
    linarith only [mul_le_mul hs.2 ht.2 (phi_pos ..).le (by norm_num)]
  have hd : unit (212*smallQuick (b-l)) ≤ 10^25*(amount (10*m)*φ x z) := by
    rw [u_mul]
    push_cast
    linarith only [mul_le_mul hs.1 ht.1 (unit_nonneg _) hw]
  exact ⟨q_lo (pos ..) hw hp.1 hg (add_pos_of_nonneg_of_pos (unit_nonneg _)
    (lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos (share_pos hm) (phi_pos ..))) hg)),
    q_hi (pos ..) hw (by norm_num : (0:ℝ)<10^25) hp.2 hd⟩
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RaySurplus_M -/
@[expose] public section

/-! ### V14RaySurplus -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {a b l r p n T Q U V : ℕ} {z w : ℝ}

def fwd (a r : ℕ) := 18 * qLo a r * (a-r)^2
def rev (b l : ℕ) := Rule.S * (9*(b-l)^2 + 9*10^8 + 40000*(b-l))
def gain (a b l r : ℕ) := smallQuick (b-l) * qLo a r ^2 * (fwd a r - rev b l)
def loss (a b l r : ℕ) := largeQuick (a-r) * qHi b l ^2 * (rev b l - fwd a r)
def Kden := (Rule.S:ℝ)^4 * 10^8

theorem den_pos : 0 < Kden := by
  have hs := Rule.positive
  unfold Kden
  positivity

theorem signed (ht : unit T ≤ t) (hu : t ≤ unit U)
    (hq : unit Q ≤ w) (hv : w ≤ unit V)
    (hg : ((p:ℝ)-n)/((Rule.S:ℝ)*10^8) ≤ 18*w*d^2-9*d^2-9-4*d) :
    (↑(T*Q^2*(p-n):ℕ):ℝ) - ↑(U*V^2*(n-p):ℕ) ≤ Kden * signal d t w := by
  have hw := (unit_nonneg _).trans hq
  have hs := Rule.positive
  have hx := mul_le_mul_of_nonneg_left hg (mul_nonneg ((unit_nonneg _).trans ht) (sq_nonneg w))
  unfold signal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx den_pos.le)
  rcases le_total p n with h|h
  · have h₁ := mul_le_mul hu (pow_le_pow_left₀ hw hv 2) (sq_nonneg _) (unit_nonneg _)
    have h₂ : (p:ℝ)-n ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr h)
    have h₃ := mul_le_mul_of_nonpos_right h₁ (div_nonpos_of_nonpos_of_nonneg h₂
      (by positivity : (0:ℝ) ≤ (Rule.S:ℝ)*10^8))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ den_pos.le)
    rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero,Nat.cast_zero,Nat.cast_mul,Nat.cast_sub h,
      Nat.cast_mul,Nat.cast_pow]
    exact le_of_eq (by unfold Kden unit;field_simp;ring)
  have h₁ := mul_le_mul ht (pow_le_pow_left₀ (unit_nonneg _) hq 2) (sq_nonneg _)
    ((unit_nonneg _).trans ht)
  have h₂ : 0 ≤ (p:ℝ)-n := sub_nonneg.mpr (Nat.cast_le.mpr h)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (div_nonneg h₂
    (by positivity : (0:ℝ) ≤ (Rule.S:ℝ)*10^8))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ den_pos.le)
  rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero,Nat.cast_zero,Nat.cast_mul,Nat.cast_sub h,
    Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by unfold Kden unit;field_simp;ring)

theorem gap (h : Panel a b l r x z) (hq : unit (qLo a r) ≤ w) :
    ((fwd a r:ℝ)-rev b l)/((Rule.S:ℝ)*10^8) ≤
    18*w*(x-z)^2-9*(x-z)^2-9-4*(x-z) := by
  have hs := Rule.positive
  have he : ((fwd a r:ℝ)-rev b l)/((Rule.S:ℝ)*10^8) =
      18*unit (qLo a r)*(coord (a-r))^2-9*(coord (b-l))^2-9-4*coord (b-l) := by
    unfold fwd rev unit coord
    push_cast
    field_simp
    ring
  have hm := distance h
  have hl : 0 ≤ coord (a-r) := by unfold coord;positivity
  have h₁ := mul_le_mul hq (pow_le_pow_left₀ hl hm.1 2) (sq_nonneg _)
    ((unit_nonneg _).trans hq)
  rw [he]
  linarith only [h₁,pow_le_pow_left₀ (hl.trans hm.1) hm.2 2,hm.2]

theorem rect_bound (h : Panel a b l r x z) (i : Bool) (hm : m ≤ 9) :
    (gain a b l r:ℝ)-loss a b l r ≤
    Kden * signal (x-z) (φ x z) (q (density i z) (amount (10*m)) z x) := by
  have ht := t_bounds h
  have hq := q_bounds h i hm
  exact signed ht.1 ht.2 hq.1 hq.2 (gap h hq.1)
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/-! ### V14RayTightRate -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {T P R : ℕ}

def whole (T P R : ℕ) := T*P/(P+R*T)
def ceil (T P R : ℕ) := whole T P R + 1

theorem rate_le {u v : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hl : 0 ≤ t) (ha : x ≤ u) (hb : y ≤ v) : rate x y t ≤ rate u v t := by
  have hz := hy.trans_le hb
  have hw := hx.trans ha
  rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hy.le hz.le),
    mul_le_mul_of_nonneg_right hb (mul_nonneg hl (mul_nonneg hx hw))]

theorem whole_le (hx : 0 < x) (hy : 0 < y) (R : ℕ)
    (ha : unit T ≤ x) (hb : unit P ≤ y) :
    unit (whole T P R) ≤ rate x y R := by
  by_cases hp : P = 0
  · rw [hp]
    simp only [whole,mul_zero,Nat.zero_div,unit,Nat.cast_zero,zero_div]
    exact (fraction hx hx hy (by positivity)).1
  have hh : 0 < unit P := unit_pos _ (Nat.pos_of_ne_zero hp)
  refine le_trans ?_ (rate_le (unit_nonneg T) hh (Nat.cast_nonneg R) ha hb)
  have hk := div_lower (T*P) (P+R*T)
  rw [Nat.cast_add,Nat.cast_mul R,Nat.cast_mul T] at hk
  have hd := add_pos_of_pos_of_nonneg hh (mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (unit_nonneg T))
  rw [unit,rate,div_le_div_iff₀ Rule.positive hd]
  have hs := Rule.positive
  unfold unit whole
  convert div_le_div_of_nonneg_right hk Rule.positive.le using 1 <;> field_simp
  all_goals ring

theorem le_ceil (hx : 0 < x) (hy : 0 < y) (R : ℕ)
    (ha : x ≤ unit T) (hb : y ≤ unit P) :
    rate x y R ≤ unit (ceil T P R) := by
  have hh := hy.trans_le hb
  refine (rate_le hx.le hy (Nat.cast_nonneg R) ha hb).trans ?_
  have hd := add_pos_of_pos_of_nonneg hh (mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (unit_nonneg T))
  have hp : 0 < P := Nat.pos_of_ne_zero (fun hp => by rw [hp] at hh;norm_num [unit] at hh)
  have hn : 0 < P+R*T := by omega
  have hk : (T:ℝ)*P ≤ ((P:ℝ)+R*T)*ceil T P R := by
    exact_mod_cast (Nat.lt_mul_div_succ (T*P) hn).le
  rw [show unit (ceil T P R) = (ceil T P R:ℝ)/Rule.S from rfl,rate,div_le_div_iff₀ hd Rule.positive]
  have hs := Rule.positive
  unfold unit
  convert div_le_div_of_nonneg_right hk Rule.positive.le using 1 <;> field_simp
  all_goals ring

theorem rate_scaled (m : ℕ) (x z : ℝ) (i : Bool) :
    rate (φ x z) (10^33*density i z) (raw (10*m)) =
    h (density i z) (amount (10*m)) z x := by
  have hp := pos i z
  have ht := phi_pos x z
  have hs : 0 < 10^33*density i z + raw (10*m)*φ x z := by positivity
  have hl : 0 < density i z + (raw (10*m):ℝ)/10^33 * φ x z := by positivity
  unfold rate h q amount
  field_simp

end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
end

/- Source module: V14RayStrips -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
def A (n : ℕ) := 537000+1000*n
def Lz (j : ℕ) := 470000+100*(j*4)
def Rz (j : ℕ) := 470000+100*(j*4+4)
def income (n j : ℕ) := gain (A n) (A (n+1)) (Lz j) (Rz j)
def outgo (n j : ℕ) := loss (A n) (A (n+1)) (Lz j) (Rz j)
def strip (n : ℕ) := decide (fold (outgo n) 150 ≤ fold (income n) 150)
theorem strip0 : strip 0 = true := by decide +kernel
theorem strip1 : strip 1 = true := by decide +kernel
theorem strip2 : strip 2 = true := by decide +kernel
theorem strip3 : strip 3 = true := by decide +kernel
theorem strip4 : strip 4 = true := by decide +kernel
theorem strip5 : strip 5 = true := by decide +kernel
theorem strip6 : strip 6 = true := by decide +kernel
theorem strip7 : strip 7 = true := by decide +kernel
theorem strip8 : strip 8 = true := by decide +kernel
theorem strip9 : strip 9 = true := by decide +kernel
theorem strip10 : strip 10 = true := by decide +kernel
theorem strip11 : strip 11 = true := by decide +kernel
theorem strip12 : strip 12 = true := by decide +kernel
theorem strip13 : strip 13 = true := by decide +kernel
theorem strip14 : strip 14 = true := by decide +kernel
theorem strips : ∀ n, n < 15 → strip n = true
  | 0, _ => strip0
  | 1, _ => strip1
  | 2, _ => strip2
  | 3, _ => strip3
  | 4, _ => strip4
  | 5, _ => strip5
  | 6, _ => strip6
  | 7, _ => strip7
  | 8, _ => strip8
  | 9, _ => strip9
  | 10, _ => strip10
  | 11, _ => strip11
  | 12, _ => strip12
  | 13, _ => strip13
  | 14, _ => strip14
  | n+15, _ => by omega
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayStripSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
open Finset

theorem locate (h : 53.7 ≤ x) (hp : 0 < n) (hn : x ≤ coord (A n)) :
    ∃ k < n, x ∈ Icc (coord (A k)) (coord (A (k+1))) := by
  cases n with
  | zero => exact by omega
  | succ n =>
    induction n with
    | zero => exact ⟨0,by decide,⟨by norm_num [coord,A];linarith only [h],hn⟩⟩
    | succ n ih =>
      rcases le_total x (coord (A (n+1))) with hx|hx
      · obtain ⟨k,hk,hv⟩ := ih (by omega) hx
        exact ⟨k,by omega,hv⟩
      exact ⟨n+1,by omega,⟨hx,hn⟩⟩

def obs (j : ℕ) := mesh 47 0.01 (j+1) - 0.005
def term (i : Bool) (m : ℕ) (x : ℝ) (j : ℕ) :=
  signal (x-obs j) (φ x (obs j)) (q (density i (obs j)) (amount (10*m)) (obs j) x)

theorem block (hn : n < 15) (hs : x ∈ Icc (coord (A n)) (coord (A (n+1))))
    (i : Bool) (hm : m ≤ 9) {j : ℕ} (hj : j < 150) (hk : k < 4) :
    (income n j : ℝ) - outgo n j ≤ Kden * term i m x (0+j*4+k) := by
  rw [zero_add]
  have he : Panel (A n) (A (n+1)) (Lz j) (Rz j) x (obs (j*4+k)) :=
    ⟨by unfold Lz;omega, by unfold Rz A;omega,hs, Box.yhigh (j*4) hk⟩
  exact rect_bound he i hm

theorem strip_sum (i : Bool) (hm : m ≤ 9) (hx : x ∈ Icc (53.7:ℝ) 55.2) :
    0 ≤ ∑ j ∈ range 600, term i m x j := by
  obtain ⟨n,hn,hs⟩ := locate hx.1 (by decide : 0 < 15) (hx.2.trans (by norm_num [coord,A]))
  have he : (fold (outgo n) 150:ℝ) ≤ fold (income n) 150 :=
    Nat.cast_le.mpr (of_decide_eq_true (strips n hn))
  rw [fold_eq,fold_eq,Nat.cast_sum,Nat.cast_sum] at he
  have hh := sub_nonneg.mpr he
  rw [←sum_sub_distrib] at hh
  have hg := Box.group_rows (fun k => Kden * term i m x k) 0 4 150
  simp only [zero_add,show 150*4 = (600:ℕ) by decide] at hg
  rw [← mul_nonneg_iff_of_pos_left den_pos,mul_sum,hg]
  refine le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hh) ?_
  rw [mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have hw := sum_le_sum (s:=range 4)
    (fun k hk => block hn hs i hm (mem_range.mp hj) (mem_range.mp hk))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,zero_add] at hw
  exact hw
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayTightCell -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
open Finset

def Vx (n : ℕ) := 495000+10*n
def Oz (j : ℕ) := 470050+100*j
def baseLo (i : Bool) (j : ℕ) := (coefA i * 10^7) * smallQuick (dist (Oz j) (lowerLoc i))
def baseHi (i : Bool) (j : ℕ) := (coefA i * 10^7) * largeQuick (dist (Oz j) (lowerLoc i))
def cellLo (i : Bool) (m n j : ℕ) :=
  whole (smallQuick (dist (Oz j) (Vx n))) (baseLo i j) (raw (10*m))
def cellHi (i : Bool) (m n j : ℕ) :=
  ceil (largeQuick (dist (Oz j) (Vx n))) (baseHi i j) (raw (10*m))

theorem vx_eq (n : ℕ) : coord (Vx n) = node 49.5 n := by
  unfold coord Vx node
  push_cast
  ring

theorem oz_eq (j : ℕ) : coord (Oz j) = obs j := by
  unfold coord Oz obs mesh
  push_cast
  ring

theorem normal (j n : ℕ) :
    unit (smallQuick (dist (Oz j) n)) ≤ φ (coord n) (obs j) ∧
    φ (coord n) (obs j) ≤ unit (largeQuick (dist (Oz j) n)) := by
  rw [smallQuick_eq,largeQuick_eq,← oz_eq]
  exact ⟨move ..,le_large (dist_sq ..)⟩

theorem base (i : Bool) (j : ℕ) :
    unit (baseLo i j) ≤ 10^33 * density i (obs j) ∧
    10^33 * density i (obs j) ≤ unit (baseHi i j) := by
  have he := normal j (lowerLoc i)
  rw [coord_l] at he
  rw [baseLo,baseHi,u_mul,u_mul,Nat.cast_mul,coefA_eq,density]
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he.1 (rates_ok i).1.le]
  linarith only [mul_le_mul_of_nonneg_left he.2 (rates_ok i).1.le]

def cash (i : Bool) (m n j : ℕ) :=
  h (density i (obs j)) (amount (10*m)) (obs j) (node 49.5 n)
theorem cell (i : Bool) (m n j : ℕ) :
    unit (cellLo i m n j) ≤ cash i m n j ∧ cash i m n j ≤ unit (cellHi i m n j) := by
  have ht := normal j (Vx n)
  rw [vx_eq] at ht
  have hp := base i j
  have hy := mul_pos (by norm_num : (0:ℝ) < 10^33) (pos i (obs j))
  rw [cash,←rate_scaled]
  exact ⟨whole_le (phi_pos ..) hy _ ht.1 hp.1,le_ceil (phi_pos ..) hy _ ht.2 hp.2⟩

theorem sum_cash (i : Bool) (m n : ℕ) :
    unit (fold (cellLo i m n) 600) ≤ ∑ j ∈ range 600, cash i m n j ∧
    ∑ j ∈ range 600, cash i m n j ≤ unit (fold (cellHi i m n) 600) := by
  rw [unit,unit,fold_eq,fold_eq,Nat.cast_sum,Nat.cast_sum,sum_div,sum_div]
  exact ⟨sum_le_sum (fun j _ => (cell i m n j).1),sum_le_sum (fun j _ => (cell i m n j).2)⟩
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayConvex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
open Finset

def mass := (0.99987:ℝ) * (0.01*0.99930)
def jetSum (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (i : Bool) (m : ℕ) (x : ℝ) :=
  ∑ j ∈ range 600, F (rates i).G (density i (obs j)) (amount (10*m)) (obs j) x
def path (i : Bool) (m k : ℕ) (x : ℝ) :=
  classical.k^2*(x-knot k)^2 + mass * jetSum f i m x
def slope (i : Bool) (m k : ℕ) (x : ℝ) :=
  2*classical.k^2*(x-knot k) + mass * jetSum j1 i m x
def second (i : Bool) (m : ℕ) (x : ℝ) :=
  2*classical.k^2 + mass * jetSum j2 i m x

theorem path_d (i : Bool) (hm : m ≤ 9) (k : ℕ) (x : ℝ) :
    HasDerivAt (path i m k) (slope i m k x) x := by
  have he : HasDerivAt (jetSum f i m) (jetSum j1 i m x) x := by
    unfold jetSum
    exact HasDerivAt.fun_sum (fun j _ => f_d (pos ..) (share_pos hm).le x _ _)
  have hu := (((hasDerivAt_id' x).sub_const (knot k)).fun_pow 2).const_mul (classical.k^2)
  refine HasDerivAt.congr_deriv (hu.fun_add (he.const_mul mass)) (Eq.symm ?_)
  unfold slope
  ring

theorem slope_d (i : Bool) (hm : m ≤ 9) (k : ℕ) (x : ℝ) :
    HasDerivAt (slope i m k) (second i m x) x := by
  have he : HasDerivAt (jetSum j1 i m) (jetSum j2 i m x) x := by
    unfold jetSum
    exact HasDerivAt.fun_sum (fun j _ => j1_d (pos ..) (share_pos hm).le x _ _)
  have hu := ((hasDerivAt_id' x).sub_const (knot k)).const_mul (2*classical.k^2)
  refine HasDerivAt.congr_deriv (hu.fun_add (he.const_mul mass)) (Eq.symm ?_)
  unfold second
  ring

theorem window_size (i : Bool) (hx : 53.7 ≤ x) : 9 ≤ x - (rates i).G := by
  cases i <;> norm_num [rates] <;> linarith only [hx]

theorem second_nonneg (i : Bool) (hm : m ≤ 9) (hx : x ∈ Icc (53.7:ℝ) 55.2) :
    0 ≤ second i m x := by
  unfold second
  refine add_nonneg (by positivity) (mul_nonneg (by norm_num [mass]) ?_)
  refine le_trans (mul_nonneg (show 0 ≤ (x-(rates i).G)^2/9 by positivity)
    (strip_sum i hm hx)) ?_
  rw [mul_sum]
  unfold jetSum
  apply sum_le_sum
  intro j hj
  have he : (j:ℝ) < 600 := by exact_mod_cast mem_range.mp hj
  apply j2_lower (pos ..) (share_pos hm).le (window_size i hx.1)
  unfold obs mesh
  push_cast
  linarith only [hx.1,he]

theorem slope_mono (i : Bool) (hm : m ≤ 9) (k : ℕ) :
    MonotoneOn (slope i m k) (Icc (53.7:ℝ) 55.2) := by
  have he : DifferentiableOn ℝ (slope i m k) (Icc (53.7:ℝ) 55.2) :=
    fun x _ => (slope_d i hm k x).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) he.continuousOn (he.mono interior_subset)
  intro x hx
  rw [(slope_d i hm k x).deriv]
  exact second_nonneg i hm (interior_subset hx)

def delta (i : Bool) (m k : ℕ) (x : ℝ) := path i m k (x+0.001) - path i m k x

theorem delta_mono (i : Bool) (hm : m ≤ 9) (k : ℕ) :
    MonotoneOn (delta i m k) (Icc (53.7:ℝ) 55.19) := by
  have hd (x : ℝ) : HasDerivAt (delta i m k) (slope i m k (x+0.001) - slope i m k x) x := by
    have ht := (path_d i hm k (x+0.001)).comp x ((hasDerivAt_id' x).add_const 0.001)
    rw [mul_one] at ht
    exact ht.sub (path_d i hm k x)
  have he : DifferentiableOn ℝ (delta i m k) (Icc (53.7:ℝ) 55.19) :=
    fun x _ => (hd x).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) he.continuousOn (he.mono interior_subset)
  intro x hx
  rw [(hd x).deriv]
  obtain ⟨hl,hu⟩ := (show x ∈ Icc (53.7:ℝ) 55.19 from interior_subset hx)
  apply sub_nonneg.mpr
  exact slope_mono i hm k ⟨hl,by linarith only [hu]⟩ ⟨by linarith only [hl],by linarith only [hu]⟩
    (by linarith only)
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RaySite -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {s a b : ℕ}

def price (i : Bool) (m k n : ℕ) := path i m k (node 49.5 n)
theorem node_window (ha : 4200 ≤ n) (hb : n ≤ 5640) :
    node 49.5 n ∈ Icc (53.7:ℝ) 55.19 := by
  have h₁ : (4200:ℝ) ≤ n := by exact_mod_cast ha
  have h₂ : (n:ℝ) ≤ 5640 := by exact_mod_cast hb
  unfold node
  constructor <;> linarith only [h₁,h₂]

theorem diff (i : Bool) (m k n : ℕ) :
    price i m k (n+1) - price i m k n = delta i m k (node 49.5 n) := by
  have he : node 49.5 (n+1) = node 49.5 n + 0.001 := by
    unfold node
    push_cast
    ring
  rw [price,price,delta,he]

theorem diff_le (i : Bool) (hm : m ≤ 9) (k : ℕ)
    (ha : 4200 ≤ a) (hx : a ≤ b) (hb : b ≤ 5640) :
    price i m k (a+1) - price i m k a ≤ price i m k (b+1) - price i m k b := by
  rw [diff,diff]
  apply delta_mono i hm k (node_window ha (by omega)) (node_window (by omega) hb)
  unfold node
  linarith only [show (a:ℝ) ≤ b by exact_mod_cast hx]

theorem from_steps {f : ℕ → ℝ} (ha : a ≤ b) (h : ∀ j, a ≤ j → j < b → f j ≤ f (j+1)) :
    f a ≤ f b := by
  induction b,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (ih (fun j hj he => h j hj (by omega))).trans (h b hb (by omega))

theorem min_at (i : Bool) (hm : m ≤ 9) (k : ℕ) (hs : 4200 < s) (ht : s < 5640)
    (hl : price i m k s ≤ price i m k (s-1)) (hr : price i m k s ≤ price i m k (s+1))
    (ha : 4200 < n) (hb : n < 5640) :
    price i m k s ≤ price i m k n := by
  rcases le_total s n with h|h
  · apply from_steps h
    intro j hj hu
    have ht := diff_le i hm k hs.le hj (by omega : j ≤ 5640)
    linarith only [ht,hr]
  rw [←neg_le_neg_iff]
  refine from_steps (f:=fun j => -price i m k j) h ?_
  intro j hj hu
  have he := diff_le i hm k (by omega : 4200 ≤ j)
    (by omega : j ≤ s-1) (by omega : s-1 ≤ 5640)
  rw [show s-1+1=s by omega] at he
  change -(price i m k j) ≤ -(price i m k (j+1))
  linarith only [he,hl]

theorem price_eq (i : Bool) (m k : ℕ) (ha : 4200 ≤ n) (hb : n ≤ 5640) :
    price i m k n = classical.k^2*(node 49.5 n-knot k)^2 + highBill i m n := by
  have he := window_size i (node_window ha hb).1
  have hg : 0 ≤ node 49.5 n - (rates i).G := by linarith only [he]
  unfold price path highBill mass jetSum bill
  rw [mul_assoc]
  refine congrArg (fun z => classical.k^2*(node 49.5 n-knot k)^2 + 0.99987*z) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [highTerm,max_eq_right hg]
  simp only [f,h,q,density,obs,highWindow,harmonic,rate]
  ring
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayTightPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
open Finset

def E := Rule.S * 10^12
def charge (k n : ℕ) := 4*dist (49500+n) (49400+25*k)^2*E
def payout (i : Bool) (k n U : ℕ) :=
  charge k n + 99987*99930*(Vx n-meanG i)^2*U
def priceLo (i : Bool) (m k n : ℕ) := payout i k n (fold (cellLo i m n) 600)
def priceHi (i : Bool) (m k n : ℕ) := payout i k n (fold (cellHi i m n) 600)
def decode (n : ℕ) := unit n / 10^20
def target (i : Bool) (m k : ℕ) := (H i m k+6825)*E

theorem decode_mono : Monotone decode :=
  fun _ _ h => div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) Rule.positive.le) (by norm_num)

theorem decode_E (n : ℕ) : decode (n*E) = (n:ℝ) / 10^8 := by
  have hs := Rule.positive
  unfold decode E unit
  push_cast
  field_simp
  ring

theorem decode_target (i : Bool) (m k : ℕ) :
    decode (target i m k) = reading (H i m) k + 0.000062 := by
  rw [target,decode_E,reading]
  push_cast
  ring

theorem decode_charge (k n : ℕ) :
    decode (charge k n) = classical.k^2*(node 49.5 n-knot k)^2 := by
  rw [charge,decode_E,←node_high]
  have he := dist_sq (49500+n) (49400+25*k)
  unfold knot classical
  push_cast at he ⊢
  linarith only [he]

theorem decode_payout (i : Bool) (k n U : ℕ) :
    decode (payout i k n U) = classical.k^2*(node 49.5 n-knot k)^2 +
      mass * ((node 49.5 n - (rates i).G)^2 * unit U) := by
  have hn : meanG i ≤ Vx n := by cases i <;> unfold meanG Vx <;> split_ifs <;> omega
  have hh : (↑(Vx n-meanG i:ℕ):ℝ)/10000 = node 49.5 n - (rates i).G :=
    (coord_gap hn).trans (by rw [vx_eq,coord_g])
  rw [←decode_charge,payout,decode,u_add,add_div]
  refine congrArg (fun y => decode (charge k n) + y) ?_
  rw [u_mul,←hh]
  unfold mass
  push_cast
  ring

theorem price_cash (i : Bool) (m k n : ℕ) :
    price i m k n = classical.k^2*(node 49.5 n-knot k)^2 +
      mass * ((node 49.5 n - (rates i).G)^2 * ∑ j ∈ range 600, cash i m n j) := by
  unfold price path jetSum f cash
  conv_rhs => rw [mul_sum]

theorem price_bounds (i : Bool) (m k n : ℕ) :
    decode (priceLo i m k n) ≤ price i m k n ∧ price i m k n ≤ decode (priceHi i m k n) := by
  rw [priceLo,priceHi,decode_payout,decode_payout,price_cash]
  have hs := sum_cash i m n
  have hm : 0 ≤ mass := by norm_num [mass]
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs.1 (sq_nonneg _)) hm)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)) hm)
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
