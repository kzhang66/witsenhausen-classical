/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.CanonicalPoints
public import Wits.Central
public import Wits.GainInverse
public import Wits.GainMass
public import Wits.GaussianRisk
public import Wits.RemoteLog
public import Wits.SharpContact
public import Wits.Suffix
public import Wits.TraceCheck
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterGapCheck
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeSeriesWeights
public import WitsBenchmark.V13EndPathZRule
public import WitsBenchmark.V13EndPathXFast
public import WitsBenchmark.V14BridgePairReceipt
public import Wits.GainInverse
public import Wits.GaussianRisk
public import Wits.Suffix
public import Wits.TraceCheck






public import WitsBenchmark.V14RayCode

public import Wits.GainInverse
public import Wits.GaussianRisk
public import Wits.Suffix
public import Wits.TraceCheck







public import WitsBenchmark.V14OuterLimits




/- Source module: V14BridgeAreaSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}

/-- A global lower affine bound on each Gaussian source bin. -/
def base : ℝ := 0.999999995
def slope (c x : ℝ) := base - c/25*(x-c)
def line (u v c x : ℝ) := (u+v)/2 + 1000*(v-u)*(x-c)
def price (c u v : ℝ) := base*((u+v)/2) - c/300000*(v-u)
def integralBound (c u v : ℝ) :=
  0.001 * dens classical c * max 0 (price c u v)

theorem density_line (hx : |x-c| ≤ 0.0005) :
    dens classical c * slope c x ≤ dens classical x := by
  have h := dens_change (p:=classical) rfl c (x-c)
  rw [add_sub_cancel] at h
  rw [h,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hq
  unfold slope base
  linarith only [hq]

theorem slope_positive (hc : c ∈ Icc (49:ℝ) 56) (hx : |x-c| ≤ 0.0005) : 0 ≤ slope c x := by
  have he := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hx)
    (by linarith only [hc.1] : 0 ≤ c)
  unfold slope base
  linarith only [he,hc.2]

def primitive (c u v x : ℝ) :=
    base*((u+v)/2)*(x-c) +
    (base*1000*(v-u) - c/25*((u+v)/2))/2*(x-c)^2 -
    c/25*1000*(v-u)/3*(x-c)^3

theorem prim_slope (c u v x : ℝ) : HasDerivAt (primitive c u v)
    (slope c x * line u v c x) x := by
  have h := (hasDerivAt_id' x).sub_const c
  refine HasDerivAt.congr_deriv (((h.const_mul (base*((u+v)/2))).add ((h.pow 2).const_mul
    ((base*1000*(v-u) - c/25*((u+v)/2))/2))).sub
      ((h.pow 3).const_mul (c/25*1000*(v-u)/3))) (Eq.symm ?_)
  unfold slope line
  ring

theorem prim_price (c u v : ℝ) :
    (∫ x in (c-0.0005)..(c+0.0005), slope c x * line u v c x) =
      0.001 * price c u v := by
  have h : Continuous (fun x => slope c x * line u v c x) := by unfold slope line;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => prim_slope c u v x)
    (h.intervalIntegrable ..)]
  unfold primitive price
  ring
end Wits.Gaussian.V14.RayProof.Midpoint.Source
end
end

/- Source module: V14BridgeAreaLaw_M -/
@[expose] public section

/-! ### V14BridgeAreaLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}

theorem aff_meas (p : Scores) : Measurable (affine p) := by
  have h : Monotone cell := by
    intro x y hxy
    exact min_le_min (Nat.floor_mono (by linarith)) le_rfl
  have hc := h.measurable
  have hm : Measurable part :=
    (measurable_const.mul (measurable_id.sub measurable_const)).sub ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc)
  have ha : Measurable (fun x => p (cell x)) := (measurable_of_countable p).comp hc
  have hb : Measurable (fun x => p (cell x+1)) := (measurable_of_countable (fun k : ℕ => p (k+1))).comp hc
  exact measurable_const.max ((((measurable_const.sub hm).mul ha).add (hm.mul hb)).sub measurable_const)

theorem pay_meas (j : Bin) (p q : Scores) : Measurable (payable j p q) := by
  have ha := aff_meas p
  have hb := aff_meas q
  unfold payable
  by_cases hj : j.val < 1000
  · simp only [payable,if_pos hj]
    exact Measurable.ite measurableSet_Iio ha
      (Measurable.ite measurableSet_Iic (ha.min hb) hb)
  simp only [payable,if_neg hj]
  exact Measurable.ite measurableSet_Iio ha measurable_const

def maximum (p : Scores) := (Finset.range 241).sup' (by simp) (fun k => max 0 (p k))
theorem max_bound (p : Scores) (n : ℕ) (h : n < 241) : max 0 (p n) ≤ maximum p :=
  Finset.le_sup' (fun k => max 0 (p k)) (Finset.mem_range.mpr h)
theorem max_nonneg (p : Scores) : 0 ≤ maximum p :=
  (le_max_left ..).trans (max_bound p 0 (by decide))

theorem aff_bound (p : Scores) (hx : x ∈ states true) : affine p x ≤ maximum p := by
  obtain ⟨h,hp,_⟩ := source_cell hx
  have a := (le_max_right ..).trans (max_bound p (cell x) (by omega))
  have b := (le_max_right ..).trans (max_bound p (cell x+1) (by omega))
  exact max_le (max_nonneg _) (by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left b hp.1])

theorem payment_nonneg (j : Bin) (p q : Scores) (x : ℝ) : 0 ≤ payable j p q x := by
  unfold payable affine
  split_ifs <;> simp [le_max_left]

theorem payment_bdd (j : Bin) (p q : Scores) (hx : x ∈ states true) :
    payable j p q x ≤ max (maximum p) (maximum q) := by
  rcases le_total (edge j) x with h|h
  · exact (payable_high h).trans ((aff_bound q hx).trans (le_max_right ..))
  exact (payable_low (fun _ => by linarith)).trans ((aff_bound p hx).trans (le_max_left ..))

def weighted (j : Bin) (p q : Scores) (x : ℝ) := dens classical x * payable j p q x

theorem payment_int (j : Bin) (p q : Scores) :
    IntegrableOn (weighted j p q) (states true) := by
  have hd : Integrable (dens classical) := integrable_gaussianPDFReal _ _
  apply (hd.mul_const (max (maximum p) (maximum q))).integrableOn.mono'
  · exact ((show Continuous (dens classical) by unfold dens gaussianPDFReal;fun_prop).measurable.mul
      (pay_meas j p q)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (states_meas true)] with x hx
  have he : 0 ≤ dens classical x := gaussianPDFReal_nonneg ..
  rw [Real.norm_eq_abs,weighted,abs_of_nonneg (mul_nonneg he (payment_nonneg j p q x))]
  exact mul_le_mul_of_nonneg_left (payment_bdd j p q hx) he

theorem payment_eq (j : Bin) (p q : Scores) :
    (∫ x in states true, payable j p q x ∂classical.source) =
    ∫ x in states true, weighted j p q x := by
  rw [← integral_indicator (states_meas true),source,
    integral_gaussianReal_eq_integral_smul classical.Vpos,← integral_indicator (states_meas true)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,weighted,dens,indicator]
  split <;> simp
end Wits.Gaussian.V14.RayProof.Midpoint.Source
end
end

/-! ### V14BridgeAreaLine -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}
def left (n : ℕ) : ℝ := 49.4+n/1000
def center (n : ℕ) := left n + 0.0005
def sample (p : Scores) (n : ℕ) (x : ℝ) :=
  blend (40*(x-49.4) - (↑(n/25):ℝ)) (p (n/25)) (p (n/25+1)) - 0.00000625

theorem step (n : ℕ) : left (n+1) = left n + 0.001 := by
  simp only [left,Nat.cast_add,Nat.cast_one]
  ring

theorem segment {n : ℕ} (hn : n < 6000) (hx : x ∈ Ioo (left n) (left (n+1))) :
    cell x = n/25 := by
  have h₁ : (25:ℝ)*↑(n/25:ℕ) ≤ n := by exact_mod_cast (show 25*(n/25) ≤ n by omega)
  have h₂ : (n:ℝ)+1 ≤ 25*(↑(n/25:ℕ)+1:ℝ) := by exact_mod_cast (show n+1 ≤ 25*(n/25+1) by omega)
  rw [step] at hx
  simp only [mem_Ioo,left] at hx
  unfold cell
  have he : ⌊40*(x-49.4)⌋₊ = n/25 := by
    exact (Nat.floor_eq_iff (by linarith only [hx.1,h₁, Nat.cast_nonneg (α:=ℝ) (n/25)])).mpr
      ⟨by linarith only [hx.1,h₁],by linarith only [hx.2,h₂]⟩
  rw [he,min_eq_left (show n/25 ≤ 239 by omega)]

theorem affine_line (p : Scores) (hn : n < 6000) (hx : x ∈ Ioo (left n) (left (n+1))) :
    line (sample p n (left n)) (sample p n (left (n+1))) (center n) x ≤ affine p x := by
  refine le_trans ?_ (le_max_right _ _)
  rw [part,segment hn hx,step]
  unfold sample line center blend
  exact (show _ = _ by ring).le

theorem line_mono {u' v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') (hx : |x-c| ≤ 0.0005) :
    line u v c x ≤ line u' v' c x := by
  have h₁ := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 1/2-1000*(x-c) by linarith only [(abs_le.mp hx).2])
  have h₂ := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 1/2+1000*(x-c) by linarith only [(abs_le.mp hx).1])
  unfold line
  linarith only [h₁,h₂]

def nodePrice (j : Bin) (p q : Scores) (n : ℕ) (x : ℝ) :=
  if n < j.val then sample p n x
  else if j.val < 1000 then
    if n = j.val then min (sample p n x) (sample q n x) else sample q n x
  else 0

theorem near_center (hx : x ∈ Ioo (left n) (left (n+1))) : |x-center n| ≤ 0.0005 := by
  rw [step] at hx
  unfold center
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem below (j : Bin) (p q : Scores) (hn : n < 6000) (hx : x ∈ Ioo (left n) (left (n+1))) :
    line (nodePrice j p q n (left n)) (nodePrice j p q n (left (n+1))) (center n) x ≤
      payable j p q x := by
  have hleft : Monotone left := fun _ _ h =>
    add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  unfold nodePrice payable
  by_cases h : n < j.val
  · have hx' : x < edge j := hx.2.trans_le (hleft h)
    rw [if_pos h,if_pos h,if_pos hx']
    exact affine_line p hn hx
  have hx' : ¬ x < edge j := not_lt.mpr ((hleft (le_of_not_gt h)).trans hx.1.le)
  rw [if_neg h,if_neg h,if_neg hx']
  by_cases hj : j.val < 1000
  · rw [if_pos hj,if_pos hj,if_pos hj]
    by_cases he : n = j.val
    · subst n
      have hh : x ≤ edge j+0.001 := by
        rw [step] at hx
        exact hx.2.le
      rw [if_pos hh,if_pos rfl,if_pos rfl]
      exact le_min ((line_mono (min_le_left ..) (min_le_left ..) (near_center hx)).trans
        (affine_line p hn hx)) ((line_mono (min_le_right ..) (min_le_right ..) (near_center hx)).trans
        (affine_line q hn hx))
    have hh : ¬ x ≤ edge j+0.001 := by
      change ¬ x ≤ left j.val+0.001
      rw [←step]
      exact not_le.mpr ((hleft (show j.val+1 ≤ n by omega)).trans_lt hx.1)
    rw [if_neg he,if_neg he,if_neg hh]
    exact affine_line q hn hx
  rw [if_neg hj,if_neg hj,if_neg hj]
  simp [line]
end Wits.Gaussian.V14.RayProof.Midpoint.Source
end
end
end

/- Source module: V14RayInterpolate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000
variable {x a b c d t : ℝ} {j : Bin} {n : ℕ} {i : Bool}

theorem blend_mono (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ d) :
    blend t a b ≤ blend t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

theorem blend_fix (t x : ℝ) : blend t x x = x := by unfold blend; ring

def high (i : Bool) (s : ℕ) (x v : ℝ) :=
  classical.k^2*(v-x)^2 + 0.99987 * bill 47 0.01 600 (highTerm i (amount s) v)

def anchor (i : Bool) (s n : ℕ) :=
  min (classical.k^2*(59-knot n)^2)
    (minimum 9500 (by decide) (fun k => high i s (knot n) (node 49.5 k))) - 0.000062

theorem anchor_le (i : Bool) (s n k : ℕ) (hk : k < 9500) :
    anchor i s n + 0.000062 ≤ high i s (knot n) (node 49.5 k) := by
  rw [anchor,sub_add_cancel]
  exact (min_le_right ..).trans (minimize (by decide : 0 < 9500)
    (fun m => high i s (knot n) (node 49.5 m)) hk)

theorem end_le (i : Bool) (s n : ℕ) :
    anchor i s n + 0.000062 ≤ classical.k^2*(59-knot n)^2 := by
  rw [anchor,sub_add_cancel]
  exact min_le_left ..

theorem high_down {s k : ℕ} (h : amount s ≤ amount k) (i : Bool) (x v : ℝ) :
    high i k x v ≤ high i s x v := by
  unfold high
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply Finset.sum_le_sum
  intro a _
  unfold highTerm
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
  exact rate_down (mul_pos (rates_ok i).1 (phi_pos ..)) (phi_pos ..)
    (by unfold amount; positivity) h

theorem level_order {a b : ℕ} (hb : b ≤ 99) (h : a ≤ b) : amount (10*b) ≤ amount (10*a) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    let k : Bin := ⟨10*b, by omega⟩
    have he : groupStart k = 10*b := by unfold groupStart; simp [k, Nat.min_eq_left (show b ≤ 99 by omega)]
    have hv := (mix_ok k).2.1
    rw [shareStart,shareEnd,he,←Nat.mul_succ] at hv
    exact hv.le.trans (ih (by omega))

theorem anchor_down {a b n : ℕ} (h : amount b ≤ amount a) (i : Bool) :
    anchor i a n ≤ anchor i b n := by
  conv_rhs => unfold anchor
  rw [le_sub_iff_add_le]
  refine le_min (end_le i a n) (Finset.le_inf' _ _ ?_)
  intro k hk
  exact (anchor_le i a n k (Finset.mem_range.mp hk)).trans (high_down h _ _ _)

private theorem lower_edge (i : Bool) (j : Bin) (n : ℕ) (ht : mix j ∈ Icc (0:ℝ) 1) :
    blend (mix j) (anchor i (groupStart j) n+0.000062) (anchor i (groupStart j+10) n+0.000062) ≤ classical.k^2*(59-knot n)^2 :=
  (blend_mono ht (end_le ..) (end_le ..)).trans_eq (blend_fix ..)

private theorem lower_quote (i : Bool) (j : Bin) (x v : ℝ) :
    blend (mix j) (high i (groupStart j) x v) (high i (groupStart j+10) x v) = budgetQuote j i x v := by
  unfold high budgetQuote shareStart shareEnd blend
  ring

private theorem lower_minimum (N : ℕ) (h : 0 < N) (f : ℕ → ℝ) (a : ℝ) (hf : ∀ k < N, a ≤ f k) : a ≤ minimum N h f :=
  Finset.le_inf' _ _ fun k hk => hf k (Finset.mem_range.mp hk)

private theorem lower_node (i : Bool) (j : Bin) (n k : ℕ) (ht : mix j ∈ Icc (0:ℝ) 1) (hk : k < 9500) :
    blend (mix j) (anchor i (groupStart j) n+0.000062) (anchor i (groupStart j+10) n+0.000062) ≤ budgetQuote j i (knot n) (node 49.5 k) :=
  (blend_mono ht (anchor_le _ _ _ k hk) (anchor_le _ _ _ k hk)).trans_eq (lower_quote i j _ _)

private theorem blend_add (t a b c : ℝ) : blend t a b + c = blend t (a+c) (b+c) := by unfold blend; ring

theorem high_lower (i : Bool) (j : Bin) (n : ℕ) :
    blend (mix j) (anchor i (groupStart j) n) (anchor i (groupStart j+10) n)
      ≤ scoreHigh i j n := by
  have ht := (mix_ok j).2.2.2.1
  rw [scoreHigh,le_sub_iff_add_le,blend_add]
  exact le_min (lower_edge i j n ht) (lower_minimum _ _ _ _ fun k hk => lower_node i j n k ht hk)

theorem after90 (hj : 90 ≤ j.val) (i : Bool) (n : ℕ) : anchor i 90 n ≤ scoreHigh i j n := by
  have ha : amount (groupStart j) ≤ amount 90 := by
    apply level_order (b:=min (j.val/10) 99) (a:=9) <;> omega
  have hb : amount (groupStart j+10) ≤ amount 90 := (mix_ok j).2.1.le.trans ha
  rw [←blend_fix (mix j) (anchor i 90 n)]
  exact (blend_mono (mix_ok j).2.2.2.1 (anchor_down ha _) (anchor_down hb _)).trans
    (high_lower i j n)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end

/- Source module: V14RayRows -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false
def readRow (x k : ℕ) := (x >>> (32*k)) % 4294967296
def L : Bool → Row
  | false => readRow 0x7f13a5e07e078ea07cfca5507bf2eab07aea5ee079e301c078dcd30077d7d0c076d3fd3075d1587074cfe28073cf9b5072d0811071d294c070d5d7306fda48706edfe8806de6b6c06ceeb1a06bf7db606b0233f06a0dbb60691a71a068285460673765806647a58065591450646bb210637f7d50629475e061aa9d6060c1f3c05fda79005ef42cc05e0f0cf05d2b1c105c485a105b66c7005a8662e059a72b2058c921e
  | true => readRow 0x7f4617607e39e0407d2ed7f07c24fe707b1c52307a14d380790e83b0780962b0770570907602acd0750115807400ad1073017380720368d071068cf0700addb06f105cc06e170ab06d1ee7906c27f3406b322c806a3d9330694a28b06857ed306766e09066770250658850b0649acdf063ae7a2062c3554061d95f6060f095a06008fab05f228ec05e3d51c05d5943c05c7662805b94af705ab42b7059d4d66058f6b06
def H : Bool → ℕ → Row
  | false, 0 => readRow 0x33bd2e003589db0037617d00394430003b3210003d2b34003f2fb700413faf00435b37004582660047b5540049f419004c3eca004e957d0050f84b005367450055e28300586a1a005afe1d005d9ea200604bba0063057c0065cbf900689f41006b7f6c006e6c86007166a500746ddb00778237007aa3c9007dd2a300810ed30084586b0087af7d008b1418008e8643009206190095939e00992ee9009cd80300a08ef900a453dd00a826bb00ac079f00aff69700b3f3b000b7fef700bc187900c0403c00c4765200c8baca00cd0da500d16efb00d5decc00da5d2a00deea2200e385b400e82ff300ece8ea00f1b0a000f6872100fb6c76010060a8010563c2010a75cd010f96d40114c6e1011a05f4011f541f0124b16e012a1ddc012f998101352458013abe77014067d70146208e014be89c0151c0090157a6e1015d9d2c0163a2ea0169b827016fdcec01761140017c55280182a8ad01890bd5018f7ea70196012a019c936501a3356001a9e71901b0a89f01b779f801be5b2c01c54c3701cc4d2801d35e0801da7ed001e1af9401e8f04f01f0411001f7a1d201ff12a902069388020e24870215c59e021d76d70225383d022d09cc0234eb8a023cdd830244dfb9024cf231025514e9025d47ed02658b42026ddeec027642ee027eb74f02873c11028fd13a029876ce02a12cd202a9f34a02b2ca3b02bbb1a802c4a99802cdb20e02d6cb0602dff48d02e92ea802f2795b02fbd4a603054088030ebd1103184a430321e813032b9696033555cd033f25ae034906500352f7a8035cf9c003670c9d0371303c037b64a90385a9dd038fffe7039a66c103a4de7203af670203ba006703c4aab703cf65e203da31f703e50efe03effce603fafbc304060b9a04112c60041c5e1f0427a0df0432f4a2043e59600449cf23045555f10460edcd046c96b7047850b104841bb9048ff7d9049be51204a7e36804b3f2dd04c0137304cc452d04d8880d04e4dc1504f1414904fdb7aa050a3f3b0516d7fe052381f705303d27053d09910549e7380556d61f0563d6470570e7b3057e0a66058b3e63059883a705a5da3505b3421205c0bb4305ce45ca05dbe1a905e98ed905f74d6206051d49
  | false, 1 => readRow 0x33f68b0035c4a300379db4003981d9003b712e003d6bcc003f71cc004183450043a0520045c9090047fd82004a3dd6004c8a19004ee260005146c60053b75b005634370058bd6f005b5317005df5420060a40600635f750066279f0068fc9b006bde79006ecd4d0071c9250074d2170077e831007b0b85007e3c2300817a1b0084c57e00881e5d008b84c1008ef8bf00927a65009609c20099a6e0009d51d400a10aa900a4d16900a8a62500ac88eb00b079c600b478c600b885f100bca15800c0cb0900c5030e00c9496f00cd9e4100d2018300d6734c00daf39f00df828900e4201800e8cc5500ed874800f250fb00f7297b00fc10d10101070701060c27010b20360110434201157554011ab677012006ad01256604012ad488013052360135df26013b7b50014126ca0146e194014cabb70152853f01586e32015e669101646e6c016a85c80170acac0176e320017d292901837ed00189e41a0190590f0196ddb7019d721701a4163801aaca2001b18dcf01b8615001bf44ae01c637eb01cd3b0801d44e1501db711001e2a40201e9e6f301f139e301f89cdd02000fe4020792fd020f26350216c980021e7cf502264096022e145b0235f857023dec8d0245f102024e05b402562aac025e5ff10266a587026efb73027761b9027fd85d02885f640290f6d202999eac02a256f602ab1fb502b3f8ee02bce2a402c5dcdd02cee79e02d802e402e12eb702ea6b1e02f3b81e02fd15b9030683ea031002c10319924403233267032ce33b0336a4c6034076fa034a59ef03544d9d035e520a0368673e03728d33037cc3f803870b84039163e7039bcd1a03a6472603b0d21003bb6dd103c61a7d03d0d80503dba67703e685db03f1762203fc775f040789940412acbc041de0dc042925fd04347c21043fe345044b5b6a0456e49c04627edb046e2a2a0479e68b0485b3fa04919280049d822004a982de04b594ba04c1b7b904cdebdc04da312504e6879804f2ef3604ff6803050bf20005188d30052539960531f734053ec60d054ba6230558977905659a110572adef057fd314058d097f059a513105a7aa3105b5148305c2902805d01d2405ddbb7405eb6b1605f92c150606fe75
  | false, 2 => readRow 0x3430100035ff930037da150039bfae003bb079003dac92003fb40f0041c7090043e59b00460fda004845df004a87c1004cd596004f2f7300519571005407a30056861c005910f6005ba842005e4c150060fc830063b99f0066837800695a28006c3dba006f2e4700722bda0075368700784e61007b7377007ea5d90081e599008532c700888d6e008bf5a1008f6b720092eee800968019009a1f11009dcbdb00a1868900a54f2800a925c400ad0a6b00b0fd2900b4fe0b00b90d1f00bd2a7300c1560d00c58ffd00c9d85200ce2f0e00d2944800d7080000db8a4a00e01b3000e4bab500e968ea00ee25d900f2f18b00f7cc0b00fcb5620101ad9a0106b4bd010bcad50110efec01162404011b672e0120b97401261ad8012b8b6701310b2a01369a25013c38660141e5f30147a2d1014d6f0e01534aad015935b5015f303201653a2a016b53a501717ca80177b53a017dfd640184552c018abc9b019133b40197ba7f019e510501a4f74b01abad5a01b2733801b948e401c02e6a01c723d501ce292201d53e5b01dc638a01e398aa01eaddd101f232f001f9982202010d5a020892ac021028160217cd9c021f834b02274921022f1f230237055c023efbd102470280024f196f025740a7025f782d0267c00502701833027880bb0280f9a3028982ee02921ca1029ac6c102a3815102ac4c5802b527d802be13d702c7105a02d01d6502d93af802e2691702eba7ca02f4f71702fe57020307c782031148a8031ada7b03247cf0032e30150337f3f40341c87b034badc40355a3c7035faa890369c2130373ea5f037e237c03886d600392c81b039d33a803a7b00e03b23d5303bcdb6f03c78a7603d24a5c03dd1b2b03e7fcec03f2ef9303fdf32e040907c204142d4d041f63cc042aab4e043603d404416d5c044ce7e4045873790464101b046fbdce047b7c9504874c6e04932d5a049f1f6104ab228504b736ca04c35c3104cf92bc04dbda6f04e8334c04f49d550501188d050da4f6051a42930526f1660533b172054082b9054d653e055a590405675e0c0574745b05819bed058ed4c5059c1eea05a97a5e05b6e72305c4653d05d1f4ad05df956a05ed478205fb0af80608dfcf
  | false, 3 => readRow 0x3469c100363ab0003816a10039fdaf003beff0003ded85003ff67f00420afb00442b12004656da00488e6b004ad1dc004d2143004f7cb50051e44b0054581a0056d833005964ae005bfd9e005ea31900615532006413f90066df840069b7e7006c9d2e006f8f7100728ec200759b2d0078b4c6007bdb9e007f0fc60082514e0085a0410088fcb4008c66b9008fde55009363a20096f6a5009a9774009e461b00a202a300a5cd1d00a9a59900ad8c2100b180c300b5838d00b9948900bdb3c100c1e14700c61d2800ca676500cec01900d3273f00d79cef00dc212f00e0b40800e5558800ea05bb00eec4a800f3925800f86ed800fd5a300102546b01075d90010c75ac01119cc70116d2ed011c182301216c700126cfe5012c42800131c45401375561013cf5b60142a5530148644b014e329d015410510159fd75015ffa0f01660623016c21b701724cd601788788017ed1d201852bbc018b954d01920e8c01989781019f302d01a5d89a01ac90cf01b358d501ba30b201c1186101c80ff601cf177601d62edb01dd563901e48d8c01ebd4e101f32c3701fa939b02020b090209929402112a300218d1f1022089db022851e602302a250238129b02400b4b0248143402502d63025856db026090a20268dabb0271352b02799ff602821b21028aa6b0029342a8029bef0d02a4abe402ad793202b656fa02bf454202c8440d02d1536202da734402e3a3ae02ece4ad02f6364702ff988003090b5003128ec6031c22e80325c7b0032f7d260339435703431a32034d01cf0356fa270361033e036b1d1e037547c0037f83340389cf7103942c85039e9a6b03a9192a03b3a8cb03be494203c8faa403d3bce703de901303e9743103f4693803ff6f31040a86240415ae100420e6f0042c30d204378bb90442f7a7044e7492045a02890465a18f047151a6047d12d10488e5120494c86604a0bcd304acc25f04b8d90b04c500da04d139cf04dd83eb04e9df3204f64ba60502c949050f581e051bf8270528a96705356be105423f96054f248a055c1abf0569223805763af3058364f30590a03c059decd305ab4aba05b8b9f405c63a8205d3cc5d05e16f8f05ef241e05fcea0b060ac158
  | false, 4 => readRow 0x34a39d003675f900385359003a3bdc003c2f94003e2ea40040391c00424f1b004470b700469e080048d725004b1c26004d6d1f004fca28005233560054a8c200572a7a0059b896005c532c005efa500061ae1300646e8600673bc3006a15d7006cfcd6006ff0d00072f1db0076000500791b5f007c43fa007f79e50082bd3200860df000896c32008cd801009051710093d88f00976d6a009b100d009ec08c00a27ef200a64b4c00aa25a700ae0e1100b2049500b6094200ba1c2400be3d4900c26cbb00c6aa8400caf6b700cf515400d3ba7300d8321300dcb84900e14d1d00e5f09600eaa2c000ef63a800f4335700f911d600fdff300102fb6e0108069a010d20bf011249e10117820c011cc94d01221fa901278526012cf9d701327db5013810d9013db33a014364f1014925fb014ef6620154d632015ac5720160c4210166d24e016cf00101731d3f01795a11017fa67c01860288018c6e3b0192e99e019974b601a00f8b01a6ba2301ad747f01b43eac01bb18b201c2029301c8fc5201d005fe01d71f9501de492001e582a901eccc2b01f425b801fb8f4c020308f2020a92b002122c840219d67f0221909d02295ae40231355f0239201302411afa024926220251419002596d480261a94f0269f5a90272525b027abf6902833cd6028bcaa9029468e7029d179202a5d6af02aea64302b7865302c076e302c977f802d2899702dbabc402e4de7b02ee21c702f775ad0300da34030a4f550313d519031d6b8c032712a60330ca6d033a92f003446c1f034e560f035850bc03625c28036c785f0376a5570380e322038b31b70395912303a0016303aa827c03b5147703bfb74903ca6b0703d52fa703e0052f03eaebaa03f5e3100400eb67040c04b904172f0704226a47042db68a043913d20444822104500171045b91cc046733350472e5b0047ea940048a7de6049663a404a25a7804ae626b04ba7b7e04c6a5b604d2e11304df2d9904eb8b4a04f7fa2805047a3605110b76051dadec052a6199053726800543fca40550e407055ddcab056ae690057801b705852e2805926be3059fbaed05ad1b4705ba8cf305c80ff005d5a43d05e349e405f100e805fec94c060ca306
  | false, 5 => readRow 0x34dda50036b16d0038903e003a7a33003c6f65003e6fef00407be7004293690044b68b0046e5640049200e004b669f004db92b005017ca005282920054f99900577cf1005a0cb1005ca8ec005f51b8006207240064c94600679834006a73fa006d5cb100705263007355270076650f00798229007cac86007fe4370083294c00867bd60089dbe3008d49800090c4c300944db10097e461009b88e0009f3b3500a2fb7500a6c9ac00aaa5e600ae903200b2889b00b68f2f00baa3fb00bec70700c2f86300c7381e00cb863900cfe2cd00d44dd900d8c77200dd4f9d00e1e66500e68bd800eb400000f002e600f4d49300f9b51300fea46d0103a2ad0108afdc010dcc050112f73101183169011d7ab00122d31701283aa5012db15f013337530138cc82013e70fc014424c50149e7e2014fba6401559c4c015b8d9f01618e6b01679eb6016dbe870173ede5017a2cd601807b620186d98f018d47650193c4eb019a522701a0ef2101a79be001ae586b01b524bf01bc00ec01c2ecfb01c9e8e801d0f4bf01d8108a01df3c4101e677fc01edc3b001f51f7201fc8b3702040715020b930402132f12021adb4702229799022a641c023240d3023a2dbf02422ae2024a3848025255f5025a83ed0262c234026b10d002736fc1027bdf0f02845ebf028ceed702958f59029e404c02a701b102afd38c02b8b5e402c1a8bc02caac1a02d3c00202dce47a02e6198002ef5f1702f8b54a03021c1e030b939003151ba3031eb46503285dd1033217ea033be2be0345be41034faa850359a7870363b548036dd3d40378032303824345038c94320396f5f603a1688f03abec0203b6805803c1258403cbdb9d03d6a29a03e17a7f03ec635703f75d1c040267d2040d83820418b0310423edd2042f3c75043a9c1e04460ccf04518e84045d21410468c50e047479ed04803fe1048c16ec0497ff1104a3f84f04b002a804bc1e2404c84ac304d4888904e0d77804ed379204f9a8db05062b540512bf00051f63e2052c19fc0538e1500545b9e20552a3b4055f9ec3056cab140579c8ac0586f78d059437ba05a1893605aeec0305bc602005c9e58a05d77c4c05e5246805f2dde20600a8b8060e84e4
  | false, 6 => readRow 0x3517d90036ed0d0038cd4e003ab8b8003caf63003eb1680040bedf0042d7e40044fc8c00472cef00496926004bb147004e05660050659c0052d1fd00554aa10057cf9a005a60fc005cfedd005fa95000626067006524380067f4d7006ad250006dbcbc0070b42a0073b8a90076ca4d0079e927007d154800804ebe0083959d0086e9f0008a4bc7008dbb36009138460094c30c00985b8f009c01e3009fb61600a3783200a7484600ab266000af128e00b30cdc00b7155400bb2c0400bf50fb00c3844600c7c5e800cc15f900d0747800d4e17c00d95d0500dde72600e27fea00e7275700ebdd7700f0a25800f5760300fa588200ff49df01044a240109595a010e77880113a4b80118e0f8011e2c50012386bf0128f05a012e69240133f12601398868013f2ef50144e4cf014aaa0701507e9d0156629a015c5609016258f201686b5a016e8d470174bec1017affd10181507d0187b0cd018e20c80194a073019b2fd301a1cef201a87dd601af3c8801b60b0c01bce96201c3d79901cad5b901d1e3ba01d901b201e02f9d01e76d8501eebb6e01f6195f01fd875b0205056e020c9392021431da021be04102239ece022b6d8c02334c7f023b3ba202433b03024b4aa702536a93025b9acb0263db51026c2c2a02748d5c027cfeed028580e1028e133c0296b603029f693b02a82ce802b1010d02b9e5ac02c2dacc02cbe07302d4f6a502de1d6702e754bb02f09c9e02f9f51e03035e3f030cd80103166263031ffd750329a9330333659d033d32c30347109a0350ff30035afe8703650e9d036f2f7f037961240383a39d038df6e103985afe03a2cff003ad55bc03b7ec6d03c293f403cd4c6803d815c203e2f00303eddb3803f8d75c0403e46f040f027f041a318d042571900430c293043c249d044797af04531bca045eb0ea046a571a04760e5d0481d6b5048db02504999aaf04a5965504b1a31804bdc0fb04c9f00204d6303004e2818904eee40d04fb57c00507dca4051472bb05211a09052dd290053a9c52054777510554638b05616108056e6fc9057b8fd10588c123059603c105a357af05b0bcef05be337605cbbb5405d9548a05e6ff1c05f4bb0c0602884d061066f0
  | false, 7 => readRow 0x355236003728d900390a8b003af769003cef8e003ef30d0041020500431c8d004542bc004774a90049b26c004bfc1e004e51d10050b39e0053219800559bd900582272005ab578005d54fe006001190062b9dc00657f5e006851ab006b30da006e1cfb0071162200741c5f00772fc0007a505b007d7e3f0080b97c008402200087583c008abbe2008e2d1f0091ac01009538980098d2f5009c7b1e00a0312900a3f52100a7c71400aba70e00af951d00b3914d00b79bac00bbb44800bfdb2900c4105a00c853f000cca5ea00d1066000d5755000d9f2d200de7eeb00e319a200e7c30800ec7b2500f1420400f617ae00fafc2d00ffef8b0104f1d1010a030a010f23400114527d011990c2011ede2101243aa40129a647012f21220134ab32013a4489013fed240145a517014b6c620151430d01572924015d1eb0016323b101693831016f5c3b01758fd4017bd303018225d001888842018efa5f01957c2e019c0db801a2aefe01a9600801b020e001b6f18d01bdd21201c4c27201cbc2bd01d2d2f001d9f31301e1233301e8634701efb36701f7138601fe83ba020603fd020d945a021534db021ce5750224a63d022c77360234585f023c49be02444b5c024c5d3f02547f6a025cb1df0264f4a2026d47bb0275ab30027e1f030286a33a028f37d90297dce502a0926202a9585502b22ec202bb15ab02c40d1402cd150302d62d7f02df568b02e8902c02f1da5c02fb35280304a097030e1ca90317a95a032146ba032af4cb0334b385033e82fd0348632703525411035c55bc0366682703708b5f037abf5a0385042b038f59c60399c03b03a4378603aebfab03b958b703c4029803cebd6703d9891e03e465ba03ef534c03fa51d004056141041081af041bb31c0426f581043248e4043dad4f044922c20454a941046040c5046be9580477a2fe04836dbb048f4990049b367f04a7348b04b343b704bf640304cb957304d7d80a04e42bcb04f090b904fd06d605098e24051626a70522d061052f8b54053c5781054934e9055623920563237d057034ad057d5726058a8ae90597cff905a5265805b28e0205c006fc05cd914d05db2cf805e8d9ff05f6985c060468120612492c
  | false, 8 => readRow 0x358cbd003764ce003947f4003b3646003d2fe4003f34e000414558004361640045891a0047bc910049fbe2004c4724004e9e6b005101d0005371640055ed410058757b005b0a23005dab5000605914006313840065dab50068aeb2006b8f98006e7d6d0071784c0074804500779568007ab7c4007de76a0081246b00846ed70087c6bf008b2c33008e9f3c00921ff30095ae5b00994a8b009cf49100a0ac7500a4724800a8461800ac27f300b017e400b415fa00b8224100bc3cc000c0658a00c49cac00c8e22900cd361700d1987900d6096300da88d500df16e200e3b39500e85ef700ed190e00f1e1e800f6b99000fba00f01009570010599bc010aacf9010fcf3201150073011a40c7011f902f0124eeb9012a5c71012fd9550135657b013b00dd0140ab9001466595014c2ef4015207b90157efeb015de78a0163eea5016a054201702b6a01766122017ca6710182fb5f01895ff2018fd43101965823019cebd101a38f4001aa427501b1057301b7d84701bebaf901c5ad8601ccaffa01d3c26001dae4af01e216fd01e9594401f0ab9401f80de701ff8051020702c6020e955b0216380e021deae20225ade5022d811702356477023d581302455bef024d701002559477025dc92802660e2b026e63860276c93b027f3f510287c5cb02905cae029903fe02a1bbc102aa83f902b35cad02bc45e102c53f9202ce49ca02d7648f02e08fe602e9cbd202f3185002fc75690305e325030f61870318f08603229036032c4099033601a3033fd36c0349b5eb0353a927035dad270367c1e60371e774037c1dc5038664ec0390bcdf039b25ac03a59f5003b029cf03bac53503c5717003d02e9a03dafcae03e5dba603f0cb9503fbcc770406de4604120112041d34de042879a50433cf69043f3634044aae08045636e90461d0d3046d7bc9047937d3048504f30490e32d049cd28104a8d2f404b4e48604c1073b04cd3b1504d9801404e5d63e04f23d9604feb61d050b3fd60517dac5052486e905314445053e12dc054af2b20557e3c90564e6230571f9c3057f1eab058c54de05999c5f05a6f52b05b45f4405c1dab105cf677605dd059505eab50e05f875d90606480606142b96
  | false, 9 => readRow 0x35c7700037a0ef00398588003b7550003d7067003f76e0004188d90043a6690045cfa6004804a7004a4586004c925a004eeb35005150310053c16000563eda0058c8b4005b5f00005e01d30060b14100636d5e0066363c00690bec006bee84006ede130071daab0074e45f0077fb3f007b1f5c007e50c600818f8e0084dbc400883579008b9cb5008f119100929415009624570099c25a009d6e3500a127f500a4efa700a8c55600aca91100b09ae300b49adb00b8a90500bcc57000c0f02600c5292e00c9709e00cdc67800d22acf00d69da600db1f1100dfaf1700e44dbe00e8fb1700edb72b00f2820300f75baa00fc442901013b8a010641d7010b571b01107b5f0115aea7011af0ff012042760125a30c012b12ce013091c501361ff6013bbd6e01416a330147264a014cf1c20152cc9e0158b6e2015eb09d0164b9d5016ad2900170fad6017732ac017d7a1b0183d129018a37dd0190ae3f01973454019dca2501a46fb801ab251601b1ea4101b8bf3c01bfa41601c698d501cd9d7201d4b20201dbd68501e30aff01ea4f7b01f1a3f801f9088202007d1c020801c8020f969602173b7a021ef0890226b5c6022e8b2c023670c8023e66a102466cba024e83180256a9b9025ee0a9026727ed026f7f880277e77f02805fd70288e894029181bb029a2b5002a2e55702abafd502b48ad002bd764b02c6724802cf7ec902d89bd702e1c97702eb07ae02f4567b02fdb5e0030725e90310a69a031a37e90323d9e8032d8c9c03374ff703412412034b08e40354fe73035f04c803691bdb037343bf037d7c650387c5e30392202d039c8b5203a7074f03b1942603bc31e703c6e07d03d1a00103dc707203e751c603f2441103fd475204085b7f041380a9041eb6d40429fdfd043556200440bf4c044c39820457c4c404636113046f0e6c047accda04869c5e04927cfc049e6eb604aa718e04b6858704c2aaa204cee0e404db284d04e780e104f3eaa305006593050cf1b605198f0d05263d9c0532fd64053fce69054cb0ac0559a4300566a8f90573bf080580e660058e1f04059b68f305a8c42b05b630b605c3ae9605d13dcf05dede6205ec904605fa53860608282806160e2f
  | true, 0 => readRow 0x3427af0035f70d0037d1690039b6df003ba784003da37a003faad10041bda80043dc150046063100483c12004a7dd0004ccb83004f253b00518b180053fd2500567b7d00590635005b9d60005e41110060f15d0063ae590066781200694ea0006c3214006f228100721ff400752a840078423f007b6737007e997c0081d91e0085262e008880ba008be8d0008f5e850092e1e0009672f8009a11d2009dbe8300a1791800a5419e00a9182100acfcaf00b0ef5500b4f01f00b8ff1c00bd1c5700c147de00c581b600c9c9f500ce209c00d285c200d6f96600db7b9d00e00c6e00e4abe000e95a0300ee16e000f2e28100f7bcf000fca63701019e5e0106a571010bbb7a0110e0820116148e011b57a90120a9e101260b39012b7bbb0130fb7301368a62013c28990141d61b014792ef014d5f2301533ab8015925b8015f202d01652a1e016b439101716c8e0177a519017ded3d01844501018aac6b019123800197aa48019e40ca01a4e70d01ab9d1901b262f601b938a001c01e2601c7139101ce18de01d52e1701dc534801e3886901eacd9201f222b401f987e90200fd240208827a021017e90217bd74021f732902273905022f0f0e0236f54d023eebc90246f281024f0978025730b9025f68480267b02902700862027870f50280e9e70289733e02920cfe029ab72a02a371c802ac3cdc02b5186b02be047a02c7010c02d00e2702d92bc802e259f702eb98bd02f4e81c02fe48160307b8aa031139e5031acbcc03246e53032e218e0337e57e0341ba1d034b9f7e03559594035f9c700369b40e0373dc74037e15a603885fa70392ba77039d262203a7a29f03b2300103bcce3703c77d5703d23d5e03dd0e4603e7f02103f2e2ec03fde6a20408fb52041420ff041f579e042a9f3d0435f7e10441618c044cdc3a045867ee046404b1046fb285047b716c0487416a04932280049f14ab04ab17f404b72c5d04c351e904cf889a04dbd07304e8297704f493a805010f08050d9b99051a395f0526e85c0533a89305407a06054d5cb7055a50a9056755dc05746c500581940d058ecd14059c176805a9730d05b6e00305c45e4b05d1ede105df8ed105ed411d05fb04c80608d9cc
  | true, 1 => readRow 0x34615c0036322500380df10039f4da003be6f7003de466003fed3c004201950044218800464d2c00488498004ac7e5004d172b004f72790051d9ee00544d970056cd8e005959e8005bf2b7005e981000614a07006408b00066d4190069ac5c006c9183006f83a8007282d800758f240078a89e007bcf59007f0362008244cd008593a60088effb008c59e2008fd165009356950096e97e009a8a34009e38bd00a1f52c00a5bf8e00a997f000ad7e6000b172e900b5759b00b9868100bda5a300c1d31200c60edc00ca590500ceb1a200d318b400d78e5200dc127c00e0a54200e546b100e9f6d100eeb5ab00f3834900f85fb700fd4b000102452c01074e42010c664e01118d5a0116c371011c089b01215cda0126c041012c32d20131b4980137459a013ce5e40142957701485466014e22ad015400590159ed75015fea060165f612016c119f01723cb801787763017ec1a801851b8d018b85190191fe5401988745019f1fef01a5c85801ac808b01b3488f01ba206b01c1081a01c7ffae01cf072f01d61e9401dd45f301e47d4801ebc49f01f31bf701fa835f0201fad00209825f02111a000218c1c5022079b5022841c702301a0b02380288023ffb410248043202501d68025846e9026080b90268cadb027125560279902b02820b62028a96fd02933301029bdf7302a49c5702ad69b202b6478902bf35e002c834bc02d1442102da640f02e3948a02ecd59c02f6274802ff89920308fc7403127ffe031c14360325b90e032f6e9b033934df03430bd0034cf3850356ebef0360f520036b0f14037539d2037f755a0389c1b303941edd039e8ce103a90bb703b39b7403be3c0603c8ed8103d3afe503de832a03e9676203f45c8c03ff62a0040a79af0415a1bc0420dabe042c24be04377fc20442ebcf044e68e30459f6fa0465962004714658047d07a40488da070494bd8304a0b21a04acb7c904b8ce9a04c4f68e04d12fa904dd79eb04e9d55904f641f40502bfbf050f4ebd051beeef0528a05a053562fe054236df054f1bff055c125c056919fb057632e005835d0e05909887059de54e05ab436505b8b2cf05c6338205d3c58d05e168f205ef1db505fce3d4060abb47
  | true, 2 => readRow 0x349b3400366d6900384aa5003a3301003c2697003e258000402fd5004245b000446728004694550048cd4d004b122a004d6302004fbfe6005228f400549e3a00571fd00059adcb005c4840005eef410061a2e40064633800673052006a0a48006cf125006fe5010072e5ee0075f3f800790f33007c37b0007f6d7f0082b0ae0086014f00895f73008ccb290090447b0093cb7f0097603d009b02c7009eb32c00a2717900a63db800aa17fa00ae004b00b1f6b900b5fb4e00ba0e1800be2f2500c25e8300c69c3500cae85100cf42da00d3abe500d8237000dca99300e13e5500e5e1b900ea93d100ef54a700f4244500f902b300fdeffc0102ec2a0107f746010d115c01123a710117728d011cb9bf012210100127757f012cea2301326df60138010d013da3650143551101491611014ee66f0154c636015ab56d0160b4140166c23a016cdfe501730d1d017949e9017f964e0185f255018c5e040192d96201996477019fff4801a6a9de01ad643801b42e6301bb086701c1f24801c8ec0601cff5b201d70f4a01de38d701e5726001ecbbe501f4157501fb7f0c0202f8b6020a827802121c500219c6500221807402294ac10231254202390ffc02410aec0249161b0251319102595d52026199620269e5c602724282027aaf9a02832d14028bbaf30294593c029d07f302a5c71e02ae96c002b776de02c0677e02c968a202d27a5102db9c8e02e4cf5402ee12b102f766ab0300cb45030a40750313c64e031d5cd5032704000330bbdd033a847503445db8034e47c00358428003624e06036c6a50037697640380d544038b23f503958377039ff3d503aa750403b5071b03bfaa0903ca5ddf03d522a003dff84203eaded703f5d6610400ded3040bf841041722ac04225e11042daa71043907d704447645044ff5bd045b8638046727c20472da5e047e9e0f048a72d7049658b804a24fb604ae57d104ba710904c69b6604d2d6e904df239504eb816c04f7f072050470a805110212051da4b0052a588805371d990543f3e80550db71055dd43c056ade4b0577f9a10585263f0592642a059fb36305ad13ee05ba85c205c808e905d59d6905e3434305f0fa7c05fec308060c9cf2
  | true, 3 => readRow 0x34d5370036a8d900388785003a7154003c6663003e66c60040729b004289f90044acf70046dbad00491632004b5c9e004daf0900500d830052782a0054ef0e00577243005a01e0005c9dfa005f46a40061fbf20064bdf200678cbf006a6866006d50fc0070468f00734935007658fe007975fa007ca039007fd7cc00831cc300866f2f0089cf22008d3ca20090b7c90094409c0097d732009b7b93009f2dd000a2edf600a6bc1400aa983600ae826800b27ab900b6813500ba95e900beb8e100c2ea2500c729c900cb77d000cfd44e00d43f4600d8b8cc00dd40e200e1d79700e67cf800eb310e00eff3e200f4c57e00f9a5ed00fe9537010393660108a085010dbc9e0112e7bb011821e6011d6b1f0122c37901282afb012da1a7013327910138bcb3013e6123014414e00149d7f5014faa6d01558c4c015b7d9701617e5b01678e9e016dae680173ddbf017a1cab01806b310186c959018d372a0193b4ab019a41e401a0deda01a78b9701ae482001b5147201bbf09e01c2dcac01c9d89901d0e47001d8003c01df2bf401e667b101edb36601f50f2b01fc7af30203f6d5020b82c802131eda021acb140222876c022a53f4023230b2023a1da502421ad0024a283e025245f3025a73f30262b244026b00e902735fe6027bcf3f02844efb028cdf1e02957fad029e30ac02a6f21c02afc40502b8a66b02c1995202ca9cc002d3b0b902dcd54102e60a5402ef4ffe02f8a64403020d2b030b84ab03150cd3031ea5aa03284f2703320956033bd4400345afd7034f9c32035999470363a722036dc5c20377f52c03823563038c866b0396e84603a15afd03abde8603b672f703c1184003cbce7103d6959003e16d8d03ec567f03f7506804025b39040d77050418a3d00423e197042f3058043a901f044600ee045182c8045d15aa0468b99704746e97048034ac048c0bd90497f42004a3ed8404aff80604bc13aa04c8406f04d47e5a04e0cd7004ed2db104f99f21050621c20512b597051f5aa3052c10e60538d8630545b11b05529b13055f964d056ca2cb0579c0910586efa105942ffd05a181a905aee49f05bc58e405c9de8005d7757405e51dc405f2d76c0600a26a060e7ecb
  | true, 4 => readRow 0x350f640036e4740038c491003aafd4003ca65c003ea83a0040b58e0042ce6f0044f2f30047233300495f44004ba741004dfb3f00505b500052c790005540120057c4e6005a5626005cf3e6005f9e3900625530006518df0067e95e006ac6b7006db1040070a8500073acb10076be370079dcf3007d08f50080424e0083890e0086dd47008a3f00008dae5200912b480094b5f100984e5a009bf495009fa8ad00a36aae00a73aa800ab18aa00af04bf00b2fef500b7075700bb1df000bf42cf00c3760400c7b79000cc078a00d065f600d4d2e500d94e5a00ddd86800e2711900e7187100ebce7f00f0934f00f566e800fa495700ff3aa301043ad7010949fe010e681f011395400118d170011e1cba0123771d0128e0ab012e59690133e15e01397896013f1f180144d4e8014a9a1601506ea201565296015c45fd016248de01685b3f016e7d240174ae98017aefa1018140480187a093018e108901949030019b1f8d01a1bea801a86d8a01af2c3901b5fabc01bcd91001c3c74701cac56601d1d36701d8f16001e01f4c01e75d3501eeab2101f6091401fd77140204f52b020c83520214219e021bd00b02238e9d022b5d6102333c5b023b2b8502432aed024b3a9902535a8d025b8acd0263cb5e026c1c4102747d7d027cef1902857118028e037f0296a653029f599802a81d5202b0f18102b9d62f02c2cb5e02cbd11502d4e75702de0e2a02e7458c02f08d8102f9e61303034f48030cc9190316538f031feeb603299a8503335704033d24420347022b0350f0d9035af04303650072036f216803795328038395b7038de91703984d4903a2c25a03ad483c03b7df0703c286ab03cd3f3803d808b303e2e30d03edce5c03f8caa20403d7d3040ef5fe041a2528042565510430b672043c189904478bca04531006045ea54e046a4b9e047603020481cb7c048da50d04998fba04a58b8404b1986d04bdb67804c9e5a804d625fe04e2777c04eeda2704fb4e020507d30e0514694e052110c4052dc971053a935905476e7f05545ae50561588e056e677c057b87b20588b9330595fc0005a3501a05b0b57e05be2c3605cbb44605d94dae05e6f87305f4b487060281fc061060d4
  | true, 5 => readRow 0x3549bb00372039003901c9003aee80003ce680003ee9db0040f8af004313130045391e00476ae70049a886004bf213004e47a50050a94d0053172600559145005817bb005aaa9e005d4a04005ff5fe0062aea0006573ff0068462e006b253b006e113d00710a4600741061007723a5007a4421007d71e70080ad060083f59000874b8e008aaf16008e203900919efd00952b7b0098c5ba009c6dca00a023bb00a3e79a00a7b97400ab995600af874c00b3836300b78daa00bba62e00bfccfa00c4021400c8459200cc977900d0f7d800d566b500d9e42400de702700e30acc00e7b41f00ec6c2b00f132f800f6089100faecff00ffe04c0104e2820109f3ab010f13d2011442ff01198138011ece8801242afd01299695012f116201349b68013a34b3013fdd430145952c014b5c6c0151330e0157191d015d0ea00163139801692811016f4c1401757fa6017bc2d00182159701887804018eea1c01956be7019bfd6d01a29eb101a94fb801b0108d01b6e13901bdc1bd01c4b21c01cbb26601d2c29a01d9e2be01e112de01e852f401efa31601f7033801fe736f0205f3b6020d84160215249b021cd53b02249608022c670702344837023c399d02443b43024c4d2d02546f5f025ca1df0264e4ac026d37cf02759b4d027e0f2b0286936d028f28180297cd3102a082bb02a948bb02b21f3502bb062a02c3fda202cd05a102d61e2d02df474a02e880fa02f1cb3a02fb26190304919b030e0dbc03179a81032137f7032ae6180334a4e9033e7477034854b4035245b6035c4774036659f803707d44037ab15a0384f640038f4bf70399b28203a429eb03aeb22703b94b4c03c3f54b03ceb03203d97c0a03e458c103ef466c03fa4510040554a004107529041ba6b20426e93d04323cbf043da147044916d904549d7704603524046bddd8047797a00483627e048f3e74049b2b8604a729b604b3390504bf597804cb8b0f04d7cdce04e421b704f086cc04fcfd110509848605161d300522c711052f822a053c4e8005492c1305561ae705631aff05702c5d057d4f03058a82f40597c83105a51eb605b2868d05bfffb805cd8a3b05db261805e8d34905f691d2060461bd0612430c
  | true, 6 => readRow 0x35843e00375c2a00393f2b003b2d59003d26d1003f2ba900413bfe004357e600457f770047b2ca0049f1f7004c3d15004e943a0050f77a005366ed0055e2a800586ac0005aff47005da05200604df4006308420065cf510068a330006b83f3006e71aa00716c6b0074744600778947007aab85007ddb0e008117f3008462410087ba0b008b1f63008e9250009212eb0095a13800993d4e009ce73800a09f0100a464bb00a8387200ac1a3400b00a0d00b4080a00b8143900bc2ea300c0575500c48e6000c8d3c900cd27a000d189ef00d5fac300da7a2100df081c00e3a4bc00e8500900ed0a0e00f1d2d600f6aa6d00fb90db0100862b01058a67010a9d97010fbfc00114f0f2011a3137011f80930124df0f012a4cbb012fc992013555ad013af10301409bac014655a6014c1efb0151f7b70157dfdf015dd7750163de890169f51f01701b40017650f1017c963b0182eb2301894fb0018fc3eb019647d9019cdb8201a37eee01aa322101b0f51d01b7c7ef01beaaa001c59d2c01cc9fa001d3b20601dad45501e206a501e948ee01f09b3f01f7fd9501ff70030206f27a020e8513021627cb021ddaa402259dac022d70e50235544b023d47ee02454bd1024d5ff90255846b025db9240265fe31026e53950276b955027f2f750287b5fb02904ce90298f44602a1ac1502aa745b02b34d1d02bc365c02c5301c02ce3a6402d7553902e080a102e9bc9e02f3092a02fc66560305d425030f52960318e1aa0322816f032c31e20335f303033fc4e30349a77303539ac8035d9edb0367b3b30371d955037c0fc1038656fd0390af0c039b17ef03a591b103b01c4603bab7c503c5641f03d0216103daef9403e5cea803f0beb103fbbfb10406d1a10411f489041d287104286d5b0433c33f043f2a28044aa21b04562b1b0461c52a046d704504792c700484f9b20490d80d049cc78404a8c81a04b4d9d004c0fca904cd30a804d975cf04e5cc2104f2339f04feac4d050b362e0517d14305247d8f05313b15053e09d7054ae9d80557db1a0564dda10571f16e057f1684058c4ce60599948c05a6ed8205b457cb05c1d36a05cf606005dcfeae05eaae4d05f86f4c060641ad06142572
  | true, 7 => readRow 0x35beed0037984700397cb9003b6c5f003d674e003f6da500417f7a00439ce50045c5fe0047fadc004a3b96004c8845004ee0ff005145d70053b6e40056343c0058bdf4005b541f005df6d00060a61c0063621700662ad600690064006be2de006ed24b0071cec40074d85a0077ef1c007b131b007e4467008183100084cf28008828bf008b8fe1008f04a00092870a0096172d0099b517009d60d900a11a7f00a4e21600a8b7ab00ac9b4d00b08d0900b48ce900b89afb00bcb74d00c0e1ee00c51ae000c9623800cdb7fe00d21c3f00d68f0300db105b00dfa04a00e43edf00e8ec2600eda82800f272ef00f74c8400fc34f201012c4301063280010b47b301106be801159f23011ae16d012032d40125935f012b03130130820001361024013bad9101415a4a01471657014ce1c60152bc970158a6d3015ea0860164a9b6016ac2690170eaa801772278017d69e00183c0e9018a279801909df501972406019db9d301a45f6301ab14be01b1d9e701b8aee001bf93b901c6887701cd8d1401d4a1a501dbc62801e2faa301ea3f2101f193a001f8f82d02006cc90207f179020f864a02172b34021ee0470226a589022e7af702366099023e567802465c99024e72ff025699a9025ed0a2026717ee026f6f930277d79502804ff70288d8c0029171f2029a1b9302a2d5a702aba03302b47b3c02bd66c502c662ce02cf6f5e02d88c7d02e1ba2e02eaf87702f4475102fda6c9030716e5031097a6031a29080323cb1c032d7de10337415303411584034afa680354f00f035ef67703690da40373359b037d6e5d0387b7f003921256039c7d9103a6f9ac03b1869a03bc247203c6d32703d192c403dc635203e744c403f2372903fd3a8604084ed50413741b041eaa620429f1ac043549f20440b33c044c2d900457b8f204635562046f02e4047ac17204869118049271d8049e63b504aa66b004b67acc04c2a00c04ced67304db1e0204e776bc04f3e0a405005bbc050ce806051985860526343e0532f430053fc55f054ca7cd05599b7e0566a0730573b6af0580de35058e16ff059b611605a8bc7e05b6293905c3a74b05d136b505ded76d05ec898105fa4cf5060821cb061607ff
  | true, 8 => readRow 0x35f9c70037d48f0039ba74003bab91003da7f9003fafcd0041c3240043e21200460cb30048431c004a8564004cd3a5004f2df3005194630054070b005686010059115a005ba928005e4d800060fe760063bc1e0066868b00695dcc006c41f8006f33200072315200753ca300785523007b7ae3007eadf30081ee6400853c46008897a6008c0095008f77260092fb5e00968d57009a2d18009ddab000a1962f00a55fa200a9371600ad1c9800b1103500b511fb00b921f600bd403200c16cb700c5a79900c9f0de00ce489400d2aec500d7238000dba6c700e038ae00e4d93f00e9888000ee467c00f3133f00f7eed200fcd9410101d2950106dad7010bf20d0111184401164d88011b91e00120e54e012647e5012bb9a801313aa00136cad8013c6a56014219200147d746014da4c7015381ad01596e04015f69d20165751d016b8fe90171ba430177f430017e3db8018496e1018affb4019178360198006f019e985f01a5401401abf79301b2bee601b9960d01c07d0c01c773f401ce7ac301d5917e01dcb83401e3eedc01eb358d01f28c3b01f9f2fe020169ca0208f0b1021087b502182ed6021fe6230227ad9d022f854102376d1f023f653b02476d99024f86370257af1f025fe858026831e402708bca0278f60d028170b20289fbbd02929732029b431802a3ff7102accc4302b5a99102be976202c795b602d0a48f02d9c3f702e2f3f202ec348602f585af02fee772030859db0311dced031b709d03251500032eca1603388fd80342665b034c4d920356458c03604e49036a67c903749217037ecd2d03891917039375d5039de36703a861db03b2f12203bd915303c8426403d3045b03ddd74503e8bb1303f3afd403feb58f0409cc3d0414f3e204202c87042b76300436d0d904423c83044db938045946fb0464e5ce047095b3047c56a7048828b104940bd604a0001704ac057804b81bfa04c443a104d07c6f04dcc66604e9218804f58dd905020b5b050e9a10051b39fb0527eb1e0534ad7c05418118054e65f3055b5c120568637505757c210582a610058fe149059d2dd105aa8baa05b7fad705c57b5b05d30d3105e0b05b05ee64e405fc2acd060a02190617eab9
  | true, 9 => readRow 0x3634cd003811040039f85b003beaed003de8d1003ff223004206fa0044276d0046539600488b8b004acf61004d1f34004f7b170051e31f005457620056d7f6005964f0005bfe62005ea46100615702006416580066e2710069bb67006ca146006f9427007294130075a1200078bb5f007be2e1007f17b5008259ed0085a997008906c1008c7180008fe9dc00936feb009703b4009aa54c009e54c000a2121800a5dd6700a9b6b900ad9e1c00b1939d00b5974900b9a92700bdc94900c1f7bc00c6348800ca7fbb00ced96100d3418400d7b82e00dc3d6f00e0d14d00e573d200ea250c00eee50400f3b3c500f8915800fd7dc70102791b0107835f010c9c9e0111c4df0116fc26011c4285012198050126fca3012c70760131f37b013785c5013d27520142d83401489869014e67ff01544700015a357101603354016640b7016c5da001728a180178c624017f11cb01856d15018bd808019252ac0198dd08019f772301a620ff01acdaa401b3a41c01ba7d6f01c1669b01c85fab01cf68aa01d6819101ddaa7301e4e34e01ec2c2c01f3851001faee03020267040209f02302118958021932b20220ec380228b5e502308fc5023879df0240743702487ecd025099a80258c4ce0261004602694c120271a839027a14bd028291a4028b1ef20293bcab029c6ad402a5297202adf88902b6d81f02bfc83602c8c8d502d1d9f702dafba802e42ded02ed70cb02f6c4430300285203099d0703132268031cb86703265f19033016820339de940343b768034da0f203579b3f0361a64f036bc2240375eec703802c33038a7a740394d988039f497203a9ca3e03b45bde03befe6903c9b1d403d4762703df4b6b03ea319603f528b4040030cb040b49d9041673db0421aedf042cfae7043857f20443c5fc044f4513045ad5370466766c047228b4047dec0f0489c07d0495a60504a19cac04ada47204b9bd5a04c5e76804d2229d04de6efb04eacc8704f73b400503bb2c05104c4b051ceea00529a22f053666f905433d010550244a055d1cd6056a26a8057741bd05846e190591abc2059efabb05ac5b0505b9cca405c74f9805d4e3db05e2897905f0407605fe08d4060be28b0619cda1
  | _, _ => fun _ => 0
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end

/- Source module: V14RayCache -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false
def buckets (k : ℕ) :=
  (if k < 25 then (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 0x1f1ffe271f2fc8e31f3f9b8e1f4f762b1f5f58bd1f6f434a1f7f35d51f8f30621f9f32f41faf3d911fbf503c1fcf6af81fdf8dcb1fefb8b71fffebc1201026ee20206a402030b5bd20410968205165452061c958207235a62082aa322093270120a3ac1620b4397620c4cf2520d56d2720e6138020f6c23521077949211838c0212900a02139d0eb214aa9a6215b8ad6216c747e217d66a3218e6149219f647421b0702821c1846a21d2a13e21e3c6a821f4f4ad22062b5022176a962228b283223a031c224b5c64225cbe61226e2916227f9c88229118bb22a29db322b42b7622c5c20622d7616922e909a322fabab9230c74ae231e3787233003482341d7f72353b59723659c2d23778bbd2389844c239b85de23ad907723bfa41d23d1c0d323e3e69f23f6158424084d87241a8ead242cd8fb243f2c732451891d2463eefb24765e122488d667249b580024ade2df24c0770a24d3148524e5bb5524f86b7f250b2508251de7f32530b44525438a0425566934256951da257c43f9258f3f9825a244bb25b5536525c86b9d25db8d67 else
 (if k < 2 then 0x1987682d199462c319a163e119ae6b8b19bb79c319c88e8d19d5a9ec19e2cbe319eff47619fd23a71a0a597b1a1795f51a24d9171a3222e51a3f73631a4cca941a5a287a1a678d1a1a74f8771a826a941a8fe3751a9d631c1aaae98e1ab876cd1ac60add1ad3a5c21ae1477e1aeef0161afc9f8c1b0a55e41b1813221b25d7491b33a25c1b41745e1b4f4d541b5d2d411b6b14281b79020c1b86f6f21b94f2dc1ba2f5ce1bb0ffcc1bbf10d91bcd28f81bdb482e1be96e7d1bf79be91c05d0761c140c281c224f011c3099061c3eea391c4d429f1c5ba23b1c6a09111c7877241c86ec781c9569101ca3ecf01cb2781c1cc10a981ccfa4661cde458c1cecee0b1cfb9de81d0a55271d1913cb1d27d9d81d36a7521d457c3c1d54589a1d633c701d7227c11d811a911d9014e41d9f16be1dae20221dbd31141dcc49981ddb69b21dea91651df9c0b61e08f7a71e18363d1e277c7b1e36ca661e4620011e557d501e64e2571e744f1a1e83c39c1e933fe11ea2c3ee1eb24fc51ec1e36c1ed17ee51ee122351ef0cd601f0080691f103b55 else
 0x14ee3ee214f8e8801503977f150e4be1151905a91523c4d9152e89741539537e154422f8154ef7e51559d2481564b224156f977c157a8251158572a815906883159b63e315a664ce15b16b4415bc774915c788df15d2a00a15ddbccb15e8df2715f4071f15ff34b7160a67f11615a0d01620df57162c238916376d681642bcf8164e123b16596d341664cde516703453167ba07f1687126d16928a1f169e079816a98adb16b513eb16c0a2cc16cc377f16d7d20716e3726816ef18a516fac4c0170676bd17122e9e171dec661729b018173579b717414946174d1ec91758fa411764dbb21770c320177cb08c1788a3fa17949d6d17a09ce817aca26d17b8ae0117c4bfa617d0d75e17dcf52e17e9191717f5431e18017345180da98f1819e5ff182628981832715e183ec053184b157b185770d81863d26e18703a40187ca85118891ca41895973c18a2181c18ae9f4718bb2cc118c7c08d18d45aad18e0fb2518eda1f918fa4f2b190702be1913bcb619207d16192d43e0193a11191946e4c31953bee219609f79196d868b197a741b)) else
 (if k < 4 then 0x11275bc111301d531138e3511141adbe114a7c9d11534fee115c27b5116503f4116de4ad1176c9e2117fb3951188a1ca11919481119a8bbd11a3878111ac87cf11b58ca811be961011c7a40911d0b69411d9cdb511e2e96c11ec09be11f52eac11fe5838120786641210b9341219f0a912232cc5122c6d8b1235b2fe123efd1f12484bf112519f76125af7b1126454a4126db65112771cbb128087e41289f7ce12936c7d129ce5f112a6642e12afe73612b96f0b12c2fbb012cc8d2712d6237212dfbe9512e95e9112f3036912fcad1f13065bb513100f2f1319c78f132384d6132d470813370e261340da34134aab3413548128135e5c1313683bf7137220d7137c0ab51385f994138fed761399e65e13a3e44e13ade74913b7ef5113c1fc6813cc0e9313d625d113e0422813ea639813f48a2413feb5d01408e69d14131c8f141d57a7142797e81431dd55143c27f1144677bd1450ccbd145b26f414658663146feb0d147a54f61484c41f148f388c1499b23e14a4313914aeb57f14b93f1314c3cdf714ce622f14d8fbbc14e39aa1 else
 (if k < 5 then 0xe0d81570e14b1600e1be50e0e231c610e2a575b0e3195fe0e38d84c0e401e470e4767f10e4eb54b0e5606580e5d5b190e64b3900e6c0fbe0e736fa70e7ad34b0e823aad0e89a5ce0e9114b00e9887560e9ffdc10ea777f20eaef5ed0eb677b20ebdfd430ec586a30ecd13d40ed4a4d70edc39ae0ee3d25c0eeb6ee10ef30f400efab37c0f025b950f0a078e0f11b7690f196b270f2122cc0f28de570f309dcd0f38612d0f40287c0f47f3b90f4fc2e80f57960b0f5f6d230f6748320f6f273a0f770a3e0f7ef13f0f86dc3f0f8ecb410f96be460f9eb5500fa6b0620faeaf7d0fb6b2a30fbeb9d70fc6c51a0fced46f0fd6e7d70fdeff550fe71aea0fef3a990ff75e630fff864b1007b253100fe27d101816cb10204f3f10288bdb1030cca11039119310415ab31049a8041051f988105a4f401062a92e106b0756107369b8107bd05810843b37108caa5710951dba109d956310a6115410ae918e10b7161510bf9ee910c82c0e10d0bd8510d9535110e1ed7410ea8bef10f32ec610fbd5fa1104818d110d31821115e5db111e9e9a else
 0xb81fbb30b87e1850b8dca560b93b6260b99a4f70b9f96cb0ba58ba30bab83800bb17e640bb77c510bbd7d490bc3814c0bc9885c0bcf927a0bd59fa90bdbafea0be1c33e0be7d9a70bedf3270bf40fbe0bfa2f6f0c00523b0c0678240c0ca12b0c12cd520c18fc9a0c1f2f050c2564940c2b9d4a0c31d9270c38182d0c3e5a5e0c449fbc0c4ae8470c5134020c5782ef0c5dd50e0c642a610c6a82eb0c70deac0c773da60c7d9fdc0c84054d0c8a6dfd0c90d9ed0c97491d0c9dbb910ca4314a0caaaa480cb1268f0cb7a61f0cbe28fa0cc4af220ccb38990cd1c5600cd855780cdee8e40ce57fa60cec19be0cf2b72e0cf957f90cfffc200d06a3a40d0d4e870d13fccc0d1aae720d21637e0d281bef0d2ed7c80d35970a0d3c59b80d431fd20d49e95b0d50b6540d5786c00d5e5a9f0d6531f30d6c0cbf0d72eb030d79ccc30d80b1fe0d879ab80d8e86f20d9576ae0d9c69ed0da360b10daa5afc0db158d00db85a2e0dbf5f190dc667910dcd739a0dd483340ddb96610de2ad240de9c77e0df0e5700df806fe0dff2c270e0654ef))) else
 (if k < 9 then (if k < 7 then 0x96b7d51097053af09752c83097a07cd097ee5900983c5cc0988a882098d8db50992756409975f92099c4c3f09a13b6d09a62d1d09ab215009b0180809b5114609ba0d0b09bf0b5909c40c3009c90f9209ce158009d31dfc09d8290609dd36a109e246cd09e7598c09ec6edf09f186c709f6a14509fbbe5c0a00de0b0a0600550a0b253b0a104cbe0a1576df0a1aa3a00a1fd3020a2505070a2a39af0a2f70fc0a34aaef0a39e78b0a3f26cf0a4468bd0a49ad580a4ef49f0a543e940a598b3a0a5eda900a642c990a6981560a6ed8c70a7432f00a798fd00a7eef690a8451bd0a89b6cd0a8f1e9a0a9489270a99f6730a9f66800aa4d9510aaa4ee60aafc7400ab542610abac04b0ac040ff0ac5c47e0acb4aca0ad0d3e30ad65fcc0adbee860ae180130ae714730aecaba80af245b30af7e2970afd82540b0324ec0b08ca600b0e72b20b141de30b19cbf50b1f7ce80b2530bf0b2ae77b0b30a11e0b365da80b3c1d1b0b41df7a0b47a4c40b4d6cfd0b5338240b59063c0b5ed7460b64ab440b6a82370b705c200b7639020b7c18dd else
 (if k < 8 then 0x7b52e2907b9257807bd1ecc07c11a2607c5178807c916f207cd186507d11be307d5216c07d9290107dd32a407e13e5607e54c1607e95be807ed6dcb07f181c107f597ca07f9afe807fdca1c0801e666080604c9080a2545080e47da08126c8b08169357081abc41081ee74908231471082743b8082b7522082fa8ad0833de5d08381631083c502b08408c4b0844ca9408490b05084d4da1085192680855d95b085a227c085e6dcb0862bb4908670af8086b5cd9086fb0ed0874073508785fb2087cba6608811750088576730889d7d0088e3b670892a13a0897094a089b7398089fe02508a44ef308a8c00208ad335408b1a8e908b620c308ba9ae308bf174b08c395fa08c816f308cc9a3708d11fc708d5a7a308da31ce08debe4708e34d1108e7de2d08ec719c08f1075e08f59f7508fa39e308fed6a8090375c60908173d090cbb0f0911613e091609ca091ab4b4091f61fe092411a90928c3b7092d782709322efc0936e837093ba3d8094061e2094522550949e533094eaa7c0953723309583c58095d08ec0961d7f00966a967 else
 0x64de4560651246d0654662d0657a997065aeeab065e356a06617dd50664c7ee066813b4066b6129066eb04d06720122067553a80678a7e0067bfdcb067f556a0682aebd068609c606896686068cc4fc0690252b069387130696eab4069a5010069db72806a11ffc06a48a8e06a7f6de06ab64ed06aed4bc06b2464b06b5b99d06b92eb106bca58906c01e2506c3988606c714ae06ca929d06ce125306d193d306d5171c06d89c3106dc231006dfabbc06e3363606e6c27e06ea509506ede07d06f1723506f505c006f89b1d06fc324e06ffcb540703662f070702e2070aa16b070e41cd0711e4090715881f07192e10071cd5dd07207f8807242b100727d878072b87bf072f38e80732ebf20736a0df073a57b0073e10650741cb0107458782074945ec074d063e0750c87907548c9f075852b0075c1aae075fe4990763b07307677e3b076b4df4076f1f9f0772f33b0776c8cb077aa04f077e79c8078255380786329e078a11fd078df3550791d6a70795bbf50799a33e079d8c8507a177c907a5650d07a9545107ad459707b138de)) else
 (if k < 10 then 0x5277f3c052a28e5052cd3eb052f804e05322e0f0534dd2f05378dae053a3f8e053cf2ce053fa77005425d74054514db0547cda6054a87d5054d4369055000630552bec305557e8b05583fba055b0252055dc65305608bbe0563529405661ad60568e483056baf9e056e7c2605714a1c057419810576ea570579bc9c057c9053057f657c05823c18058514270587edaa058ac8a2058da510059082f40593624f059643220599256e059c0933059eee7205a1d52c05a4bd6105a7a71305aa924205ad7eef05b06d1a05b35cc505b64def05b9409b05bc34c805bf2a7805c221ab05c51a6105c8149d05cb105e05ce0da505d10c7305d40cc905d70ea705da120f05dd170005e01d7d05e3258505e62f1a05e93a3c05ec46ec05ef552a05f264f905f5765705f8894705fb9dc905feb3dd0601cb850604e4c10607ff93060b1bfa060e39f80611598e06147abb06179d83061ac1e4061de7df06210f77062438aa0627637b062a8fea062dbdf80630eda506341ef3063751e2063a8673063dbca80640f48006442dfc0647691e064aa5e6 else
 (if k < 11 then 0x4365f4304388d77043abcc8043ced38043f1ec704415176044385460445ba360447f048044a277c044c5fd3044e994d0450d3eb04530fad04554c9404578aa10459c9d4045c0a2e045e4baf04608e570462d2290465172304675d470469a495046bed0f046e36b3047081840472cd8104751aab047769040479b88a047c0940047e5b250480ae3a04830281048557f80487aea2048a067e048c5f8e048eb9d104911549049371f60495cfd904982ef2049a8f42049cf0c9049f538804a1b78004a41cb204a6831e04a8eac404ab53a504adbdc204b0291c04b295b304b5038804b7729b04b9e2ed04bc547e04bec75004c13b6304c3b0b704c6274e04c89f2704cb184404cd92a404d00e4a04d28b3504d5096604d788dd04da099c04dc8ba304df0ef304e1938b04e4196e04e6a09b04e9291304ebb2d804ee3de904f0ca4604f357f204f5e6ed04f8773604fb08cf04fd9bb905002ff40502c58105055c600507f493050a8e19050d28f4050fc524051262a9051501860517a1b9051a4345051ce629051f8a6605222ffd0524d6ef else
 0x370f53c0372be26037487fc037652bc03781e680379eb00037bb884037d86f6037f5655038126a20382f7dd0384ca0803869d210388712b038a4625038c1c0f038df2eb038fcab90391a37903937d2b039557d10397336b03990ff8039aed7b039ccbf2039eab5f03a08bc203a26d1c03a44f6d03a632b503a816f503a9fc2e03abe26003adc98c03afb1b203b19ad203b384ed03b5700403b75c1703b9492603bb373203bd263c03bf164403c1074b03c2f95003c4ec5503c6e05a03c8d56003cacb6703ccc26f03ceba7a03d0b38703d2ad9703d4a8ab03d6a4c303d8a1df03daa00103dc9f2903de9f5703e0a08b03e2a2c703e4a60a03e6aa5603e8afab03eab60903ecbd7103eec5e303f0cf6103f2d9ea03f4e57e03f6f22003f8ffce03fb0e8a03fd1e5403ff2f2d040141150403540d0405681504077d2e04099358040baa94040dc2e3040fdc440411f6b90414124304162ee004184c93041a6b5c041c8b3b041eac310420ce3e0422f163042515a104273af804296168042b88f3042db198042fdb58043206350434322e)))) else
 (if k < 18 then (if k < 15 then (if k < 13 then 0x2cf655c02d0db3802d251d402d3c93102d5415002d6ba2f02d833d102d9ae3502db295c02dca54602de21f302df9f6402e11d9a02e29c9402e41c5302e59cd702e71e2202e8a03202ea230902eba6a802ed2b0d02eeb03b02f0363002f1bcee02f3447602f4ccc602f655e102f7dfc502f96a7402faf5ef02fc823402fe0f4602ff9d2303012bcd0302bb4503044b890305dc9c03076e7d0309012c030a94ab030c28f9030dbe17030f54050310eac40312825403141ab60315b3e903174def0318e8c8031a8474031c20f4031dbe48031f5c700320fb6d03229b4003243be80325dd6703277fbc032922e8032ac6eb032c6bc7032e117b032fb80703315f6d033307ad0334b0c603365aba033805890339b133033b5db9033d0b1b033eb95a034068760342186f0343c94703457afd03472d920348e106034a955a034c4a8e034e00a2034fb79803516f6f035328290354e1c403569c43035857a5035a13ea035bd114035d8f23035f4e1703610df00362ceaf03649055036652e2036816570369dab3036b9ff7036d6625036f2d3b else
 (if k < 14 then 0x24b3a7a024c6c41024d9ea5024ed1a7025005480251398702526e650253a3e30254da00025610bd0257481a025880180259b8b6025af1f6025c2bd7025d665a025ea17f025fdd47026119b1026256be0263946f0264d2c4026611bd0267515a0268919c0269d283026b140f026c5641026d9919026edc97027020bd027165890272aafd0273f118027537db02767f470277c75c02791019027a5980027ba391027cee4c027e39b1027f85c10280d27c02821fe202836df50284bcb302860c1e02875c350288acfa0289fe6c028b508c028ca35a028df6d7028f4b0302909fde0291f56802934ba30294a28d0295fa28029752750298ab72029a0521029b5f83029cba96029e165d029f72d602a0d00302a22de402a38c7902a4ebc302a64bc102a7ac7502a90dde02aa6ffd02abd2d302ad365f02ae9aa202afff9d02b1655002b2cbba02b432de02b59aba02b7034f02b86c9e02b9d6a702bb416b02bcace902be192202bf861702c0f3c702c2623402c3d15e02c5414402c6b1e802c8234902c9956902cb084702cc7be402cdf040 else
 0x1df26ab01e020a801e11b2701e2162701e311a901e40dad01e50a3301e6073c01e704c701e802d501e9016701ea007c01eb001401ec003101ed00d201ee01f801ef03a201f005d201f1088701f20bc101f30f8201f413c801f5189501f61de901f723c401f82a2601f9310f01fa388001fb407a01fc48fb01fd520501fe5b9801ff65b50200705a02017b8a02028743020393860204a0540205adad0206bb910207ca000208d8fb0209e881020af894020c0934020d1a60020e2c19020f3e5f02105133021164950212788502138d040214a2110215b7ad0216cdd80217e4930218fbde021a13b9021b2c25021c4521021d5eae021e78cd021f937d0220aebf0221ca930222e6fa022403f30225218002263f9f02275e5302287d9a02299d76022abde6022bdeeb022d0085022e22b4022f457a023068d502318cc60232b14e0233d66d0234fc240236227202374957023870d5023998eb023ac19a023beae2023d14c3023e3f3e023f6a53024096020241c24b0242ef3002441cb002454acb024679820247a8d50248d8c4024a0951)) else
 (if k < 16 then 0x186ceff01879b4c0188680301893523018a02ae018ad0a3018b9f03018c6dce018d3d03018e0ca4018edcb1018fad2901907e0d01914f5d0192211a0192f3430193c5d9019498dc01956c4c01964029019714740197e92d0198be54019993ea019a69ee019b4060019c1742019cee93019dc653019e9e83019f772301a0503301a129b301a203a401a2de0501a3b8d701a4941b01a56fd001a64bf701a7289001a8059a01a8e31801a9c10701aa9f6a01ab7e3f01ac5d8801ad3d4501ae1d7501aefe1901afdf3101b0c0be01b1a2bf01b2853501b3682001b44b8101b52f5701b613a301b6f86601b7dd9e01b8c34d01b9a97301ba901001bb772401bc5eaf01bd46b301be2f2e01bf182101c0018d01c0eb7201c1d5cf01c2c0a601c3abf601c497c001c5840301c670c101c75df901c84bac01c939da01ca288301cb17a701cc074701ccf76201cde7fa01ced90e01cfca9f01d0bcad01d1af3701d2a24001d395c501d489c901d57e4a01d6734a01d768c901d85ec701d9554301da4c3f01db43bb01dc3bb601dd343201de2d2e else
 (if k < 17 then 0x13ea069013f474d013fee880140961a01413e030141e64301428eda014337c90143e11001448aae014534a40145def201468999014734980147dff001488ba0014937aa0149e40d014a90c9014b3ddf014beb4f014c9918014d473c014df5ba014ea492014f53c6015003540150b33d01516381015214200152c51c01537673015428250154da3501558ca001563f680156f28c0157a60e015859ec01590e280159c2c1015a77b7015b2d0c015be2be015c98cf015d4f3e015e060c015ebd38015f74c301602cae0160e4f801619da1016256aa016310130163c9dc0164840501653e8e0165f9790166b4c40167707001682c7e0168e8ed0169a5bd016a62f0016b2084016bde7b016c9cd4016d5b8f016e1aae016eda2f016f9a1401705a5c01711b080171dc1701729d8b01735f630174219f0174e4400175a74501766ab001772e800177f2b50178b75001797c51017a41b7017b0784017bcdb8017c9452017d5b53017e22bb017eea8a017fb2c001807b5f0181446501820dd30182d7aa0183a1e901846c91018537a20186031c else
 0x103ac340104347c0104bd0a010545e00105cefc010658600106e20c01076bfe0107f639010880bb01090b8601099698010a21f3010aad96010b3982010bc5b7010c5234010cdefa010d6c0a010df963010e8705010f14f1010fa327011031a60110c07001114f830111dee101126e8a0112fe7d01138ebb01141f440114b018011541370115d2a2011664580116f65a011788a701181b410118ae27011941590119d4d8011a68a3011afcbb011b911f011c25d1011cbad1011d501d011de5b7011e7b9f011f11d5011fa85801203f2a0120d64a01216db90122057601229d82012335dd0123ce8701246780012500c901259a61012634490126ce8101276909012803e201289f0a01293a830129d64d012a7268012b0ed4012bab91012c489f012ce5ff012d83b1012e21b4012ec00a012f5eb1012ffdab01309cf801313c970131dc8901327cce01331d660133be5201345f91013501230135a30a013645450136e7d301378ab601382dee0138d17a0139755c013a1992013abe1d013b62fe013c0834013cadc0013d53a2013df9da))) else
 (if k < 21 then (if k < 19 then 0xd38ac500d3fa0100d4697800d4d92900d5491400d5b93900d6299900d69a3300d70b0800d77c1700d7ed6200d85ee700d8d0a800d942a400d9b4db00da274d00da99fc00db0ce600db800b00dbf36d00dc670b00dcdae500dd4efb00ddc34e00de37dd00deaca900df21b200df96f800e00c7a00e0823a00e0f83700e16e7200e1e4ea00e25ba000e2d29400e349c500e3c13500e438e200e4b0cf00e528f900e5a16200e61a0a00e692f000e70c1500e7857a00e7ff1d00e8790000e8f32200e96d8400e9e82600ea630700eade2800eb598a00ebd52b00ec510d00eccd2f00ed499200edc63600ee431a00eec04000ef3da600efbb4e00f0393700f0b76200f135ce00f1b47c00f2336c00f2b29e00f3321200f3b1c900f431c200f4b1fd00f5327b00f5b33c00f6344000f6b58700f7371100f7b8df00f83af000f8bd4400f93fdd00f9c2b900fa45da00fac93f00fb4ce700fbd0d500fc550700fcd97e00fd5e3900fde33a00fe688000feee0b00ff73db00fff9f20100804d010106ef01018dd70102150401029c7801032433 else
 (if k < 20 then 0xac437b00ac9e3e00acf93000ad545100adafa200ae0b2300ae66d300aec2b300af1ec300af7b0300afd77400b0341400b090e500b0ede700b14b1800b1a87b00b2060e00b263d200b2c1c700b31fed00b37e4400b3dccc00b43b8600b49a7100b4f98d00b558db00b5b85b00b6180d00b677f000b6d80600b7384e00b798c700b7f97400b85a5200b8bb6300b91ca700b97e1e00b9dfc700ba41a300baa3b300bb05f500bb686b00bbcb1400bc2df000bc910000bcf44400bd57bb00bdbb6700be1f4600be835900bee7a100bf4c1d00bfb0cd00c015b100c07acb00c0e01900c1459b00c1ab5300c2114000c2776200c2ddb900c3444500c3ab0700c411ff00c4792c00c4e08f00c5482700c5aff600c617fb00c6803600c6e8a700c7514f00c7ba2e00c8234300c88c8f00c8f61100c95fcb00c9c9bc00ca33e400ca9e4300cb08da00cb73a800cbdeae00cc49eb00ccb56100cd210e00cd8cf400cdf91200ce656800ced1f600cf3ebe00cfabbd00d018f600d0866700d0f41200d161f600d1d01200d23e6900d2acf800d31bc2 else
 0x8c38de008c82e4008ccd10008d1763008d61dd008dac7e008df746008e4235008e8d4c008ed889008f23ee008f6f7b008fbb2e0090070a0090530d00909f380090eb8a00913805009184a70091d17200921e6400926b7f0092b8c30093062e009353c20093a17f0093ef6400943d7200948ba90094da0800952891009577430095c61d009615210096644f0096b3a500970325009752cf0097a2a20097f29f009842c6009893160098e39100993436009985040099d5fd009a2721009a786e009ac9e7009b1b89009b6d57009bbf4f009c1172009c63c0009cb638009d08dc009d5bab009daea6009e01cb009e551d009ea899009efc41009f5015009fa415009ff84100a04c9800a0a11c00a0f5cb00a14aa700a19fb000a1f4e400a24a4500a29fd300a2f58e00a34b7500a3a18900a3f7ca00a44e3800a4a4d300a4fb9b00a5529100a5a9b400a6010400a6588300a6b02e00a7080800a7600f00a7b84500a810a800a8693a00a8c1fa00a91ae800a9740400a9cd4f00aa26c900aa807100aada4900ab344f00ab8e8400abe8e8)) else
 (if k < 23 then (if k < 22 then 0x7218460072549f007291170072cdaf00730a670073473f007384360073c14e0073fe8500743bdd007479550074b6ed0074f4a50075327d007570760075ae900075ecc900762b240076699f0076a83b0076e6f8007725d5007764d30077a3f30077e33300782295007862180078a1bc0078e18100792168007961700079a19a0079e1e5007a2253007a62e1007aa392007ae464007b2559007b666f007ba7a8007be902007c2a7f007c6c1e007cade0007cefc4007d31ca007d73f3007db63f007df8ad007e3b3e007e7df2007ec0c9007f03c2007f46df007f8a1f007fcd8200801109008054b3008098800080dc7100812085008164bd0081a9180081ed980082323b008277020082bbed008300fc0083463000838b870083d103008416a300845c680084a2510084e85e00852e91008574e80085bb6400860204008648ca00868fb50086d6c400871df9008765540087acd30087f47800883c43008884320088cc480089148300895ce40089a56b0089ee18008a36eb008a7fe4008ac903008b1248008b5bb4008ba546008beeff else
 0x5ccc73005cfda0005d2ee8005d6049005d91c4005dc359005df509005e26d2005e58b5005e8ab3005ebccb005eeefd005f214a005f53b1005f8632005fb8ce005feb8400601e5500605141006084470060b7690060eaa500611dfc0061516e006184fa0061b8a20061ec65006220440062543d006288520062bc820062f0cd00632534006359b600638e540063c30e0063f7e300642cd4006461e0006497090064cc4d006501ad0065372a00656cc20065a2760065d84700660e340066443d00667a620066b0a40066e70300671d7e0067541500678ac90067c19a0067f88700682f92006866b900689dfd0068d55e00690cdc0069447700697c2f0069b4050069ebf8006a2408006a5c36006a9481006acce9006b056f006b3e13006b76d5006bafb4006be8b1006c21cc006c5b04006c945b006ccdd0006d0763006d4114006d7ae4006db4d1006deede006e2908006e6351006e9db9006ed83f006f12e4006f4da7006f8889006fc38b006ffeab007039ea007075480070b0c50070ec620071281e007163f900719ff30071dc0d) else
 (if k < 24 then 0x4b727f004b9a8f004bc2b3004beaed004c133c004c3ba0004c6419004c8ca7004cb54b004cde05004d06d3004d2fb7004d58b1004d81c0004daae5004dd41f004dfd6f004e26d5004e5051004e79e2004ea389004ecd46004ef71a004f2103004f4b02004f7517004f9f42004fc984004ff3db00501e49005048ce0050736800509e190050c8e10050f3bf00511eb3005149be005174e00051a0180051cb680051f6cd0052224a00524dde005279880052a5490052d1220052fd1100532918005355350053816a0053adb60053da1a005406940054332600545fd000548c910054b9690054e659005513610055408000556db700559b060055c86c0055f5eb005623810056512f00567ef50056acd40056daca005708d9005736ff0057653e005793950057c2050057f08d00581f2d00584de600587cb80058aba20058daa5005909c0005938f400596841005997a70059c7250059f6bd005a266e005a5637005a861a005ab616005ae62b005b1659005b46a1005b7702005ba77c005bd810005c08bd005c3984005c6a65005c9b5f else
 0x3d50d1003d7170003d9220003db2e1003dd3b3003df497003e158c003e3692003e57aa003e78d3003e9a0e003ebb5a003edcb8003efe27003f1fa8003f413a003f62df003f8495003fa65c003fc836003fea2100400c1f00402e2e0040504f00407282004094c70040b71e0040d9880040fc0300411e9000414130004163e2004186a60041a97d0041cc660041ef610042126f0042358f004258c200427c0700429f5f0042c2c90042e646004309d600432d790043512e004374f6004398d10043bcbf0043e0bf004404d3004428fa00444d3300447180004495e00044ba530044ded9004503730045281f00454cdf004571b3004596990045bb940045e0a1004605c200462af70046503f0046759b00469b0b0046c08e0046e62500470bd00047318f0047576100477d470047a3420047c9500047ef72004815a900483bf300486252004888c50048af4c0048d5e80048fc970049235b00494a3400497121004998220049bf380049e662004a0da1004a34f5004a5c5e004a83db004aab6d004ad313004afacf004b229f004b4a85))))) else
 (if k < 37 then (if k < 31 then (if k < 28 then (if k < 26 then 0x31cfa40031ea31003204cc00321f7500323a2c003254f100326fc400328aa60032a5960032c0930032dba00032f6ba003311e300332d1a0033485f003363b300337f1500339a860033b6050033d1930033ed2f003408da003424940034405c00345c33003478180034940c0034b00f0034cc210034e84100350471003520af00353cfc00355958003575c30035923d0035aec70035cb5f0035e806003604bc0036218200363e5700365b3a0036782e003695300036b2420036cf630036ec93003709d30037272200374481003761ef00377f6d00379cfa0037ba970037d8440037f600003813cc003831a800384f9300386d8e00388b990038a9b40038c7de0038e61900390463003922be0039412800395fa300397e2e00399cc80039bb730039da2e0039f8f9003a17d5003a36c1003a55bd003a74c9003a93e6003ab313003ad251003af19f003b10fd003b306c003b4fec003b6f7c003b8f1d003baecf003bce91003bee64003c0e48003c2e3d003c4e42003c6e59003c8e80003caeb8003ccf02003cef5c003d0fc7003d3044 else
 (if k < 27 then 0x2872ec0028888600289e2b0028b3dc0028c9990028df610028f53400290b13002920fe002936f400294cf5002963030029791c00298f410029a5710029bbad0029d1f50029e8490029fea9002a1514002a2b8b002a420e002a589e002a6f39002a85df002a9c92002ab351002aca1c002ae0f3002af7d6002b0ec6002b25c1002b3cc8002b53dc002b6afc002b8228002b9960002bb0a5002bc7f6002bdf53002bf6bd002c0e33002c25b5002c3d44002c54df002c6c87002c843b002c9bfc002cb3c9002ccba3002ce38a002cfb7d002d137d002d2b89002d43a2002d5bc8002d73fb002d8c3a002da487002dbce0002dd546002dedb9002e0639002e1ec6002e375f002e5006002e68ba002e817b002e9a49002eb324002ecc0c002ee501002efe04002f1714002f3031002f495b002f6292002f7bd7002f9529002fae89002fc7f6002fe171002ffaf80030148e00302e31003047e10030619f00307b6b003095440030af2b0030c91f0030e3220030fd32003117500031317b00314bb5003165fc0031805100319ab40031b525 else
 0x20d5500020e6e10020f87c00210a2000211bce00212d8400213f450021510e002162e1002174be002186a4002198930021aa8c0021bc8f0021ce9b0021e0b10021f2d0002204f90022172b0022296700223bad00224dfc00226056002272b8002285250022979b0022aa1c0022bca60022cf390022e1d70022f47e00230730002319eb00232cb000233f7f002352590023653c0023782900238b2000239e210023b12c0023c4420023d7610023ea8b0023fdbe002410fc002424440024379700244af300245e5a002471cb00248546002498cc0024ac5c0024bff70024d39b0024e74a0024fb0400250ec8002522970025367000254a5300255e410025723a0025863d00259a4b0025ae630025c2860025d6b40025eaec0025ff2f0026137d002627d500263c39002650a700266520002679a400268e320026a2cc0026b7700026cc200026e0da0026f59f00270a6f00271f4b002734310027492200275e1f002773260027883900279d570027b2800027c7b40027dcf40027f23e0028079400281cf500283262002847da00285d5d)) else
 (if k < 29 then 0x1aa40b001ab253001ac0a3001acefb001add5a001aebc0001afa2f001b08a5001b1722001b25a8001b3435001b42ca001b5166001b600a001b6eb6001b7d6a001b8c26001b9aea001ba9b5001bb888001bc763001bd646001be531001bf424001c031f001c1221001c212c001c303f001c3f59001c4e7c001c5da7001c6cd9001c7c14001c8b57001c9aa2001ca9f5001cb950001cc8b4001cd81f001ce793001cf70f001d0693001d1620001d25b5001d3551001d44f7001d54a4001d645a001d7418001d83df001d93ae001da385001db365001dc34d001dd33e001de337001df338001e0342001e1355001e2370001e3393001e43bf001e53f4001e6431001e7477001e84c6001e951d001ea57d001eb5e6001ec657001ed6d1001ee754001ef7df001f0874001f1911001f29b7001f3a65001f4b1d001f5bdd001f6ca7001f7d79001f8e54001f9f38001fb025001fc11b001fd21a001fe322001ff4330020054e002016710020279d002038d200204a1100205b5900206ca900207e0300208f670020a0d30020b2490020c3c8 else
 (if k < 30 then 0x159b8c0015a7270015b2c90015be700015ca1e0015d5d20015e18c0015ed4d0015f913001604e0001610b300161c8d0016286d001634530016403f00164c320016582b0016642b0016703100167c3d00168850001694690016a0880016acae0016b8db0016c50e0016d1470016dd870016e9ce0016f61b0017026e00170ec800171b2900172790001733fe0017407300174cee0017596f001765f80017728700177f1d00178bb90017985c0017a5060017b1b70017be6e0017cb2c0017d7f10017e4bd0017f18f0017fe6800180b480018182f0018251d0018321200183f0d00184c10001859190018662a001873410018805f00188d8400189ab10018a7e40018b51e0018c25f0018cfa80018dcf70018ea4d0018f7ab0019050f0019127b00191fee00192d6800193ae90019487200195601001963980019713600197edb00198c8800199a3b0019a7f60019b5b90019c3820019d1530019df2c0019ed0b0019faf2001a08e1001a16d6001a24d4001a32d8001a40e4001a4ef8001a5d13001a6b36001a7960001a8791001a95ca else
 0x1184b100118e1e001197910011a1080011aa850011b4070011bd8d0011c7190011d0aa0011da400011e3db0011ed7b0011f721001200cb00120a7b0012142f00121de9001227a90012316d00123b360012450500124ed9001258b20012629100126c750012765e0012804c00128a400012943900129e370012a83a0012b2430012bc510012c6650012d07e0012da9c0012e4c00012eee90012f9180013034c00130d85001317c40013220800132c52001336a1001340f600134b50001355b00013601500136a80001374f100137f67001389e20013946300139eea0013a9760013b4080013bea00013c93d0013d3e00013de880013e9370013f3eb0013fea4001409630014142900141ef3001429c40014349a00143f7600144a58001455400014602d00146b20001476190014811800148c1d001497280014a2380014ad4f0014b86b0014c38d0014ceb50014d9e40014e5180014f0520014fb92001506d80015122400151d76001528ce0015342c00153f9000154afa0015566a001561e100156d5d001578e00015846800158ff7))) else
 (if k < 34 then (if k < 32 then 0xe3280000e3a28000e41d3000e4983000e5137000e58ef000e60ab000e686c000e7030000e77f9000e7fc6000e8797000e8f6c000e9745000e9f22000ea704000eaeea000eb6d4000ebec2000ec6b5000eceac000ed6a7000edea6000ee6aa000eeeb2000ef6be000efece000f06e3000f0efc000f171a000f1f3c000f2762000f2f8c000f37bb000f3fee000f4826000f5062000f58a2000f60e7000f6930000f717d000f79cf000f8226000f8a81000f92e0000f9b44000fa3ac000fac19000fb48b000fbd00000fc57b000fcdfa000fd67d000fdf05000fe791000ff022000ff8b800100152001009f10010129500101b3d001023e900102c9a0010355000103e0b001046ca00104f8e0010585600106124001069f6001072cc00107ba80010848800108d6d0010965600109f440010a8380010b12f0010ba2c0010c32d0010cc340010d53f0010de4f0010e7630010f07d0010f99b001102bf00110be70011151400111e460011277d001130b8001139f90011433f00114c89001155d900115f2d00116887001171e500117b48 else
 (if k < 33 then 0xb804f000b8685000b8cbf000b92fc000b993d000b9f81000ba5c8000bac12000bb260000bb8b2000bbf06000bc55f000bcbba000bd219000bd87b000bdee1000be54a000bebb7000bf227000bf89a000bff11000c058c000c0c09000c128b000c190f000c1f98000c2624000c2cb3000c3346000c39dc000c4076000c4713000c4db4000c5459000c5b01000c61ac000c685b000c6f0e000c75c4000c7c7e000c833c000c89fd000c90c1000c978a000c9e56000ca525000cabf9000cb2cf000cb9aa000cc088000cc76a000cce50000cd539000cdc26000ce317000cea0b000cf103000cf7ff000cfefe000d0602000d0d09000d1413000d1b22000d2234000d294a000d3064000d3782000d3ea4000d45c9000d4cf2000d541f000d5b50000d6284000d69bd000d70f9000d783a000d7f7e000d86c6000d8e11000d9561000d9cb5000da40d000dab68000db2c8000dba2b000dc192000dc8fe000dd06d000dd7e0000ddf57000de6d3000dee52000df5d5000dfd5c000e04e7000e0c77000e140a000e1ba1000e233d000e2adc else
 0x9503a0009554500095a5200095f62000964740009698900096ea1000973bc000978da00097dfa0009831d0009884300098d6b00099296000997c400099cf50009a2290009a75f0009ac980009b1d40009b7130009bc540009c1990009c6e00009cc2a0009d1770009d6c70009dc190009e16f0009e6c70009ec220009f1800009f6e10009fc45000a01ac000a0715000a0c82000a11f1000a1763000a1cd9000a2251000a27cc000a2d4a000a32cb000a384f000a3dd5000a435f000a48ec000a4e7c000a540e000a59a4000a5f3d000a64d9000a6a77000a7019000a75be000a7b66000a8110000a86be000a8c6f000a9223000a97da000a9d94000aa351000aa911000aaed5000ab49b000aba64000ac031000ac601000acbd3000ad1a9000ad782000add5f000ae33e000ae920000aef06000af4ef000afada000b00ca000b06bc000b0cb1000b12aa000b18a6000b1ea5000b24a7000b2aac000b30b5000b36c1000b3cd0000b42e3000b48f8000b4f11000b552d000b5b4d000b6170000b6796000b6dbf000b73eb000b7a1b)) else
 (if k < 35 then 0x789eb00078e010007921a0007963500079a5200079e710007a2930007a6b70007aadd0007af050007b32f0007b75c0007bb8b0007bfbc0007c3f00007c8250007cc5d0007d0970007d4d40007d9130007dd540007e1970007e5dd0007ea250007ee6f0007f2bb0007f70a0007fb5b0007ffaf000804050008085d00080cb70008111400081573000819d500081e380008229f0008270700082b7200082fdf0008344f000838c100083d36000841ac0008462600084aa100084f1f000853a00008582300085ca800086130000865ba00086a4600086ed500087367000877fb00087c910008812a000885c500088a6300088f03000893a60008984b00089cf30008a19d0008a64a0008aaf90008afab0008b45f0008b9160008bdcf0008c28b0008c74a0008cc0b0008d0ce0008d5940008da5d0008df280008e3f60008e8c60008ed990008f26f0008f7470008fc21000900ff000905df00090ac100090fa60009148e0009197800091e66000923550009284800092d3d000932340009372f00093c2c0009412b0009462e00094b33 else
 (if k < 36 then 0x6198d00061cdd0006202f00062383000626d900062a3000062d8a000630e500063442000637a100063b0100063e64000641c80006452e0006489600064bff00064f6b000652d800065647000659b900065d2b000660a0000664170006678f00066b0a00066e8600067204000675840006790600067c8a0006800f000683970006872000068aac00068e39000691c800069559000698ec00069c810006a0180006a3b10006a74b0006aae80006ae870006b2270006b5ca0006b96e0006bd150006c0bd0006c4670006c8140006cbc20006cf720006d3250006d6d90006da8f0006de470006e2010006e5be0006e97c0006ed3c0006f0ff0006f4c30006f8890006fc520007001c000703e8000707b700070b8700070f5a0007132f0007170500071ade00071eb9000722960007267500072a5600072e390007321e00073605000739ef00073dda000741c8000745b8000749aa00074d9e000751940007558c0007598600075d8300076181000765820007698500076d8a000771920007759b000779a700077db4000781c4000785d6 else
 0x4eefd0004f1ac0004f45d0004f7100004f9c40004fc790004ff30000501e8000504a10005075d00050a1900050cd700050f97000512580005151a000517de00051aa400051d6b00052033000522fd000525c90005289600052b6400052e3500053106000533d9000536ae0005398400053c5c00053f350005420f000544ec000547c900054aa900054d8a0005506c00055350000556360005591d00055c0600055ef0000561dc000564c9000567b800056aa900056d9b0005708f000573840005767b0005797300057c6d00057f6900058266000585650005886600058b6800058e6c00059171000594780005978100059a8b00059d970005a0a50005a3b40005a6c50005a9d80005acec0005b0020005b3190005b6320005b94d0005bc6a0005bf880005c2a80005c5c90005c8ed0005cc120005cf380005d2610005d58b0005d8b60005dbe40005df130005e2440005e5770005e8ab0005ebe10005ef190005f2520005f58d0005f8ca0005fc090005ff4a0006028c000605d00006091600060c5d00060fa6000612f10006163e)))) else
 (if k < 43 then (if k < 40 then (if k < 38 then 0x3fd1a0003ff4700040175000403a4000405d40004080600040a3900040c6d00040ea2000410d8000413100004154800041782000419bd00041bfa00041e3700042076000422b6000424f70004273a0004297d00042bc200042e080004304f00043298000434e20004372d0004397900043bc600043e1500044065000442b6000445090004475c000449b100044c0800044e5f000450b8000453120004556d000457ca00045a2800045c8700045ee700046149000463ac000466100004687600046adc00046d4500046fae0004721900047485000476f20004796100047bd100047e42000480b5000483290004859e0004881500048a8c00048d0600048f80000491fc0004947a000496f80004997800049bf900049e7c0004a1000004a3850004a60c0004a8940004ab1e0004ada90004b0350004b2c20004b5510004b7e20004ba730004bd070004bf9b0004c2310004c4c80004c7610004c9fb0004cc960004cf330004d1d20004d4710004d7130004d9b50004dc590004defe0004e1a50004e44e0004e6f70004e9a20004ec4f else
 (if k < 39 then 0x3393600033af900033cbd00033e81000340470003420e000343d60003459e000347680003493200034afe00034cca00034e98000350660003523600035406000355d7000357aa0003597d00035b5100035d2700035efd000360d4000362ad00036486000366600003683c00036a1800036bf500036dd400036fb30003719300037375000375570003773b0003791f00037b0500037ceb00037ed3000380bb000382a50003848f0003867b0003886800038a5500038c4400038e3400039025000392170003940a000395fe000397f3000399e900039be000039dd900039fd20003a1cc0003a3c80003a5c40003a7c20003a9c10003abc00003adc10003afc30003b1c60003b3ca0003b5d00003b7d60003b9dd0003bbe60003bdef0003bffa0003c2060003c4130003c6210003c8300003ca400003cc510003ce640003d0780003d28c0003d4a20003d6b90003d8d10003daea0003dd050003df200003e13d0003e35b0003e57a0003e79a0003e9bb0003ebdd0003ee010003f0260003f24b0003f4720003f69b0003f8c40003faee else
 0x29aa200029c0f00029d7d00029eeb0002a05a0002a1ca0002a33b0002a4ad0002a61f0002a7920002a9060002aa7b0002abf00002ad670002aede0002b0560002b1ce0002b3480002b4c20002b63d0002b7b90002b9360002bab30002bc320002bdb10002bf310002c0b10002c2330002c3b50002c5390002c6bd0002c8410002c9c70002cb4e0002ccd50002ce5d0002cfe60002d1700002d2fa0002d4860002d6120002d79f0002d92d0002dabc0002dc4c0002dddc0002df6e0002e1000002e2930002e4270002e5bc0002e7510002e8e80002ea7f0002ec170002edb10002ef4a0002f0e50002f2810002f41e0002f5bb0002f7590002f8f80002fa990002fc390002fddb0002ff7e00030122000302c60003046b00030612000307b90003096100030b0a00030cb400030e5f0003100a000311b70003136400031513000316c20003187200031a2300031bd500031d8800031f3c000320f1000322a70003245d00032615000327cd0003298700032b4100032cfc00032eb90003307600033234000333f3000335b300033774)) else
 (if k < 41 then 0x21a5000021b7800021c9f00021dc800021ef10002201b00022145000222700002239c000224c8000225f500022722000228510002297f00022aaf00022bdf00022d1000022e4100022f73000230a6000231d90002330d0002344200023577000236ad000237e40002391b00023a5300023b8c00023cc500023dff00023f3a00024075000241b1000242ee0002442b00024569000246a7000247e70002492700024a6700024ba900024ceb00024e2e00024f71000250b5000251fa0002533f00025485000255cc000257140002585c000259a500025aef00025c3900025d8400025ed00002601c00026169000262b70002640600026555000266a5000267f60002694700026a9900026bec00026d4000026e9400026fe90002713f00027295000273ec000275440002769d000277f60002795000027aab00027c0700027d6300027ec00002801e0002817c000282db0002843b0002859c000286fe00028860000289c300028b2700028c8b00028df100028f57000290bd000292250002938d000294f600029660000297cb00029936 else
 (if k < 42 then 0x1b2850001b3740001b4630001b5530001b6430001b7340001b8250001b9170001ba090001bafc0001bbf00001bce40001bdd80001becd0001bfc20001c0b80001c1af0001c2a60001c39d0001c4950001c58e0001c6870001c7810001c87b0001c9750001ca710001cb6c0001cc690001cd660001ce630001cf610001d05f0001d15e0001d25e0001d35e0001d45f0001d5600001d6620001d7640001d8670001d96a0001da6e0001db720001dc770001dd7d0001de830001df8a0001e0910001e1990001e2a10001e3aa0001e4b40001e5be0001e6c80001e7d40001e8df0001e9ec0001eaf90001ec060001ed140001ee230001ef320001f0420001f1520001f2630001f3740001f4870001f5990001f6ad0001f7c00001f8d50001f9ea0001faff0001fc160001fd2c0001fe440001ff5c000200740002018d000202a7000203c2000204dd000205f800020714000208310002094e00020a6c00020b8b00020caa00020dca00020eea0002100b0002112d0002124f0002137200021496000215ba000216de000218040002192a else
 0x15e9900015f5a0001601c000160de000161a00001626200016326000163e9000164ad0001657100016636000166fb000167c1000168870001694d00016a1400016adb00016ba300016c6b00016d3400016dfc00016ec600016f900001705a00017125000171f0000172bb000173870001745400017520000175ee000176bc0001778a0001785800017927000179f700017ac700017b9700017c6800017d3900017e0b00017edd00017fb000018083000181560001822a000182fe000183d3000184a90001857e000186550001872b00018802000188da000189b200018a8a00018b6300018c3d00018d1700018df100018ecc00018fa7000190830001915f0001923c00019319000193f7000194d5000195b30001969200019772000198520001993200019a1300019af500019bd700019cb900019d9c00019e7f00019f630001a0470001a12c0001a2110001a2f70001a3de0001a4c40001a5ac0001a6930001a77c0001a8640001a94d0001aa370001ab210001ac0c0001acf70001ade30001aecf0001afbc0001b0a90001b197))) else
 (if k < 46 then (if k < 44 then 0x11ac600011b6200011bfe00011c9b00011d3800011dd500011e7300011f1100011faf0001204d000120ec0001218c0001222b000122cb0001236c0001240c000124ad0001254f000125f10001269300012735000127d80001287b0001291e000129c200012a6600012b0b00012baf00012c5500012cfa00012da000012e4600012eed00012f940001303b000130e30001318b00013233000132dc000133850001342f000134d9000135830001362d000136d8000137840001382f000138db0001398800013a3400013ae100013b8f00013c3d00013ceb00013d9a00013e4900013ef800013fa80001405800014108000141b90001426a0001431c000143ce0001448000014533000145e60001469a0001474e00014802000148b70001496c00014a2100014ad700014b8d00014c4400014cfb00014db200014e6a00014f2200014fdb000150940001514d00015207000152c10001537b00015436000154f2000155ad0001566900015726000157e3000158a00001595e00015a1c00015adb00015b9a00015c5900015d1900015dd9 else
 (if k < 45 then 0xe3fa0000e4780000e4f60000e5750000e5f40000e6730000e6f20000e7720000e7f10000e8720000e8f20000e9730000e9f40000ea750000eaf60000eb780000ebfa0000ec7d0000ecff0000ed820000ee050000ee890000ef0c0000ef900000f0150000f0990000f11e0000f1a30000f2290000f2af0000f3350000f3bb0000f4410000f4c80000f5500000f5d70000f65f0000f6e70000f76f0000f7f80000f8810000f90a0000f9930000fa1d0000faa70000fb320000fbbc0000fc470000fcd20000fd5e0000fdea0000fe760000ff030000ff8f0001001c000100aa00010137000101c500010254000102e200010371000104000001049000010520000105b000010640000106d100010762000107f30001088500010917000109a900010a3c00010acf00010b6200010bf500010c8900010d1d00010db200010e4700010edc00010f71000110070001109d00011133000111ca00011261000112f90001139000011428000114c100011559000115f20001168c00011725000117bf00011859000118f40001198f00011a2a else
 0xb7ba0000b8200000b8850000b8ec0000b9520000b9b90000ba1f0000ba860000baee0000bb550000bbbd0000bc250000bc8d0000bcf50000bd5e0000bdc60000be2f0000be990000bf020000bf6c0000bfd60000c0400000c0aa0000c1150000c1800000c1eb0000c2560000c2c20000c32d0000c3990000c4060000c4720000c4df0000c54c0000c5b90000c6260000c6940000c7020000c7700000c7de0000c84d0000c8bb0000c92a0000c99a0000ca090000ca790000cae90000cb590000cbca0000cc3a0000ccab0000cd1c0000cd8e0000ce000000ce720000cee40000cf560000cfc90000d03c0000d0af0000d1220000d1960000d20a0000d27e0000d2f20000d3670000d3dc0000d4510000d4c60000d53c0000d5b20000d6280000d69e0000d7150000d78c0000d8030000d87a0000d8f20000d96a0000d9e20000da5b0000dad30000db4c0000dbc50000dc3f0000dcb90000dd330000ddad0000de270000dea20000df1d0000df980000e0140000e0900000e10c0000e1880000e2050000e2820000e2ff0000e37c)) else
 (if k < 48 then (if k < 47 then 0x940100009453000094a6000094f80000954b0000959d000095f00000964300009697000096ea0000973e00009792000097e60000983a0000988f000098e3000099380000998d000099e200009a3700009a8d00009ae200009b3800009b8e00009be500009c3b00009c9200009ce800009d3f00009d9700009dee00009e4500009e9d00009ef500009f4d00009fa500009ffe0000a0570000a0af0000a1080000a1620000a1bb0000a2150000a26f0000a2c90000a3230000a37d0000a3d80000a4330000a48e0000a4e90000a5440000a5a00000a5fb0000a6570000a6b40000a7100000a76c0000a7c90000a8260000a8830000a8e10000a93e0000a99c0000a9fa0000aa580000aab60000ab150000ab740000abd30000ac320000ac910000acf10000ad510000adb10000ae110000ae710000aed20000af330000af940000aff50000b0560000b0b80000b11a0000b17c0000b1de0000b2410000b2a30000b3060000b3690000b3cd0000b4300000b4940000b4f80000b55c0000b5c10000b6250000b68a0000b6ef0000b754 else
 0x772e00007771000077b3000077f5000078380000787b000078be000079010000794400007987000079cb00007a0f00007a5200007a9600007ada00007b1f00007b6300007ba800007bec00007c3100007c7600007cbb00007d0100007d4600007d8c00007dd100007e1700007e5d00007ea300007eea00007f3000007f7700007fbe000080040000804c00008093000080da0000812200008169000081b1000081f9000082410000828a000082d20000831b00008364000083ad000083f60000843f00008488000084d20000851c00008565000085b0000085fa000086440000868f000086d9000087240000876f000087ba00008806000088510000889d000088e90000893500008981000089cd00008a1a00008a6600008ab300008b0000008b4d00008b9a00008be800008c3500008c8300008cd100008d1f00008d6e00008dbc00008e0b00008e5900008ea800008ef800008f4700008f9600008fe60000903600009086000090d60000912600009177000091c80000921800009269000092bb0000930c0000935e000093af) else
 (if k < 49 then 0x5fef000060240000605a0000608f000060c5000060fb00006131000061670000619d000061d30000620a0000624000006277000062ae000062e50000631c000063530000638a000063c2000063f90000643100006469000064a0000064d8000065100000654900006581000065ba000065f20000662b000066640000669d000066d60000670f0000674800006782000067bb000067f50000682f00006869000068a3000068dd00006917000069520000698c000069c700006a0200006a3d00006a7800006ab300006aef00006b2a00006b6600006ba100006bdd00006c1900006c5500006c9200006cce00006d0a00006d4700006d8400006dc100006dfe00006e3b00006e7800006eb600006ef300006f3100006f6f00006fad00006feb0000702900007067000070a6000070e40000712300007162000071a1000071e00000721f0000725f0000729e000072de0000731e0000735e0000739e000073de0000741f0000745f000074a0000074e10000752200007563000075a4000075e50000762700007669000076aa000076ec else
 0x4d3000004d5b00004d8600004db100004ddd00004e0800004e3400004e5f00004e8b00004eb700004ee300004f0f00004f3b00004f6700004f9300004fc000004fec0000501900005045000050720000509f000050cc000050f9000051260000515300005180000051ae000051db00005209000052370000526500005293000052c1000052ef0000531d0000534b0000537a000053a8000053d700005406000054340000546300005492000054c1000054f1000055200000554f0000557f000055af000055de0000560e0000563e0000566e0000569e000056cf000056ff0000572f0000576000005791000057c1000057f2000058230000585400005886000058b7000058e80000591a0000594b0000597d000059af000059e100005a1300005a4500005a7700005aaa00005adc00005b0f00005b4200005b7400005ba700005bda00005c0e00005c4100005c7400005ca800005cdb00005d0f00005d4300005d7700005dab00005ddf00005e1300005e4800005e7c00005eb100005ee500005f1a00005f4f00005f8400005fb9))))))
def sqStep (n : ℕ) := Nat.div (Nat.mul n n) 1000000000000000000000000000000
def rapid (n : ℕ) := sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (sqStep (startNeg (98801+2*n)))))))))))))))))))))))))))))))))))))))))
theorem rapid_eq (n : ℕ) : rapid n = mass n := by rfl
def scan (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun i b => b && f i)
theorem scan_elim {f : ℕ → Bool} {n m : ℕ} (h : scan f n = true) (hm : m < n) :
    f m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hb := Bool.and_eq_true_iff.mp (show (scan f n && f n) = true from h)
    by_cases he : m = n
    · exact he ▸ hb.2
    exact ih hb.1 (by omega)

def blockCheck (k : ℕ) :=
  scan (fun m => decide (readRow (buckets k) m = rapid (100*k+m))) 100
def saved (n : ℕ) := readRow (buckets (n/100)) (n%100)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end

/- Source module: V14RaySample -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

def reading (p : Row) (k : ℕ) := ((p k:ℝ)+625)/100000000

def Knots (i : Bool) :=
  (∀ k ≤ 40, reading (L i) k ≤ scoreLow i k) ∧
  (∀ m ≤ 9, ∀ k ≤ 200, reading (H i m) k ≤ anchor i (10*m) k)

def tracks (s : Scores) (n : ℕ) (t : ℝ) (p q : Row) :=
  ∀ r ≤ 1, blend t (val p n r) (val q n r) / 2500000000 ≤ sample s n (left (n+r))

theorem reading_eq (p : Row) (n : ℕ) (hr : r ≤ 1) :
    (val p n r:ℝ) / 2500000000 =
    blend (40*(left (n+r)-49.4) - ↑(n/25:ℕ)) (reading p (n/25)) (reading p (n/25+1)) -
      0.00000625 := by
  have h : ((n%25:ℕ):ℝ)+25*↑(n/25:ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n 25
  unfold val blend reading left
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : n%25+r ≤ 25)]
  push_cast
  rw [show ((n%25:ℕ):ℝ) = n-25*↑(n/25:ℕ) by linarith only [h]]
  ring

theorem tracks_of {s : Scores}
    (ha : ∀ k ≤ n/25+1, blend t (reading p k) (reading q k) ≤ s k) :
    tracks s n t p q := by
  intro r hr
  have h : ((n%25:ℕ):ℝ)+25*↑(n/25:ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n 25
  have he : 40*(left (n+r)-49.4) - ↑(n/25:ℕ) ∈ Icc (0:ℝ) 1 := by
    have hu : ((n%25:ℕ):ℝ) + (r:ℝ) ≤ 25 := by exact_mod_cast (show n%25+r ≤ 25 by omega)
    unfold left
    rw [Nat.cast_add]
    constructor <;> linarith only [hu,h,Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) (n%25)]
  unfold sample
  refine le_trans ?_ (sub_le_sub (blend_mono he (ha (n/25) (by omega)) (ha _ le_rfl)) (le_refl (0.00000625:ℝ)))
  rw [show blend t (val p n r) (val q n r) / 2500000000 =
      blend t ((val p n r:ℝ)/2500000000) ((val q n r:ℝ)/2500000000) by unfold blend; ring,
    reading_eq _ _ hr,reading_eq _ _ hr]
  unfold blend
  exact le_of_eq (by ring)

theorem tracks_low (h : Knots i) (hn : n < 1000) (t : ℝ) :
    tracks (scoreLow i) n t (L i) (L i) := by
  apply tracks_of
  intro k hk
  rw [blend_fix]
  exact h.1 _ (by omega)

theorem group_lt (hj : j.val < 90) : groupStart j = 10*(j.val/10) := by
  unfold groupStart
  rw [Nat.min_eq_left (by omega)]

theorem tracks_early (h : Knots i) (hn : n < 5000) (hj : j.val < 90) :
    tracks (scoreHigh i j) n (mix j) (H i (j.val/10)) (H i (j.val/10+1)) := by
  apply tracks_of
  intro k hk
  have hm := high_lower i j k
  rw [group_lt hj,←Nat.mul_succ] at hm
  exact (blend_mono (mix_ok j).2.2.2.1 (h.2 _ (by omega) _ (by omega))
    (h.2 _ (by omega) _ (by omega))).trans hm

theorem tracks_late (h : Knots i) (hn : n < 5000) (hj : 90 ≤ j.val) :
    tracks (scoreHigh i j) n 0 (H i 9) (H i 9) := by
  apply tracks_of
  intro k hk
  rw [blend_fix]
  exact (h.2 9 le_rfl k (by omega)).trans (after90 hj _ _)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end

/- Source module: V14RayChecked -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false
theorem checked00 : blockCheck 0 = true := by decide +kernel
theorem checked01 : blockCheck 1 = true := by decide +kernel
theorem checked02 : blockCheck 2 = true := by decide +kernel
theorem checked03 : blockCheck 3 = true := by decide +kernel
theorem checked04 : blockCheck 4 = true := by decide +kernel
theorem checked05 : blockCheck 5 = true := by decide +kernel
theorem checked06 : blockCheck 6 = true := by decide +kernel
theorem checked07 : blockCheck 7 = true := by decide +kernel
theorem checked08 : blockCheck 8 = true := by decide +kernel
theorem checked09 : blockCheck 9 = true := by decide +kernel
theorem checked10 : blockCheck 10 = true := by decide +kernel
theorem checked11 : blockCheck 11 = true := by decide +kernel
theorem checked12 : blockCheck 12 = true := by decide +kernel
theorem checked13 : blockCheck 13 = true := by decide +kernel
theorem checked14 : blockCheck 14 = true := by decide +kernel
theorem checked15 : blockCheck 15 = true := by decide +kernel
theorem checked16 : blockCheck 16 = true := by decide +kernel
theorem checked17 : blockCheck 17 = true := by decide +kernel
theorem checked18 : blockCheck 18 = true := by decide +kernel
theorem checked19 : blockCheck 19 = true := by decide +kernel
theorem checked20 : blockCheck 20 = true := by decide +kernel
theorem checked21 : blockCheck 21 = true := by decide +kernel
theorem checked22 : blockCheck 22 = true := by decide +kernel
theorem checked23 : blockCheck 23 = true := by decide +kernel
theorem checked24 : blockCheck 24 = true := by decide +kernel
theorem checked25 : blockCheck 25 = true := by decide +kernel
theorem checked26 : blockCheck 26 = true := by decide +kernel
theorem checked27 : blockCheck 27 = true := by decide +kernel
theorem checked28 : blockCheck 28 = true := by decide +kernel
theorem checked29 : blockCheck 29 = true := by decide +kernel
theorem checked30 : blockCheck 30 = true := by decide +kernel
theorem checked31 : blockCheck 31 = true := by decide +kernel
theorem checked32 : blockCheck 32 = true := by decide +kernel
theorem checked33 : blockCheck 33 = true := by decide +kernel
theorem checked34 : blockCheck 34 = true := by decide +kernel
theorem checked35 : blockCheck 35 = true := by decide +kernel
theorem checked36 : blockCheck 36 = true := by decide +kernel
theorem checked37 : blockCheck 37 = true := by decide +kernel
theorem checked38 : blockCheck 38 = true := by decide +kernel
theorem checked39 : blockCheck 39 = true := by decide +kernel
theorem checked40 : blockCheck 40 = true := by decide +kernel
theorem checked41 : blockCheck 41 = true := by decide +kernel
theorem checked42 : blockCheck 42 = true := by decide +kernel
theorem checked43 : blockCheck 43 = true := by decide +kernel
theorem checked44 : blockCheck 44 = true := by decide +kernel
theorem checked45 : blockCheck 45 = true := by decide +kernel
theorem checked46 : blockCheck 46 = true := by decide +kernel
theorem checked47 : blockCheck 47 = true := by decide +kernel
theorem checked48 : blockCheck 48 = true := by decide +kernel
theorem checked49 : blockCheck 49 = true := by decide +kernel
theorem allChecked (k : ℕ) (hk : k < 50) : blockCheck k = true := by
  match k with
  | 0 => exact checked00
  | 1 => exact checked01
  | 2 => exact checked02
  | 3 => exact checked03
  | 4 => exact checked04
  | 5 => exact checked05
  | 6 => exact checked06
  | 7 => exact checked07
  | 8 => exact checked08
  | 9 => exact checked09
  | 10 => exact checked10
  | 11 => exact checked11
  | 12 => exact checked12
  | 13 => exact checked13
  | 14 => exact checked14
  | 15 => exact checked15
  | 16 => exact checked16
  | 17 => exact checked17
  | 18 => exact checked18
  | 19 => exact checked19
  | 20 => exact checked20
  | 21 => exact checked21
  | 22 => exact checked22
  | 23 => exact checked23
  | 24 => exact checked24
  | 25 => exact checked25
  | 26 => exact checked26
  | 27 => exact checked27
  | 28 => exact checked28
  | 29 => exact checked29
  | 30 => exact checked30
  | 31 => exact checked31
  | 32 => exact checked32
  | 33 => exact checked33
  | 34 => exact checked34
  | 35 => exact checked35
  | 36 => exact checked36
  | 37 => exact checked37
  | 38 => exact checked38
  | 39 => exact checked39
  | 40 => exact checked40
  | 41 => exact checked41
  | 42 => exact checked42
  | 43 => exact checked43
  | 44 => exact checked44
  | 45 => exact checked45
  | 46 => exact checked46
  | 47 => exact checked47
  | 48 => exact checked48
  | 49 => exact checked49
  | k+50 => omega

theorem saved_eq {n : ℕ} (h : n < 5000) : saved n = mass n := by
  have hx := scan_elim (f:=fun m => decide (readRow (buckets (n/100)) m = rapid (100*(n/100)+m)))
    (allChecked (n/100) (by omega)) (show n%100 < 100 by omega)
  rw [decide_eq_true_eq,show 100*(n/100)+n%100=n by omega,rapid_eq] at hx
  exact hx
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end

/- Source module: V14RayFactor -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def spot (k r : ℕ) := 100+k*25+r

def alpha (k r : ℕ) :=
  let n := spot k r
  saved n * (wL n*(25-r) + wR n*(25-(r+1)))

def beta (k r : ℕ) :=
  let n := spot k r
  saved n * (wL n*r + wR n*(r+1))

theorem split_rows (f : ℕ → ℕ) (m : ℕ) :
    (∑ n ∈ range (m*25), f (100+n)) =
    ∑ k ∈ range m, ∑ r ∈ range 25, f (spot k r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    conv_rhs => rw [sum_range_succ]
    simp only [spot,add_assoc]

theorem factor (q : Row) {k r : ℕ} (hk : k < 196) (hr : r < 25) :
    pair q q (spot k r) = alpha k r * q (k+4) + beta k r * q (k+5) := by
  have h₁ : spot k r / 25 = k+4 := by unfold spot; omega
  have h₂ : spot k r % 25 = r := by unfold spot; omega
  have h₃ : spot k r < 5000 := by unfold spot; omega
  simp only [pair,val,alpha,beta,saved_eq h₃,h₁,h₂,min_self,add_zero]
  ring

theorem suffix_eq {a b : Row}
    (h : ∀ k < 196, a k = fold (alpha k) 25 ∧ b k = fold (beta k) 25) (q : Row) :
    suffix q = fold (fun k => a k * q (k+4) + b k * q (k+5)) 196 := by
  rw [suffix,fold_eq,fold_eq]
  change (∑ n ∈ range (196*25), pair q q (100+n)) = _
  rw [split_rows (pair q q)]
  apply sum_congr rfl
  intro k hk
  obtain ⟨ha,hb⟩ := h k (mem_range.mp hk)
  rw [ha,hb,fold_eq,fold_eq,sum_mul,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun r hr => factor q (mem_range.mp hk) (mem_range.mp hr)

def duo (p q : Row) (n : ℕ) :=
  saved n * (wL n * min (val p n 0) (val q n 0) + wR n * min (val p n 1) (val q n 1))

theorem duo_eq {n : ℕ} (hn : n < 5000) (p q : Row) : duo p q n = pair p q n := by
  rw [duo,saved_eq hn,pair]

def near (p q : Row) (j : ℕ) := fold (fun n =>
  if n < j then duo p p n else if n = j then duo p q n else duo q q n) 100

theorem near_eq (p q : Row) (j : ℕ) : near p q j = front p q j := by
  rw [near,front,fold_eq,fold_eq]
  exact sum_congr rfl fun n hn => by
    have hx := mem_range.mp hn
    simp only [act,duo_eq (show n < 5000 by omega)]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end

/- Source module: V14RayWeights -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false
def u (k : ℕ) : ℕ := (0x1b453b3c487b960000001ccb49b62a77260000001e66f1871f119a0000002019736fabccca00000021e3f70af483b200000023c7d61b117e5700000025c68363c22bb700000027e14990c957970000002a19df4ad798130000002c71d7773c55c70000002eeae7354c9b6e0000003186d53e7fbd6500000034479a2bdb9d90000000372f3c8ea5f5e70000003a3fc0bc030ae20000003d7b6ea67b476500000040e4b07a8886eb000000447decc2e242690000004849d2af20498c0000004c4b0429586370000000508492ba7c916600000054f971534c6ed200000059acecffe4ee070000005ea24cee580d9a00000063dd4f0b70a0760000006961976bc9d9a70000006f33391013e6e7000000755660421e040b0000007bcf637c32e83200000082a2f5d7c1baa400000089d608bc85a393000000916db51b5aba3e000000996f8f3ff6f635000000a1e12ef44a35f7000000aac8afe2a8daf3000000b42c65de505c06000000be13029b6e80dd000000c883b878137ff4000000d385db5998ba87000000df213ce03eab3e000000eb5e25d65610f8000000f845591f54b5da00000105dff17db54d98000001143794b4807ee3000001235671272415c20000013347461797aa8f000001441546bb6677de00000155cc613347eb7900000168790998fcf42f0000017c288cb30ef25000000190e8947633c65d000001a6c7e78c93ccd9000001bdd5e2f1b50b53000001d622bb9b1733f0000001efbf53dc7629c00000020abde58f77ea18000002273130aa61d1dd000002452d24026001cc00000264c6c75c7863230000028614101f135b1b000002a92c60b9eb92e4000002ce28175a4497b4000002f520f0af5e6df80000031e323ae80988bb0000034978360571800900000377113b0a9f1b6a000003a71cb60c930f79000003d9bc1d535b559f0000040f1266c4f5895300000447447bd8d1d68c00000482793997cb7719000004c0d97e948f15e5000005029054b0af9c0800000547cafac083deb600000590b92d0c0b682c000005dd8d012073cdaf0000062e7b3fa3c02a0500000683bb7ffdf633b3000006dd8842e41103f30000073c1f03f2558c7a0000079fc077d6cb1d9300000808b0c432aa1e57000008773789ccff7b40000008eba04ebec8af95000009663a671e789da1000009e7593dec6856f900000a6f54d21afc7e0100000afe897603e78c3e00000b955862ee5a8d3200000c34280673a4839600000cdb63ed8ade0e5400000d8b7d4b34ac95af00000e44eb4a5869da0d00000f082b368f22710f00000fd5c0d373a5f900000010ae36c715ee38bb000011921ee234f9d70a00001282129ac2e847d50000137eb33bac4da04400001488aa7a52a25e59000015a0aade587a734d000016c76ffac4a452d3000017fdbf4e5e10d1ba000019446885308ff6a800001a9c45de40b880ce00001c063cfab899ebd100001d833f62e686aa8200001f144ae6c5461e7b000020ba6a8961724fea00002276b70d1b7fbd1d0000244a57bcf6bc3bed0000263682d79bea845c0000283c7eb9545e92a000002a5da2a91e31945700002c9b5742fc6d4b5200002ef717e0402e79fe0000317273534a996de40000340f0cb0dbb57580000036ce9cc706e0c611000039b2f2d2ab6c987a00003cbdf5d06969432e00003ff1a5adbcb96c20000043501ca371da712b000046db9033e6fce6ae00004a965309a8f4192a00004e82d5fb03622618000052a3a9eb44e82ab8000056fb8131142dd04800005b8d3151d81048ae0000605bb4de18a952f60000656a2d1abe6b617600006abbe44ad57279ed000070544f90d1f1fd760000763710c772e2fb4700007c67f964c54cb4fb000082eb0c5c3f8c917b000089c480d481709c78000090f8c4aed6eaa7300000988c7f5e37f0a6560000a08494b55796269a0000a8e6280ece7711380000b1b69f3a9876f8830000bafba61cfde33e7a0000c4bb31f6df674c410000cefb8527afaf2ccf0000d9c33320760bede50000e5192448fc6902540000f1049a682b24df000000fd8d34df450c951a00010abaf583d6d2b98a000118964586eb8da96600012727fa8d4a87137a000136795c17c10c2acf00014694292542872dfc000157829e4ddf8048c20001694f7bca0a28b6fd00017c060c20193347df00018fb22afbfb176c850001a4604c68b37a81180001ba1d8454071cb60b0001d0f78e658e5d87100001e8fcd6c226eae4610002023c81f76bc9dd3300021cc676fabc4d4104000238ab6842984e3125000255fcde15b37c80e3000274cd40d0416e0c760002952fe43869c2a2e30002b739133bca83945e0002dafe1b9ebaa13f1a000300955b5aa9a2d283000328164da24078512e00035199991e4c0a375e00037d391e849f4b33850003ab100832cd1577d90003db3ada67b88d99d800040dd783f44fe330630004430570a9eb44372300047ae59b5a971297aa0004b59aa1ee2e7ca0160004f348d9a642f55d810005341664d8b0c5a7370005782b49689cb8f6950005bfb18895b5d780c600060ad53794c5adc9e3000659c499bb917efd3c0006acb03bc7c346eb67000703cb10a08d09687000075f4a8ed720d4372b0007bf66d08e65c9eed20008245ab43c9c02aa2b00088e63ff34fb4802860008fdc381d660ae8c8d000972bd3d5c865205180009ed988bf23167d0e7000a6ea049e63b7215da >>> (80*k)) % 1208925819614629174706176
def v (k : ℕ) : ℕ := (0x1ac7c8d89c18c20000001c46ed032ed8e60000001ddb403128e3660000001f86043ed6508200000021486a450edada0000002323b012f6d6bf000000251939534c7843000000272a6edc183d9f0000002958ee2da9413b0000002ba640aa926faf0000002e141a50e9710200000030a42b7ce8fa6d00000033587761e2ec800000003632e542a1f8e300000039358886e84b3a0000003c62a0bb4e9f5d0000003fbc6e1f2e999f00000043455e7c7a4555000000470014b2c564900000004aef2bf2babfb40000004f15a8567aa6c600000053765fbacf722a00000058149871308e570000005cf39ea9205b8200000062170b674f252200000067826e9bea7d7b0000006d39d6c7c7c03700000073415c0f4f93f7000000799d323fd3d636000000805217081b0cf00000008764c1a9bd18870000008eda548c1dfa0200000096b8255b438f710000009f03e112c98457000000a7c36669866a0b000000b0fcf598787792000000bab7348b9452b9000000c4f91314f69d80000000cfc9dd39f4dc9b000000db3140c972e892000000e7375ae8dd6e60000000f3e4d811c78176000001014291956504940000010f5a1e0ee85ff30000011e356afd9443b60000012ddf015c1f5e7b0000013e61ff9ef82e620000014fca0a9dc9cb6100000162236d91339737000001757b2928fdacbc00000189dec7675cbf410000019f5cac831b3be5000001b60403a09d616f000001cde4b50a629814000001e70f5fe7c93d3c0000020195ff5c10de080000021d8ad9fa07be750000023b01a602f5a6680000025a0efeae74767f0000027ac88f78e774970000029d452e669c3eec000002c19cf281c477a8000002e7e92be3d1e61400000310448b85b233930000033acb0655412111000003679a4a21fefdf600000396d15159936d9d000003c890fa0aa93a33000003fcfba2fd4f336300000434359743eaad240000046e650042f7ab8d000004abb21d920731b5000004ec472232ce200c0000053050afa3ed3f4a00000577fd945c3022ec000005c37f20de01831b000006130936a9dacd6900000666d28066c3178b000006bf14654fa3af370000071c0b755375b1d20000077df73fdf348893000007e51ad1980e990f00000851bc953456d468000008c426c8d3de1b210000093ca7646f74b501000009bb906a978a43e900000a41386ddd3028a100000acdfa1bc137d3c200000b62353055cf8a0a00000bfe4e44ca71acca00000ca2af1c4156703c00000d4fc71898b4c94300000e060b4a578e3e6d00000ec5f6e18dc125f700000f900b931bbb868c00001064d1900907572b00001144d85bac263bc200001230b6abf4454c61000013290b430f34b2d40000142e7cf39a089e2500001541bb493e515565000016637eaa5ccbdccb00001794896e9b824ce2000018d5a7a45d32ad3800001a27b0084c5ee85e00001b8b845490513bf900001d0212270590cf9200001e8c52ed8b381a870000202b4d6845fdc41a000021e0159b18aee159000023abcde64acd47450000258fa75f19dabfcc0000278ce3215eea966c000029a4d28be7b91cbb00002bd8d87242b8c90a00002e2a69ce4caa58de0000309b0ed16fda77c40000332c63b7717ecae8000035e019ee0aa25305000038b7f9257497d56e00003bb5e03c379aaa1600003edbc6ba956328340000422bbdfab12fd7f3000045a7f22138b529a600004952ac02b2685b4e00004d2e524eb878f0e40000513d6aede93533d0000055829d12a7b4b04800005a00b21c4109806600005eba983412131792000063b3637ab6dfbf6e000068ee504cc2a089dd00006e6ec53a5ae0f2720000743855152cc54be700007a4ec112a3657003000080b5fb6a4f82480300008772299768c72a7c00008e87a6f9716c47d8000095fb07802a7b8e1200009dd11a7c696b237a0000a60eedd36a29a5a00000aeb9d0c52a7dce530000b7d7577a898966f20000c16d5e5e51b0c6910000cb820dab344faa430000d61bdd6963a0ada10000e141991f33840da00000ecfa6470bfc5ad9c0000f94dbedc48d10206000106438906a80f3f02000113e40906065dba7a00012237efd1cc06d86a000131485e3f9807f51b0001411eeaebbee819f8000151c5a7e7cfe85ed20001634728bba9eb1089000175ae891d9104f21f0001890773a9fc79f6ed00019d5e28b75515cfc00001b2bf85fde6b74bd30001c9390e7121e9e4f00001e0d8f26dccbd66490001f9ae17eea115fbbb000213c824326a07aaa000022f3784b2abdb046100024c0d79364cd1f49b00026a5c1e4fcf20f84a00028a367806b518e3a30002abb07d91069b2bca0002cedf24ff25e184720002f3d8701cedd840f700031ab379832680724600034388827c0e07983e00036e71014385fca9d900039b87b0aa14fc70b10003cae89fb9b90cbd1c0003fcb1429b9c610ac70004310083eef111f127000467f6d76d6607db6e0004a1b64d27512a71920004de62a5778d49363100051e21669cf2cdc8e300056119f2b3c908cfdd0005a7759f4b527df06e0005f15fcd347bca146b00063f0602e9eaf05ccc0006909806f46c6a37130006e647fc2fcb0d6e800007404a7f2bccb9384b00079ed6c54ba7280c8200080226bd4849589d5300086a7730b32051ceba0008d807e83f5b9ba57100094b1bd0897a73c0280009c3f921872bc0045f000a42e98764e7f9a2ae >>> (80*k)) % 1208925819614629174706176

def tailSum (i : Bool) (r : ℕ) : ℕ :=
  ((if i then 0x82ab049a0a8b6b8a4a61049c10000000827ef2e9ba70c4c2ea60afe9800000008252e64a6e07daa4c1cd439ec00000008226debccc3b0ea17aababf9b000000081fadc408e496fc9f52fd188d000000081ceded8d28aa2965e1dcebd4000000081a2e67352956846b9901110700000008176f31ef2243d698b2df9ef90000000814b04da447df987e748506e40000000811f1ba6cf8274e340a8e753b else 0x8253ecee37f847b78a96d3c5f00000008227e4d16d879b60dfe0cffcd000000081fbe1bf9c04bfa1607514c61000000081cfe3bd5dec6a292d728ad66000000081a3eac449e8ba7d61fd00ca000000008177f6e1988614af676dd09ec0000000814c080f59e7d99bdbb3c6bb2000000081201e4ea9e5105792829c45e000000080f439aad994c0de9f32bfa39000000080c85a1dd560052d02cd2e8d0 : ℕ) >>> (128*r)) % 340282366920938463463374607431768211456

def okCoeff (k : ℕ) :=
  decide (u k = fold (alpha k) 25) && decide (v k = fold (beta k) 25)

theorem coeffOK : scan okCoeff 196 = true := by decide +kernel

theorem coeff_eq (k : ℕ) (hk : k < 196) :
    u k = fold (alpha k) 25 ∧ v k = fold (beta k) 25 := by
  have he := scan_elim coeffOK hk
  simpa only [okCoeff,Bool.and_eq_true,decide_eq_true_eq] using he

def okTail (i : Bool) (r : ℕ) :=
  decide (tailSum i r = fold (fun k => u k * H i r (k+4) + v k * H i r (k+5)) 196)

theorem tailOK (i : Bool) : scan (okTail i) 10 = true := by cases i <;> decide +kernel

theorem tail_eq (i : Bool) (r : ℕ) (hr : r ≤ 9) : tailSum i r = suffix (H i r) := by
  rw [suffix_eq coeff_eq]
  exact of_decide_eq_true (scan_elim (tailOK i) (show r < 10 by omega))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end

/- Source module: V14RayChecks -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false

def cost (i : Bool) (j m : ℕ) := near (L i) (H i m) j + tailSum i m
def criterion (i : Bool) (j a b x y : ℕ) :=
  decide (target i * D * (raw a-raw b) ≤ C * ((raw j-raw b)*x + (raw a-raw j)*y))

def okNear (i : Bool) (j : ℕ) :=
  criterion i j (10*(j/10)) (10*(j/10)+10) (cost i j (j/10)) (cost i j (j/10+1))

def okFar (i : Bool) := decide (target i * D ≤ C *
  fold (fun n => if n < 1000 then duo (L i) (H i 9) n else duo (H i 9) (H i 9) n) 5000)

def okLast (i : Bool) := decide (target i * D ≤ C * fold (duo (L i) (L i)) 1000)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end

/- Source module: V14RayBell_M -/
@[expose] public section

/-! ### V14RayBell -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def unit (n : ℕ) : ℝ := (n:ℝ)/Rule.S
def power : ℕ → ℕ → ℕ
  | 0, a => a
  | r+1, a => power r (a*a/Rule.S)
def stepSize (n : ℕ) := Rule.S*n^2/(200000000*2^120)
def up (n : ℕ) := power 120 (Rule.S+stepSize n)
def down (n : ℕ) := power 120 (Rule.S-(stepSize n+1))
def small (n : ℕ) := Rule.C * down n / Rule.S
def large (n : ℕ) := (Rule.C+2) * Rule.S / up n + 1

theorem unit_nonneg (n : ℕ) : 0 ≤ unit n := div_nonneg (by positivity) Rule.positive.le
theorem div_lower (n k : ℕ) : ((n/k:ℕ):ℝ) * k ≤ (n:ℝ) := by
  exact_mod_cast Nat.div_mul_le_self n k

theorem step_mul (m n : ℕ) : unit (m*n/Rule.S) ≤ unit m * unit n := by
  have h := div_lower (m*n) Rule.S
  rw [Nat.cast_mul] at h
  unfold unit
  rw [div_mul_div_comm,←div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ Rule.positive).mpr h) Rule.positive.le

theorem powered (n k : ℕ) : unit (power k n) ≤ unit n ^ (2^k) := by
  induction k generalizing n with
  | zero => simp [power]
  | succ k ih =>
    rw [power,pow_succ',pow_mul]
    refine (ih _).trans (pow_le_pow_left₀ (unit_nonneg _) ?_ _)
    rw [sq]
    exact step_mul _ _

theorem up_pos (n : ℕ) : 0 < up n := by
  have h (m k : ℕ) (hm : Rule.S ≤ m) : Rule.S ≤ power k m := by
    induction k generalizing m with
    | zero => exact hm
    | succ k ih =>
      rw [power]
      exact ih _ ((Nat.le_div_iff_mul_le (by decide : 0 < Rule.S)).mpr (Nat.mul_le_mul hm hm))
  exact lt_of_lt_of_le (by decide : 0 < Rule.S) (h _ _ (Nat.le_add_right ..))

def square (n : ℕ) := ((n:ℝ)/10000)^2/2

theorem up_le (n : ℕ) : unit (up n) ≤ Real.exp (square n) := by
  have h : unit (Rule.S+stepSize n) ≤ Real.exp (square n / 2^120) := by
    have hx : (stepSize n:ℝ) * (200000000*2^120:ℝ) ≤ (Rule.S:ℝ) * (n:ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self (Rule.S*n^2) (200000000*2^120)
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [unit,div_le_iff₀ Rule.positive,Nat.cast_add,square]
    linarith only [hx]
  refine (powered _ _).trans ((pow_le_pow_left₀ (unit_nonneg _) h _).trans ?_)
  rw [←Real.exp_nat_mul]
  push_cast
  exact le_of_eq (by congr 1; ring)

theorem down_le (n : ℕ) : unit (down n) ≤ Real.exp (-square n) := by
  have h : unit (Rule.S-(stepSize n+1)) ≤ Real.exp (-square n / 2^120) := by
    by_cases hle : stepSize n+1 ≤ Rule.S
    · have hx : (Rule.S:ℝ) * (n:ℝ)^2 < (200000000*2^120:ℝ) * ↑(stepSize n+1:ℕ) := by
        exact_mod_cast Nat.lt_mul_div_succ (Rule.S*n^2) (by decide : 0 < 200000000*2^120)
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [unit,div_le_iff₀ Rule.positive,Nat.cast_sub hle,square]
      linarith only [hx]
    rw [unit,Nat.sub_eq_zero_of_le (le_of_not_ge hle),Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le
  refine (powered _ _).trans ((pow_le_pow_left₀ (unit_nonneg _) h _).trans ?_)
  rw [←Real.exp_nat_mul]
  push_cast
  exact le_of_eq (by congr 1; ring)

theorem normal (h : (y-x)^2 = ((n:ℝ)/10000)^2) :
    φ x y = unitFactor * Real.exp (-square n) := by
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,unitFactor,square,h,mul_one,neg_div]

theorem small_le (h : (y-x)^2 = ((n:ℝ)/10000)^2) : unit (small n) ≤ φ x y := by
  rw [normal h]
  obtain ⟨ha,hb,_⟩ := Rule.precise_constant
  exact (step_mul _ _).trans (mul_le_mul hb (down_le _) (unit_nonneg _) (ha.trans hb))

theorem le_large (h : (y-x)^2 = ((n:ℝ)/10000)^2) : φ x y ≤ unit (large n) := by
  have hp : (0:ℝ) < up n := by exact_mod_cast up_pos n
  have hu : unitFactor ≤ ((Rule.C:ℝ)+2)/Rule.S := by
    refine Rule.precise_constant.2.2.trans ?_
    unfold Rule.unitErr
    exact le_of_eq (by ring)
  have he : ((Rule.C:ℝ)+2)*Rule.S ≤ (up n:ℝ)*large n := by
    exact_mod_cast (Nat.lt_mul_div_succ ((Rule.C+2)*Rule.S) (up_pos n)).le
  rw [normal h,Real.exp_neg,←div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  refine (div_le_div_of_nonneg_left (by unfold Rule.S; positivity)
    (div_pos hp Rule.positive) (up_le n)).trans ?_
  unfold unit
  rw [div_div_div_cancel_right₀ Rule.positive.ne',div_le_div_iff₀ hp Rule.positive]
  exact he.trans_eq (mul_comm ..)

def dist (n m : ℕ) := (n-m)+(m-n)

theorem dist_sq (n m : ℕ) : ((n:ℝ)/10000-(m:ℝ)/10000)^2 =
    ((dist n m:ℝ)/10000)^2 := by
  unfold dist
  rcases le_total n m with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  ring

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/-! ### V14RayDensity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

theorem negative_le (c : ℕ) : units (startNeg c) ≤ Real.exp (-((c:ℝ)/2000)^2/50/(2^40)) := by
  let a := Estimate.scale*c^2/(200000000*2^40)+1
  by_cases he : a ≤ Estimate.scale
  · have h : (Estimate.scale:ℝ)*(c:ℝ)^2 < (200000000*2^40:ℝ)*(a:ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (Estimate.scale*c^2) (by decide : 0 < 200000000*2^40)
    apply le_trans _ (Real.add_one_le_exp _)
    change (((Estimate.scale-a:ℕ):ℝ)/(Estimate.scale:ℝ)) ≤ _
    rw [div_le_iff₀ scaled_pos,Nat.cast_sub he]
    linarith only [h]
  change (((Estimate.scale-a:ℕ):ℝ)/(Estimate.scale:ℝ)) ≤ _
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),Nat.cast_zero,zero_div]
  exact (Real.exp_pos _).le

theorem mass_le (n : ℕ) : units (mass n) ≤ Real.exp (-(center n)^2/50) := by
  refine (raise_le _ _).trans ((pow_le_pow_left₀ (div_nonneg (by positivity) scaled_pos.le)
    (negative_le (98801+2*n)) _).trans ?_)
  rw [←Real.exp_nat_mul]
  unfold Source.center Source.left
  push_cast
  apply Real.exp_le_exp.mpr
  exact le_of_eq (by ring)

theorem density_le (n : ℕ) :
    C / (5*10^42:ℝ) * mass n ≤ 0.001 * dens classical (center n) := by
  have hc : 398942280/10^9 ≤ unitFactor := by
    refine le_trans ?_ Rule.precise_constant.2.1
    norm_num [Rule.C,Rule.S]
  have hw := mul_le_mul hc (mass_le n) (by unfold units; positivity)
    (le_trans (by norm_num) hc)
  unfold units Estimate.scale at hw
  push_cast at hw
  rw [Debit.dens_eq (p:=classical) rfl]
  unfold C
  push_cast
  unfold unitFactor at hw
  linarith only [hw]

theorem price_le (hn : n < 5000) (ha : a ≤ x) (hb : b ≤ c) :
    ((wL n : ℝ) * a + wR n * b) / 1200000000 ≤ price (center n) x c := by
  have h1 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) (wL n))
  have h2 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (wR n))
  have h3 : 4*n ≤ 599802395 := by omega
  unfold Source.price Source.base Source.center Source.left
  unfold wL wR at *
  rw [Nat.cast_sub h3] at h2 ⊢
  push_cast at *
  linarith only [h1,h2]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end
end

/- Source module: V14RaySuccess -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem passes_far (i : Bool) : okFar i = true := by cases i <;> decide +kernel
theorem passes_last (i : Bool) : okLast i = true := by cases i <;> decide +kernel
theorem passes_false_0 : scan (fun n => okNear false (0+n)) 10 = true := by decide +kernel
theorem passes_false_1 : scan (fun n => okNear false (10+n)) 10 = true := by decide +kernel
theorem passes_false_2 : scan (fun n => okNear false (20+n)) 10 = true := by decide +kernel
theorem passes_false_3 : scan (fun n => okNear false (30+n)) 10 = true := by decide +kernel
theorem passes_false_4 : scan (fun n => okNear false (40+n)) 10 = true := by decide +kernel
theorem passes_false_5 : scan (fun n => okNear false (50+n)) 10 = true := by decide +kernel
theorem passes_false_6 : scan (fun n => okNear false (60+n)) 10 = true := by decide +kernel
theorem passes_false_7 : scan (fun n => okNear false (70+n)) 10 = true := by decide +kernel
theorem passes_false_8 : scan (fun n => okNear false (80+n)) 10 = true := by decide +kernel
theorem passes_true_0 : scan (fun n => okNear true (0+n)) 10 = true := by decide +kernel
theorem passes_true_1 : scan (fun n => okNear true (10+n)) 10 = true := by decide +kernel
theorem passes_true_2 : scan (fun n => okNear true (20+n)) 10 = true := by decide +kernel
theorem passes_true_3 : scan (fun n => okNear true (30+n)) 10 = true := by decide +kernel
theorem passes_true_4 : scan (fun n => okNear true (40+n)) 10 = true := by decide +kernel
theorem passes_true_5 : scan (fun n => okNear true (50+n)) 10 = true := by decide +kernel
theorem passes_true_6 : scan (fun n => okNear true (60+n)) 10 = true := by decide +kernel
theorem passes_true_7 : scan (fun n => okNear true (70+n)) 10 = true := by decide +kernel
theorem passes_true_8 : scan (fun n => okNear true (80+n)) 10 = true := by decide +kernel

theorem passes_near (i : Bool) {j : ℕ} (hj : j < 90) : okNear i j = true := by
  let k := j/10
  have hk : k < 9 := by unfold k; omega
  have he : scan (fun n => okNear i (10*k+n)) 10 = true := by
    cases i
    · match k with
      | 0 => exact passes_false_0
      | 1 => exact passes_false_1
      | 2 => exact passes_false_2
      | 3 => exact passes_false_3
      | 4 => exact passes_false_4
      | 5 => exact passes_false_5
      | 6 => exact passes_false_6
      | 7 => exact passes_false_7
      | 8 => exact passes_false_8
      | k+9 => omega
    · match k with
      | 0 => exact passes_true_0
      | 1 => exact passes_true_1
      | 2 => exact passes_true_2
      | 3 => exact passes_true_3
      | 4 => exact passes_true_4
      | 5 => exact passes_true_5
      | 6 => exact passes_true_6
      | 7 => exact passes_true_7
      | 8 => exact passes_true_8
      | k+9 => omega
  have hh := scan_elim he (show j%10 < 10 by omega)
  change okNear i (10*k+j%10) = true at hh
  rwa [show 10*k+j%10=j by unfold k; omega] at hh
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end

/- Source module: V14BridgeAreaIntegrate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}

def lowerCell (j : Bin) (p q : Scores) (n : ℕ) :=
  integralBound (center n) (nodePrice j p q n (left n)) (nodePrice j p q n (left (n+1)))

theorem one_bin (j : Bin) (p q : Scores) (hn : n < 6000)
    (hi : IntervalIntegrable (weighted j p q) volume (left n) (left (n+1))) :
    lowerCell j p q n ≤ ∫ x in left n..left (n+1), weighted j p q x := by
  have hn' : (n:ℝ) < 6000 := by exact_mod_cast hn
  have hc : center n ∈ Icc (49:ℝ) 56 := by
    simp only [center,left,mem_Icc]
    constructor <;> linarith only [hn',Nat.cast_nonneg (α:=ℝ) n]
  have he : left n ≤ left (n+1) := by rw [step];linarith
  let u := nodePrice j p q n (left n)
  let v := nodePrice j p q n (left (n+1))
  have hd : 0 ≤ dens classical (center n) := gaussianPDFReal_nonneg ..
  have hb : 0 ≤ ∫ x in left n..left (n+1), weighted j p q x :=
    intervalIntegral.integral_nonneg he (fun x _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (payment_nonneg j p q x))
  change 0.001 * dens classical (center n) * max 0 (price (center n) u v) ≤ _
  rw [mul_max_of_nonneg _ _ (mul_nonneg (by norm_num) hd),mul_zero]
  refine max_le hb ?_
  rw [mul_comm (0.001:ℝ),mul_assoc,← prim_price,←intervalIntegral.integral_const_mul,
    show center n-0.0005 = left n by unfold center;ring,
    show center n+0.0005 = left (n+1) by rw [step];unfold center;ring]
  have ht : Continuous (fun x => dens classical (center n) *
      (slope (center n) x * line u v (center n) x)) := by unfold slope line;fun_prop
  rw [intervalIntegral.integral_of_le he,intervalIntegral.integral_of_le he,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_mono_on
    (((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp
      (ht.intervalIntegrable ..)).mono_set Ioo_subset_Icc_self)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hi).mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo
  intro x hx
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (below j p q hn hx)
    (mul_nonneg hd (slope_positive hc (near_center hx)))).trans
      (mul_le_mul_of_nonneg_right (density_line (near_center hx)) (payment_nonneg j p q x))
end Wits.Gaussian.V14.RayProof.Midpoint.Source
end
end

/- Source module: V14RayCell -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

def unitPay : ℝ := C / (10^33 * (D:ℝ))
def smaller (p q : Row) (n r : ℕ) := min (val p n r) (val q n r)

theorem single (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1) {p' q' : Row}
    (ha : ∀ r ≤ 1, blend t (smaller p q n r) (smaller p' q' n r) / 2500000000 ≤
      nodePrice j (scoreLow i) (scoreHigh i j) n (left (n+r))) :
    unitPay * blend t (pair p q n) (pair p' q' n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have h₀ := ha 0 (by decide)
  have h₁ := ha 1 le_rfl
  have hp := price_le hn h₀ h₁
  have hnn (r : ℕ) : 0 ≤ blend t (smaller p q n r) (smaller p' q' n r) / 2500000000 := by
    have ha := ht.1
    have hb := sub_nonneg.mpr ht.2
    unfold blend
    positivity
  refine le_trans ?_ (mul_le_mul (density_le n) (hp.trans (le_max_right 0 _))
    (div_nonneg (add_nonneg (mul_nonneg (by positivity) (hnn 0))
      (mul_nonneg (by positivity) (hnn 1))) (by norm_num)) ?_)
  · unfold unitPay D pair blend smaller C
    push_cast
    exact le_of_eq (by ring)
  exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg ..)

theorem plain {p' : Row} (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : ∀ r ≤ 1, blend t (val p n r) (val p' n r) / 2500000000 ≤
      nodePrice j (scoreLow i) (scoreHigh i j) n (left (n+r))) :
    unitPay * blend t (pair p p n) (pair p' p' n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  apply single hn ht
  simpa only [smaller,min_self] using ha

theorem both {p' q' : Row} (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : tracks (scoreLow i) n t p p') (hb : tracks (scoreHigh i j) n t q q') (hj : j.val < 1000) :
    unitPay * blend t (pair p q n) (pair p' q' n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  apply single hn ht
  intro r hr
  have h₀ := (div_le_div_of_nonneg_right (blend_mono ht
    (Nat.cast_le.mpr (min_le_left (val p n r) (val q n r)))
    (Nat.cast_le.mpr (min_le_left (val p' n r) (val q' n r)))) (by norm_num : (0:ℝ) ≤ 2500000000)).trans (ha r hr)
  have h₁ := (div_le_div_of_nonneg_right (blend_mono ht
    (Nat.cast_le.mpr (min_le_right (val p n r) (val q n r)))
    (Nat.cast_le.mpr (min_le_right (val p' n r) (val q' n r)))) (by norm_num : (0:ℝ) ≤ 2500000000)).trans (hb r hr)
  rw [nodePrice,if_pos hj]
  split_ifs
  · exact h₀
  · exact le_min h₀ h₁
  · exact h₁

theorem early_cell (h : Knots i) (hn : n < 5000) (hj : j.val < 90) :
    unitPay * blend (mix j) (act (L i) (H i (j.val/10)) j.val n)
      (act (L i) (H i (j.val/10+1)) j.val n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have ht := (mix_ok j).2.2.2.1
  have hb := tracks_early h hn hj
  have hj' : j.val < 1000 := by omega
  unfold act
  split_ifs with h₀ h₁
  · apply plain hn ht
    simp only [nodePrice,if_pos h₀]
    exact tracks_low h (by omega) _
  · exact both hn ht (tracks_low h (by omega) _) hb hj'
  · apply plain hn ht
    simp only [nodePrice,if_neg h₀,if_pos hj',if_neg h₁]
    exact hb

theorem mid_cell (h : Knots i) (hn : n < 5000) (hj : 90 ≤ j.val) (hk : j.val < 1000) :
    unitPay * mid (L i) (H i 9) n ≤ lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hb := tracks_late h hn hj
  rw [←blend_fix 0 ((mid (L i) (H i 9) n):ℝ)]
  unfold mid
  split_ifs with h₀
  · exact both hn ht (tracks_low h h₀ _) hb hk
  · apply plain hn ht
    simp only [nodePrice,if_neg (show ¬n < j.val by omega),if_pos hk,if_neg (show ¬n = j.val by omega)]
    exact hb

theorem last_cell (h : Knots i) (hn : n < 1000) (hj : j.val = 1000) :
    unitPay * pair (L i) (L i) n ≤ lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [←blend_fix 0 ((pair (L i) (L i) n):ℝ)]
  apply plain (by omega) ht
  simp only [nodePrice,if_pos (show n < j.val by omega)]
  exact tracks_low h hn _
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end

/- Source module: V14BridgeAreaSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}

/-- The total is a sum, without source or observation integrals.
    The summands depend on real numbers, including exponential values. -/
def total (i : Bool) (j : Bin) :=
  ∑ n ∈ Finset.range 6000, lowerCell j (scoreLow i) (scoreHigh i j) n

theorem area_bound (i : Bool) (j : Bin) : total i j ≤ area i j := by
  let F := weighted j (scoreLow i) (scoreHigh i j)
  have hi : IntegrableOn F (Ioc 49.4 55.4) := payment_int _ _ _
  have hm : Monotone left := fun _ _ h =>
    add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  have h₀ : left 0 = 49.4 := by norm_num [left]
  have h₁ : left 6000 = 55.4 := by norm_num [left]
  have hh : ∀ k < 6000, IntervalIntegrable F volume (left k) (left (k+1)) := by
    intro k hk
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hm k.le_succ)).mpr
    exact hi.mono_set (Ioc_subset_Ioc (h₀.ge.trans (hm (Nat.zero_le _))) ((hm hk).trans_eq h₁))
  have hs := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [h₀,h₁,intervalIntegral.integral_of_le (by norm_num : (49.4:ℝ) ≤ 55.4)] at hs
  rw [area,payment_eq]
  change total i j ≤ ∫ x in Ioc 49.4 55.4, F x
  rw [←hs]
  exact Finset.sum_le_sum (fun n hn =>
    one_bin j (scoreLow i) (scoreHigh i j) (Finset.mem_range.mp hn) (hh n (Finset.mem_range.mp hn)))

def FiniteTests := (∀ j, 2.1503250588e-23 ≤ total false j) ∧
  (∀ j, 2.1557988283e-23 ≤ total true j)

theorem guarantee (h : FiniteTests) : FloorTests :=
  ⟨fun j => (h.1 j).trans (area_bound _ _),fun j => (h.2 j).trans (area_bound _ _)⟩
end Wits.Gaussian.V14.RayProof.Midpoint.Source
end
end

/- Source module: V14RayFinite -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}
open Finset

theorem cutoff {N : ℕ} (hn : N ≤ 6000) (j : Bin) (i : Bool) :
    (∑ n ∈ range N, lowerCell j (scoreLow i) (scoreHigh i j) n) ≤ total i j := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono hn)
  intro n _ _
  exact mul_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg ..)) (le_max_left ..)

theorem fixed_le {x : ℕ} (h : target i * D ≤ C*x) :
    (target i:ℝ)/10^33 ≤ unitPay * x := by
  have he : (target i:ℝ)*D ≤ (C:ℝ)*x := by exact_mod_cast h
  have hd : (0:ℝ) < D := by norm_num [D]
  unfold unitPay
  field_simp
  linarith only [he]

theorem mix_le {x y : ℕ} (h : criterion i j.val (groupStart j) (groupStart j+10) x y = true) :
    (target i:ℝ)/10^33 ≤ unitPay * blend (mix j) x y := by
  obtain ⟨_,hab,_,hb,ha⟩ := block_k j
  unfold criterion at h
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true h)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab.le,Nat.cast_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_sub ha] at h₀
  have hp : 0 < (raw (groupStart j):ℝ)-raw (groupStart j+10) :=
    sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hd : (0:ℝ) < D := by norm_num [D]
  have hm : mix j = ((raw (groupStart j):ℝ)-raw j.val) /
      ((raw (groupStart j):ℝ)-raw (groupStart j+10)) := by
    unfold mix shareStart shareEnd amount
    rw [←sub_div,←sub_div,div_div_div_cancel_right₀ (by norm_num : (10:ℝ)^33 ≠ 0)]
  rw [hm,unitPay,blend]
  field_simp
  linarith only [h₀]

theorem before (h : Knots i) (hj : j.val < 90) :
    (target i:ℝ)/10^33 ≤ total i j := by
  have h₀ := passes_near i hj
  unfold okNear cost at h₀
  rw [near_eq,near_eq,tail_eq _ _ (show j.val/10 ≤ 9 by omega),
    tail_eq _ _ (show j.val/10+1 ≤ 9 by omega),←act_sum hj,←act_sum hj,←group_lt hj] at h₀
  refine (mix_le (j:=j) h₀).trans (le_trans ?_ (cutoff (by decide : 5000 ≤ 6000) j i))
  rw [Nat.cast_sum,Nat.cast_sum,blend,mul_sum,mul_sum,←sum_add_distrib,mul_sum]
  exact sum_le_sum fun n hn => early_cell h (mem_range.mp hn) hj

theorem between (h : Knots i) (hj : 90 ≤ j.val) (hk : j.val < 1000) :
    (target i:ℝ)/10^33 ≤ total i j := by
  have h₀ := passes_far i
  unfold okFar at h₀
  rw [decide_eq_true_eq,fold_eq] at h₀
  refine (fixed_le h₀).trans (le_trans ?_ (cutoff (by decide : 5000 ≤ 6000) j i))
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  have hx := mem_range.mp hn
  simp only [duo_eq hx]
  exact mid_cell h hx hj hk

theorem final_bin (h : Knots i) (hj : j.val = 1000) :
    (target i:ℝ)/10^33 ≤ total i j := by
  have h₀ := passes_last i
  unfold okLast at h₀
  rw [decide_eq_true_eq,fold_eq] at h₀
  refine (fixed_le h₀).trans (le_trans ?_ (cutoff (by decide : 1000 ≤ 6000) j i))
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  have hx := mem_range.mp hn
  rw [duo_eq (show n < 5000 by omega)]
  exact last_cell h hx hj

theorem total_bound (h : Knots i) (j : Bin) : (target i:ℝ)/10^33 ≤ total i j := by
  by_cases hj : j.val < 90
  · exact before h hj
  by_cases hk : j.val < 1000
  · exact between h (by omega) hk
  have hx : j.val < 1001 := j.isLt
  exact final_bin h (by omega)

theorem finite_of_knots (h : ∀ i, Knots i) : FiniteTests := by
  constructor
  · intro j
    apply le_trans _ (total_bound (h false) j)
    norm_num [target]
  · intro j
    apply le_trans _ (total_bound (h true) j)
    norm_num [target]

theorem floor_of_knots (h : ∀ i, Knots i) : FloorTests := guarantee (finite_of_knots h)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end

/- Source module: V14RayPeaks -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

def curved (p : Row) (k : ℕ) := decide (p (k+2)+p k ≤ 2*p (k+1)+5000)
def lowSafe (i : Bool) (k : ℕ) := decide (L i k+3725 ≤ 4*(4830+25*k)^2)
def highSafe (i : Bool) (m k : ℕ) := decide (H i m k+6825 ≤ 4*(5944-25*k)^2)
def highGood (i : Bool) (m : ℕ) := scan (highSafe i m) 201 && scan (curved (H i m)) 199

theorem low_ok (i : Bool) : (scan (lowSafe i) 41 && scan (curved (L i)) 39) = true := by
  cases i <;> decide +kernel
theorem high_ok (i : Bool) : scan (highGood i) 10 = true := by cases i <;> decide +kernel

def rises (p : Row) (v k : ℕ) := decide (9882500 + 5000*k + p k ≤ 200*v + p (k+1))
def peak (p : Row) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if rises p v k then k+1 else peak p v k

def request (p : Row) (v k : ℕ) :=
  reading p k - classical.k^2 * ((v:ℝ)/1000-knot k)^2

variable {v k m N : ℕ}

theorem peak_le (p : Row) (v N : ℕ) : peak p v N ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
    rw [peak]
    split_ifs <;> omega

theorem rises_iff : rises p v k = true ↔ request p v k ≤ request p v (k+1) := by
  rw [rises,decide_eq_true_eq]
  have he : 9882500 + 5000*k + p k ≤ 200*v + p (k+1) ↔
      (9882500:ℝ) + 5000*k + p k ≤ 200*v + p (k+1) := by norm_cast
  rw [he]
  unfold request reading knot
  rw [show classical.k=(1:ℝ)/5 from rfl,Nat.cast_add,Nat.cast_one]
  constructor <;> intro h <;> linarith only [h]

theorem to_peak (h : ∀ x, x+2 ≤ m+1 → curved p x = true) (hr : rises p v m = true)
    (hk : k ≤ m+1) : request p v k ≤ request p v (m+1) := by
  induction m with
  | zero =>
    interval_cases k
    · exact rises_iff.mp hr
    · exact le_rfl
  | succ m ih =>
    have ha : rises p v m = true := by
      have hh := h m le_rfl
      simp only [curved,rises,decide_eq_true_eq] at hh hr ⊢
      rw [show m+1+1=m+2 by omega] at hr
      omega
    by_cases hx : k ≤ m+1
    · exact (ih (fun x h₁ => h x (by omega)) ha hx).trans (rises_iff.mp hr)
    have he : k = m+1+1 := by omega
    rw [he]

theorem at_peak (h : ∀ x, x+2 ≤ N → curved p x = true) (hk : k ≤ N) (v : ℕ) :
    request p v k ≤ request p v (peak p v N) := by
  induction N generalizing k with
  | zero =>
    rw [show k = 0 by omega,peak]
  | succ N ih =>
    rw [peak]
    split_ifs with he
    · exact to_peak h he hk
    have hh := @ih N (fun x h₁ => h x (by omega)) le_rfl
    by_cases hx : k ≤ N
    · exact ih (fun x h₁ => h x (by omega)) hx
    have ha := not_le.mp (mt rises_iff.mpr he)
    rw [show k=N+1 by omega]
    exact ha.le.trans hh

theorem low_shape (i : Bool) (k : ℕ) (hk : k+2 ≤ 40) : curved (L i) k = true :=
  scan_elim (Bool.and_eq_true_iff.mp (low_ok i)).2 (by omega)

theorem high_shape (i : Bool) (hm : m ≤ 9) (k : ℕ) (hk : k+2 ≤ 200) : curved (H i m) k = true :=
  scan_elim (Bool.and_eq_true_iff.mp (scan_elim (high_ok i) (show m < 10 by omega))).2 (by omega)

theorem low_effort (i : Bool) (hk : k ≤ 40) (hv : x ≤ 44.57) :
    reading (L i) k + 0.000031 ≤ classical.k^2 * (x-knot k)^2 := by
  have he := scan_elim (Bool.and_eq_true_iff.mp (low_ok i)).1 (show k < 41 by omega)
  have h : (L i k:ℝ) + 3725 ≤ 4*(4830+25*(k:ℝ))^2 := by
    unfold lowSafe at he
    exact_mod_cast of_decide_eq_true he
  have hw : (44.57-knot k)^2 ≤ (x-knot k)^2 := by
    rw [sub_sq_comm,sub_sq_comm x]
    exact pow_le_pow_left₀ (by unfold knot; linarith only [Nat.cast_nonneg (α:=ℝ) k])
      (by linarith only [hv]) 2
  rw [show classical.k=(1:ℝ)/5 from rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
  unfold reading knot
  linarith only [h]

theorem high_effort (i : Bool) (hm : m ≤ 9) (hk : k ≤ 200) (hv : 55.344 ≤ x) :
    reading (H i m) k + 0.000062 ≤ classical.k^2 * (x-knot k)^2 := by
  have he := scan_elim (Bool.and_eq_true_iff.mp (scan_elim (high_ok i)
    (show m < 10 by omega))).1 (show k < 201 by omega)
  unfold highSafe at he
  have h := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true he)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 25*k ≤ 5944)] at h
  push_cast at h
  have hw : (55.344-knot k)^2 ≤ (x-knot k)^2 := by
    exact pow_le_pow_left₀ (by unfold knot; linarith only [show (k:ℝ) ≤ 200 by exact_mod_cast hk])
      (by linarith only [hv]) 2
  rw [show classical.k=(1:ℝ)/5 from rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
  unfold reading knot
  linarith only [h]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end

/- Source module: V14RayCalibration_M -/
@[expose] public section

/-! ### V14RayCalibration -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def coefA (i : Bool) : ℕ := if i then 33909249125 else 33803154331
def coefM (i : Bool) : ℕ := if i then 33932394370 else 34037294473
def coefB (i : Bool) : ℕ := if i then 10147340706 else 10193684806
def lowerLoc (i : Bool) : ℕ := if i then 446083 else 446058
def upperLoc (i : Bool) : ℕ := if i then 446090 else 446115
def meanH (i : Bool) : ℕ := if i then 446097 else 446124
def meanG (i : Bool) : ℕ := if i then 446120 else 446431

def coord (k : ℕ) : ℝ := (k:ℝ)/10000
def nearBase (k : ℕ) :=
  if k ≤ 470000 then 8037588000000 * small (dist k 358980) else 0
def lowerA (i : Bool) (k : ℕ) :=
  coefA i * min (small (dist k (lowerLoc i))) (small (dist (k-20) (upperLoc i)))
def upperM (i : Bool) (k : ℕ) := coefB i * coefM i * large (dist k (lowerLoc i))
def rawLow (i : Bool) (k : ℕ) :=
  10^13 * (1000 * nearBase k + lowerA i k) / (1000 * Rule.S)
def rawHigh (i : Bool) (k : ℕ) :=
  10^13 * (coefA i * small (dist k (lowerLoc i))) / (1000 * Rule.S)
def meanCode (i : Bool) (k : ℕ) :=
  if k < 445900 then
    let p := 10^13 * nearBase k
    meanH i * 10000 - ((meanH i-359600)*10000*p / (p + upperM i k))
  else if k ≤ 470000 then meanH i * 10000 else meanG i * 10000

theorem coord_l (i : Bool) : coord (lowerLoc i) = (rates i).l := by
  cases i <;> norm_num [coord,lowerLoc,rates]
theorem coord_u (i : Bool) : coord (upperLoc i) = (rates i).u := by
  cases i <;> norm_num [coord,upperLoc,rates]
theorem coord_h (i : Bool) : coord (meanH i) = (rates i).H := by
  cases i <;> norm_num [coord,meanH,rates]
theorem coord_g (i : Bool) : coord (meanG i) = (rates i).G := by
  cases i <;> norm_num [coord,meanG,rates]
theorem coefA_eq (i : Bool) : (coefA i:ℝ) = 10^26*(rates i).A := by
  cases i <;> norm_num [coefA,rates]
theorem coefMB_eq (i : Bool) :
    (coefB i:ℝ)*(coefM i:ℝ) = 10^36*((rates i).B*(rates i).M) := by
  cases i <;> norm_num [coefB,coefM,rates]

theorem u_mul (n k : ℕ) : unit (n*k) = n*unit k := by
  rw [unit,unit,Nat.cast_mul,mul_div_assoc]
theorem u_add (n k : ℕ) : unit (n+k) = unit n+unit k := by
  rw [unit,unit,unit,Nat.cast_add,add_div]

theorem move (k n : ℕ) : unit (small (dist k n)) ≤ φ (coord n) (coord k) :=
  small_le (dist_sq k n)

theorem near_le (k : ℕ) : unit (nearBase k) ≤ 10^23 * nearDensity (coord k) := by
  have he : coord k ≤ 47 ↔ k ≤ 470000 := by
    rw [coord,div_le_iff₀ (by norm_num : (0:ℝ) < 10000)]
    norm_num
  simp only [nearBase,nearDensity,he]
  split_ifs
  · have hh := move k 358980
    rw [show coord 358980=35.898 by norm_num [coord]] at hh
    rw [u_mul]
    push_cast
    linarith only [hh]
  norm_num [unit]

theorem lowerA_le (i : Bool) (hk : 20 ≤ k) :
    unit (lowerA i k) ≤
      10^26 * ((rates i).A * min (φ (rates i).l (coord k)) (φ (rates i).u (coord k-0.002))) := by
  have ho : coord (k-20) = coord k-0.002 := by
    unfold coord
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have h₀ := move k (lowerLoc i)
  have h₁ := move (k-20) (upperLoc i)
  rw [coord_l] at h₀
  rw [coord_u,ho] at h₁
  rw [lowerA,u_mul,←mul_assoc,←coefA_eq]
  refine mul_le_mul_of_nonneg_left (le_min (le_trans ?_ h₀) (le_trans ?_ h₁)) (by positivity)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) Rule.positive.le
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..)) Rule.positive.le

theorem upperM_le (i : Bool) (k : ℕ) :
    10^36 * farUpper (rates i) (coord k) ≤ unit (upperM i k) := by
  have h : φ (coord (lowerLoc i)) (coord k) ≤ unit (large (dist k (lowerLoc i))) :=
    le_large (dist_sq k (lowerLoc i))
  rw [coord_l] at h
  rw [upperM,u_mul,Nat.cast_mul,farUpper,←mul_assoc,←coefMB_eq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem rescale (n : ℕ) : ((10^13*n/(1000*Rule.S):ℕ):ℝ) ≤ 10^10 * unit n := by
  have h := div_lower (10^13*n) (1000*Rule.S)
  rw [unit,←mul_div_assoc,le_div_iff₀ Rule.positive]
  push_cast at *
  linarith only [h]

theorem low_bound (i : Bool) (hk : 20 ≤ k) :
    (rawLow i k:ℝ)/10^36 ≤ floor (rates i) (coord k) := by
  have h := rescale (1000*nearBase k+lowerA i k)
  rw [u_add,u_mul] at h
  rw [rawLow,div_le_iff₀ (by norm_num : (0:ℝ)<10^36),floor]
  push_cast at h
  linarith only [h,near_le k,lowerA_le i hk]

theorem high_bound (i : Bool) (k : ℕ) :
    (rawHigh i k:ℝ)/10^36 ≤ (highWindow i).density (coord k) := by
  have h := rescale (coefA i * small (dist k (lowerLoc i)))
  rw [u_mul] at h
  have he := move k (lowerLoc i)
  rw [coord_l] at he
  have ha := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (coefA i))
  rw [coefA_eq] at h ha
  change (rawHigh i k:ℝ)/10^36 ≤ (rates i).A * φ (rates i).l (coord k)
  rw [rawHigh,div_le_iff₀ (by norm_num : (0:ℝ)<10^36)]
  linarith only [h,ha]

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/-! ### V14RayHarmonic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
variable {p v z l h : ℕ}

def normalCode (d : ℕ) := 10^13 * small d / Rule.S
def harmCode (t p l : ℕ) := t*p/(p+(l*t+9999999999)/10000000000)
def entry (v z p l h : ℕ) :=
  harmCode (normalCode (dist z v)) p l * (10000*v-h)^2

theorem code_le (n : ℕ) : (normalCode n:ℝ)/10^13 ≤ unit (small n) := by
  have h := div_lower (10^13 * small n) Rule.S
  rw [unit,normalCode,div_le_div_iff₀ (by norm_num) Rule.positive]
  push_cast at *
  linarith only [h]

theorem cross (t p l : ℕ) : (harmCode t p l:ℝ) * ((p:ℝ)*10^10 + (l:ℝ)*t) ≤
    (t:ℝ)*p*10^10 := by
  have he := Nat.lt_mul_div_succ (l*t+9999999999) (by decide : 0 < 10000000000)
  have h : l*t ≤ (l*t+9999999999)/10000000000 * 10000000000 := by omega
  have h₁ : p*10000000000+l*t ≤ (p+(l*t+9999999999)/10000000000)*10000000000 := by
    rw [add_mul]
    exact Nat.add_le_add_left h _
  have h₂ := Nat.mul_le_mul_right 10000000000
    (Nat.div_mul_le_self (t*p) (p+(l*t+9999999999)/10000000000))
  rw [Nat.mul_assoc (_/_)] at h₂
  exact_mod_cast (Nat.mul_le_mul_left (harmCode t p l) h₁).trans h₂

theorem raw_le (k p l : ℕ) (hu : 0 < x) (hd : 0 < y)
    (ha : (k:ℝ)/10^13 ≤ x) (hb : (p:ℝ)/10^36 ≤ y) :
    (harmCode k p l:ℝ)/10^13 ≤ rate x y ((l:ℝ)/10^33) := by
  by_cases hp : p = 0
  · rw [hp]
    simp only [harmCode,mul_zero,Nat.zero_div,Nat.cast_zero,zero_div]
    exact (fraction hu hu hd (by positivity)).1
  have hh : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have ht : (harmCode k p l:ℝ)/10^13 ≤
      rate ((k:ℝ)/10^13) ((p:ℝ)/10^36) ((l:ℝ)/10^33) := by
    rw [rate,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [cross k p l]
  refine ht.trans (le_trans ?_ (b:=rate x ((p:ℝ)/10^36) ((l:ℝ)/10^33)) ?_)
  · rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ((p:ℝ)/10^36))]
  rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity : (0:ℝ) ≤ l/10^33) (sq_nonneg x))]

theorem entry_le (hy : 0 < y) (hb : (p:ℝ)/10^36 ≤ y) (hx : x ≤ (h:ℝ)/10^8) (l v z : ℕ) :
    (entry v z p l h:ℝ)/10^29 ≤
      rate (φ ((v:ℝ)/10000) ((z:ℝ)/10000)) y ((l:ℝ)/10^33) *
        (max 0 ((v:ℝ)/10000-x))^2 := by
  have he : (↑(10000*v-h:ℕ):ℝ)/10^8 ≤ max 0 ((v:ℝ)/10000-x) := by
    rcases le_total h (10000*v) with h₀|h₀
    · rw [Nat.cast_sub h₀]
      push_cast
      refine le_trans ?_ (le_max_right _ _)
      linarith only [hx]
    rw [Nat.sub_eq_zero_of_le h₀,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  have hp := raw_le _ p l (phi_pos ..) hy ((code_le _).trans (small_le (dist_sq z v))) hb
  refine le_trans ?_ (mul_le_mul hp (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _)
    (le_trans (by positivity) hp))
  unfold entry
  push_cast
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
end

/- Source module: V14RayMean -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

theorem scaled (a : ℝ) (b : ℝ) {p q : ℕ} (ha : 0 ≤ a) (hb : 0 < b)
    (h₁ : unit p ≤ 10^36*a) (h₂ : 10^36*b ≤ unit q) :
    (p:ℝ)/((p:ℝ)+q) ≤ a/(a+b) := by
  have hp := Nat.cast_nonneg (α:=ℝ) p
  have hq : 0 < (q:ℝ) := by
    have hx : 0 < unit q := lt_of_lt_of_le (by positivity) h₂
    rwa [unit,lt_div_iff₀ Rule.positive,zero_mul] at hx
  have h₃ := mul_le_mul_of_nonneg_right h₁ hb.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₅ : unit p * b ≤ a * unit q := by linarith only [h₃,h₄]
  unfold unit at h₅
  rw [div_mul_eq_mul_div,←mul_div_assoc] at h₅
  have h₆ := (div_le_div_iff_of_pos_right Rule.positive).mp h₅
  linarith only [h₆]

theorem lower_quotient (t p q : ℕ) (hq : 0 < (q:ℝ)) :
    ((t*p/(p+q):ℕ):ℝ) ≤ (t:ℝ) * ((p:ℝ)/((p:ℝ)+q)) := by
  have h := div_lower (t*p) (p+q)
  rw [Nat.cast_mul,Nat.cast_add] at h
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact h

theorem early_mean (i : Bool) (k : ℕ) :
    (↑((meanH i-359600)*10000*(10^13*nearBase k)/(10^13*nearBase k+upperM i k):ℕ):ℝ) ≤
      10^8 * (((rates i).H-35.96) * nearDensity (coord k) /
        (nearDensity (coord k)+farUpper (rates i) (coord k))) := by
  have ha := near_pos (coord k)
  have hb : 0 < farUpper (rates i) (coord k) :=
    mul_pos (mul_pos (rates_ok i).2.2.1 (rates_ok i).2.1) (phi_pos ..)
  have h₁ : unit (10^13*nearBase k) ≤ 10^36*nearDensity (coord k) := by
    rw [u_mul]
    push_cast
    linarith only [near_le k]
  have h₂ := upperM_le i k
  have hq : 0 < (upperM i k:ℝ) := by
    have hx : 0 < unit (upperM i k) := lt_of_lt_of_le (by positivity) h₂
    rwa [unit,lt_div_iff₀ Rule.positive,zero_mul] at hx
  refine (lower_quotient ((meanH i-359600)*10000) (10^13*nearBase k) _ hq).trans (le_trans (mul_le_mul_of_nonneg_left
    (scaled _ _ ha hb h₁ h₂) (Nat.cast_nonneg (α:=ℝ) ((meanH i-359600)*10000))) ?_)
  rw [show (↑((meanH i-359600)*10000:ℕ):ℝ) = 10^8*((rates i).H-35.96) by
    cases i <;> norm_num [meanH,rates]]
  exact le_of_eq (by ring)

theorem less_cut (k : ℕ) : coord k < 44.59 ↔ k < 445900 := by
  rw [coord,div_lt_iff₀ (by norm_num : (0:ℝ) < 10000)]
  norm_num

theorem le_cut (k : ℕ) : coord k ≤ 47 ↔ k ≤ 470000 := by
  rw [coord,div_le_iff₀ (by norm_num : (0:ℝ) < 10000)]
  norm_num

theorem mean_bound (i : Bool) (k : ℕ) :
    upperMean (rates i) (coord k) ≤ (meanCode i k:ℝ)/10^8 := by
  have ht : 10^8 * (rates i).H = (↑(meanH i*10000:ℕ):ℝ) := by
    cases i <;> norm_num [rates,meanH]
  have hg : 10^8 * (rates i).G = (↑(meanG i*10000:ℕ):ℝ) := by
    cases i <;> norm_num [rates,meanG]
  simp only [upperMean,meanCode,less_cut,le_cut]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<10^8)]
  split_ifs with h₀ h₁
  ·
    have h₃ := early_mean i k
    have h₄ (a b : ℕ) : (a:ℝ)-(b:ℝ) ≤ ↑(a-b:ℕ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show a ≤ a-b+b by omega)
    refine le_trans ?_ (h₄ _ _)
    linarith only [ht,h₃]
  · linarith only [ht]
  linarith only [hg]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayBills -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}
open Allocation

def lowBill (i : Bool) (n : ℕ) :=
  bill 38 0.002 7500 (lowTerm i shareAll (node 44.49 n))
def highBill (i : Bool) (m n : ℕ) :=
  0.99987 * bill 47 0.01 600 (highTerm i (amount (10*m)) (node 49.5 n))

def Bills (i : Bool) :=
  (∀ n, 81 ≤ n → n < 5011 →
    request (L i) (44490+n) (peak (L i) (44490+n) 40) + 0.000031 ≤ lowBill i n) ∧
  (∀ m ≤ 9, ∀ n < 5844,
    request (H i m) (49500+n) (peak (H i m) (49500+n) 200) + 0.000062 ≤ highBill i m n)

variable {m k : ℕ}

theorem positive_low (i : Bool) (n : ℕ) : 0 ≤ lowBill i n := by
  unfold lowBill bill
  apply Finset.sum_nonneg
  intro k _
  unfold lowTerm
  exact mul_nonneg (mul_nonneg (by norm_num)
    (harm_pos (fun _ => floor_positive i _) (by norm_num [shareAll]) _ _).le)
    (sq_nonneg _)

theorem positive_high (i : Bool) (m n : ℕ) : 0 ≤ highBill i m n := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg ?_)
  intro k _
  unfold highTerm
  exact mul_nonneg (mul_nonneg (by norm_num)
    (harm_pos (D:=(highWindow i).density) (fun _ => mul_pos (rates_ok i).1 (phi_pos ..))
      (by unfold amount; positivity) _ _).le) (sq_nonneg _)

theorem node_low (n : ℕ) : (((44490+n:ℕ):ℝ)/1000) = node 44.49 n := by
  unfold node
  push_cast
  ring

theorem node_high (n : ℕ) : (((49500+n:ℕ):ℝ)/1000) = node 49.5 n := by
  unfold node
  push_cast
  ring

theorem low_owed (h : Bills i) (hk : k ≤ 40) (hn : n < 5011) :
    reading (L i) k + 0.000031 ≤ lowQuote i shareAll (knot k) (node 44.49 n) := by
  change reading (L i) k + 0.000031 ≤ classical.k^2*(node 44.49 n-knot k)^2 + lowBill i n
  by_cases hx : 81 ≤ n
  · have hp := (at_peak (low_shape i) hk (44490+n))
    have hs := h.1 n hx hn
    unfold request at hp hs
    rw [node_low] at hp hs
    linarith only [hp,hs]
  have hv : node 44.49 n ≤ 44.57 := by
    unfold node
    linarith only [show (n:ℝ) ≤ 80 by exact_mod_cast (show n ≤ 80 by omega)]
  exact (low_effort i hk hv).trans (le_add_of_nonneg_right (positive_low ..))

theorem high_owed (h : Bills i) (hm : m ≤ 9) (hk : k ≤ 200) (n : ℕ) :
    reading (H i m) k + 0.000062 ≤ high i (10*m) (knot k) (node 49.5 n) := by
  change reading (H i m) k + 0.000062 ≤ classical.k^2*(node 49.5 n-knot k)^2 + highBill i m n
  by_cases hx : n < 5844
  · have hp := at_peak (high_shape i hm) hk (49500+n)
    have hs := h.2 m hm n hx
    unfold request at hp hs
    rw [node_high] at hp hs
    linarith only [hp,hs]
  have hv : 55.344 ≤ node 49.5 n := by
    unfold node
    linarith only [show (5844:ℝ) ≤ n by exact_mod_cast (show 5844 ≤ n by omega)]
  exact (high_effort i hm hk hv).trans (le_add_of_nonneg_right (positive_high ..))

theorem knots_of_bills (h : Bills i) : Knots i := by
  constructor
  · intro k hk
    rw [scoreLow]
    refine le_min (le_trans (by linarith only : reading (L i) k ≤ reading (L i) k+0.000031)
      (low_effort i hk (by norm_num))) ?_
    rw [le_sub_iff_add_le]
    exact Finset.le_inf' _ _ fun n hn => low_owed h hk (Finset.mem_range.mp hn)
  intro m hm k hk
  rw [anchor,le_sub_iff_add_le]
  exact le_min (high_effort i hm hk (by norm_num))
    (Finset.le_inf' _ _ fun n _ => high_owed h hm hk n)

theorem bills_of_knots (h : Knots i) : Bills i := by
  constructor
  · intro n _ hn
    let k := peak (L i) (44490+n) 40
    have hk := h.1 k (peak_le ..)
    rw [scoreLow] at hk
    have hp := (le_sub_iff_add_le.mp (hk.trans (min_le_right ..))).trans
      (minimize (by decide : 0<5011) (fun b => lowQuote i shareAll (knot k) (node 44.49 b)) hn)
    change reading (L i) k + 0.000031 ≤ classical.k^2*(node 44.49 n-knot k)^2 + lowBill i n at hp
    change request (L i) (44490+n) k + 0.000031 ≤ lowBill i n
    rw [request,node_low]
    linarith only [hp]
  intro m hm n hn
  let k := peak (H i m) (49500+n) 200
  have hk := h.2 m hm k (peak_le ..)
  have hp := hk
  have ha := anchor_le i (10*m) k n (by omega)
  change anchor i (10*m) k + 0.000062 ≤ classical.k^2*(node 49.5 n-knot k)^2 + highBill i m n at ha
  change request (H i m) (49500+n) k + 0.000062 ≤ highBill i m n
  rw [request,node_high]
  linarith only [ha,hp]

theorem bills_iff_knots (i : Bool) : Bills i ↔ Knots i := ⟨knots_of_bills,bills_of_knots⟩

end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end

/- Source module: V14RayObserver -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def lowPart (i : Bool) (n k : ℕ) :=
  entry (444900+10*n) (380010+20*k) (rawLow i (380020+20*k))
    63541143410104 (meanCode i (380020+20*k))
def highPart (i : Bool) (m n k : ℕ) :=
  entry (495000+10*n) (470050+100*k) (rawHigh i (470050+100*k))
    (raw (10*m)) (meanG i*10000)
def lowInt (i : Bool) (n : ℕ) := fold (lowPart i n) 7500
def highInt (i : Bool) (m n : ℕ) := fold (highPart i m n) 600

theorem charge_low (i : Bool) (n k : ℕ) :
    0.002*0.99992 * ((lowPart i n k:ℝ)/10^29) ≤
      lowTerm i shareAll (node 44.49 n) (mesh 38 0.002 (k+1)) := by
  have h := entry_le (floor_positive i (coord (380020+20*k)))
    (low_bound i (by omega)) (mean_bound i (380020+20*k))
    63541143410104 (444900+10*n) (380010+20*k)
  have he : ((↑(444900+10*n:ℕ):ℝ)/10000) = node 44.49 n := by
    unfold node
    push_cast
    ring
  have hz : coord (380020+20*k) = mesh 38 0.002 (k+1) := by
    unfold coord mesh
    push_cast
    ring
  have hg : (↑(380010+20*k:ℕ):ℝ)/10000 = mesh 38 0.002 (k+1)-0.001 := by
    unfold mesh
    push_cast
    ring
  rw [he,hz,hg] at h
  conv_rhs => rw [lowTerm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem charge_high (i : Bool) (m n k : ℕ) :
    0.01*0.99930 * ((highPart i m n k:ℝ)/10^29) ≤
      highTerm i (amount (10*m)) (node 49.5 n) (mesh 47 0.01 (k+1)) := by
  have hx : (rates i).G ≤ ((↑(meanG i*10000:ℕ):ℝ)/10^8) := by
    cases i <;> norm_num [rates,meanG]
  have hb := high_bound i (470050+100*k)
  have h := entry_le (y:=(highWindow i).density (coord (470050+100*k)))
    (mul_pos (rates_ok i).1 (phi_pos ..)) hb hx (raw (10*m)) (495000+10*n) (470050+100*k)
  have he : ((↑(495000+10*n:ℕ):ℝ)/10000) = node 49.5 n := by
    unfold node
    push_cast
    ring
  have hz : coord (470050+100*k) = mesh 47 0.01 (k+1)-0.005 := by
    unfold coord mesh
    push_cast
    ring
  rw [he,show (↑(470050+100*k:ℕ):ℝ)/10000 = mesh 47 0.01 (k+1)-0.005 from hz,hz] at h
  conv_rhs => rw [highTerm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem cost_low (i : Bool) (n : ℕ) :
    0.002*0.99992 * ((lowInt i n:ℝ)/10^29) ≤ lowBill i n := by
  rw [lowInt,fold_eq,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => charge_low i n k

theorem cost_high (i : Bool) (m n : ℕ) :
    0.99987*(0.01*0.99930 * ((highInt i m n:ℝ)/10^29)) ≤ highBill i m n := by
  rw [highInt,fold_eq,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => charge_high i m n k) (by norm_num)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayQuick -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Reference
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
def squareOnce (n : ℕ) := Nat.div (Nat.mul n n) 107839786668602559178668060348078522694548577690162289924414440996864
def squareTen (n : ℕ) := squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (n))))))))))
def squareFull (n : ℕ) := squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (n))))))))))))
def smallQuick (n : ℕ) := Rule.C * squareFull (Rule.S-(stepSize n+1)) / Rule.S
def normalQuick (d : ℕ) := 10^13 * smallQuick d / Rule.S
def highQuick (i : Bool) (k : ℕ) :=
  10^13 * (coefA i * smallQuick (dist k (lowerLoc i))) / (1000 * Rule.S)
def partQuick (i : Bool) (m n k : ℕ) :=
  harmCode (normalQuick (dist (470050+100*k) (495000+10*n)))
    (highQuick i (470050+100*k)) (raw (10*m)) * (10000*(495000+10*n)-meanG i*10000)^2
def totalQuick (i : Bool) (m n : ℕ) := fold (partQuick i m n) 600

theorem squareFull_eq (n : ℕ) : squareFull n = power 120 n := by rfl
theorem smallQuick_eq (n : ℕ) : smallQuick n = small n := by
  rw [smallQuick,squareFull_eq,small,down]

theorem totalQuick_eq (i : Bool) (m n : ℕ) : totalQuick i m n = highInt i m n := by
  rw [totalQuick,highInt]
  apply congrArg (fun f => fold f 600)
  funext k
  simp only [partQuick,normalQuick,highQuick,smallQuick_eq,highPart,entry,rawHigh,normalCode]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
