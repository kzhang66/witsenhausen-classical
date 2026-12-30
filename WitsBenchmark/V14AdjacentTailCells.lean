/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoPackedSource_T
public import WitsBenchmark.V14GeoTableRows



public import WitsBenchmark.V14OuterExcess

/- Source module: V14GeoCharges -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def smallDens (n : ℕ) := bellLower (500*n)
def minDensity (i j n : ℕ) :=
  min (natDown (prec*smallDens (4*i+j+4*n)) (5*qUpper40 (4*i+j)))
    (natDown (prec*smallDens (r40 i j+4*n)) (5*qUpper40 (r40 i j)))

theorem small_dens (hp : p.σ=5) (m : ℕ) :
    (smallDens m:ℝ) ≤ 5*prec*dens p ((m:ℝ)/40) := by
  have ht := (bell_bounds (500*m)).1
  rw [show 500*m=10*(50*m) by ring,← source_height hp,
    show ((50*m:ℕ):ℝ)/2000 = (m:ℝ)/40 by push_cast;ring] at ht
  unfold smallDens
  rw [show 500*m=10*(50*m) by ring]
  linarith only [ht]

theorem lower_dens (hp : p.σ=5) (hQ : TailOK) (hm : m ≤ 624) (n : ℕ) :
    (natDown (prec*smallDens (m+4*n)) (5*qUpper40 m):ℝ) ≤
      (prec:ℝ)*(dens p (sourceKnot ((m:ℝ)/40) n)/tail p ((m:ℝ)/40)) := by
  have hr := (source_box hp hQ hm).2
  have hn : 0 < qUpper40 m := by unfold qUpper40;omega
  apply le_trans (down_ratio _ _ (by positivity))
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_assoc,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ precision_pos.le
  rw [div_le_div_iff₀ (by positivity) (tpos p _)]
  have ht := small_dens hp (m+4*n)
  rw [show ((m+4*n:ℕ):ℝ)/40 = sourceKnot ((m:ℝ)/40) n by unfold sourceKnot;push_cast;ring] at ht
  linarith only [mul_le_mul_of_nonneg_right ht (tpos p ((m:ℝ)/40)).le,
    mul_le_mul_of_nonneg_right hr
      (show 0 ≤ dens p (sourceKnot ((m:ℝ)/40) n) from gaussianPDFReal_nonneg ..)]

theorem min_density (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167) (n : ℕ) :
    (minDensity i j n:ℝ) ≤ (prec:ℝ)*minRatio p (rLeft i j) (rRight i j) n := by
  have h1 := lower_dens hp hQ (by omega : 4*i+j ≤ 624) n
  have h2 := lower_dens hp hQ (cap40 hi hj) n
  rw [show ((4*i+j:ℕ):ℝ)/40 = rLeft i j by unfold rLeft;push_cast;ring] at h1
  rw [r40_eq] at h2
  rw [minDensity,Nat.cast_min,minRatio,mul_min_of_nonneg _ _ precision_pos.le]
  exact min_le_min h1 h2

def cSquare (n : ℕ) := (18973665*42-20000000*n)^2
def fSquare (j n : ℕ) := 22500000000000*(332-(j+1)-4*n)^2
def sourceAdjust (n : ℕ) := if n=0 then 977 else if n=80 then 1000 else 2000

theorem c_lower (n : ℕ) : (cSquare n:ℝ) ≤ 10^18*cutValues n := by
  have he : (0.18973665:ℝ) ≤ sqrt 0.036 := by apply Real.le_sqrt_of_sq_le;norm_num
  unfold cSquare cutValues
  rw [Nat.cast_pow,show (10:ℝ)^18 = (10^9:ℝ)^2 by norm_num,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rcases le_total (20000000*n) (18973665*42) with h|h
  · rw [Nat.cast_sub h]
    push_cast
    linarith only [he,le_max_left (sqrt 0.036*4.2-0.2*((n:ℝ)*0.1)) 0]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (le_max_right _ _)

theorem f_lower (j n : ℕ) : (fSquare j n:ℝ) ≤ 10^18*farValues j n := by
  unfold fSquare farValues
  rw [Nat.cast_mul,Nat.cast_pow,Nat.sub_sub]
  rcases le_total (j+1+4*n) 332 with h|h
  · rw [Nat.cast_sub h]
    have ht : (j:ℝ)+1+4*n ≤ 332 := by exact_mod_cast h
    rw [max_eq_left (by linarith)]
    push_cast
    exact le_of_eq (by ring)
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_pow (by norm_num),mul_zero]
  positivity

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoHatCode -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def priceKnot (i j : ℕ) (F : ℕ → ℕ) (n : ℕ) :=
  sourceAdjust n * minDensity i j n * F n

def tableBase : ℕ := 100*prec
theorem tableBase_pos : 0 < (tableBase:ℝ) := by unfold tableBase; rw [Nat.cast_mul]; have := precision_pos; positivity

def tableTop (i j : ℕ) (F : ℕ → ℕ) :=
  let pay := priceKnot i j F
  pay 0 + serial (fun n => pay (n+1)) 79 + pay 80

def sumMoney (i j : ℕ) (F : ℕ → ℕ) :=
  natDown (29999*100*tableTop i j F) (2000*300000*10^18)

def realPrice (p : Parameters) (i j : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  f n * (fullWeight*((sourceAdjust n:ℝ)/2000)*minRatio p (rLeft i j) (rRight i j) n)

theorem real_total (p : Parameters) (i j : ℕ) (f : ℕ → ℝ) :
    let b := realPrice p i j f
    b 0 + (∑ n ∈ Finset.range 79, b (n+1)) + b 80 =
      lowerTable p (rLeft i j) (rRight i j) f+0.0001 := by
  dsimp only
  rw [lowerTable,sub_add_cancel]
  have h0 : (sourceAdjust 0:ℝ)/2000 = 0.977/2 := by norm_num [sourceAdjust]
  have h1 : (sourceAdjust 80:ℝ)/2000 = 1/2 := by norm_num [sourceAdjust]
  have he : (∑ n ∈ Finset.range 79, realPrice p i j f (n+1)) =
      ∑ n ∈ Finset.range 79, f (n+1)*(fullWeight*minRatio p (rLeft i j) (rRight i j) (n+1)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have h : (sourceAdjust (n+1):ℝ)/2000 = 1 := by
      have := Finset.mem_range.mp hn
      norm_num [sourceAdjust,show n+1 ≠ 80 by omega]
    rw [realPrice,h,mul_one]
  rw [he,realPrice,realPrice,h0,h1,← mul_div_assoc fullWeight 1 2,mul_one]

theorem price_one (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (h : (F n:ℝ) ≤ 10^18*f n) :
    29999*100*(priceKnot i j F n:ℝ) ≤
      2000*300000*10^18*(tableBase:ℝ)*realPrice p i j f n := by
  have ht := min_density hp hQ hi hj n
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_mul ht h (Nat.cast_nonneg (F n)) ((Nat.cast_nonneg _).trans ht))
    (Nat.cast_nonneg (α:=ℝ) (sourceAdjust n))
  unfold priceKnot realPrice tableBase fullWeight
  push_cast
  linarith only [hs]

theorem sum_money (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (h : ∀ n ≤ 80, (F n:ℝ) ≤ 10^18*f n) :
    (sumMoney i j F:ℝ) ≤ (tableBase:ℝ)*(lowerTable p (rLeft i j) (rRight i j) f+0.0001) := by
  have ht := add_le_add (add_le_add
    (price_one hp hQ hi hj (h 0 (by decide))) (Finset.sum_le_sum
      (s:=Finset.range 79) (fun n hn => price_one hp hQ hi hj (h (n+1)
        (le_trans (Finset.mem_range.mp hn) (by decide)))))) (price_one hp hQ hi hj (h 80 le_rfl))
  rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add,← mul_add,← mul_add,← mul_add,
    show realPrice p i j f 0 + (∑ n ∈ Finset.range 79, realPrice p i j f (n+1)) +
      realPrice p i j f 80 = _ from real_total p i j f] at ht
  rw [sumMoney]
  apply le_trans (down_ratio _ _ (by decide))
  rw [tableTop,serial_sum,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [ht]

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoFeeDigits -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def low2000 (n : ℕ) := (leftQ (10*n)).toNat
def up2000 (n : ℕ) := (rightQ (10*n)).toNat

theorem perturbed_tail (hp : p.σ=5) (n : ℕ) :
    (low2000 n:ℝ) ≤ (prec:ℝ)*tail p ((n:ℝ)/2000) ∧
      (prec:ℝ)*tail p ((n:ℝ)/2000) ≤ up2000 n := by
  have h0 := mul_nonneg precision_pos.le (tpos p ((n:ℝ)/2000)).le
  rw [source_tail hp] at h0 ⊢
  obtain ⟨hl,hu⟩ := Q_right (10*n)
  rw [TableBound.P,Int.cast_natCast] at hl hu
  unfold low2000 up2000
  constructor
  · by_cases h : 0 ≤ leftQ (10*n)
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
      exact hl
    rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
    exact h0
  have h : 0 ≤ rightQ (10*n) := by exact_mod_cast h0.trans hu
  exact hu.trans_eq (by exact_mod_cast (Int.toNat_of_nonneg h).symm)

theorem perturbed_dens (hp : p.σ=5) (n : ℕ) :
    (bellLower (10*n):ℝ) ≤ 5*prec*dens p ((n:ℝ)/2000) ∧
    5*prec*dens p ((n:ℝ)/2000) ≤ bellUpper (10*n) := by
  rw [mul_comm 5,mul_assoc,source_height hp]
  exact bell_bounds _

theorem sub_ceil (i j : ℕ) : (i:ℝ)-j ≤ ((i-j:ℕ):ℝ) := by
  rcases le_total j i with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact sub_nonpos.mpr (Nat.cast_le.mpr h)

def sqScaled (n : ℕ) := 100000000+n*n
def feeR (w : ℕ) := sqScaled w*up2000 w - 10000*w*bellLower (10*w)
def feeL (h w : ℕ) :=
  sqScaled w*(qUpper40 h-low2000 w) + 10000*w*bellUpper (10*w) -
    10000*(2*w-50*h)*smallDens h

theorem charge_r (hp : p.σ=5) (hw : a+b=(n:ℝ)/2000) :
    4000000*prec*(tail p a * rightEffort p a b) ≤ (feeR n:ℝ) := by
  have ht := mul_le_mul_of_nonneg_left (perturbed_tail hp n).2
    (show 0 ≤ (100000000:ℝ)+n*n by positivity)
  have hd := mul_le_mul_of_nonneg_left (perturbed_dens hp n).1
    (Nat.cast_nonneg (α:=ℝ) n)
  rw [rightEffort,mul_div_cancel₀ _ (tpos p _).ne',hw,feeR]
  apply le_trans _ (sub_ceil _ _)
  unfold sqScaled
  push_cast
  linarith only [ht,hd]

theorem charge_l (hp : p.σ=5) (hQ : TailOK) (hm : m ≤ 624)
    (hw : (m:ℝ)/40+b=(n:ℝ)/2000) (hb : 50*m ≤ 2*n) :
    4000000*prec*(tail p ((m:ℝ)/40) * leftEffort p ((m:ℝ)/40) b) ≤ (feeL m n:ℝ) := by
  let a := (m:ℝ)/40
  have h0 : (50:ℝ)*m ≤ 2*n := by exact_mod_cast hb
  have ht := sub_le_sub (source_box hp hQ hm).2 (perturbed_tail hp n).1
  have h1 := mul_le_mul_of_nonneg_left (ht.trans (sub_ceil _ _))
    (show 0 ≤ (100000000:ℝ)+n*n by positivity)
  have h2 := mul_le_mul_of_nonneg_left (perturbed_dens hp n).2
    (Nat.cast_nonneg (α:=ℝ) n)
  have h3 := mul_le_mul_of_nonneg_left (small_dens hp m) (sub_nonneg.mpr h0)
  have hv : tail p a * leftEffort p a b =
      (25+(a+b)^2)*(tail p a-tail p (a+b)) +
      25*(a+b)*dens p (a+b) - 25*(2*(a+b)-a)*dens p a := by
    unfold leftEffort rightEffort
    dsimp only
    field_simp [(tpos p a).ne']
    ring
  change 4000000*prec*(tail p a*leftEffort p a b) ≤ _
  rw [hv,feeL]
  apply le_trans _ (sub_ceil _ _)
  unfold sqScaled a
  rw [hw]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hb,Nat.cast_ofNat]
  linarith only [h1,h2,h3]

def priceEffort (h w : ℕ) := natUp (tableBase*w) (100000000*qLower40 h)

theorem round_charge (hp : p.σ=5) (hQ : TailOK) (hm : m ≤ 624)
    (hf : 4000000*prec*(tail p ((m:ℝ)/40)*x) ≤ (n:ℝ)) :
    tableBase*(0.04*x) ≤ (priceEffort m n:ℝ) := by
  have hh := (tail_bitmap hQ hm).1
  have hu := up_bound (tableBase*n) (by positivity : 0 < 100000000*qLower40 m)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hu
  have hv := mul_le_mul_of_nonneg_left (source_box hp hQ hm).1
    (Nat.cast_nonneg (α:=ℝ) (priceEffort m n))
  have he := mul_le_mul_of_nonneg_left hf tableBase_pos.le
  apply le_of_mul_le_mul_left _ (mul_pos precision_pos (tpos p ((m:ℝ)/40)))
  unfold priceEffort at *
  linarith only [he,hu,hv]

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14AdjacentTailData -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Geo TableBound

def ratioTest (u v k n : ℕ) := n * up2000 v < k * low2000 u

theorem ratio_test (hp : p.σ=5) {i j k n : ℕ} (hn : 0 < n) (h : ratioTest i j k n) :
    tail p ((j:ℝ)/2000)/tail p ((i:ℝ)/2000) < (k:ℝ)/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (n:ℝ)*up2000 j < (k:ℝ)*low2000 i := by
    unfold ratioTest at h
    exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left (perturbed_tail hp j).2 hn'.le
  have h2 := mul_le_mul_of_nonneg_left (perturbed_tail hp i).1 (Nat.cast_nonneg k)
  rw [div_lt_div_iff₀ (tpos p _) hn']
  apply lt_of_mul_lt_mul_left _ precision_pos.le
  linarith only [hh,h1,h2]

theorem mass_test (hp : p.σ=5) {i j k n : ℕ} (hn : 0 < n)
    (h : k*prec+n*up2000 j < n*low2000 i) :
    (k:ℝ)/n < tail p ((i:ℝ)/2000)-tail p ((j:ℝ)/2000) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (k:ℝ)*prec+n*up2000 j < (n:ℝ)*low2000 i := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left (perturbed_tail hp j).2 hn'.le
  have h2 := mul_le_mul_of_nonneg_left (perturbed_tail hp i).1 hn'.le
  rw [div_lt_iff₀ hn']
  apply lt_of_mul_lt_mul_left _ precision_pos.le
  linarith only [hh,h1,h2]

theorem ratio_data0 (hp : p.σ=5) : tail p 12.3/tail p 8.1 < 0.135 := by
  have h := ratio_test hp (i:=16200) (j:=24600) (k:=135) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data1 (hp : p.σ=5) : tail p 15.3/tail p 11.1 < 0.086 := by
  have h := ratio_test hp (i:=22200) (j:=30600) (k:=86) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data2 (hp : p.σ=5) : tail p 22.3/tail p 18.1 < 0.029 := by
  have h := ratio_test hp (i:=36200) (j:=44600) (k:=29) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data3 (hp : p.σ=5) : tail p 6.15/tail p 1.5 < 405/1405 := by
  have h := ratio_test hp (i:=3000) (j:=12300) (k:=405) (n:=1405)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data4 (hp : p.σ=5) : tail p 12.3/tail p 7.2 < 0.098 := by
  have h := ratio_test hp (i:=14400) (j:=24600) (k:=98) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data5 (hp : p.σ=5) : tail p 12.3/tail p 6.5 < 0.075 := by
  have h := ratio_test hp (i:=13000) (j:=24600) (k:=75) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data6 (hp : p.σ=5) : tail p 12.3/tail p 6 < 0.065 := by
  have h := ratio_test hp (i:=12000) (j:=24600) (k:=65) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data7 (hp : p.σ=5) : tail p 22.3/tail p 15.2 < 0.004 := by
  have h := ratio_test hp (i:=30400) (j:=44600) (k:=4) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem mass_data (hp : p.σ=5) : 0.034 < tail p 8.9-tail p 13.55 := by
  have h := mass_test hp (i:=17800) (j:=27100) (k:=34) (n:=1000)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
end Wits.Gaussian.V14.Adjacent
end
end

/- Source module: V14AdjacentTailCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Geo

def ratio (p : Parameters) (a L q : ℝ) := tail p (a+q)/tail p (a-L)

theorem ratio_weakens (hp : p.σ=5) (ha : b ≤ a) (hL : ℓ ≤ L) (hq : s ≤ q)
    (hs : 0 ≤ ℓ+s) :
    ratio p a L q ≤ ratio p b ℓ s := by
  have h1 : tail p (a+q) ≤ tail p (a+s) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h2 : tail p (a-ℓ) ≤ tail p (a-L) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h3 := excess_order hp (show b-ℓ ≤ a-ℓ by linarith) hs
  rw [show b-ℓ+(ℓ+s)=b+s by ring,show a-ℓ+(ℓ+s)=a+s by ring] at h3
  exact (div_le_div₀ (tpos p _).le h1 (tpos p _) h2).trans h3

theorem fractions (hp : p.σ=5) (hL : 1.9 ≤ L) (hq : 2.3 ≤ q) :
    (10 ≤ a → 0.865 ≤ 1-ratio p a L q) ∧ (13 ≤ a → 0.914 ≤ 1-ratio p a L q) ∧
    (20 ≤ a → 0.971 ≤ 1-ratio p a L q) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have hh := ratio_weakens hp h hL hq (by norm_num)
    have he : ratio p 10 1.9 2.3 < 0.135 := by
      unfold ratio
      convert ratio_data0 hp using 1;norm_num
    linarith
  · have hh := ratio_weakens hp h hL hq (by norm_num)
    have he : ratio p 13 1.9 2.3 < 0.086 := by
      unfold ratio
      convert ratio_data1 hp using 1;norm_num
    linarith
  have hh := ratio_weakens hp h hL hq (by norm_num)
  have he : ratio p 20 1.9 2.3 < 0.029 := by
      unfold ratio
      convert ratio_data2 hp using 1;norm_num
  linarith

theorem later_ratios (hp : p.σ=5) (hq : 2.3 ≤ q) :
    (10 ≤ a → 1.9 ≤ L → ratio p a L q < 0.135) ∧
    (10 ≤ a → 2.8 ≤ L → ratio p a L q < 0.098) ∧
    (10 ≤ a → 3.5 ≤ L → ratio p a L q < 0.075) ∧
    (10 ≤ a → 4 ≤ L → ratio p a L q < 0.065) ∧
    (20 ≤ a → 1.9 ≤ L → ratio p a L q < 0.029) ∧
    (20 ≤ a → 4.8 ≤ L → ratio p a L q < 0.004) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h hl <;>
    refine (ratio_weakens hp h hl hq (by norm_num)).trans_lt ?_ <;>
    unfold ratio
  · convert ratio_data0 hp using 1;norm_num
  · convert ratio_data4 hp using 1;norm_num
  · convert ratio_data5 hp using 1;norm_num
  · convert ratio_data6 hp using 1;norm_num
  · convert ratio_data2 hp using 1;norm_num
  convert ratio_data7 hp using 1;norm_num

theorem first_ratio (hp : p.σ=5) (ha : 4 ≤ a) (hL : 2.5 ≤ L) (hq : 2.15 ≤ q) :
    tail p (a+q)/p.source.real (Ioc (a-L) (a+q)) < 0.405 := by
  have hh := ratio_weakens hp ha hL hq (by norm_num)
  have h : ratio p 4 2.5 2.15 < 405/1405 := by
    convert ratio_data3 hp using 1
    unfold ratio
    norm_num
  have h1 := hh.trans_lt h
  have hn := Outer.interval_mass_pos p (show a-L < a+q by linarith)
  rw [ratio,div_lt_iff₀ (tpos p _)] at h1
  rw [div_lt_iff₀ hn,span p (by linarith)]
  linarith only [h1]

theorem first_mass (hp : p.σ=5) (ha : a ∈ Icc 4 11.4) (hL : 2.5 ≤ L) (hq : 2.15 ≤ q) :
    0.034 < p.source.real (Ioc (a-L) (a+q)) := by
  have h : tail p 8.9-tail p 13.55 ≤ tail p (a-2.5)-tail p (a+2.15) := by
    rw [← span p (by norm_num : (8.9:ℝ) ≤ 13.55),← span p (by linarith : a-2.5 ≤ a+2.15),
      show (8.9:ℝ) = 11.4+ -2.5 by norm_num,show (13.55:ℝ)=11.4+2.15 by norm_num,
      sub_eq_add_neg a,Geo.bslide,Geo.bslide]
    apply setIntegral_mono_on (density_int p _).integrableOn (density_int p _).integrableOn
      measurableSet_Ioc
    intro x hx
    exact Geo.decreasing hp (by linarith [ha.1,hx.1]) (by linarith [ha.2])
  rw [span p (by linarith)]
  exact ((mass_data hp).trans_le h).trans_le (sub_le_sub
    (measureReal_mono (Ioi_subset_Ioi (by linarith)))
    (measureReal_mono (Ioi_subset_Ioi (by linarith))))
end Wits.Gaussian.V14.Adjacent
end
end
