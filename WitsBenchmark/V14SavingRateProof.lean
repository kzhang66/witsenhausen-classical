/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingTrialLower

public import WitsBenchmark.V14SavingPureCharge

public import WitsBenchmark.V14SavingRows
public import WitsBenchmark.V14SavingCaps






/- Source module: V14SavingTrialSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem block_low (m w h i : ℕ) (hw : 0 < w) (hi : i < h) (hh : h ≤ 840) :
    readQ (blockTerm m w h i) ≤ rect14 ((m:ℝ)/10) ((w:ℝ)/two68)
      (zGrid h) (zGrid i) (zGrid (i+1)) := by
  have ha : 0 < 999-i := by omega
  have he : ((999-i:ℕ):ℝ)/200 = -zGrid (i+1) := by
    rw [Nat.cast_sub (by omega : i ≤ 999)]
    unfold zGrid
    push_cast
    ring
  have hv : |zGrid i| ≤ ((1000-i:ℕ):ℝ)/200 := by
    rw [Nat.cast_sub (by omega : i ≤ 1000)]
    have h₀ : (i:ℝ) ≤ 840 := by exact_mod_cast (show i ≤ 840 by omega)
    unfold zGrid
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have ht := barrier_eval (trialLo m w h i) (999-i) ha
  rw [he] at ht
  have hh' := ht.trans (barrier_mono (by rw [← he];positivity) (trial_eval m w h i hw hi))
  have hd := lowerBell (1000-i) hv
  rw [rect14]
  refine le_trans ?_ (mul_le_mul hd (pow_le_pow_left₀ (qnn _) hh' 2)
    (sq_nonneg _) ((qnn _).trans hd))
  unfold blockTerm
  dsimp only
  apply (floor_down _ _ (by unfold Q;positivity)).trans
  push_cast
  unfold readQ
  exact le_of_eq (by ring)

theorem block_eval (f : ℕ → ℕ) (n : ℕ) :
    readQ (blockTotal f n) = ∑ i ∈ Finset.range n,readQ (f i) := by
  induction n with
  | zero => simp [blockTotal,readQ]
  | succ n ih => rw [blockTotal,Finset.sum_range_succ,read_add,ih]

theorem seed {m k w : ℕ} (hw : 0 < w) (a : Fin 109) (hs : trialOK m k w (zCount a)) :
    ((k:ℝ)+1)/100 < traceSum ((m:ℝ)/10) ((w:ℝ)/two68) a := by
  have hB : 2*((k:ℝ)+1)*Q < (blockTotal (blockTerm m w (zCount a)) (zCount a):ℝ) := by
    unfold trialOK at hs
    exact_mod_cast hs
  have hB' : ((k:ℝ)+1)/100 < 1/200*readQ (blockTotal (blockTerm m w (zCount a)) (zCount a)) := by
    have hp := qpos
    unfold readQ
    rw [← mul_div_assoc,lt_div_iff₀ hp]
    linarith only [hB]
  rw [block_eval,Finset.mul_sum] at hB'
  apply hB'.trans_le
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left (block_low _ _ _ _ hw (Finset.mem_range.mp hi) _) (by norm_num)
  unfold zCount
  omega

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingLinear -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem read_scale (w : ℕ) : asDyadic w = (w:ℝ)/scale := by norm_num [asDyadic,scale]

theorem lift_high (m w i h : ℕ) (hi : h ≤ i) :
    (m:ℝ)/10*((w:ℝ)/two68)*exp (-((m:ℝ)/10)*(node i - zGrid h)) ≤ readQ (upU m w h i) := by
  have hh := (exp_bounds (1000*m*(i-h))).2
  have he : -((m:ℝ)/10)*(node i - zGrid h) = -((1000*m*(i-h):ℕ):ℝ)/2000000 := by
    rw [Nat.cast_mul, Nat.cast_sub hi]
    unfold node zGrid
    push_cast
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hh (by unfold two68;positivity)).trans ?_
  unfold upU
  apply le_trans _ (floor_up _ _ (by decide : 0<10*two68))
  unfold readQ
  push_cast
  exact le_of_eq (by ring)

theorem fee_linear (u m l b j : ℕ) (hm : 0 < m) (hl : 0 < l) (hb : 0 < b) :
    linearBill (readQ u) ((m:ℝ)/10) (asDyadic l) (readQ b) ((j:ℝ)/40) ≤
      readQ (upperLinear u m l b j) := by
  have hq := qpos
  have hp : 0 < (scale:ℝ) := by norm_num [scale]
  have h₁ := (Nat.cast_pos (α:=ℝ)).mpr hm
  have h₂ := (Nat.cast_pos (α:=ℝ)).mpr hl
  have h₃ := (Nat.cast_pos (α:=ℝ)).mpr hb
  rw [upperLinear,read_add,linearBill,read_scale]
  apply add_le_add
  · apply le_trans _ (floor_up _ _ (by positivity))
    push_cast
    unfold readQ
    apply le_of_eq
    field_simp
    ring
  apply le_trans _ (floor_up _ _ (by unfold Q;positivity))
  rw [show max (1/((l:ℝ)/scale)-1/readQ b) 0 = ((b*scale-l*Q:ℕ):ℝ)/((l:ℝ)*b) by
        rw [trunc,← max_div_div_right (by positivity : (0:ℝ)≤l*b),zero_div]
        push_cast
        unfold readQ
        congr 1
        (ring_nf; field_simp; ring)]
  simp only [Nat.cast_mul]
  unfold readQ
  apply le_of_eq
  field_simp

theorem fee_quad (l b j : ℕ) (h : b*scale<l*Q) :
    readQ b < asDyadic l ∧
    quadraticBill (asDyadic l) (readQ b) ((j:ℝ)/40) ≤ readQ (upperQuad l b j) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hq := qpos
  have hh : (b:ℝ)*scale < (l:ℝ)*Q := by exact_mod_cast h
  have hd : 0 < l*Q-b*scale := Nat.sub_pos_of_lt h
  rw [read_scale]
  have hx : readQ b < (l:ℝ)/scale := (div_lt_div_iff₀ hq hs).mpr hh
  refine ⟨hx,?_⟩
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr hh
  unfold upperQuad quadraticBill
  apply le_trans _ (floor_up _ _ (by positivity))
  rw [Nat.cast_mul (m:=1600),Nat.cast_sub h.le]
  push_cast
  unfold readQ at *
  apply le_of_eq
  rw [div_div,div_eq_div_iff h₁.ne' (by positivity)]
  field_simp
  ring

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingPick -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

def Allowed (m k : ℕ) (v : ℕ × ℕ) :=
  ∃ j : Fin 445, ∃ a : Fin 109, v.1 = zCount a ∧ (v.2:ℝ)/two68 = weightAt j ∧
    ((k:ℝ)+1)/100 < traceSum ((m:ℝ)/10) (weightAt j) a

def GoodPick (m k start : ℕ) (F : ℕ → ℕ × ℕ) :=
  ∀ i, start ≤ i → (F i).1 ≤ i ∧ Allowed m k (F i)

theorem picked {m k h w : ℕ} (j : Fin 445) (a : Fin 109) (hw : 0 < w)
    (he : (w:ℤ) = actual68 j) (hc : h = zCount a) (ht : trialOK m k w h) :
    Allowed m k (h,w) := by
  have hv : (w:ℝ)/two68 = weightAt j := by
    rw [weightAt,← he,to68,Int.cast_natCast]
  subst h
  refine ⟨j,a,rfl,hv,?_⟩
  rw [← hv]
  exact seed hw a ht

theorem first_pick {m k h w : ℕ} (hh : Allowed m k (h,w)) :
    GoodPick m k h (fun _ => (h,w)) := fun _ hi => ⟨hi,hh⟩

theorem new_pick {m k h w b : ℕ} {F : ℕ → ℕ × ℕ} (hh : GoodPick m k b F) (hu : Allowed m k (h,w)) :
    GoodPick m k b (fun i => if h ≤ i then (h,w) else F i) := by
  intro i hi
  dsimp only
  by_cases hh' : h ≤ i
  · rw [if_pos hh']
    exact ⟨hh',hu⟩
  rw [if_neg hh']
  exact hh i hi

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingAccRatio -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem positive_bound {n : ℕ} (h : n ≤ 10000000) :
    exp ((n:ℝ)/2000000) ≤ readQ (positiveExp n) := by
  unfold positiveExp
  split
  next =>
    have hn : (n:ℝ) ≤ 10000000 := by exact_mod_cast h
    apply le_trans (Real.exp_le_exp.mpr (by linarith : (n:ℝ)/2000000 ≤ 5))
    have hh : exp 5 = exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hh]
    have ht : exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    apply le_trans (pow_le_pow_left₀ (Real.exp_pos _).le ht 5)
    norm_num [readQ,Q]
  next he =>
    have hh : 0 < readQ (loE n) := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)) qpos
    have hf := (exp_bounds n).1
    rw [neg_div,Real.exp_neg] at hf
    apply le_trans _ (floor_up _ _ (Nat.pos_of_ne_zero he))
    have hf' := inv_anti₀ hh hf
    rw [inv_inv] at hf'
    push_cast
    refine hf'.trans (le_of_eq ?_)
    have hq := qpos
    unfold readQ
    field_simp

theorem ratio_bound (j i : ℕ) (hj : j ≤ 40) (hi : i < 2000) :
    ratio ((j:ℝ)/40) (node (i+1)) ≤ readQ (ratioHi j i) := by
  let a := 250*j*i
  let b := 250*j*999 + 625*j*j
  have he : (j:ℝ)/40*node (i+1)-((j:ℝ)/40)^2/2 = ((a:ℝ)-b)/2000000 := by
    unfold node a b
    push_cast
    ring
  unfold ratio
  rw [he]
  by_cases hh : a ≤ b
  · change _ ≤ readQ (if a ≤ b then hiE (b-a) else positiveExp (a-b))
    rw [if_pos hh]
    convert (exp_bounds (b-a)).2 using 2
    rw [Nat.cast_sub hh]
    ring
  change _ ≤ readQ (if a ≤ b then hiE (b-a) else positiveExp (a-b))
  rw [if_neg hh,← Nat.cast_sub (Nat.le_of_not_le hh)]
  apply positive_bound
  have h₁ : 250*j ≤ 10000 := by omega
  have h₂ : a ≤ 10000*i := Nat.mul_le_mul_right _ h₁
  unfold b
  have h₃ : a-250*j*999 = 250*j*(i-999) := (Nat.mul_sub _ _ _).symm
  have h₄ := Nat.mul_le_mul_right (i-999) h₁
  omega

theorem node_major (i : ℕ) (hz : z ∈ Ioc (node i) (node (i+1))) :
    φ 0 z ≤ readQ (bellNode i) := by
  apply upperBell
  unfold node at hz
  push_cast at hz
  rw [Nat.cast_max, trunc, trunc]
  push_cast
  rcases max_choice ((999:ℝ)-i) 0 with h|h <;>
    rcases max_choice ((i:ℝ)-1000) 0 with g|g <;>
    rw [h,g,div_le_iff₀ (by norm_num : (0:ℝ)<200),max_le_iff] <;>
    constructor <;> linarith [hz.1,hz.2,le_abs_self z,neg_le_abs z]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingRateProof -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

variable {m l k j c start : ℕ} {F : ℕ → ℕ × ℕ}

theorem short_fee (hl : lowEnough l j c) (hc : c ≤ 2000) (hj : j ≤ 40)
    {i : ℕ} (hi : i < c) :
    WCell ((m:ℝ)/10) (((k:ℝ)+1)/100) (asDyadic l) ((j:ℝ)/40) i
      (readQ (rate m l j c F i)) := by
  left
  let b := min (ratioHi j i) (ratioHi j (c-1))
  have hh : b*scale < l*Q :=
    (Nat.mul_le_mul_right _ (min_le_right (ratioHi j i) _)).trans_lt hl
  have hb : ratio ((j:ℝ)/40) (node (i+1)) ≤ readQ b := by
    unfold b readQ
    rw [Nat.cast_min, ← min_div_div_right qpos.le]
    refine le_min (ratio_bound j i hj (by omega)) ?_
    apply le_trans _ (ratio_bound j (c-1) hj (by omega))
    apply ratio_mono (by positivity)
    unfold node
    exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast
      (show i+1 ≤ c-1+1 by omega)) (by norm_num)) _
  have h := fee_quad l b j hh
  rw [rate,if_pos hi]
  exact ⟨hb.trans_lt h.1,(quadratic_mono (Real.exp_pos _) hb h.1 _).trans h.2⟩

theorem long_fee (hf : GoodPick m k start F) (hm : 0 < m) (hl : 0 < l)
    (hc : start ≤ c) (hj : j ≤ 40) {i : ℕ} (hi : i < 2000) (hi' : c ≤ i) :
    WCell ((m:ℝ)/10) (((k:ℝ)+1)/100) (asDyadic l) ((j:ℝ)/40) i
      (readQ (rate m l j c F i)) := by
  obtain ⟨hh,q,v,hv,hw,hs⟩ := hf i (hc.trans hi')
  have ht : zTrial v ≤ node i := by
    unfold zTrial node zGrid
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (by exact_mod_cast hv ▸ hh) (by norm_num)
  right
  refine ⟨q,v,hs,ht,?_⟩
  have hr := ratio_bound j i hj hi
  have hb : 0 < ratioHi j i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,readQ,Nat.cast_zero,zero_div] at hr
    exact not_le.mpr (Real.exp_pos _) hr
  rw [rate,if_neg (not_lt.mpr hi'),← hw]
  unfold zTrial
  rw [← hv]
  exact (linear_mono (by unfold two68;positivity) (lift_high m (F i).2 i (F i).1 hh)
    (Real.exp_pos _) hr (by positivity) (by positivity) _).trans
      (fee_linear _ _ _ _ _ hm hl hb)

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end
