/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingOuterEnvelopeTwo

public import WitsBenchmark.V14CP45Trace_M



public import WitsBenchmark.V14SavingOuterGuarded

/- Source module: V14SavingOuterFourMass -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 2000000

/-- Group the 23 outgoing cells at 1.5 and 3. On each group the largest
    displaced density multiplies at most the source tail at the left endpoint. -/
theorem four_masses (p : Parameters) (A L : ℝ) {Q y : ℝ}
    (hQ : Q ∈ Icc (3:ℝ) 5.75) (hy : 1.5 ≤ y) :
    envelope p A Q L y ≤ firstMass p A Q L * bell y +
      secondMass p A Q * bell (y-0.30) +
      (tail p (A+1.5) / tail p (A+Q)) * bell (y-0.60) +
      (tail p (A+3) / tail p (A+Q)) * bell (y-0.20*Q) := by
  have hq : Q ∈ Icc (0:ℝ) 5.75 := ⟨by linarith only [hQ.1],hQ.2⟩
  let g (i : ℕ) := tail p (A+joint Q i)
  let f (i : ℕ) := (g i-g (i+1))*bell (y-0.20*joint Q (i+1))
  have segment (s n : ℕ) (x : ℝ) (hx : x ≤ y)
      (hd : ∀ i < n, 0.20*joint Q (s+i+1) ≤ x) :
      ∑ i ∈ Finset.range n, f (s+i) ≤ g s * bell (y-x) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, (g (s+i)-g (s+i+1))*bell (y-x) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left
        · exact bell_order (sub_nonneg.mpr hx)
            (sub_le_sub_left (hd i (Finset.mem_range.mp hi)) y)
        exact sub_nonneg.mpr (tail_antitone p (add_le_add le_rfl (joint_le hq (s+i)).2))
      _ = (g s-g (s+n))*bell (y-x) := by
        rw [←Finset.sum_mul]
        have he := Finset.sum_range_sub' (fun i => g (s+i)) n
        simp only [Nat.add_zero, ← Nat.add_assoc] at he
        rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le) (positive_bell _).le
  have clipped (s i : ℕ) :
      0.20 * joint Q (s+i+1) ≤ 0.20 * (((s:ℝ)+i+1)/4) := by
    unfold joint
    push_cast
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have h₁ := segment 0 6 0.30 (by linarith only [hy]) (by
    intro i hi
    have h : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    apply (clipped 0 i).trans
    push_cast
    linarith only [h])
  have h₂ := segment 6 6 0.60 (by linarith only [hy]) (by
    intro i hi
    have h : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    apply (clipped 6 i).trans
    push_cast
    linarith only [h])
  have h₃ := segment 12 11 (0.20*Q) (by linarith only [hy,hQ.2]) (by
    intro i _
    exact mul_le_mul_of_nonneg_left (joint_le hq _).1.2 (by norm_num))
  have g₀ : g 0 = tail p A := by simp [g,joint,min_eq_left hq.1]
  have g₆ : g 6 = tail p (A+1.5) := by
    have h : joint Q 6 = 1.5 := by
      unfold joint
      rw [min_eq_left (by push_cast;linarith only [hQ.1])]
      norm_num
    simp only [g,h]
  have g₁₂ : g 12 = tail p (A+3) := by
    have h : joint Q 12 = 3 := by
      unfold joint
      rw [min_eq_left (by push_cast;linarith only [hQ.1])]
      norm_num
    simp only [g,h]
  simp only [Nat.zero_add,g₀] at h₁
  rw [g₆] at h₂
  rw [g₁₂] at h₃
  have hh : ∑ i ∈ Finset.range 23, f i ≤ tail p A * bell (y-0.30) +
      tail p (A+1.5)*bell (y-0.60) + tail p (A+3)*bell (y-0.20*Q) := by
    rw [show 23 = 12+11 by decide,Finset.sum_range_add,show 12 = 6+6 by decide,
      Finset.sum_range_add]
    exact add_le_add (add_le_add h₁ h₂) h₃
  unfold envelope firstMass secondMass
  simp only [div_mul_eq_mul_div,←add_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  rw [add_assoc,add_assoc]
  rw [add_assoc] at hh
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le)
    (positive_bell _).le) hh

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- Source module: V14SavingOuterFinePrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Parameters Local Local.Low TableBound Real
open Trace Packet Central Saving.Near
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def readD (z : ℕ) := (z:ℝ)/denom

theorem dpos : 0 < (denom:ℝ) := by
  unfold denom
  rw [Nat.cast_mul]
  exact mul_pos (by norm_num) qpos

theorem unit_rounded (a : F) : a.val ≤ (units a:ℝ)/1000000 := by
  rw [F.val,div_le_div_iff₀ (bottom_pos a) (by norm_num),mul_comm (units a:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ (a.top*1000000) a.pos).le

theorem read_sum (a b : ℕ) : readD (a+b) = readD a + readD b := by
  rw [readD,Nat.cast_add,add_div];rfl

theorem read_db (a i : ℕ) : readD (a * db i) = (a:ℝ)/1000000 * (density i).val := by
  rw [readD,denom,db,density,val_times,val_g,val_frac _ (by decide)]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem covering_val (i v : ℕ) :
    coverB (pt v) (obs i) ≤ readD (1000000 * db (sepB v (tick i))) := by
  rw [read_db,Nat.cast_ofNat,div_self (by norm_num : (1000000:ℝ) ≠ 0),one_mul]
  have eq (a b : ℕ) : pt (a-b) = max 0 (pt a-pt b) := by
    rcases le_total b a with h|h
    · rw [delta_val h,max_eq_right]
      apply sub_nonneg.mpr
      unfold pt
      gcongr
    rw [Nat.sub_eq_zero_of_le h,max_eq_left]
    · norm_num [pt]
    apply sub_nonpos.mpr
    unfold pt
    gcongr
  have eq₂ (a b : ℕ) : pt (max a b) = max (pt a) (pt b) := by
    unfold pt;rw [Nat.cast_max,max_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
  have h := bell_val (sepB v (tick i))
  unfold sepB at h
  rw [eq₂,eq,eq,sum_val,tick_value,show pt 10=0.01 by norm_num [pt]] at h
  unfold coverB
  convert h using 2 <;> first | rfl | ac_rfl

theorem drop_bound {x y p b r s : ℝ}
    (hx : 7 ≤ x) (hy : 3.3 ≤ y)
    (hp : 0 < p) (hb : 0 < b)
    (hr : p ≤ r) (hs : b ≤ s) (ht : 0.70*(r+s) ≤ x*s) :
    obsCap 0.46 x p b y ≤ x^2 * harm r s := by
  have hm := Charge.harmonic_mono hp.le hb.le hr hs
  have hr' := hp.trans_le hr
  have hs' := hb.trans_le hs
  have hx' : 0 < x := by linarith
  unfold obsCap
  split
  · exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  next h =>
    have hy' : 2/y ≤ 0.61 := by rw [div_le_iff₀ (by linarith : 0 < y)];linarith
    rw [max_eq_right hy'] at h
    have ht' : x*harm p b ≤ 0.61*r := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 0.61))
      convert mul_le_mul_of_nonneg_right (not_lt.mp h) hp.le using 1
      unfold harm
      ring
    have hu : 0.70*r ≤ x*harm r s := by
      rw [harm,←mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left ht hr'.le]
    have he : 0.61*(x+0.46)^2 ≤ 0.70*x^2 := by
      nlinarith only [hx,sq_nonneg (x-7)]
    apply le_of_mul_le_mul_left _ hx'
    calc
      _ = (x+0.46)^2 * (x * harm p b) := by ring
      _ ≤ (x+0.46)^2 * (0.61*r) := mul_le_mul_of_nonneg_left ht' (sq_nonneg _)
      _ ≤ x^2 * (0.70*r) := by linarith only [mul_le_mul_of_nonneg_right he hr'.le]
      _ ≤ x^2 * (x * harm r s) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by ring

theorem price_val {P B v y : ℕ} {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b)
    (hr : p ≤ readD P) (hs : b ≤ readD B) (hv : 7000 ≤ v) :
    0.01 * obsCap 0.46 (pt v) p b (pt y) ≤
      (finePrice v y P B : ℝ)/(100000000*(denom:ℝ)) := by
  let w := if 3300 ≤ y ∧ 700*(P+B) ≤ v*B then v else v+460
  have hv' : 7 ≤ pt v := by
    unfold pt
    have h : (7000:ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hd := dpos
  have h₁ : obsCap 0.46 (pt v) p b (pt y) ≤ (pt w)^2 * harm (readD P) (readD B) := by
    unfold w
    split
    next h =>
      apply drop_bound hv' _ hp hb hr hs
      · have h₂ : (700:ℝ)*(P+B) ≤ (v:ℝ)*B := by exact_mod_cast h.2
        unfold readD pt
        rw [←add_div,←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right hd]
        linarith only [h₂]
      have h₃ : (3300:ℝ) ≤ y := by exact_mod_cast h.1
      unfold pt
      linarith
    unfold obsCap
    rw [sum_val,show pt 460=0.46 by norm_num [pt]]
    have hh := Charge.harmonic_mono hp.le hb.le hr hs
    split
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) hh
        (sum_harm hp hb.le).1 (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have hP : 0 < (P:ℝ) := by
    have hh := hp.trans_le hr
    rw [readD,lt_div_iff₀ hd,zero_mul] at hh
    exact hh
  have hPB : 0 < P+B := Nat.add_pos_left (by exact_mod_cast hP) B
  have ht : (w:ℝ)*w*P*B ≤ ((P:ℝ)+B)*(finePrice v y P B:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (w*w*P*B) hPB).le
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 0.01))
  rw [harm,readD,readD,←add_div]
  have he : (P:ℝ)/denom * ((B:ℝ)/denom) / (((P:ℝ)+B)/denom) =
      (P:ℝ)*B/((P:ℝ)+B)/denom := by
    field_simp [hd.ne']
  rw [he,←mul_div_assoc,←mul_div_assoc,←div_div,div_le_div_iff_of_pos_right hd]
  rw [pt,div_pow,div_mul_div_comm,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [ht]

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end
end

/- Source module: V14SavingOuterFineSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Parameters Local Local.Low TableBound Real
open Trace Packet Central Saving.Near
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {p : Parameters} {l A q L v t m n : ℕ} {R S T U : F}

theorem point_charge {w : ℝ} {a : F} (ha : w ≤ a.val) (i : ℕ) :
    w * bell (pt i) ≤ readD (units a * db i) := by
  rw [read_db]
  exact mul_le_mul (ha.trans (unit_rounded _)) (bell_val i)
    (positive_bell _).le (by positivity)

theorem read_mix (hq : pt q ∈ Icc (3:ℝ) 5.75)
    (hd : pt (q/5) = 0.20*pt q)
    (hr : firstMass p (pt A) (pt q) (pt L) ≤ R.val)
    (hs : secondMass p (pt A) (pt q) ≤ S.val)
    (ht : tail p (pt A+1.5)/tail p (pt A+pt q) ≤ T.val)
    (hu : tail p (pt A+3)/tail p (pt A+pt q) ≤ U.val) (i : ℕ) :
    envelope p (pt A) (pt q) (pt L) (obs i) ≤
      readD (fineP (units R) (units S) (units T) (units U) (q/5) (tick i)) := by
  have hi : q/5 ≤ tick i := by
    have hx : pt (q/5) ≤ pt (tick i) := by
      rw [hd,tick_value];linarith only [hq.2,obs_lo i]
    rw [pt,pt,div_le_div_iff_of_pos_right (by norm_num)] at hx
    exact_mod_cast hx
  have h₀ : 1500 ≤ tick i := by unfold tick;omega
  apply (four_masses p _ _ hq (obs_lo i)).trans
  simp only [fineP,read_sum]
  have hh := add_le_add (add_le_add (add_le_add (point_charge hr (tick i))
    (point_charge hs (tick i-300))) (point_charge ht (tick i-600))) (point_charge hu (tick i-q/5))
  rw [delta_val (show 300 ≤ tick i by omega),delta_val (show 600 ≤ tick i by omega),
    delta_val hi,hd,tick_value,show pt 300=0.30 by norm_num [pt],
    show pt 600=0.60 by norm_num [pt]] at hh
  exact hh

theorem sumN_eq (f : ℕ → ℕ) (i : ℕ) :
    (sumN f i:ℝ) = ∑ j ∈ Finset.range i, (f j:ℝ) := by
  induction i with
  | zero => simp [sumN]
  | succ i ih => rw [sumN,Nat.cast_add,ih,Finset.sum_range_succ]

theorem grid_of_guarded (hc : Guarded l A q L v) :
    pt (q/5) = 0.20*pt q := by
  have h := hc.2.1
  have hq : (q:ℝ) = 5*((q/5:ℕ):ℝ) := by
    exact_mod_cast (show q = 5*(q/5) by omega)
  unfold pt
  linarith only [hq]

theorem fine_sum_val (hc : Guarded l A q L v) (hf : refined l A q L v t m n)
    (R S T U : F)
    (hr : firstMass p (pt A) (pt q) (pt L) ≤ R.val)
    (hs : secondMass p (pt A) (pt q) ≤ S.val)
    (ht : tail p (pt A+1.5)/tail p (pt A+pt q) ≤ T.val)
    (hu : tail p (pt A+3)/tail p (pt A+pt q) ≤ U.val) :
    (∑ i ∈ Finset.range (n-m), 0.01*obsCap 0.46 (pt v)
      (envelope p (pt A) (pt q) (pt L) (obs (m+i)))
      (coverB (pt v) (obs (m+i))) (obs (m+i))) ≤
      (frac (fineSum R S T U (q/5) v m n) (100000000*denom)).val := by
  have hd := grid_of_guarded hc
  obtain ⟨_,_,⟨_,_,_,hq,_⟩⟩ := hc
  obtain ⟨_,⟨hl,hv,_⟩,_⟩ := hf
  have hq' : pt q ∈ Icc (3:ℝ) 5.75 := by
    have h₁ : (3000:ℝ) ≤ q := by exact_mod_cast hl
    have h₂ : (q:ℝ) ≤ 5750 := by exact_mod_cast hq
    unfold pt
    constructor <;> linarith
  have he : 0 < denom := by exact_mod_cast dpos
  rw [val_frac _ (Nat.mul_pos (by decide) he),Nat.cast_mul,Nat.cast_ofNat,fineSum,sumN_eq,
    Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := envelope_pos p (pt A) (obs (m+i))
    (show pt q ∈ Icc (0:ℝ) 5.75 from ⟨by unfold pt;positivity,hq'.2⟩)
    (show 0 ≤ pt L by unfold pt;positivity)
  have hz := price_val (y:=tick (m+i)) hh (positive_bell _) (read_mix hq' hd hr hs ht hu (m+i))
    (covering_val (m+i) v) hv
  rw [tick_value] at hz
  exact hz

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
end
end
