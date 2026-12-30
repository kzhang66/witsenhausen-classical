/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeSeriesWeights


public import WitsBenchmark.V14NewActionsWindows

/- Source module: V14BridgeSeriesDerivative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ x y u v : ℝ}
theorem cheb_mirror (n : ℕ) (x : ℝ) : cheb n (-x) = (-1:ℝ)^n*cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ik =>
    rw [recur,recur,ih,ik,pow_succ,pow_succ];ring



theorem cheb_bounded (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cheb n x| ≤ 1 := by
  rw [basis (abs_le.mp hx)]
  exact Real.abs_cos_le_one _
theorem small_extension {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ 1.001) (n : ℕ) (hn : n ≤ 10) :
    |cheb n x| ≤ 1+0.0012*(n:ℝ)^2 ∧
    |cheb (n+1) x-cheb n x| ≤ 0.0012*(2*(n:ℝ)+1) := by
  induction n with
  | zero =>
    simp only [cheb,abs_one,Nat.cast_zero]
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have h₃ : |cheb (n+1) x| ≤ 1+0.0012*((n:ℝ)+1)^2 := by
      linarith only [(abs_sub_abs_le_abs_sub (cheb (n+1) x) (cheb n x)),h₁,h₂]
    have he : |cheb (n+1) x| ≤ 1.2 := by
      have ht : (n:ℝ)+1 ≤ 10 := by exact_mod_cast hn
      nlinarith [(show (0:ℝ) ≤ n by positivity)]
    rw [Nat.cast_succ]
    refine ⟨h₃,?_⟩
    rw [recur,show 2*x*cheb (n+1) x-cheb n x-cheb (n+1) x =
      2*(x-1)*cheb (n+1) x+(cheb (n+1) x-cheb n x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*(x-1))]
    nlinarith


def auxT : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n+2, z => 2*z*auxT (n+1) z-auxT n z

theorem aux_step (n : ℕ) (z : ℝ) :
    auxT (n+2) z = 2*z*auxT (n+1) z-auxT n z := by rw [auxT]

theorem aux_link (n : ℕ) (z : ℝ) :
    auxT (n+2) z = 2*cheb (n+1) z+auxT n z := by
  induction n using Nat.twoStepInduction with
  | zero => simp [auxT,cheb]
  | one => simp [auxT,cheb];ring
  | more n ih ik =>
    rw [aux_step (n+2),recur (n+1),ik,ih]
    linarith only [aux_step n z,ih]

theorem derivative_cheb (n : ℕ) (z : ℝ) :
    HasDerivAt (cheb n) ((n:ℝ)*auxT n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [auxT] using (show HasDerivAt (cheb 0) 0 z from hasDerivAt_const z 1)
  | one => simpa [auxT] using (show HasDerivAt (cheb 1) 1 z from hasDerivAt_id' z)
  | more n ih ik =>
    convert ((((hasDerivAt_id' z).const_mul 2).mul ik).sub ih) using 1
    · rfl
    push_cast
    linear_combination ((n:ℝ)+1)*aux_step n z + aux_link n z

theorem aux_bound (n : ℕ) {z R : ℝ} (hr : 1 ≤ R)
    (hb : ∀ k, k ≤ n → |cheb k z| ≤ R) :
    |auxT n z| ≤ (n:ℝ)*R := by
  induction n using Nat.twoStepInduction with
  | zero => simp [auxT]
  | one => simpa [auxT] using hr
  | more n ih _ =>
    rw [aux_link]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    linarith only [ih (fun k hk => hb k (by omega)),hb (n+1) (by omega)]


theorem extension {x : ℝ} (hx : |x| ≤ 1.001) (n : ℕ) (hn : n ≤ 10) :
    |cheb n x| ≤ 1.12 := by
  rcases le_total |x| 1 with hi|hi
  · exact (cheb_bounded _ hi).trans (by norm_num)
  have hh := (small_extension hi hx n hn).1
  have he : |cheb n (|x|)| = |cheb n x| := by
    rcases le_total 0 x with hs|hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs,cheb_mirror,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [he] at hh
  nlinarith [(show (n:ℝ) ≤ 10 by exact_mod_cast hn), (show 0 ≤ (n:ℝ) by positivity)]

theorem weighted (h : |x| ≤ 1.001) (k : Fin 11) :
    |cheb k.val x| ≤ (gate k.val:ℝ)/25 := by
  rw [gate];split
  · rename_i he;rw [he];norm_num [cheb]
  · exact (extension h _ (by omega)).trans (by norm_num)

theorem differentiable_bound (h : |x| ≤ 1.001) (k : Fin 11) :
    ‖(k.val:ℝ)*auxT k.val x‖ ≤ (k.val:ℝ)^2*((derivativeGate k.val:ℝ)/25) := by
  rw [Real.norm_eq_abs,derivativeGate];split
  · rename_i he;rw [he];norm_num [auxT]
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have ha := aux_bound k.val (by norm_num : (1:ℝ) ≤ 1.12) (fun _ hk => extension h _ (by omega))
    exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans_eq (by push_cast;ring)

theorem weighted_difference (hx : |x| ≤ 1.001) (hy : |y| ≤ 1.001) (k : Fin 11) :
    |cheb k.val x-cheb k.val y| ≤
      (k.val:ℝ)^2*((derivativeGate k.val:ℝ)/25)*|x-y| := by
  have h := (convex_Icc (-1.001:ℝ) 1.001).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (derivative_cheb k.val z).hasDerivWithinAt)
    (fun z hz => differentiable_bound (abs_le.mpr hz) k)
    (abs_le.mp hy) (abs_le.mp hx)
  simpa only [Real.norm_eq_abs] using h


end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeSeriesDrift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ x y u v : ℝ}
theorem arc_speed (hθ : |θ-pinned| ≤ 9.685e-10) (a : List ℤ) :
    |arcSeries a (phaseVar θ)-arcSeries a 0| ≤
    (moment2 a:ℝ)*250*9.685e-10/arcScale := by
  have hv : |phaseVar θ| ≤ 250*9.685e-10 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
    linarith
  exact (slope_estimate a (hv.trans (by norm_num))).trans
    (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm) arith_scale.le)

theorem cut_speed (hθ : |θ-pinned| ≤ 9.685e-10) (k : Fin 14) :
    |phaseCut θ k-phaseCut pinned k| ≤ 1.322*9.685e-10 := by
  have hh : (moment2 (arcColumns (initial k)):ℝ)*250*1000 ≤ 1322*arcScale := by
    exact_mod_cast full_velocities k
  rw [phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  exact (arc_speed hθ _).trans (by rw [div_le_iff₀ arith_scale];linarith only [hh])


theorem phase_width (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 13) : 6.57 ≤ phaseLength θ i := by
  have hi : (minWidth i:ℝ)*arcScale ≤ ((cutZ i.succ:ℝ)-cutZ i.castSucc)*100 := by
    exact_mod_cast (integer_weights i).2.2
  have hh : (minWidth i:ℝ)/100 ≤ phaseLength pinned i := by
    rw [phaseLength,switch_zero,switch_zero,cutRef,cutRef,←sub_div,le_div_iff₀ arith_scale]
    linarith only [hi]
  have hp : 6.58 ≤ phaseLength pinned i := by
    unfold minWidth at hh;split_ifs at hh <;> push_cast at hh <;> linarith only [hh]
  unfold phaseLength at hp ⊢
  linarith only [hp,(abs_le.mp (cut_speed hθ i.succ)).1,(abs_le.mp (cut_speed hθ i.castSucc)).2]

theorem local_eq (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 13) (x : ℝ) :
    phaseLength θ i * localZ θ i x = 2*x-phaseCut θ i.castSucc-phaseCut θ i.succ := by
  have h : 0 < phaseLength θ i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6.57) (phase_width hθ i)
  rw [localZ,mul_sub,mul_div_cancel₀ _ h.ne',mul_one,phaseLength]
  ring

theorem local_motion (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 13)
    (hx : |localZ θ i x| ≤ 1.00061) :
    |localZ θ i x-localZ pinned i x| ≤ (if outside i then (0.294:ℝ) else 0.403)*9.685e-10 := by
  let z := localZ θ i x
  have h : (localZ θ i x-localZ pinned i x)*phaseLength pinned i =
      (phaseCut pinned i.castSucc-phaseCut θ i.castSucc)*(1-z)+
      (phaseCut pinned i.succ-phaseCut θ i.succ)*(1+z) := by
    have h₁ := local_eq hθ i x
    have h₂ := local_eq (θ:=pinned) (by norm_num) i x
    unfold phaseLength at h₁ h₂ ⊢
    unfold z
    linear_combination h₁-h₂
  have ha : |localZ θ i x-localZ pinned i x| * phaseLength pinned i ≤
      1.322*9.685e-10*2.002 := by
    have hp : 0 < phaseLength pinned i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6.57) (phase_width (θ:=pinned) (by norm_num) i)
    rw [←abs_of_pos hp,←abs_mul,h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_sub_comm (phaseCut pinned _),abs_sub_comm (phaseCut pinned _)]
    apply (add_le_add (mul_le_mul_of_nonneg_right (cut_speed hθ i.castSucc) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (cut_speed hθ i.succ) (abs_nonneg _))).trans
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hz : |z| ≤ 1.00061 := hx
    obtain ⟨hl,hu⟩ := abs_le.mp hz
    rcases le_total 0 (1-z) with h₀|h₀ <;> rcases le_total 0 (1+z) with h₁|h₁ <;>
      (first | rw [abs_of_nonneg h₀] | rw [abs_of_nonpos h₀]) <;>
      (first | rw [abs_of_nonneg h₁] | rw [abs_of_nonpos h₁]) <;> linarith only [hl,hu,h₀,h₁]
  have hi : (minWidth i:ℝ)*arcScale ≤ ((cutZ i.succ:ℝ)-cutZ i.castSucc)*100 := by
    exact_mod_cast (integer_weights i).2.2
  have hh : (minWidth i:ℝ)/100 ≤ phaseLength pinned i := by
    rw [phaseLength,switch_zero,switch_zero,cutRef,cutRef,←sub_div,le_div_iff₀ arith_scale]
    linarith only [hi]
  have hh' := mul_le_mul_of_nonneg_left hh (abs_nonneg (localZ θ i x-localZ pinned i x))
  unfold minWidth at hh'
  split_ifs at hh' ⊢ <;> push_cast at hh' <;> linarith only [ha,hh']

theorem scaled_product {n m : ℕ}
    (hu : |u| ≤ (n:ℝ)*250*9.685e-10/arcScale) (hv : |v| ≤ (m:ℝ)/25) :
    |u| * |v| ≤ ((↑(n*250*m):ℝ)*9.685e-10)/(25*arcScale) := by
  refine (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq ?_
  push_cast
  have := arith_scale
  field_simp

theorem moving_coefficients (hθ : |θ-pinned| ≤ 9.685e-10)
    (i : Fin 13) (hx : |x| ≤ 1.001) :
    |cellSeries θ i x - cellSeries pinned i x| ≤
      (phaseLimit i:ℝ)/1000*9.685e-10 := by
  have h : (shiftWeight i:ℝ)*1000 ≤ (phaseLimit i:ℝ)*25*arcScale := by
    exact_mod_cast (integer_weights i).1
  rw [cellSeries,cellSeries,show phaseVar pinned = 0 by simp [phaseVar],← Finset.sum_sub_distrib]
  refine le_trans ?_ (b := (shiftWeight i:ℝ)*9.685e-10/(25*arcScale)) ?_
  · rw [shiftWeight,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [←sub_mul,abs_mul]
    exact scaled_product (arc_speed hθ (coeffRow i k)) (weighted hx k)
  · rw [div_le_iff₀ (by have := arith_scale;positivity)]
    linarith only [h]

theorem moving_argument (i : Fin 13) (hx : |x| ≤ 1.001) (hy : |y| ≤ 1.001) :
    |cellSeries pinned i x - cellSeries pinned i y| ≤ 0.147*|x-y| := by
  have h : (positionWeight i:ℝ)*1000 ≤ 147*25*arcScale := by
    exact_mod_cast (integer_weights i).2.1
  rw [cellSeries,cellSeries,show phaseVar pinned = 0 by simp [phaseVar],← Finset.sum_sub_distrib]
  refine le_trans ?_ (b := (positionWeight i:ℝ)*|x-y|/(25*arcScale)) ?_
  · rw [positionWeight,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [←mul_sub,abs_mul,series_zero,abs_div,abs_of_pos arith_scale]
    apply (mul_le_mul_of_nonneg_left (weighted_difference hx hy k) (by positivity)).trans_eq
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs]
    have := arith_scale
    field_simp
  · rw [div_le_iff₀ (by have := arith_scale;positivity)]
    linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))]

theorem drift (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 13)
    (hx : |localZ θ i x| ≤ 1.00061) :
    |realSignal θ i x-realSignal pinned i x| ≤
    (if outside i then 1.42 else 1.34)*9.685e-10 := by
  have hm := local_motion hθ i hx
  have hs : |localZ θ i x| ≤ 1.001 := hx.trans (by norm_num)
  have ht : |localZ pinned i x| ≤ 1.001 := by
    have he := abs_sub_abs_le_abs_sub (localZ pinned i x) (localZ θ i x)
    rw [abs_sub_comm (localZ pinned i x)] at he
    split_ifs at hm <;> linarith only [hx,he,hm]
  rw [realSignal,realSignal]
  apply (abs_sub_le _ (cellSeries pinned i (localZ θ i x)) _).trans
  apply (add_le_add (moving_coefficients hθ i hs) (moving_argument i hs ht)).trans
  unfold phaseLimit
  split_ifs at hm ⊢ <;> push_cast <;> linarith only [hm]



end Wits.Gaussian.V14.Inward.Arc
end
end
