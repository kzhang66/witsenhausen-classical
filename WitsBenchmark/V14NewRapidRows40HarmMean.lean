/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows40Credit


/- Source module: V14NewRapidRows40Shift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Size (V a : ℝ) : Prop :=
  1.40 ≤ a ∨ 1.30 ≤ a ∧ V ≤ 0.43 ∨ 1.20 ≤ a ∧ V ≤ 0.39

def proxy (d a : ℝ) := price (d-0.4) a - 0.000001

private theorem fit (h : Size V a) (hj : ¬ Safe V j) : step j+0.01 ≤ a := by
  rcases h with h|⟨h,hV⟩|⟨h,hV⟩
  · have hj' : j ≤ 139 := by by_contra! hc; exact hj (Or.inl hc)
    have hx : (j:ℝ) ≤ 139 := by exact_mod_cast hj'
    unfold step
    linarith only [hx,h]
  · have hj' : j ≤ 129 := by by_contra! hc; exact hj (Or.inr (Or.inl ⟨hc,hV⟩))
    have hx : (j:ℝ) ≤ 129 := by exact_mod_cast hj'
    unfold step
    linarith only [hx,h]
  have hj' : j ≤ 119 := by by_contra! hc; exact hj (Or.inr (Or.inr ⟨hc,hV⟩))
  have hx : (j:ℝ) ≤ 119 := by exact_mod_cast hj'
  unfold step
  linarith only [hx,h]

theorem usable (hv : V ≤ 0.48) (hd : 0.4 ≤ d) (ha : Size V a)
    (hh : V ≤ proxy d a+0.1664) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (costs (proxy d a) (d-0.4) j:ℝ)/10^9 ≤
      entryFloor false V d D t j := by
  intro j _
  by_cases h : Safe V j
  · obtain ⟨t,ht,he⟩ := harmonics hv h
    refine ⟨t,ht,?_⟩
    simp only [entryFloor, Bool.false_eq_true, if_false]
    rw [costs,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    apply max_le
    · apply le_max_of_le_right
      split
      · exact le_max_left _ _
      exact le_rfl
    apply le_max_of_le_left
    have hi := Int.floor_le ((price (d-0.4) (step j)-proxy d a-0.0000001)*10^9)
    unfold harmonicCell
    unfold price at hi ⊢
    linarith only [he,hi,hh]
  have hf := fit ha h
  have hz : 0 ≤ step j := by unfold step; positivity
  have hm : price (d-0.4) (step j) - proxy d a-0.0000001 ≤ 0 := by
    unfold proxy price
    linarith only [hz,mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ a + step j + 0.01 by linarith only [hf,hz]),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ a - step j by linarith only [hf])]
  have hx : costs (proxy d a) (d-0.4) j = 0 := by
    unfold costs
    apply max_eq_left
    have hb := (Int.floor_le ((price (d-0.4) (step j)-proxy d a-0.0000001)*10^9)).trans (mul_nonpos_of_nonpos_of_nonneg hm (by norm_num : (0:ℝ) ≤ 10^9))
    exact_mod_cast hb
  refine ⟨1,one_pos,?_⟩
  rw [hx,Int.cast_zero,zero_div]
  simp only [entryFloor,Bool.false_eq_true,if_false]
  apply le_max_of_le_right
  split
  · exact le_max_left _ _
  exact le_rfl

private theorem far_formula (V d x : ℝ) :
    Saving.far V d x = V + 0.64*(x-d-4) + 0.04*rightPiece (d+8) x := by
  unfold Saving.far rightPiece
  rcases le_total (d+8) x with h|h
  · rw [max_eq_right (by linarith : d+8-x ≤ 0), max_eq_left (by linarith : 0 ≤ x-(d+8))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ d+8-x), max_eq_right (by linarith : x-(d+8) ≤ 0)]
  ring

theorem harmonic_knot (ha : 0 ≤ a) (ha' : a ≤ 8) (hh : V ≤ proxy d a+0.1664) (i : ℕ) :
    savedCeil false V d (costs (proxy d a) (d-0.4)) i ≤ bound a (d-0.4) (Saving.knot i) := by
  refine le_trans ?_ (knot_bound false ha ha'
    (show proxy d a+0.000001 ≤ price (d-0.4) a by unfold proxy; linarith) i)
  simp only [savedCeil,Bool.false_eq_true,false_and,if_false]
  apply max_le_max le_rfl
  rw [far_formula,far_formula]
  have hs : rightPiece (d+8) (Saving.knot i) ≤ rightPiece (d-0.4+8) (Saving.knot i) := by
    unfold rightPiece
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le_max (by linarith) le_rfl
  linarith only [hh,hs]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
end
end

/- Source module: V14NewRapidRows40HarmMean -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {V W d a x : ℝ}
variable {r lo hi u v : ℝ}
def rebateEnvelope (a d x : ℝ) :=
  0.08*(a+0.01)*x + 0.065*rightPiece (d+a-0.05) x

theorem rebatePoint (he : lo ≤ x) (hf : x ≤ hi) (hs : hi ≤ lo + 0.05) (hl : lo < hi)
    (hu : u ≤ bound a d lo) (hv : v ≤ bound a d hi) :
    Saving.chord lo hi u v x ≤ rebateEnvelope a d x := by
  have ht : rightPiece (d+a) hi ≤ rightPiece (d+a-0.05) x := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le_max _ le_rfl)
    linarith only [he,hs]
  have h₀ : 0 ≤ rightPiece (d+a-0.05) x := sq_nonneg _
  have hd := (rightUp (d+a) hl.le).trans ht
  have h₁ : u ≤ 0.08*(a+0.01)*lo + 0.065*rightPiece (d+a-0.05) x := by
    unfold bound at hu;linarith only [hu,hd,h₀]
  have h₂ : v ≤ 0.08*(a+0.01)*hi + 0.065*rightPiece (d+a-0.05) x := by
    unfold bound at hv;linarith only [hv,ht,h₀]
  unfold Saving.chord rebateEnvelope
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))) ?_
  apply le_of_eq
  have hn := (sub_pos.mpr hl).ne'
  field_simp
  ring


theorem tailPoint (ha : 1.20 ≤ a) (hd : d+a ≤ 4) (hv : V ≤ 0.48) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ rebateEnvelope a d x := by
  have hh : x-4 ≤ max (x-(d+a-0.05)) 0 :=
    le_max_of_le_left (by linarith only [hd])
  have hp := pow_le_pow_left₀ (by linarith only [hx]) hh 2
  have hu := mul_le_mul_of_nonneg_right ha (by linarith only [hx] : 0 ≤ x)
  unfold rebateEnvelope rightPiece
  linarith only [hp,hu,hv,hx,sq_nonneg (x-16)]


private theorem id_int (p : Parameters) : Integrable (fun x : ℝ => x) p.source :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)

private theorem whole (p : Parameters) (r a d : ℝ) :
    Integrable (fun x => rebateEnvelope a d (x-r)) p.source :=
  (((id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r (d+a-0.05)).const_mul _)

theorem shifted_upper (hp : p.σ=5) (ha : 0 ≤ a) (ha' : a ≤ 8)
    (hv : V ≤ proxy d a+0.1664) (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil false V d (costs (proxy d a) (d-0.4))) n +
      (∫ x in Ioi (r+Saving.knot n), rebateEnvelope a (d-0.4) (x-r) ∂p.source) ≤
      ∫ x in Ioi r, rebateEnvelope a (d-0.4) (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl : Saving.knot n < Saving.knot (n+1) := by unfold Saving.knot;push_cast;linarith
    have hs : Saving.knot (n+1) ≤ Saving.knot n + 0.05 := by
      unfold Saving.knot;push_cast;linarith
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil false V d (costs (proxy d a) (d-0.4)) n)
      (savedCeil false V d (costs (proxy d a) (d-0.4)) (n+1)) hl.le
    have hh := whole p r a (d-0.4)
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact rebatePoint (by linarith only [hx.1]) (by linarith only [hx.2]) hs hl
      (harmonic_knot ha ha' hv _) (harmonic_knot ha ha' hv _)

theorem shifted_average (hp : p.σ=5) (ha : 1.20 ≤ a) (ha' : a ≤ 8) (hd : d-0.4+a ≤ 4)
    (hd' : 0.05 ≤ d-0.4+a) (hV : V ≤ 0.48) (hv : V ≤ proxy d a+0.1664)
    (r : ℝ) :
    Saving.Aupper p r V (savedCeil false V d (costs (proxy d a) (d-0.4))) ≤
      0.08*(a+0.01)*(Calc.rate p r-r) + 0.065*rightEffort p r (d-0.4+a-0.05) := by
  have hh := shifted_upper hp (by linarith only [ha] : 0 ≤ a) ha' hv r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), rebateEnvelope a (d-0.4) (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (whole p r a (d-0.4)).integrableOn measurableSet_Ioi
    intro x hx
    exact tailPoint ha hd hV (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  refine (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans ?_
  have ht := trial_right hp r (sub_nonneg.mpr hd')
  rw [conditional_formula] at ht
  have ha₁ : Integrable (fun x => x-r) p.source := (id_int p).sub (integrable_const r)
  have ha₂ := right_integrable p r (d-0.4+a-0.05)
  unfold rebateEnvelope
  rw [integral_add (ha₁.const_mul _).integrableOn (ha₂.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,add_div,mul_div_assoc (0.08*(a+0.01):ℝ),mul_div_assoc (0.065:ℝ)]
  apply add_le_add _ (mul_le_mul_of_nonneg_left ht.le (by norm_num))
  rw [integral_sub (id_int p).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,revenue hp]
  have hn := (tpos p r).ne'
  unfold Calc.rate
  change 0.08*(a+0.01)*((25*dens p r-tail p r*r)/tail p r) ≤ _
  rw [sub_div,mul_div_cancel_left₀ _ hn]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
end
end
