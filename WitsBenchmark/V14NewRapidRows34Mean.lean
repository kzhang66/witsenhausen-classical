/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows60Gain
public import WitsBenchmark.V14NewRapidRows60Binary



/- Source module: V14NewRapidRows34Credit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Safe (V : ℝ) (j : ℕ) : Prop :=
  140 ≤ j ∨ 130 ≤ j ∧ V ≤ 0.50 ∨ 120 ≤ j ∧ V ≤ 0.40

def Credit (V : ℝ) (j : ℕ) : Prop :=
  ∃ t > 0, 0.1664 - 0.032 * step j - 0.0000001 ≤
    ((step j)^2 * shortSum (step (j+1)) t - V) / t

theorem window (hl : l ≤ j) (hr : j ≤ r) (hv : V ≤ W)
    (hw : 0 < w)
    (hg : blockTotal (termRange (5*(l+1)) (5*(r+1)) w 850 12) 185 = g)
    (hx : (0.1664-0.032*step l) * payment w + W ≤
       (step l)^2 * (12 * readQ g / 250)) : Credit V j := by
  have hw' : 0 < payment w := by unfold payment; positivity
  have h₁ : ((5*(l+1):ℕ):ℝ)/500 ≤ step (j+1) := by
    unfold step
    push_cast
    linarith only [show (l:ℝ) ≤ j by exact_mod_cast hl]
  have h₂ : step (j+1) ≤ ((5*(r+1):ℕ):ℝ)/500 := by
    unfold step
    push_cast
    linarith only [show (j:ℝ) ≤ r by exact_mod_cast hr]
  have ha : step l ≤ step j := by unfold step; gcongr
  have hh := mul_le_mul (pow_le_pow_left₀ (by unfold step; positivity) ha 2)
    (range_price h₁ h₂ (by decide) hg) (by unfold readQ; positivity) (sq_nonneg _)
  refine ⟨payment w,hw',?_⟩
  rw [le_div_iff₀ hw',le_sub_iff_add_le]
  exact (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [ha]) hw'.le) hv).trans
    (hx.trans hh)

private theorem part120 (hl : 120 ≤ j) (hr : j ≤ 129) (hv : V ≤ 0.40) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=955945546565183454051746010739591) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part130 (hl : 130 ≤ j) (hr : j ≤ 135) (hv : V ≤ 0.50) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=927144553763348781558352714405523) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part136 (hl : 136 ≤ j) (hr : j ≤ 139) (hv : V ≤ 0.50) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=1058088155461798861147140116680990) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part140 (hl : 140 ≤ j) (hr : j ≤ 141) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=1047337989118170482762568751797731) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part142 (hl : 142 ≤ j) (hr : j ≤ 146) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=1020125080111251821409648808707832) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part147 (hl : 147 ≤ j) (hr : j ≤ 160) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=943855859164241421843533058172130) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part161 (hl : 161 ≤ j) (hr : j ≤ 191) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=778911147859822845131151827446526) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part192 (hl : 192 ≤ j) (hr : j ≤ 245) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=4000000000000000000) (g:=588222926518598612271823350219778) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part246 (hl : 246 ≤ j) (hr : j ≤ 310) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=5000000000000000000) (g:=365584919036322705231892738336946) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part311 (hl : 311 ≤ j) (hr : j ≤ 367) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=6000000000000000000) (g:=221212065278852875936853007454046) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part368 (hl : 368 ≤ j) (hr : j ≤ 409) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=155322668017122825325651315051653) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part410 (hl : 410 ≤ j) (hr : j ≤ 438) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=12000000000000000000) (g:=129510402764901048694036493039162) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part439 (hl : 439 ≤ j) (hr : j ≤ 458) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=18000000000000000000) (g:=118834303401202133020990232964815) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part459 (hl : 459 ≤ j) (hr : j ≤ 474) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=20000000000000000000) (g:=100869231829468470620193838281414) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part475 (hl : 475 ≤ j) (hr : j ≤ 489) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=30000000000000000000) (g:=97282302097427475256967610289659) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part490 (hl : 490 ≤ j) (hr : j ≤ 505) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=40000000000000000000) (g:=87796923889497292163074135428180) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part506 (hl : 506 ≤ j) (hr : j ≤ 519) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=60000000000000000000) (g:=84770365328243566177797093900381) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])


theorem harmonics (hv : V ≤ 0.62) (hj : Safe V j) : Credit V j := by
  unfold Safe at hj
  by_cases hj129 : j ≤ 129
  · exact part120 (by omega) hj129 (by rcases hj with h|⟨h,hv₁⟩|⟨h,hv₂⟩ <;> first | omega | linarith)
  by_cases hj135 : j ≤ 135
  · exact part130 (by omega) hj135 (by rcases hj with h|⟨h,hv₁⟩|⟨h,hv₂⟩ <;> first | omega | linarith)
  by_cases hj139 : j ≤ 139
  · exact part136 (by omega) hj139 (by rcases hj with h|⟨h,hv₁⟩|⟨h,hv₂⟩ <;> first | omega | linarith)
  by_cases hj141 : j ≤ 141
  · exact part140 (by omega) hj141 hv
  by_cases hj146 : j ≤ 146
  · exact part142 (by omega) hj146 hv
  by_cases hj160 : j ≤ 160
  · exact part147 (by omega) hj160 hv
  by_cases hj191 : j ≤ 191
  · exact part161 (by omega) hj191 hv
  by_cases hj245 : j ≤ 245
  · exact part192 (by omega) hj245 hv
  by_cases hj310 : j ≤ 310
  · exact part246 (by omega) hj310 hv
  by_cases hj367 : j ≤ 367
  · exact part311 (by omega) hj367 hv
  by_cases hj409 : j ≤ 409
  · exact part368 (by omega) hj409 hv
  by_cases hj438 : j ≤ 438
  · exact part410 (by omega) hj438 hv
  by_cases hj458 : j ≤ 458
  · exact part439 (by omega) hj458 hv
  by_cases hj474 : j ≤ 474
  · exact part459 (by omega) hj474 hv
  by_cases hj489 : j ≤ 489
  · exact part475 (by omega) hj489 hv
  by_cases hj505 : j ≤ 505
  · exact part490 (by omega) hj505 hv
  by_cases hj519 : j ≤ 519
  · exact part506 (by omega) hj519 hv

  have hs : 5.2 ≤ step j := by
    have h : (520:ℝ) ≤ j := by exact_mod_cast (show 520 ≤ j by omega)
    unfold step
    linarith only [h]
  refine ⟨1000000000,by norm_num,?_⟩
  have hp := (short_lower (show (0:ℝ)<1000000000 by norm_num) (step (j+1))).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)]
  linarith only [mul_nonneg (sq_nonneg (step j)) hp,hs,hv]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
end
end

/- Source module: V14NewRapidRows34Shift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Size (V a : ℝ) : Prop :=
  1.40 ≤ a ∨ 1.30 ≤ a ∧ V ≤ 0.50 ∨ 1.20 ≤ a ∧ V ≤ 0.40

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

theorem usable (hv : V ≤ 0.62) (hd : 0.4 ≤ d) (ha : Size V a)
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
end
end

/- Source module: V14NewRapidRows34Mean -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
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


theorem tailPoint (ha : 1.20 ≤ a) (hd : d+a ≤ 4) (hv : V ≤ 0.62) (hx : 16 ≤ x) :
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
    (hd' : 0.05 ≤ d-0.4+a) (hV : V ≤ 0.62) (hv : V ≤ proxy d a+0.1664)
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
end
end
