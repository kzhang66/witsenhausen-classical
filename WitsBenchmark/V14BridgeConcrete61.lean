/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeDistinctWindows

public import WitsBenchmark.V14BridgeStaticCosine_M
public import WitsBenchmark.V14BridgeSeriesDrift


public import WitsBenchmark.V14NewActionsWindows


public import WitsBenchmark.V14NewGramSums


public import WitsBenchmark.V14BridgeResidualRegularity






public import WitsBenchmark.V14BridgeSignedLabels



public import WitsBenchmark.V14BridgeCellIndex

public import WitsBenchmark.V14BridgeSplitPrices

/- Source module: V14BridgeSwitchEnergy -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}

theorem band_integral (ht : T ∈ classical.canonical) (hd : narrow d) (i : Fin 12) :
    (∫ x in band d i, F T x) ≤
      1.52/3*1.27e-9*spent T (center i) + fee (level i) := by
  let k := level i
  let m := chargeRate k * spent T (center i) + cap k * highD k
  have hs := spent_nn T (center i)
  have hf := (covers hd).finite (side i) (level i)
  have hl := (covers hd).lengths (side i) (level i)
  rw [patch,key_round] at hf hl
  have hmn : 0 ≤ m := by
    unfold m
    have ht₁ : 0 ≤ chargeRate k := by unfold chargeRate;split <;> norm_num
    have ht₂ : 0 ≤ cap k := by unfold cap;split <;> norm_num
    have ht₃ := (signs k).2.2
    positivity
  have hc : IntegrableOn (fun _ => m) (band d i) :=
    integrableOn_const (ne_of_lt ((lt_top_iff_ne_top.mpr hf)))
  apply (setIntegral_mono_on (density_integral ht).1.integrableOn hc
    (meas_band _ _) (fun _ hx => at_band ht hd hx)).trans
  rw [setIntegral_const,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hl hmn).trans
  have hr := mul_le_mul_of_nonneg_right (rate k) hs
  change width k*m ≤ _ + fee k
  unfold m fee
  linarith only [hr]

/-- Applies to *any* canonical optimizer and arbitrary offsets within the twelve
    indicated widths. No branch assignment or lower certificate is required. -/
theorem switch_energy (ht : T ∈ classical.canonical) (hd : narrow d) :
    (∫ x in moved (align d), val T x ∂classical.source) < 1.65e-10 := by
  let S := moved (align d)
  have hs : MeasurableSet S := (covers hd).moved_meas
  obtain ⟨hf,he⟩ := Gain.to_density ((finite ht).indicator hs)
  have hh : (fun x => dens classical x * S.indicator (val T) x) = S.indicator (F T) := by
    funext x;by_cases h : x ∈ S <;> simp [h,F]
  rw [hh] at hf he
  change (∫ x in S, val T x ∂classical.source) < _
  rw [← integral_indicator hs,← he]
  have hi (i : Fin 12) (_ : i ∈ Finset.univ) :
      Integrable ((band d i).indicator (F T)) := (density_integral ht).1.indicator (meas_band _ _)
  have h : (∫ x, S.indicator (F T) x) ≤ ∫ x, ∑ i, (band d i).indicator (F T) x := by
    apply integral_mono hf (integrable_finsetSum _ hi)
    intro x
    change S.indicator (F T) x ≤ ∑ i, (band d i).indicator (F T) x
    have hn (i : Fin 12) (_ : i ∈ Finset.univ) : 0 ≤ (band d i).indicator (F T) x :=
      indicator_nonneg (fun y _ => nn T y) x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi'⟩ := in_band (show x ≠ align d x from hx)
      apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ i))
      rw [indicator_of_mem hx,indicator_of_mem hi']
    rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hn
  rw [integral_finsetSum _ hi] at h
  apply lt_of_le_of_lt h
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => band_integral ht hd i)
  simp_rw [integral_indicator (meas_band d _)]
  apply lt_of_le_of_lt hl
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hu := TableBound.uniform_upper (p:=classical) (by norm_num [classical])
    (by norm_num [classical]) (by norm_num [classical])
  linarith only [spent_sum ht Strips.center distinct,hu,fees]

end Wits.Gaussian.V14.Inward
end
end

/- Source module: V14BridgeStaticPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Parameters Search Reference
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

namespace Ledger

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

theorem scale_eq (a : ℤ) (p : ZP) (j : ℕ) (x : ℝ) :
    realT j (scale a p) x = (a:ℝ) * realT j p x := by
  induction p generalizing j with
  | nil => simp [realT,scale]
  | cons c p ih =>
    rw [show scale a (c::p) = (a*c)::scale a p by rfl,realT,realT,ih,Int.cast_mul]
    ring

theorem ref_series (p : ZP) (j : ℕ) (hx : |x| ≤ 1) :
    realT j p x = (unit:ℝ) * Reference.cheb j (p.map fun z : ℤ => (z:ℝ)/unit) x := by
  induction p generalizing j with
  | nil => simp [realT,Reference.cheb]
  | cons c p ih =>
    rw [List.map_cons,realT,Reference.cheb,ih,basis (abs_le.mp hx)]
    have := unit_pos
    field_simp

theorem phase_series (n m : ℕ) (p : Fin n → ℤ) (x : ℝ) :
    realT m (List.ofFn p) x = ∑ j, (p j:ℝ) * cheb (m+j.val) x := by
  induction n generalizing m with
  | zero => simp [realT]
  | succ n ih =>
    rw [List.ofFn_succ,realT,Fin.sum_univ_succ,ih]
    simp only [Function.comp_apply,Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show m+1+j.val=m+(j.val+1) by omega]

theorem anchor_series (i : Fin 13) (y : ℝ) :
    realT 0 (cs i) y = (unit:ℝ) * cellSeries pinned i y := by
  rw [cs,scale_eq,(same_numbers i).2.2,phase_series,cellSeries,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.zero_add,phaseVar,sub_self,zero_div,series_zero]
  have h : (unit:ℝ)=(widen:ℝ)*arcScale := by norm_num [unit,widen,arcScale]
  rw [h]
  have := arith_scale
  field_simp

theorem scaled_end (i : Fin 13) :
    (widen:ℝ)*(literal i).1 = (unit:ℝ)*phaseCut pinned i.castSucc ∧
    (widen:ℝ)*(literal i).2.1 = (unit:ℝ)*phaseCut pinned i.succ := by
  rw [(same_numbers i).1,(same_numbers i).2.1,switch_zero,switch_zero,cutRef,cutRef]
  have h : (unit:ℝ)=(widen:ℝ)*arcScale := by norm_num [unit,widen,arcScale]
  rw [h]
  have := arith_scale
  constructor <;> field_simp <;> ring

theorem coordinate (s : Bool) (j : Fin 7)
    (hx : (sign s:ℝ)*u=x)
    (hz : ((sourceCard j).2.1-(sourceCard j).1:ℝ)*z =
      2*(unit:ℝ)*u-(sourceCard j).1-(sourceCard j).2.1) :
    (D (serial s j):ℝ) * localZ pinned (serial s j) x = (A s j:ℝ) + (B' s j:ℝ)*z := by
  let i := serial s j
  have hh : (D i:ℝ) = unit * phaseLength pinned i := by
    rw [D,Int.cast_mul,Int.cast_sub,mul_sub,(scaled_end i).1,(scaled_end i).2,phaseLength,mul_sub]
  have hp : 0 < phaseLength pinned i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6.57) (phase_width (θ:=pinned) (by norm_num) i)
  change (D i:ℝ)*localZ pinned i x = _
  rw [hh,localZ,mul_sub,←mul_div_assoc]
  rw [show (unit:ℝ)*phaseLength pinned i * (2*(x-phaseCut pinned i.castSucc)) /
      phaseLength pinned i = unit * (2*(x-phaseCut pinned i.castSucc)) by field_simp]
  rw [phaseLength,A,B']
  push_cast
  rw [mul_add (widen:ℝ),(scaled_end i).1,(scaled_end i).2,← hx]
  linear_combination -(sign s:ℝ)*hz

theorem fine_estimate (s : Bool) (j : Fin 7)
    (hx : (sign s:ℝ)*u=x)
    (hz : ((sourceCard j).2.1-(sourceCard j).1:ℝ)*z =
      2*(unit:ℝ)*u-(sourceCard j).1-(sourceCard j).2.1) (hb : |z| ≤ 1) :
    |realSignal pinned (serial s j) x -
      (sign s:ℝ)*Reference.cheb 0 (convertCard (sourceCard j)).2.2 z| ≤ (fineTicks j:ℝ)/10^13 := by
  let i := serial s j
  have h : (0:ℝ)< D i := by exact_mod_cast (ledger_sizes i).1
  let p := polynomial s j
  have hr : 2^p.length * ((D i:ℝ)^10 * |realT 0 (cs i) (localZ pinned i x)-realT 0 (rs s j) z|) ≤
      (modSum (fourier p):ℝ) := by
    apply le_trans _ (sharp_ev p hb)
    apply le_of_eq
    congr 1
    change _ = |ev (plus (sumT (A s j) (B' s j) (D i) 10 0 (cs i))
      (scale (-(D i^10)) (sumT 0 1 1 20 0 (rs s j)))) z|
    rw [ev_plus,ev_scale,sum_value (coordinate s j hx hz) _ (by
      rw [(ledger_sizes i).2]),
      sum_value (A:=0) (B:=1) (D:=1) (y:=z) (by simp) (rs s j)
        (by rw [(input_sizes s j).1])]
    simp only [Int.cast_one,Int.cast_neg,Int.cast_pow,one_pow,one_mul,neg_mul,←sub_eq_add_neg,
      ←mul_sub,abs_mul,abs_of_pos (pow_pos h _)]
    change _ = |(D i:ℝ)^10*realT 0 (cs i) (localZ pinned i x) - (D i:ℝ)^10*realT 0 (rs s j) z|
    rw [←mul_sub,abs_mul,abs_of_pos (pow_pos h _)]
  have he : (modSum (fourier p):ℝ)*10^13 ≤
      2^p.length*(D i:ℝ)^10 * unit * (fineTicks j:ℝ) := by
    have hl := cosine_cards s j
    rw [fineTest] at hl
    have hl' := of_decide_eq_true hl
    exact_mod_cast hl'
  have eq : realT 0 (rs s j) z =
      (unit:ℝ)*((sign s:ℝ)*Reference.cheb 0 (convertCard (sourceCard j)).2.2 z) := by
    rw [rs,scale_eq,ref_series _ _ hb,mul_left_comm]
    simp only [convertCard]
  rw [anchor_series,eq,←mul_sub,abs_mul,abs_of_pos unit_pos,←mul_assoc,
    ←mul_assoc] at hr
  have hp := mul_pos (mul_pos (show (0:ℝ)<2^p.length by positivity) (pow_pos h 10)) unit_pos
  apply le_of_mul_le_mul_left _ hp
  exact hr.trans (by rw [←mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<10^13)];exact he)

theorem fine_branch (s : Bool) (j : Fin 7)
    (hx : (sign s:ℝ)*u=x) (hu : u ∈ Icc (sourcePiece j).1 (sourcePiece j).2.1) :
    |realSignal pinned (serial s j) x - (sign s:ℝ)*branch (sourcePiece j) u| ≤
      (fineTicks j:ℝ)/10^13 := by
  let c := sourceCard j
  let z := (2*u-(convertCard c).1-(convertCard c).2.1)/((convertCard c).2.1-(convertCard c).1)
  have hp : (c.1:ℝ) < c.2.1 := by exact_mod_cast (input_sizes s j).2
  have ht : (convertCard c).1 < (convertCard c).2.1 :=
    div_lt_div_of_pos_right hp unit_pos
  rw [←input_eq] at hu ⊢
  have hb : |z| ≤ 1 := by
    rw [abs_le]
    unfold z
    rw [le_div_iff₀ (sub_pos.mpr ht),div_le_iff₀ (sub_pos.mpr ht)]
    constructor <;> linarith only [hu.1,hu.2]
  have hz : ((c.2.1:ℝ)-c.1)*z = 2*(unit:ℝ)*u-c.1-c.2.1 := by
    have he := (div_eq_iff (sub_pos.mpr ht).ne').mp (show
      (2*u-(convertCard c).1-(convertCard c).2.1)/((convertCard c).2.1-(convertCard c).1) = z from rfl)
    change 2*u-c.1/(unit:ℝ)-c.2.1/(unit:ℝ) = z*(c.2.1/(unit:ℝ)-c.1/(unit:ℝ)) at he
    have := unit_pos
    field_simp at he
    linarith only [he]
  exact fine_estimate s j hx hz hb


end Ledger
end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeActionIntegral -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}

/-- The loss has small global integral. The optimal conditional cost is
    charged only on the union of the small intervals. -/
def charge (T : ℝ → ℝ) (d : Fin 12 → ℝ) (x : ℝ) :=
    2*(moved (align d)).indicator (val T) x + loss T x

theorem charge_nn (ht : T ∈ classical.canonical) (d : Fin 12 → ℝ) (x : ℝ) :
    0 ≤ charge T d x :=
  add_nonneg (mul_nonneg (by norm_num) (indicator_nonneg (fun y _ => pos T y) _)) (loss_nn ht x)

theorem charge_on (hx : x ∈ moved (align d)) :
    charge T d x = line T x (T x) + line T x (I94 x) := by
  rw [charge,indicator_of_mem hx,loss]
  change 2*line T x (T x) + _ = _
  ring

theorem charge_total (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Integrable (charge T d) classical.source ∧
    (∫ x, charge T d x ∂classical.source) ≤ 2*1.65e-10 + 1.79e-14 := by
  have hm := (covers hd).moved_meas
  have hi := ((finite ht).indicator hm).const_mul (2:ℝ)
  obtain ⟨hl,_,hb⟩ := loss_total ht hd hoff
  refine ⟨hi.add hl,?_⟩
  unfold charge
  rw [integral_add hi hl,integral_const_mul,integral_indicator hm]
  linarith only [switch_energy ht hd,hb]

theorem integrate_action (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d)
    {f : ℝ → ℝ} (hf : Integrable f classical.source) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hin : ∀ x, x ∈ mid → x ∈ moved (align d) → f x ≤ b*charge T d x)
    (hout : ∀ x, x ∈ mid → x ∉ moved (align d) → f x ≤ a*(firstError T x)^2) :
    (∫ x in mid, f x ∂classical.source) ≤ a*(1.47e-9)^2+b*(2*1.65e-10 + 1.79e-14) := by
  have ho : Bound classical.source (offStrip T (align d)) 1.47e-9 := hoff
  obtain ⟨hi,hb'⟩ := charge_total ht hd hoff
  let g := fun x => a*(offStrip T (align d) x)^2+b*charge T d x
  have hg : Integrable g classical.source := (ho.int.const_mul a).add (hi.const_mul b)
  rw [← integral_indicator mid_meas]
  apply le_trans (b := ∫ x, g x ∂classical.source)
  · apply integral_mono (hf.indicator mid_meas) hg
    intro x
    have h₁ := mul_nonneg ha (sq_nonneg (offStrip T (align d) x))
    have h₂ := mul_nonneg hb (charge_nn ht d x)
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h]
      by_cases hm : x ∈ moved (align d)
      · exact (hin x h hm).trans (le_add_of_nonneg_left h₁)
      apply le_trans _ (le_add_of_nonneg_right h₂)
      rw [offStrip,indicator_of_mem (show x ∈ mid \ moved (align d) from ⟨h,hm⟩)]
      exact hout x h hm
    rw [indicator_of_notMem h]
    exact add_nonneg h₁ h₂
  unfold g
  rw [integral_add (ho.int.const_mul a) (hi.const_mul b),integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ho.sq ha) (mul_le_mul_of_nonneg_left hb' hb)

theorem motion_clean (ht : T ∈ classical.canonical) (hx : x ∈ mid) :
    pair T x ≤ (2400:ℝ)^2 * (firstError T x)^2 := by
  have h := reference45 (show |x| ≤ 49.4 from le_of_not_gt hx)
  by_cases hv : |T x| ≤ 46
  · have hm := (move_bound ht hv (show |I94 x| ≤ 46 by linarith only [h])).sq
    rw [abs_sub_comm,mul_pow,sq_abs] at hm
    exact hm
  have h₁ : line T x (T x) ≤ 105 := mid_energy ht (le_of_not_gt hx)
  unfold firstError
  linarith only [unit_separation h hv,second_by_rows ht x,h₁,estimate ht hx h]

end Wits.Gaussian.V14.Inward
end
end

/- Source module: V14BridgeCleanActions -/
@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central Remote
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}


theorem first_rms (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    rms classical.source (firstError T) < 1.29e-4 := by
  have hi : MemLp I94 2 classical.source :=
    (memLp_two_iff_integrable_sq reference_meas.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 (reference_feasible classical)).1
  have hj : MemLp T 2 classical.source :=
    (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 ht.1).1
  have hk : Integrable (fun x => (firstError T x)^2) classical.source :=
    (memLp_two_iff_integrable_sq (hi.sub hj).aestronglyMeasurable).mp (hi.sub hj)

  have hm := integrate_action ht hd hoff hk (a:=1) (b:=50) (by norm_num) (by norm_num)
    (fun x _ hx => by rw [charge_on hx];exact first_by_rows T x) (fun _ _ _ => by simp)
  have he := masked_integral outside_meas (first_tail ht)
  unfold rms
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1.29e-4)).mpr
  rw [← integral_add_compl outside_meas hk]
  exact (add_le_add he hm).trans_lt (by norm_num)


theorem movement (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Bound Reference.law (ClassicalBounds.compare T (classical.fit T)) 1.315e-4 := by
  let g := ClassicalBounds.compare T (classical.fit T)
  have hm : Measurable g := by
    have hg := ht.1.recv
    have hs := ht.1.sig
    have hr := reference_meas
    unfold g ClassicalBounds.compare executed;fun_prop
  have hi : Integrable (fun w => (g w)^2) Reference.law :=
    second_moment ht (feasible_cross ht)

  let f := pair T
  have hf : Integrable f classical.source := hi.integral_prod_left
  have hc := integrate_action ht hd hoff hf (a:=2400^2) (b:=52) (by norm_num) (by norm_num)
    (fun x _ hx => by rw [charge_on hx];exact second_by_rows ht x)
    (fun _ hx _ => motion_clean ht hx)
  have he : (∫ x in outside, f x ∂classical.source) ≤ (2.41e-9)^2 := by
    rw [show (∫ x in outside, f x ∂classical.source) =
      (∫ w in pairs, (g w)^2 ∂Reference.law) from (by_source hi).symm]
    exact masked_integral (show MeasurableSet pairs from measurable_fst outside_meas) (moving_tail ht)
  refine ⟨hm,hi,?_⟩
  rw [Reference.law,integral_prod _ hi]
  change (∫ x, f x ∂classical.source) ≤ _
  rw [← integral_add_compl outside_meas hf]
  exact (add_le_add he hc).trans (by norm_num)


/-- No assumptions on the values of either signal or the two posterior risks
    on the mismatched strips. The comparison outside the strips is explicit. -/
theorem actions_from_clean (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    conclusion T := by
  obtain ⟨h1,h2⟩ := obs_small ht hd hoff
  have h := (movement ht hd hoff).add h1 (by norm_num) (by norm_num)
  have he : (fun w => ClassicalBounds.compare T (classical.fit T) w + obsDiff (classical.fit T) w) =
      secondError T (classical.fit T) := by
    funext w; unfold secondError ClassicalBounds.compare obsDiff;ring
  rw [he] at h
  obtain ⟨_,hc,hc'⟩ := loss_total ht hd hoff
  rw [hc] at hc'
  exact ⟨first_rms ht hd hoff,(h.rms_le (by norm_num)).trans_lt (by norm_num),h2,hc'⟩

/-- A hypothesis of the next theorem. -/
def clean_windows :=
  ∀ U ∈ classical.canonical, ∃ T ∈ classical.canonical,
    (U =ᵐ[classical.source] T ∨ U =ᵐ[classical.source] flipLaw T) ∧
    ∃ d, narrow d ∧ clean T d

theorem every_signal {S h : ℝ → ℝ} (hc : clean_windows)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    conclusion S := by
  apply Orient.lift_optimal _ hs hp
  intro U hu
  obtain ⟨T,ht,hU,d,hd,hoff⟩ := hc U hu
  exact ⟨T,ht,hU,actions_from_clean ht hd hoff⟩

end Wits.Gaussian.V14.Inward
end
end

/- Source module: V14BridgeBranchBudget -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

theorem off_tight {d : Fin 12 → ℝ} {g : ℝ → ℝ} (ht : T ∈ classical.canonical) (hd : narrow d)
    (hg : Bound classical.source g (5.8e-11))
    (he : ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align d) →
        |I94 x-T x| ≤ |g x| + (1.4e-9) + farCharge x) :
    Bound classical.source (offStrip T (align d)) 1.47e-9 := by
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

/-- A remaining comparison between two explicitly specified polynomials
    on each correctly matched branch. T does not appear in this test. -/
def polyCheck (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) : Prop :=
  ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align (offset θ v)) →
    |I94 x-realSignal θ (l x) x| ≤ 1.4e-9 + farCharge x

theorem reduced_actions (ht : T ∈ classical.canonical) (hl : labelsOk θ v l)
    (hm : Measurable l) (hp : polyCheck θ v l)
    (hθ : |θ-pinned| < 9.685e-10)
    (hs : Fine.size (Vcost θ v) (Wcost T θ v l) ≤ 2.344e-12) :
    narrow (offset θ v) ∧ clean T (offset θ v) ∧ conclusion T := by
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
  have hc : clean T (offset θ v) := by
    apply off_tight ht hd hg
    filter_upwards [hp] with x hx
    intro h
    rw [residualD,adjustment,indicator_of_mem h.1,indicator_of_mem h.1,raised,
      sub_add_eq_sub_sub,sub_add_cancel,abs_sub_comm (T x)]
    linarith only [abs_sub_le (I94 x) (realSignal θ (l x) x) (T x),hx h]
  exact ⟨hd,hc,actions_from_clean ht hd hc⟩

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeArgumentRange -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

theorem inner_rank : ∀ j : Fin 14, j ≠ 0 → j ≠ 13 → ∃ k, j = rank k := by
  decide +kernel

theorem local_range (hθ : |θ-pinned| ≤ 9.685e-10)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (hl : labelsOk θ v l) (hx : x ∈ mid) :
    |localZ θ (l x) x| ≤ 1.00061 := by
  let i := l x
  have hθ' := hθ.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)
  have hv (j : Fin 14) (h₀ : j ≠ 0) (h₁ : j ≠ 13) : |v j| ≤ 0.002 := by
    obtain ⟨k,rfl⟩ := inner_rank j h₀ h₁
    apply (velocity hθ' hs k).trans
    have cap (j : Fin 6) : (inputCap j:ℝ)/10^14 ≤ 0.002 := by
      fin_cases j <;> norm_num [inputCap,Matrix.cons_val]
    exact cap _
  have h : x ∈ Icc (phaseCut θ i.castSucc + v i.castSucc)
      (phaseCut θ i.succ + v i.succ) := hl x hx
  have hD : |x| ≤ 49.4 := le_of_not_gt hx
  have hL : phaseCut θ i.castSucc - 0.002 ≤ x := by
    by_cases h0 : i.castSucc = 0
    · rw [h0]
      have he : phaseCut pinned 0 = -49.4 := by
        rw [switch_zero,cutRef,show cutZ 0 = -39520000000000000000000 by decide +kernel]
        norm_num [arcScale]
      linarith only [(abs_le.mp (cut_speed hθ 0)).2,he,(abs_le.mp hD).1]
    have hb : i.castSucc ≠ 13 := by intro hh;have h' := congrArg Fin.val hh; simp at h';omega
    linarith only [h.1,(abs_le.mp (hv _ h0 hb)).1]
  have hR : x ≤ phaseCut θ i.succ + 0.002 := by
    by_cases h0 : i.succ = 13
    · rw [h0]
      have he : phaseCut pinned 13 = 49.4 := by
        rw [switch_zero,cutRef,show cutZ 13 = 39520000000000000000000 by decide +kernel]
        norm_num [arcScale]
      linarith only [(abs_le.mp (cut_speed hθ 13)).1,he,(abs_le.mp hD).2]
    have hb : i.succ ≠ 0 := Fin.succ_ne_zero i
    linarith only [h.2,(abs_le.mp (hv _ hb h0)).2]
  have hp := phase_width hθ i
  have hp' : 0 < phaseLength θ i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6.57) hp
  change |localZ θ i x| ≤ _
  rw [localZ,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp']
    linarith only [hL,hp]
  rw [sub_le_iff_le_add,div_le_iff₀ hp']
  unfold phaseLength at hp ⊢
  linarith only [hR,hp]

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeActionGeometry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

namespace Ledger
theorem physical_at_pin (i : Fin 13) (hz : x ≠ 0) (hc : signedCell i x) :
    |I94 x-realSignal pinned i x| ≤ (if outside i then 7e-8 else 3e-13) ∧
    (outside i → x ∈ remote) := by
  obtain ⟨s,j,rfl,hsg,hj⟩ := hc
  have eq : I94 x = (sign s:ℝ)*branch (sourcePiece j) (|x|) := by
    rw [←chosen j hj,I94,Reference.odd,if_neg hz]
    cases s
    · simp [sign] at hsg ⊢
      have hn : x < 0 := by linarith only [abs_pos.mpr hz,hsg]
      rw [if_neg (not_lt.mpr hn.le),abs_of_neg hn]
    · simp [sign] at hsg ⊢
      rw [if_pos (lt_of_le_of_ne hsg hz.symm),abs_of_nonneg hsg]
  have he : outside (serial s j) ↔ j.val=6 := by
    unfold outside serial
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  constructor
  · rw [eq,abs_sub_comm,if_congr he rfl rfl]
    apply (fine_branch s j hsg (Ioo_subset_Icc_self hj)).trans
    unfold fineTicks
    split_ifs <;> norm_num
  · intro h
    have heq : j = 6 := Fin.ext (he.mp h)
    subst j
    exact lt_trans (show 40.36 < pc6.1 by norm_num [pc6]) hj.1

theorem budget_at_pin (i : Fin 13) (hz : x ≠ 0) (hc : signedCell i x) :
    |I94 x-realSignal pinned i x| ≤ 3e-13 + farCharge x := by
  obtain ⟨hb,he⟩ := physical_at_pin i hz hc
  by_cases h : outside i
  · rw [if_pos h] at hb
    rw [farCharge,indicator_of_mem (he h)]
    linarith only [hb]
  rw [if_neg h] at hb
  exact hb.trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by norm_num) x))

end Ledger

/-- The previous polynomial-comparison input is now a conclusion. The
    estimates use the pinned polynomial and the small phase variation. -/
theorem physical_match (hθ : |θ-pinned| ≤ 9.685e-10)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (hl : labelsOk θ v l) :
    polyCheck θ v l := by
  have hd := narrow_for_phase (hθ.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)) hs
  filter_upwards [Ledger.signed_ae hd hl] with x hx
  intro hm
  obtain ⟨hz,hc⟩ := hx hm
  have h₁ := Ledger.budget_at_pin _ hz hc
  have h₂ := drift hθ (l x) (local_range hθ hs hl hm.1)
  rw [abs_sub_comm] at h₂
  apply (abs_sub_le _ (realSignal pinned (l x) x) _).trans
  apply (add_le_add h₁ h₂).trans
  split_ifs <;> linarith

/-- The action part needs only a measurable description of the displaced
    cells and the two small scalars. There is no local range, risk, lift,
    polynomial accuracy or signal-error bound assumed here. -/
theorem actions_of_geometry (ht : T ∈ classical.canonical) (hl : labelsOk θ v l)
    (hm : Measurable l) (hθ : |θ-pinned| < 9.685e-10)
    (hs : Fine.size (Vcost θ v) (Wcost T θ v l) ≤ 2.344e-12) :
    narrow (offset θ v) ∧ clean T (offset θ v) ∧ conclusion T :=
  reduced_actions ht hl hm (physical_match hθ.le hs hl) hθ hs

end Wits.Gaussian.V14.Inward.Arc
end
end

/- Source module: V14BridgeConcrete61 -/
@[expose] public section

/- v14 Theorem 6.1. Entry points for the action implication, the price
   implication and a version of the theorem with hypotheses. The version
   without them is in `WitsBenchmark/Final.lean`. -/
open MeasureTheory Set Filter
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference Arc Remote Allocation TwoPass SplitTotals
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T S h : ℝ → ℝ}

def radius (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
    Fine.size (Vcost θ (Arc.interior v)) (Wcost T θ (Arc.interior v) (label θ v))

/-- An action estimate, independent of all cost and quadrature certificates.
    The two hypotheses besides optimality are the phase and central radius. -/
theorem actions_of_radius (ht : T ∈ classical.canonical)
    (hθ : |θ-pinned| < 9.685e-10) (hs : radius T θ v ≤ 2.344e-12) :
    rms classical.source (firstError T) < 1.29e-4 ∧
    rms Reference.law (secondError T (classical.fit T)) < 1.32e-4 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 ∧
    classical.cost I94 (classical.fit T)-classical.optimum ≤ 1.79e-14 :=
  (actions_of_geometry ht (label_correct hθ.le v) (index_meas _ _ _) hθ hs).2.2

def debit (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  inside classical TwoPass.D T - Fine.sharp |θ-pinned|
    (Vcost θ (Arc.interior v)) (Wcost T θ (Arc.interior v) (label θ v))

/-- Open analytic tests for a particular optimizer. The central test refers
    to the restricted objective, not to the global optimum. -/
structure Tests (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  central : benchmark - debit T θ v < 4.32112013e-23
  exterior1 : radius T θ v ≤ 4.276e-11 → comparisons T row1
  exterior2 : radius T θ v ≤ 3.263e-12 → comparisons T row2

theorem tests_from_core {j : ℝ} (hr : benchmark-j < 4.32112013e-23)
    (hc : j + Fine.sharp |θ-pinned| (Vcost θ (Arc.interior v))
      (Wcost T θ (Arc.interior v) (label θ v)) ≤ inside classical TwoPass.D T)
    (h₁ : radius T θ v ≤ 4.276e-11 → comparisons T row1)
    (h₂ : radius T θ v ≤ 3.263e-12 → comparisons T row2) : Tests T θ v := by
  refine ⟨?_,h₁,h₂⟩
  unfold debit
  linarith only [hr,hc]

theorem from_tests (ht : T ∈ classical.canonical) (hc : Tests T θ v) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    |θ-pinned| < 9.685e-10 ∧ radius T θ v ≤ 2.344e-12 ∧ conclusion T := by
  let V := Vcost θ (Arc.interior v)
  let W := Wcost T θ (Arc.interior v) (label θ v)
  have h₀ := (discard ht.1 mass_D measurableSet_Icc).trans_eq ht.2.1
  have he (b : ℝ) (h : twoSides classical TwoPass.D T b) :
      2*b ≤ classical.optimum-inside classical TwoPass.D T := by
    rw [← ht.2.1]
    exact physical ht.1 mass_D measurableSet_Icc h
  have h₁ (hr : Fine.size V W ≤ 4.276e-11) :
      2*2.1503250588e-23 ≤ classical.optimum-inside classical TwoPass.D T := by
    apply he
    rw [show (2.1503250588e-23:ℝ) = (↑(21503250588:ℕ):ℝ)/10^33 by norm_num]
    exact price_from_bins (hc.exterior1 hr) bound1
  have h₂ (hr : Fine.size V W ≤ 3.263e-12) :
      2*2.1557988283e-23 ≤ classical.optimum-inside classical TwoPass.D T := by
    apply he
    rw [show (2.1557988283e-23:ℝ) = (↑(21557988283:ℕ):ℝ)/10^33 by norm_num]
    exact price_from_bins (hc.exterior2 hr) bound2
  have hs : debit T θ v + Fine.sharp |θ-pinned| V W ≤ inside classical TwoPass.D T :=
    (sub_add_cancel _ _).le
  obtain ⟨hu,ha,hv⟩ := TwoPass.close (sub_pos.mp eq_6_4_left).le hs hc.central h₀ h₁ h₂
  rw [abs_abs] at ha
  exact ⟨TailPair.eq_6_4_left_explicit,hu,ha,hv,actions_of_radius ht ha (v:=v) hv⟩

/-- A single witness suffices for the value. This implication says nothing
    about the actions of other optimal signals. -/
theorem price_of_one (hi : ReferenceInterval benchmark) (ht : T ∈ classical.canonical)
    (hc : Tests T θ v) : FineInterval classical.optimum := by
  have hu := (from_tests ht hc).2.1
  exact fine_cost hi eq_6_4_left (by linarith only [hu])

/-- A hypothesis of the theorems below. Different optimizers may have different
    witnesses and may need different orientations. -/
def AllTests :=
  ∀ U ∈ classical.canonical, ∃ T ∈ classical.canonical,
    (U =ᵐ[classical.source] T ∨ U =ᵐ[classical.source] flipLaw T) ∧
    ∃ θ v, Tests T θ v

theorem all_signals (hw : AllTests)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    (4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26) ∧
    conclusion S := by
  obtain ⟨r,hr,_⟩ := classical.exact_optimal_rep hs hp
  obtain ⟨T,ht,_,θ,v,hc⟩ := hw _ (classical.in_canonical hr).1
  obtain ⟨hl,hu,_⟩ := from_tests ht hc
  refine ⟨⟨hl,hu⟩,Orient.lift_optimal ?_ hs hp⟩
  intro U hU
  obtain ⟨A,hA,he,φ,w,hc'⟩ := hw U hU
  exact ⟨A,hA,he,(from_tests hA hc').2.2.2.2⟩

/-- The exact printed conclusion, assuming AllTests. `WitsBenchmark/Final.lean`
    proves it without this assumption.
    The reference interval is an additional input only for the decimals. -/
theorem theorem61 (hi : ReferenceInterval benchmark) (hw : AllTests)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 := by
  obtain ⟨⟨_,h₂⟩,h₄,h₅,h₆,_⟩ := all_signals hw hs hp
  have h₃ := fine_cost hi eq_6_4_left (by linarith only [h₂])
  simp only [sub_sub_sub_cancel_right]
  refine ⟨eq_6_4_left,h₂.trans (by norm_num),h₄.trans (by norm_num),?_,?_,h₃⟩
  · unfold rms secondError at h₅
    simp only [rms,executed,recv,Parameters.fit] at h₅ ⊢
    apply lt_trans _ (by norm_num : (1.32e-4:ℝ) < 1.7e-4)
    simpa only [sub_sq_comm] using h₅
  · unfold rms obsDiff at h₆
    simp only [rms,executed,recv,Parameters.fit] at h₆ ⊢
    simpa only [sub_sq_comm] using h₆

end Wits.Gaussian.V14.Inward
end
end
