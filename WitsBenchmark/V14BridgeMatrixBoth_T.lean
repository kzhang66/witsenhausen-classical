/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14BridgeJointCharges_M

public import WitsBenchmark.V14BridgeMatrixMirror_M

/- Source module: V14BridgeJointTrim -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Outer.Debit.Region

theorem index_strict (c : Fin 14 → ℝ) (n : ℕ) (h : n < 13)
    (hx : c 0 < x) : c (Arc.indexUpTo c n h x).castSucc < x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Arc.indexUpTo]
    split
    next => exact ih (by omega)
    next hh => exact lt_of_not_ge hh

theorem same_law (b : Region classical T h θ benchmark c u) (hx : x ∈ kept) :
    err T θ (moves θ c) x = stopped T 48.5 x - anchorSignal θ c x := by
  have hm : x ∈ Icc (-49.4:ℝ) 49.4 := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hx' : x ∈ ClassicalBounds.mid := by rw [core_mid]; exact hm
  have hl : c 0 < x := by rw [b.moved.1];linarith only [hx.1]
  have hr : x ≤ c ⟨12+1, by decide⟩ := by
    change x ≤ c 13
    rw [b.moved.2.1];exact hm.2
  have he : Arc.interior (moves θ c) = moves θ c := by
    obtain ⟨h₀,_,h₁⟩ := immobile b.moved
    funext j
    rw [Arc.interior]
    split
    next h' => rcases h' with rfl|rfl;exact h₀.symm;exact h₁.symm
    rfl
  let k := Arc.indexUpTo c 12 (by decide) x
  have hcell : x ∈ Ioc (c k.castSucc) (c k.succ) :=
    ⟨index_strict c 12 (by decide) hl,(Arc.index_mem c 12 (by decide) hl.le hr).2⟩
  have hc : Cuts c :=
    (Outer.Local13.family (small_argument (b.phaseBound.trans (by norm_num)))).cuts c b.moved
  rw [err,Arc.residualD,indicator_of_mem hx',same_profile,Arc.label,he,same_displaced,reroute,
      stopped,if_neg (not_lt.mpr hx.2),if_neg (by linarith only [hx.1]),anchorSignal,
      piecewise_eq hc hcell,local_eq,shifts]
  rfl

theorem restrict_error (b : Region classical T h θ benchmark c u)
    (ha : Admissible (classical.source.restrict (Icc (-49.4) 49.4)) (stopped T 48.5) h) :
    trimmed T θ (moves θ c) ≤ rowError classical T θ c 48.5 := by
  apply Real.sqrt_le_sqrt
  have hsub : kept ⊆ Icc (-49.4:ℝ) 49.4 :=
    fun _ hx => ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set (admissible_norm ha θ c)
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ hx => hsub hx))
  apply setIntegral_congr_fun (show MeasurableSet kept from measurableSet_Icc)
  intro x hx
  exact congrArg (fun y : ℝ => y^2) (same_law b hx)

theorem price (b : Region classical T h θ benchmark c u)
    (g₁ : gramBound classical T θ c 47) (g₂ : gramBound classical T θ c 48.5) :
    Reach.budget θ (moves θ c) (trimmed T θ (moves θ c)) := by
  have hf := (b.first_comparison g₁).2.2.2
  have hw (s : Bool) : orient s T 48.5 - u s < 0.5 :=
    ((hf s).2.2.2 _ ⟨by linarith only [(hf s).1.2],le_rfl⟩).2
  obtain ⟨hp,ha⟩ := b.end_budget (by norm_num) hw (d:=11.2)
    (fun s => Or.inr ⟨rfl,by linarith only [(hf s).2.2.1],rfl⟩) g₂
  rw [Reach.budget]
  have hb := restrict_error b ha
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2) (by norm_num))) ?_
  rw [total_eq b.moved]
  exact hp

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/- Source module: V14BridgeMatrixBoth_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
variable {s i : Bool} {j : Bin} {w z : Window} {e : ℝ}
def outward (w : Window) (s : Bool) := if s then w else reflected w

theorem zone_of (s : Bool) (w : Window) (x : ℝ) :
    x ∈ (outward w s).zone ↔ dir s x ∈ w.zone := by cases s <;> rfl

theorem density_of (s : Bool) (w : Window) (x : ℝ) :
    (outward w s).density x = w.density (dir s x) := by cases s <;> rfl

theorem mean_of (s : Bool) (w : Window) (x : ℝ) :
    (outward w s).upper x = w.upper (dir s x) := by cases s <;> rfl

theorem meas_zone (s : Bool) (hw : MeasurableSet w.zone) : MeasurableSet (outward w s).zone := by
  cases s
  · exact hw.preimage measurable_neg
  exact hw

theorem inside_obs {x : ℝ} (h : 0 < dir s x) : x ∈ obs s := by
  cases s
  · change 0 < -x at h
    exact not_lt.mpr (show x ≤ 0 by linarith only [h])
  exact h

/-- A single pair of bounds on [38,53] per physical side. No second
    posterior statement on [47,53] is needed. -/
def bands (s : Bool) (T : ℝ → ℝ) (i : Bool) :=
  ∀ x, dir s x ∈ Icc (38:ℝ) 53 →
    lowerDensity (rates i) (dir s x) ≤ innerObs classical TwoPass.D T x ∧
    signed s (innerFit classical TwoPass.D T) x ≤ upperMean (rates i) (dir s x)

theorem valid_both (h : bands s T i) :
    Valid s T (outward (lowWindow i) s) ∧ Valid s T (outward (highWindow i) s) := by
  have hl {x : ℝ} (hx : x ∈ (outward (lowWindow i) s).zone) :
      dir s x ∈ Icc (38:ℝ) 53 := (zone_of _ _ _).mp hx
  have hu {x : ℝ} (hx : x ∈ (outward (highWindow i) s).zone) :
      dir s x ∈ Icc (47:ℝ) 53 := (zone_of _ _ _).mp hx
  have hh {x : ℝ} (hx : x ∈ (outward (highWindow i) s).zone) :
      dir s x ∈ Icc (38:ℝ) 53 := ⟨le_trans (by norm_num : (38:ℝ) ≤ 47) (hu hx).1,(hu hx).2⟩
  constructor
  · refine ⟨meas_zone _ measurableSet_Icc,fun x hx => inside_obs (lt_of_lt_of_le
        (by norm_num : (0:ℝ)<38) (hl hx).1),?_,?_,?_⟩
    · intro x hx
      rw [density_of];exact low_pos i _
    · intro x hx
      rw [density_of];exact (h _ (hl hx)).1
    · intro x hx
      rw [mean_of];exact (h _ (hl hx)).2
  refine ⟨meas_zone _ measurableSet_Icc,fun x hx => inside_obs (lt_of_lt_of_le
      (by norm_num : (0:ℝ)<47) (hu hx).1),?_,?_,?_⟩
  · intro x hx
    rw [density_of]
    exact mul_nonneg (rates_ok i).1.le (phi_pos _ _).le
  · intro x hx
    rw [density_of]
    exact (high_le i _ (hu hx).1).1.trans (h _ (hh hx)).1
  · intro x hx
    rw [mean_of]
    exact (h _ (hh hx)).2.trans (high_le i _ (hu hx).1).2


end Wits.Gaussian.V14.RayProof
end
end
