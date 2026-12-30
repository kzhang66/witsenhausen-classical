/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.SplitRows
public import WitsBenchmark.SplitPrice
public import WitsBenchmark.WinFinal_T_M

public import WitsBenchmark.LEWeight

public import WitsBenchmark.B13

/- Source module: SplitFinal_T -/
@[expose] public section

/-! E.18 split, part 3: the digits and Theorem 6.1 from separate premises.
(a) `ArcPrice`: the cost along the arc. (b) `LateRows`: residual rows for phases from `cut = 3.177` to 3.348, and `WideNear`.
(c) `EarlyLoose`: rows with tolerance 1e-8 below `cut`. The full `ArcData` does not occur. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Split
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Moving.Matrix.Translate (Table node12 mid12)
open MovingPanels (own)
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
open Need (WideNear LateArc EarlyWindow)

set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ}

/-! ### The premises -/

/-- (a) The cost along the arc: a one-sided bound of the first derivative below `cut`; second-derivative tests on `[cut, 3.348]`; the
price and the slope at the phase itself. -/
structure ArcPrice : Prop where
  slope : ∀ t ∈ Icc (0:ℝ) cut, deriv arcCost t ≤ 3e-8-2.24e-7*Real.sin (PhasePrices.ω*t)
  first : ∀ t ∈ Icc cut phase, PhasePrices.Test arcCost t 1.7e-8
  next : ∀ t ∈ Icc phase 3.348, PhasePrices.Test arcCost t 2.8e-8
  anchor : 1.17127e-16 < arcCost phase-benchmark
  edge : deriv arcCost phase ∈ Ioo (2.60e-16:ℝ) 2.602e-16

/-- (b) The residual rows from `c` on. Tolerances `1.2e-10`, `2e-10` instead of `1e-12`, `1e-11` and `3e-12`: the loss of `8.9e-17`
still fits under the margin `1.1e-16` of the price. -/
def LateRows (c : ℝ) : Prop := ∀ t ∈ Icc c 3.348, Rows t 1.2e-10 2e-10 5e-11

/-- (c) The coarse rows below `c`. -/
def EarlyLoose (c : ℝ) : Prop := ∀ t, 0 ≤ t → t < c → Rows t 1e-8 1e-8 1e-8

theorem ArcPrice.late (h : ArcPrice) (h0 : cut ≤ θ) (h1 : θ ≤ 3.348) : benchmark+1.1e-16+Fill.pen θ ≤ arcCost θ := by
  rcases le_total θ phase with hh | hh
  · exact late_price (j:=arcCost) (I:=benchmark) (a:=cut) (by unfold cut PhasePrices.d; norm_num) ⟨h0,hh⟩ h.first h.anchor.le h.edge.2.le
  · exact next_price (j:=arcCost) (I:=benchmark) (b:=3.348) (by unfold PhasePrices.d; norm_num) ⟨hh,h1⟩ h.next h.anchor.le
      ((by norm_num : (0:ℝ) ≤ 2.60e-16).trans h.edge.1.le)

theorem ArcPrice.early (h : ArcPrice) (h0 : 0 ≤ θ) (h1 : θ ≤ 3.1838) : benchmark+1.1e-9 ≤ arcCost θ := by
  rcases le_total θ cut with hh | hh
  · refine early_price (j:=arcCost) (I:=benchmark) (fun t ht => ⟨Outer.Arc.Endpoint.Right.arc_regular
      ⟨ht.1,ht.2.trans (by unfold cut phase; norm_num)⟩,h.slope t ht⟩) ?_ h0 hh
    exact h.late le_rfl (by unfold cut; norm_num)
  · have a := h.late hh (h1.trans (by norm_num))
    have b : 1.1e-9 ≤ Fill.pen θ := mid_floor hh h1
    linarith only [a,b]

/-! ### Below `c` -/

def loose_credit (θ : ℝ) (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel) (j V : ℝ) : Prop :=
  let U := Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)
  let A := error 1e-8 1e-8 V
  let G := max (TrialCost.score classical 44 U-A) 0
  j+(0.0001*V^2+G^2/(4/101))-5.6*A*V-1.35*1e-8*V ≤ Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 U

/-- The credit of a trial with coarse rows, for any lift window `s`, scales `l` and rows whose margin is at least the weak one. -/
theorem loose_of_rows (h : Rows θ 1e-8 1e-8 1e-8) (hj0 : classical.optimum+1.1e-9 ≤ arcCost θ)
    (hₗ : 0 ≤ θ) (hᵣ : θ ≤ 3.355) (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) (s : Fin 32) {l : Fin 8 → ℝ} {P : MovingPanels.Panel}
    (b : Box true (shortCuts θ) (delta12 θ x))
    (hh : Controls classical (shortCuts θ) (delta12 θ x) (shortTrial s θ (delta12 θ x)))
    (hm : Forms classical P l (delta12 θ x) (shortTrial s θ (delta12 θ x)))
    (hw : 0 ≤ MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x)) →
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) false^2+
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) true^2 ≤
      MovingPanels.form (MovingPanels.lower P) (MovingPanels.magnitude l (delta12 θ x))-
        MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x))/(4/101)) :
    loose_credit θ x s (classical.optimum+1.1e-9) (total classical (shortCuts θ) (delta12 θ x)) := by
  have hp : classical.σ = 5 := rfl
  have h₀ := (short_ends θ).1
  have h₁ := (short_ends θ).2
  have r := short_grid hₗ hᵣ s hv.cap
  have hL : (0:ℝ) < 44 := by norm_num
  obtain ⟨he,hg,hj',hs⟩ := h.initial (fun i => (hv.cap i).trans (by norm_num)) r
  have R := canonical_rows hp hL r h₀ h₁
  have q := partition r h₀ h₁
  have I := initial hp hL r q (by norm_num : (0:ℝ) ≤ 1e-8) hg hj'
    (fun t ht i x hx => hs t ht i x (by simpa only [q.left,q.right] using! hx))
  let C := shortTrial s θ (delta12 θ x)
  let V := total classical (shortCuts θ) (delta12 θ x)
  let A := error 1e-8 1e-8 V
  let M := MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x))
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hw' : (∑ i, Central.dens classical (shortCuts θ i)*(delta12 θ x i)^2) = V^2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  have init (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      V13.Flow.fieldNorm C (Central.dens classical) t (V13.Flow.Gfield C (Central.dens classical) 0.04 0) ≤ A := by
    rw [R.origin t ht]
    refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,?_⟩
    apply extended hp b ht hV hw' (R.initial 0 (by norm_num)).integrable_sq
      (R.initial t ht).integrable_sq I.err
    filter_upwards [R.off t ht,I.strip t ht] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨hj,hM,hscore⟩ := integrated hp r b hV hw' (by norm_num : (0:ℝ) ≤ 1e-8) I.trace hh init hm.1 hm.2
  rw [R.cost] at hj
  rw [R.terminal] at hscore
  change _ ≤ Outer.fittedJ (mu classical 44) 0.04 (signal C (edges C) 1) at hj
  change TrialCost.score classical 44 (signal C (edges C) 1) ≤ _ at hscore
  have hsig : signal C (edges C) 1 = Outer.Rows.Twelve.piecewise s x (Outer.Arc.argument θ) := short_signal hx s
  rw [hsig] at hj hscore
  have hg' := pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_iff_le_add'.mpr hscore) (Real.sqrt_nonneg M)) 2
  rw [Real.sq_sqrt hM] at hg'
  have hw := hw hM
  have hsum : contribution classical (shortCuts θ) (delta12 θ x) false^2+
      contribution classical (shortCuts θ) (delta12 θ x) true^2 = V^2 := by rw [contribution_sum,hw']
  have hg'' := div_le_div_of_nonneg_right hg' (by norm_num : (0:ℝ) ≤ 4/101)
  have hval : classical.optimum+1.1e-9 ≤ V13.Flow.fitted C (Central.dens classical) 0.04 0 := hj0.trans he.ge
  rw [show dc true = 1.35 by norm_num [dc]] at hj
  let B := MovingPanels.form (MovingPanels.lower P) (MovingPanels.magnitude l (delta12 θ x))
  let U := Outer.Rows.Twelve.piecewise s x (Outer.Arc.argument θ)
  let F := Outer.fittedJ (mu classical 44) 0.04 U
  have hj₁ : V13.Flow.fitted C (Central.dens classical) 0.04 0+B-5.6*A*V-1.35*1e-8*V ≤ F := hj
  have hw₁ : 0.0001*contribution classical (shortCuts θ) (delta12 θ x) false^2+
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) true^2 ≤ B-M/(4/101) := hw
  have hg₁ : (max (TrialCost.score classical 44 U-A) 0)^2/(4/101) ≤ M/(4/101) := hg''
  show classical.optimum+1.1e-9+(0.0001*V^2+(max (TrialCost.score classical 44 U-A) 0)^2/(4/101))-
    5.6*A*V-1.35*1e-8*V ≤ F
  linarith only [hval,hj₁,hg₁,hw₁,hsum]

theorem loose_budget {A V n : ℝ} (hV : 0 ≤ V) (hA : A^2 = (1e-8)^2+2.3*(1e-8)^2*V) :
    -3e-11 ≤ 0.0001*V^2+4/10100*n^2-5.6*A*V-2*A*n-1.35*1e-8*V := by
  nlinarith [sq_nonneg (n-2525*A),sq_nonneg (0.000075*V-2.8*A),sq_nonneg (V-0.00028),hV,hA]

/-- A comparison signal costs at least `1.07e-9` more than the optimum. -/
theorem loose_gap (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356) {n : Outer.Rows.Twelve.Panel} {V : ℝ} (hV : 0 ≤ V)
    (hc : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hi : loose_credit θ x n (classical.optimum+1.1e-9) V) (he : compare12 θ x δ) : 1.07e-9 ≤ δ := by
  obtain ⟨S,hs,hv⟩ := he
  obtain ⟨_,hd⟩ := Outer.Rows.Twelve.eligible_data hθ hmax hc hs n
  let U := Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)
  let A := error 1e-8 1e-8 V
  let g := max (TrialCost.score classical 44 U-A) 0
  let N := Outer.Debit.norm classical 44 U S
  have hcur := Outer.Debit.twelve (hs.arc rfl hθ hmax hc n)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hdir := TrialCost.score_direction (by norm_num : (0:ℝ) ≤ 44) hd
  have hs' : -2*(A+g)*N ≤ deriv (path classical 44 U S) 0 := by
    have hg : TrialCost.score classical 44 U-A ≤ g := le_max_left _ _
    refine le_trans ?_ hdir
    show -2*(A+g)*N ≤ -2*N*TrialCost.score classical 44 U
    linarith only [mul_le_mul_of_nonneg_right hg hN]
  have hl : classical.optimum+1.1e-9+(0.0001*V^2+g^2/(4/101))-5.6*A*V-1.35*1e-8*V ≤ path classical 44 U S 0 := by
    rw [path,show Outer.along U S 0 = U by funext x; simp [Outer.along]]
    exact hi
  have h₁ := Variation.moving_gram (di:=0.0001) (do':=0) (v₁:=V) (v₂:=0) (dw:=4/10100) hcur (by norm_num) (le_refl (g^2))
    (by rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num]; linarith only []) hl hs'
  have h₂ : path classical 44 U S 1 = Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 S := by
    rw [path,show Outer.along U S 1 = S by ext; simp [Outer.along]]
  replace h₁ := h₁.trans_eq h₂
  have hb := loose_budget (A:=A) (V:=V) (n:=N) hV (Real.sq_sqrt (by positivity))
  have h₃ : classical.optimum+1.1e-9+0.0001*V^2+0*(0:ℝ)^2+4/10100*N^2-5.6*A*V-2*A*N-1.35*1e-8*V ≤
      classical.optimum+δ := h₁.trans hv
  linarith only [h₃,hb]

/-- The conclusion below `c`. -/
def EarlyOut (c : ℝ) : Prop := ∀ (θ : ℝ) (x : Fin 13 → ℝ), 0 ≤ θ → θ < c → Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ) →
  Moving.Short (delta12 θ x) → ∀ δ, compare12 θ x δ → 1.07e-9 ≤ δ

/-- What E.19 has to give at one phase below `c`: lifts of some window `s`, its forms and the weak margin. -/
def LooseAt (θ : ℝ) : Prop := ∀ x : Fin 13 → ℝ, Moving.Short (delta12 θ x) → ∃ (s : Fin 32) (l : Fin 8 → ℝ) (P : MovingPanels.Panel),
    Controls classical (shortCuts θ) (delta12 θ x) (shortTrial s θ (delta12 θ x)) ∧
    Forms classical P l (delta12 θ x) (shortTrial s θ (delta12 θ x)) ∧
    (0 ≤ MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x)) →
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) false^2+
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) true^2 ≤
      MovingPanels.form (MovingPanels.lower P) (MovingPanels.magnitude l (delta12 θ x))-
        MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x))/(4/101))

theorem LooseAt.of_early {k : Fin 32} {rows : List (List Int)} (w : EarlyWindow k rows)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) : LooseAt θ := by
  intro x hv
  have hu := arc_scales (p:=classical) rfl k hl hr
  refine ⟨k,arcLambda k,own (MovingPanels.twelve k) rows,short_controls rfl hv k hl hr,
    Moving.Matrix.forms12 rfl hv k hl hr rows (Moving.Matrix.Translate.covers12 rfl hv k hl hr rows (w.table θ hl hr _ hv)),fun _ => ?_⟩
  have hw := (Need.early_panel k rows w.margin).weight (c:=shortCuts θ)
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le) (delta12 θ x)
  rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num] at hw
  linarith only [hw,sq_nonneg (contribution classical (shortCuts θ) (delta12 θ x) false),
    sq_nonneg (contribution classical (shortCuts θ) (delta12 θ x) true)]

/-- A window with the original strong margin serves as well. -/
theorem LooseAt.of_arc {k : Fin 32} {rows : List (List Int)} (w : ArcWindow k rows)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) : LooseAt θ := by
  intro x hv
  have hu := arc_scales (p:=classical) rfl k hl hr
  refine ⟨k,arcLambda k,own (MovingPanels.twelve k) rows,short_controls rfl hv k hl hr,
    Moving.Matrix.forms12 rfl hv k hl hr rows (Moving.Matrix.Translate.covers12 rfl hv k hl hr rows (w.table θ hl hr _ hv)),fun hM => ?_⟩
  have hw := (Entry.own8 w.margin).weight (c:=shortCuts θ)
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le) (delta12 θ x)
  norm_num only at hw ⊢
  linarith only [hw,hM,sq_nonneg (contribution classical (shortCuts θ) (delta12 θ x) false),
    sq_nonneg (contribution classical (shortCuts θ) (delta12 θ x) true)]

theorem early_out {c : ℝ} (hc : c ≤ 3.1838) (hP : ArcPrice) (hR : EarlyLoose c)
    (hw : ∀ θ, 0 ≤ θ → θ < c → LooseAt θ) : EarlyOut c := by
  intro θ x h0 h1 hx hv δ he
  have h2 : θ ≤ 3.1838 := h1.le.trans hc
  obtain ⟨k,hl,hr',_⟩ := cover_twelve (p:=classical) rfl h0 (h2.trans (by norm_num [phase]))
  have hb : θ ≤ 3.355 := h2.trans (by norm_num)
  obtain ⟨s,l,P,hh,hm,hw'⟩ := hw θ h0 h1 x hv
  have hj : classical.optimum+1.1e-9 ≤ arcCost θ := by linarith only [hP.early h0 h2,eq_6_4_left]
  exact loose_gap h0 (hb.trans (by norm_num)) (Real.sqrt_nonneg _) hx
    (loose_of_rows (hR θ h0 h1) hj h0 hb hx hv s ⟨by decide,fun i => (arc_scales (p:=classical) rfl k hl hr' i).1,hv.cap⟩ hh hm hw') he

/-! ### From `c` on -/

def late_credit (θ : ℝ) (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel) :=
  TrialCost.credit classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ))
    (TrialGrid.price12 θ) (Fill.Align.portion classical θ x false)
    (Fill.Align.portion classical θ x true) 1.35 2e-10 1.2e-10

/-- What E.19 has to give from `c` on. -/
def LateOut (c : ℝ) : Prop := ∀ (θ : ℝ) (x : Fin 13 → ℝ), c ≤ θ → θ ≤ 3.348 → Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ) →
  Moving.Short (delta12 θ x) → ∃ n, late_credit θ x n

theorem late_of_window {k : Fin 32} {rows : List (List Int)} (w : ArcWindow k rows) {c : ℝ} (hc : cut ≤ c) (hP : ArcPrice)
    (hR : LateRows c) (h0 : c ≤ θ) (h1 : θ ≤ 3.348) (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) : late_credit θ x k := by
  have hp : classical.σ = 5 := rfl
  have hu := arc_scales hp k hl hr
  have hb : Box true (shortCuts θ) (delta12 θ x) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  obtain ⟨hₗ,hᵣ⟩ := short_range k hl hr
  have ht := short_ends θ
  obtain ⟨he,hg,hj,hs⟩ := (hR θ ⟨h0,h1⟩).initial (fun i => (hv.cap i).trans (by norm_num)) (short_grid hₗ hᵣ k hv.cap)
  have ha : PathTests classical (own (MovingPanels.twelve k) rows) shortSel (shortCuts θ) (delta12 θ x)
      (arcLambda k) (shortTrial k θ (delta12 θ x)) (TrialGrid.price12 θ) 1.2e-10 2e-10 := by
    refine ⟨?_,hg,hj,hs,Moving.Matrix.forms12 rfl hv k hl hr rows
      (Moving.Matrix.Translate.covers12 rfl hv k hl hr rows (w.table θ hl hr _ hv))⟩
    refine le_trans ?_ ((hP.late (hc.trans h0) h1).trans he.ge)
    unfold TrialGrid.price12
    linarith only [eq_6_4_left]
  have H := ha.credit (L:=44) hp (by norm_num) (by norm_num) (Entry.own8 w.margin) hb
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le)
    (short_grid hₗ hᵣ k hv.cap) ht.1 ht.2 (short_controls hp hv k hl hr)
  rw [short_signal hx k,short_contribution,short_contribution] at H
  exact H

/-- The two old windows 30 and 31. -/
theorem late_of_old {c : ℝ} (hc : cut ≤ c) (hP : ArcPrice) (hR : LateRows c) (hL : LateArc) : LateOut c := by
  intro θ x h0 h1 hx hv
  have h2 : (3.177:ℝ) ≤ θ := hc.trans h0
  obtain ⟨k,hl,hr',_⟩ := cover_twelve (p:=classical) rfl (by linarith only [h2]) (h1.trans (by norm_num [phase]))
  have hk : 30 ≤ k.val := by
    by_contra! hn
    have h30 : (k.val:ℝ)+1 ≤ 30 := by exact_mod_cast hn
    linarith only [h30,hr',h2]
  obtain ⟨rows,w⟩ := hL k hk
  exact ⟨k,late_of_window w hc hP hR h0 h1 hx hv hl hr'⟩

/-- `debit_phase` with the relaxed tolerances: the loss `8.92e-17` stays below the margin `1.1e-16` of `price12`. -/
theorem late_debit {n : Outer.Rows.Twelve.Panel} (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356)
    (hc : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ)) (hi : late_credit θ x n) (he : compare12 θ x δ) :
    ∃ w, Fill.pen θ + Switches.energy (Fill.Align.portion classical θ x false)
      (Fill.Align.portion classical θ x true) w < δ := by
  obtain ⟨S,hs,hv⟩ := he
  obtain ⟨_,hd⟩ := Outer.Rows.Twelve.eligible_data hθ hmax hc hs n
  unfold late_credit at hi
  have hz := TrialCost.costs (by norm_num : (0:ℝ) ≤ 44) hd hi hv
  have hb := hz.bound (I:=classical.optimum) (ε:=9e-17) (by norm_num)
    (Outer.Debit.twelve (hs.arc rfl hθ hmax hc n)) (by norm_num)
  refine ⟨Outer.Debit.norm classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)) S,?_⟩
  change classical.optimum-classical.optimum+Switches.energy (Fill.Align.portion classical θ x false)
    (Fill.Align.portion classical θ x true)
    (Outer.Debit.norm classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)) S) ≤
    classical.optimum-TrialGrid.price12 θ+9e-17+δ at hb
  unfold TrialGrid.price12 at hb
  linarith only [hb]

theorem changed_split {c : ℝ} (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Travel.Continuation) (hr : actualReads) (hE : EarlyOut c) (hL : LateOut c) :
    |θ-phase| < 0.021 ∧ Fill.Align.Changed (template θ (grid ht θ)) θ := by
  have hnear := InnerPaper.Near.TrialGrid.Read.nearest_phase ht ho hr
  have hs := Travel.Read.short ht ho hr
  have hm := initialMoved ht hs
  obtain ⟨u,l,hS,hS'⟩ := Travel.Read.shores ht ho g hr
  have h := Travel.Read.first_fill ht ho g hr hS hS'
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have hfirst : compare12 θ (initialCuts θ (grid ht θ)) 1.064e-9 :=
    ⟨_,h.eligible,Fill.first_extension h.right h.left h.boundsR h.boundsL (canonical_policy ht) hk rfl⟩
  rcases lt_or_ge θ c with h' | h'
  · have := hE θ _ ho.2.1 h' hm hs _ hfirst
    norm_num at this
  obtain ⟨_,hi⟩ := hL θ _ h' hnear hm hs
  have hmax : θ ≤ 3.356 := hnear.trans (by norm_num)
  obtain ⟨_,hw⟩ := late_debit ho.2.1 hmax hm hi hfirst
  have hh := Fill.initial_phase ho.2.1 hmax hw
  have he := Travel.Read.from_debit ht ho g hr hS h hw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he.next hh
  have hsecond : compare12 θ (initialCuts θ (grid ht θ)) 2.125e-11 :=
    ⟨_,h₆,Fill.second_extension h₁ h₂ (canonical_policy ht) h₃ h₄ h₅ rfl⟩
  obtain ⟨w,hw'⟩ := late_debit ho.2.1 hmax hm hi hsecond
  obtain ⟨_,hθ,hh'⟩ := Fill.next_phase hh.le hw'
  have hd := Fill.Align.centered12 (initialShared θ (grid ht θ)) (grid_anchor ht θ) classical w
  exact ⟨hθ,InnerPaper.Near.TrialGrid.Read.aligned ht ho hr hθ.le hmax hd hh'⟩

/-! ### The comparisons, the digits, Theorem 6.1 -/

theorem actual_split {c : ℝ} (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hE : EarlyOut c) (hL : LateOut c) (h13 : Merge.NearCredit) :
    InnerPaper.Near.Read.ActualRows T θ (grid ht θ) := by
  obtain ⟨hθ,hm⟩ := changed_split ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hE hL
  have w := InnerPaper.Near.TrialGrid.Read.terminal_of_rows h he hr
  have hs := stable_at_grid h hcore he ht ho
  have hd : Fill.WideLift.sharedInterior (template θ (grid ht θ)) (grid ht θ) :=
    fun j hj hj' => template_shared _ _ j (by omega) (by omega)
  have ha := InnerPaper.Near.TrialGrid.Read.actual_setup ht ho h he hr w hθ.le hm (template_shared _ _) hs
  obtain ⟨d,hu⟩ := InnerPaper.Near.TrialGrid.Read.exits_of_kept ht ho h he hr (hθ.le.trans (by norm_num)) hd
    (hm.moved hθ.le) (h13 _ _ hθ.le hm) ha
  exact InnerPaper.Near.Read.actual_of_wide ht ho (InnerPaper.Near.Read.physical_wide_rows hr ht ho d
    (fun k => ⟨InnerPaper.Near.TrialGrid.Read.lower_of_setup hr w ht ho d k,(hu k).le⟩))

theorem comparisons_split {c : ℝ} (hr : actualReads) (hE : EarlyOut c) (hL : LateOut c)
    (h13 : Merge.NearCredit) (hn : Common.Shell.Tight.PureSamples)
    (hz : ∃ rows, Common.Shell.MotionWindow rows) : AllComparisons := by
  have hcore := Wits.Gaussian.V14.Staircase.Central77.canonical_main
  have hturn := turns
  have hy := Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93.later132
  intro T ht θ ho
  have d := InnerPaper.Near.Read.numerics_of_actual_rows hturn hcore hy
    (fun T ht θ ho => InnerPaper.Near.Read.actual_from_five ht ho (five_displacements_reads
      (actual_split hturn hcore hy hr ht ho hE hL h13))) T ht θ ho
  have hm := Numerics.moved ht d
  have hσ : classical.σ = 5 := by norm_num [classical]
  have hθ : |θ-Outer.Debit.phase| ≤ 0.00026 := d.close
  have h0 := Common.Shell.Tight.nominal10 hn.rational.physical hθ
  have hc := (changed_split ht ho (fun V hv => ⟨(hturn V hv).1,hcore V hv,hy V hv⟩) hr hE hL).2
  obtain ⟨rows,hw⟩ := hz
  exact comparisons_of_scalar ht d
    (Common.Shell.scalar_motion hσ hθ hm (Common.Shell.at_phase hθ hm h0) (fun _ =>
      Common.Shell.motion_test_suffices hσ hθ (hw.motion hθ hm (local_long hθ hm hc))))

theorem loose_of_reduced (hE : ∀ k : Fin 32, k.val < 30 → ∃ rows, EarlyWindow k rows) (hL : LateArc) (h0 : 0 ≤ θ) (h1 : θ ≤ 3.1838) :
    LooseAt θ := by
  obtain ⟨k,hl,hr,_⟩ := cover_twelve (p:=classical) rfl h0 (h1.trans (by norm_num [phase]))
  rcases lt_or_ge k.val 30 with h | h
  · obtain ⟨rows,w⟩ := hE k h
    exact .of_early w hl hr
  · obtain ⟨rows,w⟩ := hL k h
    exact .of_arc w hl hr

/-! ### The form that was asked for: tests as in `ArcData` on the whole range, sharp rows only from `3.355*30/32` on -/

/-- `ArcData` without the field `rows`. -/
structure ArcTests : Prop where
  first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8
  next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8
  anchor : 1.17127e-16 < arcCost phase-benchmark
  edge : deriv arcCost phase ∈ Ioo (2.60e-16:ℝ) 2.602e-16

theorem ArcTests.price (h : ArcTests) : ArcPrice where
  slope t ht := (slope_of_test (j:=arcCost) h.first Outer.Arc.Endpoint.origin_price h.edge.2.le
    ⟨ht.1,ht.2.trans (by unfold cut PhasePrices.d; norm_num)⟩).2
  first t ht := h.first t ⟨le_trans (by unfold cut; norm_num) ht.1,ht.2⟩
  next t ht := h.next t ⟨ht.1,ht.2.trans (by norm_num [phase])⟩
  anchor := h.anchor
  edge := h.edge

/-- The rows of `ArcData` at one phase. -/
def SharpAt (t : ℝ) : Prop := StaticChecks classical 44 (short t) Outer.Arc.cells (Outer.Arc.argument t)
  shortSel (shortCuts t) (arcEta t) (arcZeta t)
/-- The same with `1e-8` twice. -/
def CoarseAt (t : ℝ) : Prop := StaticChecks classical 44 (short t) Outer.Arc.cells (Outer.Arc.argument t)
  shortSel (shortCuts t) 1e-8 1e-8

theorem SharpAt.rows (h : SharpAt θ) : Rows θ 1.2e-10 2e-10 5e-11 :=
  Rows.of_static h (by unfold arcEta; split <;> norm_num) (by unfold arcZeta; split <;> norm_num)
    (by unfold arcZeta; split <;> norm_num) le_rfl

theorem ArcData.tests (h : ArcData) : ArcTests := ⟨h.first,h.next,h.anchor,h.edge⟩

/-- The requested rows give the rows used here, with the boundary moved to `cut`. -/
theorem rows_move (hS : ∀ t ∈ Icc (3.355*30/32:ℝ) (phase+0.070), SharpAt t) (hR : ∀ t, 0 ≤ t → t < 3.355*30/32 → CoarseAt t) :
    LateRows cut ∧ EarlyLoose cut := by
  refine ⟨fun t ht => (hS t ⟨le_trans (by unfold cut; norm_num) ht.1,ht.2.trans (by norm_num [phase])⟩).rows,fun t h0 h1 => ?_⟩
  rcases lt_or_ge t (3.355*30/32) with h | h
  · exact Rows.of_static (hR t h0 h) le_rfl (by norm_num) le_rfl (by norm_num)
  · exact (hS t ⟨h,h1.le.trans (by norm_num [phase,cut])⟩).rows.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Wits.Gaussian.V14.Split
end
end

/- Source module: S3Cloud -/
@[expose] public section

/-! Layer 'outputs', part 6: the nodes of a family satisfy the hypotheses of the strip estimate, so that the mesh sum
with the receiver `g.grid` is the integral. -/
set_option autoImplicit false
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open Real V13.FixedPath V13.Flow Finset Phase.Ellipse.Motion
open Outer.Debit.Moving.Matrix.Translate (crossing)
variable {m n : ℕ} {x D B X T A R W : ℝ}

theorem node_inside' {l r : ℝ} (hl : l < r) (k : Fin 48) : blend l r (ruleNode k) ∈ Set.Icc l r := by
  have h := abs_lt.mp (nodes k).2
  have h₁ : 0 < r-l := sub_pos.mpr hl
  unfold blend
  constructor <;> nlinarith only [h.1,h.2,h₁]

theorem nearest' {l r y : ℝ} (hl : l < r) (hu : r-l < 13.1) (hy : y ∈ Set.Icc l r) :
    ∃ k, |blend l r (ruleNode k)-y| < 13.1/52 := by
  have hh : 0 < (r-l)/2 := half_pos (sub_pos.mpr hl)
  have ht := mul_lt_mul_of_pos_left Phase.Ellipse.Motion.endpoints.1 hh
  have hs := mul_lt_mul_of_pos_left Phase.Ellipse.Motion.endpoints.2 hh
  have e (k : Fin 48) : blend l r (ruleNode k) = (r-l)/2*ruleNode k+(l+r)/2 := by unfold blend; ring
  simp only [e]
  by_cases h : (r-l)/2*ruleNode 0+(l+r)/2 < y
  · by_cases h' : y ≤ (r-l)/2*ruleNode 47+(l+r)/2
    · obtain ⟨k,hu₁,hu₂⟩ := crossing (B:=fun i : Fin (47+1) => (r-l)/2*ruleNode i+(l+r)/2) h h'
      have hw := mul_lt_mul_of_pos_left (rule_steps k).2 hh
      by_cases hb : y-((r-l)/2*ruleNode k.castSucc+(l+r)/2) < 13.1/52
      · refine ⟨k.castSucc,?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hu₁)]
        linarith only [hb]
      refine ⟨k.succ,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hu₂)]
      linarith only [hw,hb,hu]
    exact ⟨47,abs_lt.mpr ⟨by linarith only [hs,hy.2,hu],by linarith only [h']⟩⟩
  exact ⟨0,abs_lt.mpr ⟨by linarith only [h],by linarith only [ht,hy.1,hu]⟩⟩

theorem small_exp : exp (-9) < 0.003*(3.48/10*0.39)*0.39 := by
  rw [Real.exp_neg,←one_div,div_lt_iff₀ (exp_pos _)]
  have h : (2.7:ℝ)^9 ≤ exp 9 := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (exp_one_gt_d9.le.trans' (by norm_num : (2.7:ℝ) ≤ _)) 9
    rwa [←Real.exp_nat_mul,show ((9:ℕ):ℝ)*1 = 9 by norm_num] at h₁
  norm_num at h ⊢
  linarith only [h]

/-- A node that is close to `y` in the signal and not too far out in the input. -/
theorem ok.near_witness {g : Family m} (hg : g.ok n D B) (i : Fin m) (j : Fin 48) {y a d : ℝ}
    (ha : |g.input i (ruleNode j)| ≤ a) (hd : |y-g.r i (ruleNode j)| ≤ d) (h : a^2/50+d^2/2 ≤ 71) :
    exp (-80) < g.nodeMass i j*gauss (y-g.r i (ruleNode j)) := by
  have h₁ := (nodes j).1
  have h₂ := (hg i).facts.length
  have ha' := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at ha' hd'
  have hu : unitFactor = Arithmetic.unit := by unfold unitFactor Arithmetic.unit; rw [one_div]
  have hl := unit_low
  have e : g.nodeMass i j*gauss (y-g.r i (ruleNode j)) =
      ruleCoeff j*((cutPos g.phase (g.cuts i.succ)-cutPos g.phase (g.cuts i.castSucc))/10*Arithmetic.unit)*
        Arithmetic.unit*exp (-((g.input i (ruleNode j))^2/50+(y-g.r i (ruleNode j))^2/2)) := by
    unfold nodeMass density gauss Arithmetic.normal input
    rw [hu,neg_add,Real.exp_add]
    generalize blend (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ)) (ruleNode j) = t
    rw [show -(t/5)*(t/5)/2 = -(t^2/50) by ring]
    ring
  rw [e,show (-80:ℝ) = -9+ -71 by norm_num,Real.exp_add]
  have h₃ : exp (-71) ≤ exp (-((g.input i (ruleNode j))^2/50+(y-g.r i (ruleNode j))^2/2)) :=
    Real.exp_le_exp.mpr (by linarith only [ha',hd',h])
  have h₄ : 0.003*(3.48/10*0.39)*0.39 ≤
      ruleCoeff j*((cutPos g.phase (g.cuts i.succ)-cutPos g.phase (g.cuts i.castSucc))/10*Arithmetic.unit)*
        Arithmetic.unit := by
    have k₁ := mul_le_mul (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 10)) hl (by norm_num)
      (by linarith only [h₂])
    have k₂ := mul_le_mul h₁.le k₁ (by norm_num) (by linarith only [h₁])
    exact mul_le_mul k₂ hl (by norm_num) (le_trans (by norm_num) k₂)
  exact (mul_lt_mul_of_pos_right small_exp (exp_pos _)).trans_le
    (mul_le_mul h₄ h₃ (exp_pos _).le (le_trans (by norm_num) h₄))

/-- Every point of `[-44,44]` sees a node. -/
theorem ok.witness {g : Family (m+1)} (hg : g.ok n D B) (he : g.Edges X T)
    (hR : ∀ (i : Fin (m+1)) (z : ℝ), |z| ≤ 1 → |g.r i z| ≤ R)
    (hA : A+|g.shift| < X) (hX : 12.2 ≤ X) (h₁ : (A+|g.shift|+0.253)^2/50+8.31^2/2 ≤ 71)
    (hd : 44-T ≤ W ∧ R-A ≤ W) (h₂ : (X-3.47)^2/50+W^2/2 ≤ 71) {y : ℝ} (hy : |y| ≤ 44) :
    ∃ p : Fin (m+1) × Fin 48, exp (-80) < g.nodeMass p.1 p.2*gauss (y-g.r p.1 (ruleNode p.2)) := by
  have hs := abs_le.mp (le_refl |g.shift|)
  have hy' := abs_le.mp hy
  by_cases h : |y| ≤ A
  · have ha := abs_le.mp h
    obtain ⟨i,hi⟩ := crossing (B := fun i : Fin (m+1+1) => cutPos g.phase (g.cuts i)) (x := y+g.shift)
      (by have := he.min; (try dsimp only); linarith only [hA,ha.1,hs.1,this])
      (by have := he.max; (try dsimp only); linarith only [hA,ha.2,hs.2,this])
    have hl := (hg i).facts.length
    obtain ⟨j,hj⟩ := nearest' (by linarith only [hl]) ((hg i).length.trans_lt (by norm_num)) hi
    have hf := (hg i).facts.effort _ (nodes j).2.le
    refine ⟨(i,j),hg.near_witness i j (a := A+|g.shift|+0.253) (d := 8.31) ?_ ?_ h₁⟩
    · unfold input
      rw [abs_lt] at hj
      rw [abs_le]
      constructor <;> linarith only [hj.1,hj.2,ha.1,ha.2,hs.1,hs.2]
    · unfold r
      rw [abs_lt] at hj hf
      rw [abs_le]
      constructor <;> linarith only [hj.1,hj.2,hf.1,hf.2]
  have hz (j : Fin 48) := (nodes j).2.le
  rcases lt_abs.mp (lt_of_not_ge h) with h'|h'
  · have hl := (hg (Fin.last m)).facts.length
    have hu := (hg (Fin.last m)).length
    have hm := he.max
    rw [←Fin.succ_last] at hm
    have k₁ := he.pos _ (hz 0)
    have k₂ := (abs_le.mp (hR (Fin.last m) _ (hz 0))).2
    refine ⟨(Fin.last m,0),hg.near_witness _ _ (a := X-3.47) (d := W) ?_ ?_ h₂⟩
    · unfold input blend
      rw [hm] at hl hu ⊢
      have ht := Phase.Ellipse.Motion.endpoints.1
      have ht' := (abs_lt.mp (nodes 0).2).1
      generalize cutPos g.phase (g.cuts (Fin.last m).castSucc) = c at *
      rw [abs_le]
      constructor <;> nlinarith only [hl,hu,ht,ht',hX]
    · rw [abs_le]
      constructor <;> linarith only [k₁,k₂,h',hd.1,hd.2,hy'.2]
  · have hl := (hg 0).facts.length
    have hu := (hg 0).length
    have hm := he.min
    rw [←Fin.castSucc_zero] at hm
    have k₁ := he.neg _ (hz 47)
    have k₂ := (abs_le.mp (hR 0 _ (hz 47))).1
    refine ⟨(0,47),hg.near_witness _ _ (a := X-3.47) (d := W) ?_ ?_ h₂⟩
    · unfold input blend
      rw [hm] at hl hu ⊢
      have ht := Phase.Ellipse.Motion.endpoints.2
      have ht' := (abs_lt.mp (nodes 47).2).2
      generalize cutPos g.phase (g.cuts (Fin.succ 0)) = c at *
      rw [abs_le]
      constructor <;> nlinarith only [hl,hu,ht,ht',hX]
    · rw [abs_le]
      constructor <;> linarith only [k₁,k₂,h',hd.1,hd.2,hy'.1]

theorem ok.cloud {g : Family (m+1)} (hg : g.ok n D B) (hc : g.centerRange)
    (ht : ∑ i, ∑ j, g.nodeMass i j ≤ 1.01)
    (hw : ∀ y : ℝ, |y| ≤ 44 → ∃ p : Fin (m+1) × Fin 48,
      exp (-80) < g.nodeMass p.1 p.2*gauss (y-g.r p.1 (ruleNode p.2))) :
    StripData (fun p : Fin (m+1) × Fin 48 => g.nodeMass p.1 p.2) (fun p => g.r p.1 (ruleNode p.2)) :=
  ⟨fun p => (hg.mass_bound p.1 p.2).1,by rw [Fintype.sum_prod_type]; linarith only [ht],
    fun p => (hc p.1 _ (nodes p.2).2.le).trans (by norm_num),hw⟩

theorem arc_cloud (hx : |x| ≤ 1.05) :
    StripData (fun p : Fin 12 × Fin 48 => (arcFamily x).nodeMass p.1 p.2) (fun p => (arcFamily x).r p.1 (ruleNode p.2)) := by
  have hs : |(arcFamily x).shift| ≤ 3.4 := (arc hx 0).shift
  have h0 := abs_nonneg (arcFamily x).shift
  refine (arc hx).cloud (arc_center hx) (arc_total hx) fun y hy =>
    (arc hx).witness (arc_edges hx) (R := 41.52) (A := 35) (W := 6.6)
      (fun i z hz => ((arc_controls hx i).signal z hz).le) (by linarith only [hs]) (by norm_num) ?_ (by norm_num) (by norm_num) hy
  nlinarith only [hs,h0]

theorem wide_cloud (hx : |x| ≤ 1.05) :
    StripData (fun p : Fin 13 × Fin 48 => (wideFamily x).nodeMass p.1 p.2) (fun p => (wideFamily x).r p.1 (ruleNode p.2)) := by
  have hs : |(wideFamily x).shift| ≤ 0.2 := by
    change |0.16*x| ≤ _
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.16)]
    linarith only [hx]
  have h0 := abs_nonneg (wideFamily x).shift
  refine (wide hx).cloud (wide_center hx) (wide_total hx) fun y hy =>
    (wide hx).witness (wide_edges hx) (R := 44.95) (A := 40) (W := 5)
      (wide_center hx) (by linarith only [hs]) (by norm_num) ?_ (by norm_num) (by norm_num) hy
  nlinarith only [hs,h0]

theorem grid_cloud (g : Family m) : g.grid = cloudFit (fun p : Fin m × Fin 48 => g.nodeMass p.1 p.2)
    (fun p => g.r p.1 (ruleNode p.2)) := by
  funext y
  unfold grid cloudFit gridMoment gridTotal discreteW joint nodeMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [mul_assoc]

/-- The mesh sum with the receiver `g.grid`. -/
theorem grid_mesh {g : Family (m+1)} (h : StripData (fun p : Fin (m+1) × Fin 48 => g.nodeMass p.1 p.2)
    (fun p => g.r p.1 (ruleNode p.2))) {u : ℝ} (hu : |u| ≤ 45) (q : Bool) :
    |(∑ k ∈ retained135, rowPart q g.grid u (grid135 k))/135-∫ y, rowPart q g.grid u y| < 3.1/10^26 := by
  rw [grid_cloud]
  exact cloud_mesh h hu q

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end
end

/- Source module: B14 -/
@[expose] public section

/-! Lane B, part 14: soundness of the additional test. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
open Pan (Gd Pd Cd Sg)
variable {m : ℕ} {D : Desc m} {g : Gd} {p : Pd}
theorem c_cd (hF : Fits D g p) (n : ℕ) : Pan.cC p.cd n = D.c n ∧ Pan.cE p.cd n = D.ex n := by
  obtain ⟨hl,hd⟩ := B.cd_get hF
  unfold Pan.cC Pan.cE
  by_cases hn : n < m+1
  · obtain ⟨d,d₁,d₂,d₃⟩ := hd ⟨n,hn⟩
    rw [Desc.c,Desc.ex,dif_pos hn,dif_pos hn,←d₂,←d₃]
    simp only at d₁
    simp [List.getD,List.getElem?_map,d₁]
  · rw [Desc.c,Desc.ex,dif_neg hn,dif_neg hn]
    have : p.cd[n]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD,List.getElem?_map,this]
theorem nearE_ok {a b w : ℕ} (h : Pan.nearE a b w = true) : a ≤ b+w ∧ b ≤ a+w := by
  simp only [Pan.nearE,Bool.and_eq_true,Nat.ble_eq] at h; exact h
theorem tame_ok (hF : Fits D g p) (h : Pan.tameT m p.cd = true) : Tame D := by
  simp only [Pan.tameT,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true,Nat.beq_eq,(c_cd hF _).1,(c_cd hF _).2] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,h₁₀⟩,h₁₁⟩ := h
  exact {
    two := ⟨h₁,h₂⟩
    low := h₃
    gap := fun j hj => (h₄ j hj).1.1
    first := h₅
    last := h₆
    span := h₇
    span' := h₈
    step := fun j hj => nearE_ok (h₄ j hj).1.2
    inner := fun j h h' => by
      rcases (h₄ j (by omega)).2 with (e | e) | e
      · omega
      · omega
      · exact nearE_ok e
    firstE := h₉
    lastE := h₁₀
    exl := fun i => by have := h₁₁ i.val i.isLt; rwa [B.ex_eq] at this }
theorem small_ok {As : List (List ℕ)} (h : Pan.smallT m As = true) : SmallD m As := by
  simp only [Pan.smallT,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range] at h
  intro i hi n hn k hk
  have q := h i hi n hn k hk
  generalize (As.getD i []).getD n 0/2^(256*k)%2^256 = x at q ⊢
  obtain ⟨a,b⟩ := q
  have a' : (2^124:ℤ) ≤ (x:ℤ)+2^92 := by exact_mod_cast a
  have b' : (x:ℤ) ≤ 2^124+2^92 := by exact_mod_cast b
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem reach_ok (hF : Fits D g p) {j : ℕ} {s : Sg} (h : Pan.reachT m p.cd j s = true) : Reach D j s := by
  simp only [Pan.reachT,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true,Nat.blt_eq,(c_cd hF _).2] at h
  intro l hl h₁ h₂
  rcases h l (by omega) with (e | e) | e
  · omega
  · omega
  · exact e
/-- soundness of the additional test -/
theorem extra_ok {As : List (List ℕ)} {sg : List Sg} (hF : Fits D g p) (h : Pan.extraT m p As sg = true) :
    Tame D ∧ SmallD m As ∧ ∀ j ≤ m+1, ∀ z, Reach D j (sg.getD j z) := by
  simp only [Pan.extraT,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  refine ⟨tame_ok hF h.1.1,small_ok h.1.2,fun j hj z => ?_⟩
  have q := h.2 j (by omega)
  by_cases hl : j < sg.length
  · have e : ∀ y, sg.getD j y = sg[j] := fun y => by simp [List.getD,hl]
    rw [e] at q ⊢; exact reach_ok hF q
  · exfalso
    have e : ∀ y, sg.getD j y = y := fun y => by simp [List.getD,List.getElem?_eq_none (not_lt.mp hl)]
    rw [e] at q
    have := (reach_ok hF q (min j m) (by omega) (by omega) (by omega)).1
    have k : D.ex (min j m) ≤ 48 := by
      have := (tame_ok hF h.1.1).exl ⟨min j m,by omega⟩
      rwa [←B.ex_eq] at this
    simp only at this
    omega
end PanPlan
end
end

/- Source module: PanAssembly -/
@[expose] public section

/-! Assembly: the layers of PanStatements and the acceptance of 14 arc panels (d0 .. d12, q13) and one wide panel give exactly the premises of the
split theorems: `ArcPrice ∧ LateRows 3.1838 ∧ EarlyLoose 3.1838 ∧ WideNear`. No node statement of E.18 (`ArcNode` and so on) is used. -/
set_option autoImplicit false
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has Gd Pd Nd Cd Bk Cr Sd St Tb Sg)
open Wits.Gaussian.V14.Interpolation (node pin)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family arcFamily wideFamily cutPos)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)

/-- all layers -/
structure Layers : Prop where
  table : TableLayer
  cell : CellLayer
  sum : SumLayer
  solve : SolveLayer
  row : RowLayer
  force : ForceLayer
  weight : WeightLayer
  curve : CurveLayer
  score : ScoreLayer

/-! ### Plumbing of the tests -/
theorem gd_true {b x : Bool} (h : Pan.gd b false x = true) : b = true ∧ x = true := by
  cases b
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl,h⟩
theorem eqL_eq : ∀ {l l' : List ℕ}, Pan.eqL l l' = true → l = l'
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | a::l, b::l', h => by
    have h' : Pan.gd (Nat.beq a b) false (Pan.eqL l l') = true := h
    obtain ⟨h₁,h₂⟩ := gd_true h'
    rw [Nat.eq_of_beq_eq_true h₁,eqL_eq h₂]
theorem eqLL_eq : ∀ {l l' : List (List ℕ)}, Pan.eqLL l l' = true → l = l'
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | a::l, b::l', h => by
    have h' : Pan.gd (Pan.eqL a b) false (Pan.eqLL l l') = true := h
    obtain ⟨h₁,h₂⟩ := gd_true h'
    rw [eqL_eq h₁,eqLL_eq h₂]
theorem segD_eq (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (p : Pd) (As : List (List ℕ)) (s : Sg) (S : List (List ℕ)) :
    Pan.segD g Hs Hr d p As s S = Pan.eqLL (Pan.segY g Hs Hr d p.cd As s) S := by cases p; rfl
/-- what a segment returns from the last state of the solver -/
def tail2 (rows : List ℕ) (s : Sg) (st : St) : List (List ℕ) :=
  St.rec (motive := fun _ => List (List ℕ)) [] (fun _ _ _ out => Pan.segR (Pan.rowsM rows) s.rn s.rf s.ln s.lf out) st
theorem segY_eq (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (cd : List Cd) (As : List (List ℕ)) (s : Sg) :
    Pan.segY g Hs Hr d cd As s = Pan.rowsG [] g fun rows => tail2 rows s
      (Pan.cellD true Hs cd As s.j fun pc ps p => Pan.cellD true Hs cd As (Nat.succ s.j) fun qc qs q =>
        Pan.cellD false Hr cd As (Nat.succ (Nat.succ s.j)) fun rc rs r => Pan.cellD false Hr cd As (Nat.succ (Nat.succ (Nat.succ s.j))) fun sc ss t =>
        Pan.stF (Pan.blockD d s.b pc ps p qc qs q rc rs r sc ss t s.st) fun st => Pan.blockD d s.b' pc ps p qc qs q rc rs r sc ss t st) := by
  cases s; rfl

/-! ### One panel -/
variable {m : ℕ}
/-- all tests of a panel are accepted and its data belong to `D`; `Hs, Hr` are the literals of the family -/
def Accepted (Hs Hr : List ℕ) (D : Desc m) : Prop :=
  ∃ (g : Gd) (p : Pd) (As : List (List ℕ)) (sg : ℕ → Sg) (Ss : List (List (List ℕ))), Fits D g p ∧ Pan.tabT g Hs Hr = true ∧
    Pan.gate p As = true ∧ Pan.cellsT g p As = true ∧ Ss.length = m+2 ∧
    (∀ j ≤ m+1, SegFits D j (sg j) ∧ Ss.getD j [] ≠ [] ∧ Pan.segD g Hs Hr (dep m j) p As (sg j) (Ss.getD j []) = true) ∧
    Pan.rowsD g p D.G Ss = true ∧ Pan.extraT m p As ((List.range (m+2)).map sg) = true

theorem Layers.panel (H : Layers) {D : Desc m} (hst : D.Straight) (hD : D.Good) {Hs Hr : List ℕ} (h : Accepted Hs Hr D) : RowsOk D := by
  obtain ⟨g,p,As,sg,Ss,hF,h₀,h₁,h₂,hl,h₃,h₄,h₅⟩ := h
  obtain ⟨hT,hSm,hRe⟩ := extra_ok hF h₅
  obtain ⟨rows,hR,hC,hG⟩ := H.table D.q g Hs Hr hF.common h₀
  obtain ⟨⟨shift,Ts,ps,Ds,V,hV⟩,hM,hS⟩ := H.cell D g p As hD hF h₁ h₂
  refine H.row D g p rows Ss shift Ts ps Ds V hst hD hF hR hG hV hS hl (fun j hj => ?_) h₄
  obtain ⟨hs,hn,ht⟩ := h₃ j hj
  obtain ⟨c₁,s₁,c₂,s₂,c₃,s₃,c₄,s₄,P,Q,R,S,e₁,e₂,e₃,e₄,hB⟩ := H.sum D g p As rows Hs Hr j (sg j) hD hF hR hC hM hS hT hSm hj hs (by
    have := hRe j hj (sg 0)
    rwa [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_map,List.getElem_range] at this)
  obtain ⟨a,b,ha,ea⟩ := hB _ List.mem_cons_self
  obtain ⟨a',b',ha',ea'⟩ := hB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [segD_eq,segY_eq,hG,hs.num,e₁,e₂,e₃,e₄,ea] at ht
  simp only [ea'] at ht
  have hq := eqLL_eq ht
  generalize hU : Pan.stF (Pan.walk (sg j).b.hm _ _ _ _ _ _ _ _ _) _ = U at hq
  cases U with
  | bad => exact absurd hq.symm hn
  | ok e qs bs out =>
    obtain ⟨b,hb⟩ := H.solve D g p j (sg j) a b a' b' e qs bs out hD hF hS hj hs ha ha' hU
    exact ⟨_,_,_,_,out,b,hb,hq.symm,hs.rn,hs.rf,hs.ln,hs.lf⟩

theorem RowsOk.small {D : Desc m} (h : RowsOk D) {v : ℝ} (hv : |v| ≤ 1) {e J S : ℝ} (h₁ : ∀ i, D.eN i+D.δ ≤ e) (h₂ : ∀ i, D.eJ i+2*D.δ ≤ J)
    (h₃ : D.eS+D.δ ≤ S) : Small (D.F v) D.k D.track D.q e J S :=
  ⟨fun i j => (h.nodes v hv i j).trans (h₁ i),fun i hi => (h.jump v hv i hi).trans (h₂ i),fun i hi l hl => (h.strip v hv i hi l hl).trans h₃⟩

/-! ### The two families -/
def arcD (x₀ h : ℝ) (eN : Fin 12 → ℝ) (eS : ℝ) (eJ : Fin 11 → ℝ) (eF : ℝ) (G tE tM : ℕ) (κ : ℝ) (C sh : Fin 12 → ℕ) : Desc 11 where
  fam := arcFamily
  x₀ := x₀
  h := h
  s := pin/2
  e := 1
  rate := 2/pin
  cuts := Wits.Gaussian.V14.Outer.Arc.cuts
  cells := Wits.Gaussian.V14.Outer.Arc.cells
  k := 5
  q := 1.14
  track i := i ≠ 0 ∧ i ≠ 11
  eN := eN
  eS := eS
  eJ := eJ
  eF := eF
  G := G
  tE := tE
  tM := tM
  κ := κ
  C := C
  sh := sh
def wideD (x₀ h : ℝ) (eN : Fin 13 → ℝ) (eS : ℝ) (eJ : Fin 12 → ℝ) (eF : ℝ) (G tE tM : ℕ) (κ : ℝ) (C sh : Fin 13 → ℕ) : Desc 12 where
  fam := wideFamily
  x₀ := x₀
  h := h
  s := 0.16
  e := 0
  rate := 6.25
  cuts := Wits.Gaussian.V14.Outer.Wide13.cuts
  cells := Wits.Gaussian.V14.Outer.Wide13.cells
  k := 6
  q := 1.15
  track _ := True
  eN := eN
  eS := eS
  eJ := eJ
  eF := eF
  G := G
  tE := tE
  tM := tM
  κ := κ
  C := C
  sh := sh

open Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family (arc wide arc_center wide_center arc_total wide_total arc_cloud wide_cloud arc_charges
  wide_charges arc_extension_error wide_extension_error)

section
variable {x₀ h eS eF κ : ℝ} {G tE tM : ℕ}
theorem range_of {b v : ℝ} (h₀ : 0 ≤ h) (h₁ : -b ≤ x₀-h) (h₂ : x₀+h ≤ b) (hv : |v| ≤ 1) : |x₀+h*v| ≤ b := by
  obtain ⟨a,c⟩ := abs_le.mp hv
  have l := mul_le_mul_of_nonneg_left a h₀
  have u := mul_le_mul_of_nonneg_left c h₀
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem arcD_good {eN : Fin 12 → ℝ} {eJ : Fin 11 → ℝ} {C sh : Fin 12 → ℕ} (h₀ : 0 < h) (h₁ : h ≤ 0.21) (h₂ : -1.05 ≤ x₀-h) (h₃ : x₀+h ≤ 1.05)
    (ht : (tE ≤ 117 ∧ tM ≤ 120 ∧ κ = 2e-15) ∨ (tE ≤ 103 ∧ tM ≤ 110 ∧ κ = 8e-20)) : (arcD x₀ h eN eS eJ eF G tE tM κ C sh).Good where
  phase _ := rfl
  rate _ := rfl
  shift x := by show (1+x)*pin/2 = pin/2*((1:ℕ)+x); push_cast; ring
  cuts _ := rfl
  cells _ := rfl
  range v hv := range_of h₀.le h₂ h₃ hv
  half := ⟨h₀,h₁⟩
  small := by norm_num
  strip := by show (1:ℝ) ≤ 1.14 ∧ (1.14:ℝ) ≤ 1.15; norm_num
  speed := by show 0 ≤ 2/pin ∧ 2/pin ≤ 6.25; norm_num [pin]
  scale := by show 0 ≤ pin/2 ∧ pin/2 ≤ 1.65 ∧ 1 ≤ 1; norm_num [pin]
  tol := ht
  ok x hx := ⟨20,21.4,5000,arc hx⟩
  cloud x hx := arc_cloud hx
  center x hx := arc_center hx
  total x hx := arc_total hx
  charges x hx := arc_charges hx
  extension x hx := arc_extension_error hx
theorem wideD_good {eN : Fin 13 → ℝ} {eJ : Fin 12 → ℝ} {C sh : Fin 13 → ℕ} (h₀ : 0 < h) (h₁ : h ≤ 0.21) (h₂ : -1.05 ≤ x₀-h) (h₃ : x₀+h ≤ 1.05)
    (ht : (tE ≤ 117 ∧ tM ≤ 120 ∧ κ = 2e-15) ∨ (tE ≤ 103 ∧ tM ≤ 110 ∧ κ = 8e-20)) : (wideD x₀ h eN eS eJ eF G tE tM κ C sh).Good where
  phase _ := rfl
  rate _ := rfl
  shift x := by show 0.16*x = 0.16*((0:ℕ)+x); push_cast; ring
  cuts _ := rfl
  cells _ := rfl
  range v hv := range_of h₀.le h₂ h₃ hv
  half := ⟨h₀,h₁⟩
  small := by norm_num
  strip := by show (1:ℝ) ≤ 1.15 ∧ (1.15:ℝ) ≤ 1.15; norm_num
  speed := by show (0:ℝ) ≤ 6.25 ∧ (6.25:ℝ) ≤ 6.25; norm_num
  scale := by show (0:ℝ) ≤ 0.16 ∧ (0.16:ℝ) ≤ 1.65 ∧ 0 ≤ 1; norm_num
  tol := ht
  ok x hx := ⟨8,16.25,80,wide hx⟩
  cloud x hx := wide_cloud hx
  center x hx := wide_center hx
  total x hx := wide_total hx
  charges x hx := wide_charges hx
  extension x hx := wide_extension_error hx
end

/-! ### All panels -/
/-- centres and half-widths of the panels d0 .. d11 -/
def cx (j : ℕ) : ℝ := if j ≤ 10 then (-40547+6906*j)/44000 else 803/1000
def ch (j : ℕ) : ℝ := if j ≤ 10 then 3453/44000 else 153/2000
def coarseD (j G : ℕ) (C sh : Fin 12 → ℕ) : Desc 11 := arcD (cx j) (ch j) (fun _ => 1e-10) 1e-9 (fun _ => 1e-10) 1e-9 G 117 120 2e-15 C sh
/-- node tolerances of the panels d12 and q13 -/
def n12 : Fin 12 → ℝ := ![1.2e-12,4.6e-13,5e-13,6.9e-13,6e-13,2.9e-13,8.8e-13,8.9e-13,8.3e-13,6.5e-13,4.9e-13,1.23e-12]
def n13 : Fin 12 → ℝ := ![2.8e-12,1.07e-12,1.17e-12,1.69e-12,1.47e-12,7e-13,2.19e-12,2.21e-12,1.97e-12,1.48e-12,1.12e-12,3.05e-12]
def firstD (G : ℕ) (C sh : Fin 12 → ℕ) : Desc 11 := arcD (239/250) (153/2000) n12 4e-12 (fun _ => 4.7e-13) 1e-18 G 103 110 8e-20 C sh
def nextD (G : ℕ) (C sh : Fin 12 → ℕ) : Desc 11 := arcD (39/40) (187/2500) n13 4e-12 (fun _ => 1.18e-12) 1e-18 G 103 110 8e-20 C sh
def nearD (G : ℕ) (C sh : Fin 13 → ℕ) : Desc 12 := wideD 0 (1/5) (fun _ => 1e-13) 4e-12 (fun _ => 1e-13) 1e-18 G 103 110 8e-20 C sh

/-- the polynomial of an arc panel follows the comparison force; its derivative follows the derivative -/
def Follows (x₀ h : ℝ) (G : ℕ) : Prop := ∀ v, |v| ≤ 1 → |val G v+2.24e-7*sin (π/2*(1+(x₀+h*v)))| ≤ 1e-9
def Slopes (x₀ h : ℝ) (G : ℕ) : Prop := ∀ v, |v| ≤ 1 → |deriv (val G) v/h*(2/pin)+2.24e-7*cos (π/2*(1+(x₀+h*v)))*(π/pin)| ≤ 1e-9

/-- **The certificates**: data that belong to the families, accepted by the tests, and three elementary facts on the polynomials `G`. -/
structure Panels (Hs Hr : List ℕ) : Prop where
  coarse : ∀ j < 12, ∃ G C sh, Follows (cx j) (ch j) G ∧ Accepted Hs Hr (coarseD j G C sh)
  first : ∃ G C sh, Follows (239/250) (153/2000) G ∧ Slopes (239/250) (153/2000) G ∧ Accepted Hs Hr (firstD G C sh)
  next : ∃ G C sh, Slopes (39/40) (187/2500) G ∧ Accepted Hs Hr (nextD G C sh)
  near : ∃ G C sh, (∀ v, |v| ≤ 1 → |deriv (val G) v/(1/5)/0.16-2.1275e-7| ≤ 2e-10) ∧ Accepted Hs Hr (nearD G C sh)

theorem Accepted.size {D : Desc m} {Hs Hr : List ℕ} (h : Accepted Hs Hr D) : ∀ n < 24, |dig D.G n| ≤ 1e-6 := by
  obtain ⟨g,p,As,sg,Ss,hF,-⟩ := h
  exact hF.G.2

theorem inside {x₀ h x : ℝ} (h₀ : 0 < h) (h₁ : x₀-h ≤ x) (h₂ : x ≤ x₀+h) : ∃ v, |v| ≤ 1 ∧ x₀+h*v = x := by
  refine ⟨(x-x₀)/h,?_,by field_simp; (try ring)⟩
  rw [abs_le,le_div_iff₀ h₀,div_le_iff₀ h₀]
  constructor <;> linarith

/-! ### Force and rows of the coarse part -/
theorem coarse_force (H : Layers) {j G : ℕ} {C sh : Fin 12 → ℕ} (hD : (coarseD j G C sh).Good) (h : RowsOk (coarseD j G C sh)) {v : ℝ} (hv : |v| ≤ 1) :
    |(arcFamily (cx j+ch j*v)).continuousForce-val G v| ≤ 1.2e-8 := by
  obtain ⟨W,U,hW,h₀,h₁,h₂,h₃⟩ := H.weight.all _ (hD.range v hv)
  refine (H.force _ v W U hD h hv hW).trans ?_
  have d : (coarseD j G C sh).δ = 55*1.6e-15+6e5*2e-15+1e-14 := rfl
  have e₁ : ∑ i, W i*((coarseD j G C sh).eN i+(coarseD j G C sh).δ) = (∑ i, W i)*(1e-10+(55*1.6e-15+6e5*2e-15+1e-14)) := by
    rw [sum_mul]; rfl
  have e₂ : ∑ i, (if i = (coarseD j G C sh).k then 0 else U i*((coarseD j G C sh).eJ i+2*(coarseD j G C sh).δ)) ≤
      (∑ i, U i)*(1e-10+2*(55*1.6e-15+6e5*2e-15+1e-14)) := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    split_ifs
    · exact mul_nonneg (h₁ i) (by norm_num)
    · exact le_rfl
  have e₃ : (coarseD j G C sh).eF = 1e-9 := rfl
  rw [e₁,e₃,d]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂ (by norm_num)) (e₂.trans (mul_le_mul_of_nonneg_right h₃ (by norm_num)))) le_rfl) le_rfl).trans ?_
  norm_num

theorem first_force (H : Layers) {G : ℕ} {C sh : Fin 12 → ℕ} (hD : (firstD G C sh).Good) (h : RowsOk (firstD G C sh)) {v : ℝ} (hv : |v| ≤ 1) :
    |(arcFamily (239/250+153/2000*v)).continuousForce-val G v| ≤ 1.6e-12 := by
  have hx : 239/250+153/2000*v ∈ Set.Icc (0.879:ℝ) 1.05 := by
    obtain ⟨a,b⟩ := abs_le.mp hv
    constructor <;> linarith
  refine (H.force _ v Wa Ua hD h hv (H.weight.late _ hx)).trans ?_
  show (∑ i, Wa i*(n12 i+(55*1.6e-15+6e5*8e-20+1e-14)))+(∑ i : Fin 11, if i = 5 then 0 else Ua i*(4.7e-13+2*(55*1.6e-15+6e5*8e-20+1e-14)))+
    (1e-18+(55*1.6e-15+6e5*8e-20+1e-14)/3)+1e-31 ≤ (1.6e-12:ℝ)
  simp [Fin.sum_univ_succ,Wa,Ua,n12]   -- 4.36: Fin.ext_iff and the simp lemma Fin.val_inj form a loop
  norm_num
theorem next_force (H : Layers) {G : ℕ} {C sh : Fin 12 → ℕ} (hD : (nextD G C sh).Good) (h : RowsOk (nextD G C sh)) {v : ℝ} (hv : |v| ≤ 1) :
    |(arcFamily (39/40+187/2500*v)).continuousForce-val G v| ≤ 3.1e-12 := by
  have hx : 39/40+187/2500*v ∈ Set.Icc (0.879:ℝ) 1.05 := by
    obtain ⟨a,b⟩ := abs_le.mp hv
    constructor <;> linarith
  refine (H.force _ v Wa Ua hD h hv (H.weight.late _ hx)).trans ?_
  show (∑ i, Wa i*(n13 i+(55*1.6e-15+6e5*8e-20+1e-14)))+(∑ i : Fin 11, if i = 5 then 0 else Ua i*(1.18e-12+2*(55*1.6e-15+6e5*8e-20+1e-14)))+
    (1e-18+(55*1.6e-15+6e5*8e-20+1e-14)/3)+1e-31 ≤ (3.1e-12:ℝ)
  simp [Fin.sum_univ_succ,Wa,Ua,n13]   -- 4.36: Fin.ext_iff and the simp lemma Fin.val_inj form a loop
  norm_num
theorem near_force (H : Layers) {G : ℕ} {C sh : Fin 13 → ℕ} (hD : (nearD G C sh).Good) (h : RowsOk (nearD G C sh)) {v : ℝ} (hv : |v| ≤ 1) :
    |(wideFamily (0+1/5*v)).continuousForce-val G v| ≤ 6e-13 := by
  have hx : |0+1/5*v| ≤ 0.2 := by
    obtain ⟨a,b⟩ := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith
  refine (H.force _ v Ww Uw hD h hv (H.weight.wide _ hx)).trans ?_
  show (∑ i, Ww i*(1e-13+(55*1.6e-15+6e5*8e-20+1e-14)))+(∑ i : Fin 12, if i = 6 then 0 else Uw i*(1e-13+2*(55*1.6e-15+6e5*8e-20+1e-14)))+
    (1e-18+(55*1.6e-15+6e5*8e-20+1e-14)/3)+1e-31 ≤ (6e-13:ℝ)
  simp [Fin.sum_univ_succ,Ww,Uw]   -- 4.36: Fin.ext_iff and the simp lemma Fin.val_inj form a loop
  norm_num

/-! ### Goodness of the 15 panels -/
theorem coarse_good {j : ℕ} (hj : j < 12) (G : ℕ) (C sh : Fin 12 → ℕ) : (coarseD j G C sh).Good := by
  have a : (j:ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ hj
  have b : (0:ℝ) ≤ j := Nat.cast_nonneg j
  refine arcD_good ?_ ?_ ?_ ?_ (Or.inl ⟨le_rfl,le_rfl,rfl⟩) <;> simp only [cx,ch] <;> split_ifs <;> norm_num <;> linarith
theorem first_good (G : ℕ) (C sh : Fin 12 → ℕ) : (firstD G C sh).Good :=
  arcD_good (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨le_rfl,le_rfl,rfl⟩)
theorem next_good (G : ℕ) (C sh : Fin 12 → ℕ) : (nextD G C sh).Good :=
  arcD_good (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨le_rfl,le_rfl,rfl⟩)
theorem near_good (G : ℕ) (C sh : Fin 13 → ℕ) : (nearD G C sh).Good :=
  wideD_good (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨le_rfl,le_rfl,rfl⟩)

/-! ### The free cuts of the 15 panels are straight -/
theorem arc_cut : Wits.Gaussian.V14.Outer.Arc.cuts (5:Fin 11).castSucc.succ = 1317849849407312664000::1317849849407312664000::List.replicate 19 0 := by rfl
theorem wide_cut : Wits.Gaussian.V14.Outer.Wide13.cuts (6:Fin 12).castSucc.succ = 2635699698814625328000::128000000000000000000::List.replicate 19 0 := by rfl
theorem arc_straight {x₀ h : ℝ} {eN : Fin 12 → ℝ} {eS : ℝ} {eJ : Fin 11 → ℝ} {eF : ℝ} {G tE tM : ℕ} {κ : ℝ} {C sh : Fin 12 → ℕ} (h₀ : 1/100 ≤ h) (h₁ : -0.93 ≤ x₀) :
    (arcD x₀ h eN eS eJ eF G tE tM κ C sh).Straight := by
  refine ⟨_,_,_,arc_cut,fun c hc => List.eq_of_mem_replicate hc,by unfold Pan.SC; norm_num,by unfold Pan.SC; norm_num,by unfold Pan.SC; norm_num,h₀,?_⟩
  show 0.1 ≤ ((1317849849407312664000:ℤ):ℝ)/Pan.SC+((1317849849407312664000:ℤ):ℝ)/Pan.SC*x₀
  unfold Pan.SC; norm_num; linarith
theorem coarse_straight {j : ℕ} (hj : j < 12) (G : ℕ) (C sh : Fin 12 → ℕ) : (coarseD j G C sh).Straight := by
  have b : (0:ℝ) ≤ j := Nat.cast_nonneg j
  refine arc_straight ?_ ?_ <;> simp only [cx,ch] <;> split_ifs <;> norm_num <;> linarith
theorem first_straight (G : ℕ) (C sh : Fin 12 → ℕ) : (firstD G C sh).Straight := arc_straight (by norm_num) (by norm_num)
theorem next_straight (G : ℕ) (C sh : Fin 12 → ℕ) : (nextD G C sh).Straight := arc_straight (by norm_num) (by norm_num)
theorem near_straight (G : ℕ) (C sh : Fin 13 → ℕ) : (nearD G C sh).Straight := by
  refine ⟨_,_,_,wide_cut,fun c hc => List.eq_of_mem_replicate hc,by unfold Pan.SC; norm_num,by unfold Pan.SC; norm_num,by unfold Pan.SC; norm_num,
    by show (1:ℝ)/100 ≤ 1/5; norm_num,?_⟩
  show 0.1 ≤ ((2635699698814625328000:ℤ):ℝ)/Pan.SC+((128000000000000000000:ℤ):ℝ)/Pan.SC*0
  unfold Pan.SC; norm_num

/-- the panels d0 .. d11 cover `[-1,0.8795]` -/
theorem cover {x : ℝ} (h₀ : -1 ≤ x) (h₁ : x ≤ 0.8795) : ∃ j < 12, ∃ v, |v| ≤ 1 ∧ cx j+ch j*v = x := by
  rcases le_total x 0.7265 with h | h
  · set n := ⌊(x+1)*44000/6906⌋₊ with hn
    have hp : 0 ≤ (x+1)*44000/6906 := by have : 0 ≤ x+1 := by linarith
                                         positivity
    have l : (n:ℝ) ≤ (x+1)*44000/6906 := Nat.floor_le hp
    have u : (x+1)*44000/6906 < n+1 := Nat.lt_floor_add_one _
    rcases Nat.lt_or_ge n 11 with c | c
    · refine ⟨n,by omega,inside ?_ ?_ ?_⟩ <;> unfold ch <;> (try unfold cx) <;> rw [if_pos (by omega)] <;> (try rw [if_pos (by omega)]) <;> linarith
    · have c' : (11:ℝ) ≤ n := by exact_mod_cast c
      refine ⟨10,by norm_num,inside ?_ ?_ ?_⟩ <;> unfold ch <;> (try unfold cx) <;> norm_num <;> linarith
  · refine ⟨11,by norm_num,inside ?_ ?_ ?_⟩ <;> unfold ch <;> (try unfold cx) <;> norm_num <;> linarith

/-- everything that is needed below 3.1838 -/
theorem early (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) {x : ℝ} (h₀ : -1 ≤ x) (h₁ : x ≤ 0.9329) :
    |(arcFamily x).continuousForce+2.24e-7*sin (π/2*(1+x))| ≤ 1.3e-8 ∧
      Small (arcFamily x) 5 (fun i => i ≠ 0 ∧ i ≠ 11) 1.14 1.4e-9 2.7e-9 2.4e-9 := by
  rcases le_total x 0.8795 with q | q
  · obtain ⟨j,hj,v,hv,rfl⟩ := cover h₀ q
    obtain ⟨G,C,sh,hg,ha⟩ := h.coarse j hj
    have hD := coarse_good hj G C sh
    have hR := H.panel (coarse_straight hj G C sh) hD ha
    refine ⟨?_,hR.small hv (fun i => ?_) (fun i => ?_) ?_⟩
    · have a := abs_le.mp (coarse_force H hD hR hv)
      have b := abs_le.mp (hg v hv)
      rw [abs_le]
      constructor <;> linarith
    · show (1e-10:ℝ)+(55*1.6e-15+6e5*2e-15+1e-14) ≤ 1.4e-9; norm_num
    · show (1e-10:ℝ)+2*(55*1.6e-15+6e5*2e-15+1e-14) ≤ 2.7e-9; norm_num
    · show (1e-9:ℝ)+(55*1.6e-15+6e5*2e-15+1e-14) ≤ 2.4e-9; norm_num
  · obtain ⟨v,hv,rfl⟩ := inside (x₀:=239/250) (h:=153/2000) (x:=x) (by norm_num) (by linarith) (by linarith)
    obtain ⟨G,C,sh,hg,-,ha⟩ := h.first
    have hD := first_good G C sh
    have hR := H.panel (first_straight G C sh) hD ha
    refine ⟨?_,hR.small hv (fun i => ?_) (fun i => ?_) ?_⟩
    · have a := abs_le.mp (first_force H hD hR hv)
      have b := abs_le.mp (hg v hv)
      rw [abs_le]
      constructor <;> linarith
    · show n12 i+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1.4e-9
      fin_cases i <;> norm_num [n12]
    · show (4.7e-13:ℝ)+2*(55*1.6e-15+6e5*8e-20+1e-14) ≤ 2.7e-9; norm_num
    · show (4e-12:ℝ)+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 2.4e-9; norm_num
/-- the rows between 3.1838 and 3.348 -/
theorem late (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) {x : ℝ} (h₀ : 0.9002 ≤ x) (h₁ : x ≤ 1.0498) :
    Small (arcFamily x) 5 (fun i => i ≠ 0 ∧ i ≠ 11) 1.14 1e-11 1e-11 1e-11 := by
  obtain ⟨v,hv,rfl⟩ := inside (x₀:=39/40) (h:=187/2500) (x:=x) (by norm_num) (by linarith) (by linarith)
  obtain ⟨G,C,sh,-,ha⟩ := h.next
  have hD := next_good G C sh
  refine (H.panel (next_straight G C sh) hD ha).small hv (fun i => ?_) (fun i => ?_) ?_
  · show n13 i+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1e-11
    fin_cases i <;> norm_num [n13]
  · show (1.18e-12:ℝ)+2*(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1e-11; norm_num
  · show (4e-12:ℝ)+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1e-11; norm_num
theorem near (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) {x : ℝ} (hx : |x| ≤ 0.2) : Small (wideFamily x) 6 (fun _ => True) 1.15 4e-13 4e-13 1e-11 := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨v,hv,rfl⟩ := inside (x₀:=0) (h:=1/5) (x:=x) (by norm_num) (by linarith) (by linarith)
  obtain ⟨G,C,sh,-,ha⟩ := h.near
  have hD := near_good G C sh
  refine (H.panel (near_straight G C sh) hD ha).small hv (fun i => ?_) (fun i => ?_) ?_
  · show (1e-13:ℝ)+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 4e-13; norm_num
  · show (1e-13:ℝ)+2*(55*1.6e-15+6e5*8e-20+1e-14) ≤ 4e-13; norm_num
  · show (4e-12:ℝ)+(55*1.6e-15+6e5*8e-20+1e-14) ≤ 1e-11; norm_num
end PanPlan

namespace Wits.Gaussian.V14.Split
open Set InnerPaper.Near.TrialGrid Outer.Debit
open Interpolation (pin)
open Interpolation.Extension (arcX wideX arcX_rate)
open Interpolation.Extension.Assembly (arc_deriv)
open Need (WideNear)
open Reference (benchmark)
open PanPlan (Layers Panels)

theorem arcX_mem {t a b : ℝ} (h₀ : a ≤ t) (h₁ : t ≤ b) : 2*a/pin-1 ≤ arcX t ∧ arcX t ≤ 2*b/pin-1 := by
  have hp : (0:ℝ) < pin := by norm_num [pin]
  unfold arcX
  constructor <;> gcongr

theorem angle (t : ℝ) : Real.pi/2*(1+arcX t) = PhasePrices.ω*t := by
  have e : PhasePrices.ω = Real.pi/pin := rfl
  have hp : pin ≠ 0 := by norm_num [pin]
  rw [e,arcX]
  field_simp
  (try ring)

/-- **the skeleton**: the layers and the accepted panels give exactly the premises of `all_nine`, `theorem61_split_nine`; b₁, b₂ are the reads of the base (CP86Measured) -/
theorem premises_of_panels (b₁ : 1.17127e-16 < arcCost phase-benchmark ∧ ∃ w, HasDerivAt arcCost w phase ∧ w ∈ Ioo (2.60e-16:ℝ) 2.602e-16)
    (b₂ : ∃ d, HasDerivAt wideCost d phase ∧ |d| < 1e-24) (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) : ArcPrice ∧ LateRows 3.1838 ∧ EarlyLoose 3.1838 ∧ WideNear := by
  have hc : cut = 3.177 := rfl
  have hq : phase = 3.29462462351828166 := rfl
  have hp : pin = 3.29462462351828166 := rfl
  refine ⟨⟨fun t ht => ?_,?_,?_,?_,?_⟩,fun t ht => ?_,fun t h₀ h₁ => ?_,⟨?_,?_,fun t ht => ?_⟩⟩
  · obtain ⟨a,b⟩ := arcX_mem ht.1 ht.2
    have hd := (arc_deriv (θ:=t) ⟨ht.1,ht.2.trans (by rw [hc,hp]; norm_num)⟩).self_of_nhds
    have he := (abs_le.mp (PanPlan.early H h (x:=arcX t) (by simpa using a) (b.trans (by rw [hc,hp]; norm_num))).1).2
    rw [hd.deriv,←angle t]
    linarith
  · obtain ⟨G,C,sh,-,hs,ha⟩ := h.first
    have hD := PanPlan.first_good G C sh
    exact H.curve.first G ha.size (fun v hv => PanPlan.first_force H hD (H.panel (PanPlan.first_straight G C sh) hD ha) hv) hs
  · obtain ⟨G,C,sh,hs,ha⟩ := h.next
    have hD := PanPlan.next_good G C sh
    exact H.curve.next G ha.size (fun v hv => PanPlan.next_force H hD (H.panel (PanPlan.next_straight G C sh) hD ha) hv) hs
  · exact b₁.1
  · obtain ⟨w,hw,hm⟩ := b₁.2
    rw [hw.deriv]; exact hm
  · obtain ⟨a,b⟩ := arcX_mem ht.1 ht.2
    have hs := PanPlan.late H h (x:=arcX t) (le_trans (by rw [hp]; norm_num) a) (b.trans (by rw [hp]; norm_num))
    exact (H.score.arc t ⟨le_trans (by norm_num) ht.1,ht.2.trans (by rw [hp]; norm_num)⟩ _ _ _ (by norm_num) (by norm_num) (by norm_num) hs).mono
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨a,b⟩ := arcX_mem h₀ h₁.le
    have hs := (PanPlan.early H h (x:=arcX t) (by simpa using a) (b.trans (by rw [hp]; norm_num))).2
    exact (H.score.arc t ⟨h₀,h₁.le.trans (by rw [hp]; norm_num)⟩ _ _ _ (by norm_num) (by norm_num) (by norm_num) hs).mono
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨G,C,sh,hs,ha⟩ := h.near
    have hD := PanPlan.near_good G C sh
    exact H.curve.wide G ha.size (fun v hv => PanPlan.near_force H hD (H.panel (PanPlan.near_straight G C sh) hD ha) hv) hs
  · obtain ⟨w,hw,hm⟩ := b₂
    rw [hw.deriv]; exact hm
  · have hx : |wideX t| ≤ 0.2 := by
      rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
      exact (show |t-pin| ≤ 0.021 from ht).trans (by norm_num)
    have hs := H.score.wide t (ht.trans (by norm_num)) _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (PanPlan.near H h hx)
    exact ⟨hs.gradient.trans (by norm_num),hs.jumps.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) 2),hs.strip⟩
end Wits.Gaussian.V14.Split
end
end
