/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows40Upper32

public import WitsBenchmark.V14CP55GapReal

public import WitsBenchmark.V14CP64Projection
public import WitsBenchmark.V14CP63Moment_M
public import WitsBenchmark.V14CP63Integral
public import WitsBenchmark.V14CP62Weighted
public import WitsBenchmark.V14CP63Bars
public import WitsBenchmark.BWCP79LiftTable_M

public import WitsBenchmark.BWCP58Wide6



public import WitsBenchmark.V14NewRapidRows40Upper27
public import WitsBenchmark.V14CP54Final
public import WitsBenchmark.V14NewRapidRows34Upper32

/- Source module: V14CP56Middle -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

/-- Even if the original candidate quantified over other minimizers,
the middle range now forces it to coincide with the selected trace. -/
theorem middle_selected (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    T (a+q) = u ∧ R (p.fit T) u < 0.32 ∧ a+q < u ∧ deriv (R (p.fit T)) u < 0 ∧
    (∀ v, Wits.Opt 0.04 (R (p.fit T)) (a+q) v → v ≤ u) ∧
    ∀ v, Candidate T (R (p.fit T)) a q v → v = u := by
  have h := Rows40.actual32 ht hp hk hi ha ho hq hu hc
  have hl := h.trans (by norm_num : (0.32:ℝ) < 0.35)
  obtain ⟨ht',hd,hv⟩ := low_is_last ht hk ho hc hl
  refine ⟨ht',h,forward_of_low ht hk ho hc hl,hd,hv,?_⟩
  intro v hc'
  have h' := Rows40.actual32 ht hp hk hi ha ho hq hu hc'
  exact (low_is_last ht hk ho hc' (h'.trans (by norm_num))).1.symm.trans ht'

theorem middle_expensive_iff (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) :
    (∃ v, Candidate T (R (p.fit T)) a q v ∧ 0.27 ≤ R (p.fit T) v) ↔
    Candidate T (R (p.fit T)) a q (T (a+q)) ∧ R (p.fit T) (T (a+q)) ∈ Ico (0.27:ℝ) 0.32 := by
  constructor
  · rintro ⟨v,hv,hr⟩
    have h := middle_selected ht hp hk hi ha ho hq hu hv
    rw [h.1]
    exact ⟨hv,hr,h.2.1⟩
  · rintro ⟨hc,hr,_⟩
    exact ⟨_,hc,hr⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP57Interior -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 7000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem selected_candidate (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hc : Candidate T (R (p.fit T)) a q u) :
    Candidate T (R (p.fit T)) a q (T (a+q)) := by
  have hh := (Saving.pair ht).2.2.2 (a+q)
  rw [show p.k^2=0.04 by rw [hk];norm_num] at hh
  have he := (hc.chosen (T (a+q))).antisymm (hh.1 u)
  unfold Wits.row at he
  refine ⟨hh.1,?_,?_,?_,?_⟩
  · linarith only [hc.spread,hh.2 u hc.chosen]
  · linarith only [hc.low,he]
  · linarith only [hc.high,he]
  · linarith only [hc.gap]

private theorem move_gap {R S U V X d : ℝ} (hd : 0 ≤ d) (h : U < V)
    (hu : U-X < 4.15) (hc : R-S = 0.04*(V-U)*(V+U-2*X))
    (hl : 0.04*d*(d+8.3) < R-S) : d < V-U := by
  by_contra! he
  have hx : V+U-2*X ≤ d+8.3 := by linarith only [hu,he]
  have hm := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h.le)
  have hn := mul_le_mul_of_nonneg_right he (by linarith only [hd] : 0 ≤ d+8.3)
  linarith only [hm,hn,hc,hl]

/-- Any additional first-pass minimizer has high risk, is strictly interior,
and lies on one of the original early rows. -/
theorem interior_window (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hne : u ≠ T (a+q)) :
    let f := R (p.fit T)
    let v := T (a+q)
    a < 20 ∧ Candidate T f a q v ∧ u < v ∧ f u ∈ Ico (0.35:ℝ) 0.78 ∧
    q ∈ Ico (2.525:ℝ) 4.55 ∧ u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧
    4.025 ≤ u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ f v < f u ∧
    (f v ≤ 0.27 → 0.234 < v-u) ∧ (f v ≤ 0.22 → 0.374 < v-u) := by
  dsimp only
  obtain ⟨hlt,hr,he⟩ := interior_charge ht hk ho hc hne
  have hx : a < 20 := by
    by_contra! he'
    exact hne (middle_selected ht hp hk hi ⟨he',ha⟩ ho hq hu hc).1.symm
  have hv : 0.27 ≤ R (p.fit T) u := by linarith only [hr]
  obtain ⟨hQ,hD,_,_,hV,_⟩ := early78 ht hp hk hi hx ho hq hu hm hc hv
  obtain ⟨hg,hg',_⟩ := early_gap ht hp hk hi hx ho hq hu hm hc hv
  have he' : R (p.fit T) (T (a+q)) < R (p.fit T) u := by
    have hv' : 0 < T (a+q)+u-2*(a+q) := by linarith only [hlt,hD.1]
    exact sub_pos.mp (he.symm ▸ show 0 < 0.04*(T (a+q)-u)*(T (a+q)+u-2*(a+q))
      from mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) hv')
  refine ⟨hx,selected_candidate ht hk hc,hlt,⟨hr,hV⟩,hQ,hD,hg,hg',he',?_,?_⟩
  · intro h
    exact move_gap (by norm_num) hlt hD.2 he (by linarith only [hr,h])
  intro h
  exact move_gap (by norm_num) hlt hD.2 he (by linarith only [hr,h])

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP64Actual -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {A Q L d D z P U v δ : ℝ}

/-- Isolate a part of the lower odds using only the short prior interval.
Both inputs are normalized tail ratios on the original Gaussian law. -/
theorem extra_mass (h : 11.676 ≤ tail p (A-L)/tail p (A+Q)-1)
    (h' : 1.59 ≤ tail p (A-L)/tail p (A+0)-1) :
    7.7 ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q) := by
  rw [add_zero] at h'
  have h₁ := (le_div_iff₀ (tpos p (A+Q))).mp (le_sub_iff_add_le.mp h)
  have h₂ := (le_div_iff₀ (tpos p A)).mp (le_sub_iff_add_le.mp h')
  rw [←sub_div,le_div_iff₀ (tpos p (A+Q))]
  linarith only [h₁,h₂,tpos p (A+Q)]

theorem extra_odds (hD : D ≤ 5.211) (hz : z ≤ 0) :
    baseOdds 11.676 (D+0.084) z / 2 ≤ baseOdds 7.7 (D+0.125) z := by
  let t := -(D+0.084)*(z+(D+0.084)/2)
  let b := -(D+0.125)*(z+(D+0.125)/2)
  have hh : 0.77 ≤ exp (b-t) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold b t
    linarith only [hD,hz]
  have h₀ : 0.77*exp t ≤ exp b := by
    rw [Real.exp_sub] at hh
    exact (le_div_iff₀ (exp_pos _)).mp hh
  change 11.676*exp t / 2 ≤ 7.7*exp b
  linarith only [exp_pos t,h₀]

theorem extra_posterior (hv : 0 ≤ v) (hc : v ≤ 11.676) (hp : v ≤ P)
    (hd : 4.025 ≤ d) (hδ : 0 ≤ δ) (hk : δ ≤ 0.491)
    (h : δ*(v/2) ≤ U-P*(d-δ)) :
    (d-δ/2)*(v/(1+v)) ≤ U/(1+P) := by
  have h₀ : 0 ≤ d-δ-δ*v/2 := by
    linarith only [hd,hk,mul_le_mul_of_nonneg_left hc hδ]
  have hp' := hv.trans hp
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) h₀,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+v)]

end Wits.Gaussian.V14.Geo.OuterTrial

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Projection
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s l h t : ℕ} {a q r u y v : ℝ}

theorem odds_108 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo 7 ≤ a) (hl : 1.9 ≤ a-r)
    (hw : WeightBand a 1.9 0.125)
    (hq : node 108 ≤ q) (hc : Opt (p.k^2) (R (p.fit T)) (a+q) u)
    (hd : 4.025 ≤ u-a) (hD : u-a ≤ (h:ℝ)/1000) (hH : h ≤ 5211)
    (hK : leftSignal T (a+q)-a ≤ 0.491)
    (hy : 1 ≤ u-a+y) (hy' : y ≤ 0) (hv : 0 ≤ v) (hcap : v ≤ 11.676)
    (hB : v ≤ baseOdds 11.676 ((h:ℝ)/1000+0.084) y) :
    (u-a-(leftSignal T (a+q)-a)/2)*(v/(1+v)) ≤ Trace.F p.source (Iic (a+q)) T u y := by
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have h₀ : width 5 < origin 7 := by decide
  have h₁ : 11.676 ≤ floorProb p 7 108 1.9 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=108) hp h₀ hm bounds_108.1
    norm_num [Numeric.trial] at h ⊢
    exact h
  have h₂ : 1.59 ≤ tail p (centerLo 7-1.9)/tail p (centerLo 7+0)-1 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=0) hp h₀ hm bounds_108.2.1
    norm_num [Numeric.trial,floorProb,node] at h ⊢
    exact h
  have h₃ : 3.872 ≤ floorProb p 7 108 0 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=108) (w:=0) (m:=0)
      hp (by decide) (by norm_num) bounds_108.2.2
    norm_num [Numeric.trial] at h ⊢
    exact h
  have hS := split_odds (B:=0.084) ht hp hk hi ho hl hw ha hq (by norm_num [node])
    h₁ h₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD hy
  have hδ : 0 ≤ leftSignal T (a+q)-a := by
    simpa [sideValue] using (ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩).2.1
  have h₄ := extra_mass (p:=p) (A:=centerLo 7) (Q:=node 108) (L:=1.9) h₁ h₂
  have hC := moment_credit (g:=u-a-(leftSignal T (a+q)-a)) ht hp hk hi ho hl hw ha hq
    (by norm_num [node]) h₄ (by norm_num) hD hy hc (by linarith only) (by linarith only) hδ
  have hH' : (h:ℝ) ≤ 5211 := by exact_mod_cast hH
  exact extra_posterior hv hcap (hB.trans hS) hd hδ hK
    ((mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hB (by norm_num : (0:ℝ) ≤ 2)).trans
        (extra_odds (by linarith only [hH']) hy')) hδ).trans hC)

theorem short_108 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo 7 ≤ a)
    (hb : Bands a (a-r) (centerHi s) ((width 5:ℝ)/40) (span s 5)
      ((5:ℝ)/40) (shift 5) (pad 5))
    (hq : node 108 ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hd : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hK : leftSignal T (a+q)-a ≤ ((491:ℕ):ℝ)/1000)
    (hQ : q ≤ ((2725:ℕ):ℝ)/1000) (hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000) : False := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have hU := size_limit (D:=5211) hc hv (by linarith only [ho.lower]) hQ hC (by decide) (by decide)
  obtain ⟨l,h,hx,hw⟩ := cover strip_108
    (by norm_num;linarith only [hd] : ((4025:ℕ):ℝ)/1000 ≤ u-a) hU
  have he : WeightBand a 1.9 0.125 := by
    rw [show (1.9:ℝ)=(width 5:ℝ)/40 by norm_num [width],show (0.125:ℝ)=5/40 by norm_num]
    exact hb.weight
  have hK' : leftSignal T (a+q)-a ≤ 0.491 := by linarith only [hK]
  have hH : h ≤ 5211 := hx.2.1
  have hP : (u-a-(leftSignal T (a+q)-a)/2)^2 * val (tally 11676 (h+84) l) ≤ R (p.fit T) u := by
    refine Fine.Corrected.posterior_sum ht hopt (by linarith only [hK',hd]) hx.1
      (by linarith only [hK',hw.1]) (by decide) ?_
    intro x hx' v hv' hcap hB
    apply odds_108 ht hp hk' hi ho ha (min_incoming hi) he hq hopt hd hw.2 hH hK'
      (by linarith only [hx'.1,hw.1]) hx'.2.le hv'
    · norm_num [Numeric.trial] at hcap ⊢
      exact hcap
    · rw [show ((h+84:ℕ):ℝ)/1000 = (h:ℝ)/1000+0.084 by push_cast;ring] at hB
      norm_num [Numeric.trial] at hB ⊢
      exact hB
  have hg := pay (δ:=leftSignal T (a+q)-a) (r:=u-(a+q)) hx hP
    (by linarith only [hw.1]) (by linarith only [hw.1])
    (by linarith only [ho.lower]) hQ
  linarith only [hg,trace_square ho hc.chosen,hC]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Projection
end
end

/- Source module: V14CP63Actual -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Corrected
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s l h t : ℕ} {a q r u y v : ℝ}

theorem odds_107 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo 7 ≤ a) (hl : 1.9 ≤ a-r)
    (hw : WeightBand a 1.9 0.125)
    (hq : node 107 ≤ q) (hc : Opt (p.k^2) (R (p.fit T)) (a+q) u)
    (hd : 4.025 ≤ u-a) (hD : u-a ≤ (h:ℝ)/1000) (hH : h ≤ 5158)
    (hK : leftSignal T (a+q)-a ≤ 0.486)
    (hy : 1 ≤ u-a+y) (hy' : y ≤ 0) (hv : 0 ≤ v) (hcap : v ≤ 11.476)
    (hB : v ≤ baseOdds 11.476 ((h:ℝ)/1000+0.084) y) :
    (u-a-(leftSignal T (a+q)-a)/2)*(v/(1+v)) ≤ Trace.F p.source (Iic (a+q)) T u y := by
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have h₀ : width 5 < origin 7 := by decide
  have h₁ : 11.476 ≤ floorProb p 7 107 1.9 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=107) hp h₀ hm bounds_107.1
    norm_num [Numeric.trial] at h ⊢
    exact h
  have h₂ : 1.59 ≤ tail p (centerLo 7-1.9)/tail p (centerLo 7+0)-1 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=0) hp h₀ hm bounds_107.2.1
    norm_num [Numeric.trial,floorProb,node] at h ⊢
    exact h
  have h₃ : 3.795 ≤ floorProb p 7 107 0 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=107) (w:=0) (m:=0)
      hp (by decide) (by norm_num) bounds_107.2.2
    norm_num [Numeric.trial] at h ⊢
    exact h
  have hS := split_odds (B:=0.084) ht hp hk hi ho hl hw ha hq (by norm_num [node])
    h₁ h₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD hy
  have hδ : 0 ≤ leftSignal T (a+q)-a := by
    simpa [sideValue] using (ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩).2.1
  have h₄ := reserve_mass (p:=p) (A:=centerLo 7) (Q:=node 107) (L:=1.9) h₁ h₂
  have hC := moment_credit (g:=u-a-(leftSignal T (a+q)-a)) ht hp hk hi ho hl hw ha hq
    (by norm_num [node]) h₄ (by norm_num) hD hy hc (by linarith only) (by linarith only) hδ
  have hH' : (h:ℝ) ≤ 5158 := by exact_mod_cast hH
  exact reserve_posterior hv hcap (hB.trans hS) hd hδ hK
    ((mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hB (by norm_num : (0:ℝ) ≤ 2)).trans
        (reserve_odds (by linarith only [hH']) hy')) hδ).trans hC)

theorem short_107 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo 7 ≤ a)
    (hb : Bands a (a-r) (centerHi s) ((width 5:ℝ)/40) (span s 5)
      ((5:ℝ)/40) (shift 5) (pad 5))
    (hq : node 107 ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hd : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hK : leftSignal T (a+q)-a ≤ ((486:ℕ):ℝ)/1000)
    (hQ : q ≤ ((2700:ℕ):ℝ)/1000) (hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000) : False := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have hU := size_limit (D:=5158) hc hv (by linarith only [ho.lower]) hQ hC (by decide) (by decide)
  obtain ⟨l,h,t,hx,hw⟩ := cover strip_107
    (by norm_num;linarith only [hd] : ((4025:ℕ):ℝ)/1000 ≤ u-a) hU
  have he : WeightBand a 1.9 0.125 := by
    rw [show (1.9:ℝ)=(width 5:ℝ)/40 by norm_num [width],show (0.125:ℝ)=5/40 by norm_num]
    exact hb.weight
  have hK' : leftSignal T (a+q)-a ≤ 0.486 := by linarith only [hK]
  have hH : h ≤ 5158 := hx.2.1
  have hP : (u-a-(leftSignal T (a+q)-a)/2)^2 * val (tally 11476 (h+84) l) ≤ R (p.fit T) u := by
    refine Fine.Corrected.posterior_sum ht hopt (by linarith only [hK',hd]) hx.1
      (by linarith only [hK',hw.1]) (by decide) ?_
    intro x hx' v hv' hcap hB
    apply odds_107 ht hp hk' hi ho ha (min_incoming hi) he hq hopt hd hw.2 hH hK'
      (by linarith only [hx'.1,hw.1]) hx'.2.le hv'
    · norm_num [Numeric.trial] at hcap ⊢
      exact hcap
    · rw [show ((h+84:ℕ):ℝ)/1000 = (h:ℝ)/1000+0.084 by push_cast;ring] at hB
      norm_num [Numeric.trial] at hB ⊢
      exact hB
  have hg := paid (δ:=(leftSignal T (a+q)-a)/2) (r:=u-(a+q)) hx hP
    (by linarith only [hK']) (by linarith only [hw.1]) (by linarith only [hw.1])
    (by linarith only [ho.lower]) hQ hv
  linarith only [hg,trace_square ho hc.chosen,hC,sq_nonneg (leftSignal T (a+q)-a)]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Corrected
end
end

/- Source module: BWCP62Boxes_M -/
@[expose] public section

/-! ### BWCP62Boxes -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
set_option maxHeartbeats 160000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem window0x5 : Grid 0 105 5 8094 2931 80 2675 482 170 4833 [(4289, 482), (4482, 482), (4624, 482), (4731, 482), (4813, 482), (4833, 220)] := BW.Fee.grid_of (by decide +kernel)
theorem window0x7 : Grid 0 105 7 11470 2931 131 2675 482 170 4833 [(4382, 482), (4639, 482), (4827, 482), (4833, 119)] := BW.Fee.grid_of (by decide +kernel)
theorem window0x10 : Grid 0 105 10 16638 2931 206 2675 482 170 4833 [(4449, 482), (4749, 482), (4833, 450)] := BW.Fee.grid_of (by decide +kernel)
theorem window7x5 : Grid 7 105 5 11086 3645 84 2675 482 220 5106 [(4320, 482), (4525, 482), (4667, 482), (4766, 482), (4837, 482), (4889, 482), (4928, 482), (4958, 482), (4981, 482), (4998, 482), (5012, 482), (5023, 482), (5032, 474), (5043, 447), (5057, 413), (5076, 364), (5104, 284), (5106, 57)] := BW.Fee.grid_of (by decide +kernel)
theorem window7x7 : Grid 7 105 7 16397 3645 137 2675 482 220 5106 [(4419, 482), (4687, 482), (4871, 482), (5002, 482), (5101, 482), (5106, 108)] := BW.Fee.grid_of (by decide +kernel)
theorem window7x10 : Grid 7 105 10 25044 3645 214 2675 482 220 5106 [(4494, 482), (4808, 482), (5022, 482), (5106, 476)] := BW.Fee.grid_of (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
end

/-! ### BWCP63Boxes -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
set_option maxHeartbeats 140000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem case107_0x5 : Grid 0 107 5 8357 3045 80 2700 486 170 4889 [(4284, 486), (4472, 486), (4608, 486), (4708, 486), (4784, 486), (4842, 486), (4889, 340)] := BW.Fee.grid_of (by decide +kernel)
theorem case107_0x7 : Grid 0 107 7 11830 3045 130 2700 486 170 4889 [(4377, 486), (4628, 486), (4809, 486), (4889, 442)] := BW.Fee.grid_of (by decide +kernel)
theorem case107_0x10 : Grid 0 107 10 17148 3045 206 2700 486 170 4889 [(4442, 486), (4734, 486), (4889, 486)] := BW.Fee.grid_of (by decide +kernel)
theorem case107_7x7 : Grid 7 107 7 16958 3795 136 2700 486 220 5158 [(4416, 486), (4680, 486), (4858, 486), (4983, 486), (5074, 486), (5144, 480), (5158, 196)] := BW.Fee.grid_of (by decide +kernel)
theorem case107_7x10 : Grid 7 107 10 25884 3795 214 2700 486 220 5158 [(4490, 486), (4798, 486), (5004, 486), (5151, 486), (5158, 137)] := BW.Fee.grid_of (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
end
end

/- Source module: V14CP62Sweep -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b D z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

theorem paired_strip (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.625:ℝ) 2.675) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hr : RowCode s m M β ξ c) (hs : s < 40) : False := by
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  have hq' : node 105 ≤ q := by norm_num [node];linarith only [hq.1]
  have hQ : q ≤ ((2675:ℕ):ℝ)/1000 := by norm_num;linarith only [hq.2]
  have hj : leftSignal T (a+q)-a ≤ ((482:ℕ):ℝ)/1000 := by
    have hx := hc.gap
    rw [Saving.Near.rate,if_pos (by linarith only [hq.2] : q ≤ 3)] at hx
    push_cast
    linarith only [hx,hq.2]
  rcases le_total a 11.75 with h|h
  · have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
    have h₁ : |a| ≤ 11.80 := by
      rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
      linarith only [h]
    have hC : R (p.fit T) a < ((170:ℕ):ℝ)/1000 := by linarith only [hm.2.1 h₁]
    have H {z w B D : ℕ} {steps : List (ℕ × ℕ)} (he : Grid 0 105 b z w B 2675 482 170 D steps) :=
      payment ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
    rcases hw with rfl|rfl|rfl
    · exact H window0x5
    · exact H window0x7
    exact H window0x10
  have ha : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [h]
  have hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by linarith only [hi.risk]
  have H {z w B D : ℕ} {steps : List (ℕ × ℕ)} (he : Grid 7 105 b z w B 2675 482 220 D steps) :=
    payment ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
  rcases hw with rfl|rfl|rfl
  · exact H window7x5
  · exact H window7x7
  exact H window7x10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance2675 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.675:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hv'⟩ := advance2625 ht hp hk hi ha ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hv'⟩
  by_contra! hlt
  have hx := (early_gap ht hp hk hi hA ho hq hu hm hc hv).1
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,hb,hr,_⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  exact CutBills.Fine.Credit.Weighted.paired_strip ht hp hk hi ho hm hb ⟨hQ.1,hlt⟩ hc hx hv hr hs
theorem below2675 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.675) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance2675 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP63Sweep -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b D z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

theorem strip107 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.675:ℝ) 2.70) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hr : RowCode s m M β ξ c) (hs : s < 40) : False := by
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  have hq' : node 107 ≤ q := by norm_num [node];linarith only [hq.1]
  have hQ : q ≤ ((2700:ℕ):ℝ)/1000 := by norm_num;linarith only [hq.2]
  have hj : leftSignal T (a+q)-a ≤ ((486:ℕ):ℝ)/1000 := by
    have hx := hc.gap
    rw [Saving.Near.rate,if_pos (by linarith only [hq.2] : q ≤ 3)] at hx
    push_cast
    linarith only [hx,hq.2]
  rcases le_total a 11.75 with h|h
  · have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
    have h₁ : |a| ≤ 11.80 := by
      rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
      linarith only [h]
    have hC : R (p.fit T) a < ((170:ℕ):ℝ)/1000 := by linarith only [hm.2.1 h₁]
    have H {z w B D : ℕ} {steps : List (ℕ × ℕ)} (he : Grid 0 107 b z w B 2700 486 170 D steps) :=
      payment ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
    rcases hw with rfl|rfl|rfl
    · exact H case107_0x5
    · exact H case107_0x7
    exact H case107_0x10
  have ha : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [h]
  have hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by linarith only [hi.risk]
  have H {z w B D : ℕ} {steps : List (ℕ × ℕ)} (he : Grid 7 107 b z w B 2700 486 220 D steps) :=
    payment ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
  rcases hw with rfl|rfl|rfl
  · exact Credit.Corrected.short_107 ht hp hk hi ho ha hb hq' hc hu hv hj hQ hC
  · exact H case107_7x7
  exact H case107_7x10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance270 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.70:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hv'⟩ := advance2675 ht hp hk hi ha ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hv'⟩
  by_contra! hlt
  have hx := (early_gap ht hp hk hi hA ho hq hu hm hc hv).1
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,hb,hr,_⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  exact CutBills.Fine.Credit.Weighted.strip107 ht hp hk hi ho hm hb ⟨hQ.1,hlt⟩ hc hx hv hr hs
theorem below270 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.70) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance270 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP64Sweep -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b D z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

theorem strip108 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.70:ℝ) 2.725) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hr : RowCode s m M β ξ c) (hs : s < 40) : False := by
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  have hq' : node 108 ≤ q := by norm_num [node];linarith only [hq.1]
  have hQ : q ≤ ((2725:ℕ):ℝ)/1000 := by norm_num;linarith only [hq.2]
  have hj : leftSignal T (a+q)-a ≤ ((491:ℕ):ℝ)/1000 := by
    have hx := hc.gap
    rw [Saving.Near.rate,if_pos (by linarith only [hq.2] : q ≤ 3)] at hx
    push_cast
    linarith only [hx,hq.2]
  rcases le_total a 11.75 with h|h
  · have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
    have h₁ : |a| ≤ 11.80 := by
      rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
      linarith only [h]
    have hC : R (p.fit T) a < ((170:ℕ):ℝ)/1000 := by linarith only [hm.2.1 h₁]
    have H {z w B D : ℕ} {steps : List (ℕ × ℕ)} (he : Grid 0 108 b z w B 2725 491 170 D steps) :=
      payment ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
    rcases hw with rfl|rfl|rfl
    · exact H case108_0x5
    · exact H case108_0x7
    exact H case108_0x10
  have ha : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [h]
  have hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by linarith only [hi.risk]
  have H {z w B D : ℕ} {steps : List (ℕ × ℕ)} (he : Grid 7 108 b z w B 2725 491 220 D steps) :=
    payment ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
  rcases hw with rfl|rfl|rfl
  · exact Credit.Projection.short_108 ht hp hk hi ho ha hb hq' hc hu hv hj hQ hC
  · exact H case108_7x7
  exact H case108_7x10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance2725 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.725:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hv'⟩ := advance270 ht hp hk hi ha ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hv'⟩
  by_contra! hlt
  have hx := (early_gap ht hp hk hi hA ho hq hu hm hc hv).1
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,hb,hr,_⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  exact CutBills.Fine.Credit.Weighted.strip108 ht hp hk hi ho hm hb ⟨hQ.1,hlt⟩ hc hx hv hr hs
theorem below2725 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.725) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance2725 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP56StripReal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 62000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

open Primal
theorem no_first (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 2 ≤ s) (hS : s ≤ 4)
    (hk : 27 ≤ k) (hn : Necessary p false s i 101 k m L β ξ c y w) : False := by
  have hg := span700 hp hr (by omega) hk hn
  · cases hr with
    | short _ =>
      have hc : Necessary p false s i 101 k ((width 5:ℝ)/40) (span s 5)
          ((5:ℝ)/40) (shift 5) (pad 5) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS2B5 hp hk hg hc
      · exact allS3B5 hp hk hg hc
      · exact allS4B5 hp hk hg hc
    | medium _ =>
      have hc : Necessary p false s i 101 k ((width 7:ℝ)/40) (span s 7)
          ((7:ℝ)/40) (shift 7) (pad 7) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS2B7 hp hk hg hc
      · exact allS3B7 hp hk hg hc
      · exact allS4B7 hp hk hg hc
    | long _ =>
      have hc : Necessary p false s i 101 k ((width 10:ℝ)/40) (span s 10)
          ((10:ℝ)/40) (shift 10) (pad 10) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      interval_cases s
      · exact allS2B10 hp hk hg hc
      · exact allS3B10 hp hk hg hc
      · exact allS4B10 hp hk hg hc
    | middle _ _ => omega
    | late _ => omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 16000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u L : ℝ}
variable {s i j k : ℕ} {m ℓ β ξ c y w : ℝ}

theorem first_interval (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : 10.5 < a) (hA : a < 11.25)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hQ : q < 2.55) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,_,he,_,hr,hj,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early78 ht hp hk hi (by linarith only [hA]) ho hq hu hm hc hv
  have hJ : j = 101 := by
    have he' := hh.qCell.1
    unfold node at he'
    have h : (j:ℝ) < 102 := by linarith only [he',hQ]
    have hh' : j < 102 := by exact_mod_cast h
    omega
  obtain ⟨hl,hu'⟩ := he
  unfold centerHi centerLo at hu'
  unfold centerLo at hl
  have hs : (1:ℝ) < s := by linarith only [ha,hu']
  have hS : (s:ℝ) < 5 := by linarith only [hl,hA]
  have hs' : 1 < s := by exact_mod_cast hs
  have hS' : s < 5 := by exact_mod_cast hS
  subst j
  exact CutBills.no_first hp hr (by omega) (by omega) hK hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP57Reduction -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 6500000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {r a q u : ℝ}

theorem selected_displacement (hc : Candidate T f a q u)
    (hlt : u < T (a+q))
    (hd : 0.1 ≤ u-(a+q)) (hr : 0.35 ≤ f u) :
    let v := T (a+q)
    (f v ≤ 0.27 → 1.417 < v-(a+q)) ∧ (f v ≤ 0.22 → 1.805 < v-(a+q)) := by
  dsimp only
  have he := hc.chosen (T (a+q))
  unfold Wits.row at he
  have h := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.1) hd
  have hx : 0 ≤ T (a+q)-(a+q) := by linarith only [hd,hlt]
  constructor
  · intro hv
    by_contra! ht
    have h' := mul_self_le_mul_self hx ht
    nlinarith only [hr,hv,he,h,h']
  intro hv
  by_contra! ht
  have h' := mul_self_le_mul_self hx ht
  nlinarith only [hr,hv,he,h,h']

/-- A necessary disjunction for the expensive candidate in the first departure. -/
theorem expensive_regions (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    let f := R (p.fit T)
    let v := T (a+q)
    (a ∈ Ico (20:ℝ) 25 ∧ u=v ∧ f u ∈ Ico (0.27:ℝ) 0.28 ∧
      ∀ z, Candidate T f a q z → z = u) ∨
    (a < 20 ∧ (10.5 < a → a < 11.25 → 2.55 ≤ q) ∧
      q ∈ Ico (2.525:ℝ) 4.55 ∧ u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧
      4.025 ≤ u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008 ∧
      f u ∈ Ico (0.27:ℝ) 0.70 ∧ Candidate T f a q v ∧
      (u=v ∨ (u < v ∧ 0.35 ≤ f u ∧ f v < f u ∧
        (f v ≤ 0.27 → 0.234 < v-u ∧ 1.417 < v-(a+q)) ∧
        (f v ≤ 0.22 → 0.374 < v-u ∧ 1.805 < v-(a+q))))) := by
  dsimp only
  rcases le_or_gt 20 a with he|he
  · left
    have h := middle_selected ht hp hk hi ⟨he,ha⟩ ho hq hu hc
    have hn : a < 25 := by
      by_contra! hh
      exact not_lt_of_ge hv (Rows60.low_band ht hp hk hi ⟨hh,ha⟩ ho hq hu hc)
    exact ⟨⟨he,hn⟩,h.1.symm,⟨hv,Rows40.actual28 ht hp hk hi ⟨he,ha⟩ ho hq hu hc⟩,
      h.2.2.2.2.2⟩
  right
  obtain ⟨hQ,hD,_,hd,hV,_⟩ := early70 ht hp hk hi he ho hq hu hm hc hv
  obtain ⟨hg,hg',_⟩ := early_gap ht hp hk hi he ho hq hu hm hc hv
  have hs := selected_candidate ht hk hc
  refine ⟨he,?_,hQ,hD,hg,hg',hd,⟨hv,hV⟩,hs,?_⟩
  · exact fun hl hr => le_of_not_gt fun h =>
      not_lt_of_ge hv (first_interval ht hp hk hi hl hr ho hq hu hm hc h)
  by_cases hn : u=T (a+q)
  · exact Or.inl hn
  obtain ⟨_,_,hlt,hr,_,_,_,_,h₁,h₂,h₃⟩ := interior_window ht hp hk hi ha ho hq hu hm hc hn
  obtain ⟨hp₁,hp₂⟩ := selected_displacement hc hlt hD.1 hr.1
  exact Or.inr ⟨hlt,hr.1,h₁,fun hh => ⟨h₂ hh,hp₁ hh⟩,fun hh => ⟨h₃ hh,hp₂ hh⟩⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Source module: V14CP66Atlas -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Bound66
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 55000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {r a q u : ℝ}

/-- Explicit remaining search domain. The original prices and first-departure
conditions are retained. No branch restriction is postulated in the forward proof. -/
def Residual (T f : ℝ → ℝ) (r a : ℝ) : Prop :=
  a ∈ Ioo (10.134:ℝ) 20 ∧ IncomingData T f r a ∧
  ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
    NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
    q ∈ Ico (2.725:ℝ) 4.55 ∧
    ∃ u, Candidate T f a q u ∧ f u ∈ Ico (0.27:ℝ) 0.70 ∧
      u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧ 4.025 ≤ u-a ∧
      3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008 ∧
      (18.5 ≤ a → f u < 0.32) ∧
      Candidate T f a q (T (a+q)) ∧
      (u=T (a+q) ∨ (u < T (a+q) ∧ 0.35 ≤ f u ∧ f (T (a+q)) < f u ∧
        (f (T (a+q)) ≤ 0.27 → 0.234 < T (a+q)-u ∧ 1.417 < T (a+q)-(a+q)) ∧
        (f (T (a+q)) ≤ 0.22 → 0.374 < T (a+q)-u ∧ 1.805 < T (a+q)-(a+q))))

theorem residual_back (h : Residual T f r a) : Rows60.AtlasExpensive T f r a := by
  obtain ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,_,u,hc,hv,_⟩ := h
  exact ⟨by linarith only [ha.2],hi,L,q,hq,hl,hg,hN,hF,ho,u,hc,hv.1⟩

theorem residual_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : IncomingData T (R (p.fit T)) r a → Marked.ThreeBounds (R (p.fit T)) a) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a := by
  refine ⟨?_,residual_back⟩
  rintro ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,u,hc,hv⟩
  have hu := hl.trans_le hg
  rcases expensive_regions ht hp hk hi ha ho hq hu (hm hi) hc hv with h|h
  · exact False.elim (not_lt_of_ge hv (Rows40.actual27 ht hp hk hi ⟨h.1.1,ha⟩ ho hq hu hc))
  obtain ⟨he,_,_,hD,hd,hg',hder,hR,hc',hrest⟩ := h
  have hQ := (advance2725 ht hp hk hi ha ho hq hu (hm hi) hc hv).2.1
  have hlower : 18.5 ≤ a → R (p.fit T) u < 0.32 :=
    fun hx => Rows34.actual32 ht hp hk hi ⟨hx,ha⟩ ho hq hu hc
  exact ⟨⟨hi.first,he⟩,hi,L,q,hq,hl,hg,hN,hF,ho,hQ,u,hc,hR,hD,hd,hg',hder,hlower,hc',hrest⟩

theorem residual_above (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (ha : 11.80 < a) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a := by
  apply residual_of_marks ht hp hk
  intro hi
  exact ⟨fun h => by linarith only [h,ha,le_abs_self a],
    fun h => by linarith only [h,ha,le_abs_self a],fun _ => hi.risk⟩

open Location Marked
theorem residual_by_e5
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (he : Location.Located (R (p.fit T))) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a :=
  residual_of_marks ht hp hk fun hi => he.vertex a hi.center
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Bound66
end
end
