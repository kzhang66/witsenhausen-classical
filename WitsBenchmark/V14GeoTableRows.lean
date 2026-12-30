/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoConvex_M

public import WitsBenchmark.V14GeoAngles
public import WitsBenchmark.V14GeoArithmetic_M
public import WitsBenchmark.V14GeoEnvelope


public import WitsBenchmark.V14GeoWindows


public import WitsBenchmark.V14GeoPermitted

/- Source module: V14GeoJensen -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q β : ℝ}
def lag (i : ℕ) : ℝ := i/10
def stepWeight (p : Parameters) (A Q : ℝ) (i : ℕ) :=
  weight p A Q (-lag (i+1)) (-lag i)
def stepShift (i : ℕ) := gamma (lag (i+1))
def M₀ (p : Parameters) (A Q : ℝ) := (tail p (A-2.5) - tail p (A+Q)) / tail p (A+Q)
def meanShift (p : Parameters) (A Q : ℝ) :=
    (∑ i ∈ Finset.range 25, stepShift i *
      (tail p (A-lag (i+1))-tail p (A-lag i))) / (M₀ p A Q * tail p (A+Q))

theorem lag_range {i : ℕ} (hi : i ∈ Finset.range 25) :
    0 ≤ lag i ∧ lag i ≤ lag (i+1) ∧ lag (i+1) ≤ 2.5 := by
  have hi' : i ≤ (24:ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : (i:ℝ) ≤ 24 := by exact_mod_cast hi'
  unfold lag
  push_cast
  exact ⟨by positivity,by linarith,by linarith⟩

theorem M₀_pos (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) : 0 < M₀ p A Q := by
  have he := span p (show A-2.5 ≤ A+Q by linarith)
  unfold M₀
  rw [← he]
  apply div_pos _ (tpos p _)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hh := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at hh
  linarith

theorem total_weight (p : Parameters) (A Q : ℝ) :
    (∑ i ∈ Finset.range 25, stepWeight p A Q i) + weight p A Q 0 Q = M₀ p A Q := by
  unfold stepWeight weight M₀
  simp only [← sub_eq_add_neg]
  rw [← Finset.sum_div,Finset.sum_range_sub (fun j => tail p (A-lag j))]
  rw [show lag 25 = 2.5 by norm_num [lag],show lag 0=0 by norm_num [lag],sub_zero,add_zero]
  ring

theorem weighted_shift (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) :
    (∑ i ∈ Finset.range 25, stepWeight p A Q i * stepShift i) =
      M₀ p A Q * meanShift p A Q := by
  have hw := M₀_pos p A hq
  have he (x : ℝ) : M₀ p A Q * (x/(M₀ p A Q * tail p (A+Q))) = x / tail p (A+Q) := by
    rw [← mul_div_assoc,mul_div_mul_left _ _ hw.ne']
  rw [meanShift,he]
  simp only [stepWeight,weight,← sub_eq_add_neg]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem step_nonneg (p : Parameters) (A Q : ℝ) {i : ℕ} (hi : i ∈ Finset.range 25) :
    0 ≤ stepWeight p A Q i ∧ 0 ≤ stepShift i := by
  obtain ⟨hl,hm,hu⟩ := lag_range hi
  exact ⟨weight_nn p A Q (neg_le_neg hm),
    (gamma_spec (show lag (i+1) ∈ Icc 0 4.2 from ⟨hl.trans hm,by linarith⟩)).1.1⟩

theorem shift_nn (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) : 0 ≤ meanShift p A Q := by
  apply nonneg_of_mul_nonneg_right _ (M₀_pos p A hq)
  rw [← weighted_shift p A hq]
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (step_nonneg p A Q hi).1 (step_nonneg p A Q hi).2)

theorem shifted_jensen (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) (hy : 1 ≤ y) :
    M₀ p A Q * bell (y+meanShift p A Q) ≤
    (∑ i ∈ Finset.range 25, stepWeight p A Q i * bell (y+stepShift i)) +
    weight p A Q 0 Q * bell y := by
  let b := meanShift p A Q
  let m := stepWeight p A Q
  let P := weight p A Q 0 Q
  let D := deriv bell (y+b)
  have hb := shift_nn p A hq
  have hx : 1 ≤ y+b := by unfold b; linarith
  have h1 : (∑ i ∈ Finset.range 25, (m i*(bell (y+b)-D*b)+m i*stepShift i*D))
      ≤ ∑ i ∈ Finset.range 25, m i*bell (y+stepShift i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hm,hg⟩ := step_nonneg p A Q hi
    have hh := bell_tangent hx (show 1 ≤ y+stepShift i by linarith)
    unfold m D
    linarith only [mul_le_mul_of_nonneg_left hh hm]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at h1
  have hw : (∑ i ∈ Finset.range 25, m i) = M₀ p A Q - P :=
    eq_sub_of_add_eq (total_weight p A Q)
  have he : (∑ i ∈ Finset.range 25, m i*stepShift i) = M₀ p A Q*b := weighted_shift p A hq
  rw [hw,he] at h1
  have h2 := mul_le_mul_of_nonneg_left (bell_tangent hx hy) (weight_nn p A Q hq)
  unfold P D m b at h1
  unfold b at h2
  linarith only [h1,h2]

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoFlight -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {D V L U A j k α : ℝ}

def reverseMin (U A l u : ℝ) :=
  A - 0.04*max (l*(2*U+l)) (u*(2*U+u))

def binMin (B l u n : ℝ) := (l^2 * overlap u n - B)/n

theorem reverse_min (hd : D ≤ U) (ha : A ≤ V) (he : e ∈ Icc l u) (h0 : 0 ≤ e) :
    reverseMin U A l u ≤ V-0.04*e*(2*D+e) := by
  unfold reverseMin
  linarith only [ha,mul_le_mul_of_nonneg_left hd h0,endpoints (D:=U) he]

theorem binary_min (hB : V ≤ B) (he : e ∈ Icc l u) (hl : 0 ≤ l) (hn : 0 < t) :
    binMin B l u t ≤ (e^2*overlap e t-V)/t := by
  have hi : 0 ≤ overlap u t := integral_nonneg fun z =>
    (sum_harm (phi_pos 0 z) (mul_nonneg hn.le (phi_pos u z).le)).1
  unfold binMin
  exact div_le_div_of_nonneg_right (sub_le_sub
    (mul_le_mul (pow_le_pow_left₀ hl he.1 2) (overlap_decreases hn (hl.trans he.1) he.2)
      hi (sq_nonneg _)) hB) hn.le

def riskMin (L U A B l u n : ℝ) :=
  max (max 0 (reverseMin U A l u))
    (max (binMin B l u n) (if u ≤ 1.94 then trigMin L U A B l u else 0))

def AdmissibleRisk (D V e m : ℝ) :=
  0 ≤ m ∧ V-0.04*e*(2*D+e) ≤ m ∧
  (∀ t : ℝ, 0 < t → (e^2*overlap e t-V)/t ≤ m) ∧
  (e ≤ 1.94 → 0.35+(V-0.35)*cos (freq*e)-0.08*D*sin (freq*e)/freq ≤ m)

theorem risk_min (hD : D ∈ Icc L U) (hV : V ∈ Icc A B)
    (he : e ∈ Icc l u) (hl : 0 ≤ l) (hn : 0 < t) (hm : AdmissibleRisk D V e m) :
    riskMin L U A B l u t ≤ m := by
  have h0 := hl.trans he.1
  refine max_le (max_le hm.1 ((reverse_min hD.2 hV.1 he h0).trans hm.2.1))
    (max_le ((binary_min hV.2 he hl hn).trans (hm.2.2.1 _ hn)) ?_)
  split
  · rename_i h
    exact (trig_min hl h he hD hV).trans (hm.2.2.2 (he.2.trans h))
  exact hm.1

def rowFloor (α k j i t : ℝ) :=
  riskMin (α/40) ((α+1)/40) (k/100) ((k+1)/100) (j/100) ((j+1)/100) t +
    (max 0 (max (5*α+2*j-20*i) (20*i-(5*α+2*j+7))))^2/10^6

def Flight (α k : ℝ) (F : ℕ → ℝ) :=
  ∀ i : ℕ, i ≤ 80 →
    0 ≤ F i ∧ F i ≤ 0.04*max (α/40+5-(i:ℝ)/10) 0 ^2 ∧
    ∀ j : ℤ, j ∈ Icc (0:ℤ) 499 → ∃ t : ℝ, 0 < t ∧ F i ≤ rowFloor α k j i t

theorem flight_bound {F : ℕ → ℝ} (hf : Flight α k F)
    (hd : 40*D ∈ Icc α (α+1)) (hv : 100*V ∈ Ico k (k+1)) (he : 0 ≤ e)
    (hm : AdmissibleRisk D V e m) {i : ℕ} (hi : i ≤ 80) :
    F i ∈ Icc (0:ℝ) (m+0.04*(D+e-(i:ℝ)/10)^2) := by
  obtain ⟨h0,h1,h2⟩ := hf i hi
  refine ⟨h0,?_⟩
  rcases le_or_gt 5 e with h|h
  · exact h1.trans ((effort_past (by linarith [hd.1] : α/40 ≤ D) h).trans
      (le_add_of_nonneg_left hm.1))
  obtain ⟨hj,hj'⟩ := lower_index (l:=0) (r:=500) (x:=100*e)
    (by norm_num;linarith) (by norm_num;linarith)
  let J := ⌊100*e⌋
  have hJ : J ∈ Icc (0:ℤ) 499 := by
    norm_num at hj
    exact ⟨by exact_mod_cast hj.1,by exact_mod_cast hj.2⟩
  obtain ⟨t,ht,ht'⟩ := h2 J hJ
  have hq : 100*e ∈ Icc (J:ℝ) (J+1:ℝ) := ⟨hj'.1,hj'.2.le⟩
  have hL : 0 ≤ (J:ℝ)/100 := by
    exact div_nonneg (by exact_mod_cast hJ.1) (by norm_num)
  refine ht'.trans (add_le_add (risk_min ?_ ?_ ?_ hL ht hm) (effort_cell hd hq))
  · constructor <;> linarith [hd.1,hd.2]
  · constructor <;> linarith [hv.1,hv.2]
  constructor <;> linarith [hq.1,hq.2]

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoIncome -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q : ℝ}

theorem negative_income (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hw : Windows T a q) (hy : 1 ≤ y) :
    (∑ i ∈ Finset.range 25, stepWeight p A Q i * bell (y+stepShift i)) ≤
      (accum p T (a+q) (a+y) a-accum p T (a+q) (a+y) (a-2.5))/tail p (a+q) := by
  let F := fun i => -accum p T (a+q) (a+y) (a+(-lag i))/tail p (a+q)
  have h' : (∑ i ∈ Finset.range 25, stepWeight p A Q i * bell (y+stepShift i)) ≤ F 25-F 0 := by
    rw [← Finset.sum_range_sub F 25]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h0,h1,h2⟩ := lag_range hi
    unfold F stepWeight stepShift
    rw [← sub_div,neg_sub_neg]
    apply step_lower ht hp ha hq (neg_le_neg h1) (by linarith)
    intro x hx _
    have he : x ∈ Icc (a-2.5) a := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hs : a-x ∈ Icc (0:ℝ) 4.2 := ⟨by linarith [he.2],by linarith [he.1]⟩
    have hl : lag (i+1) ∈ Icc (0:ℝ) 4.2 := ⟨h0.trans h1,by linarith⟩
    have hm := gamma_order.monotoneOn hs hl (by linarith [hx.1])
    exact ⟨le_trans (neg_le_neg hm) (hw.near x he),by linarith [hw.prior x he.2]⟩
  unfold F at h'
  rw [show lag 25 = 2.5 by norm_num [lag],show lag 0=0 by norm_num [lag],
    neg_zero,add_zero,← sub_div,neg_sub_neg,show a+(-2.5) = a-2.5 by ring] at h'
  exact h'

theorem positive_income (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hu : q ≤ 4.2) (hw : Windows T a q) (hy : 1 ≤ y) :
    weight p A Q 0 Q * bell y ≤
      (accum p T (a+q) (a+y) (a+Q)-accum p T (a+q) (a+y) a)/tail p (a+q) := by
  have he (x) (hx : x ∈ Ioc (a+0) (a+Q)) (h : x<a+q) :
      -(0:ℝ) ≤ T x-a ∧ T x-a ≤ y := by
    have hx' : a ≤ x := by linarith [hx.1]
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx',h⟩
    have hs := gamma_spec (show x-a ∈ Icc (0:ℝ) 4.2 from ⟨by linarith,by linarith⟩)
    exact ⟨by linarith,by linarith [hs.1.2]⟩
  simpa only [add_zero] using step_lower ht hp ha hq hQ le_rfl he

theorem lower_envelope (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hu : q ≤ 4.2) (hw : Windows T a q) :
    ∀ y ∈ Ici (a+1), M₀ p A Q * φ (a-meanShift p A Q) y ≤ Packet.P p.source (Iic (a+q)) T y := by
  intro z hz
  let y := z-a
  have hy : 1 ≤ y := by unfold y;linarith [show a+1 ≤ z from hz]
  have hs : φ (a-meanShift p A Q) z = bell (y+meanShift p A Q) := by
    unfold φ bell y
    rw [normalize,normalize]
    unfold W
    ring_nf
  have h1 := negative_income ht hp ha hq hQ hw hy
  have h2 := positive_income ht hp ha hq hQ hu hw hy
  have h3 := shifted_jensen p A hQ hy
  have h4 : 0 ≤ accum p T (a+q) (a+y) (a-2.5) :=
    integral_nonneg (fun x => piece_nn T _ _ x)
  have h5 : accum p T (a+q) (a+y) (a+Q) ≤ ∫ x, piece T (a+q) (a+y) x ∂p.source :=
    setIntegral_le_integral (piece_int ht p _ _) (.of_forall fun x => piece_nn T _ _ _)
  rw [hs,prefix_integral ht]
  rw [show z = a+y by unfold y;ring]
  refine le_trans (h3.trans (add_le_add h1 h2)) ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h4,h5]) (tpos p _).le

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoEnclosures -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q M N D : ℝ}

theorem pressure_bound (ht : T ∈ p.canonical) (hp : p.σ=5)
    (hx : OutCut (R (p.fit T)) T a r) (hc : ComparisonAt p T a r)
    (hw : Windows T a (r-a)) (ho : Outgoing (R (p.fit T)) a r u)
    (ha : A ≤ a) (hq : Q ≤ r-a) (hQ : 0 ≤ Q)
    (hu : r-a ≤ q) (hqq : q ≤ 4.2) (hd : d ≤ u-a) (hD : u-a ≤ D)
    (hm : R (p.fit T) u ≤ M) (hn : 0 < N) :
    M₀ p A Q * ((max (d-gamma q) 0)^2 *
      (overlap (D+meanShift p A Q) N-N*TableBound.Q (d-1))-N*M)
      ≤ Packet.L p.source (Iic r) T (p.fit T) := by
  have h1 := lower_envelope ht.1.sig hp ha hq hQ (hu.trans hqq) hw
  rw [add_sub_cancel] at h1
  have h2 := hQ.trans hq
  have h3 := gamma_order.monotoneOn ⟨h2,hu.trans hqq⟩ ⟨h2.trans hu,hqq⟩ hu
  exact pressure ht hc hx ho (M₀_pos p A hQ) hn h1 (shift_nn p A hQ) hd hD h3 hm

theorem envelopes (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hb : Center (R (p.fit T)) b) (hm : R (p.fit T) b < 0.16)
    (ha : Center (R (p.fit T)) a) (hn : R (p.fit T) a < 0.16)
    (hl : 6.193 ≤ a-b) (hu : a-b ≤ 7.222)
    (hx : OutCut (R (p.fit T)) T a r) :
    (∀ A Q q d D M N u : ℝ, A ≤ a → Q ≤ r-a → 0 ≤ Q → r-a ≤ q → q ≤ 4.2 →
      d ≤ u-a → u-a ≤ D → R (p.fit T) u ≤ M → 0 < N → Outgoing (R (p.fit T)) a r u →
      M₀ p A Q * ((max (d-gamma q) 0)^2 *
        (overlap (D+meanShift p A Q) N-N*TableBound.Q (d-1))-N*M)
        ≤ Packet.L p.source (Iic r) T (p.fit T)) ∧
    ∀ A Q y z : ℝ, a ≤ A → r-a ≤ Q → Q ≤ 4.2 → y ≤ z → 1.5 ≤ y →
      Packet.P p.source (Iic r) T (a+z) ≤ envelope p A Q y := by
  have hw := windows ht hk hb hm ha hn hl hu hx
  constructor
  · intro A Q q d D M N u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact pressure_bound ht hp hx (comparison_at ht hk hx) hw h10 h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro A Q y z h1 h2 h3 h4 h5
  have hh := prefix_bound ht.1.sig hp h1 h2 ⟨by linarith [hx.1.1],h3⟩ hw h4 h5
  rwa [add_sub_cancel] at hh

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoTableRows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {i j α k N : ℝ}

def cutValues (n : ℕ) := max (sqrt 0.036*4.2-0.2*((n:ℝ)*0.1)) 0 ^2
def farValues (j : ℝ) (n : ℕ) := 0.036*max (8.30-(j+1)/40-(n:ℝ)*0.1) 0 ^2
def press (p : Parameters) (i j α k N : ℝ) :=
  max 0 (M₀ p (i/10) (j/40) * ((max ((j+α)/40-gamma ((j+1)/40)) 0)^2 *
      (overlap ((j+α+2)/40+meanShift p (i/10) (j/40)) N-N*TableBound.Q ((j+α)/40-1))-
      N*((k+1)/100)))

theorem known_future (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a < 0.16)
    (hx : OutCut (R (p.fit T)) T a r) : FutureAt (p.fit T) T a r := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hm : Monotone (p.fit T) := post_mono _
  obtain ⟨B,hb,hg⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |p.fit T y| ≤ 2*|y|+B :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  exact future_at hc hm hb hg ha hr ho hx

theorem cut_rows (hf : FutureAt (p.fit T) T a r) (he : r=a+4.2) (n : ℕ) :
    cutValues n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)) := by
  have ht := hf.1 ((n:ℝ)*0.1) (by positivity)
  rw [show r-a=4.2 by linarith] at ht
  exact ⟨sq_nonneg _,ht⟩

theorem far_rows (hf : FarFloor (p.fit T) T a r) (hj : 40*(r-a) ∈ Icc j (j+1))
    (n : ℕ) : farValues j n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)) := by
  refine ⟨mul_nonneg (by norm_num) (sq_nonneg _),?_⟩
  refine le_trans ?_ (hf ((n:ℝ)*0.1) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (by linarith only [hj.2]) le_rfl) _) (by norm_num)

theorem exit_rows (hf : FutureAt (p.fit T) T a r)
    (hu : Outgoing (R (p.fit T)) a r u)
    (hc : covered (r-a) (u-r) (R (p.fit T) u) j α k)
    {F : ℕ → ℝ} (hv : Flight α k F) (n : ℕ) (hn : n ≤ 80) :
    F n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)) := by
  obtain ⟨e,he,hr,hm⟩ := (hf.2 u hu.2.1).2 ((n:ℝ)*0.1) (by positivity)
  rw [costAt,sourceKnot,hr,show (n:ℝ)*0.1=(n:ℝ)/10 by ring]
  exact flight_bound hv hc.2.2.2.2.1 hc.2.2.2.2.2.1 he hm hn

theorem exit_gain (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hx : OutCut (R (p.fit T)) T a r) (hw : Windows T a (r-a))
    (ho : Outgoing (R (p.fit T)) a r u) (hi : aCell a i)
    (hc : covered (r-a) (u-r) (R (p.fit T) u) j α k) (hn : 0 < N) :
    press p i j α k N ≤ Packet.L p.source (Iic r) T (p.fit T) := by
  obtain ⟨⟨h1,h2⟩,_,_,⟨h3,h4⟩,⟨h5,h6⟩,⟨_,h7⟩,_⟩ := hc
  refine max_le (cap_nonneg ht r) (pressure_bound ht hp hx (comparison_at ht hk hx)
    hw ho ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn) <;> linarith [hi.2.1]

end Wits.Gaussian.V14.Geo
end
end
