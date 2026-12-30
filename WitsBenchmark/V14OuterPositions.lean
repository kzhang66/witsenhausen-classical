/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14OuterTangent
public import WitsBenchmark.V14OuterNominalStart

public import WitsBenchmark.V14OuterExcessDebit
public import WitsBenchmark.V14OuterGapCrossPolicy

public import WitsBenchmark.V14OuterGapLiftExp_M
public import WitsBenchmark.V14OuterGapSwitch
public import WitsBenchmark.V14OuterGapPosterior

public import WitsBenchmark.V14OuterControl13
public import WitsBenchmark.V14OuterMove13

public import WitsBenchmark.V14OuterGapCrossB7_M













/- Source module: V14OuterEdge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Local13
variable {θ x : ℝ}

theorem chart_deriv (alt : Bool) (θ x : ℝ) :
    HasDerivAt (chart alt θ) (2/(49.4-nominal alt θ)) x := by
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).sub_const (nominal alt θ)).const_mul 2).div_const
    (49.4-nominal alt θ)).sub_const 1) (Eq.symm ?_)
  ring

theorem chart_range (alt : Bool) (ht : |θ-phase| ≤ 0.003)
    (hx : x ∈ Icc (nominal alt θ-0.01) (nominal alt θ+0.51)) :
    |chart alt θ x| ≤ zaxis.value := by
  have hs := nominal_range alt ht
  have hb : 0 < 49.4-nominal alt θ := by linarith only [hs.2]
  rw [chart,abs_le,show zaxis.value = 1.01 by norm_num [zaxis,Axis.value],
    le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hb,div_le_iff₀ hb]
  constructor <;> linarith only [hx.1,hx.2,hs.2]

theorem edge_deriv (alt : Bool) (θ x : ℝ) :
    HasDerivAt (edge alt θ) (grad (argument θ) (if alt then chart alt θ x else -chart alt θ x)
      0 (terminal alt) * (2/(49.4-nominal alt θ))) x := by
  cases alt
  · have h := ((diff (argument θ) (-chart false θ x) 0 (terminal false)).comp x
      (chart_deriv false θ x).neg).neg
    rw [mul_neg,neg_neg] at h
    exact h
  exact (diff (argument θ) (chart true θ x) 0 (terminal true)).comp x (chart_deriv true θ x)

theorem edge_slope (alt : Bool) (ht : |θ-phase| ≤ 0.003)
    (hx : x ∈ Icc (nominal alt θ-0.01) (nominal alt θ+0.51)) :
    deriv (edge alt θ) x ∈ Ioo (0.025:ℝ) 0.045 := by
  have hz : |if alt then chart alt θ x else -chart alt θ x| ≤ zaxis.value := by
    split <;> simpa using chart_range alt ht hx
  have hh := terminal_grad alt (small_argument ht) hz
  have hs := nominal_range alt ht
  have hb : 0 < 49.4-nominal alt θ := by linarith only [hs.2]
  rw [(edge_deriv alt θ x).deriv,←mul_div_assoc,mem_Ioo,lt_div_iff₀ hb,div_lt_iff₀ hb]
  constructor <;> linarith only [hh.1,hh.2,hs.1,hs.2]

theorem edge_linear (alt : Bool) (ht : |θ-phase| ≤ 0.003)
    (hx : x ∈ Icc (nominal alt θ-0.01) (nominal alt θ+0.51)) :
    ∃ m ∈ Icc (0:ℝ) 0.045, edge alt θ x - edge alt θ (nominal alt θ) =
      m*(x-nominal alt θ) := by
  let n := nominal alt θ
  let B := Icc (n-0.01) (n+0.51)
  have he : n ∈ B := ⟨by linarith,by linarith⟩
  have hh (a b : ℝ) (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) :
      ∃ m ∈ Icc (0:ℝ) 0.045, edge alt θ b - edge alt θ a = m*(b-a) := by
    obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope (edge alt θ) (deriv (edge alt θ)) hab
      (fun y _ => (edge_deriv alt θ y).continuousAt.continuousWithinAt)
      (fun y _ => (edge_deriv alt θ y).differentiableAt.hasDerivAt)
    have hs := edge_slope alt ht (show z ∈ B from
      ⟨ha.1.trans hz.1.le,hz.2.le.trans hb.2⟩)
    exact ⟨_,⟨(by linarith only [hs.1]),hs.2.le⟩,((eq_div_iff (sub_pos.mpr hab).ne').mp hd).symm⟩
  rcases lt_trichotomy n x with hl|hl|hl
  · exact hh n x he hx hl
  · refine ⟨0,by norm_num,?_⟩
    rw [show nominal alt θ = x from hl];ring
  obtain ⟨m,hm,hv⟩ := hh x n hx he hl
  refine ⟨m,hm,?_⟩
  unfold n at hv
  linarith only [hv]
end Debit

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftFirst -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {T h : ℝ → ℝ} {r u v x : ℝ}

theorem Initial.first_crossing (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hD : 3.25 ≤ u-r) (hx : x ≤ 49.4) (hv : Opt (p.k^2) (R h) x v)
    (hd : 3.5 ≤ v-u) :
    ∃ s w, r+s ≤ x ∧ w ≤ v ∧ 3.5 ≤ w-u ∧ Cross.Crossing p T h r s u w := by
  let E := {y | ∃ w, Opt (p.k^2) (R h) y w ∧ 3.5 ≤ w-u}
  let b := sInf E
  have hx' : x ∈ E := ⟨v,hv,hd⟩
  have he : E.Nonempty := ⟨_,hx'⟩
  have lb : u ∈ lowerBounds E := by
    rintro y ⟨w,hw,hw'⟩
    exact (h₀.past hk hw hw').le
  have hb : BddBelow E := ⟨u,lb⟩
  have hu : u ≤ b := le_csInf he lb
  have hl : b ≤ x := csInf_le hb hx'
  have hw : ∃ w, w ≤ v ∧ 3.5 ≤ w-u ∧ Opt (p.k^2) (R h) b w := by
    rcases hl.eq_or_lt with his|his
    · exact ⟨v,le_rfl,hd,his.symm ▸ hv⟩
    have hh := R_cont h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv
    have hm := (right_choice p.Kpos hh h₀.policy.opt b).1
    refine ⟨_,ordered p.Kpos his hm hv,?_,hm⟩
    rw [le_sub_iff_add_le]
    apply le_csInf (nonempty_Ioi.image T)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,⟨w,h₁,h₂⟩,hz⟩ := exists_lt_of_csInf_lt he (show sInf E < y from hy)
    exact (le_sub_iff_add_le.mp h₂).trans (ordered p.Kpos hz h₁ (h₀.policy.opt y))
  obtain ⟨w,hw,hj,ho⟩ := hw
  refine ⟨b-r,w,by rwa [add_sub_cancel],hw,hj,h₀.policy,h₀.first,by rwa [add_sub_cancel],
    ?_,sub_le_sub_right hu _,hD,h₀.trace⟩
  rw [add_sub_cancel]
  intro y hy
  have hh := h₀.avoid hk hD (hy.2.le.trans (hl.trans hx)) (h₀.policy.opt y)
  rcases hh with ha|ha
  · linarith only [ha]
  · exact False.elim ((not_lt_of_ge (csInf_le hb (show y ∈ E from
      ⟨T y,h₀.policy.opt y,ha.le⟩))) hy.2)

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapCrossScore -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {p : Parameters} {r s z : ℝ} {R L A B j : ℕ}
theorem tick_mono {n m : ℕ} (h : n ≤ m) : tick n ≤ tick m :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem per (hr : tick R ≤ r) (hs : tick L ≤ s) :
    (((2*R+L)*L/25:ℕ):ℝ)/20000 ≤ exponent r s := by
  have hi := lower_div ((2*R+L)*L) 25
  push_cast at hi
  have hh := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hr
    (by norm_num : (0:ℝ) ≤ 2)) hs) hs (tick_nonneg L)
    (by linarith only [(tick_nonneg R).trans hr,(tick_nonneg L).trans hs])
  unfold exponent
  unfold tick at hh
  linarith only [hi,hh]

theorem reduced (hr : tick R ≤ r) (hs : tick L ≤ s) (B j : ℕ) :
    -((deficit R L B j:ℝ)/20000) ≤ exponent r s-8+
      (tick B*tick j-(tick B)^2/2) := by
  have hh : 160000+B^2 ≤ deficit R L B j + ((2*R+L)*L/25+2*B*j) := by
    unfold deficit;omega
  have he := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at he
  unfold tick
  linarith only [he,per hr hs]

theorem score_bound (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : tick L ≤ s) (B j : ℕ) :
    val (score R L B j) / 100 ≤ (Q p r / Q p (r+s)-1) * gain (tick B) (tick j) := by
  have hm := mass_ratio hp hs hr
  have hg : 0 ≤ gain (tick B) (tick j) := mul_nonneg (tick_nonneg _) (Real.exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hm hg)
  have he := (ar_bound _).trans (Real.exp_le_exp.mpr (reduced hx ht B j))
  rw [Real.exp_add] at he
  have hh := mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 2950*tick B by exact mul_nonneg (by norm_num) (tick_nonneg _))
  unfold gain likelihood
  unfold val tick at hh ⊢
  unfold score
  push_cast
  exact le_trans (le_of_eq (by ring)) (hh.trans (le_of_eq (by ring)))

theorem force_bound (hg : 0 < tick (A-50))
    (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : tick L ≤ s) (B j : ℕ) :
    val (force R L A B j) ≤ tick (A-50) ∧ tick (A-50) * val (force R L A B j) ≤
    (tick (A-50) - val (force R L A B j)) *
      ((Q p r / Q p (r+s)-1) * gain (tick B) (tick j)) := by
  have hh := lower_div ((A-50)*score R L B j*unit) (100*((A-50)*unit+score R L B j))
  push_cast at hh
  have hi := core unit_pos (show (0:ℝ) < ((A-50:ℕ):ℝ) by unfold tick at hg;linarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hh
  exact ⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_left (score_bound hp hs hr hx ht B j)
    (sub_nonneg.mpr hi.1))⟩

end Cross
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapCrossIntegral -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {a b v : ℝ} {R L A B j k n c : ℕ} {h : ℝ → ℝ}

theorem scaled_bell {z : ℝ} (hz : |z| ≤ tick (j+k)) :
    0.3989*val (ar ((j+k)^2)) ≤ gaussianPDFReal 0 1 z := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,tick] at hh
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one]
  refine mul_le_mul (by simpa only [one_div] using Wits.Cert.normalizer.le)
    ((ar_bound _).trans (Real.exp_le_exp.mpr ?_)) (val_nonneg _) (by positivity)
  rw [Nat.cast_pow]
  linarith only [hh]

theorem term_bound (hc : Continuous h)
    (he : ∀ z ∈ Icc (tick j) (tick (j+k)), 1 ≤ tick j*val (force R L A B j) →
      val (force R L A B j) ≤ v-h (v-z)) :
    val (term R L A B j k) ≤ ∫ z in -tick (j+k)..-tick j, integrand h v z := by
  have hw : -tick j - -tick (j+k) = (k:ℝ)/100 := by unfold tick;push_cast;ring
  have hn : -tick (j+k) ≤ -tick j := by
    linarith only [hw,Nat.cast_nonneg (α:=ℝ) k]
  have hi : Continuous (integrand h v) := by unfold integrand gaussianPDFReal;fun_prop
  unfold term
  dsimp only
  split
  next ht =>
    let t := force R L A B j
    let f := 3989*ar ((j+k)^2)*t*t / (1000000*unit^2)
    calc
      _ = ∫ _ in -tick (j+k)..-tick j, 100*val f := by
        change val (k*f) = _
        rw [intervalIntegral.integral_const,smul_eq_mul,hw,val,val,Nat.cast_mul]
        ring
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hn intervalIntegrable_const
          (hi.intervalIntegrable _ _) ?_
        intro z hz
        have h₁ : -z ∈ Icc (tick j) (tick (j+k)) :=
          ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
        have h₂ : 1 ≤ tick j*val t := by
          rw [tick,val,div_mul_div_comm,le_div_iff₀ (by have hu := unit_pos;positivity),one_mul]
          exact_mod_cast ht
        have h₃ := he _ h₁ h₂
        rw [sub_neg_eq_add] at h₃
        have h₄ : |z| ≤ tick (j+k) := by
          rw [abs_of_nonpos (by linarith only [h₁.1,tick_nonneg j])]
          exact h₁.2
        apply le_trans _ (mul_le_mul (scaled_bell h₄)
          (pow_le_pow_left₀ (val_nonneg _) h₃ 2) (sq_nonneg _) (gaussianPDFReal_nonneg ..))
        have hh := lower_div (3989*ar ((j+k)^2)*t*t) (1000000*unit^2)
        push_cast at hh
        exact scalar_bound unit_pos hh
  next _ =>
    rw [val,Nat.cast_zero,zero_div]
    exact intervalIntegral.integral_nonneg hn
      (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))

def Node (R L A B j k : ℕ) (h : ℝ → ℝ) (v : ℝ) :=
  ∀ z ∈ Icc (tick j) (tick (j+k)), 1 ≤ tick j*val (force R L A B j) →
    val (force R L A B j) ≤ v-h (v-z)

theorem sum_terms (hc : Continuous h)
    (he : ∀ i : ℕ, i < n → Node R L A B (c+i*k) k h v) :
    val (costSum R L A B c k n) ≤
      ∫ z in -tick (c+n*k)..-tick c, integrand h v z := by
  have hi : Continuous (integrand h v) := by unfold integrand gaussianPDFReal;fun_prop
  unfold costSum
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul,←Nat.add_assoc,
      ←intervalIntegral.integral_add_adjacent_intervals
        (hi.intervalIntegrable _ (-tick (c+n*k))) (hi.intervalIntegrable _ _)]
    rw [val,Nat.cast_add,add_div,add_comm]
    exact add_le_add (term_bound hc (he n (by omega))) (ih (fun i h => he i (by omega)))

end Cross
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapCrossNode -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {p : Parameters} {r s d v : ℝ} {R L A B j k : ℕ} {T : ℝ → ℝ}

theorem scale (ha : 350 ≤ A) (hb : A ≤ B) (hj : j+60 ≤ A) :
    3 ≤ tick (A-50) ∧ tick (A-50)+0.5 ≤ tick B ∧
      tick (A-50) = tick A-0.5 ∧ tick j + 0.1 ≤ tick (A-50) := by
  have hh : (350:ℝ) ≤ A := by exact_mod_cast ha
  have hi : (A:ℝ) ≤ B := by exact_mod_cast hb
  have hk : (j:ℝ)+60 ≤ A := by exact_mod_cast hj
  unfold tick
  rw [Nat.cast_sub (by omega : 50 ≤ A)]
  push_cast
  constructor
  · linarith
  refine ⟨by linarith,by ring,by linarith⟩

theorem node (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : tick L ≤ s)
    (h : Before p T r (r+s) v (d-0.5)) (hd : d ∈ Icc (tick A) (tick B))
    (ha : 350 ≤ A) (hb : A ≤ B) (hj : j+60 ≤ A) (k : ℕ) :
    Node R L A B j k (post (p.source.map T)) v := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  obtain ⟨hg,hh,he,hu⟩ := scale ha hb hj
  have hf := force_bound (by linarith : 0 < tick (A-50)) hp hs hr hx ht B j
  intro z hz hz'
  refine le_trans (trace_error h hg hh (by linarith only [he,hd.1]) (by linarith only [hd.2])
    le_rfl hu hz' (val_nonneg _) hf.1 hf.2) ?_
  exact sub_le_sub_left (post_mono _ (sub_le_sub_left hz.1 v)) v

theorem sum_cost (h : Before p T r (r+s) v (d-0.5)) {n c : ℕ}
    (he : ∀ i : ℕ, i < n → Node R L A B (c+i*k) k (post (p.source.map T)) v) :
    val (costSum R L A B c k n) ≤ Wits.Gaussian.R (post (p.source.map T)) v := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have hf : Integrable (fun y => y^2) (p.source.map T) :=
    (integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop)
      h.measurable.aemeasurable).mpr h.finite
  have hi := R_integrable (post_cont _) (Real.sqrt_nonneg _) (post_growth hf) v
  apply le_trans (sum_terms (post_cont _) he)
  apply le_trans _ (setIntegral_le_integral hi (s:=Ioc (-tick (c+n*k)) (-tick c))
    (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (neg_le_neg (tick_mono (by omega))),
    ←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [integrand,smul_eq_mul,indicator]
  split <;> simp

end Cross
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapCrossVerify -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {p : Parameters} {r s d v : ℝ} {R D M L U A B j k n c : ℕ} {T : ℝ → ℝ}

theorem leaf (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : s ∈ Icc (tick L) (tick U))
    (h : Before p T r (r+s) v (d-0.5)) (hd : d ∈ Icc (tick A) (tick B))
    (hw : valid R D M A B L U c k n = true) :
    upper s (tick D) d + (M:ℝ)/10000 < Wits.Gaussian.R (post (p.source.map T)) v := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,h₁⟩,h₂⟩,hn⟩,hj⟩,hi⟩ := hw
  have he := integer_bound (h₁.trans h₂) hi
  refine (add_le_add (upper_bound hd ht.2 D) le_rfl).trans_lt
    (he.trans_le (sum_cost h ?_))
  intro i h'
  have hh := Nat.mul_le_mul_right k (show i ≤ n-1 by omega)
  exact node hp hs hr hx ht.1 h hd ha hb (by omega) k

theorem full (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : s ∈ Icc (tick L) (tick U))
    (h : Before p T r (r+s) v (d-0.5)) (hd : d ∈ Icc (tick A) (tick B))
    {t : Tree} (hw : verify R D M A B L U t = true) :
    upper s (tick D) d + (M:ℝ)/10000 < Wits.Gaussian.R (post (p.source.map T)) v := by
  induction t generalizing L U A B with
  | leaf c k n => exact leaf hp hs hr hx ht h hd hw
  | splitA m left right ih ik =>
    rw [verify,Bool.and_eq_true] at hw
    rcases le_total d (tick m) with he|he
    · exact ih ht ⟨hd.1,he⟩ hw.1
    · exact ik ht ⟨he,hd.2⟩ hw.2
  | splitL m left right ih ik =>
    rw [verify,Bool.and_eq_true] at hw
    rcases le_total s (tick m) with he|he
    · exact ih ⟨ht.1,he⟩ hd hw.1
    · exact ik ⟨he,ht.2⟩ hd hw.2

end Cross
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapCrossC -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
def boundCX0 : Tree := .splitA 845 boundC6 boundC7
theorem readyCX0 : verify 4034 400 905 831 859 790 816 boundCX0 = true := by
  rw [boundCX0,verify,readyC6,readyC7]
  rfl

def boundCX1 : Tree := .splitL 790 boundC5 boundCX0
theorem readyCX1 : verify 4034 400 905 831 859 764 816 boundCX1 = true := by
  rw [boundCX1,verify,readyC5,readyCX0]
  rfl

def boundCX2 : Tree := .splitA 866 boundC10 boundC11
theorem readyCX2 : verify 4034 400 905 859 873 803 816 boundCX2 = true := by
  rw [boundCX2,verify,readyC10,readyC11]
  rfl

def boundCX3 : Tree := .splitL 803 boundC9 boundCX2
theorem readyCX3 : verify 4034 400 905 859 873 790 816 boundCX3 = true := by
  rw [boundCX3,verify,readyC9,readyCX2]
  rfl

def boundCX4 : Tree := .splitA 873 boundCX3 boundC12
theorem readyCX4 : verify 4034 400 905 859 887 790 816 boundCX4 = true := by
  rw [boundCX4,verify,readyCX3,readyC12]
  rfl

def boundCX5 : Tree := .splitL 790 boundC8 boundCX4
theorem readyCX5 : verify 4034 400 905 859 887 764 816 boundCX5 = true := by
  rw [boundCX5,verify,readyC8,readyCX4]
  rfl

def boundCX6 : Tree := .splitA 859 boundCX1 boundCX5
theorem readyCX6 : verify 4034 400 905 831 887 764 816 boundCX6 = true := by
  rw [boundCX6,verify,readyCX1,readyCX5]
  rfl

def boundCX7 : Tree := .splitL 764 boundC4 boundCX6
theorem readyCX7 : verify 4034 400 905 831 887 712 816 boundCX7 = true := by
  rw [boundCX7,verify,readyC4,readyCX6]
  rfl

def boundCX8 : Tree := .splitA 831 boundC3 boundCX7
theorem readyCX8 : verify 4034 400 905 775 887 712 816 boundCX8 = true := by
  rw [boundCX8,verify,readyC3,readyCX7]
  rfl

def boundCX9 : Tree := .splitL 712 boundC2 boundCX8
theorem readyCX9 : verify 4034 400 905 775 887 608 816 boundCX9 = true := by
  rw [boundCX9,verify,readyC2,readyCX8]
  rfl

def boundCX10 : Tree := .splitA 887 boundCX9 boundC13
theorem readyCX10 : verify 4034 400 905 775 1000 608 816 boundCX10 = true := by
  rw [boundCX10,verify,readyCX9,readyC13]
  rfl

def boundCX11 : Tree := .splitL 608 boundC1 boundCX10
theorem readyCX11 : verify 4034 400 905 775 1000 400 816 boundCX11 = true := by
  rw [boundCX11,verify,readyC1,readyCX10]
  rfl

def boundCX12 : Tree := .splitA 775 boundC0 boundCX11
theorem readyCX12 : verify 4034 400 905 550 1000 400 816 boundCX12 = true := by
  rw [boundCX12,verify,readyC0,readyCX11]
  rfl

theorem boxC : verify 4034 400 905 550 1000 400 816 boundCX12 = true := readyCX12

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/- Source module: V14OuterGapCrossB -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
def boundBX0 : Tree := .splitL 711 boundB7 boundB8
theorem readyBX0 : verify 3976 325 718 817 831 699 724 boundBX0 = true := by
  rw [boundBX0,verify,readyB7,readyB8]
  rfl

def boundBX1 : Tree := .splitA 817 boundB6 boundBX0
theorem readyBX1 : verify 3976 325 718 803 831 699 724 boundBX1 = true := by
  rw [boundBX1,verify,readyB6,readyBX0]
  rfl

def boundBX2 : Tree := .splitL 699 boundB5 boundBX1
theorem readyBX2 : verify 3976 325 718 803 831 674 724 boundBX2 = true := by
  rw [boundBX2,verify,readyB5,readyBX1]
  rfl

def boundBX3 : Tree := .splitA 803 boundB4 boundBX2
theorem readyBX3 : verify 3976 325 718 775 831 674 724 boundBX3 = true := by
  rw [boundBX3,verify,readyB4,readyBX2]
  rfl

def boundBX4 : Tree := .splitL 674 boundB3 boundBX3
theorem readyBX4 : verify 3976 325 718 775 831 624 724 boundBX4 = true := by
  rw [boundBX4,verify,readyB3,readyBX3]
  rfl

def boundBX5 : Tree := .splitA 845 boundB11 boundB12
theorem readyBX5 : verify 3976 325 718 831 859 699 724 boundBX5 = true := by
  rw [boundBX5,verify,readyB11,readyB12]
  rfl

def boundBX6 : Tree := .splitL 699 boundB10 boundBX5
theorem readyBX6 : verify 3976 325 718 831 859 674 724 boundBX6 = true := by
  rw [boundBX6,verify,readyB10,readyBX5]
  rfl

def boundBX7 : Tree := .splitA 859 boundBX6 boundB13
theorem readyBX7 : verify 3976 325 718 831 887 674 724 boundBX7 = true := by
  rw [boundBX7,verify,readyBX6,readyB13]
  rfl

def boundBX8 : Tree := .splitL 674 boundB9 boundBX7
theorem readyBX8 : verify 3976 325 718 831 887 624 724 boundBX8 = true := by
  rw [boundBX8,verify,readyB9,readyBX7]
  rfl

def boundBX9 : Tree := .splitA 831 boundBX4 boundBX8
theorem readyBX9 : verify 3976 325 718 775 887 624 724 boundBX9 = true := by
  rw [boundBX9,verify,readyBX4,readyBX8]
  rfl

def boundBX10 : Tree := .splitL 624 boundB2 boundBX9
theorem readyBX10 : verify 3976 325 718 775 887 524 724 boundBX10 = true := by
  rw [boundBX10,verify,readyB2,readyBX9]
  rfl

def boundBX11 : Tree := .splitA 887 boundBX10 boundB14
theorem readyBX11 : verify 3976 325 718 775 1000 524 724 boundBX11 = true := by
  rw [boundBX11,verify,readyBX10,readyB14]
  rfl

def boundBX12 : Tree := .splitL 524 boundB1 boundBX11
theorem readyBX12 : verify 3976 325 718 775 1000 325 724 boundBX12 = true := by
  rw [boundBX12,verify,readyB1,readyBX11]
  rfl

def boundBX13 : Tree := .splitA 775 boundB0 boundBX12
theorem readyBX13 : verify 3976 325 718 550 1000 325 724 boundBX13 = true := by
  rw [boundBX13,verify,readyB0,readyBX12]
  rfl

theorem boxB : verify 3976 325 718 550 1000 325 724 boundBX13 = true := readyBX13

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/- Source module: V14OuterGapCrossA -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
def boundAX0 : Tree := .splitA 537 boundA3 boundA4
theorem readyAX0 : verify 3976 325 16570 525 550 325 365 boundAX0 = true := by
  rw [boundAX0,verify,readyA3,readyA4]
  rfl

def boundAX1 : Tree := .splitL 365 boundAX0 boundA5
theorem readyAX1 : verify 3976 325 16570 525 550 325 405 boundAX1 = true := by
  rw [boundAX1,verify,readyAX0,readyA5]
  rfl

def boundAX2 : Tree := .splitA 525 boundA2 boundAX1
theorem readyAX2 : verify 3976 325 16570 500 550 325 405 boundAX2 = true := by
  rw [boundAX2,verify,readyA2,readyAX1]
  rfl

def boundAX3 : Tree := .splitL 405 boundAX2 boundA6
theorem readyAX3 : verify 3976 325 16570 500 550 325 485 boundAX3 = true := by
  rw [boundAX3,verify,readyAX2,readyA6]
  rfl

def boundAX4 : Tree := .splitA 500 boundA1 boundAX3
theorem readyAX4 : verify 3976 325 16570 450 550 325 485 boundAX4 = true := by
  rw [boundAX4,verify,readyA1,readyAX3]
  rfl

def boundAX5 : Tree := .splitL 485 boundAX4 boundA7
theorem readyAX5 : verify 3976 325 16570 450 550 325 645 boundAX5 = true := by
  rw [boundAX5,verify,readyAX4,readyA7]
  rfl

def boundAX6 : Tree := .splitA 450 boundA0 boundAX5
theorem readyAX6 : verify 3976 325 16570 350 550 325 645 boundAX6 = true := by
  rw [boundAX6,verify,readyA0,readyAX5]
  rfl

def boundAX7 : Tree := .splitL 645 boundAX6 boundA8
theorem readyAX7 : verify 3976 325 16570 350 550 325 966 boundAX7 = true := by
  rw [boundAX7,verify,readyAX6,readyA8]
  rfl

theorem boxA : verify 3976 325 16570 350 550 325 966 boundAX7 = true := readyAX7

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/- Source module: V14OuterGapCrossBoxes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross
variable {p : Parameters} {r s d v : ℝ} {T : ℝ → ℝ}

theorem marginA (hp : p.σ = 5) (hr : 39.76 ≤ r) (hs : s ∈ Icc (3.25:ℝ) 9.66)
    (hd : d ∈ Icc (3.5:ℝ) 5.5) (h : Before p T r (r+s) v (d-0.5)) :
    upper s 3.25 d + 1.6570 < R (post (p.source.map T)) v := by
  apply lt_of_eq_of_lt _ (full hp (by linarith only [hs.1]) (by linarith only [hr])
    (by norm_num [tick];linarith only [hr])
    (by constructor <;> norm_num [tick] <;> linarith only [hs.1,hs.2])
    h (by constructor <;> norm_num [tick] <;> linarith only [hd.1,hd.2]) boxA)
  norm_num [tick]

theorem marginB (hp : p.σ = 5) (hr : 39.76 ≤ r) (hs : s ∈ Icc (3.25:ℝ) 7.24)
    (hd : d ∈ Icc (5.5:ℝ) 10) (h : Before p T r (r+s) v (d-0.5)) :
    upper s 3.25 d + 0.0718 < R (post (p.source.map T)) v := by
  apply lt_of_eq_of_lt _ (full hp (by linarith only [hs.1]) (by linarith only [hr])
    (by norm_num [tick];linarith only [hr])
    (by constructor <;> norm_num [tick] <;> linarith only [hs.1,hs.2])
    h (by constructor <;> norm_num [tick] <;> linarith only [hd.1,hd.2]) boxB)
  norm_num [tick]

theorem marginC (hp : p.σ = 5) (hr : 40.34 ≤ r) (hs : s ∈ Icc (4:ℝ) 8.16)
    (hd : d ∈ Icc (5.5:ℝ) 10) (h : Before p T r (r+s) v (d-0.5)) :
    upper s 4 d + 0.0905 < R (post (p.source.map T)) v := by
  apply lt_of_eq_of_lt _ (full hp (by linarith only [hs.1]) (by linarith only [hr])
    (by norm_num [tick];linarith only [hr])
    (by constructor <;> norm_num [tick] <;> linarith only [hs.1,hs.2])
    h (by constructor <;> norm_num [tick] <;> linarith only [hd.1,hd.2]) boxC)
  norm_num [tick]

end Cross
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapCrossExit -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {p : Parameters} {r s u v : ℝ} {T h : ℝ → ℝ}

theorem Crossing.jump (c : Crossing p T h r s u v)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (hr : 39.76 ≤ r)
    (hs : s ≤ 9.66) (hd : 3.5 ≤ v-u) : 5.5 < v-u := by
  by_contra! hu
  have hm := marginA hp hr ⟨c.displacement.trans c.beyond,hs⟩ ⟨hd,hu⟩ c.before
  linarith only [hm,c.upper hk c.displacement (by linarith only [hd])]

theorem Crossing.late (c : Crossing p T h r s u v)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (hr : 39.76 ≤ r)
    (hd : 3.5 ≤ v-u) : 47 < r+s := by
  by_contra! he
  have hs : s ≤ 7.24 := by linarith
  have hg := c.jump hp hk hr (by linarith only [hs]) hd
  have hu := below_ten c hk (by linarith only [hs,c.displacement])
  have hm := marginB hp hr ⟨c.displacement.trans c.beyond,hs⟩ ⟨hg.le,hu.le⟩ c.before
  linarith only [hm,c.upper hk c.displacement (by linarith only [hd])]

theorem Crossing.later (c : Crossing p T h r s u v)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04)
    (hr : r ∈ Icc (40.34:ℝ) 40.40) (hu : 44.40 ≤ u) (hd : 3.5 ≤ v-u) :
    48.5 < r+s := by
  by_contra! he
  have hs : s ≤ 8.16 := by linarith only [he,hr.1]
  have h₁ : 4 ≤ u-r := by linarith only [hu,hr.2]
  have hg := c.jump hp hk (by linarith only [hr.1]) (by linarith only [hs]) hd
  have h₂ := below_ten c hk (by linarith only [hs,h₁])
  have hm := marginC hp hr.1 ⟨h₁.trans c.beyond,hs⟩ ⟨hg.le,h₂.le⟩ c.before
  linarith only [hm,c.upper hk h₁ (by linarith only [hd])]

end Cross
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterGapLiftDichotomy -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {T h : ℝ → ℝ} {r u v x : ℝ}

theorem Initial.alternatives (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hD : 3.25 ≤ u-r) (hx : x ≤ 49.4) (hv : Opt (p.k^2) (R h) x v) :
    v-u < 0.5 ∨ (5.5 < v-u ∧ 47 < x ∧ (r ≤ 40.40 → 40.34 ≤ r → 44.40 ≤ u → 48.5 < x)) := by
  rcases h₀.avoid hk hD hx hv with ha|ha
  · exact Or.inl ha
  obtain ⟨s,w,hs,hw,he,hc⟩ := h₀.first_crossing hk hD hx hv ha.le
  have hh := hc.jump h₀.scale hk h₀.cut (by linarith only [h₀.cut,hs,hx]) he
  exact Or.inr ⟨by linarith only [hh,hw],(hc.late h₀.scale hk h₀.cut he).trans_le hs,
    fun hr hr' hu => (hc.later h₀.scale hk ⟨hr',hr⟩ hu he).trans_le hs⟩

theorem Initial.dichotomy (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hD : 3.25 ≤ u-r) (hx : x ∈ Ioc r 49.4) :
    (0 ≤ T x-u ∧ T x-u < 0.5) ∨ (5.5 < T x-u ∧ 47 < x ∧
      (r ∈ Icc (40.34:ℝ) 40.40 → 44.40 ≤ u → 48.5 < x)) := by
  rcases h₀.alternatives hk hD hx.2 (h₀.policy.opt x) with hh|hh
  · exact Or.inl ⟨sub_nonneg.mpr (ordered p.Kpos hx.1 h₀.first (h₀.policy.opt x)),hh⟩
  exact Or.inr ⟨hh.1,hh.2.1,fun hr => hh.2.2 hr.2 hr.1⟩

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/- Source module: V14OuterPositions -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Local13
variable {θ c : ℝ}

theorem tight_range (alt : Bool) (ht : |θ-phase| ≤ 1.76e-7) :
    nominal alt θ ∈ Ioo (40.3716:ℝ) 40.3718 := by
  have he : |argument θ| ≤ (1:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.004| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [ht]
  have hh {C : List ℤ} {m : ℤ} (h : lower phaseB 1 m C = true) :
      (m:ℝ)/10000 < curve C (argument θ) :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value])
      (he.trans (by norm_num [phaseB,Axis.value])) he h
  cases alt
  · have h₁ := hh (C:=minus [] (cuts 1)) (m:=403716) (by decide +kernel)
    have h₂ := hh (C:=cuts 1) (m:=-403718) (by decide +kernel)
    rw [curve_minus,show curve [] (argument θ) = 0 from rfl] at h₁
    change -curve (cuts 1) (argument θ) ∈ _
    norm_num at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  have h₁ := hh (C:=cuts 12) (m:=403716) (by decide +kernel)
  have h₂ := hh (C:=minus [] (cuts 12)) (m:=-403718) (by decide +kernel)
  rw [curve_minus,show curve [] (argument θ) = 0 from rfl] at h₂
  change curve (cuts 12) (argument θ) ∈ _
  norm_num at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem cut_first (alt : Bool) (ht : |θ-phase| ≤ 1.76e-7)
    (hc : |c-nominal alt θ| ≤ 0.00965) : c ∈ Ioo (40.36:ℝ) 40.382 := by
  have hh := tight_range alt ht
  constructor <;> linarith only [hh.1,hh.2,(abs_le.mp hc).1,(abs_le.mp hc).2]

theorem cut_second (alt : Bool) (ht : |θ-phase| ≤ 3.45e-8)
    (hc : |c-nominal alt θ| ≤ 0.00189) : c ∈ Ioo (40.369:ℝ) 40.382 := by
  have hh := tight_range alt (ht.trans (by norm_num))
  constructor <;> linarith only [hh.1,hh.2,(abs_le.mp hc).1,(abs_le.mp hc).2]
end Debit

end Wits.Gaussian.V14.Outer
end
end
