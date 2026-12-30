/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracFarGrid_M
public import WitsBenchmark.PracGridDebit

public import WitsBenchmark.PracOrdinate
public import WitsBenchmark.PracRationalFactor_M













public import WitsBenchmark.PracMultiplier
public import WitsBenchmark.PracRoundedIndex

/- Source module: PracSourceFloor_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def window : Finset ℤ := Finset.Icc (-500) 500

theorem safe_row (hs : p.σ=5) (i : ℤ) (hi : i ∈ window) :
    0 ≤ scaled i ∧ scaled i ≤ siteMass p i := by
  have he : i.natAbs ≤ 500 := by
    have hh := Finset.mem_Icc.mp hi
    omega
  have hu := source_exponent i he
  have hx := Real.exp_pos (site i ^ 2/50)
  refine ⟨by unfold scaled;positivity,(mass_floor _ (hx.trans_le hu)).trans ?_⟩
  rw [siteMass,source_factor,source_density hs]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (div_le_div_of_nonneg_left (div_nonneg normal_lower.1 (by norm_num)) hx hu).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right normal_lower.2 (by norm_num)) hx.le)

theorem budget_row (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04) :
    ∑ i ∈ window, scaled i*Remote.score p f (p.fit f) (site i) ≤
        p.optimum+0.04*0.04^2/6 ∧
    ∑ i ∈ window, scaled i ≤ 1 :=
  (site_budget ht hs hk window (safe_row hs)).symm

theorem debit_row (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    {F : ℤ → ℝ → ℝ}
    (hF : ∀ i ∈ window, Quote (site i) (Remote.score p f (p.fit f) (site i)) (F i)) :
    Integrable (total window scaled F) uniform ∧
    (∫ t, total window scaled F t ∂uniform) ≤ p.optimum+1/37500 :=
  debit ht hs hk window (safe_row hs) hF

theorem cost_row (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    {F : ℤ → ℝ → ℝ}
    (hF : ∀ i ∈ window, Quote (site i) (Remote.score p f (p.fit f) (site i)) (F i))
    (hmin : ∀ t ∈ Ico (0:ℝ) 1, 16579826864/10^11 ≤ total window scaled F t) :
    0.16577160197 < p.optimum := path_price ht hs hk window (safe_row hs) hF hmin

end Wits.Gaussian.Local.Numbers
end
end

/- Source module: PracFeeBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {Y : ℕ → ℝ} {i j : ℕ}

theorem fee_bracket (h : Grid Y) (hi : Fits i m n) :
    m*Y i ≤ fee Y i m n ∧ fee Y i m n ≤ m*Y (i+1) := by
  have hh := (slope_safe h hi.1).1
  constructor
  · rw [fee_lower]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hi.2.2.2.1) hh)
  rw [fee_upper]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi.2.2.2.2) hh)

theorem fee_ratio_lo (h : Grid Y) (hi : Fits i m n) :
    n*(Y (i+1)/axis (i+1)) ≤ fee Y i m n := by
  have hh := mul_nonneg (sub_nonneg.mpr hi.2.2.2.2) (slope_safe h hi.1).2
  rw [offset_next] at hh
  rw [← mul_div_assoc,div_le_iff₀ (axis_pos (Nat.succ_pos i)),fee_upper]
  linarith only [hh]

theorem fee_ratio_hi (h : Grid Y) (hi : Fits i m n) (hp : 0 < i) :
    fee Y i m n ≤ n*(Y i/axis i) := by
  have hh := mul_nonneg (sub_nonneg.mpr hi.2.2.2.1) (slope_safe h hi.1).2
  rw [offset] at hh
  rw [← mul_div_assoc,le_div_iff₀ (axis_pos hp),fee_lower]
  linarith only [hh]

theorem fee_monotone (h : Grid Y) (hi : Fits i m n) (hj : Fits j u v)
    (hm : m ≤ u) (hn : n ≤ v) : fee Y i m n ≤ fee Y j u v := by
  rcases lt_trichotomy i j with h1|h1|h1
  · refine (fee_bracket h hi).2.trans (le_trans ?_ (fee_bracket h hj).1)
    exact mul_le_mul hm (h.rising h1 hj.1.le) (h.nonneg _) hj.2.1
  · subst j
    have h2 := slope_safe h hi.1
    exact add_le_add (mul_le_mul_of_nonneg_right hm h2.2) (mul_le_mul_of_nonneg_right hn h2.1)
  have hp := Nat.zero_lt_of_lt h1
  exact (fee_ratio_hi h hi hp).trans ((mul_le_mul hn (h.falling (Nat.succ_pos j) h1 hi.1.le)
    (div_nonneg (h.nonneg _) (axis_pos hp).le) hj.2.2.1).trans (fee_ratio_lo h hj))

def Price (Y : ℕ → ℝ) (i : ℕ) (m n : ℝ) :=
  ⌊fee Y i (max m n) (65536*min m n)/10^8⌋

theorem price_mono (h : Grid Y) (hi : Fits i (max m n) (65536*min m n))
    (hj : Fits j (max u v) (65536*min u v)) (hm : m ≤ u) (hn : n ≤ v) :
    Price Y i m n ≤ Price Y j u v := by
  exact Int.floor_mono (div_le_div_of_nonneg_right (fee_monotone h hi hj
    (max_le_max hm hn) (mul_le_mul_of_nonneg_left (min_le_min hm hn) (by norm_num))) (by norm_num))

end Wits.Gaussian.Local.Route
end
end

/- Source module: PracNatPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

theorem twice_floor (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    ((((a+b/c)/d:ℕ):ℤ)) = ⌊((a:ℝ)+(b:ℝ)/c)/d⌋ := by
  have hh := Numbers.division b c hc
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hi : ((a+b/c)/d)*d ≤ a+b/c := Nat.div_mul_le_self _ _
  have hj : a+b/c+1 ≤ ((a+b/c)/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  symm
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp,Int.cast_natCast]
  refine ⟨le_trans ?_ (add_le_add le_rfl hh.1),?_⟩
  · exact_mod_cast hi
  have hv : (a:ℝ)+(↑(b/c):ℝ)+1 ≤ ((↑((a+b/c)/d):ℝ)+1)*d := by exact_mod_cast hj
  linarith only [hv,hh.2]

def tabCharge (p q i u v : ℕ) :=
  (p*u+((65536*q-p*i^2)*(v-u))/((i+1)^2-i^2))/10^8

theorem exact_charge (p q i u v : ℕ) (hp : q ≤ p) (hu : u ≤ v) (hd : p*i^2 ≤ 65536*q)
    {Y : ℕ → ℝ} (h1 : Y i = u) (h2 : Y (i+1) = v) :
    (tabCharge p q i u v : ℤ) = Price Y i p q := by
  have hh : i^2 < (i+1)^2 := pow_lt_pow_left₀ (Nat.lt_succ_self i) (by omega) (by decide)
  rw [tabCharge,twice_floor _ _ _ _ (Nat.sub_pos_of_lt hh) (by decide),Price,
    max_eq_left (by exact_mod_cast hp : (q:ℝ) ≤ p),min_eq_right (by exact_mod_cast hp : (q:ℝ) ≤ p)]
  rw [fee_lower,gradient,h1,h2,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_sub hu,
    Nat.cast_sub hh.le,axis,axis]
  push_cast
  congr 1
  ring

theorem same_end (p q y : ℕ) (hp : q = p) {Y : ℕ → ℝ} (hy : Y 256 = y) :
    ((p*y/10^8:ℕ):ℤ) = Price Y 255 p q := by
  subst q
  have hh := twice_floor (p*y) 0 1 (10^8) (by decide) (by decide)
  rw [Nat.zero_div,add_zero,Nat.cast_zero,zero_div,add_zero,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] at hh
  rw [hh,Price,max_self,min_self,fee_upper,show (255:ℕ)+1=256 by decide,hy,axis]
  norm_num;congr 1;ring

end Wits.Gaussian.Local.Route
end
end

/- Source module: PracOrdTest -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def verify (k old : ℕ) : List ℕ → Bool
  | [] => true
  | v::vs => decide (old ≤ v ∧ v*k^2 ≤ old*(k+1)^2 ∧ v ≤ 10^8 ∧ v-old < 10000000) &&
      verify (k+1) v vs

def entry : List ℕ → ℕ → ℕ
  | [],_ => 0
  | u::_,0 => u
  | _::vs,i+1 => entry vs i

theorem verification (l : List ℕ) (k old : ℕ) (h : verify k old l = true)
    (i : ℕ) (hi : i < l.length) :
    entry (old::l) i ≤ entry (old::l) (i+1) ∧
    entry (old::l) (i+1)*(k+i)^2 ≤ entry (old::l) i*(k+i+1)^2 ∧
    entry (old::l) (i+1) ≤ 10^8 ∧ entry (old::l) (i+1)-entry (old::l) i < 10000000 := by
  induction l generalizing k old i with
  | nil => simp at hi
  | cons v vs ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => simpa only [entry,Nat.add_zero] using h.1
    | succ i =>
      have hv := ih (k+1) v h.2 i (by simpa using hi)
      rw [show k+1+i=k+(i+1) by omega] at hv
      exact hv

def ordinateRow (l : List ℕ) (i : ℕ) : ℝ := entry (0::l) i
def checked (l : List ℕ) := (l.length == 256) && verify 0 0 l
theorem valid_grid {l : List ℕ} (h : checked l = true) : Grid (ordinateRow l) := by
  rw [checked,Bool.and_eq_true,beq_iff_eq] at h
  have ht (i : ℕ) (hi : i < 256) := verification l 0 0 h.2 i (by rwa [h.1])
  refine ⟨fun i => Nat.cast_nonneg _,fun i hi => ?_,fun i hi => ?_⟩
  · exact Nat.cast_le.mpr (ht i hi).1
  have hh := (ht i hi).2.1
  rw [Nat.zero_add] at hh
  unfold ordinateRow axis
  exact_mod_cast hh

end Wits.Gaussian.Local.Route
end
end

/- Source module: PracNatCharge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def address (p q : ℕ) := Nat.sqrt (65536*q/p)
def band (p q : ℕ) := if q=p then 255 else address p q
def payment (l : List ℕ) (p q : ℕ) :=
  if q=0 then 0 else if q=p then p*entry (0::l) 256/10^8 else
    let i := address p q
    tabCharge p q i (entry (0::l) i) (entry (0::l) (i+1))

variable {p q : ℕ} {l : List ℕ}

theorem exact_band (hp : q < p) :
    address p q < 256 ∧ p*(address p q)^2 ≤ 65536*q ∧
    65536*q < p*(address p q+1)^2 := by
  have h1 := Nat.zero_lt_of_lt hp
  rw [address]
  constructor
  · rw [Nat.sqrt_lt',Nat.div_lt_iff_lt_mul h1];omega
  constructor
  · rw [Nat.mul_comm,← Nat.le_div_iff_mul_le h1,pow_two]
    exact Nat.sqrt_le _
  rw [Nat.mul_comm p,← Nat.div_lt_iff_lt_mul h1,pow_two]
  exact Nat.lt_succ_sqrt _

theorem band_fits (hp : q ≤ p) : Fits (band p q) p (65536*q) := by
  rw [band]
  split
  next he =>
    subst q
    unfold Fits axis
    norm_num
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p]
  next he =>
    obtain ⟨h0,h1,h2⟩ := exact_band (lt_of_le_of_ne hp he)
    unfold Fits axis
    exact ⟨h0,by positivity,by positivity,by exact_mod_cast h1,by exact_mod_cast h2.le⟩

theorem charge_price (hc : checked l = true) (hp : q ≤ p) :
    (payment l p q : ℤ) = Price (ordinateRow l) (band p q) p q := by
  rw [payment]
  split
  next hz =>
    subst q
    by_cases he : 0=p
    · subst p
      simp [Price,fee]
    have ht : band p 0 = 0 := by simp [band,he,address]
    have hy : ordinateRow l 0 = 0 := by rw [ordinateRow,entry];norm_num
    rw [Price,ht,fee_lower,hy,axis,min_eq_right (show ((0:ℕ):ℝ) ≤ p by exact_mod_cast hp)]
    norm_num
  split
  next he =>
    rw [band,if_pos he]
    exact same_end _ _ _ he rfl
  next he =>
    rw [band,if_neg he]
    have hu := ((valid_grid hc).up _ (exact_band (lt_of_le_of_ne hp he)).1)
    unfold ordinateRow at hu
    exact exact_charge _ _ _ _ _ hp (Nat.cast_le.mp hu)
      (exact_band (lt_of_le_of_ne hp he)).2.1 rfl rfl

end Wits.Gaussian.Local.Route
end
end

/- Source module: PracLegCertificate -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5000
variable {s N i j : ℕ}

def VertexMix (m n : ℝ) (j : ℕ) (w k : ℝ) :=
  w ∈ Icc (0:ℝ) 1 ∧ 0 < k ∧ k ≤ m ∧ 0 < k*((1-w)*ratio j+w*ratio (j+1)) ∧
  k*((1-w)*ratio j+w*ratio (j+1)) ≤ n

theorem certified_leg (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < 4200)
    (ha : gap (s-1) ≤ a) (hb : b ≤ gap (s+1)) (hg : g ∈ Icc a b)
    (hv : VertexMix m n j w k) :
    ∃ F : Leg a b g m n (point 4200 i) (point 4200 (i+1)),
      line s j w k i ≤ F.exactBill (gap s) := by
  obtain ⟨hw,hk,hk',hn,hn'⟩ := hv
  have hq := ha.trans hg.1
  have hl := massW_pos s 4200 i
  have hr := massW_pos s 4200 (4200-1-i)
  have ht := cutoff_cap hs hS hi
  let v := k*((1-w)*ratio j+w*ratio (j+1))
  let F : Leg a b g m n (point 4200 i) (point 4200 (i+1)) := {
    x := k*massW s 4200 i
    y := v*massW s 4200 (4200-1-i)
    D := cutoff s 4200 i
    posx := mul_pos hk hl
    posy := mul_pos hn hr
    left := fun t h => mul_le_mul hk' (left_weight hs hq hi h) hl.le (hk.le.trans hk')
    right := fun t h => mul_le_mul hn' (right_weight hs hq hi h) hr.le (hn.le.trans hn')
    bound := fun t h => limit_dominates hs ha hb (hg.1.trans hg.2) h
    valid := rebate_pos ht.1 ht.2 }
  refine ⟨F,?_⟩
  have hh := F.interpolate (gap_pos (show 0 < s by omega)).le
    (show 0 ≤ ratio j by unfold ratio;positivity)
    (show 0 ≤ ratio (j+1) by unfold ratio;positivity)
    hw (show F.x = k*massW s 4200 i by rfl)
    (show F.y = v*massW s 4200 (4200-1-i) by rfl)
    hk.le hl hr.le (cell_bounds hi).2.1
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (sample_lower hs hS hi j) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (sample_lower hs hS hi (j+1)) hw.1)) hk.le).trans hh

theorem grid_supports (hs : 88 ≤ s) (hS : s+1 ≤ 200)
    (hg : g ∈ Icc (gap s) (gap (s+1)))
    (h1 : VertexMix m n i w x) (h2 : VertexMix m n j v y) :
    Supports 4200 (gap s) (gap (s+1)) g m n (line s i w x) (line (s+1) j v y) := by
  intro k hk
  have h3 : gap (s-1) ≤ gap s := by rw [step_down (by omega)];linarith
  have h4 : gap (s+1) ≤ gap (s+1+1) := by rw [step_up (s+1)];linarith
  obtain ⟨F,hF⟩ := certified_leg hs (by omega) hk h3 le_rfl hg h1
  obtain ⟨G,hG⟩ := certified_leg (by omega : 88 ≤ s+1) hS hk (by rw [Nat.add_sub_cancel]) h4 hg h2
  exact ⟨F,G,hF,hG⟩

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracGGIntegerRisk_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {s i j : ℕ}

def blend (s i : ℕ) (w k : ℝ) :=
  k*((1-w)*((gridInt s i:ℝ)/10^8)+w*((gridInt s (i+1):ℝ)/10^8))

theorem fit_knots (hg : knot0 g = gap s) : g ∈ Icc (gap s) (gap (s+1)) := by
  obtain ⟨hw,he⟩ := between_knots g
  rw [step_up,← hg]
  exact ⟨by linarith only [hw.1,he],by linarith only [hw.2,he]⟩

structure PriceCertificate (g m n : ℝ) (F : ℝ → ℝ) (s i j : ℕ) (w x v y : ℝ) : Prop where
  lo : 88 ≤ s
  hi : s+1 ≤ 200
  step : knot0 g = gap s
  first : VertexMix m n i w x
  second : VertexMix m n j v y
  down : F (gap s) ≤ blend s i w x
  up : F (gap (s+1)) ≤ blend (s+1) j v y

theorem integer_risk (hg : 4.6 ≤ g) (F : ℝ → ℝ) (hc : Continuous h)
    (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hp : PriceCertificate g m n F s i j w x v y) :
    (∫ t, F (move (z+g) t-move z t) ∂uniform) ≤ m*rightPart h z+n*leftPart h (z+g) := by
  have ht := grid_supports hp.lo hp.hi (fit_knots hp.step) hp.first hp.second
  have h1 := hp.down.trans (line_sum hp.first.1 hp.first.2.1.le s i)
  have h2 := hp.up.trans (line_sum hp.second.1 hp.second.2.1.le (s+1) j)
  rw [step_up,← hp.step] at ht
  rw [← hp.step] at h1
  rw [step_up,← hp.step] at h2
  have hm := hp.first.2.1.le.trans hp.first.2.2.1
  have hn := hp.first.2.2.2.1.le.trans hp.first.2.2.2.2
  exact gap_average hc hD hh hg hm hn ht F h1 h2 z


end Wits.Gaussian.Local.Table
end
end

/- Source module: PracReflectedLeg -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5500

def flipLeg (F : Leg a b g n m (1-r) (1-l)) : Leg a b g m n l r where
  x := F.y
  y := F.x
  D := F.D
  posx := F.posy
  posy := F.posx
  left := by
    intro t ht
    have hh := F.right (1-t) ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
    rw [sub_sub_cancel] at hh
    exact hh
  right := by
    intro t ht
    exact F.left (1-t) ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
  bound := by
    intro t ht
    have hh := F.bound (1-t) ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
    rw [limit,sub_sub_cancel,max_comm (1-t)] at hh
    exact hh
  valid := F.valid

theorem flip_cost (F : Leg a b g n m (1-r) (1-l)) (k : ℝ) :
    (flipLeg F).exactBill k = F.exactBill k := by
  have hh : (flipLeg F).integrand k = fun t => F.integrand k (1-t) := by
    ext t
    rw [Leg.integrand,Leg.integrand,core_symm]
    rfl
  rw [Leg.exactBill,Leg.exactBill,hh,intervalIntegral.integral_comp_sub_left]

def reverseIndex (i : ℕ) := 4199-i
theorem reverse_4200 (A : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4200, A (reverseIndex i) = ∑ i ∈ Finset.range 4200, A i := by
  refine Finset.sum_bij (fun i _ => reverseIndex i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i h;simp only [Finset.mem_range,reverseIndex];omega
  · intro i hi j hj h
    rw [Finset.mem_range] at hi hj
    simp only [reverseIndex] at h;omega
  intro j hj
  rw [Finset.mem_range] at hj
  exact ⟨4199-j,Finset.mem_range.mpr (by omega),by simp only [reverseIndex];omega⟩

variable {s i j : ℕ}

theorem reverse_cell (hi : i < 4200) :
    point 4200 (reverseIndex i) = 1-point 4200 (i+1) ∧
    point 4200 (reverseIndex i+1) = 1-point 4200 i := by
  rw [reverseIndex,show 4199-i+1=4200-i by omega]
  unfold point
  rw [Nat.cast_sub (by omega : i ≤ 4199),Nat.cast_sub (by omega : i ≤ 4200)]
  push_cast
  constructor <;> ring

theorem reverse_leg (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < 4200)
    (ha : gap (s-1) ≤ a) (hb : b ≤ gap (s+1)) (hg : g ∈ Icc a b)
    (hv : VertexMix n m j w k) :
    ∃ F : Leg a b g m n (point 4200 i) (point 4200 (i+1)),
      line s j w k (reverseIndex i) ≤ F.exactBill (gap s) := by
  have hh := certified_leg hs hS (show reverseIndex i < 4200 by unfold reverseIndex;omega) ha hb hg hv
  rw [(reverse_cell hi).1,(reverse_cell hi).2] at hh
  obtain ⟨F,hF⟩ := hh
  exact ⟨flipLeg F,hF.trans (flip_cost F _).ge⟩

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracBothKnots -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5500
open Sites
variable {s i j : ℕ}

def Payable (s : ℕ) (m n cost : ℝ) : Prop :=
  cost ≤ 0 ∨ ∃ j w k, cost ≤ blend s j w k ∧
    (VertexMix m n j w k ∨ VertexMix n m j w k)

def Covered (a b g m n : ℝ) (s : ℕ) (cost : ℝ) :=
  ∃ A : ℕ → ℝ, cost ≤ ∑ i ∈ Finset.range 4200, A i ∧
    ∀ i, i < 4200 → ∃ F : Leg a b g m n (point 4200 i) (point 4200 (i+1)),
      A i ≤ F.exactBill (gap s)

theorem zero_covered (hs : 88 ≤ s) (hS : s ≤ 200)
    (ha : gap (s-1) ≤ a) (hb : b ≤ gap (s+1)) (hg : g ∈ Icc a b)
    (hm : 0 < m) (hn : 0 < n) (hc : c ≤ 0) : Covered a b g m n s c := by
  have hv : VertexMix m n 255 1 (min m n) := by
    have he : (1-1:ℝ)*ratio 255+1*ratio (255+1) = 1 := by norm_num [ratio]
    have hp := lt_min hm hn
    rw [VertexMix,he,mul_one]
    exact ⟨⟨zero_le_one,le_rfl⟩,hp,min_le_left _ _,hp,min_le_right _ _⟩
  refine ⟨fun _ => 0,by simpa using hc,?_⟩
  intro i hi
  obtain ⟨F,hF⟩ := certified_leg hs hS hi ha hb hg hv
  apply Exists.intro F
  refine le_trans ?_ hF
  rw [line,sub_self,zero_mul,zero_add,one_mul,sample]
  have hh := amount_nonneg (cellPay false s 256 (255+1) 4200 i (factorG s 4200 i))
  exact mul_nonneg (lt_min hm hn).le (div_nonneg
    (mul_nonneg (mul_nonneg normal_lower.1 (pow_nonneg (gap_pos (show 0 < s by omega)).le _)) hh)
    (by positivity))

theorem covered (hs : 88 ≤ s) (hS : s ≤ 200)
    (ha : gap (s-1) ≤ a) (hb : b ≤ gap (s+1)) (hg : g ∈ Icc a b)
    (hm : 0 < m) (hn : 0 < n) (hc : Payable s m n c) : Covered a b g m n s c := by
  rcases hc with hh|⟨j,w,k,hk,hv|hv⟩
  · exact zero_covered hs hS ha hb hg hm hn hh
  · exact ⟨line s j w k,hk.trans (line_sum hv.1 hv.2.1.le s j),
      fun _ hi => certified_leg hs hS hi ha hb hg hv⟩
  refine ⟨fun i => line s j w k (reverseIndex i),?_,fun _ hi => reverse_leg hs hS hi ha hb hg hv⟩
  rw [reverse_4200 (line s j w k)]
  exact hk.trans (line_sum hv.1 hv.2.1.le s j)

theorem combined (hs : 88 ≤ s) (hS : s+1 ≤ 200) (hg : knot0 g = gap s)
    (hm : 0 < m) (hn : 0 < n) (F : ℝ → ℝ)
    (h1 : Payable s m n (F (gap s))) (h2 : Payable (s+1) m n (F (gap (s+1)))) :
    ∃ A B, Supports 4200 (knot0 g) (knot0 g+0.04) g m n A B ∧
      F (knot0 g) ≤ ∑ i ∈ Finset.range 4200, A i ∧
      F (knot0 g+0.04) ≤ ∑ i ∈ Finset.range 4200, B i := by
  have hx := fit_knots hg
  have h3 : gap (s-1) ≤ gap s := by rw [step_down (by omega)];linarith
  have h4 : gap (s+1) ≤ gap (s+1+1) := by rw [step_up (s+1)];linarith
  obtain ⟨A,hA,ha⟩ := covered hs (by omega) h3 le_rfl hx hm hn h1
  obtain ⟨B,hB,hb⟩ := covered (by omega : 88 ≤ s+1) hS (by rw [Nat.add_sub_cancel]) h4 hx hm hn h2
  rw [hg,← step_up]
  refine ⟨A,B,?_,hA,hB⟩
  intro i hi
  obtain ⟨P,hp⟩ := ha i hi
  obtain ⟨Q,hq⟩ := hb i hi
  exact ⟨P,Q,hp,hq⟩

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracCutDecrease_M -/
@[expose] public section

/-! ### PracCutDecrease -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

theorem den_balance (g t : ℝ) : 1/4 ≤ shape g t 1 1 := by
  let A := g^2*t^2/2
  let B := g^2*(1-t)^2/2
  have h : 0 ≤ (t^2-(1-t)^2)*(exp A-exp B) := by
    rcases le_total ((1-t)^2) (t^2) with ha|ha
    · exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg g)) (by norm_num))))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg g)) (by norm_num))))
  have h1 := mul_nonneg (sq_nonneg (2*t-1)) (add_pos (Real.exp_pos A) (Real.exp_pos B)).le
  rw [shape,curvature,(tilt_pair one_pos one_pos g t).2.2,tilt,div_one,div_one,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← add_div,le_div_iff₀ (den_pos one_pos one_pos g t)]
  simp only [den,div_one]
  change _ * (exp A + exp B) ≤ exp A * t^2 + exp B * (1-t)^2
  linarith only [h,h1]

theorem less_far (hg : 3.55 ≤ g) (hs : g ≤ s) (t : ℝ) :
    Charge.core s t 1 1 ≤ Charge.core g t 1 1 := by
  have h : 0 < g := by linarith
  have h1 := h.trans_le hs
  have h2 : slope g t 1 1 ≤ 0 := by
    rw [Charge.slope,sub_nonpos,div_le_iff₀ h]
    have hh := mul_le_mul_of_nonneg_left (den_balance g t) (sq_nonneg g)
    nlinarith only [hg,hh]
  apply (Real.log_le_log_iff (core_pos one_pos one_pos h1 t)
    (core_pos one_pos one_pos h t)).mp
  exact (support_log one_pos one_pos h h1 t).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h2 (sub_nonneg.mpr hs)))

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCutGrid -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
def knot (i : ℕ) : ℝ := ((i:ℝ)-64)/128
def distAt (i : ℕ) := (i-64)+(64-i)
def tap (s i : ℕ) := node s 128 (distAt i)
def level (s i : ℕ) := up (tap s i+tap s (i+1)) 2
def slice (s i : ℕ) := cell (level s i) (level s (255-i)) 1 1 unit

def prefixSum (s : ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => prefixSum s i + slice s i

def cents (s : ℕ) := (100*phiInt*s^3*prefixSum s 256)/(128*10^14*25^3*unit)

theorem dist_sq (i : ℕ) : (distAt i:ℝ)^2 = ((i:ℝ)-64)^2 := by
  by_cases h : 64 ≤ i
  · rw [distAt,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,Nat.cast_ofNat]
  have hl : i ≤ 64 := by omega
  rw [distAt,Nat.sub_eq_zero_of_le hl,zero_add,Nat.cast_sub hl,Nat.cast_ofNat,sub_sq_comm]

theorem taps {s i : ℕ} (hs : s ≤ 117) (hi : i ≤ 256) :
    exp (gap s^2*knot i^2/2) ≤ amount (tap s i) := by
  have hd : distAt i ≤ 192 := by unfold distAt;omega
  have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs hs) hd) hd
  have h1 : s*s*distAt i*distAt i ≤ 32*(1250*128*128) := hu.trans (by decide)
  have h2 := exp_upper _ _ (by decide : 0 < 1250*128*128) h1
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [gap,knot];push_cast
  rw [mul_assoc ((s:ℝ)*s),← sq (distAt i:ℝ),dist_sq]
  ring

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracEverything -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {s : ℕ}

theorem free_if_empty (hc : Payable s m n c) (hz : ¬ (0 < m ∧ 0 < n)) : c ≤ 0 := by
  rcases hc with h0|⟨_,_,_,_,hv|hv⟩
  · exact h0
  · exact (hz ⟨hv.2.1.trans_le hv.2.2.1,hv.2.2.2.1.trans_le hv.2.2.2.2⟩).elim
  exact (hz ⟨hv.2.2.2.1.trans_le hv.2.2.2.2,hv.2.1.trans_le hv.2.2.1⟩).elim

theorem all_knots (hs : 88 ≤ s) (hS : s+1 ≤ 200) (hg : knot0 g = gap s)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (F : ℝ → ℝ)
    (h1 : Payable s m n (F (gap s))) (h2 : Payable (s+1) m n (F (gap (s+1))))
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hgap : 4.6 ≤ g) :
    (∫ t, F (move (z+g) t-move z t) ∂uniform) ≤ m*rightPart h z+n*leftPart h (z+g) := by
  by_cases hz : 0 < m ∧ 0 < n
  · obtain ⟨A,B,hA,hB,hC⟩ := combined hs hS hg hz.1 hz.2 F h1 h2
    exact gap_average hc hD hh hgap hm hn hA F hB hC z
  rw [(gap_test z g F).2,hg,← step_up]
  have hw := (between_knots g).1
  apply le_trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw.2)
    (free_if_empty h1 hz)) (mul_nonpos_of_nonneg_of_nonpos hw.1 (free_if_empty h2 hz)))
  have ha : ∀ a t, 0 ≤ account h a t := fun _ _ =>
    mul_nonneg (ladder_pos _).1.le (sq_nonneg _)
  exact add_nonneg (mul_nonneg hm (integral_nonneg (ha _))) (mul_nonneg hn (integral_nonneg (ha _)))

end Wits.Gaussian.Local.Table
end
end
end

/- Source module: PracActualFee -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def charge (l : List ℕ) (x y : ℕ) := payment l (max x y) (min x y)
def mixed (a c x : ℕ) := x*c/10^8+min a (x*(1450000-c)/10^8)
def ending (a x : ℕ) := min (x*1450000/10^8) a

variable {l : List ℕ} {x y u v : ℕ}

theorem payment_mono (hc : checked l = true) (h1 : y ≤ x) (h2 : v ≤ u)
    (hx : x ≤ u) (hy : y ≤ v) : payment l x y ≤ payment l u v := by
  rw [← Int.ofNat_le,charge_price hc h1,charge_price hc h2]
  apply price_mono (valid_grid hc) _ _ (by exact_mod_cast hx) (by exact_mod_cast hy)
  · have hh : (y:ℝ) ≤ x := by exact_mod_cast h1
    rw [max_eq_left hh,min_eq_right hh];exact band_fits h1
  have hh : (v:ℝ) ≤ u := by exact_mod_cast h2
  rw [max_eq_left hh,min_eq_right hh];exact band_fits h2

theorem charge_mono (hc : checked l = true) (hx : x ≤ u) (hy : y ≤ v) :
    charge l x y ≤ charge l u v :=
  payment_mono hc (min_le_max) (min_le_max) (max_le_max hx hy) (min_le_min hx hy)

theorem mixed_mono (a c : ℕ) : Monotone (mixed a c) := by
  intro x y h
  exact Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))
    (min_le_min_left _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ h)))

theorem ending_mono (a : ℕ) : Monotone (ending a) := by
  intro x y h
  exact min_le_min_right _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))

theorem entry_mono (hc : checked l = true) (q : ℕ) : Monotone (charge l q) :=
  fun _ _ => charge_mono hc le_rfl

theorem exit_mono (hc : checked l = true) (q : ℕ) : Monotone (fun p => charge l p q) :=
  fun _ _ h => charge_mono hc h le_rfl

end Wits.Gaussian.Local.Route
end
end

/- Source module: PracSlopes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route
variable {s i : ℕ}

def frac (i : ℕ) (m n : ℝ) :=
  (65536*n-m*axis i)/(m*(axis (i+1)-axis i))

theorem frac_mem (hf : Fits i m (65536*n)) (hm : 0 < m) :
    frac i m n ∈ Icc (0:ℝ) 1 := by
  have hp := mul_pos hm (sub_pos.mpr (axis_step i))
  refine ⟨div_nonneg (sub_nonneg.mpr hf.2.2.2.1) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [hf.2.2.2.2]

theorem axis_ratio (i : ℕ) : ratio i = axis i / 65536 := by rw [axis,ratio];ring

theorem frac_balance (i : ℕ) (hm : 0 < m) (n : ℝ) :
    m*((1-frac i m n)*ratio i+frac i m n*ratio (i+1))=n := by
  have he := div_mul_cancel₀ (65536*n-m*axis i) (mul_pos hm (sub_pos.mpr (axis_step i))).ne'
  rw [axis_ratio,axis_ratio,frac]
  linarith only [he]

theorem frac_cost (Y : ℕ → ℝ) (i : ℕ) (hm : 0 < m) (n : ℝ) :
    fee Y i m (65536*n) = m*((1-frac i m n)*Y i+frac i m n*Y (i+1)) := by
  have hp := sub_pos.mpr (axis_step i)
  rw [fee_lower,frac,gradient]
  field_simp
  ring

theorem same_units (i : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hf : Fits i m (65536*n)) (h1 : m/10^11 ≤ a) (h2 : n/10^11 ≤ b) :
    VertexMix a b i (frac i m n) (m/10^11) := by
  have he : m/10^11*((1-frac i m n)*ratio i+frac i m n*ratio (i+1)) = n/10^11 := by
    rw [div_mul_eq_mul_div,frac_balance i hm]
  exact ⟨frac_mem hf hm,by positivity,h1,he.symm ▸ (by positivity : 0 < n/10^11),he.trans_le h2⟩

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracScaledFee -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route
variable {s i : ℕ} {l : List ℕ}

def Accurate (s : ℕ) (l : List ℕ) := ∀ i, i ≤ 256 → ordinateRow l i ≤ (gridInt s i : ℝ)

theorem accurate_origin (s : ℕ) (l : List ℕ) : ordinateRow l 0 ≤ (gridInt s 0:ℝ) := by
  rw [ordinateRow,entry];simp

theorem lower_nodes (ha : Accurate s l) (hi : i < 256) (hw : w ∈ Icc (0:ℝ) 1) (hm : 0 ≤ m) :
    (m*((1-w)*ordinateRow l i+w*ordinateRow l (i+1)) / 10^8)/10^11 ≤
      blend s i w (m/10^11) := by
  rw [blend]
  have h1 := mul_le_mul_of_nonneg_left (ha i hi.le) (sub_nonneg.mpr hw.2)
  have h2 := mul_le_mul_of_nonneg_left (ha (i+1) hi) hw.1
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hm]

theorem pay_bound (ha : Accurate s l) (hm : 0 < m) (hn : n ≤ m) (hf : Fits i m (65536*n)) :
    (Price (ordinateRow l) i m n:ℝ)/10^11 ≤ blend s i (frac i m n) (m/10^11) := by
  rw [Price,max_eq_left hn,min_eq_right hn,frac_cost _ _ hm]
  exact (div_le_div_of_nonneg_right (Int.floor_le _) (by norm_num : (0:ℝ) ≤ 10^11)).trans
    (lower_nodes ha hf.1 (frac_mem hf hm) hm.le)

variable {p q : ℕ}

theorem payment_bound (ha : Accurate s l) (hc : checked l = true) (hp : q ≤ p) (hq : 0 < q)
    (h1 : (p:ℝ)/10^11 ≤ a) (h2 : (q:ℝ)/10^11 ≤ b) :
    ∃ w k, (payment l p q:ℝ)/10^11 ≤ blend s (band p q) w k ∧ VertexMix a b (band p q) w k := by
  have hm : 0 < (p:ℝ) := by exact_mod_cast hq.trans_le hp
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht : (payment l p q:ℝ)=(Price (ordinateRow l) (band p q) p q:ℝ) := by
    rw [← charge_price hc hp];norm_cast
  rw [ht]
  exact ⟨_,_,pay_bound ha hm (by exact_mod_cast hp) (band_fits hp),
    same_units _ hm hn (band_fits hp) h1 h2⟩

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracPriceLink -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route Sites
variable {s i : ℕ} {l : List ℕ} {p q : ℕ}

theorem price_payable (ha : Accurate s l) (hc : checked l = true)
    (h1 : (p:ℝ)/10^11 ≤ m) (h2 : (q:ℝ)/10^11 ≤ n) :
    Payable s m n ((Route.charge l p q:ℝ)/10^11) := by
  rw [Route.charge]
  rcases le_total q p with h|h
  · rw [max_eq_left h,min_eq_right h]
    rcases Nat.eq_zero_or_pos q with hq|hq
    · left;simp [hq,payment]
    obtain ⟨w,k,hu,hv⟩ := payment_bound ha hc h hq h1 h2
    exact Or.inr ⟨_,_,_,hu,Or.inl hv⟩
  rw [max_eq_right h,min_eq_left h]
  rcases Nat.eq_zero_or_pos p with hp|hp
  · left;simp [hp,payment]
  obtain ⟨w,k,hu,hv⟩ := payment_bound ha hc h hp h2 h1
  exact Or.inr ⟨_,_,_,hu,Or.inr hv⟩

theorem downward (hp : Payable s m n c) (h : x ≤ c) : Payable s m n x := by
  rcases hp with hh|⟨j,w,k,h1,h2⟩
  · exact Or.inl (h.trans hh)
  exact Or.inr ⟨j,w,k,h.trans h1,h2⟩

def Paid (s : ℕ) (m n c : ℝ) := ∃ (l : List ℕ) (p q : ℕ), Accurate s l ∧ checked l = true ∧
  (p:ℝ)/10^11 ≤ m ∧ (q:ℝ)/10^11 ≤ n ∧ c ≤ (Route.charge l p q:ℝ)/10^11

theorem Paid.payable (hp : Paid s m n c) : Payable s m n c := by
  obtain ⟨l,p,q,h0,h1,h2,h3,h4⟩ := hp
  exact downward (price_payable h0 h1 h2 h3) h4

theorem average_paid (hs : 88 ≤ s) (hS : s+1 ≤ 200) (hg : knot0 g = gap s)
    (F : ℝ → ℝ) (h1 : Paid s m n (F (gap s))) (h2 : Paid (s+1) m n (F (gap (s+1))))
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hgap : 4.6 ≤ g) :
    (∫ t, F (move (z+g) t-move z t) ∂uniform) ≤ m*rightPart h z+n*leftPart h (z+g) := by
  have hm := h1
  obtain ⟨l,p,q,_,_,h3,h4,_⟩ := hm
  exact all_knots hs hS hg (le_trans (by positivity) h3) (le_trans (by positivity) h4)
    F h1.payable h2.payable hc hD hh z hgap

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracIntFactor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 7000
variable {s N i : ℕ}

theorem bounded_num (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) :
    numerator s N i^2 ≤ fullDen s N := by
  have hp := (cutoff_cap hs hS hi).2
  rw [cutoff_cast (by omega) hi,div_le_iff₀
    (by exact_mod_cast denom_nonzero (show 1 < s by omega) (show 0 < N by omega) :
      (0:ℝ)<divisor s N)] at hp
  have h1 : numerator s N i ≤ 10*divisor s N := by exact_mod_cast hp
  rw [fullDen]
  have h2 := Nat.pow_le_pow_left h1 2
  rw [mul_pow] at h2
  exact h2.trans (Nat.mul_le_mul_right _ (by decide))

theorem exact_factor (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) :
    intFactor s N i = factorG s N i := by
  have hp := denom_nonzero (show 1 < s by omega) (show 0 < N by omega)
  have hd : 0 < fullDen s N := Nat.mul_pos (by decide) (pow_pos hp _)
  have h := Numbers.division (unit*(fullDen s N-numerator s N i^2)) _ hd
  have he : (↑(unit*(fullDen s N-numerator s N i^2)):ℝ)/(fullDen s N:ℝ) =
      unit*rebate (cutoff s N i) := by
    rw [Nat.cast_mul,Nat.cast_sub (bounded_num hs hS hi),rebate,cutoff_cast (by omega) hi]
    have ht : (0:ℝ) < divisor s N := by exact_mod_cast hp
    unfold fullDen
    push_cast
    field_simp
    ring
  rw [he] at h
  symm
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)).mpr h

def intGrid (s j : ℕ) :=
  pref s * value false s 256 j 4200 (intFactor s 4200) / denominator 4200

theorem value_eq {f h : ℕ → ℕ} {d j : ℕ} {whole : Bool} (hs : ∀ i < N, f i = h i) :
    value whole s d j N f = value whole s d j N h := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hs _ (Finset.mem_range.mp hi)]

theorem exact_grid (hs : 88 ≤ s) (hS : s ≤ 200) (j : ℕ) :
    intGrid s j = gridInt s j := by
  have he : value false s 256 j 4200 (intFactor s 4200) =
      value false s 256 j 4200 (factorG s 4200) :=
    value_eq (fun _ hi => exact_factor hs hS hi)
  rw [intGrid,gridInt,he]

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracMassRise -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 7000
variable {s N i j k : ℕ}

theorem cell_rises (A B D f : ℕ) (h : j ≤ k) : cell A B D j f ≤ cell A B D k f := by
  have hj := Nat.mul_le_mul h h
  by_cases hd : A*(j*j)+D*D*B=0
  · rw [cell,hd,Nat.div_zero];exact Nat.zero_le _
  have h1 : 0 < A*(j*j)+D*D*B := Nat.pos_of_ne_zero hd
  have h2 := h1.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left A hj) _)
  have h3 : unit*f*(j*j)*(A*(k*k)+D*D*B) ≤ unit*f*(k*k)*(A*(j*j)+D*D*B) := by
    rw [mul_add (unit*f*(j*j)),mul_add (unit*f*(k*k))]
    exact Nat.add_le_add (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))
  rw [cell,cell,Nat.le_div_iff_mul_le h2]
  apply Nat.le_of_mul_le_mul_right _ h1
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans h3

theorem value_rises (s N d : ℕ) (u : Bool) (f : ℕ → ℕ) (h : j ≤ k) :
    value u s d j N f ≤ value u s d k N f := by
  apply Finset.sum_le_sum
  intro i _
  exact cell_rises _ _ _ _ h

theorem intGrid_rises (s : ℕ) : Monotone (intGrid s) := by
  intro j k h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (value_rises _ _ _ _ _ h))

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracCapRule -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route
variable {s i : ℕ}

def clipped (Y : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i=0 then Y (i+1) else
    min (Y (i+1)) (clipped Y i*(i+1)^2/i^2)

theorem clip_under (Y : ℕ → ℕ) (i : ℕ) : clipped Y i ≤ Y i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [clipped]
    split
    · exact le_rfl
    exact min_le_left _ _

theorem clip_falling (Y : ℕ → ℕ) (i : ℕ) : clipped Y (i+1)*i^2 ≤ clipped Y i*(i+1)^2 := by
  by_cases h : i = 0
  · simp [h,clipped]
  conv => lhs;lhs;rw [clipped,if_neg h]
  exact (Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero h) _)).mp (min_le_right _ _)

theorem clip_rising {Y : ℕ → ℕ} (hm : Monotone Y) (i : ℕ) :
    clipped Y i ≤ clipped Y (i+1) := by
  have hh := (clip_under Y i).trans (hm (Nat.le_succ i))
  conv => rhs;rw [clipped]
  split
  · exact hh
  next h =>
    refine le_min hh ((Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero h) _)).mpr ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem clipped_good {Y : ℕ → ℕ} (hm : Monotone Y) :
    Grid (fun i => (clipped Y i:ℝ)) := by
  refine ⟨fun _ => Nat.cast_nonneg _,fun i _ => Nat.cast_le.mpr (clip_rising hm i),?_⟩
  intro i _
  unfold axis
  exact_mod_cast clip_falling Y i

def prepared (s i : ℕ) := clipped (intGrid s) i

theorem guaranteed (hs : 88 ≤ s) (hS : s ≤ 200) (i : ℕ) : prepared s i ≤ gridInt s i := by
  rw [← exact_grid hs hS];exact clip_under _ _

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracPrepared -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 4200
open Route
variable {s i : ℕ} {p q : ℕ}

def tableList (s : ℕ) := List.ofFn fun i : Fin 256 => prepared s (i.val+1)

theorem index_eq {l : List ℕ} (hi : i < l.length) : entry l i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [entry,List.getElem_cons_succ]
      exact ih _

theorem from_prepared (s : ℕ) (hi : i ≤ 256) :
    entry (0::tableList s) i = prepared s i := by
  cases i with
  | zero => rfl
  | succ i =>
    have hv : i < (tableList s).length := by rw [tableList,List.length_ofFn];exact hi
    rw [entry,index_eq hv]
    exact List.getElem_ofFn (f := fun j : Fin 256 => prepared s (j.val+1)) hv

theorem accurate_all (hs : 88 ≤ s) (hS : s ≤ 200) : Accurate s (tableList s) := by
  intro i hi
  rw [ordinateRow,from_prepared _ hi]
  exact Nat.cast_le.mpr (guaranteed hs hS i)

theorem prepared_good (s : ℕ) : Grid (ordinateRow (tableList s)) := by
  have h := clipped_good (intGrid_rises s)
  refine ⟨fun _ => Nat.cast_nonneg _,?_,?_⟩
  · intro i hi
    rw [ordinateRow,ordinateRow,from_prepared _ hi.le,from_prepared _ hi]
    exact h.up _ hi
  intro i hi
  rw [ordinateRow,ordinateRow,from_prepared _ hi,from_prepared _ hi.le]
  exact h.down _ hi

theorem bill_formula (s : ℕ) (hp : q ≤ p) :
    (payment (tableList s) p q : ℤ) = Price (ordinateRow (tableList s)) (band p q) p q := by
  rw [payment]
  split
  next hz =>
    subst q
    by_cases he : 0=p
    · subst p
      simp [Price,fee]
    have ht : band p 0 = 0 := by simp [band,he,address]
    have hy : ordinateRow (tableList s) 0 = 0 := by rw [ordinateRow,entry];norm_num
    rw [Price,ht,fee_lower,hy,axis,min_eq_right (show ((0:ℕ):ℝ) ≤ p by exact_mod_cast hp)]
    norm_num
  split
  next he =>
    rw [band,if_pos he]
    exact same_end _ _ _ he rfl
  next he =>
    rw [band,if_neg he]
    have hu := (prepared_good s).up _ (exact_band (lt_of_le_of_ne hp he)).1
    unfold ordinateRow at hu
    exact exact_charge _ _ _ _ _ hp (Nat.cast_le.mp hu)
      (exact_band (lt_of_le_of_ne hp he)).2.1 rfl rfl

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracAnyPrice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route Sites
variable {s : ℕ} {p q : ℕ}

theorem formula_bound (hs : 88 ≤ s) (hS : s ≤ 200) (hp : q ≤ p) (hq : 0 < q)
    (h1 : (p:ℝ)/10^11 ≤ a) (h2 : (q:ℝ)/10^11 ≤ b) :
    ∃ w k, (payment (tableList s) p q:ℝ)/10^11 ≤ blend s (band p q) w k ∧
      VertexMix a b (band p q) w k := by
  have hm : 0 < (p:ℝ) := by exact_mod_cast hq.trans_le hp
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht : (payment (tableList s) p q:ℝ)=(Price (ordinateRow (tableList s)) (band p q) p q:ℝ) := by
    rw [← bill_formula _ hp];norm_cast
  rw [ht]
  exact ⟨_,_,Table.pay_bound (accurate_all hs hS) hm (by exact_mod_cast hp) (band_fits hp),
    same_units _ hm hn (band_fits hp) h1 h2⟩

def due (s p q : ℕ) := (Route.charge (tableList s) p q:ℝ)/10^11

theorem due_payable (hs : 88 ≤ s) (hS : s ≤ 200)
    (h1 : (p:ℝ)/10^11 ≤ m) (h2 : (q:ℝ)/10^11 ≤ n) :
    Payable s m n (due s p q) := by
  rw [due,Route.charge]
  rcases le_total q p with h|h
  · rw [max_eq_left h,min_eq_right h]
    rcases Nat.eq_zero_or_pos q with hq|hq
    · left;rw [payment,if_pos hq,Nat.cast_zero,zero_div]
    obtain ⟨w,k,hu,hv⟩ := formula_bound hs hS h hq h1 h2
    exact Or.inr ⟨_,_,_,hu,Or.inl hv⟩
  rw [max_eq_right h,min_eq_left h]
  rcases Nat.eq_zero_or_pos p with hp|hp
  · left;rw [payment,if_pos hp,Nat.cast_zero,zero_div]
  obtain ⟨w,k,hu,hv⟩ := formula_bound hs hS h hp h2 h1
  exact Or.inr ⟨_,_,_,hu,Or.inr hv⟩

theorem due_increases (s : ℕ) {x y : ℕ} (hx : p ≤ x) (hy : q ≤ y) :
    due s p q ≤ due s x y := by
  have mono {p q x y : ℕ} (h1 : q ≤ p) (h2 : y ≤ x) (h3 : p ≤ x) (h4 : q ≤ y) :
      payment (tableList s) p q ≤ payment (tableList s) x y := by
    rw [← Int.ofNat_le,bill_formula _ h1,bill_formula _ h2]
    apply price_mono (prepared_good s) _ _ (by exact_mod_cast h3) (by exact_mod_cast h4)
    · have hh : (q:ℝ) ≤ p := by exact_mod_cast h1
      rw [max_eq_left hh,min_eq_right hh];exact band_fits h1
    have hh : (y:ℝ) ≤ x := by exact_mod_cast h2
    rw [max_eq_left hh,min_eq_right hh];exact band_fits h2
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (mono min_le_max min_le_max (max_le_max hx hy) (min_le_min hx hy))) (by norm_num : (0:ℝ)≤10^11)

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracTwoGaps -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {s i : ℕ} {p q : ℕ}

def topMass (m : ℝ) := ⌊m*10^11⌋₊
def pickGap (s : ℕ) (g : ℝ) := if g=gap s then s else s+1
def capPrice (s : ℕ) (m n g : ℝ) :=
  due (pickGap s g) (topMass m) (topMass n)

theorem mass_ceil (hm : 0 ≤ m) : (topMass m:ℝ)/10^11 ≤ m := by
  rw [topMass,div_le_iff₀ (by norm_num : (0:ℝ)<10^11)]
  exact Nat.floor_le (by positivity)

theorem mass_under (hp : (p:ℝ)/10^11 ≤ m) : p ≤ topMass m :=
  Nat.le_floor ((div_le_iff₀ (by norm_num : (0:ℝ)<10^11)).mp hp)

theorem lookup_at (hi : i=s ∨ i=s+1) : pickGap s (gap i) = i := by
  rcases hi with rfl|hi
  · exact if_pos rfl
  rw [hi,pickGap,if_neg]
  rw [step_up];linarith

theorem cap_at (hi : i=s ∨ i=s+1) (m n : ℝ) :
    capPrice s m n (gap i) = due i (topMass m) (topMass n) := by
  rw [capPrice,lookup_at hi]

theorem cap_over (hi : i=s ∨ i=s+1) (hp : (p:ℝ)/10^11 ≤ m) (hq : (q:ℝ)/10^11 ≤ n) :
    due i p q ≤ capPrice s m n (gap i) := by
  rw [cap_at hi]
  exact due_increases _ (mass_under hp) (mass_under hq)

theorem cap_expected (hs : 88 ≤ s) (hS : s+1 ≤ 200) (hg : knot0 g = gap s)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ) (hgap : 4.6 ≤ g) :
    (∫ t, capPrice s m n (move (z+g) t-move z t) ∂uniform) ≤
      m*rightPart h z+n*leftPart h (z+g) := by
  apply all_knots hs hS hg hm hn _ _ _ hc hD hh z hgap
  · rw [cap_at (Or.inl rfl : s=s ∨ s=s+1)]
    exact due_payable hs (by omega) (mass_ceil hm) (mass_ceil hn)
  rw [cap_at (Or.inr rfl : s+1=s ∨ s+1=s+1)]
  exact due_payable (by omega) hS (mass_ceil hm) (mass_ceil hn)

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracIntervalChoice -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {s i : ℕ} {p q : ℕ}

def lowerGap (g : ℝ) := ⌊g/0.04⌋.toNat

theorem gap_number (hl : 4.6 ≤ g) (hu : g < 8) :
    88 ≤ lowerGap g ∧ lowerGap g + 1 ≤ 200 ∧ knot0 g = gap (lowerGap g) := by
  have h1 : (115:ℤ) ≤ ⌊g/0.04⌋ := Int.le_floor.mpr (by rw [le_div_iff₀ (by norm_num)];push_cast;linarith)
  have h2 : ⌊g/0.04⌋ < (200:ℤ) := Int.floor_lt.mpr (by rw [div_lt_iff₀ (by norm_num)];push_cast;linarith)
  unfold lowerGap
  refine ⟨by omega,by omega,?_⟩
  have h3 : ((⌊g/0.04⌋.toNat:ℕ):ℤ) = ⌊g/0.04⌋ := Int.toNat_of_nonneg (by omega)
  rw [gap,knot0,← Int.cast_natCast, h3];ring

theorem rounded_step (z t : ℝ) (hg : knot0 g=gap s) :
    move (z+g) t-move z t = gap s ∨ move (z+g) t-move z t = gap (s+1) := by
  have hh := (gap_round z (z+g)).2 t
  rw [add_sub_cancel_left,mul_add,mul_one] at hh
  rwa [step_up,← hg]

theorem knots_discrete (hi : move (z+g) t-move z t = gap i) (hg : knot0 g=gap s) :
    i=s ∨ i=s+1 := by
  have he : ∀ k l : ℕ, gap k = gap l → k=l := by
    intro k l hkl
    unfold gap at hkl
    exact Nat.cast_injective (R:=ℝ) (by linarith)
  have hh := rounded_step z t hg
  rw [hi] at hh
  exact hh.imp (he _ _) (he _ _)

def envelope (m n g z t : ℝ) :=
  capPrice (lowerGap g) m n (move (z+g) t-move z t)

theorem round_cap (hl : 4.6 ≤ g) (hu : g < 8) (hi : move (z+g) t-move z t = gap i)
    (hp : (p:ℝ)/10^11 ≤ m) (hq : (q:ℝ)/10^11 ≤ n) :
    due i p q ≤ envelope m n g z t := by
  rw [envelope,hi]
  exact cap_over (knots_discrete hi (gap_number hl hu).2.2) hp hq

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracFacing -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites

structure Facing where
  z : ℝ
  g : ℝ
  m : ℝ
  n : ℝ
  P : ℝ → ℕ
  Q : ℝ → ℕ
  low : 4.6 ≤ g
  high : g < 8
  small : ∀ t ∈ Ico (0:ℝ) 1, (P t:ℝ)/10^11 ≤ m
  other : ∀ t ∈ Ico (0:ℝ) 1, (Q t:ℝ)/10^11 ≤ n

def Facing.dist (E : Facing) (t : ℝ) := move (E.z+E.g) t - move E.z t
def Facing.index (E : Facing) (t : ℝ) := pickGap (lowerGap E.g) (E.dist t)
def Facing.fee (E : Facing) (t : ℝ) :=
  if E.index t < 200 then due (E.index t) (E.P t) (E.Q t) else 0
def Facing.ceiling (E : Facing) := envelope E.m E.n E.g E.z
def Facing.physical (E : Facing) (h : ℝ → ℝ) :=
  E.m*rightPart h E.z+E.n*leftPart h (E.z+E.g)

theorem Facing.correct (E : Facing) (t : ℝ) :
    E.dist t = gap (E.index t) ∧ 88 ≤ E.index t ∧ E.index t ≤ 200 := by
  obtain ⟨h1,h2,h3⟩ := gap_number E.low E.high
  have hx := rounded_step E.z t h3
  change E.dist t = _ ∨ E.dist t = _ at hx
  unfold index
  rcases hx with h|h
  · rw [h,lookup_at (Or.inl rfl)]
    exact ⟨rfl,h1,by omega⟩
  rw [h,lookup_at (Or.inr rfl)]
  exact ⟨rfl,by omega,h2⟩

theorem Facing.below (E : Facing) (ht : t ∈ Ico (0:ℝ) 1) : E.fee t ≤ E.ceiling t := by
  rw [fee]
  split
  · exact round_cap E.low E.high (E.correct t).1 (E.small t ht) (E.other t ht)
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 10^11)

theorem Facing.integral (E : Facing) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) :
    Integrable E.ceiling uniform ∧ (∫ t, E.ceiling t ∂uniform) ≤ E.physical h := by
  have ht : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,one_pos⟩
  have hm := le_trans (by positivity) (E.small 0 ht)
  have hn := le_trans (by positivity) (E.other 0 ht)
  obtain ⟨h1,h2,h3⟩ := gap_number E.low E.high
  exact ⟨(gap_test E.z E.g (capPrice _ E.m E.n)).1,cap_expected h1 h2 h3 hm hn hc hD hh E.z E.low⟩

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracDelta -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {n t u A B : ℕ}

def delta (n t u : ℕ) :=
  if n=0 then 0 else if t ≤ n then 480*(n*u-t^2)/(n*10^8)
    else 480*(u+n-2*t)/10^8

theorem cast_div (A : ℕ) (h : 0 < B) :
    ((A/B:ℕ):ℤ) = ⌊(A:ℝ)/B⌋ := by
  symm
  rw [Int.floor_eq_iff,Int.cast_natCast]
  exact Numbers.division A B h

theorem inside_mass (hn : 0 < n) (ht : t ≤ n) (h0 : 0 ≤ minimumQ n t u) :
    t^2 ≤ n * u := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [minimumQ,if_pos hp,abs_of_nonneg (Nat.cast_nonneg _),if_pos
    (show (t:ℝ) ≤ n by exact_mod_cast ht),sub_nonneg,div_le_iff₀ hp,mul_comm] at h0
  exact_mod_cast h0

theorem outside_mass (hn : 0 < n) (ht : n < t) (h0 : 0 ≤ minimumQ n t u) :
    2*t ≤ u+n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [minimumQ,if_pos hp,abs_of_nonneg (Nat.cast_nonneg _),if_neg
    (not_le.mpr (show (n:ℝ) < t by exact_mod_cast ht))] at h0
  have hh : 2*(t:ℝ) ≤ u+n := by linarith only [h0]
  exact_mod_cast hh

theorem delta_formula (h0 : 0 ≤ minimumQ n t u) :
    (delta n t u:ℤ) = ⌊480/(10:ℝ)^8*minimumQ n t u⌋ := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n;simp [delta,minimumQ]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [delta,if_neg hn.ne',minimumQ,if_pos hp,abs_of_nonneg (Nat.cast_nonneg _)]
  rcases le_or_gt t n with ht|ht
  · rw [if_pos ht,if_pos (show (t:ℝ) ≤ n by exact_mod_cast ht),cast_div _ (by positivity),
      Nat.cast_mul,Nat.cast_sub (inside_mass hn ht h0)]
    push_cast
    congr 1
    field_simp;ring
  rw [if_neg (not_le.mpr ht),if_neg (not_le.mpr (show (n:ℝ) < t by exact_mod_cast ht)),
    cast_div _ (by norm_num),Nat.cast_mul,Nat.cast_sub (outside_mass hn ht h0)]
  push_cast
  congr 1
  ring

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracMomentCounts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites

def zMass (S : Finset ℤ) (N : ℤ → ℕ) := ∑ i ∈ S, N i
def zLinear (S : Finset ℤ) (N : ℤ → ℕ) := ∑ i ∈ S, i*(N i:ℤ)
def zSquare (S : Finset ℤ) (N : ℤ → ℕ) := ∑ i ∈ S, i.natAbs^2*N i
def computeMass (S : Finset ℤ) (N : ℤ → ℕ) :=
  zMass S N + delta (zMass S N) (zLinear S N).natAbs (zSquare S N)
def weights (N : ℤ → ℕ) (j : ℤ) : ℝ := N j

variable {S U : Finset ℤ} {N : ℤ → ℕ}

theorem zMass_cast (S : Finset ℤ) (N : ℤ → ℕ) :
    (zMass S N:ℝ) = count S (weights N) := by
  rw [zMass,Nat.cast_sum];rfl

theorem zLinear_cast (S : Finset ℤ) (N : ℤ → ℕ) :
    ((zLinear S N).natAbs:ℝ) = |firstMoment S (weights N)| := by
  simp only [zLinear,Nat.cast_natAbs,Int.cast_abs,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    firstMoment,weights]

theorem zSquare_cast (S : Finset ℤ) (N : ℤ → ℕ) :
    (zSquare S N:ℝ) = secondMoment S (weights N) := by
  simp only [zSquare,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,
    sq_abs,secondMoment,weights]

theorem exact_added (S : Finset ℤ) (N : ℤ → ℕ) :
    minimumQ (zMass S N) (zLinear S N).natAbs (zSquare S N) = added S (weights N) := by
  rw [zMass_cast,zLinear_cast,zSquare_cast,added,minimumQ,minimumQ,abs_abs]

theorem weight_pos_raw (N : ℤ → ℕ) (i : ℤ) : 0 ≤ weights N i := Nat.cast_nonneg _

theorem quad_nonnegative (S : Finset ℤ) (N : ℤ → ℕ) :
    0 ≤ minimumQ (zMass S N) (zLinear S N).natAbs (zSquare S N) := by
  obtain ⟨v,_,hv⟩ := (optimum_shift S (N:=weights N) fun i _ => weight_pos_raw N i).2
  rw [exact_added,hv]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (weight_pos_raw N i)

theorem exact_mass (S : Finset ℤ) (N : ℤ → ℕ) :
    (computeMass S N:ℝ)/10^11 = multiplier S (weights N) := by
  have h0 := delta_formula (quad_nonnegative S N)
  rw [exact_added] at h0
  rw [Sites.multiplier,← h0,Int.cast_natCast,computeMass,Nat.cast_add,zMass_cast]

theorem computed_mono (h : S ⊆ U) (N : ℤ → ℕ) : computeMass S N ≤ computeMass U N := by
  have he := multiplier_mono h (N:=weights N) (fun i _ => weight_pos_raw N i)
  rw [← exact_mass,← exact_mass,div_le_div_iff_of_pos_right (by positivity)] at he
  exact Nat.cast_le.mp he

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracRelabel -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites

def shifted (S : Finset ℤ) (k : ℤ) := S.image (fun i => i-k)
def origin (N : ℤ → ℕ) (k i : ℤ) := N (k+i)
def sumWeight (S : Finset ℤ) (N : ℤ → ℕ) (a : ℝ) :=
  ∑ j ∈ S, (N j:ℝ)/10^11*(1+0.003*(site j-a)^2)
def integerWeight (S : Finset ℤ) (N : ℤ → ℕ) (a t : ℝ) :=
  computeMass (shifted S (index a t)) (origin N (index a t))

theorem same_sum (S : Finset ℤ) (N : ℤ → ℕ) (k : ℤ) (a : ℝ) :
    (∑ j ∈ shifted S k, weights (origin N k) j/10^11*
      (1+0.003*(site (k+j)-a)^2)) = sumWeight S N a := by
  rw [shifted,Finset.sum_image (by intro i _ j _ he;grind)]
  apply Finset.sum_congr rfl
  intro j _
  rw [weights,origin,show k+(j-k)=j by omega]

theorem integer_le_physical (S : Finset ℤ) (N : ℤ → ℕ) (a : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    (integerWeight S N a t:ℝ)/10^11 ≤ sumWeight S N a := by
  rw [integerWeight,exact_mass,← same_sum S N (index a t)]
  exact Sites.physical (fun i _ => weight_pos_raw _ i) a ht

def pointMass (i : ℤ) := if i ∈ Numbers.window then massInt i.natAbs else 0

def bySites (U V : Finset ℤ) (z g : ℝ) (hl : 4.6 ≤ g) (hu : g < 8) : Facing where
  z := z
  g := g
  m := sumWeight U pointMass z
  n := sumWeight V pointMass (z+g)
  P := integerWeight U pointMass z
  Q := integerWeight V pointMass (z+g)
  low := hl
  high := hu
  small := fun _ ht => integer_le_physical _ _ _ ht
  other := fun _ ht => integer_le_physical _ _ _ ht

end Wits.Gaussian.Local.Table
end
end
