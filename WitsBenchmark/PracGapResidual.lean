/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRaySeat
public import WitsBenchmark.PracMultiplier

public import WitsBenchmark.PracRationalFactor_M
public import WitsBenchmark.PracRelabel


public import WitsBenchmark.PracRoundedIndex





/- Source module: PracEdgeGuard -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {i j : ℤ}

theorem within_steps (hi : |site i-a| < 0.04) (j : ℤ) :
    |site j-a| < 0.04*((↑|j-i|:ℝ)+1) := by
  have hh := abs_sub_le (site j) (site i) a
  have he : |site j-site i| = 0.04*(↑|j-i|:ℝ) := by
    rw [site,site,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04),
      Int.cast_abs,Int.cast_sub]
  linarith only [hh,he,hi]

theorem near89 (hi : |site i-a| < 0.04) (hj : |j-i| ≤ 89) : |site j-a| < 3.60 := by
  have hv : (↑|j-i|:ℝ) ≤ 89 := by exact_mod_cast hj
  linarith only [within_steps hi j,hv]

theorem near99 (hi : |site i-a| < 0.04) (hj : |j-i| ≤ 99) : |site j-a| < 4 := by
  have hv : (↑|j-i|:ℝ) ≤ 99 := by exact_mod_cast hj
  linarith only [within_steps hi j,hv]

def Facing (h : ℝ → ℝ) (a x w : ℝ) : Prop :=
  (a ≤ x ∧ w = rightPart h a) ∨ (x ≤ a ∧ w = leftPart h a)

def extra (s : ℝ) := min 0.10 (0.04*(5.2-s)^2)

theorem guard_payment (hG : R h a < 0.16) (hf : Facing h a x w) (hw : w < 0.0145)
    (hs : |x-a| ≤ s) (hs' : s ≤ 4) :
    0.35 + extra s ≤ restraint h a x := by
  rw [restraint,if_pos]
  · have hu := pow_le_pow_left₀ (show 0 ≤ 5.2-s by linarith only [hs'])
      (sub_le_sub_left hs 5.2) 2
    unfold extra
    exact le_min (by linarith only [min_le_left (0.10:ℝ) (0.04*(5.2-s)^2)])
      (add_le_add le_rfl ((min_le_right _ _).trans (by linarith only [hu])))
  refine ⟨hG,hs.trans hs',?_⟩
  rcases hf with ⟨ha,rfl⟩|⟨ha,rfl⟩
  · exact .inl ⟨ha,hw⟩
  exact .inr ⟨ha,hw⟩

theorem mixed_full (hG : R h a < 0.16) (hf : Facing h a (site j) w)
    (hi : |site i-a| < 0.04) (hj : |j-i| ≤ 89) (hw : w < 0.0145) (z : ℝ) :
    spare h a z (site j) = 0.45 := by
  have hh := guard_payment hG hf hw (near89 hi hj).le (by norm_num)
  norm_num [extra] at hh
  apply le_antisymm (spare_bounds _ _ _ _).2
  rw [spare]
  split
  · exact le_rfl
  apply le_max_of_le_left
  linarith

theorem long_payment (hG : R h a < 0.16) (hf : Facing h a (site j) w)
    (hi : |site i-a| < 0.04) (hj : |j-i| ≤ 99) (hw : w < 0.0145) :
    0.35 + extra (0.04*((↑|j-i|:ℝ)+1)) ≤ restraint h a (site j) := by
  have hv : (↑|j-i|:ℝ) ≤ 99 := by exact_mod_cast hj
  exact guard_payment hG hf hw (within_steps hi j).le (by linarith only [hv])

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracMixedSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem common_extra (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c) (hw : c ≤ w)
    (h1 : d ≤ z) (h2 : w < 0.0145 → d+e ≤ z) :
    d+x*c+min e (x*max (0.0145-c) 0) ≤ z+y*w := by
  have hu := mul_le_mul_of_nonneg_left hw hx
  have hv := mul_le_mul_of_nonneg_right hxy (hc.trans hw)
  rcases lt_or_ge w 0.0145 with hh|hh
  · linarith only [hu,hv,h2 hh,min_le_left e (x*max (0.0145-c) 0)]
  have hk : max (0.0145-c) 0 ≤ w-c := max_le (by linarith) (by linarith)
  linarith only [hv,h1,mul_le_mul_of_nonneg_left hk hx,min_le_right e (x*max (0.0145-c) 0)]

def budget (S : Finset ℤ) (q f : ℤ → ℝ) := ∑ j ∈ S, q j * f j

theorem budget_le {S : Finset ℤ} {q u v : ℤ → ℝ} (hq : ∀ j ∈ S, 0 ≤ q j)
    (hu : ∀ j ∈ S, u j ≤ v j) : budget S q u ≤ budget S q v :=
  Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hu j hj) (hq j hj)

def mixed0 (D : ℤ → ℝ) (j : ℤ) := min (D j) 0.35
def mixed1 (D : ℤ → ℝ) (i j : ℤ) :=
  if |j-i| ≤ 89 then min (D j) 0.45 else mixed0 D j

variable {S : Finset ℤ} {q F D : ℤ → ℝ} {i : ℤ}
theorem mixed_sum (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, Facing h a (site j) w) (hq : ∀ j ∈ S, 0 ≤ q j)
    (hh : ∀ j ∈ S, F j = D j ∨ F j = spare h a z (site j))
    (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c) (hw : c ≤ w) :
    budget S q (mixed0 D)+x*c+
      min (budget S q (mixed1 D i)-budget S q (mixed0 D)) (x*max (0.0145-c) 0) ≤
      budget S q F+y*w := by
  have h0 (j : ℤ) (hj : j ∈ S) : mixed0 D j ≤ F j := by
    rcases hh j hj with he|he
    · rw [he];exact min_le_left _ _
    rw [he];exact (min_le_right _ _).trans (spare_bounds _ _ _ _).1
  apply common_extra hx hxy hc hw (budget_le hq h0)
  intro hW
  rw [add_sub_cancel]
  refine budget_le hq fun j hj => ?_
  rw [mixed1]
  split
  next hu =>
    rcases hh j hj with he|he
    · rw [he];exact min_le_left _ _
    rw [he,mixed_full hG (hf j hj) hi hu hW]
    exact min_le_right _ _
  exact h0 j hj

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracRoundingCost -/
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

theorem carry_baseline (u v : ℝ) :
    (↑(⌊v⌋-⌊u⌋-1):ℝ) ≤ v-u := by
  push_cast
  linarith only [Int.floor_le v,Int.lt_floor_add_one u]

theorem rebalance (p e f : ℤ) (u v : ℝ) :
    (↑(p+e-⌊u⌋-1+⌊v⌋+f):ℝ) ≤ (p:ℝ)+e+(v-u)+f := by
  push_cast
  linarith only [Int.floor_le v,Int.lt_floor_add_one u]

theorem restore (x y c : ℤ) : x+min (y-x) c = min y (x+c) := by omega

theorem append_min (xs : Finset ℕ) (f : ℕ → ℤ) (a : ℤ) (k : ℕ) :
    min (xs.fold min a f) (f k) = (insert k xs).fold min a f := by
  by_cases hk : k ∈ xs
  · rw [Finset.insert_eq_of_mem hk]
    apply min_eq_left
    induction xs using Finset.induction_on with
    | empty => simp at hk
    | @insert x s hx ih =>
      rw [Finset.fold_insert hx]
      rcases Finset.mem_insert.mp hk with he|he
      · rw [he];exact min_le_left _ _
      exact (min_le_right _ _).trans (ih he)
  rw [Finset.fold_insert hk,min_comm]

def unitG (d : ℕ) := (3842500*d^2*625-400*d^2*d^2)/(625*625)
def pay (x c : ℕ) := x*c/10^8

theorem unit_g {d : ℕ} (hd : d ≤ 200) :
    (unitG d:ℝ)/10^8 ≤ 0.038425*(0.04*d)^2-0.000004*(0.04*d)^4 ∧
    0.038425*(0.04*d)^2-0.000004*(0.04*d)^4 < ((unitG d:ℝ)+1)/10^8 := by
  have hn : 400*d^2*d^2 ≤ 3842500*d^2*625 := by
    have hh := Nat.mul_le_mul_left (400*d^2) (Nat.pow_le_pow_left hd 2)
    exact hh.trans (by linarith [Nat.zero_le (d^2)])
  have hv := Numbers.division (3842500*d^2*625-400*d^2*d^2) (625*625) (by decide)
  let u := unitG d
  change (u:ℝ) ≤ _ ∧ _ < (u:ℝ)+1 at hv
  rw [Nat.cast_sub hn] at hv
  push_cast at hv
  exact ⟨by unfold u at hv;linarith only [hv.1],by unfold u at hv;linarith only [hv.2]⟩

theorem pay_bound (x c : ℕ) :
    (pay x c:ℝ)/10^11 ≤ (x:ℝ)/10^11*(c/10^8) := by
  have hh := (Numbers.division (x*c) (10^8) (by decide)).1
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 10^11)).trans (le_of_eq (by ring))

theorem vertex_pay (x : ℕ) {d : ℕ} (hd : d ≤ 200) :
    (pay x (unitG d):ℝ)/10^11 ≤
      (x:ℝ)/10^11*(0.038425*(0.04*d)^2-0.000004*(0.04*d)^4) :=
  (pay_bound _ _).trans (mul_le_mul_of_nonneg_left (unit_g hd).1 (by positivity))

end Wits.Gaussian.Local.Route
end
end

/- Source module: PracMixInteger -/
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
variable {c x d e : ℕ}

def feeMass (k : ℕ) : ℝ := (k:ℝ)/10^11
def feeCost (k : ℕ) : ℝ := (k:ℝ)/10^8

theorem add_mass (d e : ℕ) : feeMass (d+e) = feeMass d + feeMass e := by
  rw [feeMass,feeMass,feeMass,Nat.cast_add,add_div]

theorem min_mass (d e : ℕ) : feeMass (min d e) = min (feeMass d) (feeMass e) := by
  rw [feeMass,feeMass,feeMass,Nat.cast_min,min_div_div_right (by norm_num : (0:ℝ)≤10^11)]

theorem residual (c : ℕ) : feeCost (1450000-c) = max (0.0145-feeCost c) 0 := by
  rcases le_total c 1450000 with h|h
  · have hh : (c:ℝ) ≤ 1450000 := by exact_mod_cast h
    rw [feeCost,feeCost,Nat.cast_sub h,max_eq_left (by linarith)]
    push_cast;ring
  have hh : (1450000:ℝ) ≤ c := by exact_mod_cast h
  rw [Nat.sub_eq_zero_of_le h,feeCost,feeCost,max_eq_right (by linarith)]
  norm_num

theorem integer_extra (hd : d ≤ e) (hx : feeMass x ≤ y) (hw : feeCost c ≤ w)
    (h1 : feeMass d ≤ z) (h2 : w < 0.0145 → feeMass e ≤ z) :
    feeMass (d+Route.mixed (e-d) c x) ≤ z+y*w := by
  have hh := common_extra (by unfold feeMass;positivity) hx (by unfold feeCost;positivity)
    hw h1 (e:=feeMass (e-d)) (fun ht => by rw [← add_mass,Nat.add_sub_of_le hd]; exact h2 ht)
  rw [Route.mixed,add_mass,add_mass,min_mass,← add_assoc]
  apply le_trans _ hh
  apply add_le_add (add_le_add le_rfl (Route.pay_bound _ _))
  rw [← residual]
  exact min_le_min le_rfl (Route.pay_bound _ _)

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracRedSites -/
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
variable {S : Finset ℤ} {i k j : ℤ} {r : ℕ}

def red (k : ℤ) (r : ℕ) (j : ℤ) := profileD (r/100) |site j-site k|
def dUnit (k : ℤ) (r : ℕ) (j : ℤ) := profileInt r (j-k).natAbs
def cash (j : ℤ) := feeMass (pointMass j)
def lowNat (k : ℤ) (r : ℕ) (j : ℤ) :=
  Route.pay (pointMass j) (min (dUnit k r j) 35000000)
def highNat (i k : ℤ) (r : ℕ) (j : ℤ) :=
  if |j-i| ≤ 89 then Route.pay (pointMass j) (min (dUnit k r j) 45000000)
  else lowNat k r j

theorem cash_pos (j : ℤ) : 0 ≤ cash j := by unfold cash feeMass;positivity

theorem nat_charges (i k : ℤ) (r : ℕ) (j : ℤ) :
    lowNat k r j ≤ highNat i k r j := by
  rw [highNat];split
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_min le_rfl (by decide)))
  exact le_rfl

theorem cost_min (a b : ℕ) : feeCost (min a b) = min (feeCost a) (feeCost b) := by
  rw [feeCost,feeCost,feeCost,Nat.cast_min,min_div_div_right (by norm_num : (0:ℝ)≤10^8)]

theorem low_red (hr : r ≤ 35) (k j : ℤ) :
    feeMass (lowNat k r j) ≤ cash j * mixed0 (red k r) j := by
  refine le_trans (Route.pay_bound _ _) (mul_le_mul_of_nonneg_left ?_ (cash_pos j))
  change feeCost (min (dUnit k r j) 35000000) ≤ min (red k r j) 0.35
  rw [cost_min]
  exact min_le_min (exact_site hr k j) (by norm_num [feeCost])

theorem high_red (hr : r ≤ 35) (i k j : ℤ) :
    feeMass (highNat i k r j) ≤ cash j * mixed1 (red k r) i j := by
  rw [highNat,mixed1]
  split
  · refine le_trans (Route.pay_bound _ _) (mul_le_mul_of_nonneg_left ?_ (cash_pos j))
    change feeCost (min (dUnit k r j) 45000000) ≤ min (red k r j) 0.45
    rw [cost_min]
    exact min_le_min (exact_site hr k j) (by norm_num [feeCost])
  exact low_red hr _ _

theorem cash_sum (S : Finset ℤ) (A : ℤ → ℕ) :
    feeMass (∑ j ∈ S, A j) = ∑ j ∈ S, feeMass (A j) := by
  simp only [feeMass,Nat.cast_sum,Finset.sum_div]

theorem red_low_sum (hr : r ≤ 35) (k : ℤ) (S : Finset ℤ) :
    feeMass (∑ j ∈ S, lowNat k r j) ≤ budget S cash (mixed0 (red k r)) := by
  rw [cash_sum];exact Finset.sum_le_sum fun _ _ => low_red hr _ _

theorem red_high_sum (hr : r ≤ 35) (i k : ℤ) (S : Finset ℤ) :
    feeMass (∑ j ∈ S, highNat i k r j) ≤ budget S cash (mixed1 (red k r) i) := by
  rw [cash_sum];exact Finset.sum_le_sum fun _ _ => high_red hr _ _ _

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracCounts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def Counts (P : ℝ → Prop) (i l r : ℤ) : Prop :=
  38 ≤ l ∧ l ≤ 88 ∧ 38 ≤ r ∧ r ≤ 88 ∧ ∀ j, P (site j) ↔ i-l ≤ j ∧ j ≤ i+r

theorem Block.counts {P : ℝ → Prop} {i : ℤ} (hp : Block a P) (hi : |site i-a| < 0.04) :
    ∃ l r, Counts P i l r ∧ 39 ≤ l ∧ l ≤ 87 ∧ 39 ≤ r ∧ r ≤ 87 := by
  classical
  let S := (Finset.Icc (i-87) (i+87)).filter (fun j => P (site j))
  have hs (j : ℤ) : j ∈ S ↔ P (site j) := by
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨And.right,fun h => ⟨hp.outside hi h,h⟩⟩
  have hl := (hs (i-39)).mpr (hp.inside hi (by omega) (by omega))
  have hr := (hs (i+39)).mpr (hp.inside hi (by omega) (by omega))
  have hn : S.Nonempty := ⟨_,hl⟩
  let m := S.min' hn
  let n := S.max' hn
  have hm : P (site m) := (hs m).mp (Finset.min'_mem S hn)
  have hn' : P (site n) := (hs n).mp (Finset.max'_mem S hn)
  have h0 : m ≤ i-39 := Finset.min'_le _ _ hl
  have h1 : i+39 ≤ n := Finset.le_max' _ _ hr
  have h2 := hp.outside hi hm
  have h3 := hp.outside hi hn'
  refine ⟨i-m,n-i,⟨by omega,by omega,by omega,by omega,?_⟩,by omega,by omega,by omega,by omega⟩
  intro j
  rw [show i-(i-m) = m by omega,show i+(n-i) = n by omega]
  exact ⟨fun h => ⟨Finset.min'_le _ _ ((hs j).mpr h),Finset.le_max' _ _ ((hs j).mpr h)⟩,
    fun h => hp.middle hm hn' h.1 h.2⟩

theorem actual_counts (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) {L U : Option ℝ}
    (st : Street h a L U) (hG : R h a < 0.16) (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ l r, Counts (territory h a L U) (index a t) l r := by
  obtain ⟨l,r,hu,_⟩ := (g_block hc hm hb hg ha st hG).counts (index_dist a ht)
  exact ⟨l,r,hu⟩

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracCountsFixed_T -/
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

variable {S : Finset ℤ} {P : ℝ → Prop} {k L U : ℤ}

def Assigned (S : Finset ℤ) (P : ℝ → Prop) := ∀ j : ℤ, j ∈ S ↔ P (site j)

theorem exists_assignment (hb : Block a P) : ∃ S, Assigned S P := by
  obtain ⟨l,r,hc,_⟩ := hb.counts (index_dist a (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,one_pos⟩))
  refine ⟨Finset.Icc (index a 0-l) (index a 0+r),fun j => ?_⟩
  rw [Finset.mem_Icc,hc.2.2.2.2 j]

theorem exactly_counted (ha : Assigned S P) (hc : Counts P k L U) :
    shifted S k = Finset.Icc (-L) U := by
  ext j
  rw [shifted,Finset.mem_image,Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi,he⟩
    have := (hc.2.2.2.2 i).mp ((ha i).mp hi)
    omega
  · intro hj
    exact ⟨k+j,(ha _).mpr ((hc.2.2.2.2 _).mpr (by omega)),by omega⟩

def stateWeight (k L U : ℤ) := computeMass (Finset.Icc (-L) U) (origin pointMass k)

theorem weight_by_state (ha : Assigned S P) (hc : Counts P (index a t) L U) :
    integerWeight S pointMass a t = stateWeight (index a t) L U := by
  rw [integerWeight,exactly_counted ha hc,stateWeight]

theorem state_mono {l r : ℤ} (hl : l ≤ L) (hr : r ≤ U) (k : ℤ) :
    stateWeight k l r ≤ stateWeight k L U :=
  computed_mono (Finset.Icc_subset_Icc (neg_le_neg hl) hr) _

theorem state_payment (ha : Assigned S P) (hc : Counts P (index a t) L U)
    (ht : t ∈ Ico (0:ℝ) 1) :
    (stateWeight (index a t) L U:ℝ)/10^11 ≤ sumWeight S pointMass a := by
  rw [← weight_by_state ha hc]
  exact integer_le_physical _ _ _ ht

end Wits.Gaussian.Local.Table
end
end

/- Source module: PracEdgeIndex -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {i j d' : ℤ}

theorem gap_error (a z t : ℝ) :
    |site (index z t-index a t)-(z-a)| < 0.04 := by
  rw [site,Int.cast_sub,index,index,abs_lt]
  have h1 := Int.floor_le (z/0.04+t)
  have h2 := Int.lt_floor_add_one (z/0.04+t)
  have h3 := Int.floor_le (a/0.04+t)
  have h4 := Int.lt_floor_add_one (a/0.04+t)
  simp only [show z / 0.04 = 25*z by ring, show a / 0.04 = 25*a by ring] at *
  constructor <;> linarith

theorem adjacent_floor {m : ℤ} (hm : site m ≤ z-a) (a' : ℝ) :
    m ≤ index z a'-index a a' := by
  have hu := (abs_lt.mp (gap_error a z a')).1
  by_contra! he
  have hq : ((index z a'-index a a':ℤ):ℝ)+1 ≤ m := by
    exact_mod_cast (show index z a'-index a a'+1 ≤ m by omega)
  unfold site at *
  linarith

theorem true_edge (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (haz : a < z) (t : ℝ) :
    88 ≤ index z t - index a t ∧
    (R h a < 0.16 → R h z < 0.16 → 115 ≤ index z t - index a t) := by
  obtain ⟨h1,_,h2⟩ := separation hc hm hb hg ha hz haz.ne'
  rw [abs_of_pos (sub_pos.mpr haz)] at h1 h2
  constructor
  · apply adjacent_floor;unfold site;norm_num;linarith
  intro hG hZ
  apply adjacent_floor
  unfold site;norm_num;linarith only [h2 hG hZ]

theorem close_edge (hij : j-i < 200) (he : |site (j-i)-(z-a)| < 0.04) :
    z-a < 8 := by
  have ha : ((j-i:ℤ):ℝ) ≤ 199 := by exact_mod_cast (show j-i ≤ 199 by omega)
  unfold site at he
  linarith only [(abs_lt.mp he).1,ha]

theorem long_edge (hij : 200 ≤ j-i) (he : |site (j-i)-(z-a)| < 0.04) :
    7.96 < z-a := by
  have ha : (200:ℝ) ≤ ((j-i:ℤ):ℝ) := by exact_mod_cast hij
  unfold site at he
  linarith only [(abs_lt.mp he).2,ha]

theorem face_right {L : Option ℝ} {l m : ℤ}
    (hc : Counts (territory h a L (some z)) i l m) (hi : |site i-a| < 0.04)
    (hd : i < d') : takes h a z (site d') ↔ d' ≤ i+m := by
  have ha : a < site d' := by
    have hi' : (i:ℝ)+1 ≤ d' := by exact_mod_cast (show i+1 ≤ d' by omega)
    unfold site at *
    linarith only [(abs_lt.mp hi).1,hi']
  have he := hc.2.2.2.2 d'
  rw [territory,face,if_neg (not_lt_of_ge ha.le),owns] at he
  exact he.trans (and_iff_right (by have := hc.1;omega))

theorem face_left {U : Option ℝ} {r n : ℤ}
    (hc : Counts (territory h z (some a) U) j n r) (hj : |site j-z| < 0.04)
    (hd : d' < j) : takes h z a (site d') ↔ j-n ≤ d' := by
  have ha : site d' < z := by
    have hi' : (d':ℝ)+1 ≤ j := by exact_mod_cast (show d'+1 ≤ j by omega)
    unfold site at *
    linarith only [(abs_lt.mp hj).2,hi']
  have he := hc.2.2.2.2 d'
  rw [territory,face,if_pos ha,owns] at he
  exact he.trans (and_iff_left (by have := hc.2.2.1;omega))

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracJoinedEdge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

structure GEdge (h : ℝ → ℝ) (a z : ℝ) (i j l r : ℤ) : Prop where
  step : 4.6 < z-a
  lo : R h a < 0.16
  hi : R h z < 0.16
  left : 0 ≤ balance h a ∧ balance h a ≤ 0.16
  right : 0 ≤ balance h z ∧ balance h z ≤ 0.16
  one : |site i-a| < 0.04
  two : |site j-z| < 0.04
  span : |site (j-i)-(z-a)| < 0.04
  large : 115 ≤ j-i
  first : 38 ≤ l ∧ l ≤ 88
  second : 38 ≤ r ∧ r ≤ 88
  take1 : ∀ d : ℤ, i < d → (takes h a z (site d) ↔ d ≤ i+l)
  take2 : ∀ d : ℤ, d < j → (takes h z a (site d) ↔ j-r ≤ d)

variable {i j l r d : ℤ}

theorem build_edge (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (haz : a < z) (hG : R h a < 0.16) (hZ : R h z < 0.16)
    {L U : Option ℝ} (hl : Street h a L (some z)) (hr : Street h z (some a) U)
    (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ l r, GEdge h a z (index a t) (index z t) l r ∧
      (∃ k, Counts (territory h a L (some z)) (index a t) k l) ∧
      (∃ k, Counts (territory h z (some a) U) (index z t) r k) := by
  obtain ⟨k,l,hh⟩ := actual_counts hc hm hb hg ha hl hG ht
  obtain ⟨r,m,hk⟩ := actual_counts hc hm hb hg hz hr hZ ht
  have hd := (separation hc hm hb hg ha hz haz.ne').2.2 hG hZ
  rw [abs_of_pos (sub_pos.mpr haz)] at hd
  have h1 := accounted hc hb hg a
  have h2 := accounted hc hb hg z
  have hf := (true_edge hc hm hb hg ha hz haz t).2 hG hZ
  refine ⟨l,r,⟨hd,hG,hZ,⟨h1.1,h1.2.1.trans hG.le⟩,⟨h2.1,h2.2.1.trans hZ.le⟩,
    index_dist a ht,index_dist z ht,gap_error a z t,hf,⟨hh.2.2.1,hh.2.2.2.1⟩,
    ⟨hk.1,hk.2.1⟩,fun d => face_right hh (index_dist a ht),fun d =>
    face_left hk (index_dist z ht)⟩,⟨k,hh⟩,⟨m,hk⟩⟩

theorem GEdge.separate (e : GEdge h a z i j l r) : l+r ≤ j-i-1 := by
  have hf := e.first
  have hs := e.large
  by_contra! hu
  have hh := (e.take1 (i+l) (by omega)).mpr le_rfl
  exact unique_taker hh ((e.take2 (i+l) (by omega)).mpr (by omega))

theorem GEdge.missing (e : GEdge h a z i j l r) (hij : j-i < 200)
    (hl : i+l < d) (hr : d < j-r) :
    betweenCost h a z (site d)=0.45 ∧ 2.72 < |site d-a| ∧ 2.72 < |site d-z| := by
  have h1 := e.first
  have h2 := e.second
  have ha : a < z := by linarith only [e.step]
  have hs : spare h a z (site d) = 0.45 := by
    rw [spare,if_pos]
    rw [abs_of_pos (sub_pos.mpr ha)]
    exact ⟨e.lo,e.hi,(close_edge hij e.span).le⟩
  obtain ⟨hp,hq⟩ := nobody ha.ne
    (fun hh => not_le_of_gt hl ((e.take1 d (by omega)).mp hh))
    (fun hh => not_le_of_gt hr ((e.take2 d (by omega)).mp hh))
  have hh := le_min hp.le hq.le
  rw [pair_cost ha.le,min_eq_right hh,hs]
  rw [hs,bid,if_pos e.lo] at hp
  rw [hs,bid,if_pos e.hi] at hq
  exact ⟨rfl,lt_of_not_ge (fun hu => lt_asymm hp (raw_active e.left.2 (abs_nonneg _) hu)),
    lt_of_not_ge (fun hu => lt_asymm hq (raw_active e.right.2 (abs_nonneg _) hu))⟩

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracPriceMeeting -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {i j l r : ℤ}

theorem GEdge.missing_counts (e : GEdge h a z i j l r) (hij : j-i < 200)
    (hu : l+r < j-i-1) : 65 ≤ l ∧ 65 ≤ r := by
  have ha := (e.missing (d:=i+l+1) hij (by omega) (by omega)).2.1
  have hz := (e.missing (d:=j-r-1) hij (by omega) (by omega)).2.2
  have h1 := abs_lt.mp e.one
  have h2 := abs_lt.mp e.two
  have h3 : (38:ℝ) ≤ l := by exact_mod_cast e.first.1
  have h4 : (38:ℝ) ≤ r := by exact_mod_cast e.second.1
  unfold site at ha hz h1 h2
  push_cast at ha hz
  rw [lt_abs] at ha hz
  have hl : (65:ℝ) ≤ l := by rcases ha with ha|ha <;> linarith only [ha,h1.1,h1.2,h3]
  have hr : (65:ℝ) ≤ r := by rcases hz with hz|hz <;> linarith only [hz,h2.1,h2.2,h4]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩

theorem poly_extend (hw : 0 ≤ w) (hs' : s ≤ 3.49) :
    rawG w s ≤ poly w s := by
  rcases lt_or_ge 3.45 s with h|h
  · rw [rawG,min_eq_right h.le]
    exact (g_up hw (by norm_num) h hs').le
  rw [rawG,min_eq_left h]

theorem meet_law (hu : 0 ≤ u) (hv : v ≤ 0.16) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : s ≤ 3.49) (ht' : t ≤ 3.49) (hd : 4.6 ≤ s+t)
    (he : poly u s ≤ poly v t) : s-t < 0.942 := by
  by_contra! hx
  have h1 := pow_le_pow_left₀ hs hs' 2
  have h2 := pow_le_pow_left₀ ht ht' 2
  have h3 : 0.942*4.6 ≤ s^2-t^2 := by
    linarith only [mul_le_mul hx hd (by norm_num) (by linarith only [hx])]
  have h4 : 0.038425-0.000008*3.49^2 ≤ 0.038425-0.000004*(s^2+t^2) := by
    linarith only [h1,h2]
  have h5 := mul_le_mul h3 h4 (by norm_num) (by linarith only [h3])
  unfold poly at he
  linarith only [h5,he,h2,mul_nonneg hu (by positivity : 0 ≤ 1+0.003*s^2),
    mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 1+0.003*t^2)]

theorem meet_midpoint (hu : 0 ≤ u ∧ u ≤ 0.16) (hv : 0 ≤ v ∧ v ≤ 0.16)
    (hx : a ≤ x) (hx' : x ≤ z) (hs : x-a ≤ 3.49) (ht : z-x ≤ 3.49)
    (hd : 4.6 ≤ z-a) (he : poly u (x-a) = poly v (z-x)) :
    |x-(a+z)/2| < 0.471 := by
  have h1 := meet_law hu.1 hv.2 (sub_nonneg.mpr hx) (sub_nonneg.mpr hx') hs ht (by linarith) he.le
  have h2 := meet_law hv.1 hu.2 (sub_nonneg.mpr hx') (sub_nonneg.mpr hx) ht hs (by linarith) he.ge
  exact abs_lt.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracCrossSite -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem crossing_point (hu : 0 ≤ u ∧ u ≤ 0.16) (hv : 0 ≤ v ∧ v ≤ 0.16)
    (hx : a ≤ x) (hy : y ≤ z) (hd : 4.6 ≤ z-a) (he : y=x+0.04)
    (h1 : rawG u (x-a) ≤ rawG v (z-x)) (h2 : rawG v (z-y) ≤ rawG u (y-a))
    (h3 : x-a < 3.45) (h4 : z-y < 3.45) :
    ∃ c ∈ Icc x y, poly u (c-a) = poly v (z-c) ∧ |c-(a+z)/2| < 0.471 := by
  have ha : y-a ≤ 3.49 := by linarith only [he,h3]
  have hz : z-x ≤ 3.49 := by linarith only [he,h4]
  rw [rawG,min_eq_left h3.le] at h1
  rw [rawG,min_eq_left h4.le] at h2
  have h5 := h1.trans (poly_extend hv.1 hz)
  have h6 := h2.trans (poly_extend hu.1 ha)
  let f (c : ℝ) := poly u (c-a)-poly v (z-c)
  have hc : Continuous f := by unfold f poly;fun_prop
  have hxy : x ≤ y := by linarith only [he]
  obtain ⟨c,hc',hf⟩ := intermediate_value_Icc hxy hc.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨sub_nonpos.mpr h5,sub_nonneg.mpr h6⟩)
  have hr := sub_eq_zero.mp hf
  exact ⟨c,hc',hr,meet_midpoint hu hv (hx.trans hc'.1) (hc'.2.trans hy)
    ((sub_le_sub_right hc'.2 a).trans ha) ((sub_le_sub_left hc'.1 z).trans hz) hd hr⟩

variable {i j l r : ℤ}
theorem GEdge.crossing (e : GEdge h a z i j l r) (hu : l+r = j-i-1) :
    ∃ c ∈ Icc (site (i+l)) (site (j-r)),
      poly (balance h a) (c-a) = poly (balance h z) (z-c) ∧ |c-(a+z)/2| < 0.471 := by
  have h1 := e.first
  have h2 := e.second
  have hx := (e.take1 (i+l) (by omega)).mpr le_rfl
  have hy := (e.take2 (j-r) (by omega)).mpr le_rfl
  have ha : a ≤ site (i+l) := by
    have h3 := abs_lt.mp e.one
    have h4 : (38:ℝ) ≤ l := by exact_mod_cast h1.1
    unfold site at *
    push_cast
    linarith only [h3.1,h4]
  have hz : site (j-r) ≤ z := by
    have h3 := abs_lt.mp e.two
    have h4 : (38:ℝ) ≤ r := by exact_mod_cast h2.1
    unfold site at *
    push_cast
    linarith only [h3.2,h4]
  have hs : site (j-r) = site (i+l)+0.04 := by
    rw [show j-r = i+l+1 by omega,site,site,Int.cast_add,Int.cast_one];ring
  have hp := hx.2.1
  have hq := hy.2.1
  have hd := takes_distance e.left.1 e.lo hx
  have he := takes_distance e.right.1 e.hi hy
  have hxy : site (i+l) ≤ site (j-r) := by linarith only [hs]
  simp only [bid,if_pos e.lo,if_pos e.hi,abs_of_nonneg (sub_nonneg.mpr ha),
    abs_of_nonneg (sub_nonneg.mpr (ha.trans hxy)),abs_sub_comm (site (j-r)) z,
    abs_sub_comm (site (i+l)) z,abs_of_nonneg (sub_nonneg.mpr hz),
    abs_of_nonneg (sub_nonneg.mpr (hxy.trans hz))] at hp hq hd he
  exact crossing_point e.left e.right ha hz e.step.le hs hp hq hd he

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracEdgeCase -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {i j l r : ℤ}

theorem GEdge.packed (e : GEdge h a z i j l r) (hu : l+r = j-i-1) : |l-r| ≤ 26 := by
  obtain ⟨x,hx,_,hd⟩ := e.crossing hu
  have hi := abs_lt.mp e.one
  have hj := abs_lt.mp e.two
  have hm := abs_lt.mp hd
  have he : site (j-r) = site (i+l)+0.04 := by
    rw [show j-r = i+l+1 by omega,site,site,Int.cast_add,Int.cast_one];ring
  have hs : site (l-r) = site (i+l)+site (j-r)-site i-site j := by
    unfold site;push_cast;ring
  have hf : |site (l-r)| < 0.04*27 := by
    rw [hs,abs_lt]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,hm.1,hm.2,hx.1,hx.2,he]
  rw [site,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04),← Int.cast_abs] at hf
  have ht : (↑|l-r|:ℝ) < 27 := by linarith only [hf]
  have ht' : |l-r| < 27 := by exact_mod_cast ht
  omega

theorem GEdge.short_cases (e : GEdge h a z i j l r) (hij : j-i < 200) :
    l+r ≤ j-i-1 ∧ ((l+r = j-i-1 ∧ |l-r| ≤ 31) ∨
      (l+r < j-i-1 ∧ 65 ≤ l ∧ 65 ≤ r ∧
      ∀ d : ℤ, i+l < d → d < j-r → betweenCost h a z (site d) = 0.45)) := by
  refine ⟨e.separate,?_⟩
  rcases e.separate.eq_or_lt with hu|hu
  · exact .inl ⟨hu,(e.packed hu).trans (by decide)⟩
  obtain ⟨h1,h2⟩ := e.missing_counts hij hu
  exact .inr ⟨hu,h1,h2,fun _ hl hr => (e.missing hij hl hr).1⟩

end Wits.Gaussian.Local.Sites
end
end

/- Source module: PracGapResidual -/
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
variable {i j l r : ℤ}

def middle (i j l r : ℤ) := Finset.Ioo (i+l) (j-r)
def baseline (S : Finset ℤ) (u : ℕ) := Route.pay (zMass S pointMass) u
def costH (i j l r : ℤ) := baseline (middle i j l r) 45000000

theorem flat_payment (S : Finset ℤ) (u : ℕ) :
    feeMass (baseline S u) ≤ budget S cash (fun _ => feeCost u) := by
  refine (Route.pay_bound (zMass S pointMass) u).trans (le_of_eq ?_)
  rw [zMass,Nat.cast_sum,Finset.sum_div,Finset.sum_mul];rfl

theorem short_total (e : GEdge h a z i j l r) (hl : j-i < 200) :
    feeMass (costH i j l r) ≤ budget (middle i j l r) cash (fun k => betweenCost h a z (site k)) := by
  refine (flat_payment _ _).trans (budget_le (fun k _ => cash_pos k) ?_)
  intro k hk
  obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp hk
  rw [(e.missing hl h1 h2).1]
  norm_num [feeCost]

theorem no_false_drop (e : GEdge h a z i j l r) (hl : j-i < 200) :
    88 ≤ j-i ∧ l+r ≤ j-i-1 ∧
    (if l+r=j-i-1 then |l-r| ≤ 31 else 65 ≤ min l r) := by
  have hh := e.short_cases hl
  refine ⟨le_trans (by decide : (88:ℤ) ≤ 115) e.large,hh.1,?_⟩
  rcases hh.2 with h|h
  · rw [if_pos h.1];exact h.2
  rw [if_neg h.1.ne]
  exact le_min h.2.1 h.2.2.1

theorem delta_site (a z t : ℝ) :
    site (index z t-index a t) = move z t-move a t := by
  rw [← index_move,← index_move,site,site,site,Int.cast_sub,mul_sub]

theorem index_nat (E : Facing) (t : ℝ) :
    ((E.index t):ℤ) = index (E.z+E.g) t-index E.z t := by
  have he : site (index (E.z+E.g) t-index E.z t) = site (E.index t) := by
    rw [delta_site,← show E.dist t = move (E.z+E.g) t-move E.z t by rfl,(E.correct t).1]
    rw [gap,site,Int.cast_natCast];ring
  exact le_antisymm (grid_order.mp he.ge) (grid_order.mp he.le)

end Wits.Gaussian.Local.Table
end
end
