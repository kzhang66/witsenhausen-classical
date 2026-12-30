/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracRuleNode
public import WitsBenchmark.PracFarGrid_M



public import WitsBenchmark.PracRuleP13




/- Source module: PracRuleCells0_M -/
@[expose] public section

/-! ### PracRuleCells0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem valid_ref0 : ValidCell pc0 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc0,size,coeffMass,abs_div]

theorem valid_ref1 : ValidCell pc1 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc1,size,coeffMass,abs_div]

theorem valid_ref2 : ValidCell pc2 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc2,size,coeffMass,abs_div]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleCells3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem valid_ref3 : ValidCell pc3 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc3,size,coeffMass,abs_div]

theorem valid_ref4 : ValidCell pc4 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc4,size,coeffMass,abs_div]

theorem valid_ref5 : ValidCell pc5 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc5,size,coeffMass,abs_div]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleCells6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem valid_ref6 : ValidCell pc6 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc6,size,coeffMass,abs_div]

theorem valid_ref7 : ValidCell pc7 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc7,size,coeffMass,abs_div]

theorem valid_ref8 : ValidCell pc8 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc8,size,coeffMass,abs_div]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleReal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Central Local.Numbers

def atom (c : Piece) (f : ℝ → ℝ) (t : ℝ) :=
  (half c*dens classical (position c t)) * row 0.04 (R f) (position c t) (signal c t)

def physical (c : Piece) (f : ℝ → ℝ) (x : ℝ) :=
  dens classical x * row 0.04 (R f) x (branch c x)

def estimate (c : Piece) (f : ℝ → ℝ) := quadrature (atom c f)
def priceCell (c : Piece) (f : ℝ → ℝ) :=
  ∫ x in c.1..c.2.1, physical c f x

variable {c : Piece}

theorem source_real (x : ℝ) : sourceC x=(dens classical x:ℂ) := by
  rw [sourceC,source_density (p:=classical) (by rfl),neg_div,Complex.exp_neg,div_eq_mul_inv (_/5)]
  push_cast
  rfl

theorem channel_real (hm : Measurable f) (x u : ℝ) :
    channelC f x u = (row 0.04 (R f) x u:ℂ) := by
  rw [channelC,row,risk_on_real hm]
  push_cast
  norm_num

theorem real_cost (hm : Measurable f) (c : Piece) (hx : x ∈ Icc (-1:ℝ) 1) :
    realSlice (integrand c f) x = atom c f x := by
  have he : stretch c x=(position c x:ℂ) := by
    unfold stretch position
    push_cast
    rfl
  rw [realSlice,integrand,he,poly_real hx,channel_real hm,source_real,atom,signal,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem nodewise {xs : List Node} (hs : ∀ c ∈ xs, c ∈ nodes)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, f x=g x) : applyTo xs f = applyTo xs g := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [applyTo,applyTo,ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)),
        he _ (abs_le.mp (proper (hs c List.mem_cons_self)).1.le)]

theorem signal_at (hc : ValidCell c) (t : ℝ) :
    branch c (position c t) = signal c t := by
  have hp : c.2.1-c.1 ≠ 0 := by
    have h := hc.2.1
    unfold half at h
    linarith
  unfold branch signal position center half
  congr 1
  field_simp
  ring

theorem cell_integral (hc : ValidCell c) :
    (∫ t in (-1:ℝ)..1, atom c f t) = priceCell c f := by
  have hp : 0 < half c := by linarith only [hc.2.1]
  have he : atom c f = fun t => half c * physical c f (center c + half c*t) := by
    funext t
    change _ = half c*physical c f (position c t)
    rw [atom,physical,signal_at hc,mul_assoc]
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul _ hp.ne',
    smul_eq_mul,mul_inv_cancel_left₀ hp.ne',
    show center c+half c*(-1)=c.1 by unfold center half;ring,
    show center c+half c*1=c.2.1 by unfold center half;ring]
  rfl

theorem rule_physical (hc : ValidCell c) (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) :
    |estimate c f - priceCell c f| ≤ error (4*10^9) := by
  rw [estimate,← cell_integral hc]
  have he : ∀ x ∈ Icc (-1:ℝ) 1, realSlice (integrand c f) x=atom c f x :=
    fun _ hx => real_cost hm _ hx
  have h := rule_cell hc hm hf
  rw [quadrature,nodewise (fun _ hd => hd) he,
    intervalIntegral.integral_congr (by rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)];exact he)] at h
  exact h

end Wits.Gaussian.Reference.Rule
end
end
end

/- Source module: PracRuleSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def aggregate (P : Piece → (ℝ → ℝ) → ℝ) : List Piece → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | c::cs, f => P c f + aggregate P cs f

def Checked (cs : List Piece) : Prop := cs.length ≤ 18 ∧ ∀ c ∈ cs, ValidCell c

theorem sum_error (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65)
    {cs : List Piece} (hs : ∀ c ∈ cs, ValidCell c) :
    |aggregate estimate cs f - aggregate priceCell cs f| ≤ cs.length * error (4*10^9) := by
  induction cs with
  | nil => simp [aggregate]
  | cons c cs ih =>
    rw [aggregate,aggregate,add_sub_add_comm,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_*_)]
    exact (abs_add_le _ _).trans (add_le_add (rule_physical (hs c List.mem_cons_self) hm hf)
      (ih (fun d hd => hs d (List.mem_cons_of_mem _ hd))))

theorem full_error (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65)
    {cs : List Piece} (hs : Checked cs) :
    |aggregate estimate cs f - aggregate priceCell cs f| < 3/10^41 := by
  have hl : (cs.length:ℝ) ≤ 18 := by exact_mod_cast hs.1
  exact (sum_error hm hf hs.2).trans_lt
    ((mul_le_mul_of_nonneg_right hl (by unfold error;positivity)).trans_lt all_cell_error)

def Receiver (f : ℝ → ℝ) := Measurable f ∧ ∀ t, |f t| ≤ 65

def leastValue (P : (ℝ → ℝ) → ℝ) (x : ℝ) :=
  (∃ f, Receiver f ∧ x=P f) ∧ (∀ f, Receiver f → x ≤ P f)

theorem changing_minima {P Q : (ℝ → ℝ) → ℝ}
    (hp : leastValue P x) (hq : leastValue Q y)
    (h : ∀ f, Receiver f → |P f-Q f| < B) : |x-y| < B := by
  obtain ⟨⟨p,hp,rfl⟩,h₁⟩ := hp
  obtain ⟨⟨q,hq,rfl⟩,h₂⟩ := hq
  have hl := (abs_lt.mp (h _ hp)).1
  have hr := (abs_lt.mp (h _ hq)).2
  exact abs_lt.mpr ⟨by linarith only [hl,h₂ _ hp],by linarith only [hr,h₁ _ hq]⟩

theorem refit_error {cs : List Piece} (hs : Checked cs)
    (hp : leastValue (aggregate estimate cs) x)
    (hq : leastValue (aggregate priceCell cs) y) : |x-y| < 3/10^41 :=
  changing_minima hp hq fun _ h => full_error h.1 h.2 hs

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleFlip -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def flipCoeff : ℕ → List ℝ → List ℝ
  | _, [] => []
  | n, u::us => ((-1:ℝ)^(n+1)*u)::flipCoeff (n+1) us

def negative (c : Piece) : Piece := (-c.2.1,-c.1,flipCoeff 0 c.2.2)
def doubled (cs : List Piece) := (cs.map negative).reverse ++ cs

theorem flip_size (n : ℕ) (us : List ℝ) :
    size (flipCoeff n us)=size us ∧ coeffMass n (flipCoeff n us)=coeffMass n us := by
  induction us generalizing n with
  | nil => simp [flipCoeff,size,coeffMass]
  | cons u us ih =>
    simp only [flipCoeff,size,coeffMass,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      (ih _).1,(ih _).2,and_self]

theorem negative_ok {c : Piece} (h : ValidCell c) : ValidCell (negative c) := by
  have ha : center (negative c) = -center c := by simp only [negative,center];ring
  have hb : half (negative c) = half c := by simp only [negative,half];ring
  rw [ValidCell,ha,hb,abs_neg]
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  have hh := h.2.2.2
  change boundedCoeffs (flipCoeff 0 c.2.2)
  cases he : c.2.2 with
  | nil => trivial
  | cons u us =>
    rw [he] at hh
    simpa [flipCoeff,boundedCoeffs,(flip_size 1 us).1,(flip_size 1 us).2] using hh

theorem ref_valid : ∀ c ∈ pieces, ValidCell c := by
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact valid_ref0
  · exact valid_ref1
  · exact valid_ref2
  · exact valid_ref3
  · exact valid_ref4
  · exact valid_ref5
  · exact valid_ref6
  · exact valid_ref7
  · exact valid_ref8

theorem all_reference : Checked (doubled pieces) := by
  refine ⟨by simp [doubled,pieces],?_⟩
  intro c hc
  rw [doubled,List.mem_append,List.mem_reverse,List.mem_map] at hc
  rcases hc with ⟨d,hd,rfl⟩ | h
  · exact negative_ok (ref_valid d hd)
  exact ref_valid c h

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleInf -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def values (P : (ℝ → ℝ) → ℝ) := P '' {f | Receiver f}
def optimal (P : (ℝ → ℝ) → ℝ) := sInf (values P)
def Nonnegative (P : (ℝ → ℝ) → ℝ) := ∀ f, Receiver f → 0 ≤ P f

theorem zero_receiver : Receiver (fun _ => 0) :=
  ⟨measurable_const,fun _ => by norm_num⟩

theorem inf_below {P : (ℝ → ℝ) → ℝ} (h : Nonnegative P) (hf : Receiver f) :
    optimal P ≤ P f := by
  have hh : BddBelow (values P) := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact h g hg
  exact csInf_le hh ⟨f,hf,rfl⟩

theorem below_inf {P : (ℝ → ℝ) → ℝ} (h : ∀ f, Receiver f → x ≤ P f) :
    x ≤ optimal P := by
  apply le_csInf (show (values P).Nonempty from ⟨_,_,zero_receiver,rfl⟩)
  rintro _ ⟨g,hg,rfl⟩
  exact h g hg

theorem price_nonnegative {cs : List Piece} (hs : ∀ c ∈ cs, ValidCell c) :
    Nonnegative (aggregate priceCell cs) := by
  intro f hf
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    have hh := (hs c List.mem_cons_self).2.1
    unfold half at hh
    rw [aggregate,priceCell]
    refine add_nonneg (intervalIntegral.integral_nonneg (by linarith) ?_)
      (ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)))
    intro t _
    have hn : 0 ≤ R f (branch c t) := integral_nonneg fun _ => sq_nonneg _
    unfold physical row Central.dens
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (add_nonneg (by positivity) hn)

theorem inf_difference {P Q : (ℝ → ℝ) → ℝ} (hq : Nonnegative Q)
    (h : ∀ f, Receiver f → |P f-Q f| ≤ B) : |optimal P - optimal Q| ≤ B := by
  have hl : BddBelow (values P) := by
    refine ⟨-B,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact le_trans (abs_le.mp (h g hg)).1 (sub_le_self _ (hq g hg))
  rw [abs_le]
  constructor
  · have hh : optimal Q-B ≤ optimal P := by
      apply below_inf
      intro f hf
      linarith only [inf_below hq hf,(abs_le.mp (h f hf)).1]
    linarith
  have hh : optimal P-B ≤ optimal Q := by
    apply below_inf
    intro f hf
    have hi : optimal P ≤ P f := csInf_le hl ⟨f,hf,rfl⟩
    linarith only [hi,(abs_le.mp (h f hf)).2]
  linarith

theorem optimized_rule {cs : List Piece} (hs : Checked cs) :
    |optimal (aggregate estimate cs) - optimal (aggregate priceCell cs)| < 3/10^41 := by
  apply lt_of_le_of_lt _ all_cell_error
  apply inf_difference (price_nonnegative hs.2)
  intro f hf
  exact (sum_error hf.1 hf.2 hs.2).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.1) (by unfold error;positivity))

theorem reference_quadrature :
    |optimal (aggregate estimate (doubled pieces)) - optimal (aggregate priceCell (doubled pieces))| <
      3/10^41 := optimized_rule all_reference

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleParity -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem parity_basis (z : ℂ) (n : ℕ) :
    chebT n (-z) = (-1:ℂ)^n * chebT n z := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more n h1 h2 =>
    rw [chebT,chebT,h1,h2,pow_succ,pow_succ,pow_succ]
    ring

theorem flip_poly (us : List ℝ) (n : ℕ) (z : ℂ) :
    complexPoly n (flipCoeff n us) z = -complexPoly n us (-z) := by
  induction us generalizing n with
  | nil => simp [complexPoly,flipCoeff]
  | cons u us ih =>
    rw [flipCoeff,complexPoly,complexPoly,ih,parity_basis]
    push_cast
    rw [pow_succ]
    ring

theorem flip_real (us : List ℝ) (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    cheb n (flipCoeff n us) x = -cheb n us (-x) := by
  have hn : -x ∈ Icc (-1:ℝ) 1 := by constructor <;> linarith [hx.1,hx.2]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg,← poly_real hx,← poly_real hn,Complex.ofReal_neg,flip_poly]

theorem inside_param {c : Piece} (hc : ValidCell c) (hx : x ∈ Icc c.1 c.2.1) :
    (2*x-c.1-c.2.1)/(c.2.1-c.1) ∈ Icc (-1:ℝ) 1 := by
  have ht := hc.2.1
  unfold half at ht
  have hp : 0 < c.2.1-c.1 := by linarith
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [hx.1,hx.2]

theorem mirror_branch {c : Piece} (hc : ValidCell c) (hx : x ∈ Icc c.1 c.2.1) :
    branch (negative c) (-x) = -branch c x := by
  have hs := inside_param hc hx
  simp only [branch,negative]
  rw [show (2*(-x)- -c.2.1 - -c.1)/(-c.1- -c.2.1) =
      -((2*x-c.1-c.2.1)/(c.2.1-c.1)) by ring]
  rw [flip_real _ _ (by constructor <;> linarith only [hs.1,hs.2]),neg_neg]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleValidD -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxHeartbeats 20000000
set_option maxRecDepth 15000

theorem all_anchor : Checked cellsD := by
  refine ⟨by simp [cellsD,arcRows],?_⟩
  intro c hc
  rw [cellsD,List.mem_map] at hc
  obtain ⟨d,hd,rfl⟩ := hc
  simp only [arcRows,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [ValidCell,restoreCell,decimal,arcScale,center,half,boundedCoeffs,size,coeffMass,abs_div]

theorem anchor_quadrature :
    |optimal (aggregate estimate cellsD) - optimal (aggregate priceCell cellsD)| < 3/10^41 :=
  optimized_rule all_anchor

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRulePartition -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Central

inductive Covers : ℝ → ℝ → List Piece → Prop
  | empty (a : ℝ) : Covers a a []
  | put {b : ℝ} {c : Piece} {cs : List Piece} (hc : ValidCell c) (ht : Covers c.2.1 b cs) :
      Covers c.1 b (c::cs)

def Matches (T : ℝ → ℝ) (cs : List Piece) :=
  ∀ c ∈ cs, EqOn T (branch c) (Ioo c.1 c.2.1)

def payAt (T f : ℝ → ℝ) (x : ℝ) := dens classical x * row 0.04 (R f) x (T x)

variable {c : Piece} {cs ds : List Piece} {T : ℝ → ℝ}

theorem forward (hc : ValidCell c) : c.1 < c.2.1 := by
  have hh := hc.2.1
  unfold half at hh
  linarith

theorem covers_inc (h : Covers a b cs) : a ≤ b := by
  induction h with
  | empty => exact le_rfl
  | put hc _ ih => exact (forward hc).le.trans ih

theorem covers_join (h : Covers a b cs) (k : Covers b r ds) : Covers a r (cs++ds) := by
  induction h with
  | empty => exact k
  | put hc _ ih => exact Covers.put hc (ih k)

theorem fits_in (h : Covers a b cs) (hc : c ∈ cs) : a ≤ c.1 ∧ c.2.1 ≤ b ∧ ValidCell c := by
  induction h with
  | empty => simp at hc
  | put hd ht ih =>
    rcases List.mem_cons.mp hc with he|he
    · subst c;exact ⟨le_rfl,covers_inc ht,hd⟩
    obtain ⟨h0,h1,h2⟩ := ih he
    exact ⟨(forward hd).le.trans h0,h1,h2⟩

theorem matches_choose (h : Covers a b cs) (e : ℝ) : Matches (choose e cs) cs := by
  induction h with
  | empty => intro c hc;cases hc
  | @put b d ds hd ht ih =>
    intro c hc x hx
    rcases List.mem_cons.mp hc with he|he
    · subst c;rw [choose,if_pos hx.2]
    have hh := (fits_in ht he).1
    rw [choose,if_neg (not_lt.mpr (hh.trans hx.1.le))]
    exact ih _ he hx

theorem joined_cells (h : Covers a b cs) (ht : Matches T cs)
    (hf : IntervalIntegrable (payAt T f) volume a b) :
    aggregate priceCell cs f = ∫ x in a..b, payAt T f x := by
  induction h with
  | empty => simp [aggregate]
  | @put b d ds hd hu ih =>
    have h1 := (forward hd).le
    have h2 := covers_inc hu
    have h3 := h1.trans h2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h3] at hf
    have h4 := (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr
      (hf.mono_set (Ioc_subset_Ioc le_rfl h2))
    have h5 := (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
      (hf.mono_set (Ioc_subset_Ioc h1 le_rfl))
    rw [aggregate,ih (fun c hc => ht _ (List.mem_cons_of_mem _ hc)) h5,
      ← intervalIntegral.integral_add_adjacent_intervals h4 h5,priceCell]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ d.2.1 := by simp [ae_iff]
    filter_upwards [hne] with x hx hxs
    rw [uIoc_of_le h1] at hxs
    have he := ht d List.mem_cons_self (show x ∈ Ioo d.1 d.2.1 from
      ⟨hxs.1,lt_of_le_of_ne hxs.2 hx⟩)
    rw [physical,payAt,he]

end Wits.Gaussian.Reference.Rule
end
end

/- Source module: PracRuleCover_M -/
@[expose] public section

/-! ### PracRuleCover -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem right_partition : Covers 0 70.5 pieces := by
  rw [show (0:ℝ)=pc0.1 by norm_num [pc0],show (70.5:ℝ)=pc8.2.1 by norm_num [pc8]]
  exact Covers.put valid_ref0 (
    Covers.put valid_ref1 (
    Covers.put valid_ref2 (
    Covers.put valid_ref3 (
    Covers.put valid_ref4 (
    Covers.put valid_ref5 (
    Covers.put valid_ref6 (
    Covers.put valid_ref7 (
    Covers.put valid_ref8 (Covers.empty _)))))))))

theorem backwards {cs : List Piece} (h : Covers a b cs) :
    Covers (-b) (-a) (cs.map negative).reverse := by
  induction h with
  | empty => exact Covers.empty _
  | put hc _ ih =>
    rw [List.map_cons,List.reverse_cons]
    exact covers_join ih (Covers.put (negative_ok hc) (Covers.empty _))

theorem ref_partition : Covers (-70.5) 70.5 (doubled pieces) := by
  have he := backwards right_partition
  rw [neg_zero] at he
  exact covers_join he right_partition

theorem ref_match : Matches I94 (doubled pieces) := by
  intro c hc x hx
  rw [doubled,List.mem_append,List.mem_reverse,List.mem_map] at hc
  have hh := matches_choose right_partition tail
  rcases hc with ⟨d,hd,rfl⟩ | h
  · obtain ⟨hl,_,h1⟩ := fits_in right_partition hd
    change x ∈ Ioo (-d.2.1) (-d.1) at hx
    have hn : x < 0 := by linarith [hx.2]
    have hs : -x ∈ Ioo d.1 d.2.1 := by constructor <;> linarith [hx.1,hx.2]
    have hm := mirror_branch h1 (Ioo_subset_Icc_self hs)
    rw [neg_neg] at hm
    rw [I94,odd,if_neg hn.ne,if_neg (not_lt.mpr hn.le),hh _ hd hs,hm]
  have hp : 0 < x := lt_of_le_of_lt (fits_in right_partition h).1 hx.1
  rw [I94,odd,if_neg hp.ne',if_pos hp,hh _ h hx]

theorem reference_inside (hx : x ∈ Ioo (-70.5:ℝ) 70.5) (hne : x ≠ 0) :
    |I94 x| < 65 := by
  have inside {cs : List Piece} {a b x : ℝ} (h : Covers a b cs) (hx : x ∈ Ico a b) :
      |choose tail cs x| < 65 := by
    induction h with
    | empty => exact False.elim (not_lt.mpr hx.1 hx.2)
    | @put b c cs hc _ ih =>
      rw [choose]
      split
      · exact small_real hc.2.2.2 _
      next hh => exact ih ⟨le_of_not_gt hh,hx.2⟩
  rw [I94,odd,if_neg hne]
  split
  next ht => exact inside right_partition ⟨ht.le,hx.2⟩
  next ht =>
    rw [abs_neg]
    exact inside right_partition ⟨by linarith,by linarith [hx.1]⟩

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleMarch -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

theorem arc_chain : Covers (-49.4) 49.4 cellsD := by
  have h := all_anchor.2
  have ht : cellsD = [atIndex 0,atIndex 1,atIndex 2,atIndex 3,atIndex 4,atIndex 5,atIndex 6,atIndex 7,atIndex 8,atIndex 9,atIndex 10,atIndex 11,atIndex 12] := by rfl
  rw [ht] at h ⊢
  have h0 : -49.4 = (atIndex 0).1 := anchor_range.1.symm
  have h1 : 49.4 = (atIndex 12).2.1 := anchor_range.2.2.symm
  rw [h0,h1]
  refine Covers.put (h (atIndex 0) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 1) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 2) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 3) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 4) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 5) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 6) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 7) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 8) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 9) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 10) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 11) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 12) (by simp only [List.mem_cons];tauto)) ?_
  exact Covers.empty _

def anchorSignal := choose 0 cellsD

theorem anchor_match : Matches anchorSignal cellsD := matches_choose arc_chain _

end Wits.Gaussian.Reference.Rule
end
end
end

/- Source module: PracRulePhysical -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Parameters
variable {T : ℝ → ℝ}

theorem anchor_abs (x : ℝ) : |anchorSignal x| ≤ 65 := by
  have h {cs : List Piece} (hs : ∀ c ∈ cs, ValidCell c) : |choose 0 cs x| ≤ 65 := by
    induction cs with
    | nil => norm_num [choose]
    | cons c cs ih =>
      rw [choose]
      split
      · exact (small_real (hs c List.mem_cons_self).2.2.2 _).le
      exact ih fun d hd => hs d (List.mem_cons_of_mem _ hd)
  exact h all_anchor.2

theorem bounded_policy (ht : Measurable T) (hb : ∀ x, |T x| ≤ B) (hf : Receiver f) :
    Admissible classical.source T f := by
  have h0 := classical.bounded_feasible ht hb
  refine ⟨ht,hf.1,h0.effort,?_⟩
  have hm := hf.1
  refine (integrable_const ((B+65)^2)).mono' ?_ (.of_forall fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold squareErr
    fun_prop
  rw [squareErr,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh := (abs_sub _ _).trans (add_le_add (hb z.1) (hf.2 (T z.1+z.2)))
  simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2

set_option backward.isDefEq.respectTransparency false in
theorem physical_int (h : Admissible classical.source T f) :
    Integrable (payAt T f) ∧ (∫ x, payAt T f x) = classical.cost T f := by
  have hi := row_int h 0.04
  have he := (J_row h 0.04).symm
  rw [source,gaussianReal_of_var_ne_zero _ classical.Vpos,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  have hh : (∫ x, row 0.04 (R f) x (T x) ∂classical.source) =
      classical.cost T f := by
    rw [cost,show classical.k^2=(0.04:ℝ) by norm_num [classical]]
    exact he
  rw [source,integral_gaussianReal_eq_integral_smul classical.Vpos] at hh
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at hi hh
  exact ⟨hi,hh⟩

theorem reference_integral (hf : Receiver f) :
    aggregate priceCell (doubled pieces) f = ∫ x in (-70.5:ℝ)..70.5, payAt I94 f x :=
  joined_cells ref_partition ref_match
    ((physical_int (bounded_policy reference_meas reference_bound hf)).1.intervalIntegrable)

theorem anchor_integral (hf : Receiver f) :
    aggregate priceCell cellsD f = ∫ x in (-49.4:ℝ)..49.4, payAt anchorSignal f x :=
  joined_cells arc_chain anchor_match
    ((physical_int (bounded_policy (choose_meas _ _) anchor_abs hf)).1.intervalIntegrable)

end Wits.Gaussian.Reference.Rule
end
end
