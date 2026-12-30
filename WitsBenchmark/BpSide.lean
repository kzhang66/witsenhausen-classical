/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BpKer



/- Source module: BpPt -/
@[expose] public section

/-! Powers, exponentials and weights of a node. Errors in units of `2^-224`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem mu_eq (a b : ℕ) : mu a b = a*b/2^224 := Nat.shiftRight_eq_div_pow _ _
theorem mu_err {a b : ℕ} {x y e f X Y : ℝ} (ha : |(a:ℝ)-x*2^224| ≤ e) (hb : |(b:ℝ)-y*2^224| ≤ f)
    (hx : |x| ≤ X) (hY : (b:ℝ) ≤ Y*2^224) : |(mu a b:ℝ)-x*y*2^224| ≤ e*Y+X*f+1 := by
  have h := mul_floor (Q:=2^224) (by positivity) (a:=a) (b:=b) (x:=x) (y:=y) (e:=e) (f:=f) (X:=X) (Y:=Y) (by rwa [castQ]) (by rwa [castQ]) hx (by rwa [castQ])
  rwa [castQ,←mu_eq] at h
theorem one_eq : one = 2^224 := by decide +kernel
theorem one_real : (one:ℝ) = 2^224 := by rw [one_eq,castQ]
noncomputable def dp (d : ℕ) : ℕ → ℕ | 0 => one | r+1 => mu (dp d r) d
theorem dvec_succ (n d p a : ℕ) : dvec (n+1) d p a = dvec n d (mu p d) (Nat.add (Nat.shiftLeft a (nat_lit 512)) p) := rfl
theorem dvec_gen (d n m a : ℕ) : dvec n d (dp d m) a = a*Xb^n+vs n fun r => dp d (m+(n-1-r)) := by
  induction n generalizing m a with
  | zero => simp [vs];rfl
  | succ n ih =>
    have h : mu (dp d m) d = dp d (m+1) := rfl
    rw [dvec_succ,h,ih,vs_last,shX,addE,pow_succ]
    have e : vs n (fun r => dp d (m+1+(n-1-r))) = vs n fun r => dp d (m+(n+1-1-r)) :=
      vs_congr fun r hr => by rw [show m+1+(n-1-r) = m+(n+1-1-r) by omega]
    rw [e,show n+1-1-n = 0 by omega,add_zero]
    ring
theorem dvec_eq (d : ℕ) : dvec 52 d one 0 = vs 52 fun r => dp d (51-r) := by
  have h := dvec_gen d 52 0 0
  rw [zero_mul,zero_add] at h
  refine h.trans (vs_congr fun r _ => by rw [zero_add])
theorem dp_err {d : ℕ} (hd : d ≤ 2^224) (r : ℕ) :
    ((d:ℝ)/2^224)^r*2^224-r ≤ dp d r ∧ (dp d r:ℝ) ≤ ((d:ℝ)/2^224)^r*2^224 := by
  have h0 : (0:ℝ) ≤ (d:ℝ)/2^224 := by positivity
  have h1 : (d:ℝ)/2^224 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hd
  induction r with
  | zero => rw [dp,one_real];simp
  | succ r ih =>
    have h := fdiv (dp d r*d) (b:=2^224) (by positivity)
    rw [castQ,Nat.cast_mul,mul_div_assoc] at h
    rw [dp,mu_eq,pow_succ]
    have a1 := mul_le_mul_of_nonneg_right ih.1 h0
    have a2 := mul_le_mul_of_nonneg_right ih.2 h0
    have a3 : (r:ℝ)*((d:ℝ)/2^224) ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg _) h1
    constructor
    · refine le_trans ?_ h.1
      push_cast
      linarith
    · refine h.2.trans (a2.trans (le_of_eq (by ring)))
theorem dp_le {d : ℕ} (hd : d ≤ 2^224) (r : ℕ) : dp d r ≤ 2^224 := by
  have h := (dp_err hd r).2
  have h1 : (d:ℝ)/2^224 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hd
  have h2 : ((d:ℝ)/2^224)^r ≤ 1 := pow_le_one₀ (by positivity) h1
  have : (dp d r:ℝ) ≤ 2^224 := h.trans (mul_le_of_le_one_left (by positivity) h2)
  exact_mod_cast this
/-! ### `exp (-d²/2)` -/
def cpd (r : ℕ) : ℕ := if r%4 = 0 then 2^224/(2^(r/2)*(r/2).factorial) else 0
def cmd (r : ℕ) : ℕ := if r%4 = 2 then 2^224/(2^(r/2)*(r/2).factorial) else 0
theorem Cp_eq : Cp = vs 52 cpd := by decide +kernel
theorem Cm_eq : Cm = vs 52 cmd := by decide +kernel
noncomputable def ce (r : ℕ) : ℝ := if r%4 = 0 then 1/(2^(r/2)*(r/2).factorial) else if r%4 = 2 then -(1/(2^(r/2)*(r/2).factorial)) else 0
theorem ce_sum (x : ℝ) : ∑ r ∈ range 52, ce r*x^r = ∑ m ∈ range 26, (-(x^2/2))^m/m.factorial := by
  rw [show range 52 = range (26*2) by rfl]
  have h : ∀ n, ∑ r ∈ range (n*2), ce r*x^r = ∑ m ∈ range n, (-(x^2/2))^m/m.factorial := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n+1)*2 = n*2+1+1 by ring,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]
      congr 1
      have h1 : ce (n*2+1) = 0 := by rw [ce,if_neg (by omega),if_neg (by omega)]
      rw [h1,zero_mul,add_zero,ce,Nat.mul_div_cancel _ (by norm_num : 0 < 2),neg_pow,div_pow,←pow_mul,mul_comm n 2]
      have hf : (n.factorial:ℝ) ≠ 0 := by positivity
      rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
      · rw [if_pos (by omega),Even.neg_one_pow ⟨k,hk⟩]
        field_simp
      · rw [if_neg (by omega),if_pos (by omega),Odd.neg_one_pow ⟨k,hk⟩]
        field_simp
  exact h 26
theorem ce_dig (r : ℕ) : |((cpd r:ℝ)-cmd r)-ce r*2^224| ≤ 1 ∧ |ce r| ≤ 1 := by
  have hb : 0 < 2^(r/2)*(r/2).factorial := by positivity
  have hb1 : (1:ℝ) ≤ 2^(r/2)*(r/2).factorial := by exact_mod_cast hb
  have h := fdiv (2^224) hb
  rw [castQ] at h
  push_cast at h
  have k : 1/((2:ℝ)^(r/2)*(r/2).factorial)*2^224 = 2^224/(2^(r/2)*(r/2).factorial) := by ring
  have k1 : |1/((2:ℝ)^(r/2)*(r/2).factorial)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr hb1
  unfold cpd cmd ce
  by_cases h0 : r%4 = 0
  · rw [if_pos h0,if_neg (by omega),if_pos h0]
    refine ⟨?_,k1⟩
    rw [k,abs_le]
    push_cast
    constructor <;> linarith [h.1,h.2]
  · by_cases h2 : r%4 = 2
    · rw [if_neg h0,if_pos h2,if_neg h0,if_pos h2,abs_neg]
      refine ⟨?_,k1⟩
      rw [neg_mul,k,abs_le]
      push_cast
      constructor <;> linarith [h.1,h.2]
    · rw [if_neg h0,if_neg h2,if_neg h0,if_neg h2]
      norm_num
theorem sub_err {a b : ℕ} {x y e f : ℝ} (ha : |(a:ℝ)-x| ≤ e) (hb : |(b:ℝ)-y| ≤ f) (h : y ≤ x) : |((a-b:ℕ):ℝ)-(x-y)| ≤ e+f := by
  rw [abs_le] at ha hb ⊢
  rcases le_total b a with hh|hh
  · rw [Nat.cast_sub hh]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]
    have : (a:ℝ) ≤ b := by exact_mod_cast hh
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
/-- a sum of digits times powers -/
theorem dig_sum (n : ℕ) (a : ℕ → ℝ) (c : ℕ → ℝ) {d : ℕ} (hd : d ≤ 2^224) (hc : ∀ r < n, |c r| ≤ 2^224) (ha : ∀ r < n, |a r-c r| ≤ 1) :
    |(∑ r ∈ range n, a r*dp d r)/2^224-∑ r ∈ range n, c r*((d:ℝ)/2^224)^r| ≤ (n:ℝ)*((n:ℝ)+1) := by
  rw [sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ r ∈ range n, |a r*dp d r/2^224-c r*((d:ℝ)/2^224)^r| ≤ (n:ℝ)+1 := by
    intro r hr
    have hr' := mem_range.mp hr
    have h := dp_err hd r
    have hl : (dp d r:ℝ) ≤ 2^224 := by exact_mod_cast dp_le hd r
    have hrn : (r:ℝ) ≤ n := by exact_mod_cast hr'.le
    have e : a r*dp d r/2^224-c r*((d:ℝ)/2^224)^r = (a r-c r)*(dp d r/2^224)+c r/2^224*(dp d r-((d:ℝ)/2^224)^r*2^224) := by
      field_simp
      (try ring)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (dp d r:ℝ)/2^224),abs_div (c r),abs_of_pos (by positivity : (0:ℝ) < 2^224)]
    have h1 : |a r-c r| * ((dp d r:ℝ)/2^224) ≤ 1*1 := mul_le_mul (ha r hr') ((div_le_one (by positivity)).mpr hl) (by positivity) (by norm_num)
    have h2 : |c r|/2^224 * |(dp d r:ℝ)-((d:ℝ)/2^224)^r*2^224| ≤ 1*r := by
      refine mul_le_mul ((div_le_one (by positivity)).mpr (hc r hr')) ?_ (abs_nonneg _) (by norm_num)
      rw [abs_le]
      constructor <;> linarith [h.1,h.2,Nat.cast_nonneg (α:=ℝ) r]
    linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
theorem bex_err {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) : |(bex (dvec 52 d one 0):ℝ)-Real.exp (-(((d:ℝ)/2^224)^2/2))*2^224| ≤
    1e-55*(Real.exp (-(((d:ℝ)/2^224)^2/2))*2^224)+5600 := by
  have hdn : d ≤ 2^224 := by
    have : (d:ℝ) ≤ 2^224 := hd.trans (by norm_num)
    exact_mod_cast this
  set x := (d:ℝ)/2^224 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hAB : 2712*2^224*2^224 < Xb := by unfold Xb;norm_num
  have cl (r : ℕ) (_ : r < 52) : cpd r ≤ 2^224 := by
    unfold cpd
    split
    exacts [Nat.div_le_self _ _,Nat.zero_le _]
  have cl' (r : ℕ) (_ : r < 52) : cmd r ≤ 2^224 := by
    unfold cmd
    split
    exacts [Nat.div_le_self _ _,Nat.zero_le _]
  have e1 : bex (dvec 52 d one 0) = ((∑ r ∈ range 52, cpd r*dp d r)-∑ r ∈ range 52, cmd r*dp d r)/2^224 := by
    rw [bex,Cp_eq,Cm_eq,dvec_eq,dot_eq hAB cl fun r _ => dp_le hdn r,dot_eq hAB cl' fun r _ => dp_le hdn r,shr,subE]
  have hs := dig_sum 52 (fun r => (cpd r:ℝ)-cmd r) (fun r => ce r*2^224) hdn (fun r _ => by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^224)]
    exact mul_le_of_le_one_left (by positivity) (ce_dig r).2) (fun r _ => (ce_dig r).1)
  rw [←hx] at hs
  have e2 : ∑ r ∈ range 52, ce r*2^224*x^r = (∑ m ∈ range 26, (-(x^2/2))^m/m.factorial)*2^224 := by
    rw [←ce_sum,sum_mul]
    exact sum_congr rfl fun r _ => by ring
  have hy : x^2/2 ≤ 0.0613 := by nlinarith
  have hy0 : 0 ≤ x^2/2 := by positivity
  have hb := Real.exp_bound (x:=-(x^2/2)) (by rw [abs_neg,abs_of_nonneg hy0];linarith) (n:=26) (by norm_num)
  rw [abs_neg,abs_of_nonneg hy0] at hb
  have hb2 : (x^2/2)^26*((26:ℕ).succ/((26:ℕ).factorial*(26:ℕ)):ℝ) ≤ 5e-56 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hy 26) (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have hE : 0.5 ≤ Real.exp (-(x^2/2)) := by linarith [Real.add_one_le_exp (-(x^2/2))]
  rw [e2] at hs
  have e3 : ∑ r ∈ range 52, ((cpd r:ℝ)-cmd r)*dp d r = ((∑ r ∈ range 52, cpd r*dp d r:ℕ):ℝ)-((∑ r ∈ range 52, cmd r*dp d r:ℕ):ℝ) := by
    push_cast
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [e3] at hs
  set A := ∑ r ∈ range 52, cpd r*dp d r
  set B := ∑ r ∈ range 52, cmd r*dp d r
  set T := ∑ m ∈ range 26, (-(x^2/2))^m/m.factorial
  set Y := Real.exp (-(x^2/2))
  clear_value A B T Y   -- norm_num looks into the values of `set` variables in 4.36
  have hbb := abs_le.mp (hb.trans hb2)
  have hss := abs_le.mp hs
  norm_num at hss
  have hBA : B ≤ A := by
    by_contra hn
    push_neg at hn
    have : (A:ℝ) < B := by exact_mod_cast hn
    have h1 : ((A:ℝ)-B)/2^224 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    norm_num at h1
    linarith [hss.1]
  have hf := fdiv (A-B) (b:=2^224) (by positivity)
  rw [castQ,Nat.cast_sub hBA] at hf
  rw [e1,abs_le]
  norm_num at hf ⊢
  constructor <;> linarith [hss.1,hss.2,hbb.1,hbb.2,hf.1,hf.2]
/-! ### `exp (-a)` -/
noncomputable def ho (b : ℕ) : ℕ → ℕ | 0 => one | m+1 => one-mu (ho b m) b/(40-m)
noncomputable def sqs (h : ℕ) : ℕ → ℕ | 0 => h | m+1 => mu (sqs h m) (sqs h m)
theorem expo_eq (a : ℕ) : expo a = sqs (ho (a/2^8) 40) 8 := by
  have h1 (b : ℕ) : ∀ m, Nat.rec (motive := fun _ => ℕ) one (fun m ih => Nat.sub one (Nat.div (mu ih b) (Nat.sub (nat_lit 40) m))) m = ho b m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => change Nat.sub one (Nat.div (mu _ b) _) = _;rw [ih];rfl
  have h2 (h : ℕ) : ∀ m, Nat.rec (motive := fun _ => ℕ) h (fun _ ih => mu ih ih) m = sqs h m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => change mu _ _ = _;rw [ih];rfl
  refine (h2 _ 8).trans (congrArg (sqs · 8) ?_)
  exact (h1 _ 40).trans (by rw [shr])
theorem ho_le (b m : ℕ) : ho b m ≤ 2^224 := by
  cases m with
  | zero => exact one_eq.le
  | succ m => exact (Nat.sub_le _ _).trans one_eq.le
theorem ho_err {b : ℕ} (hb : (b:ℝ) ≤ 0.2*2^224) (m : ℕ) (hm : m ≤ 40) : |(ho b m:ℝ)-Ex (-((b:ℝ)/2^224)) (40-m) (m+1)*2^224| ≤ 3 := by
  induction m with
  | zero => rw [ho,one_real];norm_num [Ex]
  | succ m ih =>
    have ih := ih (by omega)
    set x := Ex (-((b:ℝ)/2^224)) (40-m) (m+1)
    have hbb : |(b:ℝ)-(b:ℝ)/2^224*2^224| ≤ 0 := by
      rw [div_mul_cancel₀ _ (by positivity),sub_self,abs_zero]
    have h1 := mu_err ih hbb le_rfl hb
    have hk : 0 < 40-m := by omega
    have h2 := fdiv (mu (ho b m) b) hk
    have hk1 : (1:ℝ) ≤ ((40-m:ℕ):ℝ) := by exact_mod_cast hk
    have e : Ex (-((b:ℝ)/2^224)) (40-(m+1)) (m+1+1) = 1-x*((b:ℝ)/2^224)/((40-m:ℕ):ℝ) := by
      rw [Ex,show 40-(m+1)+1 = 40-m by omega]
      have : (((40-(m+1):ℕ):ℝ)+1) = ((40-m:ℕ):ℝ) := by
        rw [show 40-m = 40-(m+1)+1 by omega]
        push_cast
        ring
      rw [this]
      ring
    have h3 : mu (ho b m) b/(40-m) ≤ one := by
      refine (Nat.div_le_self _ _).trans ?_
      rw [mu_eq,one_eq]
      refine Nat.div_le_of_le_mul (Nat.mul_le_mul (ho_le b m) ?_)
      have : (b:ℝ) ≤ 2^224 := hb.trans (by norm_num)
      exact_mod_cast this
    rw [ho,Nat.cast_sub h3,one_real,e]
    have h4 : |(mu (ho b m) b:ℝ)/((40-m:ℕ):ℝ)-x*((b:ℝ)/2^224)*2^224/((40-m:ℕ):ℝ)| ≤ 1.6 := by
      rw [←sub_div,abs_div,abs_of_pos (by linarith : (0:ℝ) < ((40-m:ℕ):ℝ))]
      exact (div_le_self (abs_nonneg _) hk1).trans (h1.trans (by norm_num))
    rw [abs_le] at h4 ⊢
    have e5 : (1-x*((b:ℝ)/2^224)/((40-m:ℕ):ℝ))*2^224 = 2^224-x*((b:ℝ)/2^224)*2^224/((40-m:ℕ):ℝ) := by ring
    rw [e5]
    constructor <;> linarith [h4.1,h4.2,h2.1,h2.2]
theorem sqs_err {h : ℕ} {x : ℝ} {n : ℕ} (hh : h ≤ 2^224) (hx : 0 ≤ x) (he : |(h:ℝ)-Real.exp (-x)*2^224| ≤ (n:ℝ)) (m : ℕ) :
    sqs h m ≤ 2^224 ∧ |(sqs h m:ℝ)-Real.exp (-(x*2^m))*2^224| ≤ ((n:ℝ)+1)*2^m-1 := by
  induction m with
  | zero => exact ⟨hh,by simpa [sqs] using he⟩
  | succ m ih =>
    obtain ⟨h1,h2⟩ := ih
    have h3 : (sqs h m:ℝ) ≤ 1*2^224 := by rw [one_mul];exact_mod_cast h1
    refine ⟨?_,?_⟩
    · rw [sqs,mu_eq]
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul h1 h1)
    · have h4 := mu_err h2 h2 (X:=1) (by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by have : 0 ≤ x*2^m := by positivity
                                          linarith)) h3
      rw [←Real.exp_add,show -(x*2^m)+-(x*2^m) = -(x*2^(m+1)) by ring] at h4
      refine h4.trans (le_of_eq (by ring))
theorem expo_err {a : ℕ} {z e : ℝ} (hz : 0 ≤ z) (ha : |(a:ℝ)-z*2^224| ≤ e) (hb : (a:ℝ) ≤ 51*2^224) :
    expo a ≤ 2^224 ∧ |(expo a:ℝ)-Real.exp (-z)*2^224| ≤ e+1600 := by
  have hf := fdiv a (b:=2^8) (by norm_num)
  set b := a/2^8
  norm_num at hf
  have hb' : (b:ℝ) ≤ 0.2*2^224 := by linarith [hf.2]
  have h1 := ho_err hb' 40 le_rfl
  rw [Nat.sub_self,Ex_zero] at h1
  have hx0 : 0 ≤ (b:ℝ)/2^224 := by positivity
  have hx1 : (b:ℝ)/2^224 ≤ 0.2 := (div_le_iff₀ (by positivity)).mpr hb'
  have h2 := Real.exp_bound (x:=-((b:ℝ)/2^224)) (by rw [abs_neg,abs_of_nonneg hx0];linarith) (n:=41) (by norm_num)
  rw [abs_neg,abs_of_nonneg hx0] at h2
  have h3 : ((b:ℝ)/2^224)^41*((41:ℕ).succ/((41:ℕ).factorial*(41:ℕ)):ℝ) ≤ 1/2^224 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 41) (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h4 : |(ho b 40:ℝ)-Real.exp (-((b:ℝ)/2^224))*2^224| ≤ ((4:ℕ):ℝ) := by
    have h5 := abs_le.mp (h2.trans h3)
    have h6 := mul_le_mul_of_nonneg_right h5.1 (by positivity : (0:ℝ) ≤ 2^224)
    have h7 := mul_le_mul_of_nonneg_right h5.2 (by positivity : (0:ℝ) ≤ 2^224)
    have e1 : 1/(2:ℝ)^224*2^224 = 1 := by rw [div_mul_cancel₀ _ (by positivity)]
    have e2 : -(1/(2:ℝ)^224)*2^224 = -1 := by rw [neg_mul,e1]
    rw [e1] at h7
    rw [e2] at h6
    rw [abs_le] at h1 ⊢
    push_cast
    constructor <;> linarith [h1.1,h1.2]
  obtain ⟨k1,k2⟩ := sqs_err (ho_le b 40) hx0 h4 8
  rw [expo_eq]
  refine ⟨k1,?_⟩
  have h8 : |Real.exp (-((b:ℝ)/2^224*2^8))-Real.exp (-z)| * 2^224 ≤ e+257 := by
    have hl : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |Real.exp (-u)-Real.exp (-v)| ≤ |u-v| := by
      have : ∀ u v : ℝ, 0 ≤ u → u ≤ v → |Real.exp (-u)-Real.exp (-v)| ≤ |u-v| := by
        intro u v hu huv
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),abs_sub_comm,abs_of_nonneg (by linarith)]
        have e : Real.exp (-v) = Real.exp (-u)*Real.exp (-(v-u)) := by rw [←Real.exp_add];congr 1;ring
        have h1 := Real.add_one_le_exp (-(v-u))
        have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h3 := Real.exp_pos (-u)
        rw [e]
        have : Real.exp (-u)*(1-Real.exp (-(v-u))) ≤ 1*(v-u) := mul_le_mul h2 (by linarith) (by linarith [Real.exp_le_one_iff.mpr (by linarith : -(v-u) ≤ 0)]) (by norm_num)
        linarith
      intro u v hu hv
      rcases le_total u v with h|h
      · exact this u v hu h
      · rw [abs_sub_comm,abs_sub_comm u v]
        exact this v u hv h
    refine (mul_le_mul_of_nonneg_right (hl _ _ (by positivity) hz) (by positivity)).trans ?_
    rw [←abs_of_pos (by positivity : (0:ℝ) < 2^224),←abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^224),sub_mul,mul_right_comm,div_mul_cancel₀ _ (by positivity)]
    rw [abs_le] at ha ⊢
    norm_num at ha ⊢
    constructor <;> linarith [hf.1,hf.2,ha.1,ha.2]
  rw [abs_le] at k2 ⊢
  rw [←abs_of_pos (by positivity : (0:ℝ) < 2^224),←abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^224),abs_le,sub_mul] at h8
  change _ ≤ (sqs (ho b 40) 8:ℝ)-_ ∧ (sqs (ho b 40) 8:ℝ)-_ ≤ _
  generalize (sqs (ho b 40) 8:ℝ) = S at *
  norm_num at k2 h8 ⊢
  constructor <;> linarith [k2.1,k2.2,h8.1,h8.2]
end Bp
end

/- Source module: BpNode -/
@[expose] public section

/-! Contribution of one node to the packed sums. Errors in units of `2^-224`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem G_even (c t : ℝ) : G c (-t) = G c t := by rw [G,G,neg_sq]
theorem G_pos {c : ℝ} (hc : CC c) (t : ℝ) : 0 < G c t := mul_pos hc.1 (Real.exp_pos _)
theorem G_le {c : ℝ} (hc : CC c) (t : ℝ) : G c t ≤ 0.4 := by
  rw [G]
  refine (mul_le_mul hc.2.1 (Real.exp_le_one_iff.mpr (by have := sq_nonneg t;linarith)) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
theorem G_lip {c : ℝ} (hc : CC c) (a b : ℝ) : |G c a-G c b| ≤ 0.4*|a-b| := by
  have h (x : ℝ) : HasDerivAt (fun t => Real.exp (-(t^2/2))) (Real.exp (-(x^2/2))*(-x)) x := by
    have h1 : HasDerivAt (fun t : ℝ => -(t^2/2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1
      norm_num
    exact h1.exp
  have h2 : ∀ x : ℝ, ‖Real.exp (-(x^2/2))*(-x)‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    have := Real.add_one_le_exp (x^2/2)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
  have h3 := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun t => Real.exp (-(t^2/2)))
    (fun x _ => (h x).hasDerivWithinAt) (fun x _ => h2 x) (Set.mem_univ b) (Set.mem_univ a)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at h3
  rw [G,G,←mul_sub,abs_mul,abs_of_pos hc.1]
  exact mul_le_mul hc.2.1 h3 (abs_nonneg _) (by norm_num)
theorem G_mul (c t d : ℝ) : Real.exp (-(d^2/2))*(G c t*Real.exp (t*d)) = G c (t-d) := by
  rw [G,G,mul_assoc c,mul_left_comm,←Real.exp_add,←Real.exp_add]
  congr 2
  ring
theorem S0_err {c : ℝ} (hc : CC c) : |(S0:ℝ)-c/5*2^224| ≤ 2 ∧ S0 ≤ 2^224 := by
  have h1 : S0 = F0/2^40/5 := by decide +kernel
  have h2 := fdiv F0 (b:=2^40) (by norm_num)
  have h3 := fdiv (F0/2^40) (b:=5) (by norm_num)
  have h4 := abs_le.mp hc.2.2.2
  rw [←h1] at h3
  refine ⟨?_,by decide +kernel⟩
  rw [abs_le]
  norm_num at h2 h3 h4 ⊢
  constructor <;> linarith [h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
theorem abs_diff {a b : ℕ} {x y e f : ℝ} (ha : |(a:ℝ)-x| ≤ e) (hb : |(b:ℝ)-y| ≤ f) : |((a-b+(b-a):ℕ):ℝ)-(|x-y|)| ≤ e+f := by
  have h : ((a-b+(b-a):ℕ):ℝ) = |(a:ℝ)-b| := by
    rcases le_total b a with h|h
    · have h' : (b:ℝ) ≤ a := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (by linarith)]
    · have h' : (a:ℝ) ≤ b := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by linarith),neg_sub]
  rw [h]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have : (a:ℝ)-b-(x-y) = (a-x)-(b-y) := by ring
  rw [this]
  exact (abs_sub _ _).trans (add_le_add ha hb)
/-- the real weight -/
noncomputable def wR (c X l k : ℝ) : ℝ := k*l*(c/5)*Real.exp (-(X^2/50))
theorem c64_real : (c64:ℝ) = 64*2^224 := by
  rw [show c64 = 64*2^224 by decide +kernel,Nat.cast_mul,castQ]
  norm_num
theorem wei_err {c X l k : ℝ} (hc : CC c) {x L q : ℕ} (hX : |X| ≤ 50) (hl0 : 0 ≤ l) (hl : l ≤ 10) (hk0 : 0 ≤ k) (hk : k ≤ 1.01)
    (hx : |(x:ℝ)-(X+64)*2^224| ≤ 2000) (hL : |(L:ℝ)-l*2^224| ≤ 3) (hq : |(q:ℝ)-k*2^224| ≤ 2) :
    |(wei x L q:ℝ)-wR c X l k*2^224| ≤ 5000 := by
  have hc64 : |(c64:ℝ)-64*2^224| ≤ 0 := by rw [c64_real,sub_self,abs_zero]
  have h1 := abs_diff hx hc64
  have e1 : |(X+64)*2^224-64*2^224| = |X| * (2:ℝ)^224 := by
    rw [show (X+64)*2^224-64*2^224 = X*(2:ℝ)^224 by ring,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^224)]
  rw [e1] at h1
  set z := x-c64+(c64-x) with hz
  have hz' : (z:ℝ) ≤ 50.1*2^224 := by
    have := (abs_le.mp h1).2
    have h2 := mul_le_mul_of_nonneg_right hX (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have h2 := mu_err h1 h1 (X:=50) (by rwa [abs_abs]) hz'
  have hd := fdiv (mu z z) (b:=50) (by norm_num)
  have e2 : |X| * |X| = X^2 := by rw [←sq,sq_abs]
  rw [e2] at h2
  have h3 : |((mu z z/50:ℕ):ℝ)-X^2/50*2^224| ≤ 4010 := by
    rw [abs_le] at h2 ⊢
    norm_num at h2 hd ⊢
    constructor <;> linarith [h2.1,h2.2,hd.1,hd.2]
  have hX2 : X^2/50 ≤ 50 := by
    rw [←sq_abs X]
    have := pow_le_pow_left₀ (abs_nonneg X) hX 2
    linarith
  have h4 : ((mu z z/50:ℕ):ℝ) ≤ 51*2^224 := by
    have := (abs_le.mp h3).2
    have h5 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  obtain ⟨k1,k2⟩ := expo_err (by positivity) h3 h4
  have hE0 := Real.exp_pos (-(X^2/50))
  have hE1 : Real.exp (-(X^2/50)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h6 := mu_err (S0_err hc).1 k2 (X:=0.08) (Y:=1) (by rw [abs_of_pos (by linarith [hc.1])];linarith [hc.2.1]) (by rw [one_mul];exact_mod_cast k1)
  have hL' : (L:ℝ) ≤ 10.1*2^224 := by
    have := (abs_le.mp hL).2
    have h5 := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have hq' : (q:ℝ) ≤ 1.02*2^224 := by
    have := (abs_le.mp hq).2
    have h5 := mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have hc5 : c/5*Real.exp (-(X^2/50)) ≤ 0.08 := (mul_le_mul (by linarith [hc.2.1] : c/5 ≤ 0.08) hE1 hE0.le (by norm_num)).trans (by norm_num)
  have hc50 : 0 ≤ c/5*Real.exp (-(X^2/50)) := by have := hc.1;positivity
  have h7 := mu_err h6 hL (X:=0.08) (by rwa [abs_of_nonneg hc50]) hL'
  have h8 := mu_err h7 hq (X:=0.8) (by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hc5 hl hl0 (by norm_num)).trans (by norm_num)) hq'
  have e3 : wR c X l k = c/5*Real.exp (-(X^2/50))*l*k := by rw [wR];ring
  have e4 : wei x L q = mu (mu (mu S0 (expo (mu z z/50))) L) q := rfl
  rw [e3,e4]
  refine h8.trans ?_
  norm_num
/-- `∑ tau * dp`: a table entry times the powers of a shift -/
noncomputable def Kh (j d : ℕ) : ℕ := ∑ r ∈ range 52, tau j r*dp d r
theorem Kh_err {c : ℝ} (hc : CC c) (j : ℕ) {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) :
    |(Kh j d:ℝ)/2^224-G c (j/135)*Real.exp (j/135*(d/2^224))*2^224| ≤ 3e-32*(G c (j/135)*Real.exp (j/135*(d/2^224))*2^224)+15400 := by
  have hdn : d ≤ 2^224 := by
    have : (d:ℝ) ≤ 2^224 := hd.trans (by norm_num)
    exact_mod_cast this
  have h := ker_real hc j (d:=(d:ℝ)/2^224) (by positivity) ((div_le_iff₀ (by positivity)).mpr hd)
  have h2 : |(Kh j d:ℝ)/2^224-∑ r ∈ range 52, (tau j r:ℝ)*((d:ℝ)/2^224)^r| ≤ 1400 := by
    rw [Kh,Nat.cast_sum,sum_div,←sum_sub_distrib]
    have hs : ∀ r ∈ range 52, |((tau j r*dp d r:ℕ):ℝ)/2^224-tau j r*((d:ℝ)/2^224)^r| ≤ (r:ℝ) := by
      intro r _
      have h3 := dp_err hdn r
      have h4 : (tau j r:ℝ) ≤ 2^224 := by exact_mod_cast (tau_lt hc j r).le
      have e : ((tau j r*dp d r:ℕ):ℝ)/2^224-tau j r*((d:ℝ)/2^224)^r = (tau j r:ℝ)/2^224*(dp d r-((d:ℝ)/2^224)^r*2^224) := by
        push_cast
        field_simp
        (try ring)
      rw [e,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (tau j r:ℝ)/2^224)]
      refine (mul_le_mul ((div_le_one (by positivity)).mpr h4) (?_ : _ ≤ (r:ℝ)) (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
      rw [abs_le]
      constructor <;> linarith [h3.1,h3.2,Nat.cast_nonneg (α:=ℝ) r]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hs).trans ?_)
    norm_num [sum_range_succ]
  rw [abs_le] at h h2 ⊢
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]
theorem node_err {c X l k : ℝ} (hc : CC c) {x L q d : ℕ} (hX : |X| ≤ 50) (hl0 : 0 ≤ l) (hl : l ≤ 10) (hk0 : 0 ≤ k) (hk : k ≤ 1.01)
    (hx : |(x:ℝ)-(X+64)*2^224| ≤ 2000) (hL : |(L:ℝ)-l*2^224| ≤ 3) (hq : |(q:ℝ)-k*2^224| ≤ 2)
    (hd : (d:ℝ) ≤ 0.35*2^224) (hw : wR c X l k ≤ 1) (j : ℕ) {v : ℝ} (hv : |(j:ℝ)/135-d/2^224-v| ≤ 20001/2^224) :
    |(mu (wei x L q) (bex (dvec 52 d one 0)):ℝ)*Kh j d/2^224/2^224-wR c X l k*G c v*2^224| ≤ 4e-32*(wR c X l k*G c v*2^224)+30000 := by
  have h1 := wei_err hc hX hl0 hl hk0 hk hx hL hq
  have h2 := bex_err hd
  have h3 := Kh_err hc j hd
  set w := wR c X l k with hwdef
  have hw0 : 0 ≤ w := by
    rw [hwdef,wR]
    have := hc.1
    have := Real.exp_pos (-(X^2/50))
    positivity
  set δ := (d:ℝ)/2^224 with hδ
  set b := Real.exp (-(δ^2/2)) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  set K := G c (j/135)*Real.exp (j/135*δ) with hK
  have hK0 : 0 ≤ K := mul_nonneg (G_pos hc _).le (Real.exp_pos _).le
  have hbK : b*K = G c (j/135-δ) := G_mul _ _ _
  have hδ1 : δ ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hδ0 : 0 ≤ δ := by positivity
  have hb9 : 0.9 ≤ b := by
    have := Real.add_one_le_exp (-(δ^2/2))
    nlinarith
  have hK1 : K ≤ 0.45 := by
    have := G_le hc (j/135-δ)
    rw [←hbK] at this
    nlinarith
  have hY : (bex (dvec 52 d one 0):ℝ) ≤ 1.01*2^224 := by
    have := (abs_le.mp h2).2
    linarith
  have h4 := mu_err h1 h2 (X:=w) (by rw [abs_of_nonneg hw0]) hY
  set B := (mu (wei x L q) (bex (dvec 52 d one 0)):ℝ)
  have h5 : |B-w*b*2^224| ≤ 1e-55*(w*b*2^224)+10800 := by
    refine h4.trans ?_
    have := mul_le_mul_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 5600)
    linarith
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hwb : w*b ≤ 1 := (mul_le_mul hw hb1 hb0.le (by norm_num)).trans (by norm_num)
  have hwb0 : 0 ≤ w*b := by positivity
  have hB1 : B ≤ 1.01*2^224 := by
    have := (abs_le.mp h5).2
    linarith
  -- the product
  have h6 : B*Kh j d/2^224/2^224-w*(b*K)*2^224 = B/2^224*(Kh j d/2^224-K*2^224)+(B-w*b*2^224)*K := by
    field_simp
    (try ring)
  have hB2 : 0 ≤ B/2^224 := by positivity
  have hB3 : B/2^224 ≤ 1.01 := (div_le_iff₀ (by positivity)).mpr hB1
  have h7 : |B/2^224*(Kh j d/2^224-K*2^224)| ≤ 3e-32*(w*(b*K)*2^224)+16000 := by
    rw [abs_mul,abs_of_nonneg hB2]
    refine (mul_le_mul_of_nonneg_left h3 hB2).trans ?_
    have e : B/2^224*(3e-32*(K*2^224)+15400) = 3e-32*(B*K)+15400*(B/2^224) := by
      field_simp
      (try ring)
    rw [e]
    have h8 := mul_le_mul_of_nonneg_right (abs_le.mp h5).2 hK0
    have h9 : (1e-55*(w*b*2^224)+10800)*K ≤ (1e-55*(1*2^224)+10800)*0.45 := by
      refine mul_le_mul ?_ hK1 hK0 (by positivity)
      have := mul_le_mul_of_nonneg_right hwb (by positivity : (0:ℝ) ≤ 2^224)
      linarith
    norm_num at h8 h9 ⊢
    linarith
  have h8 : |(B-w*b*2^224)*K| ≤ 1e-55*(w*(b*K)*2^224)+4900 := by
    rw [abs_mul,abs_of_nonneg hK0]
    refine (mul_le_mul_of_nonneg_right h5 hK0).trans ?_
    linarith
  have h9 := abs_add_le (B/2^224*(Kh j d/2^224-K*2^224)) ((B-w*b*2^224)*K)
  rw [←h6,hbK] at h9
  rw [hbK] at h7 h8
  have h10 := (G_lip hc (j/135-δ) v).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have h11 : |w*G c (j/135-δ)*2^224-w*G c v*2^224| ≤ 8001 := by
    rw [show w*G c (j/135-δ)*2^224-w*G c v*2^224 = w*(G c (j/135-δ)-G c v)*2^224 by ring,abs_mul,abs_mul,abs_of_nonneg hw0,
      abs_of_pos (by positivity : (0:ℝ) < 2^224)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hw h10 (abs_nonneg _) (by norm_num)) (by positivity)).trans ?_
    norm_num
  generalize B*Kh j d/2^224/2^224 = V at *
  have hp1 : 0 ≤ w*G c v*2^224 := by have := (G_pos hc v).le;positivity
  have h12 := h9.trans (add_le_add h7 h8)
  generalize w*G c (j/135-δ)*2^224 = P at *
  generalize w*G c v*2^224 = Q at *
  rw [abs_le] at h11 h12 ⊢
  constructor <;> linarith [h11.1,h11.2,h12.1,h12.2]
end Bp
end

/- Source module: BpRec -/
@[expose] public section

/-! The packed sums of all cells at one lattice point and the receiver. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-! ### Integers -/
noncomputable def md (be d : ℕ → ℕ) (r : ℕ) : ℕ := (∑ j ∈ range 48, be j*dp (d j) r)/2^224
theorem Xb_eq : Xb = 2^512 := rfl
theorem mP_eq : mP = vs 52 fun _ => 2^512-2^224 := by
  have : mP = rep (2^512-2^224) 52 := by decide +kernel
  rw [this,rep_eq]
theorem md_vs {be d : ℕ → ℕ} (hb : ∀ j < 48, be j ≤ 2^233) (hd : ∀ j < 48, d j ≤ 2^224) :
    fl mP 224 (∑ j ∈ range 48, be j*dvec 52 (d j) one 0) = vs 52 fun r => md be d (51-r) := by
  have h1 : ∑ j ∈ range 48, be j*dvec 52 (d j) one 0 = vs 52 fun r => ∑ j ∈ range 48, be j*dp (d j) (51-r) := by
    rw [←vs_sum]
    exact sum_congr rfl fun j _ => by rw [dvec_eq,vs_mul]
  have h2 : ∀ r < 52, ∑ j ∈ range 48, be j*dp (d j) (51-r) < Xb := by
    intro r _
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ (2^233*2^224) fun j hj => Nat.mul_le_mul (hb j (mem_range.mp hj)) (dp_le (hd j (mem_range.mp hj)) _)) ?_
    rw [card_range,Xb_eq]
    norm_num
  rw [h1,mP_eq]
  refine (fl_vs (n:=52) (n':=52) (b:=224) (h:=512) le_rfl (by norm_num) le_rfl h2).trans (vs_congr fun r hr => ?_)
  have h3 := h2 r hr
  rw [Xb_eq] at h3
  rw [Nat.mod_eq_of_lt h3,md]
theorem md_le {be d : ℕ → ℕ} (hb : ∀ j < 48, be j ≤ 2^233) (hd : ∀ j < 48, d j ≤ 2^224) (r : ℕ) : md be d r ≤ 2^239 := by
  refine Nat.div_le_of_le_mul ((sum_le_card_nsmul _ _ (2^233*2^224) fun j hj => Nat.mul_le_mul (hb j (mem_range.mp hj)) (dp_le (hd j (mem_range.mp hj)) _)).trans ?_)
  rw [card_range]
  norm_num
noncomputable def KD (be d : ℕ → ℕ) (t : ℕ) : ℕ := ∑ r ∈ range 52, tau t r*md be d r
theorem KD_le {c : ℝ} (hc : CC c) {be d : ℕ → ℕ} (hb : ∀ j < 48, be j ≤ 2^233) (hd : ∀ j < 48, d j ≤ 2^224) (t : ℕ) : KD be d t ≤ 2^469 := by
  refine (sum_le_card_nsmul _ _ (2^224*2^239) fun r _ => Nat.mul_le_mul (tau_lt hc t r).le (md_le hb hd r)).trans ?_
  rw [card_range]
  norm_num
set_option maxRecDepth 20000 in
theorem con_eq {c : ℝ} (hc : CC c) {be bu d : ℕ → ℕ} (hb : ∀ j < 48, be j ≤ 2^233) (hb' : ∀ j < 48, bu j ≤ 2^233) (hd : ∀ j < 48, d j ≤ 2^224) (t : ℕ) :
    con table (pk2 (∑ j ∈ range 48, be j*dvec 52 (d j) one 0) (∑ j ∈ range 48, bu j*dvec 52 (d j) one 0)) t = KD be d t*Xb^51+KD bu d t*Xb^103 := by
  have hs : (2:ℕ)^26624 = Xb^52 := by rw [Xb_pow]
  unfold con pk2
  rw [table_get,md_vs hb hd,md_vs hb' hd,shl,addE,hs,mul_comm (vs 52 _) (Xb^52)]
  refine dot2_eq (A:=2^224) (B:=2^239) ?_ (fun r _ => (tau_lt hc t r).le) (fun r _ => md_le hb hd r) (fun r _ => md_le hb' hd r)
  rw [Xb_eq]
  norm_num
theorem m1_eq : m1 = 2^512-1 := by decide +kernel
theorem quo_eq {D N : ℕ} (hD : D < Xb) : quo (D*Xb^51+N*Xb^103) = N*2^96/D := by
  have h1 : (2:ℕ)^52736 = Xb^103 := by rw [Xb_pow]
  have h2 : (2:ℕ)^26112 = Xb^51 := by rw [Xb_pow]
  have h3 : D*Xb^51+N*Xb^103 = (D+Xb*(N*Xb^51))*Xb^51 := by ring
  have h4 : (D*Xb^51+N*Xb^103)/Xb^103 = N := by
    rw [Nat.add_mul_div_right _ _ (pow_pos Xb_pos _),Nat.div_eq_of_lt,zero_add]
    calc D*Xb^51 < Xb*Xb^51 := Nat.mul_lt_mul_of_pos_right hD (pow_pos Xb_pos _)
      _ = Xb^52 := by ring
      _ ≤ _ := Nat.pow_le_pow_right Xb_pos (by norm_num)
  rw [quo,shl,shr,shr,h1,h2,h4,h3,Nat.mul_div_cancel _ (pow_pos Xb_pos _),divE]
  congr 1
  change (D+Xb*(N*Xb^51))&&&m1 = D
  rw [m1_eq,Nat.and_two_pow_sub_one_eq_mod,←Xb_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hD]
/-! ### One cell against the real sums -/
theorem KD_real {c : ℝ} (hc : CC c) (be d : ℕ → ℕ) (t : ℕ) :
    |(KD be d t:ℝ)/2^224-∑ j ∈ range 48, (be j:ℝ)*Kh t (d j)/2^224/2^224| ≤ 52 := by
  have e1 : ∑ j ∈ range 48, (be j:ℝ)*Kh t (d j)/2^224/2^224 = ∑ r ∈ range 52, (tau t r:ℝ)/2^224*(((∑ j ∈ range 48, be j*dp (d j) r:ℕ):ℝ)/2^224) := by
    have e2 (j : ℕ) : (be j:ℝ)*Kh t (d j)/2^224/2^224 = ∑ r ∈ range 52, (tau t r:ℝ)/2^224*((be j:ℝ)*dp (d j) r/2^224) := by
      rw [Kh,Nat.cast_sum,mul_sum,sum_div,sum_div]
      refine sum_congr rfl fun r _ => ?_
      push_cast
      ring
    rw [sum_congr rfl fun j _ => e2 j,sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [←mul_sum,Nat.cast_sum,sum_div]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [e1,KD,Nat.cast_sum,sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun r _ => ?_).trans (by simp))
  have h := fdiv (∑ j ∈ range 48, be j*dp (d j) r) (b:=2^224) (by positivity)
  rw [castQ] at h
  have ht : (tau t r:ℝ) ≤ 2^224 := by exact_mod_cast (tau_lt hc t r).le
  have e : ((tau t r*md be d r:ℕ):ℝ)/2^224-(tau t r:ℝ)/2^224*(((∑ j ∈ range 48, be j*dp (d j) r:ℕ):ℝ)/2^224) =
      (tau t r:ℝ)/2^224*(((md be d r:ℕ):ℝ)-((∑ j ∈ range 48, be j*dp (d j) r:ℕ):ℝ)/2^224) := by
    rw [Nat.cast_mul]
    ring
  rw [e,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (tau t r:ℝ)/2^224)]
  refine (mul_le_mul ((div_le_one (by positivity)).mpr ht) (?_ : _ ≤ (1:ℝ)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [md,abs_le]
  constructor <;> linarith [h.1,h.2]
theorem Kh_le {c : ℝ} (hc : CC c) (t : ℕ) {d : ℕ} (hd : d ≤ 2^224) : (Kh t d:ℝ)/2^224/2^224 ≤ 52 := by
  have : Kh t d ≤ 52*(2^224*2^224) := by
    refine (sum_le_card_nsmul _ _ (2^224*2^224) fun r _ => Nat.mul_le_mul (tau_lt hc t r).le (dp_le hd r)).trans ?_
    rw [card_range,smul_eq_mul]
  have h : (Kh t d:ℝ) ≤ 52*(2^224*2^224) := by exact_mod_cast this
  rw [div_div,div_le_iff₀ (by positivity)]
  exact h
theorem sum48 {W f g : ℕ → ℝ} {η E S : ℝ} (hh : ∀ j < 48, |f j-g j*S| ≤ η*(W j*S)+E) :
    |(∑ j ∈ range 48, f j)-(∑ j ∈ range 48, g j)*S| ≤ η*((∑ j ∈ range 48, W j)*S)+48*E := by
  rw [sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => hh j (mem_range.mp hj)).trans (le_of_eq ?_))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_mul,mul_sum]
  norm_num
theorem mom_step {S V M u w y K : ℝ} (hS : 0 < S) (hV : |V-w*S| ≤ 4e-32*(w*S)+30000) (u0 : 0 ≤ u/S) (u1 : u/S ≤ 110) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hy : |u-y*S| ≤ 20000) (hK : |M-V*(u/S)| ≤ K) : |M-w*y*S| ≤ 110*4e-32*(w*S)+(110*30000+20000+K) := by
  have a6 : |(V-w*S)*(u/S)| ≤ (4e-32*(w*S)+30000)*110 := by
    rw [abs_mul,abs_of_nonneg u0]
    exact mul_le_mul hV u1 u0 ((abs_nonneg _).trans hV)
  have a7 : |w*(u-y*S)| ≤ 1*20000 := by
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_mul hw1 hy (abs_nonneg _) (by norm_num)
  have e : M-w*y*S = (M-V*(u/S))+(V-w*S)*(u/S)+w*(u-y*S) := by
    field_simp
    (try ring)
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add hK a6) a7).trans (le_of_eq ?_))
  ring
theorem mu_step' {b u : ℕ} {K S : ℝ} (hS : 0 < S) (h0 : 0 ≤ K) (h1 : K/S/S ≤ 52)
    (h : |(mu b u:ℝ)*(K/S/S)-(b:ℝ)*(K/S/S)*((u:ℝ)/S)| ≤ 52) : |(mu b u:ℝ)*K/S/S-(b:ℝ)*K/S/S*((u:ℝ)/S)| ≤ 52 := by
  have e : (mu b u:ℝ)*K/S/S-(b:ℝ)*K/S/S*((u:ℝ)/S) = (mu b u:ℝ)*(K/S/S)-(b:ℝ)*(K/S/S)*((u:ℝ)/S) := by ring
  rwa [e]
theorem mu_step {b u : ℕ} {K : ℝ} (h0 : 0 ≤ K) (h1 : K ≤ 52) : |(mu b u:ℝ)*K-(b:ℝ)*K*((u:ℝ)/2^224)| ≤ 52 := by
  have a2 := fdiv (b*u) (b:=2^224) (by positivity)
  rw [castQ,←mu_eq,Nat.cast_mul] at a2
  have e : (mu b u:ℝ)*K-(b:ℝ)*K*((u:ℝ)/2^224) = ((mu b u:ℝ)-(b:ℝ)*u/2^224)*K := by ring
  rw [e,abs_mul,abs_of_nonneg h0]
  refine (mul_le_mul (?_ : _ ≤ (1:ℝ)) h1 h0 (by norm_num)).trans (by norm_num)
  rw [abs_le]
  constructor <;> linarith [a2.1,a2.2]
/-- mass and first moment of a cell; `W j`, `Y j`: true weight times kernel, true signal plus 64 -/
theorem cell_err {c : ℝ} (hc : CC c) {be u d : ℕ → ℕ} (hd : ∀ j < 48, d j ≤ 2^224) (hu : ∀ j < 48, (u j:ℝ) ≤ 110*2^224) (t : ℕ) {W Y : ℕ → ℝ}
    (hW : ∀ j < 48, 0 ≤ W j ∧ W j ≤ 1) (huy : ∀ j < 48, |(u j:ℝ)-Y j*2^224| ≤ 20000)
    (h : ∀ j < 48, |(be j:ℝ)*Kh t (d j)/2^224/2^224-W j*2^224| ≤ 4e-32*(W j*2^224)+30000) :
    |(KD be d t:ℝ)/2^224-(∑ j ∈ range 48, W j)*2^224| ≤ 4e-32*((∑ j ∈ range 48, W j)*2^224)+1500000 ∧
    |(KD (fun j => mu (be j) (u j)) d t:ℝ)/2^224-(∑ j ∈ range 48, W j*Y j)*2^224| ≤ 110*(4e-32*((∑ j ∈ range 48, W j)*2^224)+1500000) := by
  constructor
  · have h1 := KD_real hc be d t
    have h2 := sum48 h
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  · have h1 := KD_real hc (fun j => mu (be j) (u j)) d t
    have hh : ∀ j < 48, |(mu (be j) (u j):ℝ)*Kh t (d j)/2^224/2^224-W j*Y j*2^224| ≤ 110*4e-32*(W j*2^224)+(110*30000+20000+52) := by
      intro j hj
      have k0 : (0:ℝ) < 2^224 := by positivity
      have k1 : (0:ℝ) ≤ (u j:ℝ)/2^224 := div_nonneg (Nat.cast_nonneg _) k0.le
      have k2 : (u j:ℝ)/2^224 ≤ 110 := (div_le_iff₀ k0).mpr (hu j hj)
      refine mom_step (S:=2^224) (V:=(be j:ℝ)*Kh t (d j)/2^224/2^224) (M:=(mu (be j) (u j):ℝ)*Kh t (d j)/2^224/2^224) (u:=(u j:ℝ)) (w:=W j) (y:=Y j) (K:=52)
        k0 (h j hj) k1 k2 (hW j hj).1 (hW j hj).2 (huy j hj) ?_
      have a3 := Kh_le (d:=d j) hc t (hd j hj)
      have a4 : (0:ℝ) ≤ (Kh t (d j):ℝ) := Nat.cast_nonneg _
      generalize (Kh t (d j):ℝ) = K at a3 a4 ⊢
      exact mu_step' k0 a4 a3 (mu_step (div_nonneg (div_nonneg a4 k0.le) k0.le) a3)
    have h2 := sum48 hh
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
/-- the quotient -/
theorem quot_err {A B : ℕ} {a b h E : ℝ} (hA : |(A:ℝ)/2^224-a| ≤ 4e-32*a+E) (hB : |(B:ℝ)/2^224-b| ≤ 110*(4e-32*a+E)) (hh : b = h*a)
    (h0 : 0 ≤ h) (h1 : h ≤ 109) (hE : 0 ≤ E) (ha : 1000*E ≤ a) (ha0 : 0 < a) :
    |((B*2^96/A:ℕ):ℝ)/2^96-h| ≤ 1/2^96+440*(4e-32+E/a) := by
  have hA' := abs_le.mp hA
  have hA1 : a/2 ≤ (A:ℝ)/2^224 := by linarith
  have hAp : 0 < (A:ℝ)/2^224 := by linarith
  have hAn : 0 < A := by
    rcases Nat.eq_zero_or_pos A with hz|hz
    · rw [hz] at hAp;norm_num at hAp
    · exact hz
  have h2 := fdiv (B*2^96) hAn
  have e1 : ((B*2^96:ℕ):ℝ)/A = (B:ℝ)/2^224/((A:ℝ)/2^224)*2^96 := by
    rw [Nat.cast_mul,castQ]
    field_simp
  rw [e1] at h2
  set P := (A:ℝ)/2^224
  set Q := (B:ℝ)/2^224
  have h3 : |Q/P-h| ≤ 440*(4e-32+E/a) := by
    have e : Q/P-h = ((Q-b)-h*(P-a))/P := by
      rw [hh]
      field_simp
      (try ring)
    rw [e,abs_div,abs_of_pos hAp,div_le_iff₀ hAp]
    have h4 : |h*(P-a)| ≤ 110*(4e-32*a+E) := by
      rw [abs_mul,abs_of_nonneg h0]
      exact mul_le_mul (by linarith) hA (abs_nonneg _) (by norm_num)
    refine (abs_sub _ _).trans ((add_le_add hB h4).trans ?_)
    have h5 : 440*(4e-32+E/a)*(a/2) = 110*(4e-32*a+E)+110*(4e-32*a+E) := by
      field_simp
      (try ring)
    rw [←h5]
    exact mul_le_mul_of_nonneg_left hA1 (by positivity)
  have h6 : |((B*2^96/A:ℕ):ℝ)/2^96-Q/P| ≤ 1/2^96 := by
    rw [abs_le]
    have a1 := div_le_div_of_nonneg_right h2.1 (by positivity : (0:ℝ) ≤ 2^96)
    have a2 := div_le_div_of_nonneg_right h2.2 (by positivity : (0:ℝ) ≤ 2^96)
    rw [mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^96 ≠ 0)] at a2
    rw [sub_div,mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^96 ≠ 0)] at a1
    constructor
    · linarith
    · have : (0:ℝ) ≤ 1/2^96 := by positivity
      linarith
  have := abs_add_le (((B*2^96/A:ℕ):ℝ)/2^96-Q/P) (Q/P-h)
  rw [sub_add_sub_cancel] at this
  linarith
end Bp
end

/- Source module: BpRow -/
@[expose] public section

/-! One side of a row: the packed sums over the table against the real sums. Real errors. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
def t2 (j r : ℕ) : ℕ := tau j r/2^116
noncomputable def kap (c : ℝ) (j : ℕ) (δ : ℝ) : ℝ := G c (j/135)*Real.exp (j/135*δ)
theorem Ex_tail {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 6) (n m : ℕ) (hm : 31 ≤ m) : Ex x m n ≤ 1.25 := by
  induction n generalizing m with
  | zero => rw [Ex];norm_num
  | succ n ih =>
    have h1 := ih (m+1) (by omega)
    have h2 : (31:ℝ) ≤ m := by exact_mod_cast hm
    have h3 : x/(m+1) ≤ 0.1875 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [Ex]
    have := mul_le_mul h3 h1 (Ex_nonneg hx _ _) (by norm_num)
    linarith
theorem gauss_pow (t : ℝ) : Real.exp (-(t^2/2))*t^32 ≤ 2^16*(16:ℕ).factorial := by
  have h0 : (0:ℝ) ≤ t^2/2 := by positivity
  have h1 : (t^2/2)^16/(16:ℕ).factorial ≤ Real.exp (t^2/2) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg h0 17)
    exact single_le_sum (f:=fun s => (t^2/2)^s/s.factorial) (fun s _ => by positivity) (by norm_num : 16 ∈ range 17)
  rw [div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have e : t^32 = 2^16*(t^2/2)^16 := by ring
  rw [e]
  nlinarith
theorem dp_unit {d : ℕ} (hd : d ≤ 2^224) (r : ℕ) : (dp d r:ℝ)/2^224 ≤ ((d:ℝ)/2^224)^r :=
  (div_le_iff₀ (by positivity)).mpr (dp_err hd r).2
theorem geo {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.35) (n : ℕ) : ∑ r ∈ range n, δ^r ≤ 1.55 := by
  rw [geom_sum_eq (x:=δ) (by linarith),show (δ^n-1)/(δ-1) = (1-δ^n)/(1-δ) by rw [←neg_sub,←neg_sub 1 δ,neg_div_neg_eq],div_le_iff₀ (by linarith)]
  have : 0 ≤ δ^n := by positivity
  linarith
theorem small_d {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) : d ≤ 2^224 := by
  have : (d:ℝ) ≤ 2^224 := hd.trans (by norm_num)
  exact_mod_cast this
theorem tail_term {T D S t δ P F F0 : ℝ} {m r : ℕ} (hS : 0 < S) (hP : 0 ≤ P) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hF : 0 < F) (hF0 : 0 < F0)
    (hT : T ≤ P*(t^(m+r)/F)) (hD : D ≤ δ^(m+r)) (hD0 : 0 ≤ D) : T/S*D ≤ P/S*((t*δ)^m/F0)*((t*δ)^r*(F0/F)) := by
  refine (mul_le_mul (div_le_div_of_nonneg_right hT hS.le) hD hD0 (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow,mul_pow,pow_add,pow_add]
  field_simp
  (try ring)
theorem p0_tail {g t δ p : ℝ} (hg0 : 0 ≤ g) (hp : p ≤ g+2/2^224) (hp0 : 0 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 12) (h0 : 0 ≤ δ) (h1 : δ ≤ 0.35)
    (hg : g*t^32 ≤ 0.4*(2^16*(16:ℕ).factorial)) : p*((t*δ)^32/(32:ℕ).factorial) ≤ 6e-33 := by
  have h7 : (t*δ)^32 ≤ t^32*0.35^32 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 _) (by positivity)
  have h9 : t^32 ≤ 12^32 := pow_le_pow_left₀ ht ht' _
  have hf : (0:ℝ) < (32:ℕ).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [←mul_div_assoc,div_le_iff₀ hf]
  have a1 : p*(t*δ)^32 ≤ (g+2/2^224)*(t^32*0.35^32) := mul_le_mul hp h7 (by positivity) (add_nonneg hg0 (by positivity))
  have a2 : (g+2/2^224)*(t^32*0.35^32) = (g*t^32+2/2^224*t^32)*0.35^32 := by ring
  have a3 : (g*t^32+2/2^224*t^32)*0.35^32 ≤ (0.4*(2^16*(16:ℕ).factorial)+2/2^224*12^32)*0.35^32 :=
    mul_le_mul_of_nonneg_right (add_le_add hg (mul_le_mul_of_nonneg_left h9 (by positivity))) (by positivity)
  refine a1.trans (a2.le.trans (a3.trans ?_))
  norm_num [Nat.factorial]
/-- the shortened entry: 32 digits of 108 bits -/
theorem t2_err {c : ℝ} (hc : CC c) {j : ℕ} (hj : j < 1600) {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) :
    |∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224)-kap c j ((d:ℝ)/2^224)| ≤ 2.7e-32 := by
  have hdn := small_d hd
  set δ := (d:ℝ)/2^224 with hδ
  have hδ1 : δ ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hδ0 : 0 ≤ δ := by positivity
  have hs : (0:ℝ) < 2^224 := by positivity
  have h1 := Kh_err hc j hd
  have hk0 : 0 ≤ kap c j δ := mul_nonneg (G_pos hc _).le (Real.exp_pos _).le
  have hk1 : kap c j δ ≤ 0.45 := by
    have h2 := G_mul c (j/135) δ
    have h3 := G_le hc (j/135-δ)
    rw [←h2] at h3
    have h4 := Real.add_one_le_exp (-(δ^2/2))
    have h5 : 0.9 ≤ Real.exp (-(δ^2/2)) := by nlinarith
    rw [kap] at hk0 ⊢
    nlinarith
  have a1 : |(Kh j d:ℝ)/2^224/2^224-kap c j δ| ≤ 1.36e-32 := by
    have e : (Kh j d:ℝ)/2^224/2^224-kap c j δ = ((Kh j d:ℝ)/2^224-kap c j δ*2^224)/2^224 := by
      rw [sub_div,mul_div_cancel_right₀ _ hs.ne']
    rw [e,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    refine h1.trans ?_
    change 3e-32*(kap c j δ*2^224)+15400 ≤ _
    have := mul_le_mul_of_nonneg_right hk1 hs.le
    norm_num at this ⊢
    linarith
  have e0 : tau j 0 = (phiS j).1/2^40 := by rw [tau,if_pos (by omega),pr]
  have ht : (0:ℝ) ≤ (j:ℝ)/135 := by positivity
  have ht' : (j:ℝ)/135 ≤ 12 := by
    have : (j:ℝ) ≤ 1600 := by exact_mod_cast hj.le
    linarith
  set x := (j:ℝ)/135*δ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx6 : x ≤ 6 := by nlinarith
  have hsplit : (Kh j d:ℝ)/2^224/2^224 = (∑ r ∈ range 32, (tau j r:ℝ)/2^224*((dp d r:ℝ)/2^224))+∑ r ∈ range 20, (tau j (32+r):ℝ)/2^224*((dp d (32+r):ℝ)/2^224) := by
    rw [←sum_range_add (fun r => (tau j r:ℝ)/2^224*((dp d r:ℝ)/2^224)) 32 20,Kh,Nat.cast_sum,sum_div,sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.cast_mul]
    ring
  have a2 : |∑ r ∈ range 32, (tau j r:ℝ)/2^224*((dp d r:ℝ)/2^224)-∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224)| ≤ 4.8e-33 := by
    rw [←sum_sub_distrib]
    have h2 : ∀ r ∈ range 32, |(tau j r:ℝ)/2^224*((dp d r:ℝ)/2^224)-(t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224)| ≤ 1/2^108*δ^r := by
      intro r _
      have h3 := fdiv (tau j r) (b:=2^116) (by positivity)
      rw [castQ] at h3
      rw [←sub_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (dp d r:ℝ)/2^224)]
      refine mul_le_mul ?_ (dp_unit hdn r) (by positivity) (by positivity)
      have e : (tau j r:ℝ)/2^224-(t2 j r:ℝ)/2^108 = ((tau j r:ℝ)/2^116-((tau j r/2^116:ℕ):ℝ))/2^108 := by
        rw [t2]
        field_simp
        (try ring)
      rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^108)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]
      constructor <;> linarith [h3.1,h3.2]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h2).trans ?_)
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left (geo hδ0 hδ1 32) (by positivity)).trans ?_
    norm_num
  have a3 : ∑ r ∈ range 20, (tau j (32+r):ℝ)/2^224*((dp d (32+r):ℝ)/2^224) ≤ 7.5e-33 := by
    have h2 : ∀ r ∈ range 20, (tau j (32+r):ℝ)/2^224*((dp d (32+r):ℝ)/2^224) ≤ (tau j 0:ℝ)/2^224*(x^32/(32:ℕ).factorial)*(x^r*((32:ℕ).factorial/(32+r).factorial)) := by
      intro r _
      have h3 := pr_le ((phiS j).1/2^40) j (32+r)
      rw [←e0] at h3
      have h4 : (tau j (32+r):ℝ) ≤ tau j 0*(((j:ℝ)/135)^(32+r)/(32+r).factorial) := by
        rw [tau,if_pos (by omega),←e0]
        exact h3
      exact tail_term hs (Nat.cast_nonneg _) ht hδ0 (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)) h4 (dp_unit hdn (32+r)) (div_nonneg (Nat.cast_nonneg _) hs.le)
    refine (sum_le_sum h2).trans ?_
    rw [←mul_sum,←Ex_closed]
    have h3 := Ex_tail hx0 hx6 20 32 (by norm_num)
    have h4 : (tau j 0:ℝ)/2^224*(x^32/(32:ℕ).factorial) ≤ 6e-33 := by
      have h5 := (abs_le.mp (p0_err hc (j:=j) (by omega))).2
      have h6 : (tau j 0:ℝ)/2^224 ≤ G c (j/135)+2/2^224 := by
        rw [div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
        linarith
      have h8 : G c (j/135)*((j:ℝ)/135)^32 ≤ 0.4*(2^16*(16:ℕ).factorial) := by
        rw [G,mul_assoc]
        exact mul_le_mul hc.2.1 (gauss_pow _) (by positivity) (by norm_num)
      exact p0_tail (G_pos hc _).le h6 (div_nonneg (Nat.cast_nonneg _) hs.le) ht ht' hδ0 hδ1 h8
    refine (mul_le_mul h4 h3 (Ex_nonneg hx0 _ _) (by norm_num)).trans (by norm_num)
  have a4 : 0 ≤ ∑ r ∈ range 20, (tau j (32+r):ℝ)/2^224*((dp d (32+r):ℝ)/2^224) :=
    sum_nonneg fun r _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) hs.le) (div_nonneg (Nat.cast_nonneg _) hs.le)
  rw [hsplit] at a1
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
/-- a digit vector of a sum over the table, evaluated at a point -/
noncomputable def dv (A : ℕ → ℕ) (d : ℕ) : ℕ := (∑ r ∈ range 32, A r*dp d r)/2^108
theorem dv_err {c : ℝ} (hc : CC c) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < 1600) {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) (f : ℕ → ℕ) (m : ℕ) {F : ℝ}
    (hF : ∀ j ∈ J, (f j:ℝ)/2^m ≤ F) (hF1 : 1 ≤ F) :
    |(dv (fun r => (∑ j ∈ J, t2 j r*f j)/2^m) d:ℝ)/2^224-∑ j ∈ J, kap c j ((d:ℝ)/2^224)*((f j:ℝ)/2^m)| ≤ 4.4e-29*F := by
  have hdn := small_d hd
  have hs : (0:ℝ) < 2^224 := by positivity
  have hJ' : J.card ≤ 1600 := by
    have : J ⊆ range 1600 := fun j hj => mem_range.mpr (hJ j hj)
    simpa using card_le_card this
  have hJr : (J.card:ℝ) ≤ 1600 := by exact_mod_cast hJ'
  set A : ℕ → ℕ := fun r => (∑ j ∈ J, t2 j r*f j)/2^m with hA
  have a1 : |(dv A d:ℝ)/2^224-∑ r ∈ range 32, (A r:ℝ)/2^108*((dp d r:ℝ)/2^224)| ≤ 1/2^224 := by
    have h := fdiv (∑ r ∈ range 32, A r*dp d r) (b:=2^108) (by positivity)
    rw [castQ] at h
    have e : ∑ r ∈ range 32, (A r:ℝ)/2^108*((dp d r:ℝ)/2^224) = ((∑ r ∈ range 32, A r*dp d r:ℕ):ℝ)/2^108/2^224 := by
      rw [Nat.cast_sum,sum_div,sum_div]
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.cast_mul]
      ring
    rw [e,←sub_div,abs_div,abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    rw [dv,abs_le]
    constructor <;> linarith [h.1,h.2]
  have a2 : |∑ r ∈ range 32, (A r:ℝ)/2^108*((dp d r:ℝ)/2^224)-∑ j ∈ J, (∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224))*((f j:ℝ)/2^m)| ≤ 1e-31 := by
    have e : ∑ j ∈ J, (∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224))*((f j:ℝ)/2^m) =
        ∑ r ∈ range 32, ((∑ j ∈ J, t2 j r*f j:ℕ):ℝ)/2^m/2^108*((dp d r:ℝ)/2^224) := by
      rw [sum_congr rfl fun j _ => sum_mul ..,sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.cast_sum,sum_div,sum_div,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul]
      ring
    rw [e,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1/2^108) fun r _ => ?_).trans (by rw [card_range,nsmul_eq_mul];norm_num))
    have h := fdiv (∑ j ∈ J, t2 j r*f j) (b:=2^m) (by positivity)
    rw [castQ] at h
    have h2 : (dp d r:ℝ)/2^224 ≤ 1 := (div_le_one hs).mpr (by exact_mod_cast dp_le hdn r)
    rw [←sub_mul,←sub_div,abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^108),abs_of_nonneg (by positivity : (0:ℝ) ≤ (dp d r:ℝ)/2^224)]
    refine (mul_le_mul (div_le_div_of_nonneg_right (?_ : _ ≤ (1:ℝ)) (by positivity)) h2 (by positivity) (by positivity)).trans (by rw [mul_one])
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have a3 : |∑ j ∈ J, (∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224))*((f j:ℝ)/2^m)-∑ j ∈ J, kap c j ((d:ℝ)/2^224)*((f j:ℝ)/2^m)| ≤ 1600*(2.7e-32*F) := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2.7e-32*F) fun j hj => ?_).trans ?_)
    · have h0 : (0:ℝ) ≤ (f j:ℝ)/2^m := by positivity
      rw [←sub_mul,abs_mul,abs_of_nonneg h0]
      exact mul_le_mul (t2_err hc (hJ j hj) hd) (hF j hj) h0 (by norm_num)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hJr (by linarith)
  have a4 : (1:ℝ)/2^224 ≤ 1e-60 := by norm_num
  rw [abs_le] at a1 a2 a3 ⊢
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2]
end Bp
end

/- Source module: BpSide -/
@[expose] public section

/-! One side of a row as a real sum over lattice points. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-- `n` at scale `2^224` is `x` up to `e` -/
def Ap (n : ℕ) (x e : ℝ) : Prop := |(n:ℝ)/2^224-x| ≤ e
theorem Ap.mono {n : ℕ} {x e f : ℝ} (h : Ap n x e) (hf : e ≤ f) : Ap n x f := le_trans h hf
theorem Ap.nonneg {n : ℕ} {x e : ℝ} (h : Ap n x e) : 0 ≤ e := (abs_nonneg _).trans h
theorem tiny : (1:ℝ)/2^224 ≤ 1e-60 := by norm_num
theorem Ap.mu {a b : ℕ} {x y e f X Y : ℝ} (ha : Ap a x e) (hb : Ap b y f) (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    Ap (Bp.mu a b) (x*y) (e*(Y+f)+X*f+1e-60) := by
  have hs : (0:ℝ) < 2^224 := by positivity
  have h := fdiv (a*b) (b:=2^224) (by positivity)
  rw [castQ,←mu_eq,Nat.cast_mul] at h
  unfold Ap at *
  set A := (a:ℝ)/2^224
  set B := (b:ℝ)/2^224
  have hB : |B| ≤ Y+f := by
    have := abs_add_le y (B-y)
    rw [add_sub_cancel] at this
    linarith
  have e1 : (a:ℝ)*b/2^224/2^224 = A*B := by simp only [A,B];ring
  have h1 : |(Bp.mu a b:ℝ)/2^224-A*B| ≤ 1/2^224 := by
    rw [←e1,←sub_div,abs_div,abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have h2 : |(A-x)*B| ≤ e*(Y+f) := by
    rw [abs_mul]
    exact mul_le_mul ha hB (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h3 : |x*(B-y)| ≤ X*f := by
    rw [abs_mul]
    exact mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx)
  have e2 : (Bp.mu a b:ℝ)/2^224-x*y = ((Bp.mu a b:ℝ)/2^224-A*B)+(A-x)*B+x*(B-y) := by ring
  rw [e2]
  refine (abs_add_three _ _ _).trans ?_
  linarith [tiny]
theorem Ap.add {a b : ℕ} {x y e f : ℝ} (ha : Ap a x e) (hb : Ap b y f) : Ap (a+b) (x+y) (e+f) := by
  unfold Ap at *
  rw [Nat.cast_add,add_div,show (a:ℝ)/2^224+b/2^224-(x+y) = (a/2^224-x)+(b/2^224-y) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
theorem Ap.two {a : ℕ} {x e : ℝ} (ha : Ap a x e) : Ap (a*2) (2*x) (2*e) := by
  unfold Ap at *
  rw [Nat.cast_mul,show (a:ℝ)*(2:ℕ)/2^224-2*x = 2*(a/2^224-x) by push_cast;ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ha (by norm_num)
theorem Ap.sub {a b : ℕ} {x y e f : ℝ} (ha : Ap a x e) (hb : Ap b y f) (h : y ≤ x) : Ap (a-b) (x-y) (e+f) := by
  unfold Ap at *
  rw [abs_le] at ha hb ⊢
  rcases le_total b a with hh|hh
  · rw [Nat.cast_sub hh,sub_div]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_div]
    have : (a:ℝ)/2^224 ≤ b/2^224 := div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
theorem Ap.div {a q : ℕ} {x e : ℝ} (ha : Ap a x e) (hq : 0 < q) : Ap (a/q) (x/q) (e/q+1e-60) := by
  have hs : (0:ℝ) < 2^224 := by positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h := fdiv a hq
  unfold Ap at *
  have h1 : |((a/q:ℕ):ℝ)/2^224-(a:ℝ)/2^224/q| ≤ 1/2^224 := by
    rw [div_right_comm,←sub_div,abs_div,abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have h2 : |(a:ℝ)/2^224/q-x/q| ≤ e/q := by
    rw [←sub_div,abs_div,abs_of_pos hq']
    exact div_le_div_of_nonneg_right ha hq'.le
  have := abs_add_le (((a/q:ℕ):ℝ)/2^224-(a:ℝ)/2^224/q) ((a:ℝ)/2^224/q-x/q)
  rw [sub_add_sub_cancel] at this
  linarith [tiny]
/-! ### Digits of the six sums -/
def fR (J : Finset ℕ) (m : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ := (∑ j ∈ J, t2 j r*f j)/2^m
theorem vs_ext {n m : ℕ} (h : n ≤ m) (f : ℕ → ℕ) : vs n f = vs m fun r => if r < n then f r else 0 := by
  rw [vs,vs,←sum_subset (range_subset_range.mpr h) fun r _ hr => by rw [if_neg (by simpa using hr),zero_mul]]
  exact sum_congr rfl fun r hr => by rw [if_pos (mem_range.mp hr)]
theorem t2_le {c : ℝ} (hc : CC c) (j r : ℕ) : t2 j r ≤ 2^108 := by
  refine Nat.div_le_of_le_mul ((tau_lt hc j r).le.trans ?_)
  norm_num
theorem ds_eq {A : ℕ → ℕ} (hA : ∀ r < 32, A r ≤ 2^276) {d : ℕ} (hd : d ≤ 2^224) : ds (vs 32 A) (dvec 52 d one 0) = dv A d := by
  rw [ds,vs_ext (by norm_num : 32 ≤ 52),dvec_eq,dot_eq (A:=2^276) (B:=2^224) (by rw [Xb_eq];norm_num) (fun r _ => ?_) (fun r _ => dp_le hd r),shr,dv]
  · refine congrArg (·/2^108) ?_
    rw [show range 52 = range (32+20) by rfl,sum_range_add]
    rw [sum_congr rfl fun r hr => by rw [if_pos (mem_range.mp hr)],sum_eq_zero (s:=range 20) fun r _ => by rw [if_neg (by omega),zero_mul],add_zero]
  · (try dsimp only)
    split
    · next h => exact hA r h
    · exact Nat.zero_le _
theorem fR_le {c : ℝ} (hc : CC c) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < 1600) (m : ℕ) {f : ℕ → ℕ} (hf : ∀ j ∈ J, f j ≤ 2^150) (r : ℕ) : fR J m f r ≤ 2^276 := by
  have hJ' : J.card ≤ 1600 := by
    have : J ⊆ range 1600 := fun j hj => mem_range.mpr (hJ j hj)
    simpa using card_le_card this
  refine (Nat.div_le_self _ _).trans ((sum_le_card_nsmul _ _ (2^108*2^150) fun j hj => Nat.mul_le_mul (t2_le hc j r) (hf j hj)).trans ?_)
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hJ').trans (by norm_num)
theorem fR_ap {c : ℝ} (hc : CC c) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < 1600) {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) (m : ℕ) {f : ℕ → ℕ} (hf : ∀ j ∈ J, f j ≤ 2^150) {F : ℝ}
    (hF : ∀ j ∈ J, (f j:ℝ)/2^m ≤ F) (hF1 : 1 ≤ F) :
    Ap (ds (vs 32 (fR J m f)) (dvec 52 d one 0)) (∑ j ∈ J, kap c j ((d:ℝ)/2^224)*((f j:ℝ)/2^m)) (4.4e-29*F) := by
  rw [ds_eq (fun r _ => fR_le hc hJ m hf r) (small_d hd)]
  exact dv_err hc hJ hd f m hF hF1
noncomputable def SX (J : Finset ℕ) (L : ℕ → ℕ) : S6 :=
  .mk (vs 32 (fR J 0 fun _ => 1)) (vs 32 (fR J 96 L)) (vs 32 (fR J 96 fun j => L j*L j/2^96))
    (vs 32 (fR J 0 fun j => j)) (vs 32 (fR J 96 fun j => j*L j)) (vs 32 (fR J 96 fun j => j*(L j*L j/2^96)))
section
variable {c : ℝ} {J : Finset ℕ} {L : ℕ → ℕ} {d : ℕ}
theorem kap_range (hc : CC c) (j : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.35) : 0 ≤ kap c j δ ∧ kap c j δ ≤ 0.45 := by
  have hk0 : 0 ≤ kap c j δ := mul_nonneg (G_pos hc _).le (Real.exp_pos _).le
  refine ⟨hk0,?_⟩
  have h2 := G_mul c (j/135) δ
  have h3 := G_le hc (j/135-δ)
  rw [←h2] at h3
  have h4 := Real.add_one_le_exp (-(δ^2/2))
  have h5 : 0.9 ≤ Real.exp (-(δ^2/2)) := by nlinarith
  rw [kap] at hk0 ⊢
  nlinarith
theorem ksum (hc : CC c) (hJ : ∀ j ∈ J, j < 1600) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.35) {f : ℕ → ℝ} {F : ℝ} (hf : ∀ j ∈ J, 0 ≤ f j ∧ f j ≤ F) (hF : 0 ≤ F) :
    0 ≤ ∑ j ∈ J, kap c j δ*f j ∧ ∑ j ∈ J, kap c j δ*f j ≤ 720*F := by
  have hJ' : J.card ≤ 1600 := by
    have : J ⊆ range 1600 := fun j hj => mem_range.mpr (hJ j hj)
    simpa using card_le_card this
  have hJr : (J.card:ℝ) ≤ 1600 := by exact_mod_cast hJ'
  refine ⟨sum_nonneg fun j hj => mul_nonneg (kap_range hc j h0 h1).1 (hf j hj).1,?_⟩
  refine (sum_le_card_nsmul _ _ (0.45*F) fun j hj => mul_le_mul (kap_range hc j h0 h1).2 (hf j hj).2 (hf j hj).1 (by norm_num)).trans ?_
  rw [nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right hJr (by positivity : 0 ≤ 0.45*F)
  linarith
/-- the six sums; `h j = L j/2^96` -/
theorem six (hc : CC c) (hJ : ∀ j ∈ J, j < 1600) (hd : (d:ℝ) ≤ 0.35*2^224) (hL : ∀ j ∈ J, L j ≤ 110*2^96) :
    let δ := (d:ℝ)/2^224
    let h : ℕ → ℝ := fun j => (L j:ℝ)/2^96
    let D := dvec 52 d one 0
    Ap (ds (vs 32 (fR J 0 fun _ => 1)) D) (∑ j ∈ J, kap c j δ) 4.4e-29 ∧
    Ap (ds (vs 32 (fR J 96 L)) D) (∑ j ∈ J, kap c j δ*h j) 4.84e-27 ∧
    Ap (ds (vs 32 (fR J 96 fun j => L j*L j/2^96)) D) (∑ j ∈ J, kap c j δ*h j^2) 5.5e-25 ∧
    Ap (ds (vs 32 (fR J 0 fun j => j)) D) (∑ j ∈ J, kap c j δ*j) 7.04e-26 ∧
    Ap (ds (vs 32 (fR J 96 fun j => j*L j)) D) (∑ j ∈ J, kap c j δ*(j*h j)) 7.75e-24 ∧
    Ap (ds (vs 32 (fR J 96 fun j => j*(L j*L j/2^96))) D) (∑ j ∈ J, kap c j δ*(j*h j^2)) 8.7e-22 := by
  intro δ h D
  have hδ1 : δ ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hδ0 : 0 ≤ δ := by positivity
  have p96 : (0:ℝ) < 2^96 := by positivity
  have h1 (j) (hj : j ∈ J) : (L j:ℝ) ≤ 110*2^96 := by exact_mod_cast hL j hj
  have h2 (j) (hj : j ∈ J) : h j ≤ 110 := (div_le_iff₀ p96).mpr (h1 j hj)
  have h20 (j) : 0 ≤ h j := by positivity
  have h3 (j) (hj : j ∈ J) : (j:ℝ) ≤ 1600 := by exact_mod_cast (hJ j hj).le
  -- squares
  have q1 (j) : h j^2-1/2^96 ≤ ((L j*L j/2^96:ℕ):ℝ)/2^96 ∧ ((L j*L j/2^96:ℕ):ℝ)/2^96 ≤ h j^2 := by
    have h4 := fdiv (L j*L j) (b:=2^96) (by positivity)
    rw [castQ,Nat.cast_mul] at h4
    have e : (L j:ℝ)*L j/2^96/2^96 = h j^2 := by simp only [h];ring
    have a1 := div_le_div_of_nonneg_right h4.1 p96.le
    have a2 := div_le_div_of_nonneg_right h4.2 p96.le
    rw [sub_div,e] at a1
    rw [e] at a2
    exact ⟨a1,a2⟩
  have q2 (j) (hj : j ∈ J) : h j^2 ≤ 12100 := by have := pow_le_pow_left₀ (h20 j) (h2 j hj) 2;linarith
  have b2 (j) (hj : j ∈ J) : L j*L j/2^96 ≤ 12100*2^96 := by
    refine Nat.div_le_of_le_mul ((Nat.mul_le_mul (hL j hj) (hL j hj)).trans ?_)
    norm_num
  -- replacing the rounded squares
  have q3 {f g : ℕ → ℝ} {F : ℝ} (hF : 0 ≤ F) (hfg : ∀ j ∈ J, |f j-g j| ≤ F) : |∑ j ∈ J, kap c j δ*f j-∑ j ∈ J, kap c j δ*g j| ≤ 720*F := by
    rw [←sum_sub_distrib]
    have a1 := (ksum hc hJ hδ0 hδ1 (f:=fun j => |f j-g j|) fun j hj => ⟨abs_nonneg _,hfg j hj⟩) hF
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) a1.2)
    refine sum_congr rfl fun j _ => ?_
    rw [←mul_sub,abs_mul,abs_of_nonneg (kap_range hc j hδ0 hδ1).1]
  have fix {n : ℕ} {f g : ℕ → ℝ} {F e E : ℝ} (hF : 0 ≤ F) (hfg : ∀ j ∈ J, |f j-g j| ≤ F) (ha : Ap n (∑ j ∈ J, kap c j δ*f j) e) (hE : e+720*F ≤ E) :
      Ap n (∑ j ∈ J, kap c j δ*g j) E := by
    have := q3 hF hfg
    unfold Ap at *
    have h5 := abs_add_le ((n:ℝ)/2^224-∑ j ∈ J, kap c j δ*f j) (∑ j ∈ J, kap c j δ*f j-∑ j ∈ J, kap c j δ*g j)
    rw [sub_add_sub_cancel] at h5
    linarith
  have zer {f g : ℕ → ℝ} (h : ∀ j ∈ J, f j = g j) : ∀ j ∈ J, |f j-g j| ≤ 0 := fun j hj => by rw [h j hj,sub_self,abs_zero]
  have pw {n : ℕ} (hn : n ≤ 1600*(12100*2^96)) : n ≤ 2^150 := hn.trans (by norm_num)
  have t0 (j) (hj : j ∈ J) (g : ℕ) : j*g ≤ 1600*g := Nat.mul_le_mul_right _ (hJ j hj).le
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have := fR_ap hc hJ hd 0 (f:=fun _ => 1) (fun j _ => by norm_num) (F:=1) (fun j _ => by norm_num) le_rfl
    rw [show ∑ j ∈ J, kap c j δ = ∑ j ∈ J, kap c j δ*1 from sum_congr rfl fun j _ => (mul_one _).symm]
    exact fix le_rfl (zer fun j _ => by norm_num) this (by norm_num)
  · have := fR_ap hc hJ hd 96 (f:=L) (fun j hj => pw ((hL j hj).trans (by norm_num))) (F:=110) h2 (by norm_num)
    exact fix le_rfl (zer fun j _ => rfl) this (by norm_num)
  · have := fR_ap hc hJ hd 96 (f:=fun j => L j*L j/2^96) (fun j hj => pw ((b2 j hj).trans (by norm_num))) (F:=12100) (fun j hj => (q1 j).2.trans (q2 j hj)) (by norm_num)
    refine fix (F:=1/2^96) (by positivity) (fun j hj => ?_) this (by norm_num)
    rw [abs_le]
    constructor <;> linarith [(q1 j).1,(q1 j).2,(by positivity : (0:ℝ) ≤ 1/2^96)]
  · have := fR_ap hc hJ hd 0 (f:=fun j => j) (fun j hj => pw ((hJ j hj).le.trans (by norm_num))) (F:=1600) (fun j hj => by rw [pow_zero,div_one];exact h3 j hj) (by norm_num)
    exact fix le_rfl (zer fun j _ => by rw [pow_zero,div_one]) this (by norm_num)
  · have := fR_ap hc hJ hd 96 (f:=fun j => j*L j) (fun j hj => pw ((Nat.mul_le_mul (hJ j hj).le (hL j hj)).trans (by norm_num))) (F:=1600*110) (fun j hj => by
      rw [Nat.cast_mul,mul_div_assoc]
      exact mul_le_mul (h3 j hj) (h2 j hj) (h20 j) (by norm_num)) (by norm_num)
    exact fix le_rfl (zer fun j _ => by rw [Nat.cast_mul,mul_div_assoc]) this (by norm_num)
  · have := fR_ap hc hJ hd 96 (f:=fun j => j*(L j*L j/2^96)) (fun j hj => pw (Nat.mul_le_mul (hJ j hj).le (b2 j hj))) (F:=1600*12100) (fun j hj => by
      rw [Nat.cast_mul,mul_div_assoc]
      exact mul_le_mul (h3 j hj) ((q1 j).2.trans (q2 j hj)) (by positivity) (by norm_num)) (by norm_num)
    refine fix (F:=1600*(1/2^96)) (by positivity) (fun j hj => ?_) this (by norm_num)
    rw [Nat.cast_mul,mul_div_assoc,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
    refine mul_le_mul (h3 j hj) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor <;> linarith [(q1 j).1,(q1 j).2,(by positivity : (0:ℝ) ≤ 1/2^96)]
/-- the exponential factor -/
theorem bex_ap (hd : (d:ℝ) ≤ 0.35*2^224) : Ap (bex (dvec 52 d one 0)) (Real.exp (-(((d:ℝ)/2^224)^2/2))) 1e-54 := by
  have hs : (0:ℝ) < 2^224 := by positivity
  have h := bex_err hd
  have h3 : Real.exp (-(((d:ℝ)/2^224)^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  set b := Real.exp (-(((d:ℝ)/2^224)^2/2))
  have e : (bex (dvec 52 d one 0):ℝ)/2^224-b = ((bex (dvec 52 d one 0):ℝ)-b*2^224)/2^224 := by
    rw [sub_div,mul_div_cancel_right₀ _ hs.ne']
  rw [Ap,e,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_right h3 hs.le
  linarith
/-- term of the slope row (doubled) and of the cost row; `v = y-u`, `w = u-h` -/
noncomputable def f1 (w v : ℝ) : ℝ := 2*w+w^2*v
set_option maxHeartbeats 2000000 in
theorem side_val (hc : CC c) (hJ : ∀ j ∈ J, j < 1600) (hd : (d:ℝ) ≤ 0.35*2^224) (hL : ∀ j ∈ J, L j ≤ 110*2^96) {U : ℕ} (hU : (U:ℝ) ≤ 110*2^224) (r : Bool) :
    ∃ p n z : ℕ, (∀ k, side r (SX J L) U d (dvec 52 d one 0) k = k p n z) ∧
      |(p:ℝ)/2^224-n/2^224-∑ j ∈ J, G c (j/135-d/2^224)*f1 ((U:ℝ)/2^224-L j/2^96) ((if r then 1 else -1)*(j/135-d/2^224))| ≤ 2.7e-23 ∧
      |(z:ℝ)/2^224-∑ j ∈ J, G c (j/135-d/2^224)*((U:ℝ)/2^224-L j/2^96)^2| ≤ 2.2e-24 := by
  have hs : (0:ℝ) < 2^224 := by positivity
  obtain ⟨A0,A1,A2,B0,B1,B2⟩ := six hc hJ hd hL
  set δ := (d:ℝ)/2^224 with hδ
  set D := dvec 52 d one 0 with hD
  set h : ℕ → ℝ := fun j => (L j:ℝ)/2^96 with hh
  set ν := (U:ℝ)/2^224 with hν
  have hδ1 : δ ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hδ0 : 0 ≤ δ := by positivity
  have hν1 : ν ≤ 110 := (div_le_iff₀ hs).mpr hU
  have hν0 : 0 ≤ ν := by positivity
  have h2 (j) (hj : j ∈ J) : h j ≤ 110 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hL j hj)
  have h20 (j) : 0 ≤ h j := by positivity
  have h3 (j) (hj : j ∈ J) : (j:ℝ) ≤ 1600 := by exact_mod_cast (hJ j hj).le
  have kk {f : ℕ → ℝ} {F : ℝ} (hf : ∀ j ∈ J, 0 ≤ f j ∧ f j ≤ F) (hF : 0 ≤ F) := ksum hc hJ hδ0 hδ1 hf hF
  have n0 := kk (f:=fun _ => 1) (F:=1) (fun j _ => ⟨by norm_num,le_rfl⟩) (by norm_num)
  have n1 := kk (f:=h) (F:=110) (fun j hj => ⟨h20 j,h2 j hj⟩) (by norm_num)
  have n3 := kk (f:=fun j => (j:ℝ)) (F:=1600) (fun j hj => ⟨Nat.cast_nonneg j,h3 j hj⟩) (by norm_num)
  have n4 := kk (f:=fun j => (j:ℝ)*h j) (F:=1600*110) (fun j hj => ⟨mul_nonneg (Nat.cast_nonneg j) (h20 j),mul_le_mul (h3 j hj) (h2 j hj) (h20 j) (by norm_num)⟩) (by norm_num)
  have dif (j) (hj : j ∈ J) : (ν-h j)^2 ≤ 12100 := by
    have a := h2 j hj
    have b := h20 j
    nlinarith
  have nq := kk (f:=fun j => (ν-h j)^2) (F:=12100) (fun j hj => ⟨sq_nonneg _,dif j hj⟩) (by norm_num)
  have nj := kk (f:=fun j => (j:ℝ)*(ν-h j)^2) (F:=1600*12100) (fun j hj => ⟨mul_nonneg (Nat.cast_nonneg j) (sq_nonneg _),mul_le_mul (h3 j hj) (dif j hj) (sq_nonneg _) (by norm_num)⟩) (by norm_num)
  simp only [mul_one] at n0
  set S0 := ∑ j ∈ J, kap c j δ
  set S1 := ∑ j ∈ J, kap c j δ*h j with hS1
  set S2 := ∑ j ∈ J, kap c j δ*h j^2 with hS2
  set M0 := ∑ j ∈ J, kap c j δ*j
  set M1 := ∑ j ∈ J, kap c j δ*(j*h j) with hM1
  set M2 := ∑ j ∈ J, kap c j δ*(j*h j^2) with hM2
  have eq : ν*ν*S0+S2-2*(ν*S1) = ∑ j ∈ J, kap c j δ*(ν-h j)^2 := by
    simp only [S0,S1,S2,mul_sum]
    rw [←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have ej : ν*ν*M0+M2-2*(ν*M1) = ∑ j ∈ J, kap c j δ*(j*(ν-h j)^2) := by
    simp only [M0,M1,M2,mul_sum]
    rw [←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  set SQ := ∑ j ∈ J, kap c j δ*(ν-h j)^2 with hSQ
  set SJ := ∑ j ∈ J, kap c j δ*(j*(ν-h j)^2) with hSJ
  have aU : Ap U ν 0 := by rw [Ap,←hν,sub_self,abs_zero]
  have ad : Ap d δ 0 := by rw [Ap,←hδ,sub_self,abs_zero]
  have ab := bex_ap hd
  rw [←hδ,←hD] at ab
  set b := Real.exp (-(δ^2/2)) with hb
  have hb0 : |b| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have aν : |ν| ≤ 110 := by rwa [abs_of_nonneg hν0]
  have aUU := (aU.mu aU aν aν).mono (f:=1e-60) (by norm_num)
  have aνν : |ν*ν| ≤ 12100 := by rw [abs_of_nonneg (by positivity)];nlinarith
  have ab0 {x X : ℝ} (hx : 0 ≤ x ∧ x ≤ X) : |x| ≤ X := by rw [abs_of_nonneg hx.1];exact hx.2
  have asq := ((((aUU.mu A0 aνν (ab0 n0)).add A2).sub (aU.mu A1 aν (ab0 n1)).two (by linarith [nq.1])).mono (f:=2.16e-24) (by norm_num))
  have asj := ((((aUU.mu B0 aνν (ab0 n3)).add B2).sub (aU.mu B1 aν (ab0 n4)).two (by linarith [nj.1])).mono (f:=3.44e-21) (by norm_num)).div (q:=135) (by norm_num) |>.mono (f:=2.55e-23) (by norm_num)
  rw [eq] at asq
  rw [ej] at asj
  have aU0 := (aU.mu A0 aν (ab0 n0)).two.mono (f:=9.7e-27) (by norm_num)
  have aA1 := A1.two.mono (f:=9.7e-27) (by norm_num)
  have aδ : |δ| ≤ 0.35 := by rwa [abs_of_nonneg hδ0]
  have ads := (ad.mu asq aδ (ab0 nq)).mono (f:=7.6e-25) (by norm_num)
  have nU0 : 0 ≤ 2*(ν*S0) ∧ 2*(ν*S0) ≤ 158400 := ⟨by have := n0.1;positivity,by nlinarith [n0.1,n0.2]⟩
  have nds : 0 ≤ δ*SQ ∧ δ*SQ ≤ 0.35*(720*12100) := ⟨mul_nonneg hδ0 nq.1,mul_le_mul hδ1 nq.2 nq.1 (by norm_num)⟩
  have nsj : 0 ≤ SJ/135 ∧ SJ/135 ≤ 720*(1600*12100)/135 := ⟨div_nonneg nj.1 (by norm_num),div_le_div_of_nonneg_right nj.2 (by norm_num)⟩
  have az := (ab.mu asq hb0 (ab0 nq)).mono (f:=2.17e-24) (by norm_num)
  have gk (f : ℕ → ℝ) : b*(∑ j ∈ J, kap c j δ*f j) = ∑ j ∈ J, G c (j/135-δ)*f j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [←mul_assoc,kap,hb,G_mul]
  have hz : |((Bp.mu (bex D) (Bp.mu (Bp.mu U U) (ds (vs 32 (fR J 0 fun _ => 1)) D)+ds (vs 32 (fR J 96 fun j => L j*L j/2^96)) D-Bp.mu U (ds (vs 32 (fR J 96 L)) D)*2):ℕ):ℝ)/2^224-
      ∑ j ∈ J, G c (j/135-δ)*(ν-h j)^2| ≤ 2.2e-24 := by
    rw [←gk fun j => (ν-h j)^2]
    exact le_trans az (by norm_num)
  have fin {p n : ℕ} {x y e f : ℝ} (hp : Ap p x e) (hn : Ap n y f) (h : e+f ≤ 2.7e-23) : |(p:ℝ)/2^224-n/2^224-(x-y)| ≤ 2.7e-23 := by
    unfold Ap at *
    rw [abs_le] at hp hn ⊢
    constructor <;> linarith [hp.1,hp.2,hn.1,hn.2]
  cases r with
  | true =>
    have ap := (ab.mu (aU0.add asj) hb0 (ab0 (X:=158400+720*(1600*12100)/135) ⟨add_nonneg nU0.1 nsj.1,add_le_add nU0.2 nsj.2⟩)).mono (f:=2.56e-23) (by norm_num)
    have an := (ab.mu (aA1.add ads) hb0 (ab0 (X:=158400+0.35*(720*12100)) ⟨add_nonneg (by linarith [n1.1]) nds.1,add_le_add (by linarith [n1.2]) nds.2⟩)).mono (f:=8e-25) (by norm_num)
    refine ⟨_,_,_,fun k => rfl,?_,hz⟩
    refine le_trans (le_of_eq ?_) (fin ap an (by norm_num))
    congr 2
    have e : b*(2*(ν*S0)+SJ/135)-b*(2*S1+δ*SQ) = b*∑ j ∈ J, kap c j δ*f1 (ν-h j) (1*(j/135-δ)) := by
      rw [←mul_sub]
      congr 1
      simp only [S0,S1,SJ,SQ,mul_sum,sum_div]
      rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [f1];ring
    rw [if_pos rfl]
    exact ((gk _).symm.trans e.symm)
  | false =>
    have ap := (ab.mu (aU0.add ads) hb0 (ab0 (X:=158400+0.35*(720*12100)) ⟨add_nonneg nU0.1 nds.1,add_le_add nU0.2 nds.2⟩)).mono (f:=8e-25) (by norm_num)
    have an := (ab.mu (aA1.add asj) hb0 (ab0 (X:=158400+720*(1600*12100)/135) ⟨add_nonneg (by linarith [n1.1]) nsj.1,add_le_add (by linarith [n1.2]) nsj.2⟩)).mono (f:=2.56e-23) (by norm_num)
    refine ⟨_,_,_,fun k => rfl,?_,hz⟩
    refine le_trans (le_of_eq ?_) (fin ap an (by norm_num))
    congr 2
    have e : b*(2*(ν*S0)+δ*SQ)-b*(2*S1+SJ/135) = b*∑ j ∈ J, kap c j δ*f1 (ν-h j) (-1*(j/135-δ)) := by
      rw [←mul_sub]
      congr 1
      simp only [S0,S1,SJ,SQ,mul_sum,sum_div]
      rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [f1];ring
    rw [if_neg (by decide)]
    exact ((gk _).symm.trans e.symm)
end
end Bp
end
