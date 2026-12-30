/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V21Dig
public import WitsBenchmark.E19PkLay_M

public import WitsBenchmark.V21Far_M

/- Source module: V21Mem -/
@[expose] public section

/-! What a packed value says, and the products of packed values. -/
namespace W21
open W19 Finset
set_option autoImplicit false

abbrev Sh.pa (h : Sh) (l : ℕ) : Prop := l < h.E ∧ l%h.E ≤ h.D
abbrev Sh.pb (h : Sh) (l : ℕ) : Prop := (h.E ≤ l ∧ l < h.E*(1+h.nb)) ∧ l%h.E ≤ h.D
abbrev Sh.pc (h : Sh) (l : ℕ) : Prop := h.E*(1+h.nb) ≤ l ∧ l%h.E ≤ h.D

/-- The stored constants are the right ones; `L₀` is the number of quadratic slots of the marks. -/
structure Sh.Fits (h : Sh) (L₀ : ℕ) : Prop where
  K : h.K = h.k+1
  s : h.s = 40
  k : 100 ≤ h.k
  D : 1 ≤ h.D
  E : h.E = 2*h.D+1
  L : h.L = h.E*(1+h.nb+h.nc)
  KE : h.KE = h.K*h.E
  sc : h.sc = h.K*(h.E*(h.nb+1))
  pair : ∀ m ∈ h.marks, ∀ m' ∈ h.marks, h.pm m+h.pm m' < h.nc ∧ h.qo (h.pm m+h.pm m') = m+m'
  nbc : h.nb ≤ h.nc
  marks : ∀ m ∈ h.marks, h.pm m < h.nb ∧ h.mo (h.pm m) = m ∧ m < L₀
  nodup : h.marks.Nodup
  prs : ∀ m ∈ h.prs, h.pq m < h.nc ∧ h.qo (h.pq m) = m ∧ m < L₀
  nodup' : h.prs.Nodup
  O : h.O = encN h.K h.L (fun _ => 2^h.k)
  Oa : h.Oa = encN h.K h.E (fun _ => 2^h.k)
  Ob : h.Ob = encN h.K (h.E*h.nb) (fun _ => 2^h.k)
  Ma : h.Ma = 2^(h.K*h.E)-1
  Mb : h.Mb = 2^(h.K*(h.E*h.nb))-1
  Ml : h.Ml = 2^(h.K*(h.E*(1+h.nb)))-1
  OH : h.OH = encN h.K h.L (fun l => if l < h.E*(1+h.nb) then 0 else 2^h.k)
  O3 : h.O3 = encN h.K (h.L+h.E) (fun _ => 2^h.k)
  top : h.top = 2^h.K-1
  half : h.half = 2^h.k
  lim : h.lim = 2^(h.k-2)
  lim2 : h.lim2 = 2^(h.k-1)
  one : h.one = encN h.K h.L (fun _ => 1)
  O2 : h.O2 = encN h.K h.L (fun _ => 2^h.k+2^(h.s-1))
  msk : h.msk = encN h.K h.L (fun _ => 2^(h.K-h.s)-1)
  kk : h.kk = h.k-h.s
  low : h.low = encN h.K h.L (fun _ => 2^h.kk-1)
  lw : h.lw = 2^h.kk-1
  ka : h.ka = encN h.K h.L (fun l => if h.pa l then 2^h.K-1 else 0)
  kb : h.kb = encN h.K h.L (fun l => if h.pb l then 2^h.K-1 else 0)
  kc : h.kc = encN h.K h.L (fun l => if h.pc l then 2^h.K-1 else 0)
  dr : h.dr = encN h.K h.L (fun l => if ¬ l%h.E ≤ h.D then 2^h.K-1 else 0)
  keep : h.keep = encN h.K h.L (fun l => if l%h.E ≤ h.D then 2^h.K-1 else 0)
  fix : h.fix = encN h.K h.L (fun l => if l%h.E ≤ h.D then 2^h.k-2^h.kk else 2^h.k)
  na : (∑ l ∈ range h.L, if h.pa l then 1 else 0) ≤ h.na
  nw : (∑ l ∈ range h.L, if h.pb l then 1 else 0) ≤ h.nw
  nz : (∑ l ∈ range h.L, if h.pc l then 1 else 0) ≤ h.nz
  pad : (∑ l ∈ range h.L, if l%h.E ≤ h.D then 1 else 2) ≤ h.pad
  u : h.u = 2^h.s
  cnt : 1+h.nb+h.nc ≤ h.cnt
  full : h.full = 2^(h.K*h.L)-1
  lowk : h.lowk = encN h.K h.L (fun _ => 2^h.k-1)
  kq : h.kq = encN h.K h.L (fun l => if h.E*(1+h.nb) ≤ l ∧ l%h.E = h.E-1 then 2^h.K-1 else 0)
  bia : h.bia = 2^h.k+2^(h.s-1)
  tp : h.tp = 2^(h.K/2)-1
  lim3 : h.lim3 = 2^(h.K/2+h.s-2)
  even : 2*(h.K/2) = h.K

variable {L₀ : ℕ} {ι : Type}
/-- Values of the blocks. -/
noncomputable def gam (h : Sh) (M : Marks L₀) (b : ℕ) : ℝ :=
  if b = 0 then 1 else if b ≤ h.nb then M.μ (h.mo (b-1)) else M.ν (h.qo (b-(1+h.nb)))
/-- Values of the lanes. -/
noncomputable def lane (h : Sh) (M : Marks L₀) (σ : ℝ) (l : ℕ) : ℝ := σ^(l%h.E)*gam h M (l/h.E)
/-- A linear slot in use. -/
def Rb (h : Sh) (M : Marks L₀) (l : ℕ) : Prop :=
  h.E ≤ l → l < h.E*(1+h.nb) → M.on (h.mo (l/h.E-1)) ∧ ∃ m ∈ h.marks, l/h.E-1 = h.pm m

theorem gam_le (h : Sh) (M : Marks L₀) (b : ℕ) : |gam h M b| ≤ 1 := by
  unfold gam
  split_ifs
  · simp
  · exact M.μ_le _
  · exact M.ν_le _
theorem lane_le (h : Sh) (M : Marks L₀) {σ : ℝ} (hσ : |σ| ≤ 1) (l : ℕ) : |lane h M σ l| ≤ 1 := by
  unfold lane
  rw [abs_mul,abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hσ) (abs_nonneg _) (gam_le _ _ _)

structure InX (h : Sh) (M : Marks L₀) (σ x : ι → ℝ) (X u w z r : ℕ) : Prop where
  lim : u+w+z < h.lim
  ex : ∃ a b c : ℕ → ℤ, (∀ l, a l ≠ 0 → h.pa l) ∧ (∀ l, b l ≠ 0 → h.pb l ∧ Rb h M l) ∧
    (∀ l, c l ≠ 0 → l < h.L ∧ h.pc l) ∧ (X:ℤ) = (h.O:ℤ) + enc h.K h.L (fun l => a l+b l+c l) ∧
    norm1 h.L a ≤ u ∧ norm1 h.L b ≤ w ∧ norm1 h.L c ≤ z ∧
    ∀ i, |x i*2^h.s - (pair h.L (lane h M (σ i)) a + pair h.L (lane h M (σ i)) b + pair h.L (lane h M (σ i)) c)| ≤ r
/-- The functions `x` of the rows lie in the packed value. -/
def In (h : Sh) (M : Marks L₀) (σ x : ι → ℝ) (P : T) : Prop :=
  T.rec (motive := fun _ => Prop) True (fun X u w z r => InX h M σ x X u w z r) P
/-- The number that a raw sum stands for. -/
def vz (h : Sh) (p n u v g f : ℕ) : ℤ := ((p:ℤ)+u*h.O+g)-((n:ℤ)+v*h.O+f)
structure RawX (h : Sh) (M : Marks L₀) (σ x : ι → ℝ) (e : ℤ) (m r : ℕ) : Prop where
  ex : ∃ t : ℕ → ℤ, (∀ l, t l ≠ 0 → Rb h M l) ∧ e = enc h.K h.L t ∧ norm1 h.L t ≤ m ∧
    ∀ i, |x i*2^(2*h.s) - pair h.L (lane h M (σ i)) t| ≤ r
def Raw (h : Sh) (M : Marks L₀) (σ x : ι → ℝ) (A : W) : Prop :=
  W.rec (motive := fun _ => Prop) True (fun p n u v g f m r => RawX h M σ x (vz h p n u v g f) m r) A

/-! ### Products -/
theorem dm {E e b : ℕ} (he : e < E) : (E*b+e)/E = b ∧ (E*b+e)%E = e :=
  ⟨by rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt he,add_zero],by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt he]⟩
/-- Digits of a shifted product. -/
theorem prod_digits (K L q : ℕ) (f g : ℕ → ℤ) (h : ∀ i j, f i ≠ 0 → g j ≠ 0 → i+j+q < L) :
    ∃ t : ℕ → ℤ, enc K L t = enc K L f*enc K L g*2^(K*q) ∧ norm1 L t ≤ norm1 L f*norm1 L g ∧
      (∀ k, t k ≠ 0 → ∃ i j, f i ≠ 0 ∧ g j ≠ 0 ∧ k = i+j+q) ∧
      ∀ y : ℕ → ℝ, (∀ i j, f i ≠ 0 → g j ≠ 0 → y (i+j+q) = y i*y j) → pair L y t = pair L y f*pair L y g := by
  let t : ℕ → ℤ := fun k => ∑ i ∈ range L, ∑ j ∈ range L, if i+j+q = k then f i*g j else 0
  have key : ∀ {R : Type} [CommRing R] (w : ℕ → R), ∑ k ∈ range L, ((t k:ℤ):R)*w k =
      ∑ i ∈ range L, ∑ j ∈ range L, ((f i:ℤ):R)*((g j:ℤ):R)*w (i+j+q) := by
    intro R _ w
    have h₁ : ∀ k, ((t k:ℤ):R)*w k =
        ∑ i ∈ range L, ∑ j ∈ range L, if i+j+q = k then ((f i:ℤ):R)*((g j:ℤ):R)*w (i+j+q) else 0 := by
      intro k
      simp only [t]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hk
      · rw [hk]
      · rw [zero_mul]
    rw [sum_congr rfl fun k _ => h₁ k,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq]
    split_ifs with hk
    · rfl
    by_cases hi : f i = 0
    · rw [hi,Int.cast_zero,zero_mul,zero_mul]
    by_cases hj : g j = 0
    · rw [hj,Int.cast_zero,mul_zero,zero_mul]
    exact absurd (mem_range.mpr (h i j hi hj)) hk
  refine ⟨t,?_,?_,?_,?_⟩
  · have := key (R:=ℤ) (fun k => (2^K:ℤ)^k)
    simp only [Int.cast_id] at this
    unfold enc
    rw [this,sum_mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add,pow_add,pow_mul]
    ring
  · have h₁ : ∀ k, |t k| ≤ ∑ i ∈ range L, ∑ j ∈ range L, if i+j+q = k then |f i| *|g j| else 0 := by
      intro k
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      split_ifs
      · rw [abs_mul]
      · rw [abs_zero]
    unfold norm1
    refine (sum_le_sum fun k _ => h₁ k).trans ?_
    rw [sum_comm,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sum_ite_eq]
    split_ifs
    · exact le_rfl
    · positivity
  · intro k hk
    by_contra hn
    push_neg at hn
    refine hk (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_)
    split_ifs with he
    · by_cases hi : f i = 0
      · rw [hi,zero_mul]
      by_cases hj : g j = 0
      · rw [hj,mul_zero]
      exact absurd he.symm (hn i j hi hj)
    · rfl
  · intro y hy
    have := key (R:=ℝ) y
    unfold pair
    rw [this,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : f i = 0
    · simp [hi]
    by_cases hj : g j = 0
    · simp [hj]
    rw [hy i j hi hj]
    ring

variable {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem dlt {a b E : ℕ} (hE : 0 < E) : a/E < b ↔ a < E*b := by rw [Nat.div_lt_iff_lt_mul hE,mul_comm]
/-- A constant lane times any lane. -/
theorem lane_a (hf : h.Fits L₀) {i j : ℕ} (hi : h.pa i) (hj : j%h.E ≤ h.D) :
    (i+j)/h.E = j/h.E ∧ (i+j)%h.E = i+j%h.E ∧ ∀ σ, lane h M σ (i+j) = lane h M σ i*lane h M σ j := by
  have hE := hf.E
  have hi' : i%h.E = i := Nat.mod_eq_of_lt hi.1
  have hi₂ := hi.2
  rw [hi'] at hi₂
  have h₁ := dm (E:=h.E) (e:=i+j%h.E) (b:=j/h.E) (by omega)
  have h₂ : h.E*(j/h.E)+(i+j%h.E) = i+j := by have := Nat.div_add_mod j h.E; omega
  rw [h₂] at h₁
  refine ⟨h₁.1,h₁.2,fun σ => ?_⟩
  unfold lane
  rw [h₁.1,h₁.2,hi',Nat.div_eq_of_lt hi.1,pow_add]
  unfold gam
  simp only [if_true]
  ring
theorem lane_lt (hf : h.Fits L₀) {i j : ℕ} (hi : h.pa i) (hj : j%h.E ≤ h.D) (hL : j < h.L) : i+j < h.L := by
  have h₁ := (lane_a (M:=(⟨fun _ => 0,fun _ => 0,fun _ => False,by simp,by simp,fun _ _ h => h.elim,fun _ _ h => h.elim⟩ : Marks L₀)) hf hi hj).1
  have hE := hf.E
  have hp : 0 < h.E := by omega
  rw [hf.L] at hL ⊢
  rw [←dlt hp] at hL ⊢
  rw [h₁]
  exact hL
theorem lane_rb (hf : h.Fits L₀) {i j : ℕ} (hi : h.pa i) (hj : j%h.E ≤ h.D) (hb : Rb h M j) : Rb h M (i+j) := by
  have h₁ := (lane_a (M:=M) hf hi hj).1
  have hE := hf.E
  have hp : 0 < h.E := by omega
  intro h₂ h₃
  rw [h₁]
  have h₄ : 1 ≤ (i+j)/h.E := (Nat.one_le_div_iff hp).mpr h₂
  have h₅ : (i+j)/h.E < 1+h.nb := (dlt hp).mpr h₃
  rw [h₁] at h₄ h₅
  exact hb ((Nat.one_le_div_iff hp).mp h₄) ((dlt hp).mp h₅)
/-- Two linear lanes. -/
theorem lane_b (hf : h.Fits L₀) {i j : ℕ} (hi : h.pb i) (hj : h.pb j) (hi' : Rb h M i) (hj' : Rb h M j) :
    i+j+h.E*(h.nb-1) < h.L ∧ h.E*(1+h.nb) ≤ i+j+h.E*(h.nb-1) ∧
      ∀ σ, lane h M σ (i+j+h.E*(h.nb-1)) = lane h M σ i*lane h M σ j := by
  have hE := hf.E
  have hp : 0 < h.E := by omega
  have a₁ : 1 ≤ i/h.E := (Nat.one_le_div_iff hp).mpr hi.1.1
  have a₂ : i/h.E < 1+h.nb := (dlt hp).mpr hi.1.2
  have b₁ : 1 ≤ j/h.E := (Nat.one_le_div_iff hp).mpr hj.1.1
  have b₂ : j/h.E < 1+h.nb := (dlt hp).mpr hj.1.2
  obtain ⟨hoi,m,hmm,hm₀⟩ := hi' hi.1.1 hi.1.2
  obtain ⟨hoj,m',hmm',hm₀'⟩ := hj' hj.1.1 hj.1.2
  have hm : i/h.E = h.pm m+1 := by omega
  have hm' : j/h.E = h.pm m'+1 := by omega
  obtain ⟨p₁,p₂,_⟩ := hf.marks m hmm
  obtain ⟨p₁',p₂',_⟩ := hf.marks m' hmm'
  obtain ⟨p₃,p₄⟩ := hf.pair m hmm m' hmm'
  obtain ⟨n,hn⟩ : ∃ n, h.nb = n+1 := ⟨h.nb-1,by omega⟩
  have hi₂ := hi.2
  have hj₂ := hj.2
  rw [hm₀,p₂] at hoi
  rw [hm₀',p₂'] at hoj
  have h₁ := dm (E:=h.E) (e:=i%h.E+j%h.E) (b:=1+h.nb+(h.pm m+h.pm m')) (by omega)
  have h₂ : h.E*(1+h.nb+(h.pm m+h.pm m'))+(i%h.E+j%h.E) = i+j+h.E*(h.nb-1) := by
    have e₁ := Nat.div_add_mod i h.E
    have e₂ := Nat.div_add_mod j h.E
    rw [hm] at e₁
    rw [hm'] at e₂
    rw [hn,Nat.add_sub_cancel]
    nlinarith
  rw [h₂] at h₁
  refine ⟨?_,?_,fun σ => ?_⟩
  · rw [hf.L,←dlt hp,h₁.1]
    omega
  · rw [←h₂]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · unfold lane
    rw [h₁.1,h₁.2,pow_add,hm,hm']
    have g₁ : gam h M (1+h.nb+(h.pm m+h.pm m')) = M.ν (m+m') := by
      unfold gam
      rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,p₄]
    have g₂ : gam h M (h.pm m+1) = M.μ m := by
      unfold gam
      rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel,p₂]
    have g₃ : gam h M (h.pm m'+1) = M.μ m' := by
      unfold gam
      rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel,p₂']
    rw [g₁,g₂,g₃,M.mul m m' hoi hoj]
    ring

theorem enc_ext {K a b : ℕ} {f : ℕ → ℤ} (hf : ∀ l, a ≤ l → f l = 0) : enc K (a+b) f = enc K a f := by
  rw [enc_split]
  have : enc K b (fun s => f (a+s)) = 0 := by
    unfold enc
    exact sum_eq_zero fun s _ => by beta_reduce; rw [hf _ (Nat.le_add_right _ _),zero_mul]
  rw [this,mul_zero,add_zero]
theorem sub_sub_int (a b : ℕ) : ((a-b:ℕ):ℤ)-((b-a:ℕ):ℤ) = (a:ℤ)-b := by omega

/-- The biased digits of a value. -/
theorem InX.digits (hf : h.Fits L₀) {X u w z : ℕ} {a b c : ℕ → ℤ} (hl : u+w+z < h.lim)
    (ha : norm1 h.L a ≤ u) (hb : norm1 h.L b ≤ w) (hc : norm1 h.L c ≤ z)
    (hX : (X:ℤ) = (h.O:ℤ) + enc h.K h.L (fun l => a l+b l+c l)) :
    (∀ l < h.L, |a l+b l+c l| < 2^(h.k-2)) ∧ X = encN h.K h.L (fun l => (a l+b l+c l+2^h.k).toNat) := by
  have hd : ∀ l < h.L, |a l+b l+c l| < 2^(h.k-2) := by
    intro l hl'
    have h₁ := norm1_digit (f:=a) hl'
    have h₂ := norm1_digit (f:=b) hl'
    have h₃ := norm1_digit (f:=c) hl'
    have h₄ := abs_add_three (a l) (b l) (c l)
    have h₅ : ((u+w+z:ℕ):ℤ) < ((h.lim:ℕ):ℤ) := by exact_mod_cast hl
    rw [hf.lim] at h₅
    push_cast at h₅
    linarith
  refine ⟨hd,?_⟩
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h₂ := bias_eq (k:=h.k) (L:=h.L) (f:=fun l => a l+b l+c l) fun l hl => (hd l hl).trans_le h₁
  rw [←hf.K,←hf.O,←hX] at h₂
  exact_mod_cast h₂

section parts
variable {X : ℕ} {a b c : ℕ → ℤ}
theorem part_a (hf : h.Fits L₀) (hd : ∀ l < h.L, |a l+b l+c l| < 2^(h.k-2))
    (hX : X = encN h.K h.L (fun l => (a l+b l+c l+2^h.k).toNat)) (sa : ∀ l, a l ≠ 0 → h.pa l)
    (sb : ∀ l, b l ≠ 0 → h.pb l) (sc : ∀ l, c l ≠ 0 → h.pc l) :
    (((X &&& h.Ma):ℕ):ℤ) = (h.Oa:ℤ) + enc h.K h.L a := by
  have hL : h.L = h.E+h.E*(h.nb+h.nc) := by rw [hf.L]; ring
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hd' : ∀ l < h.L, |a l+b l+c l| < 2^h.k := fun l hl => (hd l hl).trans_le h₁
  have hu : ∀ l < h.L, (a l+b l+c l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt (hd' l hl) (by rw [hf.K]; omega)
  rw [hX,hf.Ma,hL,encN_low (fun s hs => hu s (by omega)),hf.Oa,enc_ext (a:=h.E) (fun l hl => ?_)]
  · have h₂ := bias_eq (k:=h.k) (L:=h.E) (f:=a) fun l hl => ?_
    · rw [←hf.K] at h₂
      rw [h₂]
      congr 1
      refine encN_congr fun l hl => ?_
      have e₁ : b l = 0 := by by_contra hn; have := (sb l hn).1.1; omega
      have e₂ : c l = 0 := by
        by_contra hn
        have := (sc l hn).1
        have : h.E ≤ h.E*(1+h.nb) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [e₁,e₂,add_zero,add_zero]
    · have := hd' l (by omega)
      have e₁ : b l = 0 := by by_contra hn; have := (sb l hn).1.1; omega
      have e₂ : c l = 0 := by
        by_contra hn
        have := (sc l hn).1
        have : h.E ≤ h.E*(1+h.nb) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rwa [e₁,e₂,add_zero,add_zero] at this
  · by_contra hn
    have := (sa l hn).1
    omega
theorem part_b (hf : h.Fits L₀) (hd : ∀ l < h.L, |a l+b l+c l| < 2^(h.k-2))
    (hX : X = encN h.K h.L (fun l => (a l+b l+c l+2^h.k).toNat)) (sa : ∀ l, a l ≠ 0 → h.pa l)
    (sb : ∀ l, b l ≠ 0 → h.pb l) (sc : ∀ l, c l ≠ 0 → h.pc l) :
    ∃ G : ℤ, ((((X >>> h.KE) &&& h.Mb):ℕ):ℤ) = (h.Ob:ℤ) + G ∧ enc h.K h.L b = 2^(h.K*h.E)*G := by
  have hL : h.L = h.E+(h.E*h.nb+h.E*h.nc) := by rw [hf.L]; ring
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hd' : ∀ l < h.L, |a l+b l+c l| < 2^h.k := fun l hl => (hd l hl).trans_le h₁
  have hu : ∀ l < h.L, (a l+b l+c l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt (hd' l hl) (by rw [hf.K]; omega)
  have hz : ∀ l < h.E*h.nb, a (h.E+l) = 0 ∧ c (h.E+l) = 0 := by
    intro l hl
    constructor
    · by_contra hn; have := (sa _ hn).1; omega
    · by_contra hn; have := (sc _ hn).1; rw [Nat.mul_add,Nat.mul_one] at this; omega
  refine ⟨enc h.K (h.E*h.nb) (fun l => b (h.E+l)),?_,?_⟩
  · rw [hX,hf.KE,hf.Mb,hL,encN_high (fun s hs => hu s (by omega)),encN_low (fun s hs => hu _ (by omega)),hf.Ob]
    have h₂ := bias_eq (k:=h.k) (L:=h.E*h.nb) (f:=fun l => b (h.E+l)) fun l hl => ?_
    · rw [←hf.K] at h₂
      rw [h₂]
      congr 1
      refine encN_congr fun l hl => ?_
      rw [(hz l hl).1,(hz l hl).2,add_zero,zero_add]
    · have := hd' (h.E+l) (by omega)
      rwa [(hz l hl).1,(hz l hl).2,add_zero,zero_add] at this
  · rw [hL,enc_split]
    have h₂ : enc h.K h.E b = 0 := sum_eq_zero fun l hl => by
      have : b l = 0 := by by_contra hn; have := (sb l hn).1.1; have := mem_range.mp hl; omega
      rw [this,zero_mul]
    rw [h₂,zero_add]
    congr 1
    refine enc_ext fun l hl => ?_
    by_contra hn
    have := (sb _ hn).1.2
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
end parts

/-- Sign of a term. -/
def sg (b : Bool) : ℝ := bif b then -1 else 1
def sgZ (b : Bool) : ℤ := bif b then -1 else 1
theorem sg_cast (b : Bool) : ((sgZ b:ℤ):ℝ) = sg b := by cases b <;> simp [sg,sgZ]
theorem sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]
theorem sgZ_abs (b : Bool) : |sgZ b| = 1 := by cases b <;> simp [sgZ]

theorem put_ok {neg : Bool} {e E : ℤ} {m r : ℕ} {t t' : ℕ → ℤ} {x₀ v : ι → ℝ} (h₀ : ∀ l, t l ≠ 0 → Rb h M l)
    (h₁ : e = enc h.K h.L t) (k₀ : ∀ l, t' l ≠ 0 → Rb h M l) (k₁ : E = enc h.K h.L t')
    (hm : norm1 h.L t + norm1 h.L t' ≤ m)
    (hr : ∀ i, |x₀ i*2^(2*h.s) - pair h.L (lane h M (σ i)) t| + |v i*2^(2*h.s) - pair h.L (lane h M (σ i)) t'| ≤ r) :
    RawX h M σ (fun i => x₀ i+sg neg*v i) (e+sgZ neg*E) m r := by
  refine ⟨fun l => t l+sgZ neg*t' l,?_,?_,?_,?_⟩
  · intro l hl
    by_cases hz : t l = 0
    · exact k₀ l fun hz' => hl (by beta_reduce; rw [hz,hz',mul_zero,add_zero])
    · exact h₀ l hz
  · rw [h₁,k₁,←enc_smul,enc_add]
  · refine norm1_add.trans ?_
    rw [norm1_smul,sgZ_abs,one_mul]
    exact hm
  · intro i
    rw [pair_add,pair_smul,sg_cast]
    have e : (x₀ i+sg neg*v i)*2^(2*h.s)-(pair h.L (lane h M (σ i)) t+sg neg*pair h.L (lane h M (σ i)) t') =
        (x₀ i*2^(2*h.s) - pair h.L (lane h M (σ i)) t)+sg neg*(v i*2^(2*h.s) - pair h.L (lane h M (σ i)) t') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,sg_abs,one_mul]
    exact hr i

/-! ### The short forms of the sums -/
/-- The integer added by a product. -/
def pz (h : Sh) (X X' : ℕ) : ℤ := (((X &&& h.Ma:ℕ):ℤ)-h.Oa)*((X':ℤ)-h.O)+
  (((X' &&& h.Ma:ℕ):ℤ)-h.Oa)*((X:ℤ)-h.O)-(((X &&& h.Ma:ℕ):ℤ)-h.Oa)*(((X' &&& h.Ma:ℕ):ℤ)-h.Oa)+
  (((lb h X:ℕ):ℤ)-h.Ob)*(((lb h X':ℕ):ℤ)-h.Ob)*2^h.sc
theorem mk1_ex (h : Sh) (neg : Bool) (c X X' p n u v g f m r : ℕ) : ∃ p' n' u' v' g' f', mk1 h neg c X X' p n u v g f m r = W.mk p' n' u' v' g' f' m r ∧
    vz h p' n' u' v' g' f' = vz h p n u v g f+sgZ neg*((c:ℤ)*pz h X X') := by
  have e₁ : ∀ a b : ℕ, Nat.shiftLeft a b = a*2^b := fun a b => Nat.shiftLeft_eq a b
  have sb : ∀ a b : ℕ, ((a-b:ℕ):ℤ)-((b-a:ℕ):ℤ) = (a:ℤ)-b := fun a b => by omega
  have hA := sb (X &&& h.Ma) h.Oa
  have hA' := sb (X' &&& h.Ma) h.Oa
  have hB := sb (lb h X) h.Ob
  have hB' := sb (lb h X') h.Ob
  unfold pz
  rw [←hA,←hA',←hB,←hB']
  cases neg
  · refine ⟨_,_,_,_,_,_,rfl,?_⟩
    simp only [vz,sgZ,e₁,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,cond_false,show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl]
    push_cast [-Nat.cast_sub]
    generalize ((X &&& h.Ma)-h.Oa:ℕ) = a1; generalize (h.Oa-(X &&& h.Ma):ℕ) = a2; generalize ((X' &&& h.Ma)-h.Oa:ℕ) = c1; generalize (h.Oa-(X' &&& h.Ma):ℕ) = c2
    generalize (lb h X-h.Ob:ℕ) = b1; generalize (h.Ob-lb h X:ℕ) = b2; generalize (lb h X'-h.Ob:ℕ) = d1; generalize (h.Ob-lb h X':ℕ) = d2
    ring
  · refine ⟨_,_,_,_,_,_,rfl,?_⟩
    simp only [vz,sgZ,e₁,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,cond_true,show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl]
    push_cast [-Nat.cast_sub]
    generalize ((X &&& h.Ma)-h.Oa:ℕ) = a1; generalize (h.Oa-(X &&& h.Ma):ℕ) = a2; generalize ((X' &&& h.Ma)-h.Oa:ℕ) = c1; generalize (h.Oa-(X' &&& h.Ma):ℕ) = c2
    generalize (lb h X-h.Ob:ℕ) = b1; generalize (h.Ob-lb h X:ℕ) = b2; generalize (lb h X'-h.Ob:ℕ) = d1; generalize (h.Ob-lb h X':ℕ) = d2
    ring

theorem pair_zero (L : ℕ) (y : ℕ → ℝ) : pair L y (fun _ => 0) = 0 := by simp [pair]
theorem norm1_zero (L : ℕ) : norm1 L (fun _ => 0) = 0 := by simp [norm1]

theorem InX.mag {X u w z r : ℕ} (hσ : ∀ i, |σ i| ≤ 1) (hx : InX h M σ x X u w z r) (i : ι) :
    |x i| *2^h.s ≤ ((u+w+z+r:ℕ):ℝ) := by
  obtain ⟨a,b,c,-,-,-,-,k₁,k₂,k₃,k₄⟩ := hx.ex
  have e₁ := (pair_le (L:=h.L) (f:=a) (lane_le h M (hσ i))).trans (by exact_mod_cast k₁ : (norm1 h.L a:ℝ) ≤ u)
  have e₂ := (pair_le (L:=h.L) (f:=b) (lane_le h M (hσ i))).trans (by exact_mod_cast k₂ : (norm1 h.L b:ℝ) ≤ w)
  have e₃ := (pair_le (L:=h.L) (f:=c) (lane_le h M (hσ i))).trans (by exact_mod_cast k₃ : (norm1 h.L c:ℝ) ≤ z)
  have e₄ := k₄ i
  rw [←abs_of_pos (by positivity : (0:ℝ) < 2^h.s),←abs_mul]
  rw [abs_le] at *
  push_cast
  constructor <;> linarith [e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2,e₄.1,e₄.2]

/-- Real part of a product. -/
theorem mul_err {X Y A B C A' B' C' u w z r u' w' z' r' : ℝ} (hx : |X-(A+B+C)| ≤ r) (hy : |Y-(A'+B'+C')| ≤ r')
    (a : |A| ≤ u) (b : |B| ≤ w) (c : |C| ≤ z) (a' : |A'| ≤ u') (b' : |B'| ≤ w') (c' : |C'| ≤ z') :
    |X*Y-(A*(A'+B'+C')+(B+C)*A'+B*B')| ≤ r*(u'+w'+z'+r')+(u+w+z)*r'+(w*z'+z*(w'+z')) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  have hr' : 0 ≤ r' := (abs_nonneg _).trans hy
  have e : X*Y-(A*(A'+B'+C')+(B+C)*A'+B*B') =
      (X-(A+B+C))*Y+(A+B+C)*(Y-(A'+B'+C'))+B*C'+C*(B'+C') := by ring
  have hm : |A+B+C| ≤ u+w+z := (abs_add_three _ _ _).trans (by linarith)
  have hm' : |A'+B'+C'| ≤ u'+w'+z' := (abs_add_three _ _ _).trans (by linarith)
  have hY : |Y| ≤ u'+w'+z'+r' := by
    have : Y = (A'+B'+C')+(Y-(A'+B'+C')) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_three _ _ _) _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  have d₁ := mul_le_mul hx hY (abs_nonneg _) hr
  have d₂ := mul_le_mul hm hy (abs_nonneg _) ((abs_nonneg _).trans hm)
  have d₃ := mul_le_mul b c' (abs_nonneg _) ((abs_nonneg _).trans b)
  have d₄ := mul_le_mul c ((abs_add_le B' C').trans (add_le_add b' c')) (abs_nonneg _) ((abs_nonneg _).trans c)
  linarith

theorem lb_eq {h : Sh} (hf : h.Fits L₀) (X : ℕ) : lb h X = (X >>> h.KE) &&& h.Mb := by
  show (X &&& h.Ml) >>> h.KE = _
  rw [hf.Ml,hf.Mb,hf.KE,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show h.K*(h.E*(1+h.nb)) = h.K*h.E+h.K*(h.E*h.nb) by ring,pow_add,Nat.mod_mul_right_div_self]

theorem mulT_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) (c : ℕ) {A : W} {P R : T} {x₀ : ι → ℝ}
    (hA : Raw h M σ x₀ A) (hP : In h M σ x P) (hR : In h M σ y R) :
    Raw h M σ (fun i => x₀ i+sg neg*(c*(x i*y i))) (mulT h neg c A P R) := by
  cases A with
  | bad => trivial
  | mk p n u₀ v₀ g₀ f₀ mm rm =>
  cases P with
  | bad => trivial
  | mk X u w z r =>
  cases R with
  | bad => trivial
  | mk X' u' w' z' r' =>
  obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  obtain ⟨a',b',d',sa',sb',sd',hX',na',nb',nd',hy⟩ := hR.ex
  obtain ⟨hd,hD⟩ := InX.digits hf hP.lim na nb nd hX
  obtain ⟨hd',hD'⟩ := InX.digits hf hR.lim na' nb' nd' hX'
  have pA := part_a hf hd hD sa (fun l hl => (sb l hl).1) (fun l hl => (sd l hl).2)
  have pA' := part_a hf hd' hD' sa' (fun l hl => (sb' l hl).1) (fun l hl => (sd' l hl).2)
  obtain ⟨G,pB,eB⟩ := part_b hf hd hD sa (fun l hl => (sb l hl).1) (fun l hl => (sd l hl).2)
  obtain ⟨G',pB',eB'⟩ := part_b hf hd' hD' sa' (fun l hl => (sb' l hl).1) (fun l hl => (sd' l hl).2)
  have hE := hf.E
  have hLE : h.E*(1+h.nb) ≤ h.L := by rw [hf.L]; exact Nat.mul_le_mul_left _ (by omega)
  have hEL : h.E ≤ h.E*(1+h.nb) := Nat.le_mul_of_pos_right _ (by omega)
  -- supports of the sums
  have sF : ∀ (a b d : ℕ → ℤ), (∀ l, a l ≠ 0 → h.pa l) → (∀ l, b l ≠ 0 → h.pb l ∧ Rb h M l) → (∀ l, d l ≠ 0 → l < h.L ∧ h.pc l) →
      ∀ l, a l+b l+d l ≠ 0 → l < h.L ∧ l%h.E ≤ h.D ∧ Rb h M l := by
    intro a b d sa sb sd l hl
    by_cases h₁ : a l = 0
    · by_cases h₂ : b l = 0
      · have := sd l fun h₃ => hl (by rw [h₁,h₂,h₃]; rfl)
        exact ⟨this.1,this.2.2,fun _ h₄ => absurd this.2.1 (by omega)⟩
      · have := sb l h₂
        exact ⟨lt_of_lt_of_le this.1.1.2 hLE,this.1.2,this.2⟩
    · have := sa l h₁
      exact ⟨by omega,this.2,fun h₄ _ => absurd this.1 (by omega)⟩
  have sF' := sF a' b' d' sa' sb' sd'
  have sG := sF (fun _ => 0) b d (fun l hl => absurd rfl hl) sb sd
  obtain ⟨t₁,e₁,n₁,k₁,v₁⟩ := prod_digits h.K h.L 0 a (fun l => a' l+b' l+d' l) fun i j hi hj => by
    rw [add_zero]; exact lane_lt hf (sa i hi) (sF' j hj).2.1 (sF' j hj).1
  obtain ⟨t₂,e₂,n₂,k₂,v₂⟩ := prod_digits h.K h.L 0 a' (fun l => 0+b l+d l) fun i j hi hj => by
    rw [add_zero]; exact lane_lt hf (sa' i hi) (sG j hj).2.1 (sG j hj).1
  obtain ⟨t₃,e₃,n₃,k₃,v₃⟩ := prod_digits h.K h.L (h.E*(h.nb-1)) b b' fun i j hi hj =>
    (lane_b hf (sb i hi).1 (sb' j hj).1 (sb i hi).2 (sb' j hj).2).1
  have w₁ : ∀ i, pair h.L (lane h M (σ i)) t₁ = _ := fun i => v₁ (lane h M (σ i)) fun l l' hl hl' =>
    (lane_a hf (sa l hl) (sF' l' hl').2.1).2.2 (σ i)
  have w₂ : ∀ i, pair h.L (lane h M (σ i)) t₂ = _ := fun i => v₂ (lane h M (σ i)) fun l l' hl hl' =>
    (lane_a hf (sa' l hl) (sG l' hl').2.1).2.2 (σ i)
  have w₃ : ∀ i, pair h.L (lane h M (σ i)) t₃ = _ := fun i => v₃ (lane h M (σ i)) fun l l' hl hl' =>
    (lane_b hf (sb l hl).1 (sb' l' hl').1 (sb l hl).2 (sb' l' hl').2).2.2 (σ i)
  have q₁ : ∀ l, t₁ l ≠ 0 → Rb h M l := fun l hl => by
    obtain ⟨i,j,hi,hj,rfl⟩ := k₁ l hl
    rw [add_zero]
    exact lane_rb hf (sa i hi) (sF' j hj).2.1 (sF' j hj).2.2
  have q₂ : ∀ l, t₂ l ≠ 0 → Rb h M l := fun l hl => by
    obtain ⟨i,j,hi,hj,rfl⟩ := k₂ l hl
    rw [add_zero]
    exact lane_rb hf (sa' i hi) (sG j hj).2.1 (sG j hj).2.2
  have q₃ : ∀ l, t₃ l ≠ 0 → Rb h M l := fun l hl => by
    obtain ⟨i,j,hi,hj,rfl⟩ := k₃ l hl
    exact fun _ h₄ => absurd (lane_b hf (sb i hi).1 (sb' j hj).1 (sb i hi).2 (sb' j hj).2).2.1 (by omega)
  -- the raw digits
  have hsc : G*G'*2^h.sc = enc h.K h.L t₃ := by
    rw [e₃,eB,eB',hf.sc]
    by_cases hn : h.nb = 0
    · have z₁ : enc h.K h.L b = 0 := sum_eq_zero fun l _ => by
        have : b l = 0 := by
          by_contra hb'
          have := (sb l hb').1.1
          rw [hn] at this
          simp only [add_zero,mul_one] at this
          omega
        rw [this,zero_mul]
      rw [z₁] at eB
      have : G = 0 := by
        rcases mul_eq_zero.mp eB.symm with h' | h'
        · exact absurd h' (by positivity)
        · exact h'
      rw [this]
      ring
    · obtain ⟨n,hn'⟩ : ∃ n, h.nb = n+1 := ⟨h.nb-1,by omega⟩
      rw [hn',Nat.add_sub_cancel,show h.K*(h.E*(n+1+1)) = h.K*h.E+h.K*h.E+h.K*(h.E*n) by ring,pow_add,pow_add]
      ring
  have hF : ∀ (a b d : ℕ → ℤ), enc h.K h.L (fun l => a l+b l+d l) = enc h.K h.L a+enc h.K h.L (fun l => 0+b l+d l) := by
    intro a b d
    rw [enc_add]
    exact enc_congr fun l _ => by ring
  have hY : (X:ℤ)-h.O = enc h.K h.L a+enc h.K h.L (fun l => 0+b l+d l) := by rw [hX,hF]; ring
  show Raw h M σ _ (mk1 h neg c X X' p n u₀ v₀ g₀ f₀ (mm+c*((u+w+z)*(u'+w'+z'))) (rm+c*rr (u+w+z) (u'+w'+z') w z r w' z' r'))
  obtain ⟨p',n',uu,vv,gg,ff,hw,hz⟩ := mk1_ex h neg c X X' p n u₀ v₀ g₀ f₀ (mm+c*((u+w+z)*(u'+w'+z'))) (rm+c*rr (u+w+z) (u'+w'+z') w z r w' z' r')
  rw [hw]
  show RawX h M σ _ (vz h p' n' uu vv gg ff) _ _
  rw [hz]
  unfold pz
  refine put_ok (t:=t) (t':=fun l => (c:ℤ)*(t₁ l+t₂ l+t₃ l)) (v:=fun i => c*(x i*y i)) s₀ s₁ (fun l hl => ?_) ?_ ?_ fun i => ?_
  · have := right_ne_zero_of_mul hl
    by_cases h₁ : t₁ l = 0
    · by_cases h₂ : t₂ l = 0
      · exact q₃ l fun h₃ => this (by rw [h₁,h₂,h₃]; rfl)
      · exact q₂ l h₂
    · exact q₁ l h₁
  · rw [lb_eq hf,lb_eq hf,pA,pA',pB,pB',hY,hX',add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left,
      add_sub_cancel_left,hsc,enc_smul,←enc_add h.K h.L (fun l => t₁ l+t₂ l) t₃,←enc_add h.K h.L t₁ t₂,e₁,e₂,mul_zero,pow_zero]
    ring
  · rw [norm1_smul]
    have m₁ : norm1 h.L (fun l => a' l+b' l+d' l) ≤ u'+w'+z' := (norm1_add.trans (add_le_add norm1_add le_rfl)).trans (by linarith)
    have m₂ : norm1 h.L (fun l => 0+b l+d l) ≤ w+z := by
      have : (fun l => 0+b l+d l) = fun l => b l+d l := by funext l; ring
      rw [this]
      exact norm1_add.trans (by linarith)
    have m₃ : norm1 h.L (fun l => t₁ l+t₂ l+t₃ l) ≤ norm1 h.L t₁+norm1 h.L t₂+norm1 h.L t₃ :=
      norm1_add.trans (add_le_add norm1_add le_rfl)
    have o₁ := n₁.trans (mul_le_mul na m₁ (norm1_nonneg _ _) (Int.natCast_nonneg _))
    have o₂ := n₂.trans (mul_le_mul na' m₂ (norm1_nonneg _ _) (Int.natCast_nonneg _))
    have o₃ := n₃.trans (mul_le_mul nb nb' (norm1_nonneg _ _) (Int.natCast_nonneg _))
    have hw : (0:ℤ) ≤ w := Int.natCast_nonneg _
    have hz : (0:ℤ) ≤ z := Int.natCast_nonneg _
    have hw' : (0:ℤ) ≤ w' := Int.natCast_nonneg _
    have hz' : (0:ℤ) ≤ z' := Int.natCast_nonneg _
    have tot : norm1 h.L (fun l => t₁ l+t₂ l+t₃ l) ≤ ((u:ℤ)+w+z)*(u'+w'+z') := by
      have e : ((u:ℤ)+w+z)*(u'+w'+z') = u*(u'+w'+z')+u'*(w+z)+w*w'+(w*z'+z*(w'+z')) := by ring
      rw [e]
      have : 0 ≤ (w:ℤ)*z'+z*(w'+z') := by positivity
      linarith
    rw [abs_of_nonneg (Int.natCast_nonneg c)]
    show _ ≤ ((mm+c*((u+w+z)*(u'+w'+z')):ℕ):ℤ)
    push_cast
    exact add_le_add s₂ (mul_le_mul_of_nonneg_left tot (Int.natCast_nonneg c))
  · have b₁ := (pair_le (L:=h.L) (f:=a) (lane_le h M (hσ i))).trans (by exact_mod_cast na : (norm1 h.L a:ℝ) ≤ u)
    have b₂ := (pair_le (L:=h.L) (f:=b) (lane_le h M (hσ i))).trans (by exact_mod_cast nb : (norm1 h.L b:ℝ) ≤ w)
    have b₃ := (pair_le (L:=h.L) (f:=d) (lane_le h M (hσ i))).trans (by exact_mod_cast nd : (norm1 h.L d:ℝ) ≤ z)
    have c₁ := (pair_le (L:=h.L) (f:=a') (lane_le h M (hσ i))).trans (by exact_mod_cast na' : (norm1 h.L a':ℝ) ≤ u')
    have c₂ := (pair_le (L:=h.L) (f:=b') (lane_le h M (hσ i))).trans (by exact_mod_cast nb' : (norm1 h.L b':ℝ) ≤ w')
    have c₃ := (pair_le (L:=h.L) (f:=d') (lane_le h M (hσ i))).trans (by exact_mod_cast nd' : (norm1 h.L d':ℝ) ≤ z')
    have key := mul_err (hx i) (hy i) b₁ b₂ b₃ c₁ c₂ c₃
    have e₄ : pair h.L (lane h M (σ i)) (fun l => (c:ℤ)*(t₁ l+t₂ l+t₃ l)) =
        c*(pair h.L (lane h M (σ i)) t₁+pair h.L (lane h M (σ i)) t₂+pair h.L (lane h M (σ i)) t₃) := by
      rw [pair_smul,pair_add,pair_add,Int.cast_natCast]
    have e₅ : pair h.L (lane h M (σ i)) (fun l => a' l+b' l+d' l) =
        pair h.L (lane h M (σ i)) a'+pair h.L (lane h M (σ i)) b'+pair h.L (lane h M (σ i)) d' := by rw [pair_add,pair_add]
    have e₆ : pair h.L (lane h M (σ i)) (fun l => 0+b l+d l) = pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d := by
      have : (fun l => 0+b l+d l) = fun l => b l+d l := by funext l; ring
      rw [this,pair_add]
    rw [e₄,w₁,w₂,w₃,e₅,e₆]
    have e₇ : c*(x i*y i)*2^(2*h.s) = c*((x i*2^h.s)*(y i*2^h.s)) := by rw [two_mul,pow_add]; ring
    rw [e₇,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg c : (0:ℝ) ≤ c)]
    show _ ≤ ((rm+c*((r*((u'+w'+z')+r')+(u+w+z)*r')+(w*z'+z*(w'+z'))):ℕ):ℝ)
    push_cast
    refine add_le_add (s₃ i) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg c))
    refine le_trans (le_of_eq ?_) key
    congr 1
    ring
end W21
end

/- Source module: V21Op -/
@[expose] public section

/-! Rounding, linear combinations, constants, and the scalar shape. -/
namespace W21
open W19 Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem z_of {v : ℤ} (h : v ≠ 0 → False) : v = 0 := Classical.byContradiction h
theorem ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem chk_ok {X u w z r : ℕ} (H : u+w+z < h.lim → InX h M σ x X u w z r) : In h M σ x (chk h X u w z r) := by
  unfold chk cd
  cases hb : Nat.ble (Nat.succ (Nat.add (Nat.add u w) z)) h.lim
  · trivial
  · exact H (ble_true hb)

theorem round_facts {t : ℤ} {s : ℕ} (hs : 1 ≤ s) :
    |(t+2^(s-1))/2^s| ≤ |t| ∧ |(t:ℝ)/2^s-(((t+2^(s-1))/2^s:ℤ):ℝ)| ≤ 1 := by
  obtain ⟨q,rfl⟩ : ∃ q, s = q+1 := ⟨s-1,by omega⟩
  rw [Nat.add_sub_cancel]
  have hp : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hs : (2:ℤ)^(q+1) = 2*2^q := by rw [pow_succ]; ring
  have h₀ : (0:ℤ) < 2^(q+1) := by positivity
  have h₁ := Int.mul_ediv_add_emod (t+2^q) (2^(q+1))
  have h₂ := Int.emod_nonneg (t+2^q) h₀.ne'
  have h₃ := Int.emod_lt_of_pos (t+2^q) h₀
  set d := (t+2^q)/2^(q+1) with hd
  set e := (t+2^q)%2^(q+1)
  rw [hs] at h₁ h₃
  constructor
  · rcases lt_trichotomy d 0 with hd | hd | hd
    · rw [abs_of_neg hd]
      refine le_trans ?_ (neg_le_abs t)
      nlinarith
    · rw [hd,abs_zero]; exact abs_nonneg _
    · rw [abs_of_pos hd]
      refine le_trans ?_ (le_abs_self t)
      nlinarith
  · have hp' : (0:ℝ) < 2^(q+1) := by positivity
    have e₁ : (t:ℝ)+2^q = 2^(q+1)*d+e := by
      have : t+2^q = 2^(q+1)*d+e := by rw [hs]; linarith
      exact_mod_cast this
    have e₂ : (0:ℝ) ≤ e := by exact_mod_cast h₂
    have e₃ : (e:ℝ) < 2*2^q := by exact_mod_cast h₃
    have e₄ : (2:ℝ)^(q+1) = 2*2^q := by rw [pow_succ]; ring
    have e₅ : (0:ℝ) < 2^q := by positivity
    have e₆ : (t:ℝ)/2^(q+1)-d = (e-2^q)/2^(q+1) := by
      rw [div_sub' hp'.ne']
      congr 1
      linarith
    rw [e₆,abs_div,abs_of_pos hp',div_le_one hp',e₄,abs_le]
    constructor <;> linarith

theorem dif_eq {one cu cv p n g f Z : ℕ} (hZ : ((p:ℤ)+g+one*cu)-(n+f+one*cv) = Z) : dif one cu cv p n g f = Z := by
  show p+(one*(cu-cv)+g)-(one*(cv-cu)+(n+f)) = Z
  have h₁ : ((one*cu:ℕ):ℤ) = one*cu := by push_cast; rfl
  have h₂ : ((one*cv:ℕ):ℤ) = one*cv := by push_cast; rfl
  rw [←h₁,←h₂] at hZ
  rcases le_total cu cv with h | h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h,Nat.add_sub_cancel_left,Nat.mul_zero]
    rw [Nat.mul_add] at hZ
    omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h,Nat.add_sub_cancel_left,Nat.mul_zero]
    rw [Nat.mul_add] at hZ
    omega

/-- Digit sums with half the width as divisor. -/
theorem digit_sum2 {K c : ℕ} (hK : 2*c = K) (L : ℕ) (p : ℕ → ℕ) : encN K L p%(2^c-1) = (∑ s ∈ range L, p s)%(2^c-1) := by
  have h : encN K L p ≡ ∑ s ∈ range L, p s [MOD 2^K-1] := digit_sum L p
  refine h.of_dvd ⟨2^c+1,?_⟩
  have e : 2^K = 2^c*2^c := by rw [←hK,two_mul,pow_add]
  have hp : 1 ≤ 2^c := Nat.one_le_two_pow
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hp
  rw [e,hx,Nat.add_sub_cancel_left]
  have : (1+x)*(1+x) = x*(1+x+1)+1 := by ring
  rw [this,Nat.add_sub_cancel]
theorem mask_sum2 {K c L : ℕ} (hK : 2*c = K) {u : ℕ → ℕ} {p : ℕ → Prop} [DecidablePred p] (hu : ∀ l < L, u l < 2^K)
    (hs : ∑ l ∈ range L, u l < 2^c-1) :
    (encN K L u &&& encN K L (fun l => if p l then 2^K-1 else 0))%(2^c-1) = ∑ l ∈ range L, if p l then u l else 0 := by
  have hp : 0 < 2^K := by positivity
  rw [encN_and L _ _ hu (fun l _ => by split_ifs <;> omega),digit_sum2 hK]
  have h₁ : ∀ l ∈ range L, (u l &&& if p l then 2^K-1 else 0) = if p l then u l else 0 := fun l hl => by
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hu l (mem_range.mp hl))]
    · rw [Nat.and_zero]
  rw [sum_congr rfl h₁]
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt (sum_le_sum fun l _ => ?_) hs)
  split_ifs <;> omega
/-- A rounded digit is at most twice the quotient. -/
theorem round_two {t q : ℤ} (hq : 0 < q) : |(t+q)/(2*q)| *q ≤ |t| := by
  have h₁ := Int.mul_ediv_add_emod (t+q) (2*q)
  have h₂ := Int.emod_nonneg (t+q) (show (2*q) ≠ 0 by omega)
  have h₃ := Int.emod_lt_of_pos (t+q) (show 0 < 2*q by omega)
  set d := (t+q)/(2*q)
  rcases lt_trichotomy d 0 with h | h | h
  · have : -d*q ≥ q := by nlinarith
    rw [abs_of_neg h]
    exact le_trans (by nlinarith) (neg_le_abs t)
  · rw [h]; simp
  · have : d*q ≥ q := by nlinarith
    rw [abs_of_pos h]
    exact le_trans (by nlinarith) (le_abs_self t)

/-! ### Absolute digits and their sums -/
theorem nabs_digit' {κ : ℕ} {d : ℤ} (hd : |d| < 2^κ) :
    (d+2^κ).toNat ^^^ ((2^κ-1)+(((d+2^κ).toNat/2^κ) &&& 1)) = nabs d := by
  have h := abs_lt.mp hd
  have hp : 0 < 2^κ := by positivity
  have hc : ((2^κ:ℕ):ℤ) = 2^κ := by push_cast; rfl
  by_cases h0 : 0 ≤ d
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : m < 2^κ := by exact_mod_cast h.2
    have he : ((m:ℤ) + 2^κ).toNat = m + 2^κ*1 := by
      have : ((m:ℤ) + 2^κ) = ((m + 2^κ*1:ℕ):ℤ) := by push_cast; ring
      rw [this,Int.toNat_natCast]
    have h₁ : (2^κ-1)+1 = 0+2^κ*1 := by omega
    rw [he,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hm,Nat.zero_add,Nat.and_self,h₁,xor_step _ _ hm hp,Nat.xor_zero,Nat.xor_self]
    simp [nabs]
  · have h₁ := nabs_digit hd
    have h₂ : (d+2^κ).toNat < 2^κ := by rw [←hc] at *; omega
    rw [Nat.div_eq_of_lt h₂,Nat.zero_and,Nat.zero_mul,Nat.sub_zero,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h₂] at h₁
    rw [Nat.div_eq_of_lt h₂,Nat.zero_and,Nat.add_zero]
    exact h₁
theorem abs_lanes' {K κ L : ℕ} (hκ : κ < K) {d : ℕ → ℤ} (hd : ∀ l < L, |d l| < 2^κ) :
    encN K L (fun l => (d l+2^κ).toNat) ^^^
      (encN K L (fun _ => 2^κ-1) + ((encN K L (fun l => (d l+2^κ).toNat) >>> κ) &&& encN K L (fun _ => 1))) =
    encN K L (fun l => nabs (d l)) := by
  have hp : 0 < 2^κ := by positivity
  have hK : 2^κ < 2^K := Nat.pow_lt_pow_right (by norm_num) hκ
  have hu : ∀ l < L, (d l+2^κ).toNat < 2^K := fun l hl => toNat_lt (hd l hl) hκ
  have h1 : ∀ x : ℕ, (x &&& 1) ≤ 1 := fun x => Nat.and_le_right
  rw [shift_and hκ.le L _ _ hu fun _ _ => Nat.one_lt_two_pow (by omega),encN_add',encN_xor _ _ _ hu fun l _ => by have := h1 ((d l+2^κ).toNat/2^κ); omega]
  exact encN_congr fun l hl => nabs_digit' (hd l hl)


theorem close_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {e : ℕ} {A : W} (hA : Raw h M σ x A)
    (hy : ∀ i, |y i-x i| *2^h.s ≤ e) : In h M σ y (close h e A) := by
  cases A with
  | bad => trivial
  | mk p n uu vv gg ff m r =>
  show In h M σ y (cd (Nat.ble (Nat.succ m) h.lim2)
    (rnd2 h (cd (Nat.ble (Nat.succ m) h.lim3) h.tp h.top) (((dif h.one (uu*h.half+h.bia) (vv*h.half) p n gg ff) >>> h.s) &&& h.msk) (e+Nat.succ (r >>> h.s))) T.bad)
  cases hb : Nat.ble (Nat.succ m) h.lim2
  · trivial
  have hm : m < 2^(h.k-1) := by rw [←hf.lim2]; exact ble_true hb
  obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
  have hs := hf.s
  have hk := hf.k
  have hkk := hf.kk
  have hK := hf.K
  set κ := h.kk with hκ
  have hks : h.k = κ+h.s := by omega
  have ht : ∀ l < h.L, |t l| < 2^(h.k-1) := fun l hl => by
    have h₁ := (norm1_digit (f:=t) hl).trans s₂
    have h₂ : (m:ℤ) < 2^(h.k-1) := by exact_mod_cast hm
    linarith
  have p1 : (2:ℤ)^h.k = 2*2^(h.k-1) := by rw [←pow_succ']; congr 1; omega
  have p2 : (2:ℤ)^h.k = 2^κ*2^h.s := by rw [←pow_add,hks]
  have p3 : (2:ℤ)^h.s = 2*2^(h.s-1) := by rw [←pow_succ']; congr 1; omega
  have p4 : (4:ℤ)*2^h.s ≤ 2^h.k := by
    rw [show (4:ℤ) = 2^2 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have p5 : (0:ℤ) < 2^h.s := by positivity
  have p6 : (0:ℤ) < 2^κ := by positivity
  set d : ℕ → ℤ := fun l => (t l+2^(h.s-1))/2^h.s with hd
  have hdt : ∀ l, |d l| ≤ |t l| := fun l => (round_facts (by omega)).1
  have hd0 : ∀ l, d l ≠ 0 → t l ≠ 0 := fun l hl h0 => hl (by
    have := hdt l
    rw [h0,abs_zero] at this
    exact abs_nonpos_iff.mp this)
  have hdb : ∀ l < h.L, |d l| < 2^κ := by
    intro l hl
    have h₁ := abs_lt.mp (ht l hl)
    have h₂ : d l < 2^κ := by
      refine Int.ediv_lt_of_lt_mul p5 ?_
      rw [←p2]; linarith
    have h₃ : -2^κ+1 ≤ d l := by
      refine (Int.le_ediv_iff_mul_le p5).mpr ?_
      have : (-2^κ+1)*2^h.s = -(2^κ*2^h.s)+2^h.s := by ring
      rw [this,←p2]; linarith
    exact abs_lt.mpr ⟨by linarith,h₂⟩
  -- the rounded lanes
  have hY : ((dif h.one (uu*h.half+h.bia) (vv*h.half) p n gg ff) >>> h.s) &&& h.msk = encN h.K h.L (fun l => (d l+2^κ).toNat) := by
    have h₁ : ∀ l < h.L, 0 ≤ t l+2^(h.s-1)+2^h.k := fun l hl => by
      have := (abs_lt.mp (ht l hl)).1
      have : (0:ℤ) < 2^(h.s-1) := by positivity
      linarith
    have h₂ : ((h.O2:ℤ)+vz h p n uu vv gg ff) = ((encN h.K h.L (fun l => (t l+2^(h.s-1)+2^h.k).toNat):ℕ):ℤ) := by
      rw [s₁,hf.O2,enc_cast,enc_cast,enc_add]
      refine enc_congr fun l hl => ?_
      rw [Int.toNat_of_nonneg (h₁ l hl)]
      push_cast
      ring
    have o₁ : h.O = h.one*h.half := by rw [hf.O,hf.one,hf.half,encN_mul']; exact encN_congr fun _ _ => (Nat.one_mul _).symm
    have o₂ : h.O2 = h.one*h.bia := by rw [hf.O2,hf.one,hf.bia,encN_mul']; exact encN_congr fun _ _ => (Nat.one_mul _).symm
    have h₃ : dif h.one (uu*h.half+h.bia) (vv*h.half) p n gg ff = encN h.K h.L (fun l => (t l+2^(h.s-1)+2^h.k).toNat) := by
      refine dif_eq ?_
      rw [←h₂]
      unfold vz
      rw [o₁,o₂]
      push_cast
      ring
    rw [h₃,hf.msk,←ones_mul,shift_mask (by omega)]
    · refine encN_congr fun l hl => ?_
      have h₄ : (((t l+2^(h.s-1)+2^h.k).toNat/2^h.s:ℕ):ℤ) = d l+2^κ := by
        push_cast
        rw [Int.toNat_of_nonneg (h₁ l hl),p2,Int.add_mul_ediv_right _ _ p5.ne']
      have := (abs_lt.mp (hdb l hl)).1
      omega
    · intro l hl
      have h₄ := (abs_lt.mp (ht l hl)).2
      have h₅ : (((t l+2^(h.s-1)+2^h.k).toNat:ℕ):ℤ) < ((2^h.K:ℕ):ℤ) := by
        rw [Int.toNat_of_nonneg (h₁ l hl),hK]
        push_cast
        rw [pow_succ]
        linarith
      exact_mod_cast h₅
  rw [hY]
  have hκK : κ < h.K := by omega
  have hA' := abs_lanes' hκK hdb
  rw [←hf.low,←hf.one] at hA'
  show In h M σ y (rnd3 h (cd (Nat.ble (Nat.succ m) h.lim3) h.tp h.top) (encN h.K h.L (fun l => (d l+2^κ).toNat)) ((encN h.K h.L (fun l => (d l+2^κ).toNat)) ^^^
    (h.low+((encN h.K h.L (fun l => (d l+2^κ).toNat) >>> h.kk) &&& h.one))) (e+Nat.succ (r >>> h.s)))
  rw [hA']
  -- digit sums
  have hu : ∀ l < h.L, nabs (d l) < 2^h.K := fun l hl => by
    have h₁ : (nabs (d l):ℤ) < ((2^h.K:ℕ):ℤ) := by
      refine lt_of_le_of_lt (nabs_le _) ((hdb l hl).trans_le ?_)
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast h₁
  have hsum : ∑ l ∈ range h.L, nabs (d l) < 2^h.K-1 := by
    have h₁ : ((∑ l ∈ range h.L, nabs (d l):ℕ):ℤ) ≤ m := by
      push_cast
      exact (sum_le_sum fun l _ => (nabs_le _).trans (hdt l)).trans s₂
    have h₂ : ∑ l ∈ range h.L, nabs (d l) ≤ m := by exact_mod_cast h₁
    have h₃ : 2^h.K = 4*2^(h.k-1) := by
      rw [show (4:ℕ) = 2^2 by norm_num,←pow_add]; congr 1; omega
    have h₄ : 0 < 2^(h.k-1) := by positivity
    omega
  have key : ∀ (p : ℕ → Prop) [DecidablePred p], (encN h.K h.L (fun l => nabs (d l)) &&& encN h.K h.L (fun l => if p l then 2^h.K-1 else 0))%(cd (Nat.ble (Nat.succ m) h.lim3) h.tp h.top) =
      ∑ l ∈ range h.L, if p l then nabs (d l) else 0 := by
    intro p _
    cases hb3 : Nat.ble (Nat.succ m) h.lim3
    · show _%h.top = _
      rw [hf.top]; exact mask_sum hu hsum
    · show _%h.tp = _
      rw [hf.tp]
      refine mask_sum2 hf.even hu ?_
      have hm3 : m < 2^(h.K/2+h.s-2) := by rw [←hf.lim3]; exact ble_true hb3
      have hev := hf.even
      have q0 : (0:ℤ) < 2^(h.s-1) := by positivity
      have h₁ : ((∑ l ∈ range h.L, nabs (d l):ℕ):ℤ)*2^(h.s-1) ≤ m := by
        push_cast
        rw [sum_mul]
        refine (sum_le_sum fun l _ => ?_).trans s₂
        refine (mul_le_mul_of_nonneg_right (nabs_le (d l)) q0.le).trans ?_
        have := round_two (t:=t l) q0
        rwa [←p3] at this
      have h₂ : (∑ l ∈ range h.L, nabs (d l))*2^(h.s-1) ≤ m := by exact_mod_cast h₁
      have h₃ : 2^(h.K/2+h.s-2) = 2^(h.K/2-1)*2^(h.s-1) := by rw [←pow_add]; congr 1; omega
      have h₄ : ∑ l ∈ range h.L, nabs (d l) < 2^(h.K/2-1) := by
        rw [h₃] at hm3
        exact lt_of_mul_lt_mul_right (h₂.trans_lt hm3) (Nat.zero_le _)
      have h₅ : 2^(h.K/2) = 2*2^(h.K/2-1) := by rw [←pow_succ']; congr 1; omega
      omega
  have m₁ := key h.pa
  have m₂ := key h.pb
  have m₃ := key h.pc
  have m₄ := key (fun l => ¬ l%h.E ≤ h.D)
  rw [←hf.ka] at m₁
  rw [←hf.kb] at m₂
  rw [←hf.kc] at m₃
  rw [←hf.dr] at m₄
  show In h M σ y (chk h ((encN h.K h.L (fun l => (d l+2^κ).toNat) &&& h.keep)+h.fix)
    ((encN h.K h.L (fun l => nabs (d l)) &&& h.ka)%(cd (Nat.ble (Nat.succ m) h.lim3) h.tp h.top)+h.na) ((encN h.K h.L (fun l => nabs (d l)) &&& h.kb)%(cd (Nat.ble (Nat.succ m) h.lim3) h.tp h.top)+h.nw)
    ((encN h.K h.L (fun l => nabs (d l)) &&& h.kc)%(cd (Nat.ble (Nat.succ m) h.lim3) h.tp h.top)+h.nz)
    (e+Nat.succ (r >>> h.s)+(encN h.K h.L (fun l => nabs (d l)) &&& h.dr)%(cd (Nat.ble (Nat.succ m) h.lim3) h.tp h.top)+h.pad))
  rw [m₁,m₂,m₃,m₄]
  refine chk_ok fun hlim => ⟨hlim,?_⟩
  have hE := hf.E
  have hLE : h.E*(1+h.nb) ≤ h.L := by rw [hf.L]; exact Nat.mul_le_mul_left _ (by omega)
  have hEL : h.E ≤ h.E*(1+h.nb) := Nat.le_mul_of_pos_right _ (by omega)
  set a : ℕ → ℤ := fun l => if h.pa l then d l else 0 with ha
  set b : ℕ → ℤ := fun l => if h.pb l then d l else 0 with hb'
  set c : ℕ → ℤ := fun l => if l < h.L ∧ h.pc l then d l else 0 with hc
  have hsplit : ∀ l < h.L, a l+b l+c l = if l%h.E ≤ h.D then d l else 0 := by
    intro l hl
    simp only [ha,hb',hc,Sh.pa,Sh.pb,Sh.pc]
    by_cases h₁ : l%h.E ≤ h.D
    · rcases lt_or_ge l h.E with h₂ | h₂
      · simp [h₁,h₂,not_le.mpr h₂,not_le.mpr (lt_of_lt_of_le h₂ hEL)]
      · rcases lt_or_ge l (h.E*(1+h.nb)) with h₃ | h₃
        · simp [h₁,h₂,h₃,not_lt.mpr h₂,not_le.mpr h₃]
        · simp [h₁,h₂,h₃,not_lt.mpr h₂,not_lt.mpr h₃,hl]
    · simp [h₁]
  have norms : ∀ (p : ℕ → Prop) [DecidablePred p] (n : ℕ), (∑ l ∈ range h.L, if p l then 1 else 0) ≤ n →
      norm1 h.L (fun l => if p l then d l else 0) ≤ ((∑ l ∈ range h.L, if p l then nabs (d l) else 0)+n:ℕ) := by
    intro p _ n hn
    have h₁ : norm1 h.L (fun l => if p l then d l else 0) ≤
        ((∑ l ∈ range h.L, if p l then nabs (d l) else 0)+(∑ l ∈ range h.L, if p l then 1 else 0):ℕ) := by
      unfold norm1
      push_cast
      rw [←sum_add_distrib]
      refine sum_le_sum fun l _ => ?_
      split_ifs
      · refine (le_nabs _).trans ?_
        split_ifs <;> simp
      · simp
    refine h₁.trans ?_
    exact_mod_cast Nat.add_le_add_left hn _
  refine ⟨a,b,c,?_,?_,?_,?_,norms h.pa _ hf.na,norms h.pb _ hf.nw,?_,fun i => ?_⟩
  · intro l hl
    by_contra hn
    exact hl (if_neg hn)
  · intro l hl
    by_cases hn : h.pb l
    · refine ⟨hn,s₀ l (hd0 l fun h0 => hl ?_)⟩
      simp only [hb',if_pos hn,h0]
    · exact absurd (if_neg hn) hl
  · intro l hl
    by_contra hn
    exact hl (if_neg hn)
  · rw [hf.keep,encN_and h.L _ _ (fun l hl => toNat_lt (hdb l hl) hκK) (fun l _ => by
      have : 0 < 2^h.K := by positivity
      split_ifs <;> omega),hf.fix,encN_add',hf.O,enc_cast,enc_cast,enc_add]
    refine enc_congr fun l hl => ?_
    rw [hsplit l hl]
    have h₁ := (abs_lt.mp (hdb l hl)).1
    have h₂ : 2^κ ≤ 2^h.k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h₃ : (((d l+2^κ).toNat:ℕ):ℤ) = d l+2^κ := Int.toNat_of_nonneg (by linarith)
    by_cases h₄ : l%h.E ≤ h.D
    · simp only [if_pos h₄]
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (toNat_lt (hdb l hl) hκK),Nat.cast_add,h₃,Nat.cast_sub h₂]
      push_cast
      ring
    · simp only [if_neg h₄,Nat.and_zero]
      push_cast
      ring
  · have : norm1 h.L c = norm1 h.L (fun l => if h.pc l then d l else 0) := by
      unfold norm1
      refine sum_congr rfl fun l hl => ?_
      simp only [hc,mem_range.mp hl,true_and]
    rw [this]
    exact norms h.pc _ hf.nz
  · rw [←pair_add,←pair_add]
    have hp : (0:ℝ) < 2^h.s := by positivity
    have h₁ : |pair h.L (lane h M (σ i)) t/2^h.s-pair h.L (lane h M (σ i)) (fun l => a l+b l+c l)| ≤
        ((∑ l ∈ range h.L, if ¬ l%h.E ≤ h.D then nabs (d l) else 0)+h.pad:ℕ) := by
      have h₂ : |pair h.L (lane h M (σ i)) t/2^h.s-pair h.L (lane h M (σ i)) (fun l => a l+b l+c l)| ≤
          ((∑ l ∈ range h.L, if ¬ l%h.E ≤ h.D then nabs (d l) else 0)+(∑ l ∈ range h.L, if l%h.E ≤ h.D then 1 else 2):ℕ) := by
        unfold pair
        rw [sum_div,←sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        push_cast
        rw [←sum_add_distrib]
        refine sum_le_sum fun l hl => ?_
        have h₃ := (round_facts (t:=t l) (s:=h.s) (by omega)).2
        have h₄ := lane_le h M (hσ i) l
        beta_reduce
        have h₀ := hsplit l (mem_range.mp hl)
        have h₀ : (a l:ℝ)+b l+c l = ((if l%h.E ≤ h.D then d l else 0:ℤ):ℝ) := by rw [←h₀]; push_cast; ring
        rw [h₀]
        have e₁ : ∀ z : ℤ, (t l:ℝ)*lane h M (σ i) l/2^h.s-(z:ℝ)*lane h M (σ i) l =
          ((t l:ℝ)/2^h.s-z)*lane h M (σ i) l := fun z => by ring
        rw [e₁,abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) h₄).trans ?_
        by_cases h₅ : l%h.E ≤ h.D
        · rw [if_pos h₅,if_neg (not_not.mpr h₅),if_pos h₅]
          simpa using h₃
        · rw [if_neg h₅,if_pos h₅,if_neg h₅]
          have h₆ : (|d l|:ℤ) ≤ (nabs (d l):ℤ)+1 := (le_nabs _).trans (by split_ifs <;> simp)
          have h₇ : |((d l:ℤ):ℝ)| ≤ ((nabs (d l):ℕ):ℝ)+1 := by exact_mod_cast h₆
          have h₈ : (t l:ℝ)/2^h.s-((0:ℤ):ℝ) = ((t l:ℝ)/2^h.s-((d l:ℤ):ℝ))+((d l:ℤ):ℝ) := by push_cast; ring
          rw [h₈]
          refine (abs_add_le _ _).trans ?_
          have : |(t l:ℝ)/2^h.s-((d l:ℤ):ℝ)| ≤ 1 := h₃
          push_cast
          linarith
      refine h₂.trans ?_
      exact_mod_cast Nat.add_le_add_left hf.pad _
    have h₂ : |x i*2^h.s-pair h.L (lane h M (σ i)) t/2^h.s| ≤ ((r >>> h.s:ℕ):ℝ)+1 := by
      have e₁ : x i*2^h.s-pair h.L (lane h M (σ i)) t/2^h.s = (x i*2^(2*h.s)-pair h.L (lane h M (σ i)) t)/2^h.s := by
        rw [two_mul,pow_add]; field_simp; (try ring)
      rw [e₁,abs_div,abs_of_pos hp]
      exact ((div_le_div_iff_of_pos_right hp).mpr (s₃ i)).trans (shift_nat _ _)
    have h₃ := hy i
    have h₃ : |(y i-x i)*2^h.s| ≤ e := by rw [abs_mul,abs_of_pos hp]; exact h₃
    have e₂ : y i*2^h.s-pair h.L (lane h M (σ i)) (fun l => a l+b l+c l) = (y i-x i)*2^h.s+
      (x i*2^h.s-pair h.L (lane h M (σ i)) t/2^h.s)+
      (pair h.L (lane h M (σ i)) t/2^h.s-pair h.L (lane h M (σ i)) (fun l => a l+b l+c l)) := by ring
    rw [e₂]
    refine (abs_add_three _ _ _).trans ?_
    push_cast at h₁ ⊢
    linarith

theorem raw_ok (σ : ι → ℝ) {x : ι → ℝ} {r : ℕ} (hx : ∀ i, |x i| *2^(2*h.s) ≤ r) : Raw h M σ x (raw r) := by
  refine ⟨fun _ => 0,fun l hl => absurd rfl hl,by simp [enc,vz],by simp [norm1],fun i => ?_⟩
  rw [pair_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(2*h.s))]
  exact hx i
theorem raw0 (σ : ι → ℝ) : Raw h M σ (fun _ => 0) (raw 0) := raw_ok σ fun i => by simp

theorem linT_ok (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) {c e : ℕ} {κ : ℝ} (hκ : |κ*2^h.s-c| ≤ e) {A : W} {P : T}
    {x₀ : ι → ℝ} (hA : Raw h M σ x₀ A) (hP : In h M σ x P) :
    Raw h M σ (fun i => x₀ i+sg neg*(κ*x i)) (linT h neg c e A P) := by
  cases A with
  | bad => trivial
  | mk p n uu vv gg ff mm rm =>
  cases P with
  | bad => trivial
  | mk X u w z r =>
  obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  have hmag := InX.mag hσ hP
  have hz : ∃ p' n' u' v', linT h neg c e (W.mk p n uu vv gg ff mm rm) (T.mk X u w z r) = W.mk p' n' u' v' gg ff (mm+c*(u+w+z)) (rm+(c*r+e*(u+w+z+r))) ∧
      vz h p' n' u' v' gg ff = vz h p n uu vv gg ff+sgZ neg*(c*((X:ℤ)-h.O)) := by
    cases neg
    · exact ⟨p+c*X,n,uu,vv+c,rfl,by unfold vz sgZ; push_cast; simp only [cond_false]; ring⟩
    · exact ⟨p,n+c*X,uu+c,vv,rfl,by unfold vz sgZ; push_cast; simp only [cond_true]; ring⟩
  obtain ⟨p',n',u',v',hw,hz⟩ := hz
  rw [hw]
  show RawX h M σ _ (vz h p' n' u' v' gg ff) (mm+c*(u+w+z)) (rm+(c*r+e*(u+w+z+r)))
  rw [hz]
  refine put_ok (t:=t) (t':=fun l => (c:ℤ)*(a l+b l+d l)) (v:=fun i => κ*x i) s₀ s₁ (fun l hl => ?_) ?_ ?_ fun i => ?_
  · have h₀ := right_ne_zero_of_mul hl
    intro h₁ h₂
    by_cases hb : b l = 0
    · by_cases ha : a l = 0
      · have := (sd l fun h₃ => h₀ (by rw [ha,hb,h₃]; rfl)).2.1
        omega
      · have := (sa l ha).1
        omega
    · exact (sb l hb).2 h₁ h₂
  · rw [enc_smul,hX]
    ring
  · rw [norm1_smul,abs_of_nonneg (Int.natCast_nonneg c)]
    have : norm1 h.L (fun l => a l+b l+d l) ≤ (u:ℤ)+w+z :=
      (norm1_add.trans (add_le_add norm1_add le_rfl)).trans (by linarith)
    show _ ≤ ((mm+c*(u+w+z):ℕ):ℤ)
    push_cast
    exact add_le_add s₂ (mul_le_mul_of_nonneg_left this (Int.natCast_nonneg c))
  · show _ ≤ ((rm+(c*r+e*((u+w+z)+r)):ℕ):ℝ)
    push_cast
    refine add_le_add (s₃ i) ?_
    rw [pair_smul,pair_add,pair_add,Int.cast_natCast]
    have e₁ : κ*x i*2^(2*h.s)-c*(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d) =
        c*(x i*2^h.s-(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d))+
        (κ*2^h.s-c)*(x i*2^h.s) := by rw [two_mul,pow_add]; ring
    rw [e₁]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg c)]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg c)
    · rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h.s)]
      have := hmag i
      push_cast at this
      exact mul_le_mul hκ this (by positivity) (Nat.cast_nonneg e)

theorem lane_zero (h : Sh) (M : Marks L₀) (σ : ℝ) : lane h M σ 0 = 1 := by simp [lane,gam]
theorem Sh.Fits.E_pos (hf : h.Fits L₀) : 0 < h.E := by rw [hf.E]; omega
theorem Sh.Fits.E_le (hf : h.Fits L₀) : h.E ≤ h.L := by rw [hf.L]; exact Nat.le_mul_of_pos_right _ (by omega)
theorem conT_ok (hf : h.Fits L₀) (neg : Bool) {c e : ℕ} {κ : ℝ} (hκ : |κ*2^h.s-c| ≤ e) {A : W}
    {x₀ : ι → ℝ} (hA : Raw h M σ x₀ A) : Raw h M σ (fun i => x₀ i+sg neg*κ) (conT h neg c e A) := by
  cases A with
  | bad => trivial
  | mk p n uu vv gg ff mm rm =>
  obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
  have hL : 0 ∈ range h.L := mem_range.mpr (lt_of_lt_of_le hf.E_pos hf.E_le)
  have hz : ∃ g' f', conT h neg c e (W.mk p n uu vv gg ff mm rm) = W.mk p n uu vv g' f' (mm+c <<< h.s) (rm+e <<< h.s) ∧
      vz h p n uu vv g' f' = vz h p n uu vv gg ff+sgZ neg*((c <<< h.s:ℕ):ℤ) := by
    cases neg
    · refine ⟨gg+c <<< h.s,ff,rfl,?_⟩
      unfold vz sgZ; push_cast; simp only [cond_false]; ring
    · refine ⟨gg,ff+c <<< h.s,rfl,?_⟩
      unfold vz sgZ; push_cast; simp only [cond_true]; ring
  obtain ⟨g',f',hw,hz⟩ := hz
  rw [hw]
  show RawX h M σ _ (vz h p n uu vv g' f') _ _
  rw [hz]
  refine put_ok (t:=t) (t':=fun l => if l = 0 then ((c <<< h.s:ℕ):ℤ) else 0) (v:=fun _ => κ) s₀ s₁
    (fun l hl => ?_) ?_ ?_ fun i => ?_
  · have hl0 : l = 0 := by by_contra hn; exact hl (if_neg hn)
    subst hl0
    intro h₁
    exact absurd h₁ (not_le.mpr hf.E_pos)
  · unfold enc
    rw [sum_eq_single 0 (fun l _ hl => by simp [hl]) fun hn => absurd hL hn]
    simp
  · have : norm1 h.L (fun l => if l = 0 then ((c <<< h.s:ℕ):ℤ) else 0) = ((c <<< h.s:ℕ):ℤ) := by
      unfold norm1
      rw [sum_eq_single 0 (fun l _ hl => by simp [hl]) fun hn => absurd hL hn]
      show |if (0:ℕ) = 0 then ((c <<< h.s:ℕ):ℤ) else 0| = _
      rw [if_pos rfl]; exact abs_of_nonneg (Int.natCast_nonneg _)
    rw [this]
    show _ ≤ ((mm+c <<< h.s:ℕ):ℤ)
    push_cast
    linarith
  · show _ ≤ ((rm+e <<< h.s:ℕ):ℝ)
    have : pair h.L (lane h M (σ i)) (fun l => if l = 0 then ((c <<< h.s:ℕ):ℤ) else 0) = c*2^h.s := by
      unfold pair
      rw [sum_eq_single 0 (fun l _ hl => by simp [hl]) fun hn => absurd hL hn,lane_zero,Nat.shiftLeft_eq]
      simp
    rw [this,Nat.shiftLeft_eq]
    push_cast
    refine add_le_add (s₃ i) ?_
    have e₁ : κ*2^(2*h.s)-c*2^h.s = (κ*2^h.s-c)*2^h.s := by rw [two_mul,pow_add]; ring
    rw [e₁,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h.s)]
    exact mul_le_mul_of_nonneg_right hκ (by positivity)

theorem padT_ok {e : ℕ} {P : T} (hP : In h M σ x P) (hy : ∀ i, |y i-x i| *2^h.s ≤ e) : In h M σ y (padT e P) := by
  cases P with
  | bad => trivial
  | mk X u w z r =>
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  refine ⟨hP.lim,a,b,d,sa,sb,sd,hX,na,nb,nd,fun i => ?_⟩
  have h₁ := hx i
  have h₂ := hy i
  have h₂ : |(y i-x i)*2^h.s| ≤ e := by rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h.s)]; exact h₂
  show _ ≤ ((r+e:ℕ):ℝ)
  push_cast
  have e₁ : y i*2^h.s-(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d) =
    (x i*2^h.s-(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d))+(y i-x i)*2^h.s := by ring
  rw [e₁]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
theorem In.congr {P : T} (hP : In h M σ x P) (hxy : ∀ i, x i = y i) : In h M σ y P := by
  have : x = y := funext hxy
  rwa [this] at hP
theorem Raw.congr {A : W} (hP : Raw h M σ x A) (hxy : ∀ i, x i = y i) : Raw h M σ y A := by
  have : x = y := funext hxy
  rwa [this] at hP

theorem mul_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {P R : T} (hP : In h M σ x P) (hR : In h M σ y R) :
    In h M σ (fun i => x i*y i) (mul h P R) :=
  close_ok hf hσ (mulT_ok hf hσ false 1 (raw0 σ) hP hR) fun i => by simp [sg]
/-- Exact dyadic coefficient. -/
theorem coef_ok {c : ℕ} {κ : ℝ} (hκ : κ*2^h.s = c) : |κ*2^h.s-c| ≤ ((0:ℕ):ℝ) := by rw [hκ]; simp
theorem smul_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {P : T} (hP : In h M σ x P) {c : ℕ} {κ : ℝ} (hκ : κ*2^h.s = c) :
    In h M σ (fun i => κ*x i) (smul h c P) :=
  close_ok hf hσ (linT_ok hσ false (coef_ok hκ) (raw0 σ) hP) fun i => by simp [sg]
theorem mag_ok (hσ : ∀ i, |σ i| ≤ 1) {P : T} (hP : In h M σ x P) (hb : P ≠ T.bad) (i : ι) : |x i| *2^h.s ≤ (magT P:ℝ) := by
  cases P with
  | bad => exact absurd rfl hb
  | mk X u w z r => exact InX.mag hσ hP i

/-! ### The scalar shape -/
structure Scal (h S : Sh) : Prop where
  K : S.K = h.K
  k : S.k = h.k
  D : S.D = h.D
  nb : S.nb = 0
  nc : S.nc = 0
theorem pair_ext {a b : ℕ} {y : ℕ → ℝ} {f : ℕ → ℤ} (hf : ∀ l, a ≤ l → f l = 0) : pair (a+b) y f = pair a y f := by
  unfold pair
  rw [sum_range_add]
  have : ∑ s ∈ range b, (f (a+s):ℝ)*y (a+s) = 0 := sum_eq_zero fun s _ => by
    rw [hf _ (Nat.le_add_right _ _)]; simp
  rw [this,add_zero]
theorem norm1_ext {a b : ℕ} {f : ℕ → ℤ} (hf : ∀ l, a ≤ l → f l = 0) : norm1 (a+b) f = norm1 a f := by
  unfold norm1
  rw [sum_range_add]
  have : ∑ s ∈ range b, |f (a+s)| = 0 := sum_eq_zero fun s _ => by rw [hf _ (Nat.le_add_right _ _),abs_zero]
  rw [this,add_zero]
theorem upT_ok {S : Sh} (hf : h.Fits L₀) (hS : S.Fits L₀) (hs : Scal h S) {P : T} (hP : In S M σ x P) :
    In h M σ x (upT h S P) := by
  cases P with
  | bad => trivial
  | mk X u w z r =>
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  have hE : S.E = h.E := by rw [hf.E,hS.E,hs.D]
  have hL : S.L = h.E := by rw [hS.L,hs.nb,hs.nc,hE]; ring
  have hLh : h.L = h.E+h.E*(h.nb+h.nc) := by rw [hf.L]; ring
  have hsc : S.s = h.s := by rw [hf.s,hS.s]
  have b0 : ∀ l, b l = 0 := fun l => by
    by_contra hn
    have := (sb l hn).1.1
    rw [hs.nb] at this
    simp only [add_zero,mul_one] at this
    omega
  have d0 : ∀ l, d l = 0 := fun l => by
    by_contra hn
    have h₁ := (sd l hn)
    have h₂ := h₁.2.1
    rw [hs.nb,hE] at h₂
    have := h₁.1
    rw [hL] at this
    simp only [add_zero,mul_one] at h₂
    omega
  have a0 : ∀ l, h.E ≤ l → a l = 0 := fun l hl => by
    by_contra hn
    have := (sa l hn).1
    omega
  have hO : S.O ≤ h.O ∧ ((h.O-S.O:ℕ):ℤ) = (h.O:ℤ)-S.O := by
    have : S.O ≤ h.O := by
      rw [hf.O,hS.O,hL,hLh,encN_split,hs.K,hs.k]
      exact Nat.le_add_right _ _
    exact ⟨this,Nat.cast_sub this⟩
  have hla : ∀ i l, l < h.E → lane S M (σ i) l = lane h M (σ i) l := fun i l hl => by
    unfold lane
    rw [hE,Nat.div_eq_of_lt hl]
    simp [gam]
  refine ⟨by rw [hf.lim,←hs.k,←hS.lim]; exact hP.lim,a,b,d,fun l hl => ?_,fun l hl => absurd (b0 l) hl,fun l hl => absurd (d0 l) hl,?_,?_,?_,?_,fun i => ?_⟩
  · have := sa l hl
    rw [Sh.pa,hE,hs.D] at this
    exact this
  · show ((X+(h.O-S.O):ℕ):ℤ) = _
    push_cast [hO.2]
    have : enc h.K h.L (fun l => a l+b l+d l) = enc S.K S.L (fun l => a l+b l+d l) := by
      rw [hLh,hL,hs.K]
      exact enc_ext fun l hl => by beta_reduce; rw [a0 l hl,b0 l,d0 l]; rfl
    rw [this,hX]
    ring
  · rw [hLh,norm1_ext a0,←hL]; exact na
  · have : b = fun _ => 0 := funext b0
    rw [this,norm1_zero]
    exact Int.natCast_nonneg _
  · have : d = fun _ => 0 := funext d0
    rw [this,norm1_zero]
    exact Int.natCast_nonneg _
  · have h₁ := hx i
    have hb : b = fun _ => 0 := funext b0
    have hd : d = fun _ => 0 := funext d0
    simp only [hb,hd,pair_zero] at h₁ ⊢
    have h₂ : pair h.L (lane h M (σ i)) a = pair S.L (lane S M (σ i)) a := by
      rw [hLh,pair_ext a0,hL]
      unfold pair
      exact sum_congr rfl fun l hl => by rw [hla i l (mem_range.mp hl)]
    rw [h₂,←hsc]
    exact h₁

/-! ### Dropping the quadratic part -/
theorem lowX_ok (hf : h.Fits L₀) {X u w z r : ℕ} (hP : InX h M σ x X u w z r) :
    ∃ a b c : ℕ → ℤ, (∀ l, a l ≠ 0 → h.pa l) ∧ (∀ l, b l ≠ 0 → h.pb l ∧ Rb h M l) ∧
    ((lowX h X:ℕ):ℤ) = (h.O:ℤ) + enc h.K h.L (fun l => a l+b l+(fun _ => 0) l) ∧
    norm1 h.L a ≤ u ∧ norm1 h.L b ≤ w ∧ norm1 h.L c ≤ z ∧
    ∀ i, |x i*2^h.s - (pair h.L (lane h M (σ i)) a + pair h.L (lane h M (σ i)) b + pair h.L (lane h M (σ i)) c)| ≤ r := by
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  refine ⟨a,b,d,sa,sb,?_,na,nb,nd,hx⟩
  obtain ⟨hd,hD⟩ := InX.digits hf hP.lim na nb nd hX
  set N := h.E*(1+h.nb) with hN
  have hL : h.L = N+h.E*h.nc := by rw [hf.L,hN]; ring
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hu : ∀ l < h.L, (a l+b l+d l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt ((hd l hl).trans_le h₁) (by rw [hf.K]; omega)
  have h₂ : X &&& h.Ml = encN h.K h.L (fun l => if l < N then (a l+b l+d l+2^h.k).toNat else 0) := by
    rw [hD,hf.Ml,hL,encN_low (fun s hs => hu s (by omega)),encN_split]
    have h₃ : encN h.K (h.E*h.nc) (fun s => if N+s < N then (a (N+s)+b (N+s)+d (N+s)+2^h.k).toNat else 0) = 0 :=
      sum_eq_zero fun l _ => by simp
    rw [h₃,mul_zero,add_zero]
    exact encN_congr fun l hl => by rw [if_pos hl]
  show (((X &&& h.Ml)+h.OH:ℕ):ℤ) = _
  rw [h₂,hf.OH,encN_add',hf.O,enc_cast,enc_cast,enc_add]
  refine enc_congr fun l hl => ?_
  beta_reduce
  split_ifs with h₃
  · have h₄ : d l = 0 := z_of fun hq => by
      have := (sd l hq).2.1
      omega
    have h₅ := (abs_lt.mp ((hd l hl).trans_le h₁)).1
    push_cast
    rw [Int.toNat_of_nonneg (by linarith),h₄]
    ring
  · have h₄ : a l = 0 := z_of fun hq => by
      have h₅ := (sa l hq).1
      have : h.E ≤ N := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h₅ : b l = 0 := z_of fun hq => h₃ (sb l hq).1.1.2
    rw [h₄,h₅]
    push_cast
    ring
theorem cutT_ok (_ : h.Fits L₀) (_ : ∀ i, |σ i| ≤ 1) {P : T} (hP : In h M σ x P) : In h M σ x (cutT h P) := hP
theorem straight_ok (hf : h.Fits L₀) {P : T} (hP : In h M σ x P) : ∃ y, In h M σ y (straight h P) := by
  cases P with
  | bad => exact ⟨x,trivial⟩
  | mk X u w z r =>
  obtain ⟨a,b,c,sa,sb,hX,na,nb,nc,hx⟩ := lowX_ok hf hP
  have hl := hP.lim
  refine ⟨fun i => (pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b)/2^h.s,by omega,a,b,fun _ => 0,sa,sb,
    fun l hl => absurd rfl hl,hX,na,nb,by simp [norm1],fun i => ?_⟩
  beta_reduce
  rw [pair_zero,div_mul_cancel₀ _ (by positivity : (2:ℝ)^h.s ≠ 0)]
  simp
end W21
end

/- Source module: V21Cvt -/
@[expose] public section

/-! Conversion of the stored values, coefficient lists, and coarse values. -/
namespace W21
open W19 Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem cd_true {α : Type} {c : Bool} {t e : α} (h : c = true) : cd c t e = t := by subst h; rfl
theorem cd_false {α : Type} {c : Bool} {t e : α} (h : c = false) : cd c t e = e := by subst h; rfl
theorem cd_if {α : Type} (c : Bool) (t e : α) : cd c t e = if c then t else e := by cases c <;> rfl

/-- Digits `d m` at the lanes `E*(b0+q m)`. -/
def slot (E b0 : ℕ) (q : ℕ → ℕ) (l : List ℕ) (d : ℕ → ℤ) (s : ℕ) : ℤ := (l.map fun m => if s = E*(b0+q m) then d m else 0).sum
section slots
variable {E b0 L : ℕ} {q : ℕ → ℕ} {l : List ℕ} {d : ℕ → ℤ}
theorem slot_cons (m : ℕ) (s : ℕ) : slot E b0 q (m::l) d s = (if s = E*(b0+q m) then d m else 0)+slot E b0 q l d s := by
  simp [slot]
theorem slot_sum {R : Type} [CommRing R] (w : ℕ → R) (hL : ∀ m ∈ l, E*(b0+q m) < L) :
    ∑ s ∈ range L, ((slot E b0 q l d s:ℤ):R)*w s = (l.map fun m => ((d m:ℤ):R)*w (E*(b0+q m))).sum := by
  induction l with
  | nil => simp [slot]
  | cons m l ih =>
    simp only [slot_cons,List.map_cons,List.sum_cons]
    rw [←ih fun m hm => hL m (List.mem_cons_of_mem _ hm)]
    have h₁ : ∀ s, (((if s = E*(b0+q m) then d m else 0)+slot E b0 q l d s:ℤ):R)*w s =
        (if s = E*(b0+q m) then ((d m:ℤ):R)*w s else 0)+((slot E b0 q l d s:ℤ):R)*w s := by
      intro s
      split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl fun s _ => h₁ s,sum_add_distrib]
    congr 1
    rw [sum_ite_eq' (range L) (E*(b0+q m)),if_pos (mem_range.mpr (hL m (List.mem_cons_self ..)))]
theorem slot_enc (K : ℕ) (hL : ∀ m ∈ l, E*(b0+q m) < L) :
    enc K L (slot E b0 q l d) = (l.map fun m => d m*2^(K*(E*(b0+q m)))).sum := by
  have := slot_sum (R:=ℤ) (d:=d) (fun s => (2^K:ℤ)^s) hL
  simp only [Int.cast_id] at this
  unfold enc
  rw [this]
  congr 1
  exact List.map_congr_left fun m _ => by rw [←pow_mul]
theorem slot_pair (y : ℕ → ℝ) (hL : ∀ m ∈ l, E*(b0+q m) < L) :
    pair L y (slot E b0 q l d) = (l.map fun m => (d m:ℝ)*y (E*(b0+q m))).sum := slot_sum y hL
theorem slot_norm (L : ℕ) : norm1 L (slot E b0 q l d) ≤ (l.map fun m => |d m|).sum := by
  induction l with
  | nil => simp [slot,norm1]
  | cons m l ih =>
    have h₁ : slot E b0 q (m::l) d = fun s => (if s = E*(b0+q m) then d m else 0)+slot E b0 q l d s := by
      funext s; exact slot_cons m s
    rw [h₁,List.map_cons,List.sum_cons]
    refine norm1_add.trans (add_le_add ?_ ih)
    unfold norm1
    have h₂ : ∀ s, |if s = E*(b0+q m) then d m else 0| = if s = E*(b0+q m) then |d m| else 0 := fun s => by split_ifs <;> simp
    rw [sum_congr rfl fun s _ => h₂ s,sum_ite_eq' (range L) (E*(b0+q m))]
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
theorem slot_ne {s : ℕ} (hs : slot E b0 q l d s ≠ 0) : ∃ m ∈ l, s = E*(b0+q m) ∧ d m ≠ 0 := by
  induction l with
  | nil => exact absurd rfl hs
  | cons m l ih =>
    rw [slot_cons] at hs
    by_cases h₁ : slot E b0 q l d s = 0
    · rw [h₁,add_zero] at hs
      by_cases h₂ : s = E*(b0+q m)
      · rw [if_pos h₂] at hs
        exact ⟨m,List.mem_cons_self ..,h₂,hs⟩
      · exact absurd (if_neg h₂) hs
    · obtain ⟨m',h₂,h₃⟩ := ih h₁
      exact ⟨m',List.mem_cons_of_mem _ h₂,h₃⟩
theorem slot_id (hl : l.Nodup) (s : ℕ) : slot 1 0 (fun m => m) l d s = if s ∈ l then d s else 0 := by
  induction l with
  | nil => simp [slot]
  | cons m l ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hl
    rw [slot_cons,ih h₂,one_mul,zero_add]
    by_cases h₃ : s = m
    · subst h₃; simp [h₁]
    · simp [h₃]
end slots

theorem sums_abs (l : List ℕ) (F G : ℕ → ℝ) (hl : ∀ m ∈ l, |F m-G m| ≤ 1) : |(l.map F).sum-(l.map G).sum| ≤ (l.length:ℝ) := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have h₁ := ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
    have h₂ := hl m (List.mem_cons_self ..)
    have e : F m+(l.map F).sum-(G m+(l.map G).sum) = (F m-G m)+((l.map F).sum-(l.map G).sum) := by ring
    rw [e]
    push_cast
    exact (abs_add_le _ _).trans (by linarith)
theorem length_le {l : List ℕ} {n : ℕ} (h₁ : l.Nodup) (h₂ : ∀ m ∈ l, m < n) : l.length ≤ n := by
  rw [←List.toFinset_card_of_nodup h₁]
  have : l.toFinset ⊆ range n := fun m hm => mem_range.mpr (h₂ m (List.mem_toFinset.mp hm))
  simpa using card_le_card this

theorem enc_inj {k L : ℕ} {f g : ℕ → ℤ} (hf : ∀ l < L, |f l| < 2^k) (hg : ∀ l < L, |g l| < 2^k)
    (hfg : enc (k+1) L f = enc (k+1) L g) : ∀ l < L, f l = g l := by
  have h₁ := bias_eq hf
  have h₂ := bias_eq hg
  rw [hfg,h₂] at h₁
  have h₃ := encN_inj (fun s hs => toNat_lt (hg s hs) (Nat.lt_succ_self k)) (fun s hs => toNat_lt (hf s hs) (Nat.lt_succ_self k)) (by exact_mod_cast h₁)
  intro l hl
  have h₄ := h₃ l hl
  have h₅ := (abs_lt.mp (hf l hl)).1
  have h₆ := (abs_lt.mp (hg l hl)).1
  omega

/-- Old format against the new one. -/
structure FmFits (h : Sh) (f : Fm) (S : Shape) : Prop where
  K0 : f.K0 = S.F.k+1
  top0 : f.top0 = 2^(S.F.k+1)-1
  half0 : f.half0 = 2^S.F.k
  q : f.q = 56-h.s
  hq : f.hq = 2^(S.F.k-f.q)

theorem move_eq (h : Sh) (f : Fm) (q : ℕ → ℕ) (U b0 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → T) (l : List ℕ) :
    ∀ R N X Y w, move h f q U b0 l k R N X Y w =
      k (R+(l.map fun m => ((U >>> (f.K0*m)) &&& f.top0) <<< (f.K0*m)).sum) (N+(l.map fun m => f.half0 <<< (f.K0*m)).sum)
        (X+(l.map fun m => (((U >>> (f.K0*m)) &&& f.top0) >>> f.q) <<< (h.KE*(b0+q m))).sum) (Y+(l.map fun m => f.hq <<< (h.KE*(b0+q m))).sum)
        (w+(l.map fun m => (((U >>> (f.K0*m)) &&& f.top0) >>> f.q)-f.hq+(f.hq-(((U >>> (f.K0*m)) &&& f.top0) >>> f.q))).sum) := by
  induction l with
  | nil => intro R N X Y w; rfl
  | cons m l ih =>
    intro R N X Y w
    refine (ih _ _ _ _ _).trans ?_
    simp only [List.map_cons,List.sum_cons]
    congr 1 <;> exact Nat.add_assoc _ _ _

theorem cast_sum (l : List ℕ) (F : ℕ → ℕ) : (((l.map F).sum:ℕ):ℤ) = (l.map fun m => (F m:ℤ)).sum := by
  induction l with
  | nil => rfl
  | cons m l ih => simp [ih]
theorem sum_sub (l : List ℕ) (F G : ℕ → ℤ) : (l.map F).sum-(l.map G).sum = (l.map fun m => F m-G m).sum := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [List.map_cons,List.sum_cons]; rw [←ih]; ring

/-- What the moved digits of one old number are. -/
theorem moved {S : Shape} {f' : Fm} (hf : h.Fits S.L) (hS : S.Fits) (hF : FmFits h f' S) {N : ℤ} {f : ℕ → ℤ} {w : ℕ}
    (hN : N = enc (S.F.k+1) S.L f) (hw : norm1 S.L f ≤ w) (hl : w < S.lim) {l : List ℕ} (hd : l.Nodup) (hm : ∀ m ∈ l, m < S.L)
    {q : ℕ → ℕ} (b0 : ℕ) (hb : ∀ m ∈ l, h.E*(b0+q m) < h.L)
    (ck : S.F.raise N+(l.map fun m => f'.half0 <<< (f'.K0*m)).sum =
      S.F.off+(l.map fun m => ((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) <<< (f'.K0*m)).sum) :
    let d : ℕ → ℤ := fun m => f m/2^f'.q
    (((l.map fun m => (((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) >>> f'.q) <<< (h.KE*(b0+q m))).sum:ℕ):ℤ)-
      (((l.map fun m => f'.hq <<< (h.KE*(b0+q m))).sum:ℕ):ℤ) = enc h.K h.L (slot h.E b0 q l d) ∧
    norm1 h.L (slot h.E b0 q l d) ≤ (((l.map fun m => (((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) >>> f'.q)-f'.hq+
      (f'.hq-(((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) >>> f'.q))).sum:ℕ):ℤ) ∧
    (∀ s < S.L, f s = if s ∈ l then f s else 0) ∧ (∀ m, d m ≠ 0 → f m ≠ 0) := by
  intro d
  have hk := hS.wide
  have hq : f'.q ≤ S.F.k := by rw [hF.q,hf.s]; omega
  have hf' : ∀ s < S.L, |f s| < 2^S.F.k := fun s hs => by
    have h₁ : (w:ℤ) < 2^S.F.k := by rw [hS.lim] at hl; exact_mod_cast hl
    exact ((norm1_digit hs).trans hw).trans_lt h₁
  have hr := hS.fmt.raised hN hf'
  have dig : ∀ m ∈ l, (S.F.raise N >>> (f'.K0*m)) &&& f'.top0 = (f m+2^S.F.k).toNat := fun m hm' => by
    rw [hr,hF.K0,hF.top0]
    exact encN_digit (u:=fun s => (f s+2^S.F.k).toNat) (fun s hs => raised_lt (hf' s hs)) (hm m hm')
  have dig' : ∀ m ∈ l, (((((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) >>> f'.q:ℕ):ℤ)) = d m+2^(S.F.k-f'.q) := fun m hm' => by
    rw [dig m hm',Nat.shiftRight_eq_div_pow]
    have h₁ := (abs_lt.mp (hf' m (hm m hm'))).1
    push_cast
    rw [Int.toNat_of_nonneg (by linarith)]
    have h₂ : (2:ℤ)^S.F.k = 2^(S.F.k-f'.q)*2^f'.q := by rw [←pow_add]; congr 1; omega
    rw [h₂,Int.add_mul_ediv_right _ _ (by positivity)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [cast_sum,cast_sum,sum_sub,slot_enc h.K hb]
    congr 1
    refine List.map_congr_left fun m hm' => ?_
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_mul,dig' m hm',hF.hq,hf.KE]
    push_cast
    rw [mul_assoc h.K h.E]
    ring
  · refine (slot_norm h.L).trans (le_of_eq ?_)
    rw [cast_sum]
    congr 1
    refine List.map_congr_left fun m hm' => ?_
    have h₁ := dig' m hm'
    have h₂ : ((f'.hq:ℕ):ℤ) = 2^(S.F.k-f'.q) := by rw [hF.hq]; push_cast; rfl
    rw [←h₂] at h₁
    rw [abs_eq_max_neg]
    omega
  · have h₁ : enc (S.F.k+1) S.L f = enc (S.F.k+1) S.L (slot 1 0 (fun m => m) l f) := by
      rw [slot_enc _ (fun m hm' => by simpa using hm m hm')]
      have h₂ : ((S.F.raise N:ℕ):ℤ) = S.F.off+N := by
        rw [hr,←bias_eq hf',←hN]
        congr 1
        rw [hS.fmt.offset,enc_cast]
        push_cast
        rfl
      have h₃ : ((S.F.raise N:ℕ):ℤ)+(((l.map fun m => f'.half0 <<< (f'.K0*m)).sum:ℕ):ℤ) =
          S.F.off+(((l.map fun m => ((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) <<< (f'.K0*m)).sum:ℕ):ℤ) := by exact_mod_cast ck
      rw [h₂,cast_sum,cast_sum] at h₃
      have h₄ : N = (l.map fun m => (((((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) <<< (f'.K0*m):ℕ):ℤ))).sum-
          (l.map fun m => ((f'.half0 <<< (f'.K0*m):ℕ):ℤ)).sum := by linarith
      rw [←hN,h₄,sum_sub]
      congr 1
      refine List.map_congr_left fun m hm' => ?_
      have h₅ := (abs_lt.mp (hf' m (hm m hm'))).1
      rw [dig m hm',Nat.shiftLeft_eq,Nat.shiftLeft_eq,hF.half0,hF.K0]
      push_cast
      rw [Int.toNat_of_nonneg (by linarith),one_mul,zero_add]
      ring
    intro s hs
    have h₂ := enc_inj hf' (fun s hs => by
      rw [slot_id hd]
      split_ifs
      · exact hf' s hs
      · rw [abs_zero]; positivity) h₁ s hs
    rwa [slot_id hd] at h₂
  · intro m hm' h0
    exact hm' (by show f m/2^f'.q = 0; rw [h0]; simp)

theorem nosub (hf : h.Fits L₀) {u w z P N : ℕ} {a b c : ℕ → ℤ} (hl : u+w+z < h.lim) (na : norm1 h.L a ≤ u) (nb : norm1 h.L b ≤ w)
    (nc : norm1 h.L c ≤ z) (hP : (P:ℤ)-N = enc h.K h.L (fun l => a l+b l+c l)) :
    ((h.O+P-N:ℕ):ℤ) = (h.O:ℤ)+enc h.K h.L (fun l => a l+b l+c l) := by
  have h₁ : ∀ l < h.L, |a l+b l+c l| < 2^h.k := by
    intro l hl'
    have h₁ := norm1_digit (f:=a) hl'
    have h₂ := norm1_digit (f:=b) hl'
    have h₃ := norm1_digit (f:=c) hl'
    have h₄ := abs_add_three (a l) (b l) (c l)
    have h₅ : ((u+w+z:ℕ):ℤ) < ((h.lim:ℕ):ℤ) := by exact_mod_cast hl
    have h₆ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    rw [hf.lim] at h₅
    push_cast at h₅
    linarith
  have h₂ := bias_eq h₁
  rw [←hf.K,←hf.O] at h₂
  have h₃ : (0:ℤ) ≤ h.O+enc h.K h.L (fun l => a l+b l+c l) := by rw [h₂]; positivity
  omega

theorem gam_b (hf : h.Fits L₀) (M : Marks L₀) {m : ℕ} (hE : 0 < h.E) (hm : m ∈ h.marks) (σ : ℝ) : lane h M σ (h.E*(1+h.pm m)) = M.μ m := by
  unfold lane
  have h₁ := dm (e:=0) (b:=1+h.pm m) hE
  obtain ⟨p₁,p₂,_⟩ := hf.marks m hm
  rw [add_zero] at h₁
  rw [h₁.1,h₁.2,pow_zero,one_mul]
  unfold gam
  rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,p₂]
theorem gam_c (hf : h.Fits L₀) (M : Marks L₀) {m : ℕ} (hE : 0 < h.E) (hm : m ∈ h.prs) (σ : ℝ) : lane h M σ (h.E*(h.nb.succ+h.pq m)) = M.ν m := by
  unfold lane
  have h₁ := dm (e:=0) (b:=h.nb.succ+h.pq m) hE
  obtain ⟨p₁,p₂,_⟩ := hf.prs m hm
  rw [add_zero] at h₁
  rw [h₁.1,h₁.2,pow_zero,one_mul]
  unfold gam
  rw [if_neg (by omega),if_neg (by omega),show h.nb.succ+h.pq m-(1+h.nb) = h.pq m by omega,p₂]

theorem one_lane (hf : h.Fits L₀) (a : ℤ) : let f : ℕ → ℤ := fun l => if l = 0 then a else 0
    enc h.K h.L f = a ∧ norm1 h.L f = |a| ∧ (∀ l, f l ≠ 0 → h.pa l) ∧ ∀ (M : Marks L₀) σ, pair h.L (lane h M σ) f = a := by
  intro f
  have hL : 0 ∈ range h.L := mem_range.mpr (lt_of_lt_of_le hf.E_pos hf.E_le)
  refine ⟨?_,?_,fun l hl => ?_,fun M σ => ?_⟩
  · unfold enc
    rw [sum_eq_single 0 (fun l _ hl => by simp [f,hl]) fun hn => absurd hL hn]
    simp [f]
  · unfold norm1
    rw [sum_eq_single 0 (fun l _ hl => by simp [f,hl]) fun hn => absurd hL hn]
    simp [f]
  · have : l = 0 := by by_contra hn; exact hl (if_neg hn)
    subst this
    exact ⟨hf.E_pos,by simp⟩
  · unfold pair
    rw [sum_eq_single 0 (fun l _ hl => by simp [f,hl]) fun hn => absurd hL hn,lane_zero]
    simp [f]

theorem floor_int (a : ℤ) (q : ℕ) : |(a:ℝ)/2^q-((a/2^q:ℤ):ℝ)| ≤ 1 := floor_err a q
theorem pair_ite {L : ℕ} {y : ℕ → ℝ} {f : ℕ → ℤ} {l : List ℕ} (hd : l.Nodup) (hm : ∀ m ∈ l, m < L)
    (hs : ∀ s < L, f s = if s ∈ l then f s else 0) : pair L y f = (l.map fun m => (f m:ℝ)*y m).sum := by
  have h₁ : pair L y f = pair L y (slot 1 0 (fun m => m) l f) := by
    unfold pair
    refine sum_congr rfl fun s hs' => ?_
    rw [slot_id hd,←hs s (mem_range.mp hs')]
  rw [h₁,slot_pair y (fun m hm' => by simpa using hm m hm')]
  simp

theorem pos_le {l : List ℕ} {n : ℕ} {p o : ℕ → ℕ} (h₁ : l.Nodup) (h₂ : ∀ m ∈ l, p m < n ∧ o (p m) = m) : l.length ≤ n := by
  rw [←List.length_map (f:=p)]
  refine length_le (h₁.map_on fun a ha b hb e => ?_) fun x hx => ?_
  · rw [←(h₂ a ha).2,e,(h₂ b hb).2]
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    exact (h₂ m hm).1
theorem ofQ_ok {S : Shape} {M : Marks S.L} {f : Fm} (hf : h.Fits S.L) (hnb : h.nb ≠ 0) (hS : S.Fits) (hF : FmFits h f S) {x : ℝ} {A : Q}
    (hA : Mem S M 56 x A) : In h M σ (fun _ => x) (ofQ h f S A) := by
  unfold ofQ
  cases hc : (Nat.blt A.w S.lim && Nat.blt A.z S.lim)
  · trivial
  rw [Bool.and_eq_true] at hc
  have hw : A.w < S.lim := Nat.le_of_ble_eq_true hc.1
  have hz : A.z < S.lim := Nat.le_of_ble_eq_true hc.2
  obtain ⟨φ,γ,hon,hb,hc',nf,ng,hx⟩ := hA.ex
  have mL : ∀ m ∈ h.marks, m < S.L := fun m hm => (hf.marks m hm).2.2
  have pL : ∀ m ∈ h.prs, m < S.L := fun m hm => (hf.prs m hm).2.2
  have hE := hf.E_pos
  have mb : ∀ m ∈ h.marks, h.E*(1+h.pm m) < h.L := fun m hm => by
    rw [hf.L]; exact Nat.mul_lt_mul_of_pos_left (by have := (hf.marks m hm).1; omega) hE
  have pb : ∀ m ∈ h.prs, h.E*(h.nb.succ+h.pq m) < h.L := fun m hm => by
    rw [hf.L]; exact Nat.mul_lt_mul_of_pos_left (by have := (hf.prs m hm).1; omega) hE
  show In h M σ (fun _ => x) (ofQ2 h f S.F.off (raiseL S.F A.b) (raiseL S.F A.c) A.r A.a)
  rw [raiseL_eq,raiseL_eq]
  unfold ofQ2
  rw [move_eq]
  cases ck₁ : Nat.beq (Nat.add (S.F.raise A.b) (0+(h.marks.map fun m => f.half0 <<< (f.K0*m)).sum))
      (Nat.add S.F.off (0+(h.marks.map fun m => ((S.F.raise A.b >>> (f.K0*m)) &&& f.top0) <<< (f.K0*m)).sum))
  · trivial
  show In h M σ (fun _ => x) (move h f h.pq (S.F.raise A.c) (Nat.succ h.nb) h.prs _ 0 0 _ _ 0)
  rw [move_eq]
  cases ck₂ : Nat.beq (Nat.add (S.F.raise A.c) (0+(h.prs.map fun m => f.half0 <<< (f.K0*m)).sum))
      (Nat.add S.F.off (0+(h.prs.map fun m => ((S.F.raise A.c >>> (f.K0*m)) &&& f.top0) <<< (f.K0*m)).sum))
  · trivial
  have ck₁' := Nat.eq_of_beq_eq_true ck₁
  have ck₂' := Nat.eq_of_beq_eq_true ck₂
  simp only [zero_add,Nat.add_eq] at ck₁' ck₂'
  obtain ⟨a₁,a₂,a₃,a₄⟩ := moved hf hS hF hb nf hw hf.nodup mL 1 mb ck₁'
  obtain ⟨b₁,b₂,b₃,b₄⟩ := moved hf hS hF hc' ng hz hf.nodup' pL h.nb.succ pb ck₂'
  set X₁ := (h.marks.map fun m => (((S.F.raise A.b >>> (f.K0*m)) &&& f.top0) >>> f.q) <<< (h.KE*(1+h.pm m))).sum
  set Y₁ := (h.marks.map fun m => f.hq <<< (h.KE*(1+h.pm m))).sum
  set X₂ := (h.prs.map fun m => (((S.F.raise A.c >>> (f.K0*m)) &&& f.top0) >>> f.q) <<< (h.KE*(h.nb.succ+h.pq m))).sum
  set Y₂ := (h.prs.map fun m => f.hq <<< (h.KE*(h.nb.succ+h.pq m))).sum
  set w := (h.marks.map fun m => (((S.F.raise A.b >>> (f.K0*m)) &&& f.top0) >>> f.q)-f.hq+
      (f.hq-(((S.F.raise A.b >>> (f.K0*m)) &&& f.top0) >>> f.q))).sum
  set z := (h.prs.map fun m => (((S.F.raise A.c >>> (f.K0*m)) &&& f.top0) >>> f.q)-f.hq+
      (f.hq-(((S.F.raise A.c >>> (f.K0*m)) &&& f.top0) >>> f.q))).sum
  have key : ∀ (P N u : ℕ), (P:ℤ)-N = (X₁:ℤ)+X₂-(Y₁+Y₂)+A.a/2^f.q → |A.a/2^f.q| = (u:ℤ) →
      In h M σ (fun _ => x) (chk h (h.O+P-N) u (0+w) (0+z) ((A.r >>> f.q)+1+h.cnt)) := by
    intro P N u hPN hu
    rw [zero_add,zero_add]
    obtain ⟨o₁,o₂,o₃,o₄⟩ := one_lane hf (A.a/2^f.q)
    refine chk_ok fun hlim => ⟨hlim,_,_,_,o₃,fun l hl => ?_,fun l hl => ?_,nosub hf hlim (o₂.le.trans hu.le) a₂ b₂ ?_,o₂.le.trans hu.le,a₂,b₂,fun i => ?_⟩
    · obtain ⟨m,hm,rfl,hm'⟩ := slot_ne hl
      have h₁ := (hf.marks m hm).1
      have h₂ := dm (e:=0) (b:=1+h.pm m) hE
      rw [add_zero] at h₂
      refine ⟨⟨⟨Nat.le_mul_of_pos_right _ (by omega),Nat.mul_lt_mul_of_pos_left (by omega) hE⟩,by rw [h₂.2]; exact Nat.zero_le _⟩,fun _ _ => ?_⟩
      rw [h₂.1,Nat.add_sub_cancel_left]
      exact ⟨by rw [(hf.marks m hm).2.1]; exact hon m (a₄ m hm'),m,hm,rfl⟩
    · obtain ⟨m,hm,rfl,hm'⟩ := slot_ne hl
      have h₂ := dm (e:=0) (b:=h.nb.succ+h.pq m) hE
      rw [add_zero] at h₂
      exact ⟨pb m hm,Nat.mul_le_mul_left _ (by omega),by rw [h₂.2]; exact Nat.zero_le _⟩
    · rw [←enc_add h.K h.L (fun l => _+_),←enc_add,o₁,←a₁,←b₁,hPN]
      ring
    · rw [o₄,slot_pair _ mb,slot_pair _ pb]
      have g₁ : (h.marks.map fun m => ((φ m/2^f.q:ℤ):ℝ)*lane h M (σ i) (h.E*(1+h.pm m))).sum = (h.marks.map fun m => ((φ m/2^f.q:ℤ):ℝ)*M.μ m).sum := by
        congr 1
        exact List.map_congr_left fun m hm => by rw [gam_b hf M hE hm]
      have g₂ : (h.prs.map fun m => ((γ m/2^f.q:ℤ):ℝ)*lane h M (σ i) (h.E*(h.nb.succ+h.pq m))).sum = (h.prs.map fun m => ((γ m/2^f.q:ℤ):ℝ)*M.ν m).sum := by
        congr 1
        exact List.map_congr_left fun m hm => by rw [gam_c hf M hE hm]
      rw [g₁,g₂]
      have hp : (0:ℝ) < 2^f.q := by positivity
      have d₁ := sums_abs h.marks (fun m => (φ m:ℝ)*M.μ m/2^f.q) (fun m => ((φ m/2^f.q:ℤ):ℝ)*M.μ m) fun m _ => by
        have e : (φ m:ℝ)*M.μ m/2^f.q-((φ m/2^f.q:ℤ):ℝ)*M.μ m = ((φ m:ℝ)/2^f.q-((φ m/2^f.q:ℤ):ℝ))*M.μ m := by ring
        rw [e,abs_mul]
        exact mul_le_one₀ (floor_int _ _) (abs_nonneg _) (M.μ_le m)
      have d₂ := sums_abs h.prs (fun m => (γ m:ℝ)*M.ν m/2^f.q) (fun m => ((γ m/2^f.q:ℤ):ℝ)*M.ν m) fun m _ => by
        have e : (γ m:ℝ)*M.ν m/2^f.q-((γ m/2^f.q:ℤ):ℝ)*M.ν m = ((γ m:ℝ)/2^f.q-((γ m/2^f.q:ℤ):ℝ))*M.ν m := by ring
        rw [e,abs_mul]
        exact mul_le_one₀ (floor_int _ _) (abs_nonneg _) (M.ν_le m)
      have l₁ : (h.marks.length:ℝ) ≤ h.nb := by exact_mod_cast pos_le hf.nodup fun m hm => ⟨(hf.marks m hm).1,(hf.marks m hm).2.1⟩
      have l₂ : (h.prs.length:ℝ) ≤ h.nc := by exact_mod_cast pos_le hf.nodup' fun m hm => ⟨(hf.prs m hm).1,(hf.prs m hm).2.1⟩
      have l₃ : (1:ℝ)+h.nb+h.nc ≤ h.cnt := by exact_mod_cast hf.cnt
      have d₃ := floor_int A.a f.q
      have p₁ := pair_ite (y:=M.μ) hf.nodup mL a₃
      have p₂ := pair_ite (y:=M.ν) hf.nodup' pL b₃
      rw [p₁,p₂] at hx
      have hx' : |x*2^h.s-((A.a:ℝ)/2^f.q+(h.marks.map fun m => (φ m:ℝ)*M.μ m/2^f.q).sum+(h.prs.map fun m => (γ m:ℝ)*M.ν m/2^f.q).sum)| ≤
          ((A.r >>> f.q:ℕ):ℝ)+1 := by
        have e₁ : ∀ (l : List ℕ) (F : ℕ → ℝ), (l.map fun m => F m/2^f.q).sum = (l.map F).sum/2^f.q := fun l F => by
          induction l with
          | nil => simp
          | cons m l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
        have e₂ : (2:ℝ)^56 = 2^h.s*2^f.q := by rw [←pow_add,hF.q,hf.s]
        have e₃ : x*2^h.s-((A.a:ℝ)/2^f.q+(h.marks.map fun m => (φ m:ℝ)*M.μ m/2^f.q).sum+(h.prs.map fun m => (γ m:ℝ)*M.ν m/2^f.q).sum) =
            (x*2^56-(A.a+(h.marks.map fun m => (φ m:ℝ)*M.μ m).sum+(h.prs.map fun m => (γ m:ℝ)*M.ν m).sum))/2^f.q := by
          rw [e₁ h.marks (fun m => (φ m:ℝ)*M.μ m),e₁ h.prs (fun m => (γ m:ℝ)*M.ν m),e₂]
          field_simp
        rw [e₃,abs_div,abs_of_pos hp]
        exact ((div_le_div_iff_of_pos_right hp).mpr hx).trans (shift_nat _ _)
      push_cast
      rw [abs_le] at *
      constructor <;> linarith [d₁.1,d₁.2,d₂.1,d₂.2,d₃.1,d₃.2,hx'.1,hx'.2]
  cases hv : A.a with
  | ofNat a =>
    refine key (0+X₁+X₂+(a >>> f.q)) (0+Y₁+Y₂) (a >>> f.q) ?_ ?_
    · rw [hv,Nat.shiftRight_eq_div_pow]
      push_cast
      simp only [Int.ofNat_eq_coe]
      ring
    · rw [hv,Nat.shiftRight_eq_div_pow]
      push_cast
      simp only [Int.ofNat_eq_coe]
      exact abs_of_nonneg (by positivity)
  | negSucc a =>
    have e : (Int.negSucc a)/2^f.q = -(((a >>> f.q:ℕ):ℤ)+1) := by
      rw [Int.negSucc_ediv _ (by positivity),Nat.shiftRight_eq_div_pow]
      push_cast
      rfl
    refine key (0+X₁+X₂) (0+Y₁+Y₂+(a >>> f.q+1)) (a >>> f.q+1) ?_ ?_
    · rw [hv,e]
      push_cast
      ring
    · rw [hv,e,abs_neg,abs_of_nonneg (by positivity)]
      push_cast
      rfl
end W21
end

/- Source module: V21Lit -/
@[expose] public section

/-! Coefficient lists, constants and the constant digit. -/
namespace W21
open W19 Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem O_nonneg (hf : h.Fits L₀) {t : ℕ → ℤ} (ht : ∀ l < h.L, |t l| < 2^h.k) : (0:ℤ) ≤ h.O+enc h.K h.L t := by
  have h₂ := bias_eq ht
  rw [←hf.K,←hf.O] at h₂
  rw [h₂]; positivity
/-- Value of a coefficient list. -/
noncomputable def litV (l : List ℤ) (s : ℝ) : ℝ := ∑ j ∈ range l.length, (l.getD j 0:ℝ)*s^j
theorem litF_eq (h : Sh) (l : List ℤ) : ∀ q p n u, ∃ P N U : ℕ, litF h l q p n u = chk h (h.O+(p+P)-(n+N)) (u+U) 0 0 0 ∧
    (P:ℤ)-N = 2^q*enc h.K l.length (fun j => l.getD j 0) ∧ (U:ℤ) = ∑ j ∈ range l.length, |l.getD j 0| := by
  induction l with
  | nil => exact fun q p n u => ⟨0,0,0,rfl,by simp [enc],by simp⟩
  | cons a l ih =>
    intro q p n u
    have e : ∀ q, 2^q*enc h.K (a::l).length (fun j => (a::l).getD j 0) = 2^q*a+2^(q+h.K)*enc h.K l.length (fun j => l.getD j 0) := by
      intro q
      rw [List.length_cons,add_comm l.length 1,enc_split,pow_add]
      have h₁ : ∀ s, (a::l).getD (1+s) 0 = l.getD s 0 := fun s => by rw [add_comm]; rfl
      simp only [h₁]
      have h₂ : enc h.K 1 (fun j => (a::l).getD j 0) = a := by simp [enc]
      rw [h₂,mul_one]
      ring
    have e' : ∑ j ∈ range (a::l).length, |(a::l).getD j 0| = |a|+∑ j ∈ range l.length, |l.getD j 0| := by
      rw [List.length_cons,sum_range_succ']
      simp [add_comm]
    cases a with
    | ofNat a =>
      obtain ⟨P,N,U,h₁,h₂,h₃⟩ := ih (q+h.K) (p+a <<< q) n (u+a)
      refine ⟨a <<< q+P,N,a+U,?_,?_,?_⟩
      · refine h₁.trans ?_; congr 1 <;> omega
      · rw [e,←h₂,Nat.shiftLeft_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
      · rw [e',←h₃]; push_cast; simp
    | negSucc a =>
      obtain ⟨P,N,U,h₁,h₂,h₃⟩ := ih (q+h.K) p (n+(a+1) <<< q) (u+(a+1))
      refine ⟨P,(a+1) <<< q+N,(a+1)+U,?_,?_,?_⟩
      · refine h₁.trans ?_; congr 1 <;> omega
      · rw [e,←h₂,Nat.shiftLeft_eq,Int.negSucc_eq]; push_cast; ring
      · rw [e',←h₃,Int.negSucc_eq,abs_neg,abs_of_nonneg (by positivity)]; push_cast; ring

theorem lit_ok (hf : h.Fits L₀) (l : List ℤ) : In h M σ (fun i => litV l (σ i)/2^h.s) (lit h l) := by
  unfold lit
  cases hb : Nat.ble (List.length l) (Nat.succ h.D)
  · trivial
  have hlen : l.length ≤ h.D+1 := ble_true hb
  obtain ⟨P,N,U,h₁,h₂,h₃⟩ := litF_eq h l 0 0 0 0
  show In h M σ _ (litF h l 0 0 0 0)
  rw [h₁]
  have hE := hf.E
  have hEL := hf.E_le
  set f : ℕ → ℤ := fun j => if j < l.length then l.getD j 0 else 0 with hfd
  have hf0 : ∀ j, l.length ≤ j → f j = 0 := fun j hj => if_neg (by omega)
  have hL : h.L = l.length+(h.L-l.length) := by omega
  have e₁ : enc h.K h.L f = enc h.K l.length (fun j => l.getD j 0) := by
    rw [hL,enc_ext hf0]
    exact enc_congr fun j hj => if_pos hj
  have e₂ : norm1 h.L f = ∑ j ∈ range l.length, |l.getD j 0| := by
    rw [hL,norm1_ext hf0]
    exact sum_congr rfl fun j hj => by simp only [hfd,if_pos (mem_range.mp hj)]
  simp only [zero_add]
  refine chk_ok fun hlim => ⟨hlim,f,fun _ => 0,fun _ => 0,fun j hj => ?_,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,?_,?_,?_,?_,fun i => ?_⟩
  · have : j < l.length := by by_contra hn; exact hj (if_neg hn)
    exact ⟨by omega,by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  · refine nosub hf hlim ?_ (norm1_zero _).le (norm1_zero _).le ?_
    · rw [e₂,h₃]
    · have : enc h.K h.L (fun l => f l+0+0) = enc h.K h.L f := enc_congr fun l _ => by ring
      rw [this,e₁,h₂,pow_zero,one_mul]
  · rw [e₂,h₃]
  · exact (norm1_zero _).le
  · exact (norm1_zero _).le
  · rw [pair_zero,div_mul_cancel₀ _ (by positivity : (2:ℝ)^h.s ≠ 0),hL,pair_ext hf0]
    have : pair l.length (lane h M (σ i)) f = litV l (σ i) := by
      unfold pair litV
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      simp only [hfd,if_pos hj']
      unfold lane
      rw [Nat.div_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      simp [gam]
    rw [this]
    simp

/-- A constant. -/
theorem con_ok (hf : h.Fits L₀) {c e : ℕ} {κ : ℝ} (hc : c < h.lim) (hκ : |κ*2^h.s-c| ≤ e) :
    In h M σ (fun _ => κ) (T.mk (h.O+c) c 0 0 e) := by
  obtain ⟨o₁,o₂,o₃,o₄⟩ := one_lane hf (c:ℤ)
  refine ⟨by simpa using hc,_,fun _ => 0,fun _ => 0,o₃,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,?_,?_,(norm1_zero _).le,(norm1_zero _).le,fun i => ?_⟩
  · rw [←enc_add h.K h.L (fun l => _+_),←enc_add,o₁]
    have : enc h.K h.L (fun _ => 0) = 0 := by simp [enc]
    rw [this]; push_cast; ring
  · rw [o₂]; simp
  · rw [o₄,pair_zero]; simpa using hκ
theorem lim_pos (hf : h.Fits L₀) : 2^60 ≤ h.lim := by
  rw [hf.lim]
  have := hf.k
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
theorem u_real (hf : h.Fits L₀) : ((h.u:ℕ):ℝ) = 2^h.s := by rw [hf.u]; push_cast; rfl
theorem u_36 (hf : h.Fits L₀) : h.u = 2^40 := by rw [hf.u,hf.s]
/-- Zero. -/
theorem zero_ok (hf : h.Fits L₀) : In h M σ (fun _ => 0) (T.mk h.O 0 0 0 0) :=
  con_ok (c:=0) (e:=0) hf (by have := lim_pos hf; omega) (by simp)

theorem magT_big {P : T} {N : ℕ} (hN : N ≤ 2^199) (hP : magT P ≤ N) : P ≠ T.bad := by
  rintro rfl
  have : magT T.bad = 2^200 := by show 1606938044258990275541962092341162602522202993782792835301376 = 2^200; norm_num
  rw [this] at hP
  have h₁ : 2^200 = 2*2^199 := by rw [pow_succ]; ring
  have h₂ : 0 < 2^199 := by positivity
  omega
theorem mag_le (hσ : ∀ i, |σ i| ≤ 1) {P : T} (hP : In h M σ x P) {N : ℕ} (hN : N ≤ 2^199) (hm : magT P ≤ N) (i : ι) :
    |x i| *2^h.s ≤ (magT P:ℝ) := mag_ok hσ hP (magT_big hN hm) i

/-! ### The constant digit -/
theorem norm_rest {L : ℕ} (hL : 0 < L) (a : ℕ → ℤ) :
    norm1 L (fun l => if l = 0 then 0 else a l) = norm1 L a-|a 0| := by
  obtain ⟨n,rfl⟩ : ∃ n, L = n+1 := ⟨L-1,by omega⟩
  unfold norm1
  rw [sum_range_succ',sum_range_succ']
  simp
theorem pair_rest {L : ℕ} (hL : 0 < L) (a : ℕ → ℤ) {y : ℕ → ℝ} (hy : y 0 = 1) :
    pair L y (fun l => if l = 0 then 0 else a l) = pair L y a-a 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, L = n+1 := ⟨L-1,by omega⟩
  unfold pair
  rw [sum_range_succ',sum_range_succ']
  simp [hy]
theorem enc_rest {K L : ℕ} (hL : 0 < L) (a : ℕ → ℤ) :
    enc K L (fun l => if l = 0 then 0 else a l) = enc K L a-a 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, L = n+1 := ⟨L-1,by omega⟩
  unfold enc
  rw [sum_range_succ',sum_range_succ']
  simp
/-- The constant digit read off. -/
theorem dig0 (hf : h.Fits L₀) {X u w z : ℕ} {a b c : ℕ → ℤ} (hl : u+w+z < h.lim)
    (na : norm1 h.L a ≤ u) (nb : norm1 h.L b ≤ w) (nc : norm1 h.L c ≤ z) (sb : ∀ l, b l ≠ 0 → h.pb l) (sc : ∀ l, c l ≠ 0 → h.pc l)
    (hX : (X:ℤ) = (h.O:ℤ) + enc h.K h.L (fun l => a l+b l+c l)) :
    ((ap h X:ℕ):ℤ)-((an h X:ℕ):ℤ) = a 0 ∧ ((ap h X+an h X:ℕ):ℤ) = |a 0| := by
  obtain ⟨hd,hD⟩ := InX.digits hf hl na nb nc hX
  have hL : 0 < h.L := lt_of_lt_of_le hf.E_pos hf.E_le
  have b0 : b 0 = 0 := z_of fun hn => by have := (sb 0 hn).1.1; have := hf.E_pos; omega
  have c0 : c 0 = 0 := z_of fun hn => by have := (sc 0 hn).1; have := Nat.mul_pos hf.E_pos (show 0 < 1+h.nb by omega); omega
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h₂ := encN_digit (K:=h.K) (L:=h.L) (l:=0) (u:=fun l => (a l+b l+c l+2^h.k).toNat)
    (fun l hl => toNat_lt ((hd l hl).trans_le h₁) (by rw [hf.K]; omega)) hL
  beta_reduce at h₂
  rw [←hD,mul_zero,Nat.shiftRight_zero,b0,c0,←hf.top] at h₂
  have h₃ := (hd 0 hL).trans_le h₁
  rw [b0,c0,add_zero,add_zero] at h₃
  have h₄ := abs_lt.mp h₃
  have h₅ : ((X &&& h.top:ℕ):ℤ) = a 0+2^h.k := by
    rw [h₂]; simp only [add_zero]; exact Int.toNat_of_nonneg (by linarith)
  have h₆ : ((h.half:ℕ):ℤ) = 2^h.k := by rw [hf.half]; push_cast; rfl
  have h₇ : ap h X = (X &&& h.top)-h.half := rfl
  have h₈ : an h X = h.half-(X &&& h.top) := rfl
  rw [h₇,h₈,abs_eq_max_neg]
  constructor <;> omega
theorem InX.near0 (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {X u w z r : ℕ} (hP : InX h M σ x X u w z r) :
    ap h X+an h X ≤ u ∧ ∀ i, |x i*2^h.s-((ap h X:ℝ)-an h X)| ≤ ((u-(ap h X+an h X)+(w+z)+r:ℕ):ℝ) := by
  obtain ⟨a,b,c,sa,sb,sc,hX,na,nb,nc,hx⟩ := hP.ex
  obtain ⟨d₁,d₂⟩ := dig0 hf hP.lim na nb nc (fun l hl => (sb l hl).1) (fun l hl => (sc l hl).2) hX
  have hL : 0 < h.L := lt_of_lt_of_le hf.E_pos hf.E_le
  have h₁ : ap h X+an h X ≤ u := by
    have := (norm1_digit (f:=a) hL).trans na
    rw [←d₂] at this
    exact_mod_cast this
  refine ⟨h₁,fun i => ?_⟩
  have e₁ := pair_rest hL a (lane_zero h M (σ i))
  have e₂ : ((norm1 h.L (fun l => if l = 0 then 0 else a l):ℤ):ℝ) ≤ ((u-(ap h X+an h X):ℕ):ℝ) := by
    rw [norm_rest hL a,←d₂]
    have : norm1 h.L a-((ap h X+an h X:ℕ):ℤ) ≤ ((u-(ap h X+an h X):ℕ):ℤ) := by omega
    exact_mod_cast this
  have p₁ := (pair_le (L:=h.L) (f:=fun l => if l = 0 then 0 else a l) (lane_le h M (hσ i))).trans e₂
  have p₂ := (pair_le (L:=h.L) (f:=b) (lane_le h M (hσ i))).trans (by exact_mod_cast nb : (norm1 h.L b:ℝ) ≤ w)
  have p₃ := (pair_le (L:=h.L) (f:=c) (lane_le h M (hσ i))).trans (by exact_mod_cast nc : (norm1 h.L c:ℝ) ≤ z)
  have p₄ := hx i
  have d₃ : (ap h X:ℝ)-an h X = a 0 := by exact_mod_cast d₁
  rw [e₁] at p₁
  rw [d₃,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  rw [abs_le] at *
  constructor <;> linarith [p₁.1,p₁.2,p₂.1,p₂.2,p₃.1,p₃.2,p₄.1,p₄.2]

/-- A coarse constant value for one row. -/
theorem coarse_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {S : Shape} (M' : Marks S.L) {e : ℕ} (he : h.s+e ≤ 56) {P : T}
    (hP : In h M σ x P) (hg : good P = true) (i : ι) : Mem S M' 56 (x i/2^e) (coarse h e P) := by
  cases P with
  | bad => exact absurd hg (by simp [good,Tc])
  | mk X u w z r =>
  obtain ⟨h₁,h₂⟩ := InX.near0 hf hσ hP
  show Mem S M' 56 _ (Q.const (subZ (ap h X <<< (56-(h.s+e))) (an h X <<< (56-(h.s+e)))) ((u-(ap h X+an h X)+(w+z)+r) <<< (56-(h.s+e))))
  apply Mem.const
  rw [subZ_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  have hp : (0:ℝ) < 2^(56-(h.s+e)) := by positivity
  have e₁ : (2:ℝ)^56 = 2^h.s*2^e*2^(56-(h.s+e)) := by rw [←pow_add,←pow_add]; congr 1; omega
  have e₂ : x i/2^e*2^56-(((ap h X*2^(56-(h.s+e)):ℕ):ℤ)-((an h X*2^(56-(h.s+e)):ℕ):ℤ):ℤ) =
      (x i*2^h.s-((ap h X:ℝ)-an h X))*2^(56-(h.s+e)) := by
    rw [e₁]; push_cast; field_simp
  rw [e₂,abs_mul,abs_of_pos hp,Nat.cast_mul]
  push_cast
  have := h₂ i
  push_cast at this
  exact mul_le_mul_of_nonneg_right this hp.le
end W21
end

/- Source module: V21Exp -/
@[expose] public section

/-! Exponential and inverse. -/
namespace W21
open W19 Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => show (n+1)*fact n = _; rw [ih,Nat.factorial_succ]
theorem div_up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := (Nat.lt_div_mul_add (a:=a) hb).le
  have h₁ : (a:ℝ) ≤ ((a/b:ℕ):ℝ)*b+b := by exact_mod_cast this
  linarith
theorem div_near (a b : ℕ) (hb : 0 < b) : |(a:ℝ)/b-((a/b:ℕ):ℝ)| ≤ 1 := by
  have h₁ := div_up a b hb
  have h₂ : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := Nat.cast_div_le
  rw [abs_le]; constructor <;> linarith
theorem inv_fact (hf : h.Fits L₀) (n : ℕ) : |1/(n.factorial:ℝ)*2^h.s-((Nat.div h.u (fact n):ℕ):ℝ)| ≤ ((1:ℕ):ℝ) := by
  rw [fact_eq,←u_real hf,one_div_mul_eq_div,Nat.cast_one]
  exact div_near _ _ (Nat.factorial_pos n)

theorem horn_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {q : T} (hq : In h M σ x q) :
    ∀ (n : ℕ) (o : T) (v : ι → ℝ), In h M σ v o →
      In h M σ (fun i => (∑ j ∈ range n, x i^j/(j.factorial:ℝ))+x i^n*v i) (horn h q n o) := by
  intro n
  induction n with
  | zero => intro o v hv; exact hv.congr fun i => by simp
  | succ n ih =>
    intro o v hv
    have h₁ : In h M σ (fun i => 1/(n.factorial:ℝ)+x i*v i)
        (close h 0 (mulT h false 1 (conT h false (Nat.div h.u (fact n)) 1 (raw 0)) q o)) :=
      close_ok hf hσ (mulT_ok hf hσ false 1 (conT_ok hf false (inv_fact hf n) (raw0 σ)) hq hv) fun i => by simp [sg]
    refine (ih _ _ h₁).congr fun i => ?_
    rw [sum_range_succ,pow_succ]
    ring
theorem sqr_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {o : T} (ho : In h M σ x o) (n : ℕ) :
    In h M σ (fun i => x i^(2^n)) (sqr h n o) := by
  induction n with
  | zero => exact ho.congr fun i => by simp
  | succ n ih => exact (mul_ok hf hσ ih ih).congr fun i => by rw [←pow_add,pow_succ,mul_two]
theorem taylor1 {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) :
    |Real.exp t-∑ j ∈ range (n+1), t^j/(j.factorial:ℝ)| ≤ 2*|t|^(n+1)/((n+1).factorial:ℝ) := by
  refine (Real.exp_bound ht (Nat.succ_pos n)).trans ?_
  have h₁ : (0:ℝ) < (n+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h₂ : (((n+1).succ:ℕ):ℝ)/(((n+1).factorial:ℝ)*((n+1:ℕ):ℝ)) ≤ 2/((n+1).factorial:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h₁]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq (by simp only [Nat.succ_eq_add_one]; ring))
theorem abs_le1 (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {q : T} (hq : In h M σ x q) (hb : Nat.ble (magT q) h.u = true) (i : ι) :
    |x i| *2^h.s ≤ (magT q:ℝ) ∧ |x i| ≤ 1 := by
  have h₀ := ble_true hb
  have h₁ := mag_le hσ hq (N:=h.u) (by rw [u_36 hf]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)) h₀ i
  have h₂ : (magT q:ℝ) ≤ 2^h.s := by rw [←u_real hf]; exact_mod_cast h₀
  exact ⟨h₁,le_of_mul_le_mul_right (by linarith) (by positivity : (0:ℝ) < 2^h.s)⟩

theorem expS_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {q : T} (hq : In h M σ x q) (gn gm : ℕ) :
    In h M σ (fun i => Real.exp (2^gm*x i)) (expS h gn gm q) := by
  unfold expS
  cases hb : Nat.ble (magT q) h.u
  · trivial
  have hx := abs_le1 hf hσ hq hb
  have hu := u_36 hf
  have hl := lim_pos hf
  have h₁ := horn_ok hf hσ hq gn _ _ (con_ok hf (M:=M) (σ:=σ) (c:=Nat.div h.u (fact gn)) (e:=1)
    (lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [hu]; omega)) (inv_fact hf gn))
  refine (sqr_ok hf hσ (x:=fun i => Real.exp (x i)) (padT_ok h₁ fun i => ?_) gm).congr fun i => ?_
  · have h₂ : (∑ j ∈ range gn, x i^j/(j.factorial:ℝ))+x i^gn*(1/(gn.factorial:ℝ)) = ∑ j ∈ range (gn+1), x i^j/(j.factorial:ℝ) := by
      rw [sum_range_succ]; ring
    rw [h₂]
    have hp : (0:ℝ) < 2^h.s := by positivity
    have h₃ := mul_le_mul_of_nonneg_right (taylor1 (hx i).2 gn) hp.le
    refine h₃.trans ?_
    have h₄ : (0:ℝ) < (gn+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have h₅ : |x i|^(gn+1)*2^h.s ≤ (magT q:ℝ)^(gn+1)/2^(h.s*gn) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = (|x i| *2^h.s)^(gn+1) := by rw [mul_pow,←pow_mul,mul_add,pow_add,mul_one]; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (hx i).1 _
    have h₆ := div_up (2*magT q^(gn+1)) (fact (gn+1) <<< (h.s*gn)) (by rw [Nat.shiftLeft_eq,fact_eq]; positivity)
    refine le_trans ?_ (h₆.trans (le_of_eq (by push_cast; rfl)))
    rw [Nat.shiftLeft_eq,fact_eq]
    push_cast
    calc
      _ = 2/((gn+1).factorial:ℝ)*(|x i|^(gn+1)*2^h.s) := by ring
      _ ≤ 2/((gn+1).factorial:ℝ)*((magT q:ℝ)^(gn+1)/2^(h.s*gn)) := mul_le_mul_of_nonneg_left h₅ (by positivity)
      _ = _ := by field_simp
  · rw [←Real.exp_nat_mul]; push_cast; rfl

theorem half_coef (hf : h.Fits L₀) {m : ℕ} (hm : m ≤ h.s) : (1/2^m:ℝ)*2^h.s = ((h.u >>> m:ℕ):ℝ) := by
  rw [hf.u,Nat.shiftRight_eq_div_pow,Nat.pow_div hm (by norm_num),one_div_mul_eq_div]
  push_cast
  rw [div_eq_iff (by positivity),←pow_add]
  congr 1; omega
theorem two2_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {t : T} (ht : In h M σ x t) (hb : Nat.ble (magT t) h.u = true) :
    In h M σ (fun i => 2*Real.exp (x i)) (two2 h t) := by
  have hx := abs_le1 hf hσ ht hb
  have hu := u_real hf
  have c₂ : (2:ℝ)*2^h.s = ((Nat.mul 2 h.u:ℕ):ℝ) := by rw [FR.nmul,Nat.cast_mul,hu]; push_cast; rfl
  refine close_ok hf hσ (mulT_ok hf hσ false 1 (linT_ok hσ false (coef_ok c₂) (conT_ok hf false (coef_ok c₂) (raw0 σ)) ht) ht ht) fun i => ?_
  simp only [sg,cond_false]
  have h₁ := Real.exp_bound (hx i).2 (n:=3) (by norm_num)
  have h₂ : ∑ m ∈ range 3, x i^m/(m.factorial:ℝ) = 1+x i+x i^2/2 := by simp [sum_range_succ,Nat.factorial]
  rw [h₂] at h₁
  have h₃ : |2*Real.exp (x i)-(0+1*2+1*(2*x i)+1*((1:ℕ)*(x i*x i)))| ≤ |x i|^3/2 := by
    have e : 2*Real.exp (x i)-(0+1*2+1*(2*x i)+1*((1:ℕ)*(x i*x i))) = 2*(Real.exp (x i)-(1+x i+x i^2/2)) := by push_cast; ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₅ : |x i|^3*(((3:ℕ).succ:ℕ)/(((3:ℕ).factorial:ℕ)*(3:ℕ)):ℝ) ≤ |x i|^3/4 := by
      have : (((3:ℕ).succ:ℕ)/(((3:ℕ).factorial:ℕ)*(3:ℕ)):ℝ) ≤ 1/4 := by norm_num [Nat.factorial]
      calc
        _ ≤ |x i|^3*(1/4) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    linarith
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans ?_
  have h₆ := div_up (magT t^3) (2*(h.u*h.u)) (by rw [u_36 hf]; positivity)
  refine le_trans ?_ (h₆.trans (le_of_eq (by push_cast; rfl)))
  push_cast
  rw [hu,le_div_iff₀ (by positivity)]
  calc
    _ = (|x i| *2^h.s)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hx i).1 _
theorem halv_le (y n : ℕ) : ∀ t, halv y n t ≤ n := by
  induction n with
  | zero => intro t; exact le_rfl
  | succ n ih =>
    intro t
    show cd (Nat.ble y t) 0 (Nat.succ (halv y n (Nat.mul 2 t))) ≤ _
    cases Nat.ble y t
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _
theorem gx3_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {o t : T} (ho : In h M σ y o) (ht : In h M σ x t) (m : ℕ) :
    In h M σ (fun i => y i*(2*Real.exp (2^m*x i))) (gx3 h o t m) := by
  unfold gx3
  cases hb : Nat.ble (magT t) h.u
  · trivial
  have h₁ := two2_ok hf hσ ht hb
  cases m with
  | zero => exact (mul_ok hf hσ ho h₁).congr fun i => by simp
  | succ m =>
    have h₂ := smul_ok hf hσ h₁ (half_coef hf (m:=1) (by rw [hf.s]; norm_num))
    refine close_ok hf hσ (mulT_ok hf hσ false 2 (raw0 σ) ho (sqr_ok hf hσ h₂ (m+1))) fun i => ?_
    have e : (1/2^1*(2*Real.exp (x i)))^(2^(m+1)) = Real.exp (2^(m+1)*x i) := by
      rw [pow_one,←mul_assoc,one_div_mul_cancel (by norm_num),one_mul,←Real.exp_nat_mul]
      push_cast; rfl
    simp only [sg,cond_false,e]
    push_cast
    have : y i*(2*Real.exp (2^(m+1)*x i))-(0+1*(2*(y i*Real.exp (2^(m+1)*x i)))) = 0 := by ring
    rw [this]; simp

/-- Exponential of half a value, times a constant. -/
theorem gexp2_ok {S : Sh} (hf : h.Fits L₀) (hS : S.Fits L₀) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) {gn gm : ℕ} (hgm : gm < h.s)
    {fl fh : ℕ} {F : ℝ} (F₀ : 0 ≤ F) (F₁ : F ≤ 1) (hl : (fl:ℝ) ≤ F*2^62) (hh : F*2^62 ≤ fh) {P : T} (hP : In h M σ x P) :
    In h M σ (fun i => F*Real.exp (x i/2)) (gexp2 h S gn gm fl fh P) := by
  cases P with
  | bad => trivial
  | mk X u w z r =>
  obtain ⟨n₁,n₂⟩ := InX.near0 hf hσ hP
  show In h M σ _ (gx1 h S gn gm fl fh X u w z r (ap h X) (an h X))
  set A := ap h X with hA
  set B := an h X with hB
  have hu := u_36 hf
  have hs36 := hf.s
  have hp : (0:ℝ) < 2^h.s := by positivity
  unfold gx1
  cases c₁ : Nat.ble (Nat.add (Nat.mul 56 h.u) (Nat.add (Nat.add A (Nat.add (Nat.add w z) r)) (Nat.sub u B))) B
  swap
  · have c₁' : 56*h.u+(A+(w+z+r)+(u-B)) ≤ B := ble_true c₁
    refine (con_ok hf (c:=0) (e:=1) (κ:=0) (by have := lim_pos hf; omega) (by simp) : In h M σ (fun _ => (0:ℝ)) (T.mk (h.O+0) 0 0 0 1)) |> fun _ => ?_
    refine ⟨by have := lim_pos hf; show 0+0+0 < h.lim; omega,fun _ => 0,fun _ => 0,fun _ => 0,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,
      fun l hl => absurd rfl hl,by simp [enc],by simp [norm1],by simp [norm1],by simp [norm1],fun i => ?_⟩
    have h₁ : x i ≤ -56 := by
      have h₂ := (abs_le.mp (n₂ i)).2
      have h₃ : ((56*h.u+(A+(w+z+r)+(u-B)):ℕ):ℝ) ≤ (B:ℝ) := by exact_mod_cast c₁'
      have h₄ : (((u-(A+B)):ℕ):ℝ) ≤ ((u-B:ℕ):ℝ) := by exact_mod_cast (by omega : u-(A+B) ≤ u-B)
      have h₅ := u_real hf
      push_cast at h₂ h₃ h₄
      rw [h₅] at h₃
      have : x i*2^h.s ≤ -56*2^h.s := by
        have h₆ : ((u-(A+B):ℕ):ℝ) ≤ ((u-B:ℕ):ℝ) := by exact_mod_cast (by omega : u-(A+B) ≤ u-B)
        linarith
      exact le_of_mul_le_mul_right this hp
    have h₂ : Real.exp (x i/2) *2^40 ≤ 1 := by
      have h₃ : Real.exp (x i/2) ≤ Real.exp (-28) := Real.exp_le_exp.mpr (by linarith)
      have h₄ : (2:ℝ)^40 ≤ Real.exp 28 := by
        have h₅ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
        have h₆ : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        calc
          (2:ℝ)^40 ≤ 2.7^28 := by norm_num
          _ ≤ Real.exp 1^28 := pow_le_pow_left₀ (by norm_num) h₆ _
          _ = _ := by rw [←Real.exp_nat_mul]; norm_num
      have h₇ : Real.exp (-28:ℝ)*Real.exp 28 = 1 := by rw [←Real.exp_add]; simp
      calc
        _ ≤ Real.exp (-28)*Real.exp 28 := mul_le_mul h₃ h₄ (by positivity) (Real.exp_pos _).le
        _ = 1 := h₇
    simp only [pair_zero,add_zero,sub_zero]
    rw [abs_of_nonneg (by positivity),hs36]
    have h₃ : 0 ≤ Real.exp (x i/2)*2^40 := by positivity
    push_cast
    calc
      F*Real.exp (x i/2)*2^40 = F*(Real.exp (x i/2)*2^40) := by ring
      _ ≤ 1*1 := mul_le_mul F₁ h₂ h₃ (by norm_num)
      _ = 1 := by norm_num
  cases c₂ : Nat.ble (Nat.add A B) (Nat.shiftLeft h.u 7)
  · trivial
  have c₂' : A+B ≤ h.u <<< 7 := ble_true c₂
  show In h M σ _ (gx2 h S gn gm fl fh X (X &&& h.Ma) u w z r A B
      (FR.expI (subZ (A <<< (55-h.s)) (B <<< (55-h.s)))))
  obtain ⟨a,b,c,sa,sb,sc,hX,na,nb,nc,hx⟩ := hP.ex
  obtain ⟨d₁,d₂⟩ := dig0 hf hP.lim na nb nc (fun l hl => (sb l hl).1) (fun l hl => (sc l hl).2) hX
  rw [←hA,←hB] at d₁ d₂
  obtain ⟨hd,hD⟩ := InX.digits hf hP.lim na nb nc hX
  have pA := part_a hf hd hD sa (fun l hl => (sb l hl).1) (fun l hl => (sc l hl).2)
  have hEE : S.E = h.E := by rw [hf.E,hS.E,hs.D]
  have hSL : S.L = h.E := by rw [hS.L,hs.nb,hs.nc,hEE]; ring
  have hLh : h.L = h.E+h.E*(h.nb+h.nc) := by rw [hf.L]; ring
  have hSs : S.s = h.s := by rw [hf.s,hS.s]
  have hSO : S.O = h.Oa := by rw [hS.O,hf.Oa,hSL,hs.K,hs.k]
  have a0 : ∀ l, h.E ≤ l → a l = 0 := fun l hl => z_of fun hn => by have := (sa l hn).1; omega
  have hLp : 0 < h.L := lt_of_lt_of_le hf.E_pos hf.E_le
  -- the scalar polynomial without its constant
  set p : ι → ℝ := fun i => (pair h.L (lane h M (σ i)) a-a 0)/2^h.s with hpd
  have hq : In S M σ p (T.mk (Nat.sub (Nat.add (X &&& h.Ma) B) A) (Nat.sub u (Nat.add A B)) 0 0 0) := by
    set a' : ℕ → ℤ := fun l => if l = 0 then 0 else a l with ha'
    have h₁ : enc S.K S.L a' = enc h.K h.L a-a 0 := by
      rw [hSL,hs.K,enc_rest hf.E_pos a,hLh,enc_ext a0]
    have n' : norm1 S.L a' ≤ ((u-(A+B):ℕ):ℤ) := by
      rw [hSL,norm_rest hf.E_pos a,←d₂]
      have h₂ : norm1 h.E a = norm1 h.L a := by rw [hLh,norm1_ext a0]
      rw [h₂]
      omega
    have h₃ : (0:ℤ) ≤ S.O+enc S.K S.L a' := O_nonneg hS fun l hl => by
      have h₄ := (norm1_digit (f:=a') hl).trans n'
      have h₅ := hP.lim
      rw [hf.lim] at h₅
      have h₆ : ((u-(A+B):ℕ):ℤ) < 2^(h.k-2) := by
        have : u-(A+B) < 2^(h.k-2) := by omega
        exact_mod_cast this
      have h₇ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      rw [hs.k]; linarith
    refine ⟨?_,a',fun _ => 0,fun _ => 0,fun l hl => ?_,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,?_,n',(norm1_zero _).le,(norm1_zero _).le,fun i => ?_⟩
    · have h₅ := hP.lim
      rw [hS.lim,hs.k,←hf.lim]
      show u-(A+B)+0+0 < h.lim
      omega
    · have hl0 : l ≠ 0 := fun h0 => hl (if_pos h0)
      have : a l ≠ 0 := fun h0 => hl (by simp only [ha',if_neg hl0,h0])
      have := sa l this
      rw [Sh.pa,hEE,hs.D]
      exact this
    · have e₁ : enc S.K S.L (fun l => a' l+0+0) = enc S.K S.L a' := enc_congr fun l _ => by ring
      rw [e₁]
      rw [h₁,hSO] at h₃ ⊢
      show (((X &&& h.Ma)+B-A:ℕ):ℤ) = _
      omega
    · rw [hSs]
      simp only [hpd]
      rw [div_mul_cancel₀ _ hp.ne',pair_zero,hSL,pair_rest hf.E_pos a (lane_zero S M (σ i))]
      have : pair h.L (lane h M (σ i)) a = pair h.E (lane S M (σ i)) a := by
        rw [hLh,pair_ext a0]
        unfold pair
        refine sum_congr rfl fun l hl => ?_
        unfold lane
        rw [hEE,Nat.div_eq_of_lt (mem_range.mp hl)]
        simp [gam]
      rw [this]; simp
  have hE1 := expS_ok hS hσ (smul_ok hS hσ hq (half_coef hS (m:=gm+1) (by rw [hSs]; omega))) gn gm
  have hu' : S.u = h.u := by rw [hf.u,hS.u,hSs]
  -- the constant
  set κ : ℝ := F*Real.exp ((((A:ℝ)-B)/2^h.s)/2)/2 with hκ
  have hI := expI_ok (a:=subZ (A <<< (55-h.s)) (B <<< (55-h.s))) (by
    rw [subZ_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,hs36]
    rw [hu] at c₂'
    have h₁ : A+B ≤ 2^47 := by simpa using c₂'
    have h₂ : ((A+B:ℕ):ℝ) ≤ 2^47 := by exact_mod_cast h₁
    push_cast at h₂ ⊢
    have h₃ : (0:ℝ) ≤ A := Nat.cast_nonneg _
    have h₄ : (0:ℝ) ≤ B := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> norm_num <;> linarith)
  have earg : (((subZ (A <<< (55-h.s)) (B <<< (55-h.s)):ℤ)):ℝ)/2^56 = (((A:ℝ)-B)/2^h.s)/2 := by
    rw [subZ_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,hs36]
    push_cast; ring
  rw [earg,←FR.expI_eq] at hI
  set I := FR.expI (subZ (A <<< (55-h.s)) (B <<< (55-h.s))) with hId
  set C := Real.exp ((((A:ℝ)-B)/2^h.s)/2) with hC
  have hC0 : 0 < C := Real.exp_pos _
  set cl := (I.lo*fl) >>> (123-h.s) with hcl
  set ch := (I.hi*fh) >>> (123-h.s)+1 with hch
  have k₁ : κ*2^h.s ≤ ch := by
    have h₁ : F*C*2^122 ≤ ((I.hi*fh:ℕ):ℝ) := by
      push_cast
      calc
        F*C*2^122 = (C*2^60)*(F*2^62) := by ring
        _ ≤ _ := mul_le_mul hI.2 hh (by positivity) (Nat.cast_nonneg _)
    have h₂ := shift_nat (I.hi*fh) (123-h.s)
    have h₃ : κ*2^h.s = F*C*2^122/2^(123-h.s) := by rw [hκ,hs36]; ring
    rw [h₃,hch]
    push_cast at h₂ ⊢
    refine le_trans ?_ h₂
    rw [←Nat.cast_mul]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  have k₂ : (cl:ℝ) ≤ κ*2^h.s := by
    have h₁ : ((I.lo*fl:ℕ):ℝ) ≤ F*C*2^122 := by
      push_cast
      calc
        _ ≤ (C*2^60)*(F*2^62) := mul_le_mul hI.1 hl (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    have h₂ := shift_le (I.lo*fl) (123-h.s)
    have h₃ : κ*2^h.s = F*C*2^122/2^(123-h.s) := by rw [hκ,hs36]; ring
    rw [h₃]
    exact h₂.trans (div_le_div_of_nonneg_right h₁ (by positivity))
  have hcc : cl ≤ ch := by exact_mod_cast k₂.trans k₁
  have hco : |κ*2^S.s-ch| ≤ ((ch-cl:ℕ):ℝ) := by
    rw [hSs,Nat.cast_sub hcc,abs_le]
    constructor <;> linarith
  -- the rest
  set q : ι → ℝ := fun i => x i-pair h.L (lane h M (σ i)) a/2^h.s with hqd
  have hR : In h M σ q (T.mk (Nat.add (Nat.sub X (X &&& h.Ma)) h.Oa) 0 w z r) := by
    refine ⟨by have := hP.lim; omega,fun _ => 0,b,c,fun l hl => absurd rfl hl,sb,sc,?_,(norm1_zero _).le,nb,nc,fun i => ?_⟩
    · have hXA : X &&& h.Ma ≤ X := Nat.and_le_left
      show ((X-(X &&& h.Ma)+h.Oa:ℕ):ℤ) = _
      have e₁ : enc h.K h.L (fun l => 0+b l+c l) = enc h.K h.L (fun l => a l+b l+c l)-enc h.K h.L a := by
        rw [enc_sub]; exact enc_congr fun l _ => by ring
      rw [e₁,Nat.cast_add,Nat.cast_sub hXA,pA,hX]
      ring
    · simp only [hqd]
      rw [pair_zero]
      have e₁ : (x i-pair h.L (lane h M (σ i)) a/2^h.s)*2^h.s = x i*2^h.s-pair h.L (lane h M (σ i)) a := by field_simp
      rw [e₁]
      have := hx i
      have e₂ : x i*2^h.s-pair h.L (lane h M (σ i)) a-(0+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) c) =
        x i*2^h.s-(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) c) := by ring
      rw [e₂]; exact this
  have hmm := halv_le (Nat.add (Nat.add w z) r) 7 (Nat.shiftRight h.u 4)
  set m := halv (Nat.add (Nat.add w z) r) 7 (Nat.shiftRight h.u 4) with hm
  have hU := upT_ok hf hS hs (close_ok hS hσ (e:=0) (y:=fun i => κ*Real.exp (2^gm*(1/2^(gm+1)*p i))) (linT_ok hσ false hco (raw0 σ) hE1) fun i => by simp [sg])
  have fin := gx3_ok hf hσ hU (smul_ok hf hσ hR (half_coef hf (m:=m+1) (by rw [hs36]; omega))) m
  rw [hu'] at fin
  refine fin.congr fun i => ?_
  have e₁ : (2:ℝ)^gm*(1/2^(gm+1)*p i) = p i/2 := by rw [pow_succ]; field_simp; (try ring)
  have e₂ : (2:ℝ)^m*(1/2^(m+1)*q i) = q i/2 := by rw [pow_succ]; field_simp; (try ring)
  rw [e₁,e₂,hκ]
  have e₃ : x i/2 = (((A:ℝ)-B)/2^h.s)/2+p i/2+q i/2 := by
    have : (A:ℝ)-B = a 0 := by exact_mod_cast d₁
    simp only [hpd,hqd,this]
    ring
  rw [e₃,Real.exp_add,Real.exp_add]
  ring

/-! ### Inverse -/
theorem rest_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {f P : T} (h₁ : In h M σ y f) (h₂ : In h M σ x P) :
    In h M σ (fun i => 1-y i*x i) (rest h f P) :=
  close_ok hf hσ (mulT_ok hf hσ true 1 (conT_ok hf false (coef_ok (by rw [one_mul,u_real hf]) : |(1:ℝ)*2^h.s-(h.u:ℕ)| ≤ _) (raw0 σ)) h₁ h₂) fun i => by
    simp only [sg,cond_false,cond_true]
    have : 1-y i*x i-(0+1*1+-1*((1:ℕ)*(y i*x i))) = 0 := by push_cast; ring
    rw [this]; simp
theorem u_199 (hf : h.Fits L₀) : h.u ≤ 2^199 := by rw [u_36 hf]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
theorem inv1_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {f P : T} (h₁ : In h M σ y f) (h₂ : In h M σ x P) :
    In h M σ (fun i => 1/x i) (inv1 h f P) := by
  have hd := rest_ok hf hσ h₁ h₂
  show In h M σ _ (cd (Nat.ble (2*magT (rest h f P)) h.u) (padT (((2*magT (rest h f P))*magT f) >>> h.s+1) f) T.bad)
  cases hb : Nat.ble (2*magT (rest h f P)) h.u
  · trivial
  have hb' := ble_true hb
  have hm := mag_le hσ hd (u_199 hf) (by omega)
  have hfb : f ≠ T.bad := by
    rintro rfl
    exact magT_big (P:=rest h T.bad P) (u_199 hf) (by omega) rfl
  have hfm := mag_ok hσ h₁ hfb
  refine padT_ok h₁ fun i => ?_
  have hp : (0:ℝ) < 2^h.s := by positivity
  have h₃ : 2*(magT (rest h f P):ℝ) ≤ 2^h.s := by rw [←u_real hf]; exact_mod_cast hb'
  set d := 1-y i*x i with hdd
  have hm' : |d| *2^h.s ≤ (magT (rest h f P):ℝ) := hm i
  have h₄ : |d| ≤ 1/2 := by
    have : |d| *2^h.s ≤ 1/2*2^h.s := by linarith
    exact le_of_mul_le_mul_right this hp
  have h₅ := (abs_le.mp h₄).2
  have hx0 : x i ≠ 0 := by
    intro h0
    rw [hdd,h0] at h₅
    norm_num at h₅
  have e : 1/x i-y i = d/x i := by rw [hdd]; field_simp; (try ring)
  have h₆ : 1/2 ≤ |y i| *|x i| := by
    rw [←abs_mul]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have h₇ : |1/x i-y i| ≤ 2*|d| *|y i| := by
    rw [e,abs_div,div_le_iff₀ (abs_pos.mpr hx0)]
    nlinarith [abs_nonneg d]
  refine (mul_le_mul_of_nonneg_right h₇ hp.le).trans ?_
  have h₈ := shift_nat (2*magT (rest h f P)*magT f) h.s
  push_cast at h₈ ⊢
  refine le_trans ?_ h₈
  rw [le_div_iff₀ hp]
  have := mul_le_mul hm' (hfm i) (by positivity) (Nat.cast_nonneg _)
  linarith
theorem inv_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {f P : T} (h₁ : In h M σ y f) (h₂ : In h M σ x P) :
    In h M σ (fun i => 1/x i) (inv h f P) ∧ (good (inv h f P) = true → ∀ i, x i ≠ 0) := by
  have hd := rest_ok hf hσ h₁ h₂
  set D := rest h f P with hD
  have e : inv h f P = cd (Nat.ble (Nat.succ (magT D)) h.u)
    (mul h f (close h (magT D^3/(h.u*(h.u-magT D))+1)
      (mulT h false 1 (linT h false h.u 0 (conT h false h.u 0 (raw 0)) D) D D))) T.bad := rfl
  rw [e]
  cases hb : Nat.ble (Nat.succ (magT D)) h.u
  · exact ⟨trivial,fun hg => absurd hg (by simp [good,Tc,cd])⟩
  have hb' : magT D+1 ≤ h.u := ble_true hb
  have hm := mag_le hσ hd (u_199 hf) (by omega : magT D ≤ h.u)
  have hp : (0:ℝ) < 2^h.s := by positivity
  have hu := u_real hf
  have hlt : ∀ i, |1-y i*x i| < 1 := fun i => by
    have h₃ : (magT D:ℝ)+1 ≤ 2^h.s := by rw [←hu]; exact_mod_cast hb'
    have h₄ := hm i
    exact lt_of_mul_lt_mul_right (by linarith : |1-y i*x i| *2^h.s < 1*2^h.s) hp.le
  have hx0 : ∀ i, x i ≠ 0 := fun i h0 => by
    have := hlt i
    rw [h0] at this
    norm_num at this
  refine ⟨?_,fun _ => hx0⟩
  have c₁ : (1:ℝ)*2^h.s = ((h.u:ℕ):ℝ) := by rw [one_mul,hu]
  have h₃ : In h M σ (fun i => 1/(y i*x i)) (close h (magT D^3/(h.u*(h.u-magT D))+1)
      (mulT h false 1 (linT h false h.u 0 (conT h false h.u 0 (raw 0)) D) D D)) := by
    refine close_ok hf hσ (mulT_ok hf hσ false 1 (linT_ok hσ false (coef_ok c₁) (conT_ok hf false (coef_ok c₁) (raw0 σ)) hd) hd hd) fun i => ?_
    simp only [sg,cond_false]
    set d := 1-y i*x i with hdd
    have h₄ := hlt i
    have h₅ : 0 < 1-|d| := by linarith
    have h₆ : 1-|d| ≤ |1-d| := by
      have := abs_sub_abs_le_abs_sub (1:ℝ) d
      rwa [abs_one] at this
    have h₇ : (1:ℝ)-d ≠ 0 := by
      intro h0; rw [h0,abs_zero] at h₆; linarith
    have e₁ : y i*x i = 1-d := by rw [hdd]; ring
    have e₂ : 1/(1-d)-(0+1*1+1*(1*d)+1*((1:ℕ)*(d*d))) = d^3/(1-d) := by
      rw [eq_div_iff h₇,sub_mul,one_div_mul_cancel h₇]; push_cast; ring
    rw [e₁,e₂,abs_div,abs_pow]
    have h₈ := div_up (magT D^3) (h.u*(h.u-magT D)) (Nat.mul_pos (by omega) (by omega))
    refine le_trans ?_ (h₈.trans (le_of_eq (by push_cast; rfl)))
    rw [Nat.cast_mul,Nat.cast_sub (by omega),hu,Nat.cast_pow]
    have h₉ : (0:ℝ) < 2^h.s-magT D := by
      have : (magT D:ℝ)+1 ≤ 2^h.s := by rw [←hu]; exact_mod_cast hb'
      linarith
    have hm' : |d| *2^h.s ≤ (magT D:ℝ) := hm i
    calc
      |d|^3/|1-d| *2^h.s ≤ |d|^3/(1-|d|)*2^h.s :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h₅ h₆) hp.le
      _ = (|d| *2^h.s)^3/(2^h.s*(2^h.s-|d| *2^h.s)) := by
        have : (2:ℝ)^h.s-|d| *2^h.s = 2^h.s*(1-|d|) := by ring
        rw [this]
        field_simp
        (try ring)
      _ ≤ _ := by
        refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hm' 3) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  refine (mul_ok hf hσ h₁ h₃).congr fun i => ?_
  have hy0 : y i ≠ 0 := fun h0 => by
    have := hlt i
    rw [h0] at this
    norm_num at this
  have := hx0 i
  field_simp
end W21
end

/- Source module: V21Sh -/
@[expose] public section

/-! The shifted observation points of a block and their derivative. -/
namespace W21
open W19 W19.Cube Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h S : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]
theorem sg_mul_abs (b : Bool) (x : ℝ) : |sg b*x| = |x| := by rw [abs_mul,sg_abs,one_mul]

/-- `exp (∓ n σ/H)`. -/
theorem mesh1_ok {P : Panel} {g : Blk} (hS : S.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hH : 0 < P.H) (hn : g.n ≤ 8*P.H) (hgm : g.gm < S.s) (neg : Bool) :
    In S M σ (fun i => Real.exp (sg neg*((g.n:ℝ)*σ i/P.H))) (mesh1 S P g neg) := by
  set hw := (g.n <<< (S.s+1))/P.H with hhw
  have hs36 := hS.s
  have hD := hS.D
  have hE := hS.E
  have hEL := hS.E_le
  have hw0 : hw ≤ 2^45 := by
    rw [hhw,Nat.shiftLeft_eq,hs36]
    refine Nat.div_le_of_le_mul ?_
    calc
      _ ≤ 8*P.H*2^(40+1) := Nat.mul_le_mul_right _ hn
      _ = P.H*2^44 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by norm_num)
  have hlim := lim_pos hS
  have hp : (0:ℝ) < 2^S.s := by positivity
  have h1L : 1 ∈ range S.L := mem_range.mpr (by omega)
  set d : ℤ := sgZ neg*hw with hd
  set f : ℕ → ℤ := fun l => if l = 1 then d else 0 with hf
  have abs_d : |d| = hw := by rw [hd,abs_mul,sgZ_abs,one_mul]; simp
  have enc_f : enc S.K S.L f = d*2^S.K := by
    unfold enc
    rw [sum_eq_single 1 (fun l _ hl => by simp [hf,hl]) fun hn => absurd h1L hn]; simp [hf]
  have nrm : norm1 S.L f = hw := by
    unfold norm1
    rw [sum_eq_single 1 (fun l _ hl => by simp [hf,hl]) fun hn => absurd h1L hn]; simp [hf,abs_d]
  have hq : In S M σ (fun i => sg neg*(2*((g.n:ℝ)*σ i/P.H))) (T.mk (cd neg (Nat.sub S.O (Nat.shiftLeft hw S.K)) (Nat.add S.O (Nat.shiftLeft hw S.K))) hw 0 0 1) := by
    refine ⟨by omega,f,fun _ => 0,fun _ => 0,fun l hl => ?_,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,?_,nrm.le,(norm1_zero _).le,(norm1_zero _).le,fun i => ?_⟩
    · have : l = 1 := by by_contra hn; exact hl (if_neg hn)
      subst this
      exact ⟨by omega,by rw [Nat.mod_eq_of_lt (by omega)]; exact hD⟩
    · have e₁ : enc S.K S.L (fun l => f l+0+0) = d*2^S.K := by rw [←enc_f]; exact enc_congr fun l _ => by ring
      rw [e₁]
      have h₀ : (0:ℤ) ≤ S.O+enc S.K S.L f := O_nonneg hS fun l hl => by
        have h₁ := (norm1_digit (f:=f) hl).trans nrm.le
        have h₂ : (hw:ℤ) < 2^60 := by
          have : hw < 2^60 := by omega
          exact_mod_cast this
        have h₃ : (2:ℤ)^60 ≤ 2^S.k := pow_le_pow_right₀ (by norm_num) (by have := hS.k; omega)
        linarith
      rw [enc_f] at h₀
      cases neg
      · show ((S.O+hw <<< S.K:ℕ):ℤ) = _
        rw [Nat.shiftLeft_eq,hd]; push_cast; simp [sgZ]
      · show ((S.O-hw <<< S.K:ℕ):ℤ) = _
        have e₂ : d*2^S.K = -((hw <<< S.K:ℕ):ℤ) := by rw [Nat.shiftLeft_eq,hd]; push_cast; simp [sgZ]
        rw [e₂] at h₀ ⊢
        omega
    · have e₁ : pair S.L (lane S M (σ i)) f = d*σ i := by
        unfold pair
        rw [sum_eq_single 1 (fun l _ hl => by simp [hf,hl]) fun hn => absurd h1L hn]
        simp only [hf,if_true]
        unfold lane
        rw [Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
        simp [gam]
      rw [e₁,pair_zero]
      have h₁ := div_near (g.n <<< (S.s+1)) P.H hH
      have h₂ : (d:ℝ) = sg neg*hw := by rw [hd]; push_cast; rw [sg_cast]
      have e₂ : sg neg*(2*((g.n:ℝ)*σ i/P.H))*2^S.s-(d*σ i+0+0) = sg neg*((((g.n <<< (S.s+1):ℕ):ℝ)/P.H-hw)*σ i) := by
        rw [h₂,Nat.shiftLeft_eq]; push_cast; ring
      rw [e₂,sg_mul_abs,abs_mul]
      simpa using mul_le_one₀ h₁ (abs_nonneg _) (hσ i)
  have h₁ := expS_ok hS hσ (smul_ok hS hσ hq (half_coef hS (m:=g.gm+1) (by omega))) g.gn g.gm
  refine (h₁ : In S M σ _ (mesh1 S P g neg)).congr fun i => ?_
  congr 1
  rw [pow_succ]; field_simp

/-- One logistic step. -/
theorem stepV_ok (hS : S.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {E f : T} {e : ι → ℝ} (hE : In S M σ e E) (hf : ∃ v, In S M σ v f)
    {t : ℤ} (ht₀ : t ≤ 0) (ht₁ : -(2:ℝ)^62 ≤ t) {v : ℝ} (hv : |v*2^56-t| ≤ 1) :
    In S M σ (fun i => 1/(1+Real.exp v*e i)) (stepV S E f (FR.expI t)) := by
  obtain ⟨w,hw⟩ := hf
  have hI := expI_ok (a:=t) (by rw [abs_le]; exact ⟨ht₁,(by exact_mod_cast ht₀ : (t:ℝ) ≤ 0).trans (by norm_num)⟩)
  rw [←FR.expI_eq] at hI
  set I := FR.expI t
  set ch := I.hi >>> (60-S.s)+2 with hch
  set cl := Nat.pred (I.lo >>> (60-S.s)) with hcl
  have hs36 := hS.s
  set A := Real.exp ((t:ℝ)/2^56) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hA1 : A ≤ 1 := by
    rw [hA]; apply Real.exp_le_one_iff.mpr
    have : (t:ℝ) ≤ 0 := by exact_mod_cast ht₀
    exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
  have hd : |v-(t:ℝ)/2^56| ≤ 1/2^56 := by
    have e₁ : v-(t:ℝ)/2^56 = (v*2^56-t)/2^56 := by field_simp
    rw [e₁,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^56)]
    exact div_le_div_of_nonneg_right hv (by positivity)
  have hdiff : |Real.exp v-A| *2^40 ≤ 1 := by
    have e₁ : Real.exp v-A = A*(Real.exp (v-(t:ℝ)/2^56)-1) := by
      rw [mul_sub,hA,←Real.exp_add]; ring_nf
    have h₁ := Real.abs_exp_sub_one_le (x:=v-(t:ℝ)/2^56) (hd.trans (by norm_num))
    rw [e₁,abs_mul,abs_of_pos hA0]
    have h₂ : |Real.exp (v-(t:ℝ)/2^56)-1| ≤ 2*(1/2^56) := h₁.trans (by linarith)
    have h₃ : A*|Real.exp (v-(t:ℝ)/2^56)-1| ≤ 1*(2*(1/2^56)) := mul_le_mul hA1 h₂ (abs_nonneg _) (by norm_num)
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans (by norm_num)
  have k₁ : A*2^40 ≤ ((I.hi >>> (60-S.s):ℕ):ℝ)+1 := by
    have := shift_nat I.hi (60-S.s)
    refine le_trans ?_ this
    rw [le_div_iff₀ (by positivity),hs36]
    calc
      _ = A*2^60 := by ring
      _ ≤ _ := hI.2
  have k₂ : ((I.lo >>> (60-S.s):ℕ):ℝ) ≤ A*2^40 := by
    refine (shift_le _ _).trans ?_
    rw [div_le_iff₀ (by positivity),hs36]
    calc
      _ ≤ A*2^60 := hI.1
      _ = _ := by ring
  have hdiff' : |Real.exp v*2^40-A*2^40| ≤ 1 := by
    rw [←sub_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^40)]; exact hdiff
  have k₃ : (cl:ℝ) ≤ Real.exp v*2^40 := by
    have h₁ := (abs_le.mp hdiff').1
    rcases Nat.eq_zero_or_pos (I.lo >>> (60-S.s)) with h0 | h0
    · rw [hcl,h0]; simp; positivity
    · have : (cl:ℝ)+1 ≤ ((I.lo >>> (60-S.s):ℕ):ℝ) := by
        have : cl+1 ≤ I.lo >>> (60-S.s) := by rw [hcl]; exact (Nat.succ_pred_eq_of_pos h0).le
        exact_mod_cast this
      linarith
  have k₄ : Real.exp v*2^40 ≤ ch := by
    have h₁ := (abs_le.mp hdiff').2
    rw [hch]; push_cast; linarith
  have hcc : cl ≤ ch := by exact_mod_cast k₃.trans k₄
  have hco : |Real.exp v*2^S.s-ch| ≤ ((ch-cl:ℕ):ℝ) := by
    rw [hs36,Nat.cast_sub hcc,abs_le]
    constructor <;> linarith
  refine inv1_ok hS hσ hw (close_ok hS hσ (linT_ok hσ false hco (conT_ok hS false (coef_ok (κ:=1) (by rw [one_mul,u_real hS])) (raw0 σ)) hE) fun i => ?_)
  simp [sg]

theorem lg_eq (u : ℝ) : 1/(1+Real.exp (-u)) = lg u := rfl
theorem lg_eq' (u : ℝ) : 1/(1+Real.exp u) = 1-lg u := by rw [←lg_neg,←lg_eq,neg_neg]

theorem step2_ok (hf : h.Fits L₀) (hS : S.Fits L₀) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) {b q : T} {δ : ℝ} {g u : ι → ℝ}
    (hb : In h M σ (fun _ => δ) b) (hq : In S M σ g q) (hg : ∀ i, (bif neg then 1-g i else g i) = lg (u i))
    {Y J : W} {a₁ a₂ : ι → ℝ} (h₁ : Raw h M σ a₁ Y) (h₂ : Raw h M σ a₂ J) :
    Raw h M σ (fun i => a₁ i+δ*lg (u i)) (step3 h S neg b q Y J).1 ∧ Raw h M σ (fun i => a₂ i+δ*bell (u i)) (step3 h S neg b q Y J).2 := by
  have hq' : In S M σ (fun i => 1-g i) (close S 0 (linT S true S.u 0 (conT S false S.u 0 (raw 0)) q)) :=
    close_ok hS hσ (linT_ok hσ true (coef_ok (κ:=1) (by rw [one_mul,u_real hS])) (conT_ok hS false (coef_ok (κ:=1) (by rw [one_mul,u_real hS])) (raw0 σ)) hq) fun i => by
      simp only [sg,cond_false,cond_true]
      have : 1-g i-(0+1*1+-1*(1*g i)) = 0 := by ring
      rw [this]; simp
  constructor
  · have h₃ : In S M σ (fun i => lg (u i)) (cd neg (close S 0 (linT S true S.u 0 (conT S false S.u 0 (raw 0)) q)) q) := by
      cases neg
      · exact hq.congr hg
      · exact hq'.congr hg
    exact (mulT_ok hf hσ false 1 h₁ (upT_ok hf hS hs h₃) hb).congr fun i => by simp [sg]; ring
  · have h₃ : In S M σ (fun i => bell (u i)) (close S 0 (mulT S false 2 (raw 0) q (close S 0 (linT S true S.u 0 (conT S false S.u 0 (raw 0)) q)))) :=
      close_ok hS hσ (mulT_ok hS hσ false 2 (raw0 σ) hq hq') fun i => by
        have : bell (u i) = 2*(g i*(1-g i)) := by
          unfold bell
          rw [←hg i]
          cases neg <;> simp <;> ring
        rw [this]; simp [sg]
    exact (mulT_ok hf hσ false 1 h₂ (upT_ok hf hS hs h₃) hb).congr fun i => by simp [sg]; ring

theorem exp32 {u : ℝ} (hu : 31 ≤ u) : Real.exp (-u)*2^40 ≤ 1/2 := by
  have h₁ : Real.exp (-u) ≤ Real.exp (-31) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : (2:ℝ)^41 ≤ Real.exp 31 := by
    have h₆ : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc
      (2:ℝ)^41 ≤ 2.7^31 := by norm_num
      _ ≤ Real.exp 1^31 := pow_le_pow_left₀ (by norm_num) h₆ _
      _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have h₇ : Real.exp (-31:ℝ)*Real.exp 31 = 1 := by rw [←Real.exp_add]; simp
  have h₈ := Real.exp_pos (-31)
  nlinarith
theorem lg_big {u : ℝ} (hu : 31 ≤ u) : |lg u-1| *2^40 ≤ 1 ∧ |bell u| *2^40 ≤ 1 := by
  have h₁ := exp32 hu
  have h₂ := lg_pos u
  have h₃ := lg_le u
  have h₄ : 1-lg u ≤ Real.exp (-u) := by
    rw [←lg_neg,←lg_eq,neg_neg,div_le_iff₀ (by positivity)]
    have : Real.exp (-u)*Real.exp u = 1 := by rw [←Real.exp_add]; simp
    nlinarith [Real.exp_pos (-u)]
  constructor
  · rw [abs_sub_comm,abs_of_nonneg (by linarith)]; linarith
  · unfold bell
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith
theorem lg_small {u : ℝ} (hu : u ≤ -31) : |lg u| *2^40 ≤ 1 ∧ |bell u| *2^40 ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := lg_big (u:=-u) (by linarith)
  rw [lg_neg] at h₁
  have e : bell (-u) = bell u := by unfold bell; rw [lg_neg]; ring
  rw [e] at h₂
  refine ⟨?_,h₂⟩
  have : 1-lg u-1 = -lg u := by ring
  rwa [this,abs_neg] at h₁

/-- What the exponentials of the row part are. -/
structure MeshOK (S : Sh) (M : Marks L₀) (σ ρ : ι → ℝ) (em ep : T) : Prop where
  em : In S M σ (fun i => Real.exp (-ρ i)) em
  ep : In S M σ (fun i => Real.exp (ρ i)) ep
  small : ∀ i, |ρ i| ≤ 8

theorem step1_ok {ρ : ι → ℝ} (hf : h.Fits L₀) (hS : S.Fits L₀) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) {em ep b : T} (hm : MeshOK S M σ ρ em ep) {δ : ℝ}
    (hb : In h M σ (fun _ => δ) b) (f : List ℤ) {t : ℤ} {v : ℝ} (hv : |v*2^56-t| ≤ 1)
    {Y J : W} {a₁ a₂ : ι → ℝ} (h₁ : Raw h M σ a₁ Y) (h₂ : Raw h M σ a₂ J) :
    Raw h M σ (fun i => a₁ i+δ*lg (v+ρ i)) (step1 h S em ep b f Y J t).1 ∧
      Raw h M σ (fun i => a₂ i+δ*bell (v+ρ i)) (step1 h S em ep b f Y J t).2 := by
  have hs36 := hf.s
  have hu := u_real hf
  have key : ∀ {r : ι → ℝ} {A : W} {a : ι → ℝ} (c : ℕ) (_ : Raw h M σ a A) (_ : ∀ i, |r i*2^h.s-c| ≤ 1),
      Raw h M σ (fun i => a i+δ*r i) (linT h false c 1 A b) := by
    intro r A a c hA hr
    cases A with
    | bad => trivial
    | mk p n uu vv gg ff mm rm =>
    cases b with
    | bad => trivial
    | mk X u w z r' =>
    -- the coefficient depends on the row; the digits do not
    obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
    obtain ⟨a',b',d',sa,sb,sd,hX,na,nb,nd,hx⟩ := hb.ex
    have hmag := InX.mag hσ hb
    have hz : vz h (p+c*X) n uu (vv+c) gg ff = vz h p n uu vv gg ff+sgZ false*(c*((X:ℤ)-h.O)) := by
      unfold vz sgZ; push_cast; simp only [cond_false]; ring
    show RawX h M σ _ (vz h (p+c*X) n uu (vv+c) gg ff) _ _
    rw [hz]
    have hq : (fun i => a i+δ*r i) = fun i => a i+sg false*(r i*δ) := by funext i; simp [sg]; ring
    rw [hq]
    refine put_ok (t:=t) (t':=fun l => (c:ℤ)*(a' l+b' l+d' l)) (v:=fun i => r i*δ)
      (m:=mm+c*(u+w+z)) (r:=rm+(c*r'+1*((u+w+z)+r'))) s₀ s₁ (fun l hl => ?_) ?_ ?_ fun i => ?_
    · have h₀ := right_ne_zero_of_mul hl
      intro h₁ h₂
      by_cases hb : b' l = 0
      · by_cases ha : a' l = 0
        · have := (sd l fun h₃ => h₀ (by rw [ha,hb,h₃]; rfl)).2.1
          omega
        · have := (sa l ha).1
          omega
      · exact (sb l hb).2 h₁ h₂
    · rw [enc_smul,hX]; ring
    · rw [norm1_smul,abs_of_nonneg (Int.natCast_nonneg c)]
      have : norm1 h.L (fun l => a' l+b' l+d' l) ≤ (u:ℤ)+w+z :=
        (norm1_add.trans (add_le_add norm1_add le_rfl)).trans (by linarith)
      push_cast
      exact add_le_add s₂ (mul_le_mul_of_nonneg_left this (Int.natCast_nonneg c))
    · push_cast
      refine add_le_add (s₃ i) ?_
      rw [pair_smul,pair_add,pair_add,Int.cast_natCast]
      have e₁ : r i*δ*2^(2*h.s)-c*(pair h.L (lane h M (σ i)) a'+pair h.L (lane h M (σ i)) b'+pair h.L (lane h M (σ i)) d') =
          c*(δ*2^h.s-(pair h.L (lane h M (σ i)) a'+pair h.L (lane h M (σ i)) b'+pair h.L (lane h M (σ i)) d'))+
          (r i*2^h.s-c)*(δ*2^h.s) := by rw [two_mul,pow_add]; ring
      rw [e₁]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg c)]
        exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg c)
      · rw [abs_mul]
        have h₃ := hmag i
        rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h.s)]
        push_cast at h₃
        exact mul_le_mul (hr i) h₃ (by positivity) (by norm_num)
  have hv' := abs_le.mp hv
  have h40 : (2882303761517117440:ℝ) = 40*2^56 := by norm_num
  cases t with
  | ofNat n =>
    show Raw h M σ _ (cd (Nat.ble n 2882303761517117440) (step3 h S false b (stepV S em (lit S f) (FR.expI (negZ n))) Y J) _).1 ∧
      Raw h M σ _ (cd (Nat.ble n 2882303761517117440) (step3 h S false b (stepV S em (lit S f) (FR.expI (negZ n))) Y J) _).2
    cases hc : Nat.ble n 2882303761517117440
    · have hn : 2882303761517117440 < n := Nat.lt_of_not_ge fun hq => absurd (Nat.ble_eq.mpr hq) (by simp [hc])
      have hn' : (40:ℝ)*2^56 ≤ n := by rw [←h40]; exact_mod_cast hn.le
      have hbig : ∀ i, 31 ≤ v+ρ i := fun i => by
        have := (abs_le.mp (hm.small i)).1
        have h₃ := hv'.1
        simp only [Int.ofNat_eq_coe,Int.cast_natCast] at h₃
        have : 39 ≤ v := by
          have : 39*2^56 ≤ v*2^56 := by linarith
          exact le_of_mul_le_mul_right this (by positivity)
        linarith
      refine ⟨key h.u h₁ fun i => ?_,key 0 h₂ fun i => ?_⟩
      · rw [hu,hs36,←sub_one_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^40)]
        exact (lg_big (hbig i)).1
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^40)]
        exact (lg_big (hbig i)).2
    · have hn : n ≤ 2882303761517117440 := ble_true hc
      have hn' : (n:ℝ) ≤ 40*2^56 := by rw [←h40]; exact_mod_cast hn
      rw [negZ_eq]
      have hq := stepV_ok hS hσ hm.em ⟨_,lit_ok (M:=M) (σ:=σ) hS f⟩ (t:=-(n:ℤ)) (by simp) (by push_cast; linarith [hn']) (v:=-v) (by
        have e : -v*2^56-((-(n:ℤ):ℤ):ℝ) = -(v*2^56-((Int.ofNat n:ℤ):ℝ)) := by push_cast; simp only [Int.ofNat_eq_coe,Int.cast_natCast]; ring
        rw [e,abs_neg]; exact hv)
      refine step2_ok hf hS hs hσ false hb hq (u:=fun i => v+ρ i) (fun i => ?_) h₁ h₂
      simp only [cond_false]
      have e₁ : -v+-ρ i = -(v+ρ i) := by ring
      rw [←Real.exp_add,←lg_eq,e₁]
  | negSucc n =>
    show Raw h M σ _ (cd (Nat.ble (Nat.succ n) 2882303761517117440) (step3 h S true b (stepV S ep (lit S f) (FR.expI (negZ (Nat.succ n)))) Y J) _).1 ∧
      Raw h M σ _ (cd (Nat.ble (Nat.succ n) 2882303761517117440) (step3 h S true b (stepV S ep (lit S f) (FR.expI (negZ (Nat.succ n)))) Y J) _).2
    have ecast : ((Int.negSucc n:ℤ):ℝ) = -((n:ℝ)+1) := by rw [Int.negSucc_eq]; push_cast; ring
    cases hc : Nat.ble (Nat.succ n) 2882303761517117440
    · have hn : 2882303761517117440 < n+1 := Nat.lt_of_not_ge fun hq => absurd (Nat.ble_eq.mpr hq) (by simp [hc])
      have hn' : (40:ℝ)*2^56 ≤ n+1 := by rw [←h40]; exact_mod_cast hn.le
      have hbig : ∀ i, v+ρ i ≤ -31 := fun i => by
        have := (abs_le.mp (hm.small i)).2
        have h₃ := hv'.2
        rw [ecast] at h₃
        have : v ≤ -39 := by
          have : v*2^56 ≤ -39*2^56 := by linarith
          exact le_of_mul_le_mul_right this (by positivity)
        linarith
      refine ⟨key 0 h₁ fun i => ?_,key 0 h₂ fun i => ?_⟩
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^40)]
        exact (lg_small (hbig i)).1
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^40)]
        exact (lg_small (hbig i)).2
    · have hn : n+1 ≤ 2882303761517117440 := ble_true hc
      have hn' : (n:ℝ)+1 ≤ 40*2^56 := by rw [←h40]; exact_mod_cast hn
      have e : negZ (Nat.succ n) = Int.negSucc n := rfl
      rw [e]
      have hq := stepV_ok hS hσ hm.ep ⟨_,lit_ok (M:=M) (σ:=σ) hS f⟩ (t:=Int.negSucc n) (Int.negSucc_lt_zero n).le (by rw [ecast]; linarith) (v:=v) hv
      refine step2_ok hf hS hs hσ true hb hq (u:=fun i => v+ρ i) (fun i => ?_) h₁ h₂
      simp only [cond_true]
      rw [←Real.exp_add,lg_eq']
      ring

theorem steps_ok {S₀ : Shape} {M : Marks S₀.L} {ρ : ι → ℝ} (hf : h.Fits S₀.L) (hnb : h.nb ≠ 0) (hS : S.Fits S₀.L) (hs : Scal h S) (hS₀ : S₀.Fits) {f : Fm} (hF : FmFits h f S₀)
    (hσ : ∀ i, |σ i| ≤ 1) {em ep : T} (hm : MeshOK S M σ ρ em ep) {c : ℤ} {v₀ : ℝ} (hc : |v₀*2^56-c| ≤ 1) (l : List (ℤ × Q)) :
    ∀ {δ : ℕ → ℝ} (_ : HasS S₀ M δ l) (fs : List (List ℤ)) {Y J : W} {a₁ a₂ : ι → ℝ} (_ : Raw h M σ a₁ Y) (_ : Raw h M σ a₂ J),
      Raw h M σ (fun i => a₁ i+stepSum lg ((v₀+ρ i)/2) δ l) (steps h S em ep c (mapL (fun s => (s.1,ofQ h f S₀ s.2)) l) fs Y J).1 ∧
      Raw h M σ (fun i => a₂ i+stepSum bell ((v₀+ρ i)/2) δ l) (steps h S em ep c (mapL (fun s => (s.1,ofQ h f S₀ s.2)) l) fs Y J).2 := by
  induction l with
  | nil => intro δ _ fs Y J a₁ a₂ h₁ h₂; exact ⟨h₁.congr fun i => by simp [stepSum],h₂.congr fun i => by simp [stepSum]⟩
  | cons s l ih =>
    intro δ hδ fs Y J a₁ a₂ h₁ h₂
    have hv : |(v₀-(s.1:ℝ)/2^56)*2^56-(FR.sub c s.1:ℤ)| ≤ 1 := by
      rw [FR.sub_eq]
      have : (v₀-(s.1:ℝ)/2^56)*2^56-((c-s.1:ℤ):ℝ) = v₀*2^56-c := by push_cast; field_simp; ring
      rw [this]; exact hc
    obtain ⟨h₃,h₄⟩ := step1_ok hf hS hs hσ hm (ofQ_ok hf hnb hS₀ hF hδ.1) (fs.headD []) hv h₁ h₂
    obtain ⟨h₅,h₆⟩ := ih hδ.2 fs.tail h₃ h₄
    have e : ∀ i, 2*((v₀+ρ i)/2)-(s.1:ℝ)/2^56 = v₀-(s.1:ℝ)/2^56+ρ i := fun i => by ring
    refine ⟨h₅.congr fun i => ?_,h₆.congr fun i => ?_⟩
    · simp only [stepSum]; rw [e i]; ring
    · simp only [stepSum]; rw [e i]; ring

/-- All rows of a block. -/
theorem shiftT_ok {P : Panel} {M : Marks P.S.L} {f : Fm} {g : Blk} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hS : S.Fits P.S.L) (hs : Scal h S) (hS₀ : P.S.Fits)
    (hF : FmFits h f P.S) (hσ : ∀ i, |σ i| ≤ 1) (hH : 0 < P.H) (hn : g.n ≤ 8*P.H) (hgm : g.gm < h.s) {j : ι → ℤ}
    (hj : ∀ i, 2*(j i:ℝ) = (2*g.j0+g.n-1)+g.n*σ i) {e₀ : ℝ} {δ : ℕ → ℝ} (h₀ : Mem P.S M 56 e₀ P.base) (hδ : HasS P.S M δ P.steps) :
    Raw h M σ (fun i => shiftY P e₀ δ (j i)) (shiftT h S P (panT h f P) g).1 ∧
    Raw h M σ (fun i => shiftJ P δ (j i)) (shiftT h S P (panT h f P) g).2 := by
  have hsS : S.s = h.s := by rw [hf.s,hS.s]
  have hu := u_real hf
  have hHr : (0:ℝ) < P.H := by exact_mod_cast hH
  have e2 : ((c2 g:ℤ):ℝ) = 2*g.j0+g.n-1 := by
    unfold c2
    rw [FR.sub_eq,addZ_eq,mulZ_eq]
    push_cast
    simp
  have hm : MeshOK S M σ (fun i => (g.n:ℝ)*σ i/P.H) (mesh1 S P g true) (mesh1 S P g false) := by
    refine ⟨(mesh1_ok hS hσ hH hn (by omega) true).congr fun i => ?_,(mesh1_ok hS hσ hH hn (by omega) false).congr fun i => ?_,fun i => ?_⟩
    · simp [sg]
    · simp [sg]
    · rw [abs_div,abs_mul,abs_of_pos hHr,div_le_iff₀ hHr,abs_of_nonneg (Nat.cast_nonneg _)]
      have h₁ : (g.n:ℝ) ≤ 8*P.H := by exact_mod_cast hn
      have := mul_le_mul h₁ (hσ i) (abs_nonneg _) (by positivity)
      linarith
  have hx : In h M σ (fun i => (j i:ℝ)/P.H) (upT h S (rowX S P g)) := by
    refine upT_ok hf hS hs (padT_ok (lit_ok hS _) fun i => ?_)
    set l := [FR.div (mulZ (c2 g) (Int.ofNat S.u)) (Int.ofNat (Nat.mul 2 P.H)),Int.ofNat (Nat.div (Nat.shiftLeft g.n S.s) (Nat.mul 2 P.H))] with hl
    have e₁ : litV l (σ i) = (((c2 g*(S.u:ℤ))/((2*P.H:ℕ):ℤ):ℤ):ℝ)+((g.n <<< S.s/(2*P.H):ℕ):ℝ)*σ i := by
      rw [hl]
      unfold litV
      simp only [List.length_cons,List.length_nil,sum_range_succ,range_zero,sum_empty]
      rw [FR.div_eq,mulZ_eq]
      simp
      exact Or.inl rfl
    have h₁ := floor_div (c2 g*(S.u:ℤ)) (N:=2*P.H) (by omega)
    have h₂ := div_near (g.n <<< S.s) (2*P.H) (by omega)
    rw [e₁]
    have hp : (0:ℝ) < 2^S.s := by positivity
    have e₂ : ((j i:ℝ)/P.H-((((c2 g*(S.u:ℤ))/((2*P.H:ℕ):ℤ):ℤ):ℝ)+((g.n <<< S.s/(2*P.H):ℕ):ℝ)*σ i)/2^S.s)*2^S.s =
        (((c2 g*(S.u:ℤ):ℤ):ℝ)/((2*P.H:ℕ):ℝ)-(((c2 g*(S.u:ℤ))/((2*P.H:ℕ):ℤ):ℤ):ℝ))+
        (((g.n <<< S.s:ℕ):ℝ)/((2*P.H:ℕ):ℝ)-((g.n <<< S.s/(2*P.H):ℕ):ℝ))*σ i := by
      have h₃ : (j i:ℝ) = ((c2 g:ℤ):ℝ)/2+g.n*σ i/2 := by rw [e2]; linarith [hj i]
      have h₄ : ((S.u:ℕ):ℝ) = 2^S.s := u_real hS
      rw [h₃,Nat.shiftLeft_eq]
      generalize (((c2 g*(S.u:ℤ))/((2*P.H:ℕ):ℤ):ℤ):ℝ) = A
      generalize ((g.n*2^S.s/(2*P.H):ℕ):ℝ) = B
      push_cast
      rw [h₄]
      field_simp
      ring
    rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,e₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_one₀ h₂ (abs_nonneg _) (hσ i)
    push_cast at h₁ this ⊢
    linarith
  have c₁ : (1:ℝ)*2^h.s = ((h.u:ℕ):ℝ) := by rw [one_mul,hu]
  have hA := linT_ok hσ false (coef_ok c₁) (linT_ok hσ false (coef_ok c₁) (raw0 σ) hx) (ofQ_ok (f:=f) hf hnb hS₀ hF h₀)
  have hB := conT_ok (σ:=σ) (M:=M) hf false (coef_ok c₁) (raw0 σ)
  have hc : |((c2 g:ℤ):ℝ)/P.H*2^56-(FR.div (mulZ (c2 g) (Int.ofNat 72057594037927936)) (Int.ofNat P.H):ℤ)| ≤ 1 := by
    rw [FR.div_eq,mulZ_eq]
    have h₁ := floor_div (c2 g*72057594037927936) hH
    have e : ((c2 g:ℤ):ℝ)/P.H*2^56 = ((c2 g*72057594037927936:ℤ):ℝ)/P.H := by push_cast; ring
    rw [e]
    exact h₁
  obtain ⟨h₁,h₂⟩ := steps_ok hf hnb hS hs hS₀ hF hσ hm hc P.steps hδ g.fs hA hB
  have ej : ∀ i, (((c2 g:ℤ):ℝ)/P.H+(g.n:ℝ)*σ i/P.H)/2 = (j i:ℝ)/P.H := fun i => by
    rw [e2,←add_div,←hj i]; ring
  refine ⟨h₁.congr fun i => ?_,h₂.congr fun i => ?_⟩
  · unfold shiftY; rw [ej i]; simp [sg]; ring
  · unfold shiftJ; rw [ej i]; simp [sg]
end W21
end
