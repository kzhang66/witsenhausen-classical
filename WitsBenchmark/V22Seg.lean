/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V22Dig
public import WitsBenchmark.E19PkLay_M

public import WitsBenchmark.V21Far_M



/- Source module: V22Mem -/
@[expose] public section

/-! What a packed value says, and the products of packed values. -/
namespace W22
open W19 Finset
set_option autoImplicit false

abbrev Sh.pa (h : Sh) (l : ℕ) : Prop := l < h.E ∧ l%h.E ≤ h.D
abbrev Sh.pb (h : Sh) (l : ℕ) : Prop := (h.E ≤ l ∧ l < h.E*(1+h.nb)) ∧ l%h.E ≤ h.D
abbrev Sh.pc (h : Sh) (l : ℕ) : Prop := h.E*(1+h.nb) ≤ l ∧ l%h.E ≤ h.D

/-- The stored constants are the right ones; `L₀` is the number of quadratic slots of the marks. -/
structure Sh.Fits (h : Sh) (L₀ : ℕ) : Prop where
  K : h.K = h.k+1
  s : h.s = 48
  k : 116 ≤ h.k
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
end W22
end

/- Source module: V22Op -/
@[expose] public section

/-! Rounding, linear combinations, constants, and the scalar shape. -/
namespace W22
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
end W22
end

/- Source module: V22Cvt -/
@[expose] public section

/-! Conversion of the stored values, coefficient lists, and coarse values. -/
namespace W22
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
          (try ring)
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
end W22
end

/- Source module: V22Lit -/
@[expose] public section

/-! Coefficient lists, constants and the constant digit. -/
namespace W22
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
theorem u_36 (hf : h.Fits L₀) : h.u = 2^48 := by rw [hf.u,hf.s]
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
    rw [e₁]; push_cast; field_simp; (try ring)
  rw [e₂,abs_mul,abs_of_pos hp,Nat.cast_mul]
  push_cast
  have := h₂ i
  push_cast at this
  exact mul_le_mul_of_nonneg_right this hp.le
end W22
end

/- Source module: V22Exp -/
@[expose] public section

/-! Exponential and inverse. -/
namespace W22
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
  cases c₁ : Nat.ble (Nat.add (Nat.mul 70 h.u) (Nat.add (Nat.add A (Nat.add (Nat.add w z) r)) (Nat.sub u B))) B
  swap
  · have c₁' : 70*h.u+(A+(w+z+r)+(u-B)) ≤ B := ble_true c₁
    refine (con_ok hf (c:=0) (e:=1) (κ:=0) (by have := lim_pos hf; omega) (by simp) : In h M σ (fun _ => (0:ℝ)) (T.mk (h.O+0) 0 0 0 1)) |> fun _ => ?_
    refine ⟨by have := lim_pos hf; show 0+0+0 < h.lim; omega,fun _ => 0,fun _ => 0,fun _ => 0,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,
      fun l hl => absurd rfl hl,by simp [enc],by simp [norm1],by simp [norm1],by simp [norm1],fun i => ?_⟩
    have h₁ : x i ≤ -70 := by
      have h₂ := (abs_le.mp (n₂ i)).2
      have h₃ : ((70*h.u+(A+(w+z+r)+(u-B)):ℕ):ℝ) ≤ (B:ℝ) := by exact_mod_cast c₁'
      have h₄ : (((u-(A+B)):ℕ):ℝ) ≤ ((u-B:ℕ):ℝ) := by exact_mod_cast (by omega : u-(A+B) ≤ u-B)
      have h₅ := u_real hf
      push_cast at h₂ h₃ h₄
      rw [h₅] at h₃
      have : x i*2^h.s ≤ -70*2^h.s := by
        have h₆ : ((u-(A+B):ℕ):ℝ) ≤ ((u-B:ℕ):ℝ) := by exact_mod_cast (by omega : u-(A+B) ≤ u-B)
        linarith
      exact le_of_mul_le_mul_right this hp
    have h₂ : Real.exp (x i/2) *2^48 ≤ 1 := by
      have h₃ : Real.exp (x i/2) ≤ Real.exp (-35) := Real.exp_le_exp.mpr (by linarith)
      have h₄ : (2:ℝ)^48 ≤ Real.exp 35 := by
        have h₅ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
        have h₆ : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        calc
          (2:ℝ)^48 ≤ 2.7^35 := by norm_num
          _ ≤ Real.exp 1^35 := pow_le_pow_left₀ (by norm_num) h₆ _
          _ = _ := by rw [←Real.exp_nat_mul]; norm_num
      have h₇ : Real.exp (-35:ℝ)*Real.exp 35 = 1 := by rw [←Real.exp_add]; simp
      calc
        _ ≤ Real.exp (-35)*Real.exp 35 := mul_le_mul h₃ h₄ (by positivity) (Real.exp_pos _).le
        _ = 1 := h₇
    simp only [pair_zero,add_zero,sub_zero]
    rw [abs_of_nonneg (by positivity),hs36]
    have h₃ : 0 ≤ Real.exp (x i/2)*2^48 := by positivity
    push_cast
    calc
      F*Real.exp (x i/2)*2^48 = F*(Real.exp (x i/2)*2^48) := by ring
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
    have h₁ : A+B ≤ 2^55 := by simpa using c₂'
    have h₂ : ((A+B:ℕ):ℝ) ≤ 2^55 := by exact_mod_cast h₁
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
end W22
end

/- Source module: V22Sh -/
@[expose] public section

/-! The shifted observation points of a block and their derivative. -/
namespace W22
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
  have hw0 : hw ≤ 2^53 := by
    rw [hhw,Nat.shiftLeft_eq,hs36]
    refine Nat.div_le_of_le_mul ?_
    calc
      _ ≤ 8*P.H*2^(48+1) := Nat.mul_le_mul_right _ hn
      _ = P.H*2^52 := by ring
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
  rw [pow_succ]; field_simp; (try ring)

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
  have hdiff : |Real.exp v-A| *2^48 ≤ 1 := by
    have e₁ : Real.exp v-A = A*(Real.exp (v-(t:ℝ)/2^56)-1) := by
      rw [mul_sub,hA,←Real.exp_add]; ring_nf
    have h₁ := Real.abs_exp_sub_one_le (x:=v-(t:ℝ)/2^56) (hd.trans (by norm_num))
    rw [e₁,abs_mul,abs_of_pos hA0]
    have h₂ : |Real.exp (v-(t:ℝ)/2^56)-1| ≤ 2*(1/2^56) := h₁.trans (by linarith)
    have h₃ : A*|Real.exp (v-(t:ℝ)/2^56)-1| ≤ 1*(2*(1/2^56)) := mul_le_mul hA1 h₂ (abs_nonneg _) (by norm_num)
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans (by norm_num)
  have k₁ : A*2^48 ≤ ((I.hi >>> (60-S.s):ℕ):ℝ)+1 := by
    have := shift_nat I.hi (60-S.s)
    refine le_trans ?_ this
    rw [le_div_iff₀ (by positivity),hs36]
    calc
      _ = A*2^60 := by ring
      _ ≤ _ := hI.2
  have k₂ : ((I.lo >>> (60-S.s):ℕ):ℝ) ≤ A*2^48 := by
    refine (shift_le _ _).trans ?_
    rw [div_le_iff₀ (by positivity),hs36]
    calc
      _ ≤ A*2^60 := hI.1
      _ = _ := by ring
  have hdiff' : |Real.exp v*2^48-A*2^48| ≤ 1 := by
    rw [←sub_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]; exact hdiff
  have k₃ : (cl:ℝ) ≤ Real.exp v*2^48 := by
    have h₁ := (abs_le.mp hdiff').1
    rcases Nat.eq_zero_or_pos (I.lo >>> (60-S.s)) with h0 | h0
    · rw [hcl,h0]; simp; positivity
    · have : (cl:ℝ)+1 ≤ ((I.lo >>> (60-S.s):ℕ):ℝ) := by
        have : cl+1 ≤ I.lo >>> (60-S.s) := by rw [hcl]; exact (Nat.succ_pred_eq_of_pos h0).le
        exact_mod_cast this
      linarith
  have k₄ : Real.exp v*2^48 ≤ ch := by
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

theorem exp32 {u : ℝ} (hu : 35 ≤ u) : Real.exp (-u)*2^48 ≤ 1/2 := by
  have h₁ : Real.exp (-u) ≤ Real.exp (-35) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : (2:ℝ)^49 ≤ Real.exp 35 := by
    have h₆ : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc
      (2:ℝ)^49 ≤ 2.7^35 := by norm_num
      _ ≤ Real.exp 1^35 := pow_le_pow_left₀ (by norm_num) h₆ _
      _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have h₇ : Real.exp (-35:ℝ)*Real.exp 35 = 1 := by rw [←Real.exp_add]; simp
  have h₈ := Real.exp_pos (-31)
  nlinarith
theorem lg_big {u : ℝ} (hu : 35 ≤ u) : |lg u-1| *2^48 ≤ 1 ∧ |bell u| *2^48 ≤ 1 := by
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
theorem lg_small {u : ℝ} (hu : u ≤ -35) : |lg u| *2^48 ≤ 1 ∧ |bell u| *2^48 ≤ 1 := by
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
  have h40 : (3170534137668829184:ℝ) = 44*2^56 := by norm_num
  cases t with
  | ofNat n =>
    show Raw h M σ _ (cd (Nat.ble n 3170534137668829184) (step3 h S false b (stepV S em (lit S f) (FR.expI (negZ n))) Y J) _).1 ∧
      Raw h M σ _ (cd (Nat.ble n 3170534137668829184) (step3 h S false b (stepV S em (lit S f) (FR.expI (negZ n))) Y J) _).2
    cases hc : Nat.ble n 3170534137668829184
    · have hn : 3170534137668829184 < n := Nat.lt_of_not_ge fun hq => absurd (Nat.ble_eq.mpr hq) (by simp [hc])
      have hn' : (44:ℝ)*2^56 ≤ n := by rw [←h40]; exact_mod_cast hn.le
      have hbig : ∀ i, 35 ≤ v+ρ i := fun i => by
        have := (abs_le.mp (hm.small i)).1
        have h₃ := hv'.1
        simp only [Int.ofNat_eq_coe,Int.cast_natCast] at h₃
        have : 43 ≤ v := by
          have : 43*2^56 ≤ v*2^56 := by linarith
          exact le_of_mul_le_mul_right this (by positivity)
        linarith
      refine ⟨key h.u h₁ fun i => ?_,key 0 h₂ fun i => ?_⟩
      · rw [hu,hs36,←sub_one_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
        exact (lg_big (hbig i)).1
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
        exact (lg_big (hbig i)).2
    · have hn : n ≤ 3170534137668829184 := ble_true hc
      have hn' : (n:ℝ) ≤ 44*2^56 := by rw [←h40]; exact_mod_cast hn
      rw [negZ_eq]
      have hq := stepV_ok hS hσ hm.em ⟨_,lit_ok (M:=M) (σ:=σ) hS f⟩ (t:=-(n:ℤ)) (by simp) (by push_cast; linarith [hn']) (v:=-v) (by
        have e : -v*2^56-((-(n:ℤ):ℤ):ℝ) = -(v*2^56-((Int.ofNat n:ℤ):ℝ)) := by push_cast; simp only [Int.ofNat_eq_coe,Int.cast_natCast]; ring
        rw [e,abs_neg]; exact hv)
      refine step2_ok hf hS hs hσ false hb hq (u:=fun i => v+ρ i) (fun i => ?_) h₁ h₂
      simp only [cond_false]
      have e₁ : -v+-ρ i = -(v+ρ i) := by ring
      rw [←Real.exp_add,←lg_eq,e₁]
  | negSucc n =>
    show Raw h M σ _ (cd (Nat.ble (Nat.succ n) 3170534137668829184) (step3 h S true b (stepV S ep (lit S f) (FR.expI (negZ (Nat.succ n)))) Y J) _).1 ∧
      Raw h M σ _ (cd (Nat.ble (Nat.succ n) 3170534137668829184) (step3 h S true b (stepV S ep (lit S f) (FR.expI (negZ (Nat.succ n)))) Y J) _).2
    have ecast : ((Int.negSucc n:ℤ):ℝ) = -((n:ℝ)+1) := by rw [Int.negSucc_eq]; push_cast; ring
    cases hc : Nat.ble (Nat.succ n) 3170534137668829184
    · have hn : 3170534137668829184 < n+1 := Nat.lt_of_not_ge fun hq => absurd (Nat.ble_eq.mpr hq) (by simp [hc])
      have hn' : (44:ℝ)*2^56 ≤ n+1 := by rw [←h40]; exact_mod_cast hn.le
      have hbig : ∀ i, v+ρ i ≤ -35 := fun i => by
        have := (abs_le.mp (hm.small i)).2
        have h₃ := hv'.2
        rw [ecast] at h₃
        have : v ≤ -43 := by
          have : v*2^56 ≤ -43*2^56 := by linarith
          exact le_of_mul_le_mul_right this (by positivity)
        linarith
      refine ⟨key 0 h₁ fun i => ?_,key 0 h₂ fun i => ?_⟩
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
        exact (lg_small (hbig i)).1
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
        exact (lg_small (hbig i)).2
    · have hn : n+1 ≤ 3170534137668829184 := ble_true hc
      have hn' : (n:ℝ)+1 ≤ 44*2^56 := by rw [←h40]; exact_mod_cast hn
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
      (try ring)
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
end W22
end

/- Source module: V22Mom -/
@[expose] public section

/-! Moments of a cell at all rows of a block. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h S : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

/-- A list of packed values, `bad` beyond its end. -/
def HasT (h : Sh) (M : Marks L₀) (σ : ι → ℝ) (x : ℕ → ι → ℝ) (m : List T) : Prop := ∀ j, In h M σ (x j) (m.getD j T.bad)
theorem HasT.head {x : ℕ → ι → ℝ} {m : List T} (hm : HasT h M σ x m) : In h M σ (x 0) (m.headD T.bad) := by
  have := hm 0
  cases m <;> exact this
theorem HasT.tail {x : ℕ → ι → ℝ} {m : List T} (hm : HasT h M σ x m) : HasT h M σ (fun j => x (j+1)) m.tail := by
  intro j
  have := hm (j+1)
  cases m
  · trivial
  · exact this
theorem HasT.nil (x : ℕ → ι → ℝ) : HasT h M σ x [] := fun _ => trivial
theorem HasT.cons {x : ℕ → ι → ℝ} {P : T} {m : List T} (h₀ : In h M σ (x 0) P) (hm : HasT h M σ (fun j => x (j+1)) m) : HasT h M σ x (P::m) := by
  intro j
  cases j with
  | zero => exact h₀
  | succ j => exact hm j

theorem dotT_ok (hσ : ∀ i, |σ i| ≤ 1) (r0 : ℕ) (s : Bool) : ∀ (n l p : ℕ) (e : Bool) (m : List T) (A : W) (x : ℕ → ι → ℝ) (a : ι → ℝ),
    HasT h M σ x m → p = r0^l → (sg s*((r0:ℝ)/2^10))^l = sg e*((r0:ℝ)/2^10)^l → Raw h M σ a A →
      Raw h M σ (fun i => a i+∑ j ∈ range n, (sg s*((r0:ℝ)/2^10))^(l+j)/((l+j).factorial:ℝ)*x j i) (dotT h r0 s n l p e m A) := by
  intro n
  induction n with
  | zero => intro l p e m A x a hm hp he hA; exact hA.congr fun i => by simp
  | succ n ih =>
    intro l p e m A x a hm hp he hA
    have hc : |((r0:ℝ)/2^10)^l/(l.factorial:ℝ)*2^h.s-((Nat.div (Nat.shiftLeft p h.s) (Nat.shiftLeft (fact l) (Nat.mul 10 l)):ℕ):ℝ)| ≤ ((1:ℕ):ℝ) := by
      have h₁ := div_near (p <<< h.s) (fact l <<< (10*l)) (by rw [Nat.shiftLeft_eq,fact_eq]; exact Nat.mul_pos (Nat.factorial_pos l) (by positivity))
      have e₁ : ((r0:ℝ)/2^10)^l/(l.factorial:ℝ)*2^h.s = ((p <<< h.s:ℕ):ℝ)/((fact l <<< (10*l):ℕ):ℝ) := by
        rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,fact_eq,hp]
        push_cast
        rw [div_pow,←pow_mul]
        rw [div_div,div_mul_eq_mul_div,mul_comm ((2:ℝ)^(10*l))]
      rw [e₁,Nat.cast_one]
      exact h₁
    have h₂ := linT_ok hσ e hc hA hm.head
    have h₃ := ih (l+1) (p*r0) (cd s (not e) e) m.tail _ _ _ hm.tail (by rw [hp,pow_succ]) (by
      rw [pow_succ,he,pow_succ ((r0:ℝ)/2^10) l]
      cases s <;> cases e <;> simp [sg,cd]) h₂
    refine (h₃ : Raw h M σ _ (dotT h r0 s (n+1) l p e m A)).congr fun i => ?_
    rw [sum_range_succ',add_zero,he]
    have : ∀ j, l+1+j = l+(j+1) := fun j => by omega
    simp only [this]
    ring

theorem dots_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (r0 : ℕ) (s : Bool) (na : ℕ) : ∀ (n : ℕ) (m : List T) (x : ℕ → ι → ℝ), HasT h M σ x m →
    HasT h M σ (fun k i => ∑ j ∈ range na, (sg s*((r0:ℝ)/2^10))^j/(j.factorial:ℝ)*x (k+j) i) (dots h r0 s na n m) := by
  intro n
  induction n with
  | zero => intro m x _; exact HasT.nil _
  | succ n ih =>
    intro m x hm
    refine HasT.cons (close_ok hf hσ (dotT_ok hσ r0 s na 0 1 false m (raw 0) x _ hm (by simp) (by simp [sg]) (raw0 σ)) fun i => ?_) ?_
    · simp
    · refine fun k => (ih m.tail _ hm.tail k).congr fun i => ?_
      refine sum_congr rfl fun j _ => ?_
      rw [show k+1+j = k+j+1 by omega]

theorem pows_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {d : T} {δ : ι → ℝ} (hd : In h M σ δ d) : ∀ (n l : ℕ) (p : T),
    In h M σ (fun i => δ i^l/(l.factorial:ℝ)) p → HasT h M σ (fun k i => δ i^(l+k)/((l+k).factorial:ℝ)) (pows h d n l p) := by
  intro n
  induction n with
  | zero => intro l p _; exact HasT.nil _
  | succ n ih =>
    intro l p hp
    refine HasT.cons (by simpa using hp) ?_
    have hc : |1/((l:ℝ)+1)*2^h.s-((Nat.div h.u (Nat.succ l):ℕ):ℝ)| ≤ ((1:ℕ):ℝ) := by
      have := div_near h.u (l+1) (Nat.succ_pos l)
      rw [u_real hf] at this
      rw [one_div_mul_eq_div,Nat.cast_one]
      push_cast at this
      exact this
    have h₁ : In h M σ (fun i => δ i^(l+1)/((l+1).factorial:ℝ)) (close h 0 (linT h false (Nat.div h.u (Nat.succ l)) 1 (raw 0) (mul h p d))) :=
      close_ok hf hσ (linT_ok hσ false hc (raw0 σ) (mul_ok hf hσ hp hd)) fun i => by
        have e : δ i^(l+1)/((l+1).factorial:ℝ) = 1/((l:ℝ)+1)*(δ i^l/(l.factorial:ℝ)*δ i) := by
          rw [Nat.factorial_succ,pow_succ]
          push_cast
          have : (l.factorial:ℝ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
          have : (l:ℝ)+1 ≠ 0 := by positivity
          field_simp
        rw [e]; simp [sg]
    refine fun k => (ih (l+1) _ h₁ k).congr fun i => ?_
    beta_reduce
    rw [show l+1+k = l+(k+1) by omega]
theorem pows_len (d : T) : ∀ (n l : ℕ) (p : T), (pows h d n l p).length = n := by
  intro n
  induction n with
  | zero => intro l p; rfl
  | succ n ih => intro l p; exact congrArg Nat.succ (ih _ _)

theorem mixT_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (p : List T) : ∀ (m : List T) (A : W) (u v : ℕ → ι → ℝ) (a : ι → ℝ), HasT h M σ u p → HasT h M σ v m →
    Raw h M σ a A → Raw h M σ (fun i => a i+∑ k ∈ range p.length, u k i*v k i) (mixT h p m A) := by
  induction p with
  | nil => intro m A u v a _ _ hA; exact hA.congr fun i => by simp
  | cons d p ih =>
    intro m A u v a hp hm hA
    have h₁ := mulT_ok hf hσ false 1 hA hp.head hm.head
    refine (ih m.tail _ _ _ _ hp.tail hm.tail h₁ : Raw h M σ _ (mixT h (d::p) m A)).congr fun i => ?_
    rw [List.length_cons,sum_range_succ']
    simp [sg]; ring
theorem mixT_bad (p : List T) : ∀ m, mixT h p m W.bad = W.bad := by
  induction p with
  | nil => intro m; rfl
  | cons d p ih => intro m; exact ih _

/-! ### The error of the two expansions -/
theorem split2 {A B a b : ℝ} (hA : |A| ≤ a) (hB : |B| ≤ b) (n m : ℕ) :
    |Real.exp (A+B)-(∑ l ∈ range m, B^l/(l.factorial:ℝ))*(∑ j ∈ range n, A^j/(j.factorial:ℝ))| ≤
      (a^n/(n.factorial:ℝ)+b^m/(m.factorial:ℝ))*(Real.exp a*Real.exp b) := by
  have h₁ := taylor_exp n A
  have h₂ := taylor_exp m B
  have h₃ := taylor_abs n A
  set P := ∑ j ∈ range n, A^j/(j.factorial:ℝ)
  set Q := ∑ l ∈ range m, B^l/(l.factorial:ℝ)
  have ha : 0 ≤ a := (abs_nonneg _).trans hA
  have hb : 0 ≤ b := (abs_nonneg _).trans hB
  have eA : Real.exp |A| ≤ Real.exp a := Real.exp_le_exp.mpr hA
  have eB : Real.exp |B| ≤ Real.exp b := Real.exp_le_exp.mpr hB
  have eB' : Real.exp B ≤ Real.exp b := Real.exp_le_exp.mpr ((le_abs_self B).trans hB)
  have e : Real.exp (A+B)-Q*P = Real.exp B*(Real.exp A-P)+P*(Real.exp B-Q) := by rw [Real.exp_add]; ring
  have k₁ : |Real.exp A-P| ≤ a^n/(n.factorial:ℝ)*Real.exp a := h₁.trans
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA n) (Nat.cast_nonneg _)) eA (Real.exp_pos _).le (by positivity))
  have k₂ : |Real.exp B-Q| ≤ b^m/(m.factorial:ℝ)*Real.exp b := h₂.trans
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hB m) (Nat.cast_nonneg _)) eB (Real.exp_pos _).le (by positivity))
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos B)]
  have := mul_le_mul eB' k₁ (abs_nonneg _) (Real.exp_pos _).le
  have := mul_le_mul (h₃.trans eA) k₂ (abs_nonneg _) (Real.exp_pos _).le
  linarith

theorem moment2 (ω B : Fin 48 → ℝ) (hω : ∀ k, 0 ≤ ω k) {b ρ q : ℝ} (hb : ∀ k, |B k| ≤ b) (r δ : ℝ)
    (hρ : ∀ k, |r*B k| ≤ ρ) (hq : ∀ k, |δ*B k| ≤ q) (s n m : ℕ) :
    |∑ k, ω k*Real.exp ((r+δ)*B k)*B k^s-∑ l ∈ range m, δ^l/(l.factorial:ℝ)*∑ j ∈ range n, r^j/(j.factorial:ℝ)*∑ k, ω k*B k^(s+l+j)| ≤
      (ρ^n/(n.factorial:ℝ)+q^m/(m.factorial:ℝ))*(Real.exp ρ*Real.exp q)*(∑ k, ω k)*b^s := by
  have e : ∑ l ∈ range m, δ^l/(l.factorial:ℝ)*∑ j ∈ range n, r^j/(j.factorial:ℝ)*∑ k, ω k*B k^(s+l+j) =
      ∑ k, ω k*((∑ l ∈ range m, (δ*B k)^l/(l.factorial:ℝ))*(∑ j ∈ range n, (r*B k)^j/(j.factorial:ℝ)))*B k^s := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm' (s:=range m) (t:=fun _ => range n) (t':=range n) (s':=fun _ => range m) (by simp [and_comm])]
    rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [mul_pow,mul_pow,pow_add,pow_add]
    ring
  rw [e,←sum_sub_distrib,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have h₁ := split2 (hρ k) (hq k) n m
  have e₁ : ω k*Real.exp ((r+δ)*B k)*B k^s-ω k*((∑ l ∈ range m, (δ*B k)^l/(l.factorial:ℝ))*(∑ j ∈ range n, (r*B k)^j/(j.factorial:ℝ)))*B k^s =
      (Real.exp (r*B k+δ*B k)-(∑ l ∈ range m, (δ*B k)^l/(l.factorial:ℝ))*(∑ j ∈ range n, (r*B k)^j/(j.factorial:ℝ)))*ω k*B k^s := by
    rw [show (r+δ)*B k = r*B k+δ*B k by ring]; ring
  rw [e₁,abs_mul,abs_mul,abs_of_nonneg (hω k),abs_pow]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hb k) s
  refine mul_le_mul (mul_le_mul_of_nonneg_right h₁ (hω k)) h₂ (by positivity) (mul_nonneg ((abs_nonneg _).trans h₁) (hω k))

/-- Converted cell. -/
structure CellTOK (h : Sh) (M : Marks L₀) (σ : ι → ℝ) (C : CellT) (U τ : ℝ) (ω β : Fin 48 → ℝ) : Prop where
  U : In h M σ (fun _ => U) C.U
  tau : In h M σ (fun _ => τ) C.tau
  mu : HasT h M σ (fun m _ => ∑ k, ω k*(4*β k)^m) C.mu
  pos : ∀ k, 0 ≤ ω k
  b : ∀ k, |β k| *2^56 ≤ C.b
  w0 : (∑ k, ω k)*2^56 ≤ C.w0
structure MomOK (h : Sh) (M : Marks L₀) (σ : ι → ℝ) (ω β : Fin 48 → ℝ) (R : ι → ℝ) (m : Mom) : Prop where
  p0 : In h M σ (fun i => cellP ω β (R i) 0) m.p0
  p1 : In h M σ (fun i => 4*cellP ω β (R i) 1) m.p1
  p2 : In h M σ (fun i => 16*cellP ω β (R i) 2) m.p2

theorem momE_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {Ms ps : List T} {v u : ℕ → ι → ℝ} (hM : HasT h M σ v Ms) (hp : HasT h M σ u ps) {t : ℕ} {y : ι → ℝ}
    (hy : ∀ i, |y i-(v 0 i+∑ k ∈ range ps.length, u k i*v (k+1) i)| *2^56 ≤ t) : In h M σ y (momE h Ms ps t) := by
  refine close_ok hf hσ (mixT_ok hf hσ ps _ _ _ _ _ hp hM.tail (linT_ok hσ false (coef_ok (κ:=1) (by rw [one_mul,u_real hf])) (raw0 σ) hM.head)) fun i => ?_
  have h₁ := shift_nat t (56-h.s)
  refine le_trans ?_ (h₁.trans (le_of_eq (by push_cast; rfl)))
  rw [le_div_iff₀ (by positivity),mul_assoc,←pow_add,show h.s+(56-h.s) = 56 by rw [hf.s]]
  refine le_trans (le_of_eq ?_) (hy i)
  simp [sg]

theorem momT_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {C : CellT} {U τ : ℝ} {ω β : Fin 48 → ℝ} (hC : CellTOK h M σ C U τ ω β)
    {na lm r0 rb q : ℕ} (hlm : 1 ≤ lm) (s : Bool) {d : T} {δ R : ι → ℝ} (hd : In h M σ δ d) (hR : ∀ i, R i/4 = sg s*((r0:ℝ)/2^10)+δ i)
    (hrb : ∀ k, |sg s*((r0:ℝ)/2^10)*(4*β k)| *2^56 ≤ (rb:ℝ)) (hq : d ≠ T.bad → ∀ i k, |δ i*(4*β k)| *2^56 ≤ (q:ℝ)) :
    MomOK h M σ ω β R (momT h C na lm r0 s d rb q) := by
  obtain ⟨n,rfl⟩ : ∃ n, lm = n+1 := ⟨lm-1,by omega⟩
  by_cases hb : d = T.bad
  · subst hb
    have key : ∀ Ms t, momE h Ms (pows h T.bad (n+1) 1 T.bad) t = T.bad := by
      intro Ms t
      have h₁ : ∀ A, mixT h (pows h T.bad (n+1) 1 T.bad) Ms.tail A = W.bad := by
        intro A
        have : mulT h false 1 A T.bad (Ms.tail.headD T.bad) = W.bad := by cases A <;> rfl
        show mixT h _ _ (mulT h false 1 A T.bad (Ms.tail.headD T.bad)) = _
        rw [this]; exact mixT_bad _ _
      show close h _ (mixT h (pows h T.bad (n+1) 1 T.bad) Ms.tail _) = _
      rw [h₁]; rfl
    constructor
    · show In h M σ _ (momE h _ (pows h T.bad (n+1) 1 T.bad) _); rw [key]; trivial
    · show In h M σ _ (momE h _ (pows h T.bad (n+1) 1 T.bad) _); rw [key]; trivial
    · show In h M σ _ (momE h _ (pows h T.bad (n+1) 1 T.bad) _); rw [key]; trivial
  have hq' := hq hb
  set r := sg s*((r0:ℝ)/2^10) with hr
  have hp : (0:ℝ) < 2^56 := by positivity
  set E := Nat.succ (Nat.div (Nat.mul (FR.expU rb) (FR.expU q)) 18446744073709551616) with hE
  set t := Nat.succ (Nat.div (Nat.mul (Nat.add (FR.tailN na rb E) (FR.tailN (Nat.succ (n+1)) q E)) C.w0) 72057594037927936) with ht
  set t1 := Nat.succ (Nat.div (Nat.mul (Nat.mul t 4) C.b) 72057594037927936) with ht1
  have hdots := dots_ok hf hσ r0 s na (n+1+3) C.mu _ hC.mu
  have hpows := pows_ok hf hσ hd (n+1) 1 d (hd.congr fun i => by simp)
  set ρ := (rb:ℝ)/2^56 with hρ
  set κ := (q:ℝ)/2^56 with hκ
  have hρ0 : 0 ≤ ρ := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hEE : Real.exp ρ*Real.exp κ*2^56 ≤ E := by
    have h₁ := expU_ok (y:=ρ) (a:=rb) (by rw [hρ,div_mul_cancel₀ _ hp.ne'])
    have h₂ := expU_ok (y:=κ) (a:=q) (by rw [hκ,div_mul_cancel₀ _ hp.ne'])
    rw [←FR.expU_eq] at h₁ h₂
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
    have h₄ := div_up (FR.expU rb*FR.expU q) 18446744073709551616 (by norm_num)
    refine le_trans ?_ (h₄.trans (le_of_eq (by rw [hE]; push_cast; rfl)))
    rw [le_div_iff₀ (by norm_num)]
    push_cast
    calc
      _ = Real.exp ρ*2^60*(Real.exp κ*2^60) := by ring
      _ ≤ _ := h₃
  have hw0 : 0 ≤ ∑ k, ω k := sum_nonneg fun k _ => hC.pos k
  set er := (ρ^na/(na.factorial:ℝ)+κ^(n+1+1)/((n+1+1).factorial:ℝ))*(Real.exp ρ*Real.exp κ)*(∑ k, ω k) with her
  have her0 : 0 ≤ er := by rw [her]; positivity
  have ht' : er*2^56 ≤ t := by
    have e₁ : (0:ℝ) ≤ Real.exp ρ*Real.exp κ := by positivity
    have h₁ := tailN_ok na hρ0 e₁ (by rw [hρ,div_mul_cancel₀ _ hp.ne']) hEE
    have h₂ := tailN_ok (n+1+1) hκ0 e₁ (by rw [hκ,div_mul_cancel₀ _ hp.ne']) hEE
    have h₃ := up_mul (x:=(ρ^na/(na.factorial:ℝ)+κ^(n+1+1)/((n+1+1).factorial:ℝ))*(Real.exp ρ*Real.exp κ)) (y:=∑ k, ω k)
      (a:=W19.tailN na rb E+W19.tailN (n+1+1) q E) (b:=C.w0) (by positivity) hw0 (by push_cast; linarith) hC.w0
    exact h₃
  set b := 4*((C.b:ℝ)/2^56) with hb'
  have hb0 : 0 ≤ b := by positivity
  have hbk : ∀ k, |4*β k| ≤ b := fun k => by
    have := hC.b k
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),hb']
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rwa [le_div_iff₀ hp]
  have hb2 : b*2^56 ≤ ((4*C.b:ℕ):ℝ) := by rw [hb',mul_assoc,div_mul_cancel₀ _ hp.ne']; push_cast; exact le_rfl
  have up : ∀ {x : ℝ} {a : ℕ}, 0 ≤ x → x*2^56 ≤ a → x*b*2^56 ≤ ((Nat.succ (Nat.div (Nat.mul (Nat.mul a 4) C.b) 72057594037927936):ℕ):ℝ) := by
    intro x a hx hxa
    have := up_mul hx hb0 hxa hb2
    rw [←Nat.mul_assoc] at this
    exact this
  have ht1' := up her0 ht'
  have ht2' := up (mul_nonneg her0 hb0) ht1'
  have main : ∀ z i, |∑ k, ω k*Real.exp (R i*β k)*(4*β k)^z-
      ((∑ j ∈ range na, r^j/(j.factorial:ℝ)*∑ k, ω k*(4*β k)^(z+j))+∑ l ∈ range (n+1), δ i^(1+l)/((1+l).factorial:ℝ)*
        ∑ j ∈ range na, r^j/(j.factorial:ℝ)*∑ k, ω k*(4*β k)^(z+(l+1)+j))| ≤ er*b^z := by
    intro z i
    have h₁ := moment2 ω (fun k => 4*β k) hC.pos hbk r (δ i) (ρ:=ρ) (q:=κ) (fun k => by rw [hρ,le_div_iff₀ hp]; exact hrb k)
      (fun k => by rw [hκ,le_div_iff₀ hp]; exact hq' i k) z na (n+1+1)
    rw [sum_range_succ'] at h₁
    have e₁ : ∀ k, (r+δ i)*(4*β k) = R i*β k := fun k => by rw [←hR i]; ring
    simp only [e₁] at h₁
    refine le_trans (le_of_eq ?_) h₁
    congr 1
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,add_zero,add_comm 1]
    ring
  constructor
  · refine momE_ok hf hσ hdots hpows fun i => ?_
    rw [pows_len]
    have := main 0 i
    simp only [zero_add,pow_zero,mul_one] at this ⊢
    unfold cellP
    simp only [pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_right this hp.le).trans ht'
  · refine momE_ok hf hσ hdots.tail hpows fun i => ?_
    rw [pows_len]
    have := main 1 i
    simp only [zero_add,pow_one] at this ⊢
    have e : 4*cellP ω β (R i) 1 = ∑ k, ω k*Real.exp (R i*β k)*(4*β k) := by
      unfold cellP; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e]
    have e₂ : ∀ l j, 1+(l+1)+j = l+1+1+j := fun l j => by omega
    simp only [e₂] at this
    exact (mul_le_mul_of_nonneg_right this hp.le).trans ht1'
  · refine momE_ok hf hσ hdots.tail.tail hpows fun i => ?_
    rw [pows_len]
    have := main 2 i
    simp only [zero_add] at this ⊢
    have e : 16*cellP ω β (R i) 2 = ∑ k, ω k*Real.exp (R i*β k)*(4*β k)^2 := by
      unfold cellP; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e]
    have e₂ : ∀ l j, 2+(l+1)+j = l+1+1+1+j := fun l j => by omega
    simp only [e₂] at this
    refine (mul_le_mul_of_nonneg_right this hp.le).trans (le_trans (le_of_eq (by ring)) ht2')

theorem moments_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {g : Blk} (hLM : 1 ≤ g.LM) {C : CellT} {U τ : ℝ} {ω β : Fin 48 → ℝ} (hC : CellTOK h M σ C U τ ω β)
    {R : ι → ℝ} {Rq : T} (hR : In h M σ R Rq) : MomOK h M σ ω β R (moments h g C Rq) := by
  have key : ∀ (r0 : ℕ) (s : Bool), MomOK h M σ ω β R (mom1 h g C Rq r0 s) := by
    intro r0 s
    have hp : (0:ℝ) < 2^56 := by positivity
    have hs := hf.s
    have c₁ : ((r0:ℝ)/2^10)*2^h.s = ((Nat.shiftLeft r0 (Nat.sub h.s 10):ℕ):ℝ) := by
      show _ = ((r0 <<< (h.s-10):ℕ):ℝ)
      rw [Nat.shiftLeft_eq,hs]; push_cast; ring
    have hd : In h M σ (fun i => R i/4-sg s*((r0:ℝ)/2^10))
        (close h 0 (conT h (not s) (Nat.shiftLeft r0 (Nat.sub h.s 10)) 0 (linT h false (Nat.shiftRight h.u 2) 0 (raw 0) Rq))) :=
      close_ok hf hσ (conT_ok hf (!s) (coef_ok c₁) (linT_ok hσ false (coef_ok (half_coef hf (m:=2) (by rw [hs]; norm_num))) (raw0 σ) hR)) fun i => by
        rw [sg_not]; simp only [sg,cond_false]
        have : ∀ q : ℝ, R i/4-q-(0+1*(1/2^2*R i)+-q) = 0 := fun q => by ring
        have := this (sg s*((r0:ℝ)/2^10))
        rw [neg_mul]
        unfold sg at this
        rw [this]; simp
    refine momT_ok hf hσ hC hLM s hd (fun i => by ring) (fun k => ?_) fun hb i k => ?_
    · rw [mul_assoc,sg_mul_abs]
      have h₁ := shift_nat (r0*C.b) 8
      refine le_trans ?_ (h₁.trans (le_of_eq (by push_cast; rfl)))
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (r0:ℝ)/2^10),abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have := mul_le_mul_of_nonneg_left (hC.b k) (by positivity : (0:ℝ) ≤ (r0:ℝ)/2^8)
      push_cast
      calc
        _ = (r0:ℝ)/2^8*(|β k| *2^56) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · have h₁ := mag_ok hσ hd hb i
      set mg := magT (close h 0 (conT h (not s) (Nat.shiftLeft r0 (Nat.sub h.s 10)) 0 (linT h false (Nat.shiftRight h.u 2) 0 (raw 0) Rq)))
      have h₂ : |R i/4-sg s*((r0:ℝ)/2^10)| *2^56 ≤ ((mg <<< (56-h.s):ℕ):ℝ) := by
        rw [Nat.shiftLeft_eq]; push_cast
        have e : (2:ℝ)^56 = 2^h.s*2^(56-h.s) := by rw [←pow_add,hs]
        rw [e,←mul_assoc]
        exact mul_le_mul_of_nonneg_right h₁ (by positivity)
      have h₃ := up_mul (a:=4*(mg <<< (56-h.s))) (x:=4*|R i/4-sg s*((r0:ℝ)/2^10)|) (by positivity) (abs_nonneg _) (by push_cast; push_cast at h₂; linarith) (hC.b k)
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      refine le_trans (le_of_eq (by ring)) h₃
  exact key _ _
end W22
end

/- Source module: V22Near -/
@[expose] public section

/-! Sources, denominator, conditional mean and displacement speeds of a block. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h S : Sh} {σ x y : ι → ℝ}

section arith
variable {M : Marks L₀} {A : W} {R Q' : T} {a : ι → ℝ}
theorem Raw.add (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hR : In h M σ x R) : Raw h M σ (fun i => a i+x i) (linT h false h.u 0 A R) :=
  (linT_ok hσ false (coef_ok (κ:=1) (by rw [one_mul,u_real hf])) hA hR).congr fun i => by simp [sg]
theorem Raw.sub (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hR : In h M σ x R) : Raw h M σ (fun i => a i-x i) (linT h true h.u 0 A R) :=
  (linT_ok hσ true (coef_ok (κ:=1) (by rw [one_mul,u_real hf])) hA hR).congr fun i => by simp [sg]; ring
theorem Raw.nat (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) (n : ℕ) (hA : Raw h M σ a A) (hR : In h M σ x R) :
    Raw h M σ (fun i => a i+sg neg*(n*x i)) (linT h neg (Nat.mul n h.u) 0 A R) :=
  linT_ok hσ neg (coef_ok (κ:=n) (by rw [←u_real hf]; exact (Nat.cast_mul n h.u).symm)) hA hR
theorem Raw.shr (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) {m : ℕ} (hm : m ≤ 48) (hA : Raw h M σ a A) (hR : In h M σ x R) :
    Raw h M σ (fun i => a i+sg neg*(1/2^m*x i)) (linT h neg (Nat.shiftRight h.u m) 0 A R) :=
  linT_ok hσ neg (coef_ok (half_coef hf (by rw [hf.s]; exact hm))) hA hR
theorem Raw.one (hf : h.Fits L₀) (hA : Raw h M σ a A) : Raw h M σ (fun i => a i+1) (conT h false h.u 0 A) :=
  (conT_ok hf false (coef_ok (κ:=1) (by rw [one_mul,u_real hf])) hA).congr fun i => by simp [sg]
theorem Raw.mul1 (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hR : In h M σ x R) (hQ : In h M σ y Q') : Raw h M σ (fun i => a i+x i*y i) (mulT h false 1 A R Q') :=
  (mulT_ok hf hσ false 1 hA hR hQ).congr fun i => by simp [sg]
theorem Raw.mulm (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hR : In h M σ x R) (hQ : In h M σ y Q') : Raw h M σ (fun i => a i-x i*y i) (mulT h true 1 A R Q') :=
  (mulT_ok hf hσ true 1 hA hR hQ).congr fun i => by simp [sg]; ring
theorem Raw.close (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hA : Raw h M σ a A) (hxy : ∀ i, a i = y i) : In h M σ y (close h 0 A) :=
  close_ok hf hσ hA fun i => by rw [hxy i]; simp

theorem mulT_bad1 (neg : Bool) (c : ℕ) (A : W) (R : T) : mulT h neg c A T.bad R = W.bad := by cases A <;> rfl
theorem mulT_bad2 (neg : Bool) (c : ℕ) (A : W) (R : T) : mulT h neg c A R T.bad = W.bad := by cases A <;> cases R <;> rfl
theorem mulT_bad0 (neg : Bool) (c : ℕ) (P R : T) : mulT h neg c W.bad P R = W.bad := rfl
theorem close_bad (e : ℕ) : close h e W.bad = T.bad := rfl
theorem mul_good {P R : T} (hg : good (mul h P R) = true) : good P = true ∧ good R = true := by
  cases P with
  | bad => exact absurd hg (by unfold mul; rw [mulT_bad1,close_bad]; simp [good,Tc])
  | mk X u w z r => cases R with
    | bad => exact absurd hg (by unfold mul; rw [mulT_bad2,close_bad]; simp [good,Tc])
    | mk X' u' w' z' r' => exact ⟨rfl,rfl⟩
theorem good_ne {P : T} (hg : good P = true) : P ≠ T.bad := fun hh => by subst hh; simp [good,Tc] at hg
end arith

variable {P : Panel} {M : Marks P.S.L} {D : Data}
/-- The converted panel. -/
structure PanTOK (h : Sh) (M : Marks P.S.L) (σ : ι → ℝ) (P : Panel) (D : Data) (N : PanT) : Prop where
  cell : ∀ i < D.C, CellTOK h M σ (cellN N i) (D.U i) (D.τ i) (D.ω i) (D.β i)
  bz : ∀ i < D.C, (cellN N i).bz = (cellAt P i).bz
  L : ∀ c < P.U, ∀ e, In h M σ (fun _ => D.L (cutAt P c) e) (knotN N (cutAt P c) e).L
  v : ∀ c < P.U, ∀ e, In h M σ (fun _ => D.v (cutAt P c) e) (knotN N (cutAt P c) e).u
  far : N.far = farD P

/-! ### The far test on short numbers -/
theorem memN_ok {i : ℕ} : ∀ {l : List ℕ}, memN i l = true → l.contains i = true := by
  intro l
  induction l with
  | nil => intro h; exact Bool.noConfusion h
  | cons x l ih =>
    intro h
    have h : cd (Nat.beq x i) true (memN i l) = true := h
    rw [List.contains_iff_mem]
    cases hb : Nat.beq x i
    · rw [hb] at h
      exact List.mem_cons_of_mem _ (List.contains_iff_mem.mp (ih h))
    · rw [Nat.eq_of_beq_eq_true hb]; exact List.mem_cons_self
theorem memP_ok {i : ℕ} {e : Bool} : ∀ {l : List (ℕ × Bool)}, memP i e l = true → l.contains (i,e) = true := by
  intro l
  induction l with
  | nil => intro h; exact Bool.noConfusion h
  | cons x l ih =>
    intro h
    have h : cd (and (Nat.beq x.1 i) (cd e x.2 (not x.2))) true (memP i e l) = true := h
    rw [List.contains_iff_mem]
    cases hb : and (Nat.beq x.1 i) (cd e x.2 (not x.2))
    · rw [hb] at h
      exact List.mem_cons_of_mem _ (List.contains_iff_mem.mp (ih h))
    · obtain ⟨j,e'⟩ := x
      rw [Bool.and_eq_true] at hb
      have h₁ : j = i := Nat.eq_of_beq_eq_true hb.1
      have h₂ : e' = e := by have := hb.2; revert this; cases e <;> cases e' <;> simp [cd]
      rw [h₁,h₂]; exact List.mem_cons_self
theorem lnF_eq (n : ℕ) : lnF n = lnTwo n := by
  have h : ∀ l : List ℕ, List.rec (motive := fun _ => ℕ) n (fun k _ ih => cd (Nat.ble n (Nat.pow 2 k)) k ih) l = ladder n l := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      show cd (Nat.ble n (Nat.pow 2 k)) k _ = _
      rw [ih]
      show _ = bif Nat.ble n (2^k) then k else ladder n l
      show cd (Nat.ble n (2^k)) k _ = _
      cases Nat.ble n (2^k) <;> rfl
  simp only [lnF,Nat.mul_eq,Nat.add_eq,lnTwo,bitsN]
  exact congrArg (fun x => (x+56)*99900000000000000) (h [18,19,20,21,22,23,24,25,26,27,28,30,32,36,40,64])
theorem orB_iff {a b : Bool} : orB a b = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> decide
theorem andB_iff {a b : Bool} : and a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
theorem qf_ok {h : Sh} {e : ℕ} {P : T} {k : ℕ → ℕ → ℕ → Bool} (ok : qf h e P k = true) :
    ∃ a b d : ℕ, k a b d = true ∧ (coarse h e P).a = (a:ℤ)-b ∧ (coarse h e P).dev = d ∧ (coarse h e P).mag = a+b+d := by
  cases P with
  | bad => exact Bool.noConfusion ok
  | mk X u w z r =>
    set j := 56-(h.s+e) with hj
    have hd : (coarse h e (T.mk X u w z r)).dev = 0+0+(((u-(ap h X+an h X))+(w+z)+r) <<< j) := rfl
    have ha : (coarse h e (T.mk X u w z r)).a = (((ap h X) <<< j:ℕ):ℤ)-(((an h X) <<< j:ℕ):ℤ) := subZ_eq _ _
    refine ⟨(ap h X) <<< j,(an h X) <<< j,((u-(ap h X+an h X))+(w+z)+r) <<< j,ok,ha,by rw [hd]; omega,?_⟩
    show (coarse h e (T.mk X u w z r)).a.natAbs+(0+0)+(((u-(ap h X+an h X))+(w+z)+r) <<< j) = _
    rw [ha]
    have h₀ : ap h X = 0 ∨ an h X = 0 := by
      show (X &&& h.top)-h.half = 0 ∨ h.half-(X &&& h.top) = 0
      omega
    rcases h₀ with h₀ | h₀ <;> rw [h₀,Nat.zero_shiftLeft] <;>
      simp only [Nat.cast_zero,zero_sub,sub_zero,Int.natAbs_neg,Int.natAbs_natCast] <;> omega
theorem gp_eq {y a d dv b : ℕ} {Y U : Q} (hy : (y:ℤ) = Y.a+2^70) (ha : (a:ℤ) = U.a+2^70) (hd : Y.dev = d) (hv : U.dev = dv) :
    gapN Y U b = gp y a d dv-b := by
  unfold gapN
  show _ = (y-a+(a-y))-(d+dv)-b
  rw [hd,hv]
  omega
theorem farC_ok {near site : List ℕ} {y d p q t : ℕ} : ∀ {l : List FC} {i : ℕ}, farC near site y d p q t l i = true → ∀ k x, l[k]? = some x →
    (p+x.lx ≤ (gp y x.a d x.dv-x.b)*(gp y x.a d x.dv-x.b)+q ∨ near.contains (i+k) = true) ∧
      (t ≤ (gp y x.a d x.dv-x.bz)*(gp y x.a d x.dv-x.bz) ∨ site.contains (i+k) = true) := by
  intro l
  induction l with
  | nil => intro i _ k x h; simp at h
  | cons v l ih =>
    intro i ok k x h
    obtain ⟨a,dv,b,bz,lx⟩ := v
    have ok : and (and (orB (Nat.ble (p+lx) ((gp y a d dv-b)*(gp y a d dv-b)+q)) (memN i near)) (orB (Nat.ble t ((gp y a d dv-bz)*(gp y a d dv-bz))) (memN i site)))
      (farC near site y d p q t l (i+1)) = true := ok
    rw [andB_iff,andB_iff,orB_iff,orB_iff] at ok
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      exact ⟨ok.1.1.imp Nat.le_of_ble_eq_true memN_ok,ok.1.2.imp Nat.le_of_ble_eq_true memN_ok⟩
    | succ k =>
      have := ih ok.2 k x (by simpa using h)
      rwa [show i+1+k = i+(k+1) by omega] at this
theorem farE_ok {src obs : List (ℕ × Bool)} {y d p q t : ℕ} : ∀ {l : List FE}, farE src obs y d p q t l = true → ∀ x ∈ l,
    (p+x.lx ≤ gp y x.a d x.dv*gp y x.a d x.dv+q ∨ src.contains (x.c,x.e) = true) ∧ (t ≤ gp y x.a d x.dv*gp y x.a d x.dv ∨ obs.contains (x.f,x.e) = true) := by
  intro l
  induction l with
  | nil => intro _ x h; simp at h
  | cons v l ih =>
    intro ok x h
    obtain ⟨c,f,e,a,dv,lx⟩ := v
    have ok : and (and (orB (Nat.ble (p+lx) (gp y a d dv*gp y a d dv+q)) (memP c e src)) (orB (Nat.ble t (gp y a d dv*gp y a d dv)) (memP f e obs)))
      (farE src obs y d p q t l) = true := ok
    rw [andB_iff,andB_iff,orB_iff,orB_iff] at ok
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ⟨ok.1.1.imp Nat.le_of_ble_eq_true memP_ok,ok.1.2.imp Nat.le_of_ble_eq_true memP_ok⟩
    · exact ih ok.2 x h
theorem farF_ok {h : Sh} {P : Panel} {j0 : ℤ} {n win : ℕ} {near site : List ℕ} {src obs : List (ℕ × Bool)} {Y J T2 hw V : T} {s : ℕ}
    (ok : farF h (farD P) near site src obs Y J T2 hw V s = true) :
    farOK P ⟨j0,n,win,near,site,src,obs⟩ (coarse h 0 Y) (coarse h 0 J) (coarse h 1 T2) (coarse h 0 hw) (coarse h 0 V) s = true := by
  unfold farF at ok
  obtain ⟨ya,yb,yd,ok,y₁,y₂,y₃⟩ := qf_ok ok
  obtain ⟨ja,jb,jd,ok,j₁,j₂,j₃⟩ := qf_ok ok
  obtain ⟨ta,tb,td,ok,t₁,t₂,t₃⟩ := qf_ok ok
  obtain ⟨wa,wb,wd,ok,w₁,w₂,w₃⟩ := qf_ok ok
  obtain ⟨va,vb,vd,ok,v₁,v₂,v₃⟩ := qf_ok ok
  rw [andB_iff,andB_iff,andB_iff,andB_iff] at ok
  obtain ⟨⟨l₁,l₂,l₃⟩,g,ok⟩ := ok
  beta_reduce at ok
  rw [andB_iff] at ok
  have l₁ : ya+yb+yd ≤ 4323455642275676160 := Nat.le_of_ble_eq_true l₁
  have l₂ : ja+jb+jd ≤ 144115188075855872 := Nat.le_of_ble_eq_true l₂
  have l₃ : wa+wb+wd ≤ 1441151880758558720 := Nat.le_of_ble_eq_true l₃
  rw [lnF_eq,lnF_eq] at ok
  have hO : ONE = 72057594037927936 := by unfold ONE; norm_num
  set y : ℕ := 1180591620717411303424+ya-yb with hy
  set p : ℕ := (lnTwo (50000*(((va+vb+vd)/72057594037927936+1)*4))+2*(td+tb))*72057594037927936 with hp
  set q : ℕ := 2*ta*72057594037927936+1393796574908163946345982392040522594123776 with hq
  set t : ℕ := lnTwo (50000*s)*72057594037927936 with ht
  have ok₁ : farC near site y yd p q t (farD P).cells 0 = true := ok.1
  have ok₂ : farE src obs y yd p q t (farD P).ends = true := ok.2
  have hy' : (y:ℤ) = (coarse h 0 Y).a+2^70 := by rw [y₁,hy]; push_cast [show yb ≤ 1180591620717411303424+ya by omega]; norm_num; ring
  have g : (P.cells.all (fun C => farA C.U C.lx) && (farI P).all (fun x => farA (knotAt P (cutAt P x.1) x.2).u (knotAt P (cutAt P x.1) x.2).lx)) = true := g
  rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at g
  -- one test
  have key : ∀ (U : Q) (lx : ℤ) (ρ : ℕ), farA U lx = true → p+(2*lx*ONE+2^140).toNat ≤ ρ*ρ+q →
      ((lnTwo (50000*(((coarse h 0 V).mag/ONE+1)*4)):ℤ)+2*((coarse h 1 T2).dev:ℤ)-2*(coarse h 1 T2).a)*ONE+2*lx*ONE ≤ (ρ:ℤ)*ρ := by
    intro U lx ρ hU h₁
    have hU := (of_decide_eq_true hU).2
    rw [hO] at hU h₁
    rw [v₃,t₂,t₁,hO]
    have h₂ : ((p+(2*lx*((72057594037927936:ℕ):ℤ)+2^140).toNat:ℕ):ℤ) ≤ ((ρ*ρ+q:ℕ):ℤ) := by exact_mod_cast h₁
    rw [Nat.cast_add,Int.toNat_of_nonneg hU,hp,hq] at h₂
    have e : (2:ℤ)^140 = 1393796574908163946345982392040522594123776 := by norm_num
    rw [e] at h₂
    generalize lnTwo (50000*(((va+vb+vd)/72057594037927936+1)*4)) = A at h₂ ⊢
    push_cast at h₂ ⊢
    linarith
  unfold farOK
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.mem_range]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,fun i hi => ?_⟩,fun c hc e he => ?_⟩
  · rw [y₃,hO]; exact Nat.ble_eq_true_of_le (by omega)
  · rw [j₃,hO]; exact Nat.ble_eq_true_of_le (by omega)
  · rw [w₃,hO]; exact Nat.ble_eq_true_of_le (by omega)
  · have hc : cellAt P i = P.cells[i] := by
      unfold cellAt; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; rfl
    have hg := g.1 (cellAt P i) (by rw [hc]; exact List.getElem_mem hi)
    have hx : (farD P).cells[i]? = some (fcOf (cellAt P i)) := by
      show (P.cells.map fcOf)[i]? = _
      rw [List.getElem?_map,List.getElem?_eq_getElem hi,hc]; rfl
    obtain ⟨o₁,o₂⟩ := farC_ok ok₁ i _ hx
    rw [Nat.zero_add] at o₁ o₂
    have ha : (((cellAt P i).U.a+2^70).toNat:ℤ) = (cellAt P i).U.a+2^70 := Int.toNat_of_nonneg (of_decide_eq_true hg).1
    have G : ∀ b, gapN (coarse h 0 Y) (cellAt P i).U b = gp y ((cellAt P i).U.a+2^70).toNat yd (cellAt P i).U.dev-b := fun b => gp_eq hy' ha y₂ rfl
    refine ⟨?_,?_⟩
    · rcases o₁ with o₁ | o₁
      · refine Or.inr (decide_eq_true ?_)
        rw [G]; exact key _ _ _ hg o₁
      · exact Or.inl o₁
    · rcases o₂ with o₂ | o₂
      · refine Or.inr (Nat.ble_eq_true_of_le ?_)
        rw [G,hO]; exact o₂
      · exact Or.inl o₂
  · have hm : (c,e) ∈ farI P := List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,by cases e <;> simp⟩
    have hg := g.2 _ hm
    obtain ⟨o₁,o₂⟩ := farE_ok ok₂ (feOf P (c,e)) (List.mem_map_of_mem hm)
    have ha : (((knotAt P (cutAt P c) e).u.a+2^70).toNat:ℤ) = (knotAt P (cutAt P c) e).u.a+2^70 := Int.toNat_of_nonneg (of_decide_eq_true hg).1
    have G : gapN (coarse h 0 Y) (knotAt P (cutAt P c) e).u 0 = gp y ((knotAt P (cutAt P c) e).u.a+2^70).toNat yd (knotAt P (cutAt P c) e).u.dev := gp_eq hy' ha y₂ rfl
    refine ⟨?_,?_⟩
    · rcases o₁ with o₁ | o₁
      · refine Or.inr (decide_eq_true ?_)
        rw [G]; exact key _ _ _ hg o₁
      · exact Or.inl o₁
    · rcases o₂ with o₂ | o₂
      · refine Or.inr (Nat.ble_eq_true_of_le ?_)
        rw [G,hO]; exact o₂
      · exact Or.inl o₂

theorem hasT_of {f : Fm} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hS : P.S.Fits) (hF : FmFits h f P.S) : ∀ (l : List Q) (x : ℕ → ℝ), HasL P.S M 56 x l →
    HasT h M σ (fun m _ => x m) (l.map (ofQ h f P.S)) := by
  intro l
  induction l with
  | nil => intro x _; exact HasT.nil _
  | cons A l ih => intro x hx; exact HasT.cons (ofQ_ok hf hnb hS hF hx.1) (ih _ hx.2)

theorem panT_ok {f : Fm} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hF : FmFits h f P.S) (hP : PanelOK P M D) : PanTOK h M σ P D (panT h f P) := by
  have conv : ∀ {x : ℝ} {A : Q}, Mem P.S M 56 x A → In h M σ (fun _ => x) (ofQ h f P.S A) := fun hA => ofQ_ok hf hnb hP.fits hF hA
  have hc : ∀ i < D.C, cellN (panT h f P) i = cellT h f P.S (cellAt P i) := by
    intro i hi
    unfold cellN panT cellAt
    rw [getL_eq,mapL_eq,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (by rw [hP.len]; exact hi)]
    rfl
  have hk : ∀ f' e, knotN (panT h f P) f' e = ⟨T.bad,T.bad⟩ ∨ knotN (panT h f P) f' e = knotT h f P.S (knotAt P f' e) := by
    intro f' e
    unfold knotN panT knotAt
    cases e
    · show getL _ (mapL _ P.hi) f' = _ ∨ getL _ (mapL _ P.hi) f' = knotT h f P.S (P.hi.getD f' _)
      rw [getL_eq,mapL_eq,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
      cases P.hi[f']? <;> simp
    · show getL _ (mapL _ P.lo) (f'+1) = _ ∨ getL _ (mapL _ P.lo) (f'+1) = knotT h f P.S (P.lo.getD (f'+1) _)
      rw [getL_eq,mapL_eq,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
      cases P.lo[f'+1]? <;> simp
  constructor
  · intro i hi
    rw [hc i hi]
    have hC := hP.cell i hi
    refine ⟨conv hC.U,conv hC.tau,?_,hC.pos,hC.b,hC.w0⟩
    show HasT h M σ _ (mapL _ _)
    rw [mapL_eq]
    exact hasT_of hf hnb hP.fits hF _ _ hC.mu
  · intro i hi; rw [hc i hi]; rfl
  · intro c hc e
    rcases hk (cutAt P c) e with h₁ | h₁ <;> rw [h₁]
    · trivial
    · exact conv (hP.endL c hc e)
  · intro c hc e
    rcases hk (cutAt P c) e with h₁ | h₁ <;> rw [h₁]
    · trivial
    · exact conv (hP.endv c hc e)
  · rfl

section src
variable {N : PanT} {g : Blk} {y T₀ : ι → ℝ} {Y T2 : T}
theorem diffT_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {A B : T} {a b : ι → ℝ} (hA : In h M σ a A) (hB : In h M σ b B) : In h M σ (fun i => a i-b i) (diffT h A B) :=
  (((raw0 σ).add hf hσ hA).sub hf hσ hB).close hf hσ fun i => by ring
theorem quart_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {A : T} {a : ι → ℝ} (hA : In h M σ a A) : In h M σ (fun i => a i/4) (quart h A) :=
  ((raw0 σ).shr hf hσ false (m:=2) (by norm_num) hA).close hf hσ fun i => by simp only [sg,cond_false]; ring

structure NearOK (h : Sh) (M : Marks P.S.L) (σ : ι → ℝ) (D : Data) (y : ι → ℝ) (i : ℕ) (x : NearT) : Prop where
  ix : x.i = i
  C : CellTOK h M σ x.C (D.U i) (D.τ i) (D.ω i) (D.β i)
  R : In h M σ (fun k => y k-D.U i) x.R
  p0 : In h M σ (fun k => D.P (y k) i 0) x.p0
  p1 : In h M σ (fun k => 4*D.P (y k) i 1) x.p1
  p2 : In h M σ (fun k => 16*D.P (y k) i 2) x.p2

theorem near1_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hN : PanTOK h M σ P D N) (hLM : 1 ≤ g.LM) (hY : In h M σ y Y) {i : ℕ} (hi : i < D.C) :
    NearOK h M σ D y i (near1 h N g Y i) := by
  have hC := hN.cell i hi
  have hR := diffT_ok hf hσ hY hC.U
  have hm := moments_ok hf hσ hLM hC hR
  unfold near1
  cases hh : moments h g (cellN N i) (diffT h Y (cellN N i).U) with
  | mk p0 p1 p2 =>
    rw [hh] at hm
    beta_reduce
    rw [hh]
    exact ⟨rfl,hC,hR,hm.p0,hm.p1,hm.p2⟩

theorem gauss_ok2 (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hgm : g.gm < h.s) {l r t : ι → ℝ} {L R : T}
    (hT : In h M σ (fun k => 2*t k) T2) (hL : In h M σ l L) (hR : In h M σ r R) :
    In h M σ (fun k => Real.exp (-(r k^2/2)+l k-t k)) (gauss h S g T2 L R) := by
  have h₁ := ((((raw0 σ).nat hf hσ false 2 hL).mulm hf hσ hR hR).sub hf hσ hT).close (y:=fun k => 2*l k-r k*r k-2*t k) hf hσ fun k => by simp [sg]
  refine (gexp2_ok hf hS hs hσ hgm (fl:=4611686018427387904) (fh:=4611686018427387904) (F:=1) (by norm_num) le_rfl (by norm_num) (by norm_num) h₁).congr fun k => ?_
  rw [one_mul]; congr 1; ring

theorem gauss_G (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hgm : g.gm < h.s) {i : ℕ} {x : NearT}
    (hT : In h M σ (fun k => 2*T₀ k) T2) (hx : NearOK h M σ D y i x) : In h M σ (fun k => D.G (y k) (T₀ k) i) (gauss h S g T2 x.C.tau x.R) :=
  gauss_ok2 hf hS hs hσ hgm hT hx.C.tau hx.R

theorem tiltW_ex (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) : ∀ (l : List NearT) (ws : List (ℕ × ℕ)) (A : W), (∀ x ∈ l, ∃ i, NearOK h M σ D y i x) →
    (∃ a, Raw h M σ a A) → ∃ a, Raw h M σ a (tiltW h l ws A) := by
  intro l
  induction l with
  | nil => intro ws A _ hA; exact hA
  | cons x l ih =>
    intro ws A hx hA
    refine ih ws.tail _ (fun z hz => hx z (List.mem_cons_of_mem _ hz)) ?_
    obtain ⟨a,ha⟩ := hA
    obtain ⟨i,hi⟩ := hx x List.mem_cons_self
    have co : ∀ c : ℕ, |(c:ℝ)/2^h.s*2^h.s-c| ≤ ((0:ℕ):ℝ) := fun c => coef_ok (div_mul_cancel₀ _ (by positivity))
    show ∃ a, Raw h M σ a (cd (Nat.beq (ws.headD (0,0)).1 0) A _)
    cases hb : Nat.beq (ws.headD (0,0)).1 0
    · exact ⟨_,linT_ok hσ false (co _) (mulT_ok hf hσ true 1 (linT_ok hσ false (co _) ha hi.C.tau) hi.R
        (close_ok hf hσ (linT_ok hσ false (co _) (raw0 σ) hi.R) (e:=0) fun i => le_of_eq (by rw [sub_self]; simp))) hi.p0⟩
    · exact ⟨a,ha⟩
theorem tilt_ex (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (l : List NearT) (hl : ∀ x ∈ l, ∃ i, NearOK h M σ D y i x) :
    ∃ t : ι → ℝ, In h M σ (fun k => 2*t k) (tiltT h g l) := by
  obtain ⟨a,ha⟩ := tiltW_ex hf hσ l g.ws _ hl ⟨_,raw0 σ⟩
  obtain ⟨z,hz⟩ := straight_ok hf (close_ok hf hσ (conT_ok hf true (coef_ok (κ:=2) (c:=Nat.mul 2 h.u) (by rw [←u_real hf]; exact (Nat.cast_mul 2 h.u).symm)) ha) (e:=0) fun i => le_of_eq (by rw [sub_self]; simp))
  exact ⟨fun k => z k/2,hz.congr fun k => by ring⟩

/-! ### Folds over the kept sources -/
theorem denW_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (q : ℕ → NearT × T) : ∀ (l : List ℕ) (A : W) (a : ι → ℝ), (∀ i ∈ l, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (T₀ k) i) (q i).2) →
    Raw h M σ a A → Raw h M σ (fun k => a k+(l.map fun i => D.G (y k) (T₀ k) i*D.P (y k) i 0).sum) (denW h (l.map q) A) := by
  intro l
  induction l with
  | nil => intro A a _ hA; exact hA.congr fun k => by simp
  | cons i l ih =>
    intro A a hl hA
    have hi := hl i List.mem_cons_self
    refine (ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (hA.mul1 hf hσ hi.2 hi.1.p0) : Raw h M σ _ (denW h ((i::l).map q) A)).congr fun k => ?_
    rw [List.map_cons,List.sum_cons]; ring
theorem numW_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {Uw : T} (hU : In h M σ (fun _ => D.U g.win) Uw) (q : ℕ → NearT × T) : ∀ (l : List ℕ) (A : W) (a : ι → ℝ),
    (∀ i ∈ l, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (T₀ k) i) (q i).2) →
    Raw h M σ a A → Raw h M σ (fun k => a k+(l.map fun i => D.G (y k) (T₀ k) i*((D.U g.win-D.U i)*D.P (y k) i 0-D.P (y k) i 1)).sum) (numW h g Uw (l.map q) A) := by
  intro l
  induction l with
  | nil => intro A a _ hA; exact hA.congr fun k => by simp
  | cons i l ih =>
    intro A a hl hA
    have hi := hl i List.mem_cons_self
    have h₁ := (raw0 σ).shr hf hσ true (m:=2) (by norm_num) hi.1.p1
    have h₂ : In h M σ (fun k => (D.U g.win-D.U i)*D.P (y k) i 0-D.P (y k) i 1)
        (close h 0 (cd (Nat.beq (q i).1.i g.win) (linT h true (Nat.shiftRight h.u 2) 0 (raw 0) (q i).1.p1)
          (mulT h false 1 (linT h true (Nat.shiftRight h.u 2) 0 (raw 0) (q i).1.p1) (diffT h Uw (q i).1.C.U) (q i).1.p0))) := by
      cases hb : Nat.beq (q i).1.i g.win
      · exact (h₁.mul1 hf hσ (diffT_ok hf hσ hU hi.1.C.U) hi.1.p0).close hf hσ fun k => by simp only [sg,cond_true]; ring
      · have := Nat.eq_of_beq_eq_true hb
        rw [hi.1.ix] at this
        exact h₁.close hf hσ fun k => by rw [this]; simp only [sg,cond_true]; ring
    refine (ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (hA.mul1 hf hσ hi.2 h₂) : Raw h M σ _ (numW h g Uw ((i::l).map q) A)).congr fun k => ?_
    rw [List.map_cons,List.sum_cons]; ring

theorem raw_u (hf : h.Fits P.S.L) (σ : ι → ℝ) {x : ι → ℝ} {c : ℕ} (hc : c ≤ 2^8) (hx : ∀ k, |x k| *2^56 ≤ c) : Raw h M σ x (raw h.u) := by
  refine raw_ok σ fun k => ?_
  rw [u_real hf,hf.s]
  have h₁ : (c:ℝ) ≤ 2^8 := by exact_mod_cast hc
  have h₂ := (hx k).trans h₁
  have : |x k| *2^(2*48) = |x k| *2^56*2^40 := by ring
  rw [this]
  linarith

theorem keep (hP : PanelOK P M D) {l : List ℕ} (hl : l.Nodup) (hs : ∀ i ∈ l, i < D.C) (f : ℕ → ι → ℝ) (ho : ∀ k, ∀ i < D.C, i ∉ l → |f i k| *2^56 ≤ 1) :
    ∃ r : ι → ℝ, (∀ k, |r k| *2^56 ≤ ((14:ℕ):ℝ)) ∧ ∀ k, r k+(l.map fun i => f i k).sum = ∑ i ∈ range D.C, f i k := by
  refine ⟨fun k => ∑ i ∈ range D.C, if i ∈ l then 0 else f i k,fun k => ?_,fun k => ?_⟩
  · have h₁ := omitted (C:=D.C) (l:=l) (f:=fun i => f i k) (c:=1/2^56) (by positivity) fun i hi hn => by
      rw [le_div_iff₀ (by positivity)]; exact ho k i hi hn
    calc
      _ ≤ (D.C:ℝ)*(1/2^56)*2^56 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = (D.C:ℝ) := by field_simp
      _ ≤ _ := by exact_mod_cast hP.small
  · rw [keep_sum hl hs (fun i => f i k)]; ring

/-- `G P`-products over the kept sources give denominator, inverse and conditional mean. -/
theorem den_ok2 (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) (hn : g.near.Nodup) (hn' : ∀ i ∈ g.near, i < D.C) (q : ℕ → NearT × T)
    (hq : ∀ i ∈ g.near, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (T₀ k) i) (q i).2)
    (ho : ∀ k, ∀ i < D.C, i ∉ g.near → |D.G (y k) (T₀ k) i*D.P (y k) i 0| *2^56 ≤ 1) :
    In h M σ (fun k => D.den (y k) (T₀ k)) (close h 0 (denW h (g.near.map q) (raw h.u))) := by
  obtain ⟨r,h₁,h₂⟩ := keep hP hn hn' (fun i k => D.G (y k) (T₀ k) i*D.P (y k) i 0) ho
  exact (denW_ok hf hσ q g.near _ _ hq (raw_u hf σ (by norm_num) h₁)).close hf hσ h₂
theorem num_ok2 (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) (hn : g.near.Nodup) (hn' : ∀ i ∈ g.near, i < D.C) (q : ℕ → NearT × T)
    {Uw : T} (hU : In h M σ (fun _ => D.U g.win) Uw)
    (hq : ∀ i ∈ g.near, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (T₀ k) i) (q i).2)
    (ho : ∀ k, ∀ i < D.C, i ∉ g.near → |D.G (y k) (T₀ k) i*((D.U g.win-D.U i)*D.P (y k) i 0-D.P (y k) i 1)| *2^56 ≤ 1) :
    In h M σ (fun k => D.num (y k) (T₀ k) g.win) (close h 0 (numW h g Uw (g.near.map q) (raw h.u))) := by
  obtain ⟨r,h₁,h₂⟩ := keep hP hn hn' (fun i k => D.G (y k) (T₀ k) i*((D.U g.win-D.U i)*D.P (y k) i 0-D.P (y k) i 1)) ho
  exact (numW_ok hf hσ hU q g.near _ _ hq (raw_u hf σ (by norm_num) h₁)).close hf hσ h₂

/-! ### Columns, ends and speeds -/
variable {H v : ι → ℝ} {Uw hw V : T}
theorem off_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hU : In h M σ (fun _ => D.U g.win) Uw) (hh : In h M σ (fun k => H k-(y k-D.U g.win)) hw)
    {u : ℝ} {A : T} (hA : In h M σ (fun _ => u) A) : In h M σ (fun k => H k-(y k-u)) (off h Uw hw A) :=
  ((((raw0 σ).add hf hσ hh).add hf hσ hA).sub hf hσ hU).close hf hσ fun i => by ring

theorem colE_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {i : ℕ} {x : NearT} {G e : T} (hx : NearOK h M σ D y i x) (hG : In h M σ (fun k => D.G (y k) (T₀ k) i) G)
    (he : In h M σ (fun k => H k-(y k-D.U i)) e) (hV : In h M σ v V) :
    In h M σ (fun k => D.colT (y k) (T₀ k) (H k) i*v k) (colE h V x.R x.p0 x.p1 x.p2 G e) := by
  have h₁ := (((raw0 σ).mul1 hf hσ hx.R hx.p0).shr hf hσ true (m:=2) (by norm_num) hx.p1).close (y:=fun k => (y k-D.U i)*D.P (y k) i 0-D.P (y k) i 1) hf hσ
    fun k => by simp only [sg,cond_true]; ring
  have h₂ := ((((((raw0 σ).add hf hσ hx.p0).mul1 hf hσ he h₁).mul1 hf hσ (quart_ok hf hσ hx.R) hx.p1).shr hf hσ true (m:=4) (by norm_num) hx.p2)).close
    (y:=fun k => D.P (y k) i 0+(H k-(y k-D.U i))*((y k-D.U i)*D.P (y k) i 0-D.P (y k) i 1)+((y k-D.U i)*D.P (y k) i 1-D.P (y k) i 2)) hf hσ
    fun k => by simp only [sg,cond_true]; ring
  exact (mul_ok hf hσ (mul_ok hf hσ hG h₂) hV).congr fun k => rfl

/-- `±0.2` times the packed end term. -/
theorem jump1_ok (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hgm : g.gm < h.s) (hN : PanTOK h M σ P D N)
    (hT : In h M σ (fun k => 2*T₀ k) T2) (hY : In h M σ y Y) (hU : In h M σ (fun _ => D.U g.win) Uw) (hh : In h M σ (fun k => H k-(y k-D.U g.win)) hw) (hV : In h M σ v V)
    {c : ℕ} (hc : c < P.U) (e : Bool) :
    In h M σ (fun k => 5*(D.sideT (y k) (T₀ k) (H k) (cutAt P c) e*v k)) (jump1 h S g Y T2 Uw hw V (knotN N (cutAt P c) e)) := by
  have hu := hN.v c hc e
  refine (cutT_ok hf hσ (mul_ok hf hσ (mul_ok hf hσ (gauss_ok2 hf hS hs hσ hgm hT (hN.L c hc e) (diffT_ok hf hσ hY hu)) (off_ok hf hσ hU hh hu)) hV)).congr fun k => ?_
  unfold Data.sideT; ring

theorem spD_ok (hσ : ∀ i, |σ i| ≤ 1) (hf : h.Fits P.S.L) (hP : PanelOK P M D) {i₀ c : ℕ} (hi₀ : i₀ < D.C) (hc : c < P.U) (f₀ : ℕ → ι → ℝ) (q : ℕ → T) :
    ∀ (l : List ℕ) (A : W) (a : ι → ℝ), (∀ i ∈ l, i < D.C ∧ In h M σ (f₀ i) (q i)) → Raw h M σ a A →
      Raw h M σ (fun k => a k+(l.map fun i => f₀ i k*(D.q i c-D.q i₀ c)).sum) (spD h c (P.diff.getD i₀ []) (l.map fun i => (i,q i)) A) := by
  intro l
  induction l with
  | nil => intro A a _ hA; exact hA.congr fun k => by simp
  | cons i l ih =>
    intro A a hl hA
    obtain ⟨hi,hq⟩ := hl i List.mem_cons_self
    have hd := hP.diff i₀ hi₀ i hi c hc
    have key : ∀ (d : ℝ) (m : ℕ), |d*2^60-m| ≤ 1 → |d*2^h.s-((Nat.shiftRight m (Nat.sub 60 h.s):ℕ):ℝ)| ≤ ((2:ℕ):ℝ) := by
      intro d m hm
      have h₁ := shift_nat m (60-h.s)
      have h₂ := Nat.div_mul_le_self m (2^(60-h.s))
      have h₃ : ((Nat.shiftRight m (Nat.sub 60 h.s):ℕ):ℝ)*2^(60-h.s) ≤ m := by
        show (((m >>> (60-h.s)):ℕ):ℝ)*_ ≤ _
        rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast h₂
      have hp : (0:ℝ) < 2^(60-h.s) := by positivity
      rw [hf.s] at h₁ h₃ ⊢
      norm_num at h₁ h₃ hm ⊢
      rw [abs_le] at hm ⊢
      constructor <;> [linarith; linarith]
    have h₁ : Raw h M σ (fun k => a k+f₀ i k*(D.q i c-D.q i₀ c)) (Int.rec (motive := fun _ => W)
        (fun k => linT h false (Nat.shiftRight k (Nat.sub 60 h.s)) 2 A (q i)) (fun k => linT h true (Nat.shiftRight (Nat.succ k) (Nat.sub 60 h.s)) 2 A (q i))
        (getL 0 (getL [] (P.diff.getD i₀ []) i) c)) := by
      rw [getL_eq,getL_eq]
      cases hk : ((P.diff.getD i₀ []).getD i []).getD c 0 with
      | ofNat m =>
        rw [hk] at hd
        exact (linT_ok hσ false (key _ m (by simpa using hd)) hA hq).congr fun k => by simp [sg]; ring
      | negSucc m =>
        rw [hk] at hd
        refine (linT_ok hσ true (key (-(D.q i c-D.q i₀ c)) (m+1) ?_) hA hq).congr fun k => by simp only [sg,cond_true]; ring
        rw [Int.cast_negSucc] at hd
        rw [←abs_neg]; refine le_trans (le_of_eq ?_) hd
        congr 1; push_cast; ring
    refine (ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h₁ : Raw h M σ _ (spD h c (P.diff.getD i₀ []) ((i::l).map fun i => (i,q i)) A)).congr fun k => ?_
    rw [List.map_cons,List.sum_cons]; ring

theorem spJ_ok (hσ : ∀ i, |σ i| ≤ 1) (hf : h.Fits P.S.L) {c : ℕ} (jr : Bool → ι → ℝ) (q : ℕ × Bool → T) :
    ∀ (l : List (ℕ × Bool)) (A : W) (a : ι → ℝ), (∀ x ∈ l, x.1 = c → In h M σ (fun k => 5*(sg x.2*jr x.2 k)) (q x)) → Raw h M σ a A →
      Raw h M σ (fun k => a k+(l.map fun x => if x.1 = c then jr x.2 k else 0).sum) (spJ h c (l.map fun x => (x,q x)) A) := by
  intro l
  induction l with
  | nil => intro A a _ hA; exact hA.congr fun k => by simp
  | cons x l ih =>
    intro A a hl hA
    have h₁ : Raw h M σ (fun k => a k+if x.1 = c then jr x.2 k else 0) (cd (Nat.beq x.1 c) (linT h x.2 (Nat.shiftRight 922337203685477581 (Nat.sub 62 h.s)) 2 A (q x)) A) := by
      cases hb : Nat.beq x.1 c
      · have : x.1 ≠ c := fun hh => by rw [hh] at hb; simp at hb
        exact hA.congr fun k => by rw [if_neg this,add_zero]
      · have hx := Nat.eq_of_beq_eq_true hb
        refine (linT_ok hσ x.2 (κ:=1/5) ?_ hA (hl x List.mem_cons_self hx)).congr fun k => ?_
        · rw [hf.s]
          have : Nat.shiftRight 922337203685477581 (Nat.sub 62 48) = 56294995342131 := by decide +kernel
          rw [this,abs_le]; constructor <;> norm_num
        · rw [if_pos hx]
          have : sg x.2*sg x.2 = 1 := by cases x.2 <;> simp [sg]
          linear_combination (jr x.2 k)*this
    refine (ih _ _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h₁ : Raw h M σ _ (spJ h c ((x::l).map fun x => (x,q x)) A)).congr fun k => ?_
    rw [List.map_cons,List.sum_cons]; ring

theorem speeds_ok2 (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) (hn : g.near.Nodup) (hn' : ∀ i ∈ g.near, i < D.C) (hsr : g.src.Nodup)
    {i₀ : ℕ} (hi₀ : i₀ < D.C) (f₀ : ℕ → ι → ℝ) (jr : ℕ → Bool → ι → ℝ) (dq : ℕ → T) (jq : ℕ × Bool → T)
    (hd : ∀ i ∈ g.near, In h M σ (f₀ i) (dq i)) (hj : ∀ x ∈ g.src, x.1 < P.U → In h M σ (fun k => 5*(sg x.2*jr x.1 x.2 k)) (jq x))
    (od : ∀ k, ∀ i < D.C, i ∉ g.near → |f₀ i k| *3*2^56 ≤ 1) (oj : ∀ k, ∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jr c e k| *2^56 ≤ 1) :
    Fam P.U (speeds h P (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x,jq x)) i₀)
      (fun c q => In h M σ (fun k => jr c false k+jr c true k+∑ j ∈ range D.C, f₀ j k*(D.q j c-D.q i₀ c)) q) := by
  unfold speeds
  rw [mapL_eq]
  refine (Fam.range P.U).map _ fun c c' hc hcc => ?_
  subst hcc
  obtain ⟨r,h₁,h₂⟩ := keep hP hn hn' (fun i k => f₀ i k*(D.q i c'-D.q i₀ c')) fun k i hi hni => by
    rw [abs_mul]
    refine le_trans ?_ (od k i hi hni)
    have := mul_le_mul_of_nonneg_left (hP.size i₀ hi₀ i hi c' hc) (abs_nonneg (f₀ i k))
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set oe : Bool → ι → ℝ := fun e k => if (c',e) ∈ g.src then 0 else jr c' e k with hoe
  have h₃ : ∀ k e, |oe e k| *2^56 ≤ 1 := fun k e => by
    simp only [hoe]
    split_ifs with hh
    · simp
    · exact oj k c' hc e hh
  have h₄ : Raw h M σ (fun k => r k+(oe false k+oe true k)) (raw (Nat.shiftLeft 16 h.s)) := by
    refine raw_ok σ fun k => ?_
    have e : ((Nat.shiftLeft 16 h.s:ℕ):ℝ) = 16*2^48 := by
      show ((16 <<< h.s:ℕ):ℝ) = _
      rw [hf.s,Nat.shiftLeft_eq]; norm_num
    rw [e,hf.s]
    have a₁ := h₃ k false
    have a₂ := h₃ k true
    have a₃ := h₁ k
    have a₄ := (abs_add_le (r k) (oe false k+oe true k)).trans (add_le_add le_rfl (abs_add_le _ _))
    have a₅ : |r k+(oe false k+oe true k)| *2^56 ≤ 16 := by
      have := mul_le_mul_of_nonneg_right a₄ (by positivity : (0:ℝ) ≤ 2^56)
      push_cast at a₃
      linarith
    have : |r k+(oe false k+oe true k)| *2^(2*48) = |r k+(oe false k+oe true k)| *2^56*2^40 := by ring
    beta_reduce
    rw [this]
    nlinarith
  have h₅ := spD_ok hσ hf hP hi₀ hc f₀ dq g.near _ _ (fun i hi => ⟨hn' i hi,hd i hi⟩) h₄
  have h₆ := spJ_ok hσ hf (c:=c') (jr c') jq g.src _ _ (fun x hx hxc => (hj x hx (hxc ▸ hc)).congr fun k => by rw [hxc]) h₅
  rw [getL_eq]
  refine h₆.close hf hσ fun k => ?_
  rw [pair_sum g.src hsr c' (fun e => jr c' e k),←h₂ k]
  simp only [hoe]
  split_ifs <;> ring
end src
end W22
end

/- Source module: V22Row -/
@[expose] public section

/-! Observed cells and ends, and the theorem for a whole block. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {ι : Type} {h S : Sh} {σ : ι → ℝ} {P : Panel} {M : Marks P.S.L} {D : Data} {N : PanT} {g : Blk}

theorem unit_lo : ((1839796536686825612:ℕ):ℝ) ≤ unitR*2^62 ∧ unitR*2^62 ≤ ((1839796536686825614:ℕ):ℝ) := by
  have h₁ := abs_le.mp unit_close
  have h₂ : ((unitN:ℤ):ℝ) = 1839796536686825613 := by unfold unitN; norm_num
  rw [h₂] at h₁
  constructor <;> push_cast <;> linarith [h₁.1,h₁.2]

theorem phi_ok (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hgm : g.gm < h.s) {r : ι → ℝ} {R : T} (hR : In h M σ r R) :
    In h M σ (fun k => Real.exp (-(r k^2/2))*unitR) (phi h S g R) := by
  have h₁ := ((raw0 σ).mulm hf hσ hR hR).close (y:=fun k => -(r k*r k)) hf hσ fun k => by ring
  refine (gexp2_ok hf hS hs hσ hgm (F:=unitR) unit_small.1 (unit_small.2.trans (by norm_num)) unit_lo.1 unit_lo.2 h₁).congr fun k => ?_
  rw [mul_comm]; congr 2; ring

theorem fac_site (K R e : ℝ) (m : ℕ) : (m.factorial:ℝ)*siteC K R e m =
    K*(R/4)^m*(e*R+1)+m*(K*(R/4)^(m-1)*((R-e)/4))-((m*(m-1):ℕ):ℝ)*(1/2^4)*(K*(R/4)^(m-2)) := by
  rw [siteC_eq]
  match m with
  | 0 => simp [wR,w1R,w2R]
  | 1 => simp [wR,w1R,w2R]
  | m+2 =>
    have h₁ : 1 ≤ m+2 := by omega
    have h₂ : 2 ≤ m+2 := by omega
    have h₃ : m+2-1 = m+1 := by omega
    have h₄ : m+2-2 = m := by omega
    simp only [wR,w1R,w2R,h₁,h₂,h₃,h₄,if_true]
    have a₁ : ((m+2).factorial:ℝ) = (m+2)*((m+1)*(m.factorial:ℝ)) := by rw [Nat.factorial_succ,Nat.factorial_succ]; push_cast; ring
    have a₂ : ((m+1).factorial:ℝ) = (m+1)*(m.factorial:ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
    have a₃ : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have a₄ : (m:ℝ)+1 ≠ 0 := by positivity
    have a₅ : (m:ℝ)+2 ≠ 0 := by positivity
    rw [a₁,a₂]
    push_cast
    field_simp
    (try ring)

theorem serT_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {K r e : ι → ℝ} {q0 q4 R4 : T} (h₀ : In h M σ (fun k => e k*r k+1) q0) (h₄ : In h M σ (fun k => (r k-e k)/4) q4)
    (hR : In h M σ (fun k => r k/4) R4) : ∀ (n m : ℕ) (v2 v1 v : T), (∃ x2, In h M σ x2 v2 ∧ ∀ k, ((m*(m-1):ℕ):ℝ)*x2 k = ((m*(m-1):ℕ):ℝ)*(K k*(r k/4)^(m-2))) →
      (∃ x1, In h M σ x1 v1 ∧ ∀ k, (m:ℝ)*x1 k = m*(K k*(r k/4)^(m-1))) → In h M σ (fun k => K k*(r k/4)^m) v →
      Fam n (serT h q0 q4 R4 n m v2 v1 v) (fun t q => In h M σ (fun k => ((m+t).factorial:ℝ)*siteC (K k) (r k) (e k) (m+t)) q) := by
  intro n
  induction n with
  | zero => intro m v2 v1 v _ _ _; exact Fam.nil
  | succ n ih =>
    intro m v2 v1 v h2 h1 hv
    obtain ⟨x2,a₂,b₂⟩ := h2
    obtain ⟨x1,a₁,b₁⟩ := h1
    refine Fam.cons ?_ ?_
    · have c₁ := mulT_ok hf hσ false m ((raw0 σ).mul1 hf hσ hv h₀) a₁ h₄
      have c₂ := linT_ok hσ true (c:=Nat.mul (Nat.mul m (Nat.pred m)) (Nat.shiftRight h.u 4)) (κ:=((m*(m-1):ℕ):ℝ)*(1/2^4)) (coef_ok (by
        rw [mul_assoc,half_coef hf (by rw [hf.s]; norm_num)]; exact (Nat.cast_mul _ _).symm)) c₁ a₂
      refine c₂.close hf hσ fun k => ?_
      rw [add_zero,fac_site]
      simp only [sg,cond_true,cond_false]
      linear_combination ((r k-e k)/4)*b₁ k-(1/2^4)*b₂ k
    · refine (ih (m+1) v1 v (mul h v R4) ⟨x1,a₁,fun k => ?_⟩ ⟨_,hv,fun k => by rw [Nat.add_sub_cancel]⟩ ((mul_ok hf hσ hv hR).congr fun k => by rw [pow_succ]; ring)).mono fun t q _ hq => ?_
      · rw [Nat.add_sub_cancel,show m+1-2 = m-1 by omega,Nat.cast_mul,mul_assoc,b₁ k,mul_assoc]
      · rwa [show m+(t+1) = m+1+t by omega]

theorem ser_head {q0 q4 R4 v2 v1 v : T} {n m : ℕ} (hg : good ((serT h q0 q4 R4 (n+1) m v2 v1 v).headD T.bad) = true) : q0 ≠ T.bad ∧ q4 ≠ T.bad ∧ v ≠ T.bad := by
  have hg' : good (close h 0 (linT h true (Nat.mul (Nat.mul m (Nat.pred m)) (Nat.shiftRight h.u 4)) 0 (mulT h false m (mulT h false 1 (raw 0) v q0) v1 q4) v2)) = true := hg
  have key : ∀ A : W, A = W.bad → good (close h 0 (linT h true (Nat.mul (Nat.mul m (Nat.pred m)) (Nat.shiftRight h.u 4)) 0 A v2)) = true → False := by
    intro A hA; subst hA; intro hh; exact absurd hh (by simp [linT,Wc,close,good,Tc])
  refine ⟨fun hb => ?_,fun hb => ?_,fun hb => ?_⟩ <;> subst hb <;> refine key _ ?_ hg'
  · rw [mulT_bad2]; rfl
  · rw [mulT_bad2]
  · rw [mulT_bad1]; rfl

theorem co_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) {x : ι → ℝ} {R : T} (hR : In h M σ x R) (hb : R ≠ T.bad) (k : ι) : |x k| *2^56 ≤ (co h R:ℝ) := by
  have h₁ := mag_ok hσ hR hb k
  have h₂ : (co h R:ℝ) = (magT R:ℝ)*2^(56-h.s) := by show ((magT R <<< (56-h.s):ℕ):ℝ) = _; rw [Nat.shiftLeft_eq]; push_cast; rfl
  have h₃ : (2:ℝ)^56 = 2^h.s*2^(56-h.s) := by rw [←pow_add,hf.s]
  rw [h₂,h₃,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

theorem tail2_eq (MT b R G x0 x1 : ℕ) : tail2 MT b R G x0 x1 = siteTail MT b ⟨0,0,0,0,0,R⟩ ⟨0,0,0,0,0,x0⟩ ⟨0,0,0,0,0,x1⟩ ⟨0,0,0,0,0,G⟩ := by
  have hm : ∀ r : ℕ, (⟨0,0,0,0,0,r⟩ : Q).mag = r := fun r => by simp [Q.mag,Q.hn]
  unfold tail2 tail3 siteTail
  simp only [hm,FR.expU_eq,FR.tailN_eq]
  rfl

theorem site2_ok (hf : h.Fits P.S.L) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) {K r e : ι → ℝ} {q0 q4 R E G : T} {bz : ℕ} (hR : In h M σ r R) (hG : In h M σ K G) (hK : ∀ k, 0 ≤ K k)
    (h₀ : In h M σ (fun k => e k*r k+1) q0) (h₄ : In h M σ (fun k => (r k-e k)/4) q4) (hb : q0 ≠ T.bad → R ≠ T.bad) :
    Fam (P.MT+1) (site2 h P bz R E G q0 q4).1 (fun m q => In h M σ (fun k => (m.factorial:ℝ)*siteC (K k) (r k) (e k) m) q) ∧
    (good ((site2 h P bz R E G q0 q4).1.headD T.bad) = true → ∀ k, ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ bz → |β| ≤ b →
      |K k*(((e k+β)*(r k-β)+1)*Real.exp (r k*β))-∑ m ∈ range (P.MT+1), siteC (K k) (r k) (e k) m*(4*β)^m| *2^56 ≤ ((site2 h P bz R E G q0 q4).2:ℝ)) := by
  constructor
  · have := serT_ok (K:=K) hf hσ h₀ h₄ (quart_ok hf hσ hR) (P.MT+1) 0 (T.mk h.O 0 0 0 0) (T.mk h.O 0 0 0 0) G ⟨_,zero_ok hf,fun k => by simp⟩ ⟨_,zero_ok hf,fun k => by simp⟩ (hG.congr fun k => by simp)
    exact this.mono fun t q _ hq => by rwa [Nat.zero_add] at hq
  · intro hg k b β hb₀ hb' hβ
    obtain ⟨g₀,g₄,gG⟩ := ser_head hg
    have bd : ∀ {x : ℝ} {c : ℕ}, |x| *2^56 ≤ (c:ℝ) → Mem P.S M 56 x ⟨0,0,0,0,0,c⟩ := fun hx => Mem.bound P.S M 56 (by rwa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56)])
    have m₀ := bd (co_ok hf hσ h₀ g₀ k)
    have mR := bd (co_ok hf hσ hR (hb g₀) k)
    have mG := bd (co_ok hf hσ hG gG k)
    have m₄ : Mem P.S M 56 (r k-e k) ⟨0,0,0,0,0,Nat.mul 4 (co h q4)⟩ := bd (by
      have := co_ok hf hσ h₄ g₄ k
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)] at this
      have e₁ : ((Nat.mul 4 (co h q4):ℕ):ℝ) = 4*(co h q4:ℝ) := Nat.cast_mul 4 _
      rw [e₁]; linarith)
    have := siteTail_ok hP.fits hP.mt (hK k) mR m₀ m₄ mG hb₀ hb' hβ
    show _ ≤ ((tail2 P.MT bz (co h R) (co h G) (co h q0) (Nat.mul 4 (co h q4)):ℕ):ℝ)
    rw [tail2_eq]
    exact this

section rows
variable {y J : ι → ℝ} {Y Uw hw : T}
theorem site1_ok (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hP : PanelOK P M D) (hN : PanTOK h M σ P D N) (hgm : g.gm < h.s)
    (hY : In h M σ y Y) (hU : In h M σ (fun _ => D.U g.win) Uw) (hh : In h M σ (fun k => D.mean (y k)-(y k-D.U g.win)) hw) {i : ℕ} (hi : i < D.C) :
    Fam (P.MT+1) (site1 h S P g Uw hw Y (cellN N i)).1 (fun m q => In h M σ (fun k => (m.factorial:ℝ)*siteC (siteK D (y k) i) (y k-D.U i) (D.mean (y k)-(y k-D.U i)) m) q) ∧
    (good ((site1 h S P g Uw hw Y (cellN N i)).1.headD T.bad) = true → ∀ k, ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
      |siteV D (y k) i β-∑ m ∈ range (P.MT+1), siteC (siteK D (y k) i) (y k-D.U i) (D.mean (y k)-(y k-D.U i)) m*(4*β)^m| *2^56 ≤ ((site1 h S P g Uw hw Y (cellN N i)).2:ℝ)) := by
  have hC := hN.cell i hi
  have hR := diffT_ok hf hσ hY hC.U
  have he := off_ok (H:=fun k => D.mean (y k)) hf hσ hU hh hC.U
  have hG := phi_ok hf hS hs hσ hgm hR
  rw [←hN.bz i hi]
  refine site2_ok (E:=off h Uw hw (cellN N i).U) (K:=fun k => siteK D (y k) i) (r:=fun k => y k-D.U i) (e:=fun k => D.mean (y k)-(y k-D.U i)) hf hσ hP hR hG
    (fun k => mul_nonneg (Real.exp_pos _).le unit_small.1) (((raw0 σ).mul1 hf hσ he hR).one hf |>.close hf hσ fun k => by ring)
    (((((raw0 σ).shr hf hσ false (m:=2) (by norm_num) hR)).shr hf hσ true (m:=2) (by norm_num) he).close hf hσ fun k => by simp only [sg,cond_true,cond_false]; ring) fun hq hR' => hq ?_
  show close h 0 (conT h false h.u 0 (mulT h false 1 (raw 0) _ (diffT h Y (cellN N i).U))) = _
  rw [hR',mulT_bad2]; rfl

structure EndOK (h : Sh) (M : Marks P.S.L) (σ y J : ι → ℝ) (D : Data) (x : ℕ × Bool) (E : EndT) : Prop where
  q : In h M σ (fun k => priceV D (y k) x.1 x.2) E.q
  sp : Fam P.U E.sp (fun c q => In h M σ (fun k => D.speed (y k) (J k) (cutAt P c) c (endAt x.1 x.2)) q)
  g : In h M σ (fun k => 2*(priceV D (y k) x.1 x.2*((D.mean (y k)-(y k-D.v x.1 x.2))*(y k-D.v x.1 x.2)/2+1))) E.g

theorem end1_ok (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (hN : PanTOK h M σ P D N) (hgm : g.gm < h.s)
    (hY : In h M σ y Y) (hU : In h M σ (fun _ => D.U g.win) Uw) (hh : In h M σ (fun k => D.mean (y k)-(y k-D.U g.win)) hw) {d : List (ℕ × T)} {j : List ((ℕ × Bool) × T)}
    {c : ℕ} (hc : c < P.U) (e : Bool) (hsp : Fam P.U (speeds h P d j (endAt (cutAt P c) e)) (fun c' q => In h M σ (fun k => D.speed (y k) (J k) (cutAt P c') c' (endAt (cutAt P c) e)) q)) :
    EndOK h M σ y J D (cutAt P c,e) (end1 h S P N g Uw hw Y d j (cutAt P c,e)) := by
  have hv := hN.v c hc e
  have hr := diffT_ok hf hσ hY hv
  have ho := off_ok (H:=fun k => D.mean (y k)) hf hσ hU hh hv
  have hq := mul_ok hf hσ (phi_ok hf hS hs hσ hgm hr) ho
  refine ⟨hq,hsp,?_⟩
  exact (((raw0 σ).mul1 hf hσ hq (mul_ok hf hσ ho hr)).nat hf hσ false 2 hq).close hf hσ fun k => by
    simp only [sg,cond_false,priceV]; push_cast; ring
end rows

theorem allG_mem : ∀ {l : List T}, allG l = true → ∀ x ∈ l, good x = true := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a l ih =>
    intro hl x hx
    have hl' : (good a && allG l) = true := hl
    rw [Bool.and_eq_true] at hl'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl'.1
    · exact ih hl'.2 x hx
theorem sumM_ge {α : Type} (q : α → T) (f : α → ℝ) : ∀ l : List α, (∀ x ∈ l, |f x| *2^56 ≤ (co h (q x):ℝ)) → (l.map fun x => |f x|).sum*2^56 ≤ (sumM h (l.map q):ℝ) := by
  intro l
  induction l with
  | nil => intro _; simp [sumM]
  | cons a l ih =>
    intro hl
    have h₁ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h₂ := hl a List.mem_cons_self
    have h₃ : (sumM h ((a::l).map q):ℝ) = co h (q a)+sumM h (l.map q) := by
      show ((Nat.add (co h (q a)) (sumM h (l.map q)):ℕ):ℝ) = _
      exact Nat.cast_add _ _
    rw [h₃,List.map_cons,List.sum_cons,add_mul]
    linarith

theorem speed_bound (hP : PanelOK P M D) (hn : g.near.Nodup) (hn' : ∀ i ∈ g.near, i < D.C) (hsr : g.src.Nodup) (f₀ : ℕ → ℝ) (jr : ℕ → Bool → ℝ) {Fd Fj : ℕ}
    (e₁ : (g.near.map fun i => |f₀ i|).sum*2^56 ≤ Fd) (e₂ : ∀ c < P.U, (g.src.map fun x => |if x.1 = c then jr c x.2 else 0|).sum*2^56 ≤ Fj)
    (od : ∀ i < D.C, i ∉ g.near → |f₀ i| *3*2^56 ≤ 1) (oj : ∀ c < P.U, ∀ e, (c,e) ∉ g.src → |jr c e| *2^56 ≤ 1) {i c : ℕ} (hi : i < D.C) (hc : c < P.U) :
    |jr c false+jr c true+∑ j ∈ range D.C, f₀ j*(D.q j c-D.q i c)| ≤ (((Fd*4+Fj)/ONE+2:ℕ):ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have e₂ : (|jr c false| + |jr c true|)*2^56 ≤ Fj + 2 := by
    have h₁ := e₂ c hc
    have h₂ : (g.src.map fun x => |if x.1 = c then jr c x.2 else 0|).sum =
        (if (c,false) ∈ g.src then |jr c false| else 0) + (if (c,true) ∈ g.src then |jr c true| else 0) := by
      rw [←pair_sum g.src hsr c (fun e => |jr c e|)]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      split_ifs <;> simp
    rw [h₂] at h₁
    have h₃ : ∀ e, |jr c e| *2^56 ≤ (if (c,e) ∈ g.src then |jr c e| else 0)*2^56+1 := by
      intro e
      by_cases he : (c,e) ∈ g.src
      · rw [if_pos he]; linarith
      · rw [if_neg he]; linarith [oj c hc e he]
    have a₁ := h₃ false
    have a₂ := h₃ true
    rw [add_mul] at h₁ ⊢
    linarith
  have e₃ : (∑ j ∈ range D.C, |f₀ j|)*3*2^56 ≤ 3*(Fd:ℝ)+14 := by
    rw [keep_sum hn hn' (fun j => |f₀ j|)]
    have h₁ := omitted (C:=D.C) (l:=g.near) (f:=fun j => |f₀ j|) (c:=1/(3*2^56)) (by positivity)
      (fun j hj hnj => by
        rw [le_div_iff₀ (by positivity),abs_abs,←mul_assoc]
        exact od j hj hnj)
    have h₂ := (le_abs_self _).trans h₁
    have h₃ : (D.C:ℝ) ≤ 14 := by exact_mod_cast hP.small
    have h₄ : (∑ j ∈ range D.C, if j ∈ g.near then 0 else |f₀ j|)*3*2^56 ≤ D.C := by
      have := mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ 3*2^56)
      calc
        _ = (∑ j ∈ range D.C, if j ∈ g.near then 0 else |f₀ j|)*(3*2^56) := by ring
        _ ≤ _ := this
        _ = _ := by field_simp
    rw [add_mul,add_mul]
    linarith
  have e₄ : |jr c false+jr c true+∑ j ∈ range D.C, f₀ j*(D.q j c-D.q i c)| ≤ |jr c false| + |jr c true| + (∑ j ∈ range D.C, |f₀ j|)*3 := by
    refine (abs_add_three _ _ _).trans (add_le_add le_rfl ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hP.size i hi j (mem_range.mp hj) c hc) (abs_nonneg _)
  have e₅ := floor_two (Fd*4+Fj)
  refine le_of_mul_le_mul_right ?_ hp
  have := mul_le_mul_of_nonneg_right e₄ hp.le
  rw [add_mul] at this
  have h₀ : (0:ℝ) ≤ Fd := Nat.cast_nonneg _
  push_cast at e₅ ⊢
  linarith

/-- Everything the sums need to know about one evaluated block. -/
structure BlockOK (h : Sh) (P : Panel) (M : Marks P.S.L) (D : Data) (σ y J : ι → ℝ) (n : ℕ) (sl : List ℕ) (ol : List (ℕ × Bool)) (o : Out) : Prop where
  n : o.n = n
  site : Fam sl.length o.site (fun a l => ∀ i, sl[a]? = some i →
    Fam (P.MT+1) l (fun m q => In h M σ (fun k => (m.factorial:ℝ)*siteC (siteK D (y k) i) (y k-D.U i) (D.mean (y k)-(y k-D.U i)) m) q))
  sp : Fam sl.length o.sp (fun a l => ∀ i, sl[a]? = some i → Fam P.U l (fun c q => In h M σ (fun k => D.speed (y k) (J k) (cutAt P c) c i) q))
  rem : Fam sl.length o.rem (fun a r => ∀ i, sl[a]? = some i → ∀ k, ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
      |siteV D (y k) i β-∑ m ∈ range (P.MT+1), siteC (siteK D (y k) i) (y k-D.U i) (D.mean (y k)-(y k-D.U i)) m*(4*β)^m| *2^56 ≤ ((r:ℕ):ℝ))
  ends : Fam ol.length o.ends (fun a E => ∀ x, ol[a]? = some x → EndOK h M σ y J D x E)
  Jac : In h M σ J o.J
  far : ∀ k, (∀ i < D.C, i ∉ sl → ∀ β : ℝ, |β| *2^56 ≤ (cellAt P i).bz → ∀ c < P.U,
      |Real.exp (-(β^2/2))*siteV D (y k) i β*D.speed (y k) (J k) (cutAt P c) c i| * 2^56 ≤ 1) ∧
    (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ ol → ∀ c' < P.U,
      |priceV D (y k) (cutAt P c) e*D.speed (y k) (J k) (cutAt P c') c' (endAt (cutAt P c) e)| * 2^56 ≤ 1) ∧
    (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ ol → |gradV D (y k) (J k) (cutAt P c) e| * 2^56 ≤ 64)

theorem near1_i (Y : T) (i : ℕ) : (near1 h N g Y i).i = i := by
  unfold near1; beta_reduce; cases moments h g (cellN N i) (diffT h Y (cellN N i).U); rfl

theorem out0_ok {y J : ι → ℝ} {Y Jq : T} {site : List ℕ} {obs : List (ℕ × Bool)} (hf : h.Fits P.S.L) (hS : S.Fits P.S.L) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1)
    (hP : PanelOK P M D) (hN : PanTOK h M σ P D N) (hgm : g.gm < h.s) (hLM : 1 ≤ g.LM) (hG : SegOK P D ⟨g.j0,g.n,g.win,g.near,site,g.src,obs⟩)
    (hY : In h M σ y Y) (hJ : In h M σ J Jq) (ok : (out0 h S P N g site obs Y Jq).ok = true) : BlockOK h P M D σ y J g.n site obs (out0 h S P N g site obs Y Jq) := by
  have hs' : h.s = 48 := hf.s
  have hU := (hN.cell g.win hG.win).U
  have hl : ∀ x ∈ mapL (near1 h N g Y) g.near, ∃ i, NearOK h M σ D y i x := by
    intro x hx
    rw [mapL_eq] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,near1_ok hf hσ hN hLM hY (hG.nearC i hi)⟩
  obtain ⟨t,ht⟩ := tilt_ex (g:=g) hf hσ _ hl
  set T2 := tiltT h g (mapL (near1 h N g Y) g.near) with hT2
  set Uw := (cellN N g.win).U with hUw
  set q : ℕ → NearT × T := fun i => (near1 h N g Y i,gauss h S g T2 (near1 h N g Y i).C.tau (near1 h N g Y i).R) with hq
  have hgs : gs h S g T2 (mapL (near1 h N g Y) g.near) = g.near.map q := by
    unfold gs; rw [mapL_eq,mapL_eq,List.map_map]; rfl
  have mq : ∀ i ∈ g.near, NearOK h M σ D y i (q i).1 ∧ In h M σ (fun k => D.G (y k) (t k) i) (q i).2 := fun i hi =>
    ⟨near1_ok hf hσ hN hLM hY (hG.nearC i hi),gauss_G hf hS hs hσ hgm ht (near1_ok hf hσ hN hLM hY (hG.nearC i hi))⟩
  set den := close h 0 (denW h (g.near.map q) (raw h.u)) with hden
  set num := close h 0 (numW h g Uw (g.near.map q) (raw h.u)) with hnum
  set iv := inv h (lit h g.fd) den with hiv
  set hw := mul h num iv with hhw
  set V := mul h Jq iv with hV'
  set dq : ℕ → T := fun i => cutT h (colE h V (q i).1.R (q i).1.p0 (q i).1.p1 (q i).1.p2 (q i).2 (off h Uw hw (q i).1.C.U)) with hdq
  set jq : ℕ × Bool → T := fun x => jump1 h S g Y T2 Uw hw V (knotN N (getL 0 P.cuts x.1) x.2) with hjq
  have hcols : cols h Uw hw V (g.near.map q) = g.near.map fun i => (i,dq i) := by
    unfold cols; rw [mapL_eq,List.map_map]
    refine List.map_congr_left fun i _ => ?_
    show ((near1 h N g Y i).i,_) = _
    rw [near1_i]
  have hjumps : jumps h S P N g Y T2 Uw hw V = g.src.map fun x => (x,jq x) := by unfold jumps; rw [mapL_eq]
  have hO : out0 h S P N g site obs Y Jq = out4 h S P N g site obs Y Jq T2 Uw hw V (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x,jq x)) := by
    rw [←hcols,←hjumps]
    show out2 h S P N g site obs Y Jq T2 Uw (gs h S g T2 (mapL (near1 h N g Y) g.near)) = _
    rw [hgs]; rfl
  rw [hO] at ok ⊢
  unfold out4 at ok ⊢
  beta_reduce at ok ⊢
  have ok₁ : (allG (mapL (fun x : List T × ℕ => x.1.headD T.bad) (mapL (fun i => site1 h S P g Uw hw Y (cellN N i)) site)) &&
    farT h N g site obs Y Jq T2 hw V (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x,jq x))) = true := ok
  rw [mapL_eq,mapL_eq,List.map_map] at ok₁
  clear ok
  rw [mapL_eq,mapL_eq,mapL_eq,mapL_eq,mapL_eq,List.map_map,List.map_map]
  rw [Bool.and_eq_true] at ok₁
  obtain ⟨gs₁,ft⟩ := ok₁
  unfold farT at ft
  simp only [mapL_eq,List.map_map] at ft
  have ft' : ((good Y = true ∧ good Jq = true) ∧ (good T2 = true ∧ good hw = true)) ∧ ((good V = true ∧ (allG (g.near.map dq) = true ∧ allG (g.src.map jq) = true)) ∧
      farOK P ⟨g.j0,g.n,g.win,g.near,site,g.src,obs⟩ (coarse h 0 Y) (coarse h 0 Jq) (coarse h 1 T2) (coarse h 0 hw) (coarse h 0 V)
        ((sumM h (g.near.map dq)*4+sumM h (g.src.map jq))/ONE+2) = true) := by
    have := ft
    simp only [Bool.and_eq_true] at this
    rw [hN.far] at this
    exact ⟨this.1,this.2.1,farF_ok this.2.2⟩
  obtain ⟨⟨⟨gY,gJ⟩,gT,gw⟩,⟨gV,gd,gj⟩,fo⟩ := ft'
  set s : ℕ := (sumM h (g.near.map dq)*4+sumM h (g.src.map jq))/ONE+2 with hsdef
  have F := farOK_ok hP fo
  have mem0 : ∀ {x : ι → ℝ} {R : T}, In h M σ x R → good R = true → ∀ k, Mem P.S M 56 (x k) (coarse h 0 R) := fun hR hg k => by
    have := coarse_ok hf hσ M (e:=0) (by rw [hs']; norm_num) hR hg k
    simpa using this
  have cY := mem0 hY gY
  have cJ := mem0 hJ gJ
  have cT : ∀ k, Mem P.S M 56 (t k) (coarse h 1 T2) := fun k => by
    have := coarse_ok hf hσ M (e:=1) (by rw [hs']; norm_num) ht gT k
    have e : 2*t k/2^1 = t k := by ring
    rwa [e] at this
  -- denominator
  have big : ∀ a : ℕ, 200 ≤ 50000*((a+1)*4) := fun a => by omega
  have bigr : (200:ℝ) ≤ ((50000*(((coarse h 0 V).mag/ONE+1)*4):ℕ):ℝ) := by exact_mod_cast big _
  have dOK := den_ok2 hf hσ hP hG.near hG.nearC q mq fun k i hi hni => by
    rw [D.den_term (y k) (t k) i]
    exact omit_cell hP (cY k) (cT k) hi (lt_of_lt_of_le (by norm_num) (big _)) (F.source.cell i hi hni) (F:=1) (fun k => by simp) zero_le_one (by linarith)
  have nOK := num_ok2 hf hσ hP hG.near hG.nearC q hU mq fun k i hi hni => by
    rw [D.num_term (y k) (t k) g.win i]
    refine omit_cell hP (cY k) (cT k) hi (lt_of_lt_of_le (by norm_num) (big _)) (F.source.cell i hi hni) (F:=92) (fun k => ?_) (by norm_num) ?_
    · have h₁ := hP.centre g.win hG.win
      have h₂ := hP.node i hi k
      calc
        _ ≤ |D.U g.win| + |D.u i k| := abs_sub _ _
        _ ≤ 92 := by linarith
    · linarith
  obtain ⟨iOK,iNE⟩ := inv_ok hf hσ (lit_ok hf g.fd) dOK
  have ne := iNE (mul_good gV).2
  have hOK : In h M σ (fun k => D.mean (y k)-(y k-D.U g.win)) hw := (mul_ok hf hσ nOK iOK).congr fun k => by
    rw [D.mean_eq (y k) (t k) g.win (ne k)]; ring
  have vOK : In h M σ (fun k => J k/D.den (y k) (t k)) V := (mul_ok hf hσ hJ iOK).congr fun k => by ring
  have rf := fun k => row_far (y:=y k) (J:=J k) (T:=t k) hP hG (cY k) (cJ k) (cT k) (mem0 hOK gw k) (mem0 vOK gV k) F
  -- columns and ends
  have md : ∀ i ∈ g.near, In h M σ (fun k => colV D (y k) (J k) (t k) i) (dq i) := fun i hi =>
    cutT_ok hf hσ (colE_ok (H:=fun k => D.mean (y k)) hf hσ (mq i hi).1 (mq i hi).2 (off_ok hf hσ hU hOK (mq i hi).1.C.U) vOK)
  have mj : ∀ x ∈ g.src, x.1 < P.U → In h M σ (fun k => 5*(sg x.2*jumpV P D (y k) (J k) (t k) x.1 x.2)) (jq x) := fun x _ hx => by
    have := jump1_ok (H:=fun k => D.mean (y k)) hf hS hs hσ hgm hN ht hY hU hOK vOK hx x.2
    have e : jq x = jump1 h S g Y T2 Uw hw V (knotN N (cutAt P x.1) x.2) := by simp only [hjq]; rw [getL_eq]; rfl
    rw [e]
    refine this.congr fun k => ?_
    unfold jumpV
    cases x.2 <;> simp [sg]
  have speedOK : ∀ i < D.C, Fam P.U (speeds h P (g.near.map fun i => (i,dq i)) (g.src.map fun x => (x,jq x)) i)
      (fun c q => In h M σ (fun k => D.speed (y k) (J k) (cutAt P c) c i) q) := fun i hi =>
    (speeds_ok2 hf hσ hP hG.near hG.nearC hG.src hi (fun i k => colV D (y k) (J k) (t k) i) (fun c e k => jumpV P D (y k) (J k) (t k) c e) dq jq md mj
      (fun k => (rf k).2.1) (fun k => (rf k).2.2)).mono fun c q _ hq => hq.congr fun k => speed_val P D (y k) (J k) (t k) i c
  have speedB : ∀ k, ∀ i < D.C, ∀ c < P.U, |D.speed (y k) (J k) (cutAt P c) c i| ≤ (s:ℝ) := by
    intro k i hi c hc
    rw [←speed_val P D (y k) (J k) (t k) i c]
    refine speed_bound hP hG.near hG.nearC hG.src _ _ (sumM_ge dq _ _ fun i hi => co_ok hf hσ (md i hi) (good_ne (allG_mem gd _ (List.mem_map_of_mem hi))) k)
      (fun c hc => sumM_ge jq _ _ fun x hx => ?_) (rf k).2.1 (rf k).2.2 hi hc
    by_cases hxc : x.1 = c
    · have h₁ := co_ok hf hσ (mj x hx (hxc ▸ hc)) (good_ne (allG_mem gj _ (List.mem_map_of_mem hx))) k
      rw [abs_mul,abs_mul,sg_abs,hxc,abs_of_pos (by norm_num : (0:ℝ) < 5)] at h₁
      rw [if_pos hxc]
      have : 0 ≤ |jumpV P D (y k) (J k) (t k) c x.2| *2^56 := by positivity
      linarith
    · rw [if_neg hxc]; simp
  have some_eq : ∀ {α : Type} {l : List α} {a : ℕ} {i i' : α}, l[a]? = some i → l[a]? = some i' → i = i' := fun h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)
  constructor
  · rfl
  · refine (Fam.self site).map _ fun a i _ hi i' hi' => ?_
    obtain rfl := some_eq hi hi'
    exact (site1_ok hf hS hs hσ hP hN hgm hY hU hOK (hG.siteC i (List.mem_of_getElem? hi))).1
  · refine (Fam.self site).map _ fun a i _ hi i' hi' => ?_
    obtain rfl := some_eq hi hi'
    exact speedOK i (hG.siteC i (List.mem_of_getElem? hi))
  · refine (Fam.self site).map _ fun a i _ hi i' hi' => ?_
    obtain rfl := some_eq hi hi'
    exact (site1_ok hf hS hs hσ hP hN hgm hY hU hOK (hG.siteC i (List.mem_of_getElem? hi))).2 (allG_mem gs₁ _ (List.mem_map_of_mem (List.mem_of_getElem? hi)))
  · refine (Fam.self obs).map _ fun a x _ hx x' hx' => ?_
    obtain rfl := some_eq hx hx'
    obtain ⟨c,hc,hcx⟩ := hG.obs x (List.mem_of_getElem? hx)
    obtain ⟨f',e⟩ := x
    obtain rfl : cutAt P c = f' := hcx
    have h₃ := hP.cut c hc
    exact end1_ok hf hS hs hσ hN hgm hY hU hOK hc e (speedOK _ (by unfold endAt; cases e <;> simp <;> omega))
  · exact cutT_ok hf hσ hJ
  · intro k
    exact row_concl hP (cY k) (rf k).1 F (by rw [hsdef]; exact Nat.le_add_left _ _) (speedB k)

theorem blockT_ok {f : Fm} {site : List ℕ} {obs : List (ℕ × Bool)} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hS : S.Fits P.S.L) (hs : Scal h S) (hF : FmFits h f P.S) (hσ : ∀ i, |σ i| ≤ 1)
    (hP : PanelOK P M D) (hgm : g.gm < h.s) (hLM : 1 ≤ g.LM) (hG : SegOK P D ⟨g.j0,g.n,g.win,g.near,site,g.src,obs⟩) (hH : 0 < P.H) (hn : g.n ≤ 8*P.H) {j : ι → ℤ}
    (hj : ∀ i, 2*(j i:ℝ) = (2*g.j0+g.n-1)+g.n*σ i) {e₀ : ℝ} {δ : ℕ → ℝ} (h₀ : Mem P.S M 56 e₀ P.base) (hδ : HasS P.S M δ P.steps)
    (ok : (blockT h S P (panT h f P) g site obs).ok = true) :
    BlockOK h P M D σ (fun i => shiftY P e₀ δ (j i)) (fun i => shiftJ P δ (j i)) g.n site obs (blockT h S P (panT h f P) g site obs) := by
  have h₁ := shiftT_ok (g:=g) hf hnb hS hs hP.fits hF hσ hH hn hgm hj h₀ hδ
  have e : blockT h S P (panT h f P) g site obs = out0 h S P (panT h f P) g site obs (close h 0 (shiftT h S P (panT h f P) g).1) (close h 0 (shiftT h S P (panT h f P) g).2) := by
    unfold blockT; cases shiftT h S P (panT h f P) g; rfl
  rw [e] at ok ⊢
  exact out0_ok hf hS hs hσ hP (panT_ok hf hnb hF hP) hgm hLM hG (h₁.1.close hf hσ fun _ => rfl) (h₁.2.close hf hσ fun _ => rfl) ok
end W22
end

/- Source module: V22Sum -/
@[expose] public section

/-! Sums over the rows of a block. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {L₀ : ℕ} {h : Sh} {M : Marks L₀}

/-- The row variable. -/
noncomputable def sig (n : ℕ) (i : Fin n) : ℝ := (2*(i:ℕ)+1-n)/n
theorem sig_le {n : ℕ} (i : Fin n) : |sig n i| ≤ 1 := by
  have hi := i.2
  have h₁ : ((i:ℕ):ℝ)+1 ≤ n := by exact_mod_cast hi
  have hn : (0:ℝ) < n := by have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _; linarith
  have h₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  unfold sig
  rw [abs_div,abs_of_pos hn,div_le_one hn,abs_le]
  constructor <;> linarith

/-- The weight of a lane in a sum: only the last lane of a block counts. -/
noncomputable def phi1 (h : Sh) (M : Marks L₀) (l : ℕ) : ℝ := if l%h.E = h.E-1 then gam h M (l/h.E) else 0
structure SumX (h : Sh) (M : Marks L₀) (y : ℝ) (e : ℤ) (m r : ℕ) : Prop where
  ex : ∃ t : ℕ → ℤ, (∀ l, t l ≠ 0 → l%h.E = h.E-1 → l < h.L ∧ Rb h M l) ∧ e = enc h.K (h.L+h.E) t ∧ norm1 (h.L+h.E) t ≤ m ∧
    |y*2^(2*h.s+h.F)-pair (h.L+h.E) (phi1 h M) t| ≤ r
def SumW (h : Sh) (M : Marks L₀) (y : ℝ) (A : W) : Prop := W.rec (motive := fun _ => Prop) True (fun p n u v g f m r => SumX h M y (vz h p n u v g f) m r) A
theorem sum0 : SumW h M 0 (raw 0) :=
  ⟨fun _ => 0,fun l hl => absurd rfl hl,by simp [enc,vz],by rw [norm1_zero]; simp,by rw [pair_zero]; simp⟩
theorem SumW.congr {x y : ℝ} {A : W} (hA : SumW h M x A) (hxy : x = y) : SumW h M y A := hxy ▸ hA

/-! ### Power sums -/
theorem powS_eq (n e : ℕ) : powS n e = ∑ k ∈ range n, ((2*k+1-n)+(n-(2*k+1)))^e := by
  unfold powS
  suffices H : ∀ m, (Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.add ih (Nat.pow (Nat.add (Nat.sub (Nat.succ (Nat.mul 2 k)) n) (Nat.sub n (Nat.succ (Nat.mul 2 k)))) e)) m : ℕ) =
      ∑ k ∈ range m, ((2*k+1-n)+(n-(2*k+1)))^e from H n
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ,←ih]; rfl
theorem abs_nat (a b : ℕ) : (((a-b)+(b-a):ℕ):ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h₁ | h₁
  · have h₂ : (a:ℝ)-b ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h₁)
    rw [Nat.sub_eq_zero_of_le h₁,zero_add,Nat.cast_sub h₁,abs_of_nonpos h₂]; ring
  · have h₂ : 0 ≤ (a:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast h₁)
    rw [Nat.sub_eq_zero_of_le h₁,add_zero,Nat.cast_sub h₁,abs_of_nonneg h₂]
theorem sig_even {n e : ℕ} (he : e%2 = 0) : ∑ i : Fin n, sig n i^e = (powS n e:ℝ)/(n:ℝ)^e := by
  have h₀ : ∑ i : Fin n, sig n i^e = ∑ i ∈ range n, ((2*(i:ℝ)+1-n)/n)^e := Fin.sum_univ_eq_sum_range (fun i => ((2*(i:ℝ)+1-n)/n)^e) n
  rw [powS_eq,h₀]
  push_cast [Nat.cast_sum,Nat.cast_pow]
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  have h₁ := abs_nat (2*k+1) n
  push_cast at h₁
  rw [h₁,(Nat.even_iff.mpr he).pow_abs,div_pow]
theorem sig_odd {n e : ℕ} (he : e%2 ≠ 0) : ∑ i : Fin n, sig n i^e = 0 := by
  have ho : Odd e := Nat.odd_iff.mpr (by omega)
  have h₁ : ∑ i : Fin n, sig n i^e = ∑ i : Fin n, -(sig n i^e) := by
    rw [←Equiv.sum_comp Fin.revPerm (fun i => sig n i^e)]
    refine sum_congr rfl fun i _ => ?_
    rw [←ho.neg_pow]
    congr 1
    unfold sig
    have hi := i.2
    have h₂ : ((Fin.revPerm i : Fin n):ℕ) = n-(i+1) := by simp [Fin.val_rev]
    rw [h₂,Nat.cast_sub (by omega)]
    push_cast; ring
  rw [sum_neg_distrib] at h₁
  linarith

/-- The stored coefficients. -/
def cof (h : Sh) (n d e : ℕ) : ℕ := if e%2 = 0 then (powS n e <<< h.F)/(n^e*d) else 0
theorem cof_near {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (e : ℕ) : |(∑ i : Fin n, sig n i^e)*(2^h.F/d)-(cof h n d e:ℝ)| ≤ 1 := by
  unfold cof
  split_ifs with he
  · rw [sig_even he]
    have h₁ := div_near (powS n e <<< h.F) (n^e*d) (by positivity)
    have e₁ : (powS n e:ℝ)/(n:ℝ)^e*(2^h.F/d) = ((powS n e <<< h.F:ℕ):ℝ)/((n^e*d:ℕ):ℝ) := by
      rw [Nat.shiftLeft_eq]; push_cast; rw [div_mul_div_comm]
    rw [e₁]; exact h₁
  · rw [sig_odd he]; simp
theorem powC_eq (h : Sh) (n d : ℕ) : ∀ m, powC h n d m = (∑ e ∈ range m, cof h n d e*2^(h.K*(h.E-1-e)),∑ e ∈ range m, cof h n d e) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ]
    have e : powC h n d (m+1) = cd (evenB m) ((fun c => (Nat.add (powC h n d m).1 (Nat.shiftLeft c (Nat.mul h.K (Nat.sub (Nat.pred h.E) m))),Nat.add (powC h n d m).2 c))
      (Nat.div (Nat.shiftLeft (powS n m) h.F) (Nat.mul (Nat.pow n m) d))) (powC h n d m) := rfl
    rw [e,ih]
    unfold cof evenB
    by_cases he : m%2 = 0
    · have : Nat.beq (Nat.mod m 2) 0 = true := by rw [show Nat.mod m 2 = 0 from he]; rfl
      rw [cd_true this,if_pos he,←Nat.shiftLeft_eq]
      rfl
    · have : Nat.beq (Nat.mod m 2) 0 = false := by
        cases hb : Nat.beq (Nat.mod m 2) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) he
      rw [cd_false this,if_neg he,Nat.zero_mul,add_zero,add_zero]

/-! ### Convolution with the coefficients -/
def conv (E : ℕ) (C : ℕ → ℕ) (t : ℕ → ℤ) (l : ℕ) : ℤ := ∑ e ∈ range E, (C e:ℤ)*(if E-1-e ≤ l then t (l-(E-1-e)) else 0)
theorem shift_sum {R : Type} [AddCommMonoid R] {E L j : ℕ} (hj : j ≤ E) (F : ℕ → ℤ → R) (hF : ∀ l, F l 0 = 0) {t : ℕ → ℤ} (ht : ∀ l, L ≤ l → t l = 0) :
    ∑ l ∈ range (L+E), F l (if j ≤ l then t (l-j) else 0) = ∑ l ∈ range L, F (l+j) (t l) := by
  have e : L+E = j+(L+(E-j)) := by omega
  rw [e,sum_range_add,sum_eq_zero (fun l hl => by rw [if_neg (by have := mem_range.mp hl; omega),hF]),zero_add,sum_range_add]
  have h₂ : ∑ x ∈ range (E-j), F (j+(L+x)) (if j ≤ j+(L+x) then t (j+(L+x)-j) else 0) = 0 := sum_eq_zero fun x _ => by
    rw [if_pos (by omega),ht _ (by omega),hF]
  rw [h₂,add_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [if_pos (by omega),show j+l-j = l by omega,add_comm]
theorem conv_sum {R : Type} [CommRing R] {E L : ℕ} (C : ℕ → ℕ) (w : ℕ → R) {t : ℕ → ℤ} (ht : ∀ l, L ≤ l → t l = 0) :
    ∑ l ∈ range (L+E), ((conv E C t l:ℤ):R)*w l = ∑ l ∈ range L, (t l:R)*∑ e ∈ range E, (C e:R)*w (l+(E-1-e)) := by
  unfold conv
  simp only [Int.cast_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s:=range L)]
  refine sum_congr rfl fun e he => ?_
  rw [←shift_sum (E:=E) (L:=L) (j:=E-1-e) (by omega) (fun l (z:ℤ) => (z:R)*((C e:R)*w l)) (fun l => by simp) ht]
  refine sum_congr rfl fun l _ => ?_
  push_cast; ring
theorem conv_norm {E L : ℕ} (C : ℕ → ℕ) {t : ℕ → ℤ} (ht : ∀ l, L ≤ l → t l = 0) : norm1 (L+E) (conv E C t) ≤ norm1 L t*((∑ e ∈ range E, C e:ℕ):ℤ) := by
  unfold norm1 conv
  calc
    _ ≤ ∑ l ∈ range (L+E), ∑ e ∈ range E, (C e:ℤ)*|if E-1-e ≤ l then t (l-(E-1-e)) else 0| := sum_le_sum fun l _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => by rw [abs_mul,Nat.abs_cast])
    _ = ∑ e ∈ range E, (C e:ℤ)*∑ l ∈ range L, |t l| := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [←mul_sum]
      congr 1
      exact shift_sum (E:=E) (L:=L) (j:=E-1-e) (by omega) (fun _ (z:ℤ) => |z|) (fun _ => abs_zero) ht
    _ = _ := by rw [←sum_mul]; push_cast; ring

theorem phi_conv (hf : h.Fits L₀) (C : ℕ → ℕ) (l : ℕ) : ∑ e ∈ range h.E, (C e:ℝ)*phi1 h M (l+(h.E-1-e)) = (C (l%h.E):ℝ)*gam h M (l/h.E) := by
  have hE := hf.E_pos
  have hr := Nat.mod_lt l hE
  have key : ∀ e < h.E, (l+(h.E-1-e))%h.E = h.E-1 → e = l%h.E := by
    intro e he hh
    have h₁ := Nat.div_add_mod l h.E
    set q := l/h.E
    set r := l%h.E
    by_cases hc : r+(h.E-1-e) < h.E
    · rw [←h₁,add_assoc,(dm hc).2] at hh; omega
    · have e₂ : l+(h.E-1-e) = h.E*(q+1)+(r+(h.E-1-e)-h.E) := by rw [mul_add]; omega
      rw [e₂,(dm (by omega)).2] at hh; omega
  rw [sum_eq_single (l%h.E)]
  · have h₁ := Nat.div_add_mod l h.E
    have e₂ : l+(h.E-1-l%h.E) = h.E*(l/h.E)+(h.E-1) := by omega
    unfold phi1
    rw [e₂,(dm (by omega)).1,(dm (by omega)).2,if_pos rfl]
  · intro e he hne
    unfold phi1
    rw [if_neg fun hh => hne (key e (mem_range.mp he) hh),mul_zero]
  · intro hh; exact absurd (mem_range.mpr hr) hh

set_option maxHeartbeats 2000000 in
/-- **Sum of a product over a block.** -/
theorem accT_ok (hf : h.Fits L₀) {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {x y : Fin n → ℝ} {P R : T} {z : ℝ} {A : W} (hP : In h M (sig n) x P) (hR : In h M (sig n) y R)
    (hA : SumW h M z A) : SumW h M (z+(∑ i, x i*y i)/d) (accT h n d P R A) := by
  have hm := mulT_ok hf (sig_le (n:=n)) false 1 (raw0 (sig n)) hP hR
  cases A with
  | bad => trivial
  | mk p0 n0 x0 y0 g0 f0 m0 r0 =>
  cases P with
  | bad => trivial
  | mk X a w z' r' =>
  cases R with
  | bad => trivial
  | mk X' a' w' z₁ r₁ =>
  have hc := powC_eq h n d h.E
  unfold accT
  dsimp only
  generalize powC h n d h.E = pc at hc ⊢
  subst hc
  show SumW h M _ (mk1 h false (∑ e ∈ range h.E, cof h n d e*2^(h.K*(h.E-1-e))) X X' p0 n0 x0 y0 g0 f0 (m0+(a+w+z')*(a'+w'+z₁)*∑ e ∈ range h.E, cof h n d e)
    (r0+(((rr (a+w+z') (a'+w'+z₁) w z' r' w' z₁ r₁)*(n <<< h.F)/d+1)+(a+w+z')*(a'+w'+z₁))))
  replace hm : Raw h M (sig n) _ (mk1 h false 1 X X' 0 0 0 0 0 0 (0+1*((a+w+z')*(a'+w'+z₁))) (0+1*rr (a+w+z') (a'+w'+z₁) w z' r' w' z₁ r₁)) := hm
  obtain ⟨pp,nn,uu,vv,gg,ff,hw,hz⟩ := mk1_ex h false (∑ e ∈ range h.E, cof h n d e*2^(h.K*(h.E-1-e))) X X' p0 n0 x0 y0 g0 f0 (m0+(a+w+z')*(a'+w'+z₁)*∑ e ∈ range h.E, cof h n d e)
    (r0+(((rr (a+w+z') (a'+w'+z₁) w z' r' w' z₁ r₁)*(n <<< h.F)/d+1)+(a+w+z')*(a'+w'+z₁)))
  obtain ⟨p₁,n₁,u₁',v₁',g₁,f₁,hw₁,hz₁⟩ := mk1_ex h false 1 X X' 0 0 0 0 0 0 (0+1*((a+w+z')*(a'+w'+z₁))) (0+1*rr (a+w+z') (a'+w'+z₁) w z' r' w' z₁ r₁)
  rw [hw]
  rw [hw₁] at hm
  replace hm : RawX h M (sig n) _ (vz h p₁ n₁ u₁' v₁' g₁ f₁) (0+1*((a+w+z')*(a'+w'+z₁))) (0+1*rr (a+w+z') (a'+w'+z₁) w z' r' w' z₁ r₁) := hm
  have hzz : vz h pp nn uu vv gg ff = vz h p0 n0 x0 y0 g0 f0+((∑ e ∈ range h.E, cof h n d e*2^(h.K*(h.E-1-e)):ℕ):ℤ)*vz h p₁ n₁ u₁' v₁' g₁ f₁ := by
    rw [hz,hz₁]
    have : vz h 0 0 0 0 0 0 = 0 := by simp [vz]
    rw [this]
    simp only [sgZ,cond_false,Nat.cast_one,one_mul,zero_add]
  rw [Nat.zero_add,Nat.one_mul,Nat.zero_add,Nat.one_mul] at hm
  show SumX h M _ (vz h pp nn uu vv gg ff) (m0+(a+w+z')*(a'+w'+z₁)*∑ e ∈ range h.E, cof h n d e) (r0+(((rr (a+w+z') (a'+w'+z₁) w z' r' w' z₁ r₁)*(n <<< h.F)/d+1)+(a+w+z')*(a'+w'+z₁)))
  rw [hzz]
  generalize vz h p₁ n₁ u₁' v₁' g₁ f₁ = q at *
  generalize (a+w+z')*(a'+w'+z₁) = m at *
  generalize rr (a+w+z') (a'+w'+z₁) w z' r' w' z₁ r₁ = r at *
  obtain ⟨u,u₁,u₂,u₃,u₄⟩ := hA.ex
  obtain ⟨t',t₁',t₂',t₃',t₄'⟩ := hm.ex
  set t : ℕ → ℤ := fun l => if l < h.L then t' l else 0 with ht
  have tz : ∀ l, h.L ≤ l → t l = 0 := fun l hl => if_neg (by omega)
  have te : ∀ l ∈ range h.L, t l = t' l := fun l hl => if_pos (mem_range.mp hl)
  have t₁ : ∀ l, t l ≠ 0 → l < h.L ∧ Rb h M l := fun l hl => by
    simp only [ht] at hl
    split_ifs at hl with hh
    · exact ⟨hh,t₁' l hl⟩
    · exact absurd rfl hl
  have t₂ : q = enc h.K h.L t := t₂'.trans (sum_congr rfl fun l hl => by rw [te l hl])
  have t₃ : norm1 h.L t ≤ m := le_trans (le_of_eq (sum_congr rfl fun l hl => by rw [te l hl])) t₃'
  have t₄ : ∀ i, |x i*y i*2^(2*h.s)-pair h.L (lane h M (sig n i)) t| ≤ r := fun i => by
    have := t₄' i
    have e : pair h.L (lane h M (sig n i)) t = pair h.L (lane h M (sig n i)) t' := sum_congr rfl fun l hl => by rw [te l hl]
    rw [e]
    simpa [sg] using this
  set C := cof h n d with hC
  have hE := hf.E_pos
  refine ⟨fun l => u l+conv h.E C t l,?_,?_,?_,?_⟩
  · intro l hl hle
    by_cases hu : u l = 0
    · beta_reduce at hl
      rw [hu,zero_add] at hl
      obtain ⟨e,he,hne⟩ := exists_ne_zero_of_sum_ne_zero hl
      have he' := mem_range.mp he
      split_ifs at hne with hj
      · have ht' : t (l-(h.E-1-e)) ≠ 0 := right_ne_zero_of_mul hne
        obtain ⟨k₁,k₂⟩ := t₁ _ ht'
        -- same block
        have h₁ := Nat.div_add_mod l h.E
        rw [hle] at h₁
        have h₂ : l-(h.E-1-e) = h.E*(l/h.E)+e := by omega
        rw [h₂] at k₁ k₂
        have k₃ : l/h.E < 1+h.nb+h.nc := by
          have : h.E*(l/h.E) < h.E*(1+h.nb+h.nc) := by rw [←hf.L]; omega
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        have k₄ : h.E*(l/h.E)+h.E ≤ h.L := by
          rw [hf.L,←Nat.mul_succ]; exact Nat.mul_le_mul_left _ k₃
        refine ⟨by omega,fun a₁ a₂ => ?_⟩
        have b₁ : 1 ≤ l/h.E := (Nat.le_div_iff_mul_le hE).mpr (by omega)
        have b₂ : l/h.E < 1+h.nb := Nat.div_lt_of_lt_mul a₂
        have := k₂ (by nlinarith) (by
          have : h.E*(l/h.E)+h.E ≤ h.E*(1+h.nb) := by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ b₂
          omega)
        rwa [(dm he').1] at this
      · exact absurd (mul_zero _) hne
    · exact u₁ l hu hle
  · have h₁ : ((∑ e ∈ range h.E, C e*2^(h.K*(h.E-1-e)):ℕ):ℤ)*q = enc h.K (h.L+h.E) (conv h.E C t) := by
      push_cast
      rw [t₂]
      have := conv_sum (R:=ℤ) (E:=h.E) (L:=h.L) C (fun l => (2^h.K)^l) tz
      simp only [Int.cast_id] at this
      unfold enc
      rw [this,mul_comm,sum_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_assoc,mul_sum]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      rw [pow_add,pow_mul]; ring
    have h₂ : enc h.K (h.L+h.E) (fun l => u l+conv h.E C t l) = enc h.K (h.L+h.E) u+enc h.K (h.L+h.E) (conv h.E C t) := by
      unfold enc; rw [←sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    rw [h₂,←u₂,←h₁]
  · show _ ≤ ((m0+m*∑ e ∈ range h.E, C e:ℕ):ℤ)
    have h₁ := conv_norm (E:=h.E) (L:=h.L) C tz
    have h₂ : norm1 (h.L+h.E) (fun l => u l+conv h.E C t l) ≤ norm1 (h.L+h.E) u+norm1 (h.L+h.E) (conv h.E C t) := by
      unfold norm1; rw [←sum_add_distrib]; exact sum_le_sum fun l _ => abs_add_le _ _
    have h₃ := mul_le_mul_of_nonneg_right t₃ (Int.natCast_nonneg (∑ e ∈ range h.E, C e))
    have h₄ : ((m0+m*∑ e ∈ range h.E, C e:ℕ):ℤ) = (m0:ℤ)+m*((∑ e ∈ range h.E, C e:ℕ):ℤ) := by push_cast; ring
    rw [h₄]; linarith
  · show _ ≤ ((r0+(((r*(n <<< h.F))/d+1)+m):ℕ):ℝ)
    have e₁ : pair (h.L+h.E) (phi1 h M) (fun l => u l+conv h.E C t l) = pair (h.L+h.E) (phi1 h M) u+∑ l ∈ range h.L, (t l:ℝ)*((C (l%h.E):ℝ)*gam h M (l/h.E)) := by
      have := conv_sum (R:=ℝ) (E:=h.E) (L:=h.L) C (phi1 h M) tz
      simp only [phi_conv hf] at this
      rw [←this]
      unfold pair
      rw [←sum_add_distrib]
      exact sum_congr rfl fun l _ => by push_cast; ring
    rw [e₁]
    set c : ℝ := 2^h.F/d with hc
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hc0 : 0 ≤ c := by positivity
    have e₂ : ∑ i : Fin n, pair h.L (lane h M (sig n i)) t = ∑ l ∈ range h.L, (t l:ℝ)*((∑ i : Fin n, sig n i^(l%h.E))*gam h M (l/h.E)) := by
      unfold pair lane
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [←mul_sum,←sum_mul]
    have s₁ : |(∑ i, x i*y i)*2^(2*h.s)-∑ i : Fin n, pair h.L (lane h M (sig n i)) t| ≤ n*r := by
      rw [sum_mul,←sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => t₄ i).trans (by simp))
    have s₂ : |∑ l ∈ range h.L, (t l:ℝ)*((∑ i : Fin n, sig n i^(l%h.E))*gam h M (l/h.E))*c-∑ l ∈ range h.L, (t l:ℝ)*((C (l%h.E):ℝ)*gam h M (l/h.E))| ≤ m := by
      rw [←sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h₁ : ((norm1 h.L t:ℤ):ℝ) ≤ m := by exact_mod_cast t₃
      refine le_trans ?_ h₁
      unfold norm1
      push_cast
      refine sum_le_sum fun l _ => ?_
      have h₂ := cof_near (h:=h) hn hd (l%h.E)
      have h₃ := gam_le h M (l/h.E)
      have e₃ : (t l:ℝ)*((∑ i : Fin n, sig n i^(l%h.E))*gam h M (l/h.E))*c-(t l:ℝ)*((C (l%h.E):ℝ)*gam h M (l/h.E)) =
        (t l:ℝ)*(((∑ i : Fin n, sig n i^(l%h.E))*c-(C (l%h.E):ℝ))*gam h M (l/h.E)) := by ring
      rw [e₃,abs_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ h₂ (abs_nonneg _) h₃)
    have s₃ : (n:ℝ)*r*c ≤ (((r*(n <<< h.F))/d:ℕ):ℝ)+1 := by
      refine le_trans (le_of_eq ?_) (div_up (r*(n <<< h.F)) d hd)
      rw [Nat.shiftLeft_eq,hc]; push_cast; ring
    have e₄ : (z+(∑ i, x i*y i)/d)*2^(2*h.s+h.F)-(pair (h.L+h.E) (phi1 h M) u+∑ l ∈ range h.L, (t l:ℝ)*((C (l%h.E):ℝ)*gam h M (l/h.E))) =
        (z*2^(2*h.s+h.F)-pair (h.L+h.E) (phi1 h M) u)+((∑ i, x i*y i)*2^(2*h.s)-∑ i : Fin n, pair h.L (lane h M (sig n i)) t)*c+
        (∑ l ∈ range h.L, (t l:ℝ)*((∑ i : Fin n, sig n i^(l%h.E))*gam h M (l/h.E))*c-∑ l ∈ range h.L, (t l:ℝ)*((C (l%h.E):ℝ)*gam h M (l/h.E))) := by
      rw [e₂,sub_mul,sum_mul (range h.L),pow_add,hc]; ring
    rw [e₄]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul _ c,abs_of_nonneg hc0]
    have := mul_le_mul_of_nonneg_right s₁ hc0
    push_cast at s₃ ⊢
    linarith
end W22
end

/- Source module: V22Fit -/
@[expose] public section

/-! Comparison of an accumulated sum with a stored compact pack. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {h : Sh}

/-- A sum over lanes that only sees the last lane of each block. -/
theorem last_sum {R : Type} [AddCommMonoid R] {E : ℕ} (hE : 0 < E) (F : ℕ → R) (hF : ∀ l, l%E ≠ E-1 → F l = 0) (B : ℕ) :
    ∑ l ∈ range (E*B), F l = ∑ b ∈ range B, F (E*b+(E-1)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    refine sum_eq_single (E-1) (fun j hj hne => hF _ ?_) (fun hh => absurd (mem_range.mpr (by omega)) hh)
    rw [(dm (mem_range.mp hj)).2]; exact hne

/-! ### The comparison -/
theorem digP_eq (h : Sh) (f : Fm) (B : ℕ) (k : ℕ → ℕ → Bool) : ∀ (l : List ℕ), l.Nodup → ∀ q w W, ∃ β : ℕ → ℕ, (∀ m, β m ≤ 4095) ∧
    digP h f B l k q w W = k (w+(l.map fun m => (β m-2048)+(2048-β m)).sum) (W+(l.map fun m => β m*cM h f m).sum) := by
  intro l
  induction l with
  | nil => intro _ q w W; exact ⟨fun _ => 0,fun _ => Nat.zero_le _,rfl⟩
  | cons m l ih =>
    intro hl q w W
    obtain ⟨hm,hl'⟩ := List.nodup_cons.mp hl
    set b := (B >>> q) &&& 4095 with hb
    obtain ⟨β,hβ',hβ⟩ := ih hl' (q+12) (w+((b-2048)+(2048-b))) (W+b*cM h f m)
    refine ⟨Function.update β m b,fun m' => ?_,?_⟩
    · by_cases hh : m' = m
      · subst hh; rw [Function.update_self]; exact Nat.and_le_right
      · rw [Function.update_of_ne hh]; exact hβ' m'
    have e₀ : ∀ {α : Type} (G : ℕ → ℕ → α), (l.map fun m' => G m' (Function.update β m b m')) = l.map fun m' => G m' (β m') := fun G =>
      List.map_congr_left fun m' hm' => by rw [Function.update_of_ne (by intro hh; rw [hh] at hm'; exact hm hm')]
    have e₂ := e₀ fun _ b' => (b'-2048)+(2048-b')
    have e₃ := e₀ fun m' b' => b'*cM h f m'
    simp only [List.map_cons,List.sum_cons]
    rw [e₂,e₃,Function.update_self]
    refine Eq.trans ?_ (hβ.trans (congr (congrArg k (Nat.add_assoc _ _ _)) (Nat.add_assoc _ _ _)))
    rfl
theorem nM_eq (f : Fm) (l : List ℕ) : nM f l = (l.map fun m => 2^(f.K0*m)).sum := by
  induction l with
  | nil => rfl
  | cons m l ih => rw [List.map_cons,List.sum_cons,←ih]; rfl
theorem zM_eq (h : Sh) (l : List ℕ) : zM h l = (l.map fun m => 2^(pZ h (h.pm m+1))).sum := by
  induction l with
  | nil => rfl
  | cons m l ih => rw [List.map_cons,List.sum_cons,←ih]; rfl
theorem kl_eq {L₀ : ℕ} (hf : h.Fits L₀) : kl h = encN h.K h.L (fun l => if l%h.E = h.E-1 then 2^h.K-1 else 0) := by
  have hE := hf.E_pos
  have H : ∀ B, (Nat.rec (motive := fun _ => ℕ) 0 (fun b ih => Nat.add ih (Nat.mul h.top (Nat.pow 2 (pZ h b)))) B : ℕ) = ∑ b ∈ range B, h.top*2^(pZ h b) := by
    intro B
    induction B with
    | zero => rfl
    | succ B ih => rw [sum_range_succ,←ih]; rfl
  unfold encN
  rw [hf.L,last_sum hE _ (fun l hl => by beta_reduce; rw [if_neg hl,Nat.zero_mul])]
  refine (H (1+h.nb+h.nc)).trans (sum_congr rfl fun b _ => ?_)
  beta_reduce
  rw [(dm (by omega)).2,if_pos rfl,hf.top,←pow_mul]; rfl
theorem list_norm (l : List ℕ) (β : ℕ → ℕ) : (l.map fun m => |((β m:ℤ)-2048)|).sum = (((l.map fun m => (β m-2048)+(2048-β m)).sum:ℕ):ℤ) := by
  rw [cast_sum]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [abs_eq_max_neg]; omega

section
variable {S : Shape} {M : Marks S.L}
/-- Sum over the last lanes of all blocks. -/
theorem quadM_ok {L₀ : ℕ} (hf : h.Fits L₀) {t : ℕ → ℤ} {m : ℕ} (hm : norm1 (h.L+h.E) t ≤ m) (hl : m < 2^h.k) :
    ∑ b ∈ range (1+h.nb+h.nc), |t (h.E*b+(h.E-1))| ≤ ((quadM h (Nat.land (encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat)) h.full)+(1+h.nb+h.nc):ℕ):ℤ) := by
  have hE := hf.E_pos
  have hk := hf.k
  have hK := hf.K
  have hm' : (m:ℤ) < 2^h.k := by exact_mod_cast hl
  have hd : ∀ l < h.L+h.E, |t l| < 2^h.k := fun l hl => ((norm1_digit hl).trans hm).trans_lt hm'
  have hu : ∀ l < h.L+h.E, (t l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt (hd l hl) (by omega)
  have h₁ : Nat.land (encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat)) h.full = encN h.K h.L (fun l => (t l+2^h.k).toNat) := by
    show encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat) &&& h.full = _
    rw [hf.full]; exact encN_low fun l hl => hu l (by omega)
  have h₂ : absX h (encN h.K h.L (fun l => (t l+2^h.k).toNat)) = encN h.K h.L (fun l => nabs (t l)) := by
    have := abs_lanes' (K:=h.K) (κ:=h.k) (L:=h.L) (by omega) (d:=t) (fun l hl => hd l (by omega))
    rw [←this]
    show (_ ^^^ (h.lowk + ((_ >>> h.k) &&& h.one))) = _
    rw [hf.lowk,hf.one]
  have sn : ∑ l ∈ range h.L, (nabs (t l):ℤ) ≤ m := by
    refine le_trans (sum_le_sum fun l _ => nabs_le (t l)) (le_trans ?_ hm)
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.le_add_right _ _)) fun _ _ _ => abs_nonneg _
  have sn' : ∑ l ∈ range h.L, nabs (t l) ≤ m := by exact_mod_cast sn
  have h2K : 2^h.k+1 ≤ 2^h.K-1 := by
    have a₁ : 2^h.K = 2^(h.k-1)*4 := by rw [hK,show h.k+1 = h.k-1+2 by omega,pow_add]; norm_num
    have a₃ : 2^h.k = 2^(h.k-1)*2 := by rw [←pow_succ]; congr 1; omega
    have a₂ : 1 ≤ 2^(h.k-1) := Nat.one_le_two_pow
    omega
  have h₃ : quadM h (Nat.land (encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat)) h.full) = ∑ l ∈ range h.L, if l%h.E = h.E-1 then nabs (t l) else 0 := by
    rw [h₁]
    show Nat.mod (absX h _ &&& kl h) h.top = _
    rw [h₂,kl_eq hf,hf.top]
    refine mask_sum (fun l hl => ?_) (by omega)
    have a₁ : nabs (t l) ≤ ∑ l ∈ range h.L, nabs (t l) := single_le_sum (f:=fun l => nabs (t l)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hl)
    omega
  have h₄ : ∑ l ∈ range h.L, (if l%h.E = h.E-1 then nabs (t l) else 0) = ∑ b ∈ range (1+h.nb+h.nc), nabs (t (h.E*b+(h.E-1))) := by
    rw [hf.L,last_sum hE _ (fun l hl => if_neg hl)]
    exact sum_congr rfl fun b _ => if_pos (dm (by omega)).2
  rw [h₃,h₄]
  push_cast
  have h₅ : ∑ b ∈ range (1+h.nb+h.nc), |t (h.E*b+(h.E-1))| ≤ ∑ b ∈ range (1+h.nb+h.nc), ((nabs (t (h.E*b+(h.E-1))):ℤ)+1) := sum_le_sum fun c _ => by
    refine (le_nabs _).trans (add_le_add le_rfl ?_)
    split_ifs <;> norm_num
  refine h₅.trans (le_of_eq ?_)
  rw [sum_add_distrib]; simp

/-- Taking stored digits off the lanes: `a` in the constant block, `β m-2048` in the linear slots, all times `T`. -/
theorem lanes_ok {L₀ : ℕ} {M : Marks L₀} (hf : h.Fits L₀) (hon : ∀ m ∈ h.marks, M.on m) {t : ℕ → ℤ} {m T a : ℕ} {β : ℕ → ℕ}
    (ht : ∀ l, t l ≠ 0 → l%h.E = h.E-1 → l < h.L ∧ Rb h M l) (t₃ : norm1 (h.L+h.E) t ≤ m)
    (hl : m+T*((h.marks.map fun m => (β m-2048)+(2048-β m)).sum+((a-8388608)+(8388608-a))) < 2^h.k) :
    |pair (h.L+h.E) (phi1 h M) t-T*(((a:ℝ)-8388608)+(h.marks.map fun m => ((β m:ℝ)-2048)*M.μ m).sum)| ≤
      ((quadM h (Nat.land (Nat.sub (Nat.add (encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat)) (Nat.mul T (cZ h)))
        (Nat.mul T (a*2^(pZ h 0)+(h.marks.map fun m => β m*2^(pZ h (h.pm m+1))).sum))) h.full)+(1+h.nb+h.nc):ℕ):ℝ) := by
  have hE := hf.E_pos
  have hk := hf.k
  -- the digits as one list of lanes
  set pl : ℕ → ℕ := fun b => h.E*b+(h.E-1) with hpl
  set P : List ℕ := 0::h.marks.map (·+1) with hP
  set q : ℕ → ℕ := fun j => if j = 0 then pl 0 else pl (h.pm (j-1)+1) with hq
  have q0 : q 0 = pl 0 := rfl
  have q1 : ∀ m, q (m+1) = pl (h.pm m+1) := fun m => rfl
  set d : ℕ → ℤ := fun j => if j = 0 then (a:ℤ)-8388608 else (β (j-1):ℤ)-2048 with hd
  have d0 : d 0 = (a:ℤ)-8388608 := rfl
  have d1 : ∀ m, d (m+1) = (β m:ℤ)-2048 := fun m => rfl
  have pS : ∀ {R : Type} [AddCommMonoid R] (F : ℕ → R), (P.map F).sum = F 0+(h.marks.map fun m => F (m+1)).sum := fun F => by
    rw [hP,List.map_cons,List.sum_cons,List.map_map]; rfl
  have plL : ∀ b < 1+h.nb+h.nc, pl b < h.L := fun b hb => by
    have : h.E*(b+1) ≤ h.E*(1+h.nb+h.nc) := Nat.mul_le_mul_left _ hb
    rw [Nat.mul_succ,←hf.L] at this
    show h.E*b+(h.E-1) < h.L
    omega
  have hPL : ∀ p ∈ P, 1*(0+q p) < h.L+h.E := fun p hb => by
    rw [hP] at hb
    rcases List.mem_cons.mp hb with hb | hb
    · subst hb
      have := plL 0 (by omega)
      rw [q0]; omega
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hb
      have := plL (h.pm m+1) (by have := (hf.marks m hm).1; omega)
      show 1*(0+q (m+1)) < _
      rw [q1]; omega
  set δ := slot 1 0 q P d with hδ
  have δne : ∀ l, δ l ≠ 0 → l < h.L ∧ Rb h M l := fun l hl => by
    obtain ⟨p,hb,rfl,_⟩ := slot_ne hl
    rw [hP] at hb
    rw [Nat.zero_add,Nat.one_mul]
    rcases List.mem_cons.mp hb with hb | hb
    · subst hb
      rw [q0]
      refine ⟨plL 0 (by omega),fun h₁ _ => ?_⟩
      have : h.E ≤ h.E*0+(h.E-1) := h₁
      omega
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hb
      obtain ⟨p₁,p₂,_⟩ := hf.marks m hm
      show q (m+1) < h.L ∧ Rb h M (q (m+1))
      rw [q1]
      refine ⟨plL _ (by omega),fun _ _ => ?_⟩
      have : pl (h.pm m+1)/h.E-1 = h.pm m := by
        show (h.E*(h.pm m+1)+(h.E-1))/h.E-1 = h.pm m
        rw [(dm (by omega)).1]; omega
      rw [this,p₂]; exact ⟨hon m hm,m,hm,rfl⟩
  have a0 : |(a:ℤ)-8388608| = (((a-8388608)+(8388608-a):ℕ):ℤ) := by rw [abs_eq_max_neg]; omega
  set w := (h.marks.map fun m => (β m-2048)+(2048-β m)).sum with hw
  have δn : norm1 (h.L+h.E) δ ≤ ((w+((a-8388608)+(8388608-a)):ℕ):ℤ) := by
    refine (slot_norm _).trans (le_of_eq ?_)
    rw [pS (fun m => |d m|),d0]
    simp only [d1]
    rw [list_norm,a0,←hw,Nat.cast_add]; exact add_comm _ _
  set t' : ℕ → ℤ := fun l => t l+(-(T:ℤ))*δ l with ht'
  have n' : norm1 (h.L+h.E) t' ≤ ((m+T*(w+((a-8388608)+(8388608-a))):ℕ):ℤ) := by
    refine (norm1_add (f:=t) (g:=fun l => (-(T:ℤ))*δ l)).trans ?_
    rw [norm1_smul,abs_neg,abs_of_nonneg (Int.natCast_nonneg T),Nat.cast_add,Nat.cast_mul]
    exact add_le_add t₃ (mul_le_mul_of_nonneg_left δn (Int.natCast_nonneg T))
  have hl' : ((m+T*(w+((a-8388608)+(8388608-a))):ℕ):ℤ) < 2^h.k := by exact_mod_cast hl
  have b' : ∀ l < h.L+h.E, |t' l| < 2^h.k := fun l hl => ((norm1_digit hl).trans n').trans_lt hl'
  have b₀ : ∀ l < h.L+h.E, |t l| < 2^h.k := fun l hl => ((norm1_digit hl).trans t₃).trans_lt
    (lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right _ _) hl')
  have δe : enc h.K (h.L+h.E) δ = ((a*2^(pZ h 0)+(h.marks.map fun m => β m*2^(pZ h (h.pm m+1))).sum:ℕ):ℤ)-((cZ h:ℕ):ℤ) := by
    have pe : ∀ b, h.K*(1*(0+pl b)) = pZ h b := fun b => by rw [Nat.zero_add,Nat.one_mul]; rfl
    rw [hδ,slot_enc _ hPL,pS (fun p => d p*2^(h.K*(1*(0+q p))))]
    simp only [d0,d1,q0,q1,pe]
    have c : ((cZ h:ℕ):ℤ) = 8388608*2^(pZ h 0)+(h.marks.map fun m => 2048*2^(pZ h (h.pm m+1))).sum := by
      show ((8388608*2^(pZ h 0)+2048*zM h h.marks:ℕ):ℤ) = _
      rw [zM_eq,Nat.cast_add,Nat.cast_mul 2048,cast_sum,List.sum_map_mul_left]; push_cast; rfl
    rw [c,Nat.cast_add,cast_sum]
    have : ((h.marks.map fun m => ((β m:ℤ)-2048)*2^(pZ h (h.pm m+1))).sum) = (h.marks.map fun m => ((β m*2^(pZ h (h.pm m+1)):ℕ):ℤ)).sum-(h.marks.map fun m => (2048:ℤ)*2^(pZ h (h.pm m+1))).sum := by
      rw [sum_sub]
      congr 1
      exact List.map_congr_left fun m _ => by push_cast; ring
    rw [this]; push_cast; ring
  have hX : Nat.sub (Nat.add (encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat)) (Nat.mul T (cZ h)))
        (Nat.mul T (a*2^(pZ h 0)+(h.marks.map fun m => β m*2^(pZ h (h.pm m+1))).sum)) = encN h.K (h.L+h.E) (fun l => (t' l+2^h.k).toNat) := by
    have e₁ := bias_eq (k:=h.k) b₀
    have e₂ := bias_eq (k:=h.k) b'
    have e₃ : enc (h.k+1) (h.L+h.E) t' = enc (h.k+1) (h.L+h.E) t+(-(T:ℤ))*enc (h.k+1) (h.L+h.E) δ := by rw [←enc_smul,enc_add]
    rw [←hf.K] at e₁ e₂ e₃
    rw [e₃,δe] at e₂
    set V := a*2^(pZ h 0)+(h.marks.map fun m => β m*2^(pZ h (h.pm m+1))).sum
    show encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat)+T*cZ h-T*V = _
    have e₄ : (-(T:ℤ))*((V:ℤ)-(cZ h:ℤ)) = ((T*cZ h:ℕ):ℤ)-((T*V:ℕ):ℤ) := by push_cast; ring
    rw [e₄] at e₂
    omega
  rw [hX]
  have qm := quadM_ok hf n' hl
  have sp : pair (h.L+h.E) (phi1 h M) t-T*(((a:ℝ)-8388608)+(h.marks.map fun m => ((β m:ℝ)-2048)*M.μ m).sum) = pair (h.L+h.E) (phi1 h M) t' := by
    have p₁ : pair (h.L+h.E) (phi1 h M) t' = pair (h.L+h.E) (phi1 h M) t+((-(T:ℤ):ℤ):ℝ)*pair (h.L+h.E) (phi1 h M) δ := by rw [←pair_smul,←pair_add]
    have ph : ∀ b, phi1 h M (1*(0+pl b)) = gam h M b := fun b => by
      rw [Nat.zero_add,Nat.one_mul]
      show (if (h.E*b+(h.E-1))%h.E = h.E-1 then gam h M ((h.E*b+(h.E-1))/h.E) else 0) = _
      rw [(dm (by omega)).2,(dm (by omega)).1,if_pos rfl]
    have p₂ : pair (h.L+h.E) (phi1 h M) δ = ((a:ℝ)-8388608)+(h.marks.map fun m => ((β m:ℝ)-2048)*M.μ m).sum := by
      rw [hδ,slot_pair _ hPL,pS (fun p => (d p:ℝ)*phi1 h M (1*(0+q p)))]
      simp only [d0,d1,q0,q1,ph]
      have g0 : gam h M 0 = 1 := by simp [gam]
      rw [g0,mul_one]
      congr 1
      · push_cast; rfl
      · congr 1
        refine List.map_congr_left fun m hm => ?_
        have : gam h M (h.pm m+1) = M.μ m := by
          obtain ⟨p₁,p₂,_⟩ := hf.marks m hm
          unfold gam; rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel,p₂]
        rw [this]; push_cast; rfl
    rw [p₁,p₂]; push_cast; ring
  rw [sp]
  have e₁ : h.L+h.E = h.E*(1+h.nb+h.nc+1) := by rw [hf.L]; ring
  have z : t' (h.E*(1+h.nb+h.nc)+(h.E-1)) = 0 := by
    have nl : ¬ (h.E*(1+h.nb+h.nc)+(h.E-1)) < h.L := by rw [hf.L]; omega
    have z₁ : t (h.E*(1+h.nb+h.nc)+(h.E-1)) = 0 := by
      by_contra hh; exact nl (ht _ hh (dm (by omega)).2).1
    have z₂ : δ (h.E*(1+h.nb+h.nc)+(h.E-1)) = 0 := by
      by_contra hh; exact nl (δne _ hh).1
    show t _+(-(T:ℤ))*δ _ = 0
    rw [z₁,z₂]; simp
  have fin : |pair (h.L+h.E) (phi1 h M) t'| ≤ ((∑ b ∈ range (1+h.nb+h.nc), |t' (h.E*b+(h.E-1))|:ℤ):ℝ) := by
    unfold pair
    rw [e₁,last_sum hE _ (fun l hl => by unfold phi1; rw [if_neg hl,mul_zero]),sum_range_succ,z,Int.cast_zero,zero_mul,add_zero]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    push_cast
    refine sum_le_sum fun b _ => ?_
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    unfold phi1; split_ifs
    · exact gam_le _ _ _
    · simp
  refine fin.trans ?_
  have := (Int.cast_le (R:=ℝ)).mpr qm
  rwa [Int.cast_natCast] at this

theorem pack_keep (C : LayP) (n : ℕ) (hn : Nat.blt (Nat.land n 255) 128 = true) : packAt C n =
    ⟨mulZ (subZ (Nat.land (Nat.shiftRight n 8) 16777215) 8388608) (Int.ofNat (Nat.pow 2 (Nat.land n 255))),
      mulZ (subZ (spread C.steps (Nat.land (Nat.shiftRight n 72) C.mask) fun u => u) C.offb) (Int.ofNat (Nat.pow 2 (Nat.land n 255))),Int.ofNat 0,
      Nat.mul (Nat.pow 2 (Nat.land n 255)) (Nat.land (Nat.shiftRight n 32) 65535),0,Nat.mul (Nat.pow 2 (Nat.land n 255)) (Nat.land (Nat.shiftRight n 48) 16777215)⟩ := by
  unfold packAt pk
  rw [sN_eq,hn]
  show spread C.steps _ _ = _
  rw [spread_eq]; beta_reduce; rw [sN_eq]
theorem pack_drop (C : LayP) (n : ℕ) (hn : Nat.blt (Nat.land n 255) 128 = false) : packAt C n =
    ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.mul (Nat.pow 2 (Nat.sub (Nat.land n 255) 128)) (Nat.land (Nat.shiftRight n 8) 255)⟩ := by
  unfold packAt pk
  rw [sN_eq,hn]

theorem fitT_ok {f : Fm} {C : LayP} {n : ℕ} {A : W} {y : ℝ} (hf : h.Fits S.L) (hnb : h.nb ≠ 0) (hF : FmFits h f S) (hon : ∀ m ∈ h.marks, M.on m)
    (hA : SumW h M y A) (ok : fitT h f C n A = true) : Mem S M 56 y (packAt C n) := by
  cases A with
  | bad => exact absurd ok (by simp [fitT,Wc])
  | mk p q uu vv gg ff m r =>
  have ok' : (Nat.ble (Nat.succ m) h.lim2 && (cd (Nat.blt (Nat.land n 255) 128)
    (fitD h f C (dif h.O uu vv p q (Nat.add h.O3 gg) ff) m r
      (Nat.land (Nat.shiftRight n 8) 16777215) (Nat.land (Nat.shiftRight n 32) 65535) (Nat.land (Nat.shiftRight n 48) 16777215)
      (Nat.land (Nat.shiftRight n 72) C.mask) (Nat.pow 2 (Nat.add (Nat.land n 255) (vS h f))))
    (Nat.ble (Nat.add m r) (Nat.mul (Nat.pow 2 (Nat.add (Nat.sub (Nat.land n 255) 128) (vS h f))) (Nat.land (Nat.shiftRight n 8) 255))))) = true := ok
  rw [Bool.and_eq_true] at ok'
  obtain ⟨o₁,o₂⟩ := ok'
  have hl : m < 2^(h.k-1) := by rw [←hf.lim2]; exact Nat.le_of_ble_eq_true o₁
  obtain ⟨t,t₁,t₂,t₃,t₄⟩ := hA.ex
  have hE := hf.E_pos
  have hk := hf.k
  have hm' : (m:ℤ) < 2^(h.k-1) := by exact_mod_cast hl
  have h2 : (2:ℤ)^(h.k-1) < 2^h.k := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hd : ∀ l < h.L+h.E, |t l| < 2^h.k := fun l hl => ((norm1_digit hl).trans t₃).trans_lt (hm'.trans h2)
  have hu : ∀ l < h.L+h.E, (t l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt (hd l hl) (by rw [hf.K]; omega)
  have hZ : dif h.O uu vv p q (Nat.add h.O3 gg) ff = encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat) := by
    have h₁ := bias_eq (k:=h.k) hd
    rw [←hf.K,←hf.O3,←t₂] at h₁
    apply dif_eq
    rw [←h₁,Nat.add_eq]
    unfold vz
    push_cast
    ring
  rw [hZ] at o₂
  set Z := encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat) with hZdef
  have hp : (0:ℝ) < 2^56 := by positivity
  have hpF : (0:ℝ) < 2^(2*h.s+h.F-56) := by positivity
  have hpow : (2:ℝ)^(2*h.s+h.F) = 2^56*2^(2*h.s+h.F-56) := by rw [←pow_add]; congr 1; rw [hf.s]; omega
  rw [hpow] at t₄
  cases hn : Nat.blt (Nat.land n 255) 128
  · rw [hn] at o₂
    rw [pack_drop C n hn]
    set s := Nat.sub (Nat.land n 255) 128
    set ρ := Nat.land (Nat.shiftRight n 8) 255
    have o₃ : m+r ≤ 2^(s+(2*h.s+h.F-56))*ρ := Nat.le_of_ble_eq_true o₂
    refine Mem.bound S M 56 ?_
    have h₁ : |pair (h.L+h.E) (phi1 h M) t| ≤ m := by
      have h₂ : ((norm1 (h.L+h.E) t:ℤ):ℝ) ≤ m := by exact_mod_cast t₃
      refine le_trans (pair_le fun l => ?_) h₂
      unfold phi1; split_ifs
      · exact gam_le _ _ _
      · simp
    have h₃ : ((m+r:ℕ):ℝ) ≤ ((2^(s+(2*h.s+h.F-56))*ρ:ℕ):ℝ) := by exact_mod_cast o₃
    have h₄ : |y*(2^56*2^(2*h.s+h.F-56))| ≤ (m:ℝ)+r := by
      have := abs_add_le (y*(2^56*2^(2*h.s+h.F-56))-pair (h.L+h.E) (phi1 h M) t) (pair (h.L+h.E) (phi1 h M) t)
      rw [sub_add_cancel] at this
      linarith
    show _ ≤ ((2^s*ρ:ℕ):ℝ)
    refine le_of_mul_le_mul_right ?_ hpF
    rw [←abs_of_pos hpF,←abs_mul,abs_of_pos hpF,mul_assoc]
    refine h₄.trans (le_trans (by push_cast; rfl) (h₃.trans (le_of_eq ?_)))
    push_cast; rw [pow_add]; ring
  · rw [hn] at o₂
    rw [pack_keep C n hn]
    set s := Nat.land n 255
    set a := Nat.land (Nat.shiftRight n 8) 16777215
    set w := Nat.land (Nat.shiftRight n 32) 65535
    set ρ := Nat.land (Nat.shiftRight n 48) 16777215
    set B := Nat.land (Nat.shiftRight n 72) C.mask
    set U := spread C.steps B fun u => u with hU
    set T := Nat.pow 2 (Nat.add s (vS h f)) with hT
    have o₂ : fitD h f C Z m r a w ρ B T = true := o₂
    unfold fitD at o₂
    rw [←hU] at o₂
    obtain ⟨β,hβ',hβ⟩ := digP_eq h f B (fun w' W => and (Nat.beq (Nat.add U (nN h f)) (Nat.add (Nat.land W (Nat.pred (Nat.pow 2 (jW h f)))) C.offb)) (and (okM h f) (and (Nat.ble w' w)
      (and (Nat.blt (Nat.add m (Nat.mul T (Nat.add w' (Nat.add (Nat.sub a 8388608) (Nat.sub 8388608 a))))) h.half)
        (Nat.ble (Nat.add (Nat.add (quadM h (Nat.land (Nat.sub (Nat.add Z (Nat.mul T (cZ h))) (Nat.mul T (Nat.shiftRight W (jW h f)))) h.full)) (Nat.add (Nat.add 1 h.nb) h.nc)) r)
          (Nat.mul T ρ)))))) h.marks hf.nodup 0 0 (Nat.mul a (Nat.pow 2 (Nat.add (jW h f) (pZ h 0))))
    have o₃ := hβ.symm.trans o₂
    beta_reduce at o₃
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at o₃
    obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := o₃
    have c₁ := Nat.eq_of_beq_eq_true c₁
    have c₀ : 4095*nM f h.marks < 2^(jW h f) := Nat.le_of_ble_eq_true c₂
    have c₃ := Nat.le_of_ble_eq_true c₃
    have c₄ := Nat.le_of_ble_eq_true c₄
    have c₅ := Nat.le_of_ble_eq_true c₅
    rw [Nat.zero_add] at c₃ c₄
    set R := (h.marks.map fun m => β m*2^(f.K0*m)).sum with hR
    set V := a*2^(pZ h 0)+(h.marks.map fun m => β m*2^(pZ h (h.pm m+1))).sum with hV
    have hR' : R < 2^(jW h f) := by
      refine lt_of_le_of_lt ?_ c₀
      rw [nM_eq,hR,←List.sum_map_mul_left]
      exact List.sum_le_sum fun m _ => Nat.mul_le_mul_right _ (hβ' m)
    have hW : Nat.mul a (Nat.pow 2 (Nat.add (jW h f) (pZ h 0)))+(h.marks.map fun m => β m*cM h f m).sum = R+2^(jW h f)*V := by
      have e₁ : (h.marks.map fun m => β m*cM h f m).sum = R+2^(jW h f)*(h.marks.map fun m => β m*2^(pZ h (h.pm m+1))).sum := by
        rw [hR,←List.sum_map_mul_left,←List.sum_map_add]
        congr 1
        refine List.map_congr_left fun m _ => ?_
        show β m*(2^(f.K0*m)+2^(jW h f+pZ h (h.pm m+1))) = _
        rw [pow_add]; ring
      rw [e₁,hV]
      show a*2^(jW h f+pZ h 0)+_ = _
      rw [pow_add]; ring
    rw [hW] at c₁ c₅
    have q₁ : Nat.land (R+2^(jW h f)*V) (Nat.pred (Nat.pow 2 (jW h f))) = R := by
      show (R+2^(jW h f)*V) &&& (2^(jW h f)-1) = R
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hR']
    have q₂ : Nat.shiftRight (R+2^(jW h f)*V) (jW h f) = V := by
      show (R+2^(jW h f)*V) >>> (jW h f) = V
      rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hR',Nat.zero_add]
    rw [q₁] at c₁
    have c₁ : U+2048*nM f h.marks = R+C.offb := c₁
    have c₁ : (U:ℤ)-(C.offb:ℤ) = (R:ℤ)-((2048*nM f h.marks:ℕ):ℤ) := by omega
    rw [q₂] at c₅
    have c₄' : m+T*((h.marks.map fun m => (β m-2048)+(2048-β m)).sum+((a-8388608)+(8388608-a))) < 2^h.k := by rw [←hf.half]; exact c₄
    have key := lanes_ok (M:=M) hf hon t₁ t₃ (β:=β) (a:=a) (T:=T) c₄'
    rw [←hZdef,←hV] at key
    set Q := quadM h (Nat.land (Nat.sub (Nat.add Z (Nat.mul T (cZ h))) (Nat.mul T V)) h.full) with hQ
    have c₅ : Q+(1+h.nb+h.nc)+r ≤ T*ρ := c₅
    have hL : ∀ m ∈ h.marks, m < S.L := fun m hm => (hf.marks m hm).2.2
    simp only [mulZ_eq,subZ_eq]
    set δ : ℕ → ℤ := fun m => ((β m:ℤ)-2048)*2^s with hδ
    have sb : ∀ m ∈ h.marks, 1*(0+m) < S.L := fun m hm => by simpa using hL m hm
    refine ⟨slot 1 0 (fun m => m) h.marks δ,fun _ => 0,fun l hl => ?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨m,hm,rfl,_⟩ := slot_ne hl
      simpa using hon m hm
    · show ((U:ℤ)-(C.offb:ℤ))*((Nat.pow 2 s:ℕ):ℤ) = _
      rw [slot_enc _ sb,c₁,hR,nM_eq,←List.sum_map_mul_left,cast_sum,cast_sum,sum_sub,←List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun m _ => ?_
      rw [hF.K0]
      simp only [hδ,one_mul,zero_add]
      push_cast [Nat.pow_eq]; ring
    · show (Int.ofNat 0) = _; rw [enc_zero]; rfl
    · refine (slot_norm S.L).trans ?_
      show _ ≤ ((2^s*w:ℕ):ℤ)
      have : (h.marks.map fun m => |δ m|).sum = (((h.marks.map fun m => (β m-2048)+(2048-β m)).sum:ℕ):ℤ)*2^s := by
        rw [←list_norm,←List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun m _ => ?_
        simp only [hδ]
        rw [abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^s)]
      rw [this]
      have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr c₃) (by positivity : (0:ℤ) ≤ 2^s)
      push_cast at this ⊢
      linarith
    · rw [norm1_zero]; exact Int.le_refl 0
    · show |y*2^56-(((((a:ℤ)-(8388608:ℕ))*((Nat.pow 2 s:ℕ):ℤ):ℤ):ℝ)+pair S.L M.μ (slot 1 0 (fun m => m) h.marks δ)+pair S.L M.ν (fun _ => 0))| ≤ ((2^s*ρ:ℕ):ℝ)
      rw [pair_zero,add_zero,slot_pair _ sb]
      set v' : ℝ := 2^(2*h.s+h.F-56) with hv'
      have hTR : (T:ℝ) = 2^s*v' := by
        have : T = 2^(s+(2*h.s+h.F-56)) := rfl
        rw [this,hv']; push_cast; rw [pow_add]
      have e₁ : (h.marks.map fun m => (δ m:ℝ)*M.μ (1*(0+m))).sum = 2^s*(h.marks.map fun m => ((β m:ℝ)-2048)*M.μ m).sum := by
        rw [←List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun m _ => ?_
        simp only [hδ,one_mul,zero_add]
        push_cast; ring
      rw [e₁]
      set X := (h.marks.map fun m => ((β m:ℝ)-2048)*M.μ m).sum
      refine le_of_mul_le_mul_right ?_ hpF
      rw [←abs_of_pos hpF,←abs_mul,abs_of_pos hpF]
      have e₂ : (y*2^56-((((a:ℤ)-(8388608:ℕ))*((Nat.pow 2 s:ℕ):ℤ):ℤ):ℝ)-2^s*X)*v' = (y*(2^56*v')-pair (h.L+h.E) (phi1 h M) t)+(pair (h.L+h.E) (phi1 h M) t-T*(((a:ℝ)-8388608)+X)) := by
        rw [hTR]; push_cast [Nat.pow_eq]; ring
      rw [←sub_sub,e₂]
      refine (abs_add_le _ _).trans ?_
      have c₆ : ((Q+(1+h.nb+h.nc):ℕ):ℝ)+r ≤ T*ρ := by exact_mod_cast c₅
      have e₃ : ((2^s*ρ:ℕ):ℝ)*v' = T*ρ := by rw [hTR]; push_cast; ring
      rw [e₃]
      linarith
end
end W22
end

/- Source module: V22Fin -/
@[expose] public section

/-! Sums over the rows of a group of blocks with the same observed cells and ends, compared with a compact total. -/
namespace W22
open W19 W19.Cube
set_option autoImplicit false
noncomputable section
/-- Running sums, one list entry for each observed cell, column and moment. -/
structure Sum where
  site : List (List (List W))
  rem : List (List ℕ)
  ends : List (List W × W)
  ok : Bool
def zipW {α β γ : Type} (d : γ) (f : α → β → γ → γ) (l : List α) : List β → List γ → List γ :=
  List.rec (motive := fun _ => List β → List γ → List γ) (fun _ _ => [])
    (fun a _ ih m A => List.rec (motive := fun _ => List γ) [] (fun b m' _ => f a b (A.headD d) :: ih m' A.tail) m) l
variable (h : Sh) (n : ℕ)
def accK (J : T) (K : List T) : ℕ → ℕ → List W → List W :=
  List.rec (motive := fun _ => ℕ → ℕ → List W → List W) (fun _ _ _ => [])
    (fun x _ ih m d A => accT h n d x J (A.headD (raw 0)) :: ih (Nat.succ m) (Nat.mul d (Nat.succ m)) A.tail) K
def accS (K : List T) (sp : List T) (A : List (List W)) : List (List W) := zipW [] (fun v _ A => accK h n v K 0 1 A) sp sp A
def accR (r : ℕ) (sp : List T) (A : List ℕ) : List ℕ :=
  zipW 0 (fun v _ a => Nat.add a (Nat.mul n (Nat.succ (Nat.div (Nat.mul r (co h v)) 72057594037927936)))) sp sp A
def accE (J : T) (e : EndT) (A : List W × W) : List W × W :=
  (zipW (raw 0) (fun v _ a => accT h n 1 e.q v a) e.sp e.sp A.1,accT h n 2 e.g J A.2)
def accO (o : Out) (S : Sum) : Sum :=
  ⟨zipW [] (accS h o.n) o.site o.sp S.site,zipW [] (accR h o.n) o.rem o.sp S.rem,
    zipW ([],raw 0) (fun e _ A => accE h o.n o.J e A) o.ends o.ends S.ends,and o.ok S.ok⟩
def sumB (S : Sh) (P : Panel) (N : PanT) (site : List ℕ) (obs : List (ℕ × Bool)) (l : List Blk) : Sum :=
  List.rec (motive := fun _ => Sum) ⟨[],[],[],true⟩ (fun g _ ih => accO h (blockT h S P N g site obs) ih) l
variable (f : Fm) (C : LayP)
def fitL (l : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun k _ => Nat.beq k 0)
    (fun A _ ih k n => Nat.rec (motive := fun _ => Bool) false (fun k _ => and (fitT h f C n A) (sN (restAt C n) fun n => ih k n)) k) l
def fitS (P : Panel) (S : Sum) (l : Lit) : Bool :=
  and S.ok (and (allZ (fun t s => allZ (fun q n => fitL h f C q (Nat.succ P.MT) n) t s) S.site l.site)
    (and (allZ (fun t s => allZ Nat.ble t s) S.rem l.rem)
      (allZ (fun (e : List W × W) n => and (fitL h f C e.1 P.U n) (fitT h f C (skip C P.U n) e.2)) S.ends l.ends)))
end
end W22
end

/- Source module: V22Tot -/
@[expose] public section

/-! Sums over the blocks of a segment. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false

theorem headD_getD {α : Type} (A : List α) (d : α) : A.headD d = A.getD 0 d := by cases A <;> rfl
theorem tail_getD {α : Type} (A : List α) (d : α) (i : ℕ) : A.tail.getD i d = A.getD (i+1) d := by cases A <;> rfl
theorem zipW_get {α β γ : Type} (d d' : γ) (f : α → β → γ → γ) : ∀ (l : List α) (m : List β) (A : List γ) (i : ℕ) (a : α) (b : β),
    l[i]? = some a → m[i]? = some b → (zipW d f l m A).getD i d' = f a b (A.getD i d) := by
  intro l
  induction l with
  | nil => intro m A i a b h; simp at h
  | cons x l ih =>
    intro m A i a b h₁ h₂
    cases m with
    | nil => simp at h₂
    | cons y m =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at h₁ h₂
        subst h₁ h₂
        show f x y (A.headD d) = _
        rw [headD_getD]
      | succ i =>
        simp only [List.getElem?_cons_succ] at h₁ h₂
        show (zipW d f l m A.tail).getD i d' = _
        rw [ih m A.tail i a b h₁ h₂,tail_getD]
theorem accK_get (h : Sh) (n : ℕ) (J : T) : ∀ (K : List T) (m : ℕ) (A : List W) (t : ℕ) (x : T), K[t]? = some x →
    (accK h n J K m m.factorial A).getD t (raw 0) = accT h n (m+t).factorial x J (A.getD t (raw 0)) := by
  intro K
  induction K with
  | nil => intro m A t x h₁; simp at h₁
  | cons y K ih =>
    intro m A t x h₁
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h₁
      subst h₁
      show accT h n m.factorial y J (A.headD (raw 0)) = _
      rw [headD_getD]; rfl
    | succ t =>
      simp only [List.getElem?_cons_succ] at h₁
      show (accK h n J K (m+1) (m.factorial*(m+1)) A.tail).getD t (raw 0) = _
      have e : m.factorial*(m+1) = (m+1).factorial := by rw [Nat.factorial_succ,mul_comm]
      rw [e,ih (m+1) A.tail t x h₁,tail_getD,show m+1+t = m+(t+1) by omega]
theorem fam_get {α : Type} {n : ℕ} {l : List α} {R : ℕ → α → Prop} (hl : Fam n l R) {i : ℕ} (hi : i < n) : ∃ a, l[i]? = some a ∧ R i a := by
  have hi' : i < l.length := by rw [hl.1]; exact hi
  exact ⟨l[i],List.getElem?_eq_getElem hi',hl.2 i hi'⟩
theorem accT_ne {h : Sh} {n d : ℕ} {P R : T} {A : W} (hb : accT h n d P R A ≠ W.bad) : A ≠ W.bad ∧ P ≠ T.bad ∧ R ≠ T.bad := by
  refine ⟨fun hh => hb ?_,fun hh => hb ?_,fun hh => hb ?_⟩ <;> subst hh
  · rfl
  · unfold accT; cases A <;> rfl
  · unfold accT; cases A <;> cases P <;> rfl

section
variable {h : Sh} {P : Panel} {M : Marks P.S.L} {D : Data} (Y J : ℤ → ℝ) (site : List ℕ) (obs : List (ℕ × Bool))
/-- The far bounds of one row. -/
def FarRow (P : Panel) (D : Data) (site : List ℕ) (obs : List (ℕ × Bool)) (y J : ℝ) : Prop :=
  (∀ i < D.C, i ∉ site → ∀ β : ℝ, |β| *2^56 ≤ (cellAt P i).bz → ∀ c < P.U, |Real.exp (-(β^2/2))*siteV D y i β*D.speed y J (cutAt P c) c i| * 2^56 ≤ 1) ∧
  (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ obs → ∀ c' < P.U, |priceV D y (cutAt P c) e*D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)| * 2^56 ≤ 1) ∧
  (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ obs → |gradV D y J (cutAt P c) e| * 2^56 ≤ 64)

/-- What a running sum over `n` rows from `j0` on says. -/
structure SumOK (h : Sh) (P : Panel) (M : Marks P.S.L) (D : Data) (Y J : ℤ → ℝ) (sl : List ℕ) (ol : List (ℕ × Bool)) (j0 : ℤ) (n : ℕ) (A : Sum) : Prop where
  site : ∀ a i, sl[a]? = some i → ∀ c < P.U, ∀ m < P.MT+1, SumW h M (∑ k ∈ range n, sC D Y (j0+(k:ℤ)) i m*sP P D Y J (j0+(k:ℤ)) c i) (((A.site.getD a []).getD c []).getD m (raw 0))
  rem : ∀ a i, sl[a]? = some i → ∀ c < P.U, ((A.site.getD a []).getD c []).getD 0 (raw 0) ≠ W.bad → ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
    (∑ k ∈ range n, sR P D Y (j0+(k:ℤ)) i β*|sP P D Y J (j0+(k:ℤ)) c i|)*2^56 ≤ (((A.rem.getD a []).getD c 0:ℕ):ℝ)
  price : ∀ a x, ol[a]? = some x → ∀ c < P.U, SumW h M (∑ k ∈ range n, priceV D (Y (j0+(k:ℤ))) x.1 x.2*sP P D Y J (j0+(k:ℤ)) c (endAt x.1 x.2)) ((A.ends.getD a ([],raw 0)).1.getD c (raw 0))
  grad : ∀ a x, ol[a]? = some x → SumW h M (∑ k ∈ range n, gradV D (Y (j0+(k:ℤ))) (J (j0+(k:ℤ))) x.1 x.2) (A.ends.getD a ([],raw 0)).2
  far : ∀ k < n, FarRow P D sl ol (Y (j0+(k:ℤ))) (J (j0+(k:ℤ)))

variable {Y J site obs}
theorem sum_nil (j0 : ℤ) : SumOK h P M D Y J site obs j0 0 ⟨[],[],[],true⟩ := by
  refine ⟨fun a i _ c _ m _ => ?_,fun a i _ c _ _ b β _ _ _ => ?_,fun a x _ c _ => ?_,fun a x _ => ?_,fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · simpa using sum0
  · simp
  · simpa using sum0
  · simpa using sum0

theorem fin_split (F : ℤ → ℝ) (j0 : ℤ) (n n' : ℕ) : ∑ k ∈ range (n+n'), F (j0+(k:ℤ)) = ∑ k ∈ range n', F (j0+(n:ℤ)+(k:ℤ))+∑ i : Fin n, F (j0+((i:ℕ):ℤ)) := by
  rw [sum_range_add,add_comm,Fin.sum_univ_eq_sum_range (fun i => F (j0+(i:ℤ))) n]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  push_cast; rw [add_assoc]

theorem accO_ok (hf : h.Fits P.S.L) {j0 : ℤ} {n n' : ℕ} (hn : 0 < n) {o : Out} {A : Sum}
    (ho : BlockOK h P M D (sig n) (fun i => Y (j0+((i:ℕ):ℤ))) (fun i => J (j0+((i:ℕ):ℤ))) n site obs o) (hA : SumOK h P M D Y J site obs (j0+n) n' A) :
    SumOK h P M D Y J site obs j0 (n+n') (accO h o A) := by
  have hon := ho.n
  constructor
  · intro a i hi c hc m hm
    have ha : a < site.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨K,k₁,k₂⟩ := fam_get ho.site ha
    obtain ⟨sp,s₁,s₂⟩ := fam_get ho.sp ha
    obtain ⟨v,v₁,v₂⟩ := fam_get (s₂ i hi) hc
    obtain ⟨x,x₁,x₂⟩ := fam_get (k₂ i hi) hm
    show SumW h M _ (((List.getD (zipW [] (accS h o.n) o.site o.sp A.site) a []).getD c []).getD m (raw 0))
    rw [zipW_get [] [] _ _ _ _ _ _ _ k₁ s₁]
    unfold accS
    rw [zipW_get [] [] _ _ _ _ _ _ _ v₁ v₁]
    have := accK_get h o.n v K 0 ((A.site.getD a []).getD c []) m x x₁
    rw [Nat.factorial_zero,Nat.zero_add] at this
    rw [this,hon]
    refine (accT_ok hf hn (Nat.factorial_pos m) x₂ v₂ (hA.site a i hi c hc m hm)).congr ?_
    rw [fin_split (fun j => sC D Y j i m*sP P D Y J j c i),sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    unfold sC sP
    field_simp
    try ring
  · intro a i hi c hc hb b β hb₀ hb₁ hβ
    have ha : a < site.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨K,k₁,k₂⟩ := fam_get ho.site ha
    obtain ⟨sp,s₁,s₂⟩ := fam_get ho.sp ha
    obtain ⟨v,v₁,v₂⟩ := fam_get (s₂ i hi) hc
    obtain ⟨x,x₁,x₂⟩ := fam_get (k₂ i hi) (Nat.succ_pos P.MT)
    obtain ⟨r,r₁,r₂⟩ := fam_get ho.rem ha
    have hb' : ((List.getD (zipW [] (accS h o.n) o.site o.sp A.site) a []).getD c []).getD 0 (raw 0) ≠ W.bad := hb
    rw [zipW_get [] [] _ _ _ _ _ _ _ k₁ s₁] at hb'
    unfold accS at hb'
    rw [zipW_get [] [] _ _ _ _ _ _ _ v₁ v₁] at hb'
    have := accK_get h o.n v K 0 ((A.site.getD a []).getD c []) 0 x x₁
    rw [Nat.factorial_zero] at this
    rw [this] at hb'
    obtain ⟨b₁,b₂,b₃⟩ := accT_ne hb'
    show _ ≤ (((List.getD (zipW [] (accR h o.n) o.rem o.sp A.rem) a []).getD c 0:ℕ):ℝ)
    rw [zipW_get [] [] _ _ _ _ _ _ _ r₁ s₁]
    unfold accR
    rw [zipW_get 0 0 _ _ _ _ _ _ _ v₁ v₁,hon,fin_split (fun j => sR P D Y j i β*|sP P D Y J j c i|),add_mul]
    have h₁ := hA.rem a i hi c hc b₁ b β hb₀ hb₁ hβ
    have h₂ : (∑ k : Fin n, sR P D Y (j0+((k:ℕ):ℤ)) i β*|sP P D Y J (j0+((k:ℕ):ℤ)) c i|)*2^56 ≤ n*((r*co h v/ONE+1:ℕ):ℝ) := by
      rw [sum_mul]
      refine (sum_le_sum fun k _ => ?_ : _ ≤ ∑ _k : Fin n, ((r*co h v/ONE+1:ℕ):ℝ)).trans (le_of_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))
      exact up_mul (abs_nonneg _) (abs_nonneg _) (r₂ i hi k b β hb₀ hb₁ hβ) (co_ok hf sig_le v₂ b₃ k)
    have h₃ : ((Nat.add ((A.rem.getD a []).getD c 0) (Nat.mul n (Nat.succ (Nat.div (Nat.mul r (co h v)) 72057594037927936))):ℕ):ℝ) =
        (((A.rem.getD a []).getD c 0:ℕ):ℝ)+n*((r*co h v/ONE+1:ℕ):ℝ) := by
      show ((((A.rem.getD a []).getD c 0)+n*(r*co h v/ONE+1):ℕ):ℝ) = _
      push_cast; ring
    rw [h₃]
    linarith
  · intro a x hx c hc
    have ha : a < obs.length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨E,e₁,e₂⟩ := fam_get ho.ends ha
    have hE := e₂ x hx
    obtain ⟨v,v₁,v₂⟩ := fam_get hE.sp hc
    show SumW h M _ ((List.getD (zipW ([],raw 0) (fun e _ A => accE h o.n o.J e A) o.ends o.ends A.ends) a ([],raw 0)).1.getD c (raw 0))
    rw [zipW_get _ _ _ _ _ _ _ _ _ e₁ e₁]
    show SumW h M _ ((zipW (raw 0) (fun v _ a => accT h o.n 1 E.q v a) E.sp E.sp _).getD c (raw 0))
    rw [zipW_get _ _ _ _ _ _ _ _ _ v₁ v₁,hon]
    refine (accT_ok hf hn Nat.one_pos hE.q v₂ (hA.price a x hx c hc)).congr ?_
    rw [fin_split (fun j => priceV D (Y j) x.1 x.2*sP P D Y J j c (endAt x.1 x.2)),Nat.cast_one,div_one]
    rfl
  · intro a x hx
    have ha : a < obs.length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨E,e₁,e₂⟩ := fam_get ho.ends ha
    have hE := e₂ x hx
    show SumW h M _ (List.getD (zipW ([],raw 0) (fun e _ A => accE h o.n o.J e A) o.ends o.ends A.ends) a ([],raw 0)).2
    rw [zipW_get _ _ _ _ _ _ _ _ _ e₁ e₁]
    show SumW h M _ (accT h o.n 2 E.g o.J _)
    rw [hon]
    refine (accT_ok hf hn (by norm_num) hE.g ho.Jac (hA.grad a x hx)).congr ?_
    rw [fin_split (fun j => gradV D (Y j) (J j) x.1 x.2),sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    unfold gradV
    push_cast; ring
  · intro k hk
    by_cases h₁ : k < n
    · exact ho.far ⟨k,h₁⟩
    · have := hA.far (k-n) (by omega)
      have e : j0+(n:ℤ)+((k-n:ℕ):ℤ) = j0+(k:ℤ) := by omega
      rwa [e] at this

/-- The blocks are adjacent and cover `n` rows from `j` on. -/
noncomputable def cover : List Blk → ℤ → ℕ → Bool
  | [],_,n => Nat.beq n 0
  | b::l,j,n => beqZ b.j0 j && (Nat.ble 1 b.n && (Nat.ble b.n n && cover l (FR.add j (Int.ofNat b.n)) (n-b.n)))
/-- What a block must satisfy besides its evaluation. -/
def blkOK (h : Sh) (P : Panel) (site : List ℕ) (obs : List (ℕ × Bool)) (g : Blk) : Bool :=
  segOK P ⟨g.j0,g.n,g.win,g.near,site,g.src,obs⟩ && (Nat.ble g.n (8*P.H) && (Nat.blt g.gm h.s && Nat.ble 1 g.LM))

theorem sumB_ok {S : Sh} {f : Fm} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hS : S.Fits P.S.L) (hs : Scal h S) (hF : FmFits h f P.S)
    (hP : PanelOK P M D) (hH : 0 < P.H) {e₀ : ℝ} {δ : ℕ → ℝ} (h₀ : Mem P.S M 56 e₀ P.base) (hδ : HasS P.S M δ P.steps) :
    ∀ (l : List Blk) (j : ℤ) (n : ℕ), cover l j n = true → (l.all (blkOK h P site obs)) = true → (sumB h S P (panT h f P) site obs l).ok = true →
      SumOK h P M D (shiftY P e₀ δ) (shiftJ P δ) site obs j n (sumB h S P (panT h f P) site obs l) := by
  intro l
  induction l with
  | nil =>
    intro j n hc _ _
    obtain rfl := Nat.eq_of_beq_eq_true hc
    exact sum_nil j
  | cons g l ih =>
    intro j n hc hb ok
    unfold cover at hc
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨c₁,c₂,c₃,c₄⟩ := hc
    have c₁ := beqZ_ok c₁
    have c₂ := Nat.le_of_ble_eq_true c₂
    have c₃ := Nat.le_of_ble_eq_true c₃
    rw [FR.add_eq] at c₄
    rw [List.all_cons,Bool.and_eq_true] at hb
    obtain ⟨b₁,b₂⟩ := hb
    unfold blkOK at b₁
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at b₁
    obtain ⟨d₁,d₂,d₃,d₄⟩ := b₁
    have ok' : ((blockT h S P (panT h f P) g site obs).ok && (sumB h S P (panT h f P) site obs l).ok) = true := ok
    rw [Bool.and_eq_true] at ok'
    have hn : 0 < g.n := c₂
    have hB := blockT_ok (site:=site) (obs:=obs) (g:=g) hf hnb hS hs hF (sig_le (n:=g.n)) hP (Nat.blt_eq.mp d₃) (Nat.le_of_ble_eq_true d₄) (segOK_ok hP d₁) hH
      (Nat.le_of_ble_eq_true d₂) (j:=fun i => j+((i:ℕ):ℤ)) (fun i => by
        have : (g.n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        unfold sig
        rw [c₁]; push_cast; field_simp; (try ring)) h₀ hδ ok'.1
    have hR := ih (j+g.n) (n-g.n) c₄ b₂ ok'.2
    have := accO_ok hf hn hB hR
    rwa [Nat.add_sub_cancel' c₃] at this
end
end W22
end

/- Source module: V22Seg -/
@[expose] public section

/-! **The test of a segment by packed blocks** and its soundness. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false

/-! ### Test of the stored constants -/
/-- `encN` by halving, for the kernel; `K = 0` gives plain sums. -/
noncomputable def encB (K : ℕ) (u : ℕ → ℕ) (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => u a) (fun d ih a => Nat.add (ih a) (sN (Nat.add a (Nat.pow 2 d)) fun b => Nat.shiftLeft (ih b) (Nat.mul K (Nat.pow 2 d)))) d
theorem encB_eq (K : ℕ) (u : ℕ → ℕ) : ∀ d a, encB K u d a = encN K (2^d) (fun l => u (a+l)) := by
  intro d
  induction d with
  | zero => intro a; simp [encB,encN]
  | succ d ih =>
    intro a
    have e : encB K u (d+1) a = encB K u d a+(encB K u d (a+2^d)) <<< (K*2^d) := by
      show Nat.add _ (sN _ _) = _
      rw [sN_eq]; rfl
    rw [e,ih,ih,pow_succ,mul_two,encN_split,Nat.shiftLeft_eq,mul_comm (encN K (2^d) _)]
    congr 2
    exact encN_congr fun l _ => by rw [add_assoc]
/-- Compare a constant with its lanes. -/
noncomputable def eqB (d X K L : ℕ) (u : ℕ → ℕ) : Bool := Nat.beq X (encB K (fun l => cd (Nat.blt l L) (u l) 0) d 0)
noncomputable def leB (d X L : ℕ) (u : ℕ → ℕ) : Bool := Nat.ble (encB 0 (fun l => cd (Nat.blt l L) (u l) 0) d 0) X
theorem encB_all {d L : ℕ} (hd : L ≤ 2^d) (K : ℕ) (u : ℕ → ℕ) : encB K (fun l => cd (Nat.blt l L) (u l) 0) d 0 = encN K L u := by
  rw [encB_eq]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr,encN_split]
  have h₁ : encN K r (fun s => (fun l => cd (Nat.blt (0+l) L) (u (0+l)) 0) (L+s)) = 0 := by
    unfold encN
    refine sum_eq_zero fun s _ => ?_
    have : Nat.blt (0+(L+s)) L = false := by
      cases h : Nat.blt (0+(L+s)) L
      · rfl
      · have := Nat.blt_eq.mp h; omega
    beta_reduce
    rw [this]; exact zero_mul _
  rw [h₁,mul_zero,add_zero]
  exact encN_congr fun l hl => by
    have : Nat.blt (0+l) L = true := Nat.blt_eq.mpr (by omega)
    rw [this,zero_add]; rfl
theorem eqB_ok {d X K L : ℕ} (hd : L ≤ 2^d) {u v : ℕ → ℕ} (h : eqB d X K L u = true) (hu : ∀ l < L, u l = v l) : X = encN K L v := by
  have := Nat.eq_of_beq_eq_true h
  rw [encB_all hd] at this
  rw [this]; exact encN_congr hu
theorem leB_ok {d X L : ℕ} (hd : L ≤ 2^d) {u v : ℕ → ℕ} (h : leB d X L u = true) (hu : ∀ l < L, u l = v l) : ∑ l ∈ range L, v l ≤ X := by
  have := Nat.le_of_ble_eq_true h
  rw [encB_all hd] at this
  refine le_trans (le_of_eq ?_) this
  unfold encN
  exact sum_congr rfl fun l hl => by rw [hu l (mem_range.mp hl)]; simp

def lowB (h : Sh) (l : ℕ) : Bool := Nat.ble (Nat.mod l h.E) h.D
def paB (h : Sh) (l : ℕ) : Bool := and (Nat.blt l h.E) (lowB h l)
def pbB (h : Sh) (l : ℕ) : Bool := and (and (Nat.ble h.E l) (Nat.blt l (Nat.mul h.E (Nat.succ h.nb)))) (lowB h l)
def pcB (h : Sh) (l : ℕ) : Bool := and (Nat.ble (Nat.mul h.E (Nat.succ h.nb)) l) (lowB h l)
def pqB (h : Sh) (l : ℕ) : Bool := and (Nat.ble (Nat.mul h.E (Nat.succ h.nb)) l) (Nat.beq (Nat.mod l h.E) (Nat.pred h.E))
theorem cd_iff {α : Type} {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) (x y : α) : cd b x y = if p then x else y := by
  cases b
  · rw [if_neg fun hp => by simpa using h.mpr hp]; rfl
  · rw [if_pos (h.mp rfl)]; rfl
theorem lowB_iff (h : Sh) (l : ℕ) : lowB h l = true ↔ l%h.E ≤ h.D := by unfold lowB; rw [Nat.ble_eq]; rfl
theorem paB_iff (h : Sh) (l : ℕ) : paB h l = true ↔ h.pa l := by
  show (Nat.blt l h.E && lowB h l) = true ↔ _
  rw [Bool.and_eq_true,lowB_iff,Nat.blt_eq]
theorem pbB_iff (h : Sh) (l : ℕ) : pbB h l = true ↔ h.pb l := by
  show ((Nat.ble h.E l && Nat.blt l (h.E*(h.nb+1))) && lowB h l) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_eq_true,lowB_iff,Nat.blt_eq,Nat.ble_eq,Nat.add_comm h.nb 1]
theorem pcB_iff (h : Sh) (l : ℕ) : pcB h l = true ↔ h.pc l := by
  show (Nat.ble (h.E*(h.nb+1)) l && lowB h l) = true ↔ _
  rw [Bool.and_eq_true,lowB_iff,Nat.ble_eq,Nat.add_comm h.nb 1]
theorem pqB_iff (h : Sh) (l : ℕ) : pqB h l = true ↔ (h.E*(1+h.nb) ≤ l ∧ l%h.E = h.E-1) := by
  show (Nat.ble (h.E*(h.nb+1)) l && Nat.beq (l%h.E) (h.E-1)) = true ↔ _
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.add_comm h.nb 1]

/-- All stored constants of a shape. -/
noncomputable def shT (h : Sh) (L₀ d : ℕ) : List Bool :=
  [Nat.beq h.K (h.k+1),Nat.beq h.s 48,Nat.ble 116 h.k,Nat.ble 1 h.D,Nat.beq h.E (2*h.D+1),Nat.beq h.L (h.E*(1+h.nb+h.nc)),
   Nat.beq h.KE (h.K*h.E),Nat.beq h.sc (h.K*(h.E*(h.nb+1))),h.marks.all fun m => h.marks.all fun m' => and (Nat.blt (Nat.add (h.pm m) (h.pm m')) h.nc) (Nat.beq (h.qo (Nat.add (h.pm m) (h.pm m'))) (Nat.add m m')),Nat.ble h.nb h.nc,
   h.marks.all fun m => and (Nat.blt (h.pm m) h.nb) (and (Nat.beq (h.mo (h.pm m)) m) (Nat.blt m L₀)),decide h.marks.Nodup,h.prs.all fun m => and (Nat.blt (h.pq m) h.nc) (and (Nat.beq (h.qo (h.pq m)) m) (Nat.blt m L₀)),decide h.prs.Nodup,
   Nat.ble (h.L+h.E) (2^d),
   Nat.beq h.half (2^h.k),Nat.beq h.top (2^h.K-1),
   eqB d h.O h.K h.L (fun _ => h.half),eqB d h.Oa h.K h.E (fun _ => h.half),eqB d h.Ob h.K (h.E*h.nb) (fun _ => h.half),
   Nat.beq h.Ma (2^(h.K*h.E)-1),Nat.beq h.Mb (2^(h.K*(h.E*h.nb))-1),Nat.beq h.Ml (2^(h.K*(h.E*(1+h.nb)))-1),
   eqB d h.OH h.K h.L (fun l => cd (Nat.blt l (h.E*(1+h.nb))) 0 h.half),eqB d h.O3 h.K (h.L+h.E) (fun _ => h.half),
   Nat.beq h.lim (2^(h.k-2)),Nat.beq h.lim2 (2^(h.k-1)),eqB d h.one h.K h.L (fun _ => 1),
   eqB d h.O2 h.K h.L (fun _ => h.half+2^(h.s-1)),eqB d h.msk h.K h.L (fun _ => 2^(h.K-h.s)-1),Nat.beq h.kk (h.k-h.s),
   eqB d h.low h.K h.L (fun _ => 2^h.kk-1),Nat.beq h.lw (2^h.kk-1),
   eqB d h.ka h.K h.L (fun l => cd (paB h l) h.top 0),eqB d h.kb h.K h.L (fun l => cd (pbB h l) h.top 0),eqB d h.kc h.K h.L (fun l => cd (pcB h l) h.top 0),
   eqB d h.dr h.K h.L (fun l => cd (lowB h l) 0 h.top),eqB d h.keep h.K h.L (fun l => cd (lowB h l) h.top 0),
   eqB d h.fix h.K h.L (fun l => cd (lowB h l) (h.half-2^h.kk) h.half),
   leB d h.na h.L (fun l => cd (paB h l) 1 0),leB d h.nw h.L (fun l => cd (pbB h l) 1 0),leB d h.nz h.L (fun l => cd (pcB h l) 1 0),
   leB d h.pad h.L (fun l => cd (lowB h l) 1 2),
   Nat.beq h.u (2^h.s),Nat.ble (1+h.nb+h.nc) h.cnt,Nat.beq h.full (2^(h.K*h.L)-1),eqB d h.lowk h.K h.L (fun _ => Nat.pred h.half),
   eqB d h.kq h.K h.L (fun l => cd (pqB h l) h.top 0),
   Nat.beq h.bia (2^h.k+2^(h.s-1)),Nat.beq h.tp (2^(h.K/2)-1),Nat.beq h.lim3 (2^(h.K/2+h.s-2)),Nat.beq (2*(h.K/2)) h.K]
noncomputable def allB (l : List Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and a ih) l
theorem allB_cons {a : Bool} {l : List Bool} (h : allB (a::l) = true) : a = true ∧ allB l = true := by
  have h' : (a && allB l) = true := h
  rwa [Bool.and_eq_true] at h'
theorem shT_ok {h : Sh} {L₀ d : ℕ} (ok : allB (shT h L₀ d) = true) : h.Fits L₀ := by
  unfold shT at ok
  obtain ⟨a01,ok⟩ := allB_cons ok; obtain ⟨a02,ok⟩ := allB_cons ok; obtain ⟨a03,ok⟩ := allB_cons ok; obtain ⟨a04,ok⟩ := allB_cons ok
  obtain ⟨a05,ok⟩ := allB_cons ok; obtain ⟨a06,ok⟩ := allB_cons ok; obtain ⟨a07,ok⟩ := allB_cons ok; obtain ⟨a08,ok⟩ := allB_cons ok
  obtain ⟨a09,ok⟩ := allB_cons ok; obtain ⟨a10,ok⟩ := allB_cons ok; obtain ⟨a11,ok⟩ := allB_cons ok; obtain ⟨a12,ok⟩ := allB_cons ok
  obtain ⟨a13,ok⟩ := allB_cons ok; obtain ⟨a14,ok⟩ := allB_cons ok; obtain ⟨a15,ok⟩ := allB_cons ok; obtain ⟨a16,ok⟩ := allB_cons ok
  obtain ⟨a17,ok⟩ := allB_cons ok; obtain ⟨a18,ok⟩ := allB_cons ok; obtain ⟨a19,ok⟩ := allB_cons ok; obtain ⟨a20,ok⟩ := allB_cons ok
  obtain ⟨a21,ok⟩ := allB_cons ok; obtain ⟨a22,ok⟩ := allB_cons ok; obtain ⟨a23,ok⟩ := allB_cons ok; obtain ⟨a24,ok⟩ := allB_cons ok
  obtain ⟨a25,ok⟩ := allB_cons ok; obtain ⟨a26,ok⟩ := allB_cons ok; obtain ⟨a27,ok⟩ := allB_cons ok; obtain ⟨a28,ok⟩ := allB_cons ok
  obtain ⟨a29,ok⟩ := allB_cons ok; obtain ⟨a30,ok⟩ := allB_cons ok; obtain ⟨a31,ok⟩ := allB_cons ok; obtain ⟨a32,ok⟩ := allB_cons ok
  obtain ⟨a33,ok⟩ := allB_cons ok; obtain ⟨a34,ok⟩ := allB_cons ok; obtain ⟨a35,ok⟩ := allB_cons ok; obtain ⟨a36,ok⟩ := allB_cons ok
  obtain ⟨a37,ok⟩ := allB_cons ok; obtain ⟨a38,ok⟩ := allB_cons ok; obtain ⟨a39,ok⟩ := allB_cons ok; obtain ⟨a40,ok⟩ := allB_cons ok
  obtain ⟨a41,ok⟩ := allB_cons ok; obtain ⟨a42,ok⟩ := allB_cons ok; obtain ⟨a43,ok⟩ := allB_cons ok; obtain ⟨a44,ok⟩ := allB_cons ok
  obtain ⟨a45,ok⟩ := allB_cons ok; obtain ⟨a46,ok⟩ := allB_cons ok; obtain ⟨a47,ok⟩ := allB_cons ok; obtain ⟨a48,ok⟩ := allB_cons ok
  obtain ⟨a49,ok⟩ := allB_cons ok
  obtain ⟨a50,ok⟩ := allB_cons ok
  obtain ⟨a51,ok⟩ := allB_cons ok
  obtain ⟨a52,ok⟩ := allB_cons ok
  have q : ∀ {a b : ℕ}, Nat.beq a b = true → a = b := fun h => Nat.eq_of_beq_eq_true h
  have hL := Nat.le_of_ble_eq_true a15
  have hL₁ : h.L ≤ 2^d := by omega
  have hL₂ : h.E ≤ 2^d := by omega
  have hhalf := q a16
  have htop := q a17
  have hs := q a02
  have hK := q a01
  have hEL : h.E*h.nb ≤ 2^d := by
    refine le_trans ?_ hL₁
    rw [q a06]; exact Nat.mul_le_mul_left _ (by omega)
  have t3 : ∀ {a b c d e f : ℕ}, and (Nat.blt a b) (and (Nat.beq c d) (Nat.blt e f)) = true → a < b ∧ c = d ∧ e < f := fun h => by
    rw [Bool.and_eq_true,Bool.and_eq_true] at h
    exact ⟨Nat.blt_eq.mp h.1,q h.2.1,Nat.blt_eq.mp h.2.2⟩
  refine Sh.Fits.mk (hK)
    (hs)
    (Nat.le_of_ble_eq_true a03)
    (Nat.le_of_ble_eq_true a04)
    (q a05)
    (q a06)
    (q a07)
    (q a08)
    ?_
    (Nat.le_of_ble_eq_true a10)
    (fun m hm => t3 (List.all_eq_true.mp a11 m hm))
    (of_decide_eq_true a12)
    (fun m hm => t3 (List.all_eq_true.mp a13 m hm))
    (of_decide_eq_true a14)
    (eqB_ok hL₁ a18 fun _ _ => hhalf)
    (eqB_ok hL₂ a19 fun _ _ => hhalf)
    (eqB_ok hEL a20 fun _ _ => hhalf)
    (q a21)
    (q a22)
    (q a23)
    (eqB_ok hL₁ a24 fun l _ => ?_)
    (eqB_ok hL a25 fun _ _ => hhalf)
    (htop)
    (hhalf)
    (q a26)
    (q a27)
    (eqB_ok hL₁ a28 fun _ _ => rfl)
    (eqB_ok hL₁ a29 fun _ _ => by rw [hhalf])
    (eqB_ok hL₁ a30 fun _ _ => rfl)
    (q a31)
    (eqB_ok hL₁ a32 fun _ _ => rfl)
    (q a33)
    (eqB_ok hL₁ a34 fun l _ => by rw [cd_iff (paB_iff h l),htop])
    (eqB_ok hL₁ a35 fun l _ => by rw [cd_iff (pbB_iff h l),htop])
    (eqB_ok hL₁ a36 fun l _ => by rw [cd_iff (pcB_iff h l),htop])
    (eqB_ok hL₁ a37 fun l _ => ?_)
    (eqB_ok hL₁ a38 fun l _ => by rw [cd_iff (lowB_iff h l),htop])
    (eqB_ok hL₁ a39 fun l _ => by rw [cd_iff (lowB_iff h l),hhalf])
    (leB_ok hL₁ a40 fun l _ => cd_iff (paB_iff h l) _ _)
    (leB_ok hL₁ a41 fun l _ => cd_iff (pbB_iff h l) _ _)
    (leB_ok hL₁ a42 fun l _ => cd_iff (pcB_iff h l) _ _)
    (leB_ok hL₁ a43 fun l _ => cd_iff (lowB_iff h l) _ _)
    (q a44)
    (Nat.le_of_ble_eq_true a45)
    (q a46)
    (eqB_ok hL₁ a47 fun _ _ => by rw [hhalf]; rfl)
    (eqB_ok hL₁ a48 fun l _ => by rw [cd_iff (pqB_iff h l),htop]) (q a49) (q a50) (q a51) (q a52)
  · intro m hm m' hm'
    have := List.all_eq_true.mp (List.all_eq_true.mp a09 m hm) m' hm'
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.blt_eq.mp this.1,q this.2⟩
  · rw [cd_iff (by rw [Nat.blt_eq] : Nat.blt l (h.E*(1+h.nb)) = true ↔ l < h.E*(1+h.nb)),hhalf]
  · rw [cd_iff (lowB_iff h l),htop]
    split_ifs <;> first | rfl | contradiction

/-- A nonzero stored digit at the slot `m`. -/
noncomputable def nzT (f : Fm) (S : Shape) (m : ℕ) (q : Q) : Bool :=
  and (Nat.blt q.w S.lim) (not (Nat.beq (Nat.land (Nat.shiftRight (raiseL S.F q.b) (Nat.mul f.K0 m)) f.top0) f.half0))
/-- Shapes, formats and slots fit the panel. -/
noncomputable def panB (h S : Sh) (f : Fm) (P : Panel) (d : ℕ) : Bool :=
  allB [allB (shT h P.S.L d),allB (shT S P.S.L 5),Nat.ble 1 h.nb,Nat.beq S.K h.K,Nat.beq S.k h.k,Nat.beq S.D h.D,Nat.beq S.nb 0,Nat.beq S.nc 0,
    Nat.beq f.K0 (P.S.F.k+1),Nat.beq f.top0 (2^(P.S.F.k+1)-1),Nat.beq f.half0 (2^P.S.F.k),Nat.beq f.q (56-h.s),Nat.beq f.hq (2^(P.S.F.k-f.q)),
    h.marks.all fun m => and (Nat.blt m P.S.L) (or (nzT f P.S m P.base) (or (P.steps.any fun s => nzT f P.S m s.2) (P.cells.any fun C => or (nzT f P.S m C.U) (nzT f P.S m C.tau))))]

theorem nz_on {S : Shape} {M : Marks S.L} (hS : S.Fits) {f : Fm} (hK : f.K0 = S.F.k+1) (ht : f.top0 = 2^(S.F.k+1)-1) (hh : f.half0 = 2^S.F.k)
    {m : ℕ} (hm : m < S.L) {x : ℝ} {q : Q} (hq : Mem S M 56 x q) (ok : nzT f S m q = true) : M.on m := by
  have ok' : (Nat.blt q.w S.lim && !(Nat.beq (Nat.land (Nat.shiftRight (raiseL S.F q.b) (Nat.mul f.K0 m)) f.top0) f.half0)) = true := ok
  rw [Bool.and_eq_true] at ok'
  obtain ⟨o₁,o₂⟩ := ok'
  have hl := Nat.blt_eq.mp o₁
  obtain ⟨u,v,k₀,k₁,k₂,k₃,k₄,k₅⟩ := hq.ex
  have hd : ∀ s < S.L, |u s| < 2^S.F.k := fun s hs => by
    have h₁ : (q.w:ℤ) < 2^S.F.k := by rw [hS.lim] at hl; exact_mod_cast hl
    exact ((norm1_digit hs).trans k₃).trans_lt h₁
  have e : Nat.land (Nat.shiftRight (raiseL S.F q.b) (Nat.mul f.K0 m)) f.top0 = (u m+2^S.F.k).toNat := by
    rw [raiseL_eq,hS.fmt.raised k₁ hd,hK,ht]
    exact encN_digit (u:=fun s => (u s+2^S.F.k).toNat) (fun s hs => raised_lt (hd s hs)) hm
  rw [e,hh] at o₂
  refine k₀ m fun hu => ?_
  rw [hu,zero_add] at o₂
  have : ((2:ℤ)^S.F.k).toNat = 2^S.F.k := by
    have : (2:ℤ)^S.F.k = ((2^S.F.k:ℕ):ℤ) := by push_cast; rfl
    rw [this,Int.toNat_natCast]
  rw [this] at o₂
  simp at o₂

theorem hasS_mem {S : Shape} {M : Marks S.L} : ∀ {l : List (ℤ × Q)} {δ : ℕ → ℝ}, HasS S M δ l → ∀ s ∈ l, ∃ x, Mem S M 56 x s.2
  | [],_,_,s,hs => by cases hs
  | a::l,δ,h,s,hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_,h.1⟩
    · exact hasS_mem h.2 s hs
structure PanFit (h S : Sh) (f : Fm) (P : Panel) : Prop where
  hf : h.Fits P.S.L
  hS : S.Fits P.S.L
  nb : h.nb ≠ 0
  hs : Scal h S
  hF : FmFits h f P.S
  on : ∀ (M : Marks P.S.L) (D : Data) (e₀ : ℝ) (δ : ℕ → ℝ), PanelOK P M D → Mem P.S M 56 e₀ P.base → HasS P.S M δ P.steps → ∀ m ∈ h.marks, M.on m
theorem panB_ok {h S : Sh} {f : Fm} {P : Panel} {d : ℕ} (ok : panB h S f P d = true) : PanFit h S f P := by
  unfold panB at ok
  obtain ⟨a01,ok⟩ := allB_cons ok; obtain ⟨a02,ok⟩ := allB_cons ok; obtain ⟨a03,ok⟩ := allB_cons ok; obtain ⟨a04,ok⟩ := allB_cons ok
  obtain ⟨a05,ok⟩ := allB_cons ok; obtain ⟨a06,ok⟩ := allB_cons ok; obtain ⟨a07,ok⟩ := allB_cons ok; obtain ⟨a08,ok⟩ := allB_cons ok
  obtain ⟨a09,ok⟩ := allB_cons ok; obtain ⟨a10,ok⟩ := allB_cons ok; obtain ⟨a11,ok⟩ := allB_cons ok; obtain ⟨a12,ok⟩ := allB_cons ok
  obtain ⟨a13,ok⟩ := allB_cons ok; obtain ⟨a14,ok⟩ := allB_cons ok
  have q : ∀ {a b : ℕ}, Nat.beq a b = true → a = b := fun h => Nat.eq_of_beq_eq_true h
  refine ⟨shT_ok a01,shT_ok a02,?_,⟨q a04,q a05,q a06,q a07,q a08⟩,⟨q a09,q a10,q a11,q a12,q a13⟩,?_⟩
  · have := Nat.le_of_ble_eq_true a03; omega
  · intro M D e₀ δ hP h₀ hδ m hm
    have h₁ := List.all_eq_true.mp a14 m hm
    have h₂ : (Nat.blt m P.S.L && (nzT f P.S m P.base || ((P.steps.any fun s => nzT f P.S m s.2) || P.cells.any fun C => or (nzT f P.S m C.U) (nzT f P.S m C.tau)))) = true := h₁
    rw [Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,List.any_eq_true,List.any_eq_true] at h₂
    obtain ⟨h₃,h₂⟩ := h₂
    have hm' := Nat.blt_eq.mp h₃
    rcases h₂ with h₂ | ⟨s,hs,h₂⟩ | ⟨C,hC,h₄⟩
    · exact nz_on hP.fits (q a09) (q a10) (q a11) hm' h₀ h₂
    · obtain ⟨x,hx⟩ := hasS_mem hδ s hs
      exact nz_on hP.fits (q a09) (q a10) (q a11) hm' hx h₂
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hC
    have hc := hP.cell i (by rw [←hP.len]; exact hi)
    have e : cellAt P i = P.cells[i] := by unfold cellAt; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; rfl
    rw [e] at hc
    have h₅ : (nzT f P.S m P.cells[i].U || nzT f P.S m P.cells[i].tau) = true := h₄
    rw [Bool.or_eq_true] at h₅
    rcases h₅ with h₅ | h₅
    · exact nz_on hP.fits (q a09) (q a10) (q a11) hm' hc.U h₅
    · exact nz_on hP.fits (q a09) (q a10) (q a11) hm' hc.tau h₅

/-! ### Comparison with the stored total -/
theorem fitL_ok {h : Sh} {f : Fm} {C : LayP} : ∀ {l : List W} {k n : ℕ}, fitL h f C l k n = true →
    Fam k (packs C k n) (fun m q => ∃ n', q = packAt C n' ∧ fitT h f C n' (l.getD m (raw 0)) = true) := by
  intro l
  induction l with
  | nil =>
    intro k n hk
    obtain rfl : k = 0 := Nat.eq_of_beq_eq_true hk
    exact Fam.nil
  | cons A l ih =>
    intro k n hk
    cases k with
    | zero => exact Bool.noConfusion hk
    | succ k =>
      have hk' : (fitT h f C n A && sN (restAt C n) fun n => fitL h f C l k n) = true := hk
      rw [Bool.and_eq_true,sN_eq] at hk'
      exact Fam.cons ⟨n,rfl,hk'.1⟩ (ih hk'.2)
theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) (d : α) : ∀ i (hi : i < m.length), R (l.getD i d) m[i] := by
  induction h with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons h₁ _ ih =>
    intro i hi
    cases i with
    | zero => exact h₁
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- The stored total has the right shape. -/
def lenT (P : Panel) (g : Seg) (t : Lit) : Bool :=
  Nat.beq t.site.length g.site.length && (t.site.all (fun l => Nat.beq l.length P.U) && (Nat.beq t.rem.length g.site.length &&
    (t.rem.all (fun l => Nat.beq l.length P.U) && Nat.beq t.ends.length g.obs.length)))
/-- **The test of one segment.** -/
noncomputable def segB (h S : Sh) (f : Fm) (C : LayP) (P : Panel) (g : Seg) (l : List Blk) (t : Lit) : Bool :=
  lenT P g t && (cover l g.j0 g.n && (l.all (blkOK h P g.site g.obs) && fitS h f C P (sumB h S P (panT h f P) g.site g.obs l) t))

/-! ### Converted panel as data -/
/-- Equality of converted values, tested number by number. -/
noncomputable def eqT (a b : T) : Bool := Tc a false fun X u w z r => Tc b false fun X' u' w' z' r' =>
  and (Nat.beq X X') (and (Nat.beq u u') (and (Nat.beq w w') (and (Nat.beq z z') (Nat.beq r r'))))
noncomputable def eqLs {α : Type} (f : α → α → Bool) : List α → List α → Bool :=
  List.rec (motive := fun _ => List α → Bool) (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false (fun y b _ => and (f x y) (ih b)) b)
noncomputable def eqZ (a b : ℤ) : Bool := Int.rec (motive := fun _ => Bool) (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) b)
  (fun m => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) b) a
noncomputable def eqC (a b : CellT) : Bool := and (eqT a.U b.U) (and (eqT a.tau b.tau) (and (eqLs eqT a.mu b.mu) (and (Nat.beq a.b b.b) (and (Nat.beq a.bz b.bz) (Nat.beq a.w0 b.w0)))))
noncomputable def eqK (a b : KnotT) : Bool := and (eqT a.L b.L) (eqT a.u b.u)
noncomputable def eqS (a b : ℤ × T) : Bool := and (eqZ a.1 b.1) (eqT a.2 b.2)
noncomputable def eqBo (a b : Bool) : Bool := cd a b (not b)
noncomputable def eqFC (a b : FC) : Bool := and (Nat.beq a.a b.a) (and (Nat.beq a.dv b.dv) (and (Nat.beq a.b b.b) (and (Nat.beq a.bz b.bz) (Nat.beq a.lx b.lx))))
noncomputable def eqFE (a b : FE) : Bool := and (Nat.beq a.c b.c) (and (Nat.beq a.f b.f) (and (eqBo a.e b.e) (and (Nat.beq a.a b.a) (and (Nat.beq a.dv b.dv) (Nat.beq a.lx b.lx)))))
noncomputable def eqF (a b : FarD) : Bool := and (eqBo a.ok b.ok) (and (eqLs eqFC a.cells b.cells) (eqLs eqFE a.ends b.ends))
noncomputable def eqPan (a b : PanT) : Bool := and (eqLs eqC a.cells b.cells) (and (eqLs eqK a.hi b.hi) (and (eqLs eqK a.lo b.lo) (and (eqT a.base b.base) (and (eqLs eqS a.steps b.steps) (eqF a.far b.far)))))
theorem and2 {a b : Bool} (h : and a b = true) : a = true ∧ b = true := by cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | exact absurd h (by decide)
theorem eqT_ok {a b : T} (h : eqT a b = true) : a = b := by
  cases a with
  | bad => exact absurd h (by simp [eqT,Tc])
  | mk X u w z r =>
    cases b with
    | bad => exact absurd h (by simp [eqT,Tc])
    | mk X' u' w' z' r' =>
      have h : and (Nat.beq X X') (and (Nat.beq u u') (and (Nat.beq w w') (and (Nat.beq z z') (Nat.beq r r')))) = true := h
      obtain ⟨h₁,h⟩ := and2 h; obtain ⟨h₂,h⟩ := and2 h; obtain ⟨h₃,h⟩ := and2 h; obtain ⟨h₄,h₅⟩ := and2 h
      rw [Nat.eq_of_beq_eq_true h₁,Nat.eq_of_beq_eq_true h₂,Nat.eq_of_beq_eq_true h₃,Nat.eq_of_beq_eq_true h₄,Nat.eq_of_beq_eq_true h₅]
theorem eqLs_ok {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) : ∀ a b : List α, eqLs f a b = true → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b with
    | nil => rfl
    | cons y b => exact Bool.noConfusion h
  | cons x a ih => intro b h; cases b with
    | nil => exact Bool.noConfusion h
    | cons y b =>
      have h : and (f x y) (eqLs f a b) = true := h
      rw [hf x y (and2 h).1,ih b (and2 h).2]
theorem eqZ_ok {a b : ℤ} (h : eqZ a b = true) : a = b := by
  cases a <;> cases b
  · exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
theorem eqBo_eq {a b : Bool} (h : eqBo a b = true) : a = b := by revert h; cases a <;> cases b <;> simp [eqBo,cd]
theorem eqF_ok {a b : FarD} (h : eqF a b = true) : a = b := by
  obtain ⟨o,c,e⟩ := a; obtain ⟨o',c',e'⟩ := b
  have h : and (eqBo o o') (and (eqLs eqFC c c') (eqLs eqFE e e')) = true := h
  have hc : ∀ a b : FC, eqFC a b = true → a = b := fun ⟨a,d,b,z,l⟩ ⟨a',d',b',z',l'⟩ h => by
    have h : and (Nat.beq a a') (and (Nat.beq d d') (and (Nat.beq b b') (and (Nat.beq z z') (Nat.beq l l')))) = true := h
    obtain ⟨h₁,h⟩ := and2 h; obtain ⟨h₂,h⟩ := and2 h; obtain ⟨h₃,h⟩ := and2 h; obtain ⟨h₄,h₅⟩ := and2 h
    rw [Nat.eq_of_beq_eq_true h₁,Nat.eq_of_beq_eq_true h₂,Nat.eq_of_beq_eq_true h₃,Nat.eq_of_beq_eq_true h₄,Nat.eq_of_beq_eq_true h₅]
  have he : ∀ a b : FE, eqFE a b = true → a = b := fun ⟨c,f,e,a,d,l⟩ ⟨c',f',e',a',d',l'⟩ h => by
    have h : and (Nat.beq c c') (and (Nat.beq f f') (and (eqBo e e') (and (Nat.beq a a') (and (Nat.beq d d') (Nat.beq l l'))))) = true := h
    obtain ⟨h₁,h⟩ := and2 h; obtain ⟨h₂,h⟩ := and2 h; obtain ⟨h₃,h⟩ := and2 h; obtain ⟨h₄,h⟩ := and2 h; obtain ⟨h₅,h₆⟩ := and2 h
    rw [Nat.eq_of_beq_eq_true h₁,Nat.eq_of_beq_eq_true h₂,eqBo_eq h₃,Nat.eq_of_beq_eq_true h₄,Nat.eq_of_beq_eq_true h₅,Nat.eq_of_beq_eq_true h₆]
  rw [eqBo_eq (and2 h).1,eqLs_ok hc _ _ (and2 (and2 h).2).1,eqLs_ok he _ _ (and2 (and2 h).2).2]
theorem eqPan_ok {a b : PanT} (h : eqPan a b = true) : a = b := by
  obtain ⟨c,k,l,o,s,f⟩ := a; obtain ⟨c',k',l',o',s',f'⟩ := b
  have h : and (eqLs eqC c c') (and (eqLs eqK k k') (and (eqLs eqK l l') (and (eqT o o') (and (eqLs eqS s s') (eqF f f'))))) = true := h
  obtain ⟨h₁,h⟩ := and2 h; obtain ⟨h₂,h⟩ := and2 h; obtain ⟨h₃,h⟩ := and2 h; obtain ⟨h₄,h⟩ := and2 h; obtain ⟨h₅,h₆⟩ := and2 h
  have hk : ∀ a b : KnotT, eqK a b = true → a = b := fun ⟨L,u⟩ ⟨L',u'⟩ h => by
    have h : and (eqT L L') (eqT u u') = true := h
    rw [eqT_ok (and2 h).1,eqT_ok (and2 h).2]
  have hs : ∀ a b : ℤ × T, eqS a b = true → a = b := fun ⟨L,u⟩ ⟨L',u'⟩ h => by
    have h : and (eqZ L L') (eqT u u') = true := h
    rw [eqZ_ok (and2 h).1,eqT_ok (and2 h).2]
  have hc : ∀ a b : CellT, eqC a b = true → a = b := fun ⟨U,t,m,b,z,w⟩ ⟨U',t',m',b',z',w'⟩ h => by
    have h : and (eqT U U') (and (eqT t t') (and (eqLs eqT m m') (and (Nat.beq b b') (and (Nat.beq z z') (Nat.beq w w'))))) = true := h
    obtain ⟨h₁,h⟩ := and2 h; obtain ⟨h₂,h⟩ := and2 h; obtain ⟨h₃,h⟩ := and2 h; obtain ⟨h₄,h⟩ := and2 h; obtain ⟨h₅,h₆⟩ := and2 h
    rw [eqT_ok h₁,eqT_ok h₂,eqLs_ok (fun _ _ => eqT_ok) _ _ h₃,Nat.eq_of_beq_eq_true h₄,Nat.eq_of_beq_eq_true h₅,Nat.eq_of_beq_eq_true h₆]
  rw [eqLs_ok hc _ _ h₁,eqLs_ok hk _ _ h₂,eqLs_ok hk _ _ h₃,eqT_ok h₄,eqLs_ok hs _ _ h₅,eqF_ok h₆]
/-- The test of one segment with the converted panel `N` as data. -/
noncomputable def segN (h S : Sh) (C : LayP) (P : Panel) (f : Fm) (N : PanT) (g : Seg) (l : List Blk) (t : Lit) : Bool :=
  and (lenT P g t) (and (cover l g.j0 g.n) (and (l.all (blkOK h P g.site g.obs)) (fitS h f C P (sumB h S P N g.site g.obs l) t)))
theorem segN_to {h S : Sh} {f : Fm} {C : LayP} {P : Panel} {N : PanT} {g : Seg} {l : List Blk} {t : Lit} (hN : N = panT h f P)
    (ok : segN h S C P f N g l t = true) : segB h S f C P g l t = true := by subst hN; exact ok

/-- What the later modules need of a segment: the total and the bounds of what is left out. -/
def SegGood (P : Panel) (g : Seg) (A : Total) : Prop :=
  ∀ (M : Marks P.S.L) (D : Data) (e₀ : ℝ) (δ : ℕ → ℝ), PanelOK P M D → 0 < P.H → Mem P.S M 56 e₀ P.base → HasS P.S M δ P.steps →
    TotalOK P M D (shiftY P e₀ δ) (shiftJ P δ) g 56 56 g.n A ∧ ∀ k < g.n, FarRow P D g.site g.obs (shiftY P e₀ δ (g.j0+(k:ℤ))) (shiftJ P δ (g.j0+(k:ℤ)))

theorem segB_sound {h S : Sh} {f : Fm} {C : LayP} {P : Panel} {g : Seg} {l : List Blk} {t : Lit} (hp : PanFit h S f P) (ok : segB h S f C P g l t = true) :
    SegGood P g (t.tot C P) := by
  unfold segB at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨o₁,o₂,o₃,o₄⟩ := ok
  unfold lenT at o₁
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at o₁
  obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := o₁
  have l₁ := Nat.eq_of_beq_eq_true l₁
  have l₃ := Nat.eq_of_beq_eq_true l₃
  have l₅ := Nat.eq_of_beq_eq_true l₅
  intro M D e₀ δ hP hH h₀ hδ
  have hf := hp.hf
  set A := sumB h S P (panT h f P) g.site g.obs l with hA
  have o₄' : (A.ok && (allZ (fun t s => allZ (fun q n => fitL h f C q (Nat.succ P.MT) n) t s) A.site t.site &&
    (allZ (fun t s => allZ Nat.ble t s) A.rem t.rem && allZ (fun (e : List W × W) n => (fitL h f C e.1 P.U n && fitT h f C (skip C P.U n) e.2)) A.ends t.ends))) = true := o₄
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at o₄'
  obtain ⟨p₁,p₂,p₃,p₄⟩ := o₄'
  have H := sumB_ok (site:=g.site) (obs:=g.obs) hf hp.nb hp.hS hp.hs hp.hF hP hH h₀ hδ l g.j0 g.n o₂ o₃ p₁
  have hon := hp.on M D e₀ δ hP h₀ hδ
  have fit := fun {y : ℝ} {B : W} {n : ℕ} (hB : SumW h M y B) (hn : fitT h f C n B = true) => fitT_ok hf hp.nb hp.hF hon hB hn
  have r₁ : List.Forall₂ (fun (t : List (List W)) s => List.Forall₂ (fun q n => fitL h f C q (P.MT+1) n = true) t s) A.site t.site := allZ_ok (fun _ _ h => allZ_ok (fun _ _ h => h) h) p₂
  have r₂ : List.Forall₂ (fun (t s : List ℕ) => List.Forall₂ (· ≤ ·) t s) A.rem t.rem := allZ_ok (fun _ _ h => allZ_ok (fun _ _ h => Nat.le_of_ble_eq_true h) h) p₃
  have r₃ : List.Forall₂ (fun (e : List W × W) n => fitL h f C e.1 P.U n = true ∧ fitT h f C (skip C P.U n) e.2 = true) A.ends t.ends := allZ_ok (fun _ _ h => by rwa [Bool.and_eq_true] at h) p₄
  have lsite : ∀ a (ha : a < t.site.length), t.site[a].length = P.U := fun a ha => Nat.eq_of_beq_eq_true (List.all_eq_true.mp l₂ _ (List.getElem_mem ha))
  have lrem : ∀ a (ha : a < t.rem.length), t.rem[a].length = P.U := fun a ha => Nat.eq_of_beq_eq_true (List.all_eq_true.mp l₄ _ (List.getElem_mem ha))
  refine ⟨⟨?_,?_,?_⟩,H.far⟩
  · refine ⟨(List.length_map _).trans l₁,fun a ha i hi => ?_⟩
    have ha' : a < t.site.length := by simpa [Lit.tot] using ha
    have e₁ : (t.tot C P).site[a] = t.site[a].map fun n => packs C (P.MT+1) n := List.getElem_map _
    rw [e₁]
    refine ⟨(List.length_map _).trans (lsite a ha'),fun c hc => ?_⟩
    have hc' : c < t.site[a].length := by simpa using hc
    rw [List.getElem_map]
    have h₁ := forall₂_get (forall₂_get r₁ [] a ha') [] c hc'
    refine (fitL_ok h₁).mono fun m q hm hq => ?_
    obtain ⟨n',rfl,hn'⟩ := hq
    exact fit (H.site a i hi c (by rw [←lsite a ha']; exact hc') m hm) hn'
  · refine ⟨l₃,fun a ha i hi => ⟨lrem a ha,fun c hc b β hb₀ hb hβ => ?_⟩⟩
    have hcU : c < P.U := by rw [←lrem a ha]; exact hc
    have h₁ := forall₂_get (forall₂_get r₂ [] a ha) 0 c hc
    have ha' : a < t.site.length := by rw [l₁,←l₃]; exact ha
    have hc' : c < t.site[a].length := by rw [lsite a ha']; exact hcU
    have hne : ((A.site.getD a []).getD c []).getD 0 (raw 0) ≠ W.bad := by
      obtain ⟨q,_,n',_,hn'⟩ := fam_get (fitL_ok (forall₂_get (forall₂_get r₁ [] a ha') [] c hc')) (Nat.succ_pos P.MT)
      intro hh
      rw [hh] at hn'
      exact absurd hn' (by simp [fitT,Wc])
    exact (H.rem a i hi c hcU hne b β hb₀ hb hβ).trans (by exact_mod_cast h₁)
  · refine ⟨(List.length_map _).trans l₅,fun a ha x hx => ?_⟩
    have ha' : a < t.ends.length := by simpa [Lit.tot] using ha
    have e₁ : (t.tot C P).ends[a] = (packs C P.U t.ends[a],packAt C (skip C P.U t.ends[a])) := List.getElem_map _
    rw [e₁]
    have h₁ := forall₂_get r₃ ([],raw 0) a ha'
    refine ⟨(fitL_ok h₁.1).mono fun c q hc hq => ?_,fit (H.grad a x hx) h₁.2⟩
    obtain ⟨n',rfl,hn'⟩ := hq
    exact fit (H.price a x hx c hc) hn'
end W22
end
