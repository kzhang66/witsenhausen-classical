/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.R17ColQE




/- Source module: R17ColQF -/
@[expose] public section

/-! E.17, force columns: the finishing test of a node with separate errors of the sums. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
open Real (exp)
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option exponentiation.threshold 5000

theorem sideQ_ok {l u d c E W V j : ℕ} {x₀ x₁ x₂ x₃ : ℤ}
    (h : sideQ (2097152000*l) (2097152000*u) d c E W V j x₀ x₁ x₂ x₃ = true) (hd : 0 < d)
    {F s q e e₀ e₁ e₂ e₃ : ℝ} (hs : 0 ≤ s) {L : ℕ → ℝ} (hF : 0 < F)
    (hl : (l:ℝ)/1152921504606846976 ≤ F) (hu : F ≤ (u:ℝ)/1152921504606846976)
    (h₀ : |(x₀:ℝ)-s*L 0| ≤ e₀) (h₁ : |(x₁:ℝ)-s*L 1| ≤ e₁) (h₂ : |(x₂:ℝ)-s*L 2| ≤ e₂) (h₃ : |(x₃:ℝ)-s*L 3| ≤ e₃)
    (hW : 480*e₀+80*e₁+10*e₂+e₃ ≤ W)
    (hE : q*e ≤ E) (hd' : (d:ℝ) = 960*(s*T70)*1152921504606846976) (hq : (c:ℝ)*q = 960*(s*T70))
    {a b γ : ℝ} (hm : Mom a b γ) :
    rd (claim V j) ≤ F*(mix a b γ L-e) ∧ F*(mix a b γ L+e) ≤ rd (claim V (j+1)) := by
  unfold sideQ at h
  simp only [seqN_eq] at h
  obtain ⟨t₁,t₂⟩ := cond_true h
  obtain ⟨m₁,m₂⟩ := mix_box hm L
  obtain ⟨a₀,b₀⟩ := abs_le.mp h₀
  obtain ⟨a₂,b₂⟩ := abs_le.mp h₂
  have hT : (0:ℝ) ≤ T70 := Nat.cast_nonneg _
  have hE' := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α:=ℝ) c)
  have e2n : 0 ≤ e₂ := (abs_nonneg _).trans h₂
  have k₁ : s*|L 1| ≤ |(x₁:ℝ)|+e₁ := by
    rw [←abs_of_nonneg hs,←abs_mul]
    have := abs_sub_abs_le_abs_sub (s*L 1) (x₁:ℝ)
    rw [abs_sub_comm] at this
    linarith only [this,h₁]
  have k₃ : s*|L 3| ≤ |(x₃:ℝ)|+e₃ := by
    rw [←abs_of_nonneg hs,←abs_mul]
    have := abs_sub_abs_le_abs_sub (s*L 3) (x₃:ℝ)
    rw [abs_sub_comm] at this
    linarith only [this,h₃]
  have w : ((Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 80 (zn x₁)) (zn x₃)) W) T70) (Nat.mul c E):ℕ):ℝ) =
      (80*|(x₁:ℝ)|+|(x₃:ℝ)|+W)*T70+c*E := by
    simp only [Nat.add_eq,Nat.mul_eq,zn_eq]
    push_cast
    rw [abs_cast,abs_cast]
  have hc : (c:ℝ)*(q*e) = 960*(s*T70)*e := by rw [←mul_assoc,hq]
  rw [hc] at hE'
  constructor
  · refine under_ok t₁ hd hl hu ?_ hF
    simp only [zsub_eq,zm_eq,za_eq,zmin_eq,Int.ofNat_eq_natCast]
    rw [Int.cast_sub,Int.cast_natCast,w]
    have p₂ : min (10*(x₂:ℝ)) 0-10*e₂ ≤ s*min (10*L 2) 0 := by
      rw [mul_min_of_nonneg _ _ hs,mul_zero]
      refine le_min ?_ ?_
      · linarith only [b₂,min_le_left (10*(x₂:ℝ)) 0]
      linarith only [e2n,min_le_right (10*(x₂:ℝ)) 0]
    have p : (480*(x₀:ℝ)+min (10*(x₂:ℝ)) 0)*T70-(80*|(x₁:ℝ)|+|(x₃:ℝ)|+W)*T70 ≤
        (480*(s*L 0)+s*min (10*L 2) 0-(80*(s*|L 1|)+s*|L 3|))*T70 := by
      rw [←sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [p₂,b₀,k₁,k₃,hW]) hT
    have m := mul_le_mul_of_nonneg_left m₁ (mul_nonneg hs hT)
    rw [hd']
    push_cast
    have key : (480*(x₀:ℝ)+min (10*(x₂:ℝ)) 0)*T70-((80*|(x₁:ℝ)|+|(x₃:ℝ)|+W)*T70+c*E) ≤
        960*(s*T70)*(mix a b γ L-e) := by linarith only [p,m,hE']
    have := mul_le_mul_of_nonneg_right key (by norm_num : (0:ℝ) ≤ 1152921504606846976)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · ring
    ring
  refine above_ok t₂ hd hl hu ?_ hF
  simp only [zm_eq,za_eq,zmax_eq,Int.ofNat_eq_natCast]
  rw [Int.cast_add,Int.cast_natCast,w]
  have p₂ : s*max (10*L 2) 0 ≤ max (10*(x₂:ℝ)) 0+10*e₂ := by
    rw [mul_max_of_nonneg _ _ hs,mul_zero]
    refine max_le ?_ ?_
    · linarith only [a₂,le_max_left (10*(x₂:ℝ)) 0]
    linarith only [e2n,le_max_right (10*(x₂:ℝ)) 0]
  have p : (480*(s*L 0)+s*max (10*L 2) 0+(80*(s*|L 1|)+s*|L 3|))*T70 ≤
      (480*(x₀:ℝ)+max (10*(x₂:ℝ)) 0)*T70+(80*|(x₁:ℝ)|+|(x₃:ℝ)|+W)*T70 := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [p₂,a₀,k₁,k₃,hW]) hT
  have m := mul_le_mul_of_nonneg_left m₂ (mul_nonneg hs hT)
  rw [hd']
  push_cast
  have key : 960*(s*T70)*(mix a b γ L+e) ≤
      (480*(x₀:ℝ)+max (10*(x₂:ℝ)) 0)*T70+((80*|(x₁:ℝ)|+|(x₃:ℝ)|+W)*T70+c*E) := by linarith only [p,m,hE']
  have := mul_le_mul_of_nonneg_right key (by norm_num : (0:ℝ) ≤ 1152921504606846976)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · ring
  ring

/-- `2^72*2^128`. -/
def FM : ℝ := 4722366482869645213696*340282366920938463463374607431768211456
/-- What is known of the sums at a node. -/
structure NodeQ (x : ℕ → ℤ) (y : ℕ → ℕ) (A : ℕ → ℝ) (g : ℕ) : Prop where
  a1 : |(x 1:ℝ)-FM*(scl 1*A 1)| ≤ 3*g+RHQ
  a10 : FM*(scl 10*A 10) ≤ y 10+g+RHQ
  a13 : FM*(scl 13*A 13) ≤ y 13+g+RHQ
  a11 : FM*(scl 11*A 11) ≤ y 11+100*g+RHQ
  a12 : FM*(scl 12*A 12) ≤ y 12+100*g+RHQ
  L : ∃ e : ℕ → ℝ, (∀ j < 14, |(x j:ℝ)-FM*(scl j*A j)| ≤ e j) ∧ 480*e 2+80*e 3+10*e 4+e 0 ≤ 163300*g+571*RHQ ∧
    480*e 6+80*e 7+10*e 8+e 9 ≤ 7973000*g+571*RHQ

theorem finQ_ok {l u V g T : ℕ} {x : ℕ → ℤ} {y : ℕ → ℕ} {A : ℕ → ℝ} {F τ : ℝ} (hN : NodeQ x y A g)
    (h : finQ (2097152000*l) (2097152000*u) V g (Nat.add RHQ (Nat.mul T 4722366482869645213696)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 6) (x 7) (x 8) (x 9)
      (y 10) (y 11) (y 12) (y 13) = true) (hT : qE*τ ≤ T) (hF : 0 < F)
    (hl : (l:ℝ)/1152921504606846976 ≤ F) (hu : F ≤ (u:ℝ)/1152921504606846976) : Fin4 V A F τ := by
  unfold finQ at h
  simp only [seqN_eq] at h
  obtain ⟨t₀,h⟩ := cond_true h
  obtain ⟨t₁,h⟩ := cond_true h
  obtain ⟨t₆,h⟩ := cond_true h
  obtain ⟨tL,tR⟩ := cond_true h
  obtain ⟨a₁,b₁⟩ := abs_le.mp hN.a1
  have a10 := hN.a10
  have a11 := hN.a11
  have a12 := hN.a12
  have a13 := hN.a13
  obtain ⟨e,he,eL,eR⟩ := hN.L
  obtain ⟨s₁₀,s₁₁,s₁₂,s₁₃⟩ := scl_err
  rw [s₁₀] at a10
  rw [s₁₁] at a11
  rw [s₁₂] at a12
  rw [s₁₃] at a13
  have s₁ : scl 1 = 50000000*T70 := by rw [T70_real];simp only [scl];norm_num
  rw [s₁] at a₁ b₁
  have vq : qE = 340282366920938463463374607431768211456*(16777216*T70) := rfl
  have vP : ((1834798892792057209327510094086184134055641229471095277122919208290581091295824094650792928192204719207219200000000:ℕ):ℝ) = 50000000*(4722366482869645213696*qE)*1152921504606846976 := by rw [vq,T70_real];norm_num
  have vK : ((36695977855841144186550201881723682681112824589421905542458384165811621825916481893015858563844094384144384:ℕ):ℝ) = 4722366482869645213696*qE*1152921504606846976 := by rw [vq,T70_real];norm_num
  have cT : ((Nat.add RHQ (Nat.mul T 4722366482869645213696):ℕ):ℝ) = RHQ+T*4722366482869645213696 := by simp only [Nat.add_eq,Nat.mul_eq];push_cast;ring
  have ce : ((Nat.add (Nat.mul 16777216 (Nat.add (Nat.mul 3 g) RHQ)) (Nat.mul 50000000 (Nat.add (y 10) (Nat.add g (Nat.add RHQ (Nat.mul T 4722366482869645213696))))):ℕ):ℝ) =
      16777216*(3*g+RHQ)+50000000*(y 10+(g+(RHQ+T*4722366482869645213696))) := by simp only [Nat.add_eq,Nat.mul_eq];push_cast;ring
  have cf : ∀ z c : ℕ, ((Nat.add z (Nat.add (Nat.mul c g) (Nat.add RHQ (Nat.mul T 4722366482869645213696))):ℕ):ℝ) = z+(c*g+(RHQ+T*4722366482869645213696)) := by
    intro z c;simp only [Nat.add_eq,Nat.mul_eq];push_cast;ring
  have hT' : 4722366482869645213696*(qE*τ) ≤ T*4722366482869645213696 := by linarith only [hT]
  unfold FM at a₁ b₁ a10 a11 a12 a13 he
  have wc : ∀ c d : ℕ, ((Nat.add (Nat.mul c g) (Nat.mul d RHQ):ℕ):ℝ) = c*g+d*RHQ := by intro c d;simp only [Nat.add_eq,Nat.mul_eq];push_cast;ring
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · refine under_ok t₀ (by norm_num) hl hu ?_ hF
    simp only [zsub_eq,zm_eq,Int.ofNat_eq_natCast]
    rw [Int.cast_sub,Int.cast_natCast,ce,vP]
    push_cast
    rw [vq] at hT' ⊢
    linarith only [a₁,b₁,a10,hT']
  · refine above_ok t₁ (by norm_num) hl hu ?_ hF
    simp only [za_eq,zm_eq,Int.ofNat_eq_natCast]
    rw [Int.cast_add,Int.cast_natCast,ce,vP]
    push_cast
    rw [vq] at hT' ⊢
    linarith only [a₁,b₁,a10,hT']
  · refine above_ok t₆ (by norm_num) hl hu ?_ hF
    have c1 : ((Nat.add (y 13) (Nat.add g (Nat.add RHQ (Nat.mul T 4722366482869645213696))):ℕ):ℝ) = y 13+(g+(RHQ+T*4722366482869645213696)) := by simp only [Nat.add_eq,Nat.mul_eq];push_cast;ring
    rw [Int.ofNat_eq_natCast,Int.cast_natCast,vK,c1]
    rw [vq] at hT' ⊢
    linarith only [a13,hT']
  · intro a b c hm
    rw [mul_zero,zero_add]
    refine sideQ_ok tL (by norm_num) (s:=4722366482869645213696*340282366920938463463374607431768211456*34359738368000000000000000000) (q:=4722366482869645213696*qE)
      (e:=A 11+τ) (e₀:=e 2) (e₁:=e 3) (e₂:=e 4) (e₃:=e 0) (by norm_num) (L:=fun i => A (if i = 3 then 0 else i+2)) hF hl hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm
    · have := he 2 (by norm_num);refine le_trans (le_of_eq ?_) this;congr 2;exact mul_assoc _ _ _
    · have := he 3 (by norm_num);refine le_trans (le_of_eq ?_) this;congr 2;exact mul_assoc _ _ _
    · have := he 4 (by norm_num);refine le_trans (le_of_eq ?_) this;congr 2;exact mul_assoc _ _ _
    · have := he 0 (by norm_num);refine le_trans (le_of_eq ?_) this;congr 2;exact mul_assoc _ _ _
    · rw [wc];push_cast;exact eL
    · rw [cf]
      rw [vq] at hT' ⊢
      push_cast
      linarith only [a11,hT']
    · rw [T70_real];norm_num
    rw [vq]
    push_cast
    ring
  intro a b c hm
  refine sideQ_ok tR (by norm_num) (s:=4722366482869645213696*340282366920938463463374607431768211456*1677721600000000000000000000000) (q:=4722366482869645213696*qE)
    (e:=A 12+τ) (e₀:=e 6) (e₁:=e 7) (e₂:=e 8) (e₃:=e 9) (by norm_num) (L:=fun i => A (i+6)) hF hl hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm
  · have := he 6 (by norm_num);refine le_trans (le_of_eq ?_) this;congr 2;exact mul_assoc _ _ _
  · have := he 7 (by norm_num);refine le_trans (le_of_eq ?_) this;congr 2;exact mul_assoc _ _ _
  · have := he 8 (by norm_num);refine le_trans (le_of_eq ?_) this;congr 2;exact mul_assoc _ _ _
  · have := he 9 (by norm_num);refine le_trans (le_of_eq ?_) this;congr 2;exact mul_assoc _ _ _
  · rw [wc];push_cast;exact eR
  · rw [cf]
    rw [vq] at hT' ⊢
    push_cast
    linarith only [a12,hT']
  · rw [T70_real];norm_num
  rw [vq]
  push_cast
  ring
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
end
end

/- Source module: R17ColTgt -/
@[expose] public section

/-! E.17, force columns: the interpolated sums satisfy what the finishing test needs. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
open Real (exp)
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option exponentiation.threshold 5000

/-- The interpolated sum of target `i`. -/
def SI (D : Dz) (i E m : ℕ) (p q : ℕ → ℕ) (s₁ s₀ : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.range D.len, ∑ c ∈ Finset.range m, (hQ (E*D.X l) (p c) (q c):ℝ)*((cf (D.A l) i:ℝ)*s₁ c+(cf (D.B l) i:ℝ)*s₀ c)
/-- The weight of a cell. -/
def vC (E i : ℕ) (p q : ℕ → ℕ) (c : ℕ) : ℝ := (nodX i:ℝ)/(nodX i+(q c:ℝ)*2^256/(p c*E))
def wC (E i : ℕ) (p q : ℕ → ℕ) (c : ℕ) : ℝ := (q c:ℝ)*2^256/(p c*E)/(nodX i+(q c:ℝ)*2^256/(p c*E))
def bS (E i m : ℕ) (p q : ℕ → ℕ) (f : ℕ → ℝ) : ℝ := ∑ c ∈ Finset.range m, (q c:ℝ)*(vC E i p q c*f c)

theorem bS_mono {E i m : ℕ} {p q : ℕ → ℕ} {f g : ℕ → ℝ} (h : ∀ c < m, f c ≤ g c) : bS E i m p q f ≤ bS E i m p q g := by
  refine Finset.sum_le_sum fun c hc => ?_
  have v : 0 ≤ vC E i p q c := by unfold vC;positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h c (Finset.mem_range.mp hc)) v) (Nat.cast_nonneg _)
theorem bS_add {E i m : ℕ} {p q : ℕ → ℕ} (f g : ℕ → ℝ) : bS E i m p q (fun c => f c+g c) = bS E i m p q f+bS E i m p q g := by
  unfold bS
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring
theorem bS_smul {E i m : ℕ} {p q : ℕ → ℕ} (a : ℝ) (f : ℕ → ℝ) : bS E i m p q (fun c => a*f c) = a*bS E i m p q f := by
  unfold bS
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring
theorem bS_nn {E i m : ℕ} {p q : ℕ → ℕ} {f : ℕ → ℝ} (h : ∀ c < m, 0 ≤ f c) : 0 ≤ bS E i m p q f := by
  refine Finset.sum_nonneg fun c hc => ?_
  have v : 0 ≤ vC E i p q c := by unfold vC;positivity
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg v (h c (Finset.mem_range.mp hc)))

section
variable {D : Dz} {K dl : ℕ} (hD : DesOK D K dl) {i : ℕ} (hi : i < K) {E m : ℕ} (hE : 0 < E)
  {p q : ℕ → ℕ} (hp : ∀ c < m, 0 < p c) (hq : ∀ c < m, 0 < q c)
include hD hi hE hp hq
theorem SI_err {s₁ s₀ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hs : ∀ c < m, |s₁ c| ≤ B ∧ |s₀ c| ≤ B) :
    |SI D i E m p q s₁ s₀-2^72*bS E i m p q (fun c => vC E i p q c*s₁ c+wC E i p q c*s₀ c)| ≤
      2^72*(15/2^(dl+5)*bS E i m p q (fun c => |s₁ c|+|s₀ c|))+m*(B*2^84) := by
  refine comb_sum (X:=fun l => (D.X l:ℝ)) (q:=fun c => (q c:ℝ)) (ρ:=fun c => (q c:ℝ)*2^256/(p c*E)) (v:=vC E i p q) (w:=wC E i p q)
    (h:=fun l c => (hQ (E*D.X l) (p c) (q c):ℝ)) hB ?_ (hD.amp i hi) hs (fun c _ => Nat.cast_nonneg _) ?_
  · intro l _ c hc
    exact hQ_real hE (hD.pos l) (hp c hc) (hq c hc)
  intro c hc
  have a₁ : (0:ℝ) < E := by exact_mod_cast hE
  have a₃ : (0:ℝ) < p c := by exact_mod_cast hp c hc
  have a₄ : (0:ℝ) < q c := by exact_mod_cast hq c hc
  exact hD.err i hi _ (by positivity) (s₁ c) (s₀ c)
end

theorem vC_eq {E i : ℕ} {p q : ℕ → ℕ} {c : ℕ} (hY : 0 < nodX i) (hE : 0 < E) (hp : 0 < p c) (hq : 0 < q c) {t' : ℝ}
    (ht : t' = (E:ℝ)*nodX i/2^256) : vC E i p q c = t'*p c/(t'*p c+q c) ∧ wC E i p q c = q c/(t'*p c+q c) := by
  have a₁ : (0:ℝ) < E := by exact_mod_cast hE
  have a₂ : (0:ℝ) < nodX i := by exact_mod_cast hY
  have a₃ : (0:ℝ) < p c := by exact_mod_cast hp
  have a₄ : (0:ℝ) < q c := by exact_mod_cast hq
  subst ht
  unfold vC wC
  have h2 : (0:ℝ) < 2^256 := by positivity
  generalize (2:ℝ)^256 = H at *
  constructor
  · field_simp
  field_simp

theorem bS_move {E i m : ℕ} {p q : ℕ → ℕ} {x y : ℕ → ℝ} {t t' κ B : ℝ} (hY : 0 < nodX i) (hE : 0 < E)
    (hp : ∀ c < m, Near (p c) (x c)) (hq : ∀ c < m, Near (q c) (y c)) (hx : ∀ c < m, 0 < x c) (hy : ∀ c < m, 0 < y c)
    (ht : 0 < t) (ht9 : t ≤ 9000000) (e : t' = (E:ℝ)*nodX i/2^256) (hκ : |t'-t| ≤ κ*t')
    {s₁ s₀ : ℕ → ℝ} (hs : ∀ c < m, |s₁ c| ≤ B ∧ |s₀ c| ≤ B) :
    |bS E i m p q (fun c => vC E i p q c*s₁ c+wC E i p q c*s₀ c)-
      340282366920938463463374607431768211456*∑ c ∈ Finset.range m, (W1 (t*x c) (y c)*s₁ c+W0 (t*x c) (y c)*s₀ c)| ≤
      2*κ*bS E i m p q (fun c => |s₁ c|+|s₀ c|)+m*(2306000000*B) := by
  unfold bS
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  have ht' : 0 < t' := by
    rw [e]
    have a₁ : (0:ℝ) < E := by exact_mod_cast hE
    have a₂ : (0:ℝ) < nodX i := by exact_mod_cast hY
    positivity
  have step : ∀ c ∈ Finset.range m, |(q c:ℝ)*(vC E i p q c*(vC E i p q c*s₁ c+wC E i p q c*s₀ c))-
      340282366920938463463374607431768211456*(W1 (t*x c) (y c)*s₁ c+W0 (t*x c) (y c)*s₀ c)| ≤
      2*κ*((q c:ℝ)*(vC E i p q c*(|s₁ c|+|s₀ c|)))+2306000000*B := by
    intro c hc
    have hc := Finset.mem_range.mp hc
    obtain ⟨v,w⟩ := vC_eq hY hE (hp c hc).1 (hq c hc).1 e
    rw [v,w]
    obtain ⟨b₁,b₀⟩ := hs c hc
    refine (cell_move (hp c hc) (hq c hc) (hx c hc) (hy c hc) ht ht9 ht' hκ (s₁ c) (s₀ c)).trans ?_
    linarith only [b₁,b₀]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum step).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.mul_sum]

/-- Everything for the finishing test. -/
theorem nodeQ_ok {D : Dz} {K dl : ℕ} (hD : DesOK D K dl) {i : ℕ} (hi : i < K) (hY : 0 < nodX i) {E m : ℕ} (hE : 0 < E) (hm : m ≤ 1151)
    (d₁ : 12 ≤ dl) (d₂ : dl ≤ 60) {p q : ℕ → ℕ} {x y : ℕ → ℝ} {t : ℝ}
    (hp : ∀ c < m, Near (p c) (x c)) (hq : ∀ c < m, Near (q c) (y c)) (hx : ∀ c < m, 0 < x c) (hy : ∀ c < m, 0 < y c)
    (ht : 0 < t) (ht9 : t ≤ 9000000) (hκ : |(E:ℝ)*nodX i/2^256-t| ≤ 1/2^90*((E:ℝ)*nodX i/2^256))
    {s : Bool → ℕ → ℕ → ℝ} (hs : ∀ b, ∀ j < 14, ∀ c < m, |s b j c| ≤ BIAS) (hr : ∀ b, ∀ c < m, Rel (fun j => s b j c))
    {X : ℕ → ℤ} {Y : ℕ → ℕ} {A : ℕ → ℝ} {g kk : ℕ} (hX : ∀ j < 14, (X j:ℝ) = SI D i E m p q (s true j) (s false j)) (hXY : ∀ j < 14, (X j:ℝ) ≤ Y j)
    (hk : SI D i E m p q (fun c => s true 13 c+s false 13 c) (fun c => s true 13 c+s false 13 c) ≤ kk) (hg : (kk:ℝ) ≤ g*2^dl)
    (hA : ∀ j < 14, scl j*A j = ∑ c ∈ Finset.range m, (W1 (t*x c) (y c)*s true j c+W0 (t*x c) (y c)*s false j c)) : NodeQ X Y A g := by
  have hB : (BIAS:ℝ) = 1393796574908163946345982392040522594136121 := by unfold BIAS;norm_num
  have hB0 : (0:ℝ) ≤ BIAS := Nat.cast_nonneg _
  have hRH : 1151*BIAS*(3200000000*2^72) ≤ (RHQ:ℝ) := by unfold RHQ BIAS;norm_num
  have hm' : (m:ℝ)*BIAS ≤ 1151*BIAS := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hB0
  have hmB : 0 ≤ (m:ℝ)*BIAS := mul_nonneg (Nat.cast_nonneg _) hB0
  set b : ℕ → ℝ := fun j => bS E i m p q (fun c => |s true j c|+|s false j c|) with hb
  set ε : ℝ := 15/2^(dl+5)+2*(1/2^90) with hε
  have p2 : (0:ℝ) < 2^dl := by positivity
  have p2' : (4096:ℝ) ≤ 2^dl := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) d₁
    refine le_trans (by norm_num) this
  have p2'' : (2:ℝ)^dl ≤ 2^60 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) d₂
  have eε : (15:ℝ)/2^(dl+5) = 15/32/2^dl := by rw [pow_add];field_simp;norm_num
  have ε₁ : ε*2^dl ≤ 1/2 := by
    rw [hε,eε,add_mul,div_mul_cancel₀ _ p2.ne']
    have := mul_le_mul_of_nonneg_left p2'' (by positivity : (0:ℝ) ≤ 2*(1/2^90))
    refine (add_le_add_right this _).trans (by norm_num)
  have ε₂ : (15:ℝ)/2^(dl+5) ≤ 1/8192 := by
    rw [eε,div_le_iff₀ p2]
    linarith only [p2']
  have ε0 : 0 ≤ ε := by positivity
  -- one slot
  have near : ∀ j < 14, |(X j:ℝ)-FM*(scl j*A j)| ≤ 2^72*(ε*b j)+3/4*RHQ := by
    intro j hj
    have h₁ := SI_err hD hi hE (fun c hc => (hp c hc).1) (fun c hc => (hq c hc).1) hB0 (fun c hc => ⟨hs true j hj c hc,hs false j hj c hc⟩)
    have h₂ := bS_move hY hE hp hq hx hy ht ht9 rfl hκ (fun c hc => ⟨hs true j hj c hc,hs false j hj c hc⟩)
    rw [←hX j hj] at h₁
    rw [←hA j hj] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^72)
    rw [←abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^72),←abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^72)] at h₃
    have eF : FM = 2^72*340282366920938463463374607431768211456 := by unfold FM;norm_num
    have h₄ := (abs_sub_le (X j:ℝ) (2^72*bS E i m p q (fun c => vC E i p q c*s true j c+wC E i p q c*s false j c)) (FM*(scl j*A j)))
    have e₄ : 2^72*bS E i m p q (fun c => vC E i p q c*s true j c+wC E i p q c*s false j c)-FM*(scl j*A j) =
        2^72*(bS E i m p q (fun c => vC E i p q c*s true j c+wC E i p q c*s false j c)-340282366920938463463374607431768211456*(scl j*A j)) := by rw [eF];ring
    rw [e₄] at h₄
    refine h₄.trans ((add_le_add h₁ h₃).trans ?_)
    have r : (m:ℝ)*(BIAS*2^84)+2^72*(m*(2306000000*BIAS)) ≤ 3/4*RHQ := by
      have := mul_le_mul_of_nonneg_right hm' (by positivity : (0:ℝ) ≤ 2^84+2^72*2306000000)
      have h0 : (0:ℝ) ≤ 1151*BIAS := by positivity
      have hh := hRH
      have := mul_le_mul_of_nonneg_left (by norm_num : (2:ℝ)^84+2^72*2306000000 ≤ 3/4*(3200000000*2^72)) h0
      linarith
    have e₅ : 2^72*(ε*b j) = 2^72*(15/2^(dl+5)*b j)+2^72*(2*(1/2^90)*b j) := by rw [hε];ring
    rw [e₅]
    linarith only [r]
  -- slot 13
  have b0 : ∀ j, 0 ≤ b j := fun j => bS_nn fun c _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have g13 : 2^72*(ε*b 13) ≤ g+1/100000*RHQ := by
    have hB2 : (0:ℝ) ≤ 2*BIAS := by positivity
    have q₀ : ∀ c < m, 0 ≤ s true 13 c+s false 13 c := fun c hc => add_nonneg (hr true c hc).p13 (hr false c hc).p13
    have q₁ : ∀ c < m, |s true 13 c+s false 13 c| ≤ 2*BIAS := by
      intro c hc
      refine (abs_add_le _ _).trans ?_
      linarith only [hs true 13 (by norm_num) c hc,hs false 13 (by norm_num) c hc]
    have h := SI_err hD hi hE (fun c hc => (hp c hc).1) (fun c hc => (hq c hc).1) hB2 (fun c hc => ⟨q₁ c hc,q₁ c hc⟩)
    have a₁ : bS E i m p q (fun c => vC E i p q c*(s true 13 c+s false 13 c)+wC E i p q c*(s true 13 c+s false 13 c)) = b 13 := by
      rw [hb]
      unfold bS
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc := Finset.mem_range.mp hc
      obtain ⟨v,w⟩ := vC_eq hY hE (hp c hc).1 (hq c hc).1 rfl
      have a₂ : (0:ℝ) < nodX i := by exact_mod_cast hY
      have a₁ : (0:ℝ) < E := by exact_mod_cast hE
      have a₃ : (0:ℝ) < p c := by exact_mod_cast (hp c hc).1
      have a₄ : (0:ℝ) < q c := by exact_mod_cast (hq c hc).1
      have : vC E i p q c+wC E i p q c = 1 := by
        rw [v,w,←add_div]
        exact div_self (by positivity)
      beta_reduce
      rw [abs_of_nonneg (hr true c hc).p13,abs_of_nonneg (hr false c hc).p13,←add_mul,this,one_mul]
    have a₂ : bS E i m p q (fun c => |s true 13 c+s false 13 c|+|s true 13 c+s false 13 c|) = 2*b 13 := by
      rw [hb,←bS_smul]
      unfold bS
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc := Finset.mem_range.mp hc
      beta_reduce
      rw [abs_of_nonneg (q₀ c hc),abs_of_nonneg (hr true c hc).p13,abs_of_nonneg (hr false c hc).p13]
      ring
    rw [a₁,a₂] at h
    have h := (abs_le.mp h).1
    have hb13 := b0 13
    have z₁ := mul_le_mul_of_nonneg_right ε₂ hb13
    have r : (m:ℝ)*(2*BIAS*2^84) ≤ 1/100000*RHQ/2 := by
      have := mul_le_mul_of_nonneg_right hm' (by positivity : (0:ℝ) ≤ 2*2^84)
      have h0 : (0:ℝ) ≤ 1151*BIAS := by positivity
      have hh := hRH
      have := mul_le_mul_of_nonneg_left (by norm_num : (2:ℝ)*2^84 ≤ 1/100000*(3200000000*2^72)/2) h0
      linarith
    have z₂ : 2^72*b 13 ≤ 2*(kk+1/100000*RHQ/2) := by
      have : 2^72*(15/2^(dl+5)*(2*b 13)) ≤ 2^72*(1/8192*b 13)*2 := by
        have := mul_le_mul_of_nonneg_left z₁ (by positivity : (0:ℝ) ≤ 2^72*2)
        linarith only [this]
      have p72 : 0 ≤ 2^72*b 13 := by positivity
      linarith only [h,this,r,hk,p72]
    have z₃ : 2^dl*(2^72*(ε*b 13)) ≤ 2^dl*(g+1/100000*RHQ) := by
      have n0 : 0 ≤ 2^72*b 13 := by positivity
      have := mul_le_mul_of_nonneg_right ε₁ n0
      have R0 : (0:ℝ) ≤ RHQ := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right p2' (by positivity : (0:ℝ) ≤ 1/100000*RHQ)
      linarith
    exact le_of_mul_le_mul_left z₃ p2
  have R0 : (0:ℝ) ≤ RHQ := Nat.cast_nonneg _
  have c0 : 0 ≤ 2^72*ε := by positivity
  have cmp : ∀ (j : ℕ) (a : ℝ), (∀ x, ∀ c < m, |s x j c| ≤ a*s x 13 c) → b j ≤ a*b 13 := by
    intro j a h
    rw [hb,←bS_smul]
    refine bS_mono fun c hc => ?_
    beta_reduce
    rw [abs_of_nonneg (hr true c hc).p13,abs_of_nonneg (hr false c hc).p13]
    linarith only [h true c hc,h false c hc]
  have up : ∀ (j : ℕ) (a : ℝ), 0 ≤ a → b j ≤ a*b 13 → 2^72*(ε*b j) ≤ a*(g+1/100000*RHQ) := by
    intro j a ha h
    have h₁ := mul_le_mul_of_nonneg_left h c0
    have h₂ := mul_le_mul_of_nonneg_left g13 ha
    linarith only [h₁,h₂]
  have u1 := up 1 3 (by norm_num) (cmp 1 3 fun x c hc => (hr x c hc).r1)
  have u10 := up 10 1 (by norm_num) (cmp 10 1 fun x c hc => by
    rw [abs_of_nonneg (hr x c hc).p10,one_mul];exact (hr x c hc).r10)
  have u11 := up 11 100 (by norm_num) (cmp 11 100 fun x c hc => by
    rw [abs_of_nonneg (hr x c hc).p11];exact (hr x c hc).r11)
  have u12 := up 12 100 (by norm_num) (cmp 12 100 fun x c hc => by
    rw [abs_of_nonneg (hr x c hc).p12];exact (hr x c hc).r12)
  have four : ∀ (j₀ j₁ j₂ j₃ : ℕ) (a : ℝ), 0 ≤ a →
      (∀ x, ∀ c < m, 480*|s x j₀ c|+80*|s x j₁ c|+10*|s x j₂ c|+|s x j₃ c| ≤ a*s x 13 c) →
      480*(2^72*(ε*b j₀))+80*(2^72*(ε*b j₁))+10*(2^72*(ε*b j₂))+2^72*(ε*b j₃) ≤ a*(g+1/100000*RHQ) := by
    intro j₀ j₁ j₂ j₃ a ha h
    have w : 480*b j₀+80*b j₁+10*b j₂+b j₃ ≤ a*b 13 := by
      rw [hb]
      beta_reduce
      rw [←bS_smul,←bS_smul,←bS_smul,←bS_smul,←bS_add,←bS_add,←bS_add]
      refine bS_mono fun c hc => ?_
      beta_reduce
      rw [abs_of_nonneg (hr true c hc).p13,abs_of_nonneg (hr false c hc).p13]
      linarith only [h true c hc,h false c hc]
    have h₁ := mul_le_mul_of_nonneg_left w c0
    have h₂ := mul_le_mul_of_nonneg_left g13 ha
    linarith only [h₁,h₂]
  have fL := four 2 3 4 0 163300 (by norm_num) fun x c hc => (hr x c hc).rL
  have fR := four 6 7 8 9 7973000 (by norm_num) fun x c hc => (hr x c hc).rR
  refine ⟨?_,?_,?_,?_,?_,⟨fun j => 2^72*(ε*b j)+3/4*RHQ,near,?_,?_⟩⟩
  · exact (near 1 (by norm_num)).trans (by linarith only [u1,R0])
  · linarith only [(abs_le.mp (near 10 (by norm_num))).1,hXY 10 (by norm_num),u10,R0]
  · linarith only [(abs_le.mp (near 13 (by norm_num))).1,hXY 13 (by norm_num),g13,R0]
  · linarith only [(abs_le.mp (near 11 (by norm_num))).1,hXY 11 (by norm_num),u11,R0]
  · linarith only [(abs_le.mp (near 12 (by norm_num))).1,hXY 12 (by norm_num),u12,R0]
  · beta_reduce;linarith only [fL,R0]
  beta_reduce;linarith only [fR,R0]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
end
end

/- Source module: R17ColQB -/
@[expose] public section

/-! E.17, force columns: the test with interpolation is sound. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
open Rc
open Real (exp)
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option exponentiation.threshold 5000

theorem node_rel {n i : ℕ} (h₁ : n+20 < 180) (h₂ : n+i < 180) : 0 < nodX (n+20) ∧ 0 < nodX i ∧
    |(nodX (n+20):ℝ)*nodX i/2^256-exp (tn (n+i))| ≤ 1/2^90*((nodX (n+20):ℝ)*nodX i/2^256) := by
  have ha := nodX_ok h₁
  have hb := nodX_ok (by omega : i < 180)
  have e : exp (tn (n+i)) = exp (tn (n+20))*exp (tn i) := by
    rw [←Real.exp_add];congr 1;unfold tn;push_cast;ring
  have e₁ : 1 ≤ exp (tn (n+20)) := by
    refine Real.one_le_exp ?_
    unfold tn;push_cast
    have : (0:ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have e₂ : 1/9 ≤ exp (tn i) := by
    have t : (-2:ℝ) ≤ tn i := by
      unfold tn
      have : (0:ℝ) ≤ i := Nat.cast_nonneg _
      linarith
    refine le_trans ?_ (Real.exp_le_exp.mpr t)
    rw [Real.exp_neg,one_div]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have h := Real.exp_one_lt_d9.le
    have h' := pow_le_pow_left₀ (Real.exp_pos 1).le h 2
    rw [←Real.exp_nat_mul] at h'
    refine le_trans (le_of_eq (by norm_num)) (h'.trans (by norm_num))
  rw [e]
  generalize exp (tn (n+20)) = u at *
  generalize exp (tn i) = v at *
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have a₁ : (2:ℝ)^127 ≤ nodX (n+20) := by
    have : (2:ℝ)^127 ≤ 340282366920938463463374607431768211456-268435456 := by norm_num
    linarith only [ha'.1,e₁,this]
  have b₁ : (2:ℝ)^124 ≤ nodX i := by
    have : (2:ℝ)^124 ≤ 340282366920938463463374607431768211456*(1/9)-268435456 := by norm_num
    linarith only [hb'.1,e₂,this]
  generalize (nodX (n+20)) = a at *
  generalize (nodX i) = b at *
  have a0 : (0:ℝ) < a := lt_of_lt_of_le (by positivity) a₁
  have b0 : (0:ℝ) < b := lt_of_lt_of_le (by positivity) b₁
  refine ⟨by exact_mod_cast a0,by exact_mod_cast b0,?_⟩
  have k : |(a:ℝ)*b-340282366920938463463374607431768211456*340282366920938463463374607431768211456*(u*v)| ≤ 268435456*b+268435456*(2*a) := by
    have : (a:ℝ)*b-340282366920938463463374607431768211456*340282366920938463463374607431768211456*(u*v) =
      (a-340282366920938463463374607431768211456*u)*b+340282366920938463463374607431768211456*u*(b-340282366920938463463374607431768211456*v) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos b0]
      exact mul_le_mul_of_nonneg_right ha b0.le
    have hu : 340282366920938463463374607431768211456*u ≤ 2*a := by
      have : (268435456:ℝ) ≤ 2^127 := by norm_num
      linarith only [ha'.1,a₁,this]
    have hu0 : 0 ≤ 340282366920938463463374607431768211456*u := by linarith only [e₁]
    rw [abs_mul,abs_of_nonneg hu0,mul_comm (268435456:ℝ)]
    exact mul_le_mul hu hb (abs_nonneg _) (by positivity)
  have p : (2:ℝ)^256 = 340282366920938463463374607431768211456*340282366920938463463374607431768211456 := by norm_num
  have q : (a:ℝ)*b/2^256-u*v = ((a:ℝ)*b-340282366920938463463374607431768211456*340282366920938463463374607431768211456*(u*v))/2^256 := by
    rw [p];field_simp
  rw [q,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^256),←mul_div_assoc]
  refine div_le_div_of_nonneg_right (k.trans ?_) (by positivity)
  have w₁ := mul_le_mul_of_nonneg_right a₁ b0.le
  have w₂ := mul_le_mul_of_nonneg_right b₁ a0.le
  have z₁ : (268435456:ℝ)*b ≤ 1/2^91*(2^127*b) := by
    have : (268435456:ℝ) ≤ 1/2^91*2^127 := by norm_num
    have := mul_le_mul_of_nonneg_right this b0.le
    linarith only [this]
  have z₂ : (268435456:ℝ)*(2*a) ≤ 1/2^91*(2^124*a) := by
    have : (268435456*2:ℝ) ≤ 1/2^91*2^124 := by norm_num
    have := mul_le_mul_of_nonneg_right this a0.le
    linarith only [this]
  have w₁' := mul_le_mul_of_nonneg_left w₁ (by positivity : (0:ℝ) ≤ 1/2^91)
  have w₂' := mul_le_mul_of_nonneg_left w₂ (by positivity : (0:ℝ) ≤ 1/2^91)
  have half : (1:ℝ)/2^90 = 2*(1/2^91) := by norm_num
  rw [half]
  linarith only [z₁,z₂,w₁',w₂']

section
variable {R m : ℕ} {G lo : ℤ} (hm : m ≤ 1151) (hr : ∀ i < m, ∀ x, InRange (slotZS R G (lo+(i:ℕ)) x))
  (hq : ∀ i < m, gau (ordS G (lo+(i:ℕ))).natAbs ≤ 2^129)
include hr
theorem sg_real {c : ℕ} (hc : c < m) (x : Bool) {j : ℕ} (hj : j < 14) :
    sg R G (lo+(c:ℕ)) x j = scl j*ent (siteZ R G (lo+(c:ℕ))) x j ∧ |sg R G (lo+(c:ℕ)) x j| ≤ BIAS := by
  have hG : G = 20*(lo+(c:ℤ))+ordS G (lo+(c:ℕ)) := by unfold ordS;ring
  have r := slot_real hG (hr c hc x) j hj
  change (slotZS R G (lo+(c:ℕ)) x j:ℝ) = (BIAS:ℝ)+scl j*ent (siteZ R G (lo+(c:ℕ))) x j at r
  have b := slot_size (hr c hc x j hj).1 (hr c hc x j hj).2 r
  have e : sg R G (lo+(c:ℕ)) x j = scl j*ent (siteZ R G (lo+(c:ℕ))) x j := by unfold sg;rw [r];ring
  rw [e]
  exact ⟨rfl,b⟩
theorem sg_five {c : ℕ} (hc : c < m) (x : Bool) : (slotZS R G (lo+(c:ℕ)) x 5:ℝ) = BIAS := by
  have h := (sg_real hr hc x (j:=5) (by norm_num)).1
  have z5 : scl 5 = 0 := rfl
  rw [z5,zero_mul] at h
  unfold sg at h
  linarith only [h]
include hm hq
/-- Digit differences. -/
theorem dig_diff (e : ℕ) {j : ℕ} (hj : j < 14) :
    (digF (totQ e (cellsOf R G m lo .nil)) (14+j):ℝ)-digF (totQ e (cellsOf R G m lo .nil)) 19 =
      ∑ c ∈ Finset.range m, (hQ e (pA lo c) (qA G lo c):ℝ)*sg R G (lo+(c:ℕ)) true j ∧
    (digF (totQ e (cellsOf R G m lo .nil)) j:ℝ)-digF (totQ e (cellsOf R G m lo .nil)) 5 =
      ∑ c ∈ Finset.range m, (hQ e (pA lo c) (qA G lo c):ℝ)*sg R G (lo+(c:ℕ)) false j := by
  obtain ⟨a,b⟩ := digQ hm hr hq e hj
  obtain ⟨a',b'⟩ := digQ hm hr hq e (by norm_num : 5 < 14)
  rw [a,b,b',show digF (totQ e (cellsOf R G m lo .nil)) 19 = _ from a']
  push_cast
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [sg_five hr (Finset.mem_range.mp hc)]
    unfold sg;ring
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [sg_five hr (Finset.mem_range.mp hc)]
  unfold sg;ring

variable {D : Dz} {K dl : ℕ} (hD : DesOK D K dl) {i : ℕ} (hi : i < K) (E : ℕ)
include hD hi
theorem slot_SI {W : ℕ → ℕ} (hW : ∀ j, W j = ∑ l ∈ Finset.range D.len, (digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) (14+j)*D.A l+
      digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) j*D.B l)) {j : ℕ} (hj : j < 14) :
    ((fd (W j) (i+1)+fd (W 5) 0:ℕ):ℝ)-((fd (W 5) (i+1)+fd (W j) 0:ℕ):ℝ) =
      SI D i E m (pA lo) (qA G lo) (fun c => sg R G (lo+(c:ℕ)) true j) (fun c => sg R G (lo+(c:ℕ)) false j) := by
  have lt : ∀ A i, digF A i < 2^290 := fun A i => (digF_lt A i).trans (by norm_num)
  have h₁ := comb_real hD (fun l => digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) (14+j)) (fun l => digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) j)
    (fun _ => lt _ _) (fun _ => lt _ _) hi
  have h₂ := comb_real hD (fun l => digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) (14+5)) (fun l => digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 5)
    (fun _ => lt _ _) (fun _ => lt _ _) hi
  rw [←hW j] at h₁
  rw [←hW 5] at h₂
  have e : ((fd (W j) (i+1)+fd (W 5) 0:ℕ):ℝ)-((fd (W 5) (i+1)+fd (W j) 0:ℕ):ℝ) =
      ((fd (W j) (i+1):ℝ)-fd (W j) 0)-((fd (W 5) (i+1):ℝ)-fd (W 5) 0) := by push_cast;ring
  rw [e,h₁,h₂,←Finset.sum_sub_distrib]
  unfold SI
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨a,b⟩ := dig_diff hm hr hq (E*D.X l) hj
  have : ∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*((cf (D.A l) i:ℝ)*sg R G (lo+(c:ℕ)) true j+(cf (D.B l) i:ℝ)*sg R G (lo+(c:ℕ)) false j) =
      (cf (D.A l) i:ℝ)*∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*sg R G (lo+(c:ℕ)) true j+
      (cf (D.B l) i:ℝ)*∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*sg R G (lo+(c:ℕ)) false j := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this,←a,←b]
  ring
theorem kk_SI {VK : ℕ} (hV : VK = ∑ l ∈ Finset.range D.len, (D.A l+D.B l)*((digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 27+
      digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 13)-(digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 19+digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 5))) :
    SI D i E m (pA lo) (qA G lo) (fun c => sg R G (lo+(c:ℕ)) true 13+sg R G (lo+(c:ℕ)) false 13) (fun c => sg R G (lo+(c:ℕ)) true 13+sg R G (lo+(c:ℕ)) false 13) ≤
      ((fd VK (i+1)-fd VK 0:ℕ):ℝ) := by
  set u : ℕ → ℕ := fun l => ((digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 27+
      digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 13)-(digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 19+digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 5)) with hu
  have lt : ∀ l, u l < 2^290 := by
    intro l
    refine lt_of_le_of_lt (Nat.sub_le _ _) ?_
    have a := digF_lt (totQ (E*D.X l) (cellsOf R G m lo .nil)) 27
    have b := digF_lt (totQ (E*D.X l) (cellsOf R G m lo .nil)) 13
    refine (Nat.add_lt_add a b).trans (by norm_num)
  have h := comb_real hD u u lt lt hi
  have eV : VK = ∑ l ∈ Finset.range D.len, (u l*D.A l+u l*D.B l) := by
    rw [hV]
    exact Finset.sum_congr rfl fun l _ => by rw [←Nat.mul_add,Nat.mul_comm]
  rw [←eV] at h
  have e : (fd VK (i+1):ℝ)-fd VK 0 ≤ ((fd VK (i+1)-fd VK 0:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : fd VK (i+1) ≤ fd VK (i+1)-fd VK 0+fd VK 0)
  refine le_trans (le_of_eq ?_) e
  rw [h]
  unfold SI
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨a,b⟩ := dig_diff hm hr hq (E*D.X l) (by norm_num : 13 < 14)
  have ur : (u l:ℝ) = ∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*(sg R G (lo+(c:ℕ)) true 13+sg R G (lo+(c:ℕ)) false 13) := by
    have s : ∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*(sg R G (lo+(c:ℕ)) true 13+sg R G (lo+(c:ℕ)) false 13) =
        ((digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 27:ℝ)+digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 13)-
        ((digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 19:ℝ)+digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 5) := by
      have : ∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*(sg R G (lo+(c:ℕ)) true 13+sg R G (lo+(c:ℕ)) false 13) =
        ∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*sg R G (lo+(c:ℕ)) true 13+
        ∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*sg R G (lo+(c:ℕ)) false 13 := by
        rw [←Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [this,←a,←b]
      ring
    have n0 : 0 ≤ ∑ c ∈ Finset.range m, (hQ (E*D.X l) (pA lo c) (qA G lo c):ℝ)*(sg R G (lo+(c:ℕ)) true 13+sg R G (lo+(c:ℕ)) false 13) := by
      refine Finset.sum_nonneg fun c hc => mul_nonneg (Nat.cast_nonneg _) ?_
      have hc := Finset.mem_range.mp hc
      exact add_nonneg (rel_ok (hr c hc true)).p13 (rel_ok (hr c hc false)).p13
    rw [s] at n0 ⊢
    rw [hu]
    beta_reduce
    rw [Nat.cast_sub]
    · push_cast;ring
    have : ((digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 19:ℝ)+digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 5) ≤
        ((digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 27:ℝ)+digF (totQ (E*D.X l) (cellsOf R G m lo .nil)) 13) := by linarith only [n0]
    exact_mod_cast this
  rw [ur,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring
end

/-- The test proves the block, for every tested table. -/
theorem BOK.itp {D : Dz} {K dl : ℕ} (hD : DesOK D K dl) {R G : ℕ} {lo : ℤ} {a b n₀ V k : ℕ} (h : pieceQ D K dl R G lo a b n₀ V k = true) :
    BOK R G n₀ V k := by
  unfold pieceQ at h
  obtain ⟨hc,h⟩ := cond_true h
  obtain ⟨hr,hc⟩ := cond_true hc
  obtain ⟨c₁,hc⟩ := cond_true hc
  obtain ⟨c₂,hc⟩ := cond_true hc
  obtain ⟨c₃,c₄⟩ := cond_true hc
  have c₁ := Nat.le_of_ble_eq_true c₁
  have c₂ := Nat.le_of_ble_eq_true c₂
  have c₃ := Nat.le_of_ble_eq_true c₃
  have c₄ := Nat.le_of_ble_eq_true c₄
  change n₀+20 ≤ 179 at c₂
  simp only [seqN_eq] at h
  obtain ⟨hs,h⟩ := rows_ok (κ':=fun c => nodesQ n₀ V (cX R G lo (8*a+b)) (cY R G lo) dl k (zlP (fun X => totQ (nodX (n₀+20)*X) c) D)) (fun l => by
    rw [convK_eq,mkZ_eq]
    simp only [foldQ_eq]
    rfl) h
  change rangeA R G lo (8*a+b) n₀ k = true at hr
  obtain ⟨hZ,hq⟩ := sites_ok hr
  have r₂ := (of_decide_eq_true hr).2.1
  have r₃ := (of_decide_eq_true hr).2.2.1
  set m := 8*a+b with hm
  intro i hi
  refine col_of hr ?_
  have hn : n₀+i < 180 := by omega
  obtain ⟨E0,Y0,hκ⟩ := node_rel (n:=n₀) (i:=i) (by omega) hn
  set z := zlP (fun X => totQ (nodX (n₀+20)*X) (cellsOf R G m lo .nil)) D with hz
  let W : ℕ → ℕ := fun j => comb (288*(14+j)) (288*j) z
  have hW : ∀ j, W j = ∑ l ∈ Finset.range D.len, (digF (totQ (nodX (n₀+20)*D.X l) (cellsOf R G m lo .nil)) (14+j)*D.A l+
      digF (totQ (nodX (n₀+20)*D.X l) (cellsOf R G m lo .nil)) j*D.B l) := fun j => comb_eq _ _ _ D
  have hK : combK z = _ := combK_eq _ D
  beta_reduce at hK
  unfold nodesQ at h
  simp only [seqN_eq] at h
  have t := every_ok h i hi
  unfold trgQ at t
  simp only [seqN_eq,seqZ_eq] at t
  obtain ⟨f₁,f₂⟩ := nodF_ok hn
  have he := nodX_ok hn
  refine finQ_ok (x:=fun j => zd (Nat.add (fd (W j) (Nat.succ i)) (fd (W 5) 0)) (Nat.add (fd (W 5) (Nat.succ i)) (fd (W j) 0)))
    (y:=fun j => Nat.sub (Nat.add (fd (W j) (Nat.succ i)) (fd (W 5) 0)) (Nat.add (fd (W 5) (Nat.succ i)) (fd (W j) 0)))
    (g:=Nat.succ (Nat.shiftRight (Nat.sub (fd (combK z) (Nat.succ i)) (fd (combK z) 0)) dl)) ?_ t (tailA_ok he) (front_pos _) f₁ f₂
  refine nodeQ_ok hD (by omega : i < K) Y0 E0 r₂ c₃ c₄ (kk:=Nat.sub (fd (combK z) (Nat.succ i)) (fd (combK z) 0)) (t:=exp (tn (n₀+i)))
    (x:=fun c => E (((lo+(c:ℕ):ℤ):ℝ)/50)) (y:=fun c => E ((G:ℝ)/1000-((lo+(c:ℕ):ℤ):ℝ)/50)) (p:=pA lo) (q:=qA G lo)
    (s:=fun x j c => sg R G (lo+(c:ℕ)) x j) ?_ ?_ (fun _ _ => E_pos _) (fun _ _ => E_pos _) (Real.exp_pos _) (exp_node hn) hκ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c hc
    beta_reduce
    rw [E_abs_nat]
    have := (hZ c hc).1
    exact gau_ok (by omega)
  · intro c hc
    beta_reduce
    have e := ordS_real (G:ℤ) (lo+(c:ℕ))
    rw [Int.cast_natCast] at e
    rw [e,E_abs_nat']
    exact gau_ok (hZ c hc).2
  · intro x j hj c hc
    exact (sg_real hs hc x hj).2
  · intro x c hc
    exact rel_ok (hs c hc x)
  · intro j hj
    beta_reduce
    rw [zd_real]
    exact slot_SI r₂ hs hq hD (by omega : i < K) (nodX (n₀+20)) hW hj
  · intro j _
    beta_reduce
    rw [zd_real,sub_le_iff_le_add]
    exact_mod_cast (by
      simp only [Nat.sub_eq]
      omega : Nat.add (fd (W j) (Nat.succ i)) (fd (W 5) 0) ≤ Nat.sub (Nat.add (fd (W j) (Nat.succ i)) (fd (W 5) 0)) (Nat.add (fd (W 5) (Nat.succ i)) (fd (W j) 0))+
        Nat.add (fd (W 5) (Nat.succ i)) (fd (W j) 0))
  · exact kk_SI r₂ hs hq hD (by omega : i < K) (nodX (n₀+20)) hK
  · have := (Nat.lt_div_mul_add (a:=Nat.sub (fd (combK z) (Nat.succ i)) (fd (combK z) 0)) (b:=2^dl) (by positivity)).le
    have e : (Nat.shiftRight (Nat.sub (fd (combK z) (Nat.succ i)) (fd (combK z) 0)) dl) = Nat.sub (fd (combK z) (Nat.succ i)) (fd (combK z) 0)/2^dl := Nat.shiftRight_eq_div_pow _ _
    rw [e]
    have : Nat.sub (fd (combK z) (Nat.succ i)) (fd (combK z) 0) ≤ Nat.succ (Nat.sub (fd (combK z) (Nat.succ i)) (fd (combK z) 0)/2^dl)*2^dl := by
      rw [Nat.succ_mul];exact this
    exact_mod_cast this
  intro j hj
  unfold asum
  rw [sum_span,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc := Finset.mem_range.mp hc
  beta_reduce
  rw [(sg_real hs hc true hj).1,(sg_real hs hc false hj).1]
  unfold one nul
  rw [Int.cast_natCast]
  ring
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
end
end

/- Source module: R17ColDesG -/
@[expose] public section

/-! E.17, force columns: the same table test in an order of operations that suits the kernel
(numbers with zero low bits have equal hashes there). -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option exponentiation.threshold 1000

/-- The part of the test without targets. -/
def desB (D : Dz) (K : ℕ) (g : List ℕ) : Bool :=
  cond (Nat.ble (prN (fun _ _ => 2) D) 18446744073709551616) (cond (alD (fun X P _ _ => cond (Nat.ble 1 X) (Nat.ble 1 P) false) D) (cond (decD D) (cond (gAll D g 0)
    (alD (fun _ _ A B => seqN (Nat.pow 2 (Nat.mul 384 (Nat.succ K))) fun b => cond (Nat.ble (Nat.succ A) b) (cond (Nat.ble (Nat.succ B) b)
        (every (Nat.succ K) fun i => cond (Nat.ble (fd A i) 77371252455336267181195264) (Nat.ble (fd B i) 77371252455336267181195264) false) false) false) D) false) false) false) false
/-- The `n` targets from `a` on. -/
def desC (D : Dz) (dl a n : ℕ) : Bool := ezK (ctF D) (fun _ => Int.ofNat 0) D fun e => every n fun i => tcT D e dl (Nat.add a i)
def upT (D : Dz) (dl a : ℕ) : Prop := ∀ i < a, tcT D (ezP (ctF D) (fun _ => Int.ofNat 0) D) dl i = true
theorem upT_zero (D : Dz) (dl : ℕ) : upT D dl 0 := fun i hi => absurd hi (Nat.not_lt_zero i)
theorem upT_add {D : Dz} {dl a : ℕ} (h : upT D dl a) {n : ℕ} (c : desC D dl a n = true) : upT D dl (a+n) := by
  intro i hi
  by_cases q : i < a
  · exact h i q
  unfold desC at c
  rw [ezK_eq] at c
  have := every_ok c (i-a) (by omega)
  rw [show Nat.add a (i-a) = i by change a+(i-a) = i;omega] at this
  exact this
theorem every_of {f : ℕ → Bool} : ∀ {n : ℕ}, (∀ i < n, f i = true) → every n f = true
  | 0,_ => rfl
  | n+1,h => by
    change cond (f n) (every n f) false = true
    rw [h n (Nat.lt_succ_self n),every_of fun i hi => h i (Nat.lt_succ_of_lt hi)];rfl
theorem des_okC {D : Dz} {K dl : ℕ} {g : List ℕ} (h : desB D K g = true) (c : upT D dl K) : DesOK D K dl := by
  refine des_ok (g:=g) ?_
  unfold desB at h
  obtain ⟨h₁,h⟩ := cond_true h
  obtain ⟨h₂,h⟩ := cond_true h
  obtain ⟨h₃,h⟩ := cond_true h
  obtain ⟨h₄,h⟩ := cond_true h
  unfold desT
  rw [h₁,h₂,h₃,h₄,h,ezK_eq,every_of c]
  rfl
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
end
end
