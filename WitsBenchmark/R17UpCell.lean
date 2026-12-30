/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.R17Mesh



/- Source module: R17Rate -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 8: logarithmic derivatives in the observation, and
the mesh sum over all integers below the sum over a window with heavier end terms. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {ε r s a c h x y k l β c₀ c₁ k₀ κ : ℝ} {i j m : ℕ} {f g : ℝ → ℝ} {I : Set ℝ}

/-- `f ≥ 0` with `ε f' ≤ r f` on `I`. -/
def Rate (ε : ℝ) (I : Set ℝ) (r : ℝ) (f : ℝ → ℝ) : Prop := ∀ x ∈ I, 0 ≤ f x ∧ ∃ f', HasDerivAt f f' x ∧ ε*f' ≤ r*f x

theorem Rate.mul (hf : Rate ε I r f) (hg : Rate ε I s g) : Rate ε I (r+s) (fun x => f x*g x) := by
  intro x hx
  obtain ⟨f₀,f',d₁,b₁⟩ := hf x hx
  obtain ⟨g₀,g',d₂,b₂⟩ := hg x hx
  refine ⟨mul_nonneg f₀ g₀,_,d₁.mul d₂,?_⟩
  beta_reduce
  linarith only [mul_le_mul_of_nonneg_right b₁ g₀,mul_le_mul_of_nonneg_left b₂ f₀]
theorem Rate.mono (hf : Rate ε I r f) (h : r ≤ s) : Rate ε I s f := fun x hx => by
  obtain ⟨f₀,f',d₁,b₁⟩ := hf x hx
  exact ⟨f₀,f',d₁,b₁.trans (mul_le_mul_of_nonneg_right h f₀)⟩
theorem Rate.add (hf : Rate ε I r f) (hg : Rate ε I r g) : Rate ε I r (fun x => f x+g x) := by
  intro x hx
  obtain ⟨f₀,f',d₁,b₁⟩ := hf x hx
  obtain ⟨g₀,g',d₂,b₂⟩ := hg x hx
  exact ⟨add_nonneg f₀ g₀,_,d₁.add d₂,by beta_reduce;linarith only [b₁,b₂]⟩
theorem Rate.const (ε : ℝ) (I : Set ℝ) (hc : 0 ≤ c) : Rate ε I 0 (fun _ => c) := fun x _ => ⟨hc,0,hasDerivAt_const x c,by linarith only⟩
theorem Rate.expo (ε : ℝ) (I : Set ℝ) (c : ℝ) : Rate ε I (ε*c) (fun x => Real.exp (c*x)) := fun x _ =>
  ⟨(Real.exp_pos _).le,Real.exp (c*x)*c,by simpa using ((hasDerivAt_id' x).const_mul c).exp,by linarith only⟩
theorem Rate.congr (hf : Rate ε I r f) (h : ∀ x, g x = f x) : Rate ε I r g := by
  have : g = f := funext h
  rwa [this]
theorem Rate.sub (hf : Rate ε I r f) {J : Set ℝ} (h : J ⊆ I) : Rate ε J r f := fun x hx => hf x (h hx)

theorem Rate.go (hf : Rate 1 I r f) (hh : 0 ≤ h) (hI : Set.Icc x (x+h) ⊆ I) : f (x+h) ≤ Real.exp (r*h)*f x := by
  have ha : AntitoneOn (fun z => Real.exp (-r*z)*f z) (Set.Icc x (x+h)) := by
    have hd (z : ℝ) (hz : z ∈ Set.Icc x (x+h)) : ∃ d, HasDerivAt (fun z => Real.exp (-r*z)*f z) d z ∧ d ≤ 0 := by
      obtain ⟨f₀,f',d₁,b₁⟩ := hf z (hI hz)
      have e : HasDerivAt (fun z : ℝ => Real.exp (-r*z)) (Real.exp (-r*z)*(-r)) z := by simpa using ((hasDerivAt_id' z).const_mul (-r)).exp
      refine ⟨_,e.mul d₁,?_⟩
      have := mul_le_mul_of_nonneg_left b₁ (Real.exp_pos (-r*z)).le
      linarith only [this]
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z hz;obtain ⟨d,h₁,_⟩ := hd z hz;exact h₁.continuousAt.continuousWithinAt
    · intro z hz;obtain ⟨d,h₁,_⟩ := hd z (interior_subset hz);exact h₁.differentiableAt.differentiableWithinAt
    intro z hz
    obtain ⟨d,h₁,h₂⟩ := hd z (interior_subset hz)
    rw [h₁.deriv];exact h₂
  have := ha (left_mem_Icc.mpr (by linarith only [hh])) (right_mem_Icc.mpr (by linarith only [hh])) (by linarith only [hh])
  have e : Real.exp (r*h)*f x = Real.exp (r*(x+h))*(Real.exp (-r*x)*f x) := by rw [←mul_assoc,←Real.exp_add];ring_nf
  have e' : f (x+h) = Real.exp (r*(x+h))*(Real.exp (-r*(x+h))*f (x+h)) := by rw [←mul_assoc,←Real.exp_add];ring_nf;rw [Real.exp_zero,one_mul]
  rw [e,e']
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
theorem Rate.flip (hf : Rate (-1) I r f) : Rate 1 (Neg.neg ⁻¹' I) r (fun x => f (-x)) := by
  intro x hx
  obtain ⟨f₀,f',d₁,b₁⟩ := hf (-x) hx
  refine ⟨f₀,-f',?_,by linarith only [b₁]⟩
  have := d₁.comp x (hasDerivAt_neg x)
  simpa using! this
theorem Rate.back (hf : Rate (-1) I r f) (hh : 0 ≤ h) (hI : Set.Icc (x-h) x ⊆ I) : f (x-h) ≤ Real.exp (r*h)*f x := by
  have := hf.flip.go (x:=-x) hh (fun z hz => hI ⟨by linarith only [hz.2],by linarith only [hz.1]⟩)
  rw [neg_neg,show -(-x+h) = x-h by ring] at this
  exact this

/-! ### Window -/
theorem window {T : ℤ → ℝ} {ρ₁ ρ₂ : ℝ} (hT : ∀ n, 0 ≤ T n) (sT : Summable T) (n₀ : ℤ) (N : ℕ) (hN : 0 < N)
    (r₀ : 0 ≤ ρ₁) (r₁ : ρ₁ < 1) (s₀ : 0 ≤ ρ₂) (s₁ : ρ₂ < 1) (h₁ : ∀ n ≤ n₀, T (n-1) ≤ ρ₁*T n) (h₂ : ∀ n, n₀+N-1 ≤ n → T (n+1) ≤ ρ₂*T n) :
    ∑' n, T n ≤ (∑ m ∈ Finset.range N, T (n₀+m))+ρ₁/(1-ρ₁)*T n₀+ρ₂/(1-ρ₂)*T (n₀+N-1) := by
  have a₁ (J : ℕ) : T (n₀-J) ≤ ρ₁^J*T n₀ := by
    induction J with
    | zero => simp
    | succ J ih =>
      have := h₁ (n₀-J) (by omega)
      rw [show n₀-((J+1:ℕ):ℤ) = n₀-J-1 by push_cast;ring,pow_succ]
      linarith only [this,mul_le_mul_of_nonneg_left ih r₀]
  have a₂ (J : ℕ) : T (n₀+N-1+J) ≤ ρ₂^J*T (n₀+N-1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      have := h₂ (n₀+N-1+J) (by omega)
      rw [show n₀+N-1+((J+1:ℕ):ℤ) = n₀+N-1+J+1 by push_cast;ring,pow_succ]
      linarith only [this,mul_le_mul_of_nonneg_left ih s₀]
  have key (J : ℕ) : ∑ m ∈ Finset.range (N+2*J), T (n₀-J+m) ≤ (∑ m ∈ Finset.range N, T (n₀+m))+
      (∑ m ∈ Finset.range J, ρ₁^(m+1))*T n₀+(∑ m ∈ Finset.range J, ρ₂^(m+1))*T (n₀+N-1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [show N+2*(J+1) = N+2*J+1+1 by ring,sum_range_succ,sum_range_succ',sum_range_succ (fun m => ρ₁^(m+1)),sum_range_succ (fun m => ρ₂^(m+1))]
      have e₁ : ∑ m ∈ Finset.range (N+2*J), T (n₀-((J+1:ℕ):ℤ)+((m+1:ℕ):ℤ)) = ∑ m ∈ Finset.range (N+2*J), T (n₀-J+m) :=
        sum_congr rfl fun m _ => by congr 1;push_cast;ring
      have e₂ : n₀-((J+1:ℕ):ℤ)+((0:ℕ):ℤ) = n₀-((J+1:ℕ):ℤ) := by push_cast;ring
      have e₃ : n₀-((J+1:ℕ):ℤ)+((N+2*J+1:ℕ):ℤ) = n₀+N-1+((J+1:ℕ):ℤ) := by push_cast;ring
      rw [e₁,e₂,e₃]
      linarith only [ih,a₁ (J+1),a₂ (J+1)]
  have geo (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (J : ℕ) : ∑ m ∈ Finset.range J, ρ^(m+1) ≤ ρ/(1-ρ) := by
    have p : 0 < 1-ρ := sub_pos.mpr h₁
    rw [le_div_iff₀ p]
    have : ∀ J : ℕ, (∑ m ∈ Finset.range J, ρ^(m+1))*(1-ρ) = ρ-ρ^(J+1) := by
      intro J
      induction J with
      | zero => simp
      | succ J ih => rw [sum_range_succ,add_mul,ih,pow_succ ρ (J+1)];ring
    rw [this];linarith only [pow_nonneg h₀ (J+1)]
  refine sT.tsum_le_of_sum_le fun s => ?_
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, ∀ n ∈ s, n₀-J ≤ n ∧ n < n₀+N+J := by
    refine ⟨∑ n ∈ s, (n-n₀).natAbs,fun n hn => ?_⟩
    have := single_le_sum (f:=fun n => (n-n₀).natAbs) (fun _ _ => Nat.zero_le _) hn
    (try simp only at this)
    omega
  have hs : s ⊆ (Finset.range (N+2*J)).image fun m : ℕ => n₀-J+m := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := hJ n hn
    exact Finset.mem_image.mpr ⟨(n-(n₀-J)).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hT _).trans ?_
  rw [sum_image (fun a _ b _ h => by simpa using h)]
  refine (key J).trans ?_
  have := mul_le_mul_of_nonneg_right (geo ρ₁ r₀ r₁ J) (hT n₀)
  have := mul_le_mul_of_nonneg_right (geo ρ₂ s₀ s₁ J) (hT (n₀+N-1))
  linarith only [this,mul_le_mul_of_nonneg_right (geo ρ₁ r₀ r₁ J) (hT n₀)]

/-! ### Derivatives of the one-variable constants -/
theorem half_d (c z : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (c*z)) (Real.exp (c*z)*c) z := by simpa using ((hasDerivAt_id' z).const_mul c).exp
def hA' (z : ℝ) := 0.8825*Real.exp (z/2)-0.325*Real.exp (-(z/2))
def hB' (z : ℝ) := 1.765*Real.exp (z/2)-2-3.5*Real.exp (-z)
def hD' (z : ℝ) := -(0.8825*Real.exp (-(z/2)))
theorem hA_deriv (z : ℝ) : HasDerivAt hA (hA' z) z := by
  have h := (((half_d (1/2) z).const_mul 1.765).sub_const 2).fun_add ((half_d (-(1/2)) z).const_mul 0.65)
  have e : (fun z => 1.765*Real.exp (1/2*z)-2+0.65*Real.exp (-(1/2)*z)) = hA := by funext z;unfold hA;ring_nf
  change HasDerivAt (fun z => 1.765*Real.exp (1/2*z)-2+0.65*Real.exp (-(1/2)*z)) _ z at h
  rw [e] at h
  refine HasDerivAt.congr_deriv h ?_
  unfold hA'
  ring_nf
theorem hB_deriv (z : ℝ) : HasDerivAt hB (hB' z) z := by
  have h := ((((half_d (1/2) z).const_mul 3.53).sub_const 4).fun_sub ((hasDerivAt_id' z).const_mul 2)).fun_add ((half_d (-1) z).const_mul 3.5)
  have e : (fun z => 3.53*Real.exp (1/2*z)-4-2*z+3.5*Real.exp (-1*z)) = hB := by funext z;unfold hB;ring_nf
  change HasDerivAt (fun z => 3.53*Real.exp (1/2*z)-4-2*z+3.5*Real.exp (-1*z)) _ z at h
  rw [e] at h
  refine HasDerivAt.congr_deriv h ?_
  unfold hB'
  ring_nf
theorem hD_deriv (z : ℝ) : HasDerivAt hD (hD' z) z := by
  have h := ((half_d (-(1/2)) z).const_mul 1.765).sub_const 2
  have e : (fun z => 1.765*Real.exp (-(1/2)*z)-2) = hD := by funext z;unfold hD;ring_nf
  rw [e] at h
  refine HasDerivAt.congr_deriv h ?_
  unfold hD'
  ring_nf
theorem hA'_abs (z : ℝ) : -(1.5*hA z) ≤ hA' z ∧ hA' z ≤ 1.5*hA z := by
  have h₁ := hA_up z
  have h₂ := hA_dn z
  unfold hA hA'
  constructor
  · linarith only [h₂]
  linarith only [h₁]
theorem hB'_abs (z : ℝ) : -(2*hB z)+0.96 ≤ hB' z ∧ hB' z ≤ 2*hB z-0.96 := by
  have h₁ := hB_up z
  have h₂ := hB_dn z
  unfold hB hB'
  constructor
  · linarith only [h₁]
  linarith only [h₂]

/-! ### Rates of the components -/
theorem rate_A (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (y₀ : 0 ≤ y) (k₀' : 0 ≤ k) : Rate ε I 1 (Ax k y) := by
  have h := ((Rate.const ε I y₀).mono (show (0:ℝ) ≤ 1 by norm_num)).add
    ((((Rate.const ε I (show 0 ≤ k*0.65*Real.exp (-y) by positivity)).mul (Rate.expo ε I 1))).mono (by rcases he with h|h <;> rw [h] <;> norm_num : _ ≤ (1:ℝ)))
  refine h.congr fun x => ?_
  unfold Ax hC
  rw [show -(y-x) = -y+1*x by ring,Real.exp_add];ring
theorem rate_A' (I : Set ℝ) (y₀ : 0 ≤ y) (k₀' : 0 ≤ k) : Rate (-1) I 0 (Ax k y) := by
  have h := (Rate.const (-1) I y₀).add
    ((((Rate.const (-1) I (show 0 ≤ k*0.65*Real.exp (-y) by positivity)).mul (Rate.expo (-1) I 1))).mono (by norm_num : _ ≤ (0:ℝ)))
  refine h.congr fun x => ?_
  unfold Ax hC
  rw [show -(y-x) = -y+1*x by ring,Real.exp_add];ring
theorem rate_S (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    Rate ε I 3 (Sx c₀ c₁ k₀ κ) := by
  have w₁ := ((Rate.const ε I h₀).mul (Rate.expo ε I (-k₀))).mono (s:=3) (by rcases he with h|h <;> rw [h] <;> linarith)
  have w₂ := ((Rate.const ε I h₁).mul (Rate.expo ε I κ)).mono (s:=3) (by rcases he with h|h <;> rw [h] <;> linarith)
  exact w₁.add w₂
theorem rate_BD (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (hy : 4.2 ≤ y) : Rate ε I 3 (fun x => y*hB (y-x)+hD (y-x)) := by
  intro x _
  have hd := (hasDerivAt_id' x).const_sub y
  have d₁ := ((hB_deriv (y-x)).comp x hd).const_mul y
  have d₂ := (hD_deriv (y-x)).comp x hd
  refine ⟨BD_pos hy _,_,d₁.add d₂,?_⟩
  obtain ⟨b₁,b₂⟩ := hB'_abs (y-x)
  have b₃ := hD_hB (y-x)
  have b₄ := hB_low (y-x)
  have y₀ : 0 ≤ y := by linarith only [hy]
  have b₅ := mul_le_mul_of_nonneg_left b₁ y₀
  have b₆ := mul_le_mul_of_nonneg_left b₂ y₀
  have b₇ : hD' (y-x) = -(1/2)*(hD (y-x)+2) := by unfold hD hD';ring
  have b₈ : 4.2*hB (y-x) ≤ y*hB (y-x) := mul_le_mul_of_nonneg_right hy (by linarith only [b₄])
  have b₉ : -2 ≤ hD (y-x) := by unfold hD;linarith only [Real.exp_pos (-((y-x)/2))]
  beta_reduce
  rcases he with h|h <;> rw [h]
  · linarith only [b₅,b₃,b₄,b₇,b₈,hy]
  linarith only [b₆,b₃,b₄,b₇,b₈,b₉,hy]
theorem rate_G (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    Rate ε I 3 (fun x => Gx k y (Sx c₀ c₁ k₀ κ x) x) := by
  have h := ((Rate.const ε I k₀').mul ((rate_S he I h₀ h₁ a₀ a₁ b₀ b₁).add (rate_BD he I hy))).mono (s:=3) (by norm_num)
  refine h.congr fun x => ?_
  unfold Gx;ring
theorem rate_H (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (k₀' : 0 ≤ k) : Rate ε I 1.5 (Hx k) := by
  intro x _
  refine ⟨Hx_nonneg k₀' x,_,(hA_deriv x).const_mul k,?_⟩
  obtain ⟨b₁,b₂⟩ := hA'_abs x
  have b₁ := mul_le_mul_of_nonneg_left b₁ k₀'
  have b₂ := mul_le_mul_of_nonneg_left b₂ k₀'
  unfold Hx
  rcases he with h|h <;> rw [h] <;> linarith only [b₁,b₂]
theorem rate_nd (ε c : ℝ) (hI : ∀ x ∈ I, -(ε*x) ≤ c) : Rate ε I c nd := fun x hx =>
  ⟨(nd_pos x).le,_,nd_deriv x,by have := mul_le_mul_of_nonneg_right (hI x hx) (nd_pos x).le;linarith only [this]⟩
theorem rate_M (ε c : ℝ) (i j : ℕ) (hI : ∀ x ∈ I, ε*(y*slope i j (β+y*x-y^2/2)) ≤ c) : Rate ε I c (fun x => mono i j (β+y*x-y^2/2)) := by
  intro x hx
  have h := ((((hasDerivAt_id' x).const_mul y).const_add β).sub_const (y^2/2))
  have h' := (mono_deriv i j (β+y*x-y^2/2)).comp x h
  refine ⟨(mono_pos _ _ _).le,_,h',?_⟩
  have := mul_le_mul_of_nonneg_right (hI x hx) (mono_pos i j (β+y*x-y^2/2)).le
  linarith only [this]

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17UpSum -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 9: the paid amount below a finite sum over the
knots `x = y/2+0.4 n/y`; the log odds at the knot `n` are `β+0.4 n`, whatever the gap `y`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v ε r s a c h x y k l β c₀ c₁ k₀ κ t : ℝ} {i j m : ℕ} {f g : ℝ → ℝ} {I : Set ℝ}

/-- The knot. -/
def kx (y : ℝ) (n : ℤ) : ℝ := y/2+0.4*n/y
theorem kx_eq (y : ℝ) (n : ℤ) : (n:ℝ)*(0.4/y)+y/2 = kx y n := by unfold kx;ring
theorem kx_t (hy : 0 < y) (n : ℤ) : β+y*kx y n-y^2/2 = β+0.4*n := by unfold kx;field_simp;(try ring)

/-- The five terms of the square at one observation. -/
def five (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y x t : ℝ) : ℝ :=
  Ax k y x^2*mono 2 0 t+2*Ax k y x*Gx k y (Sx c₀ c₁ k₀ κ x) x*mono 2 1 t+Gx k y (Sx c₀ c₁ k₀ κ x) x^2*mono 2 2 t+
    2*Ax k y x*Hx k x*((1-l)*mono 1 (m+1) t+l*mono 1 (m+2) t)+
    2*Gx k y (Sx c₀ c₁ k₀ κ x) x*Hx k x*((1-l)*mono 1 (m+2) t+l*mono 1 (m+3) t)
theorem five_eq (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y x t : ℝ) :
    five k l c₀ c₁ k₀ κ m y x t = Sq (Ax k y x) (Gx k y (Sx c₀ c₁ k₀ κ x) x) (Hx k x) (1-sig t) (qm m l (1-sig t)) := by
  unfold five Sq qm mono;ring

theorem sig_small (h : t ≤ -8) : sig t ≤ 0.00034 := by
  have h₁ : sig t ≤ Real.exp t := by
    unfold sig
    rw [inv_le_comm₀ (by positivity) (Real.exp_pos _),←Real.exp_neg]
    linarith only
  have h₂ : Real.exp (-(16*0.5)) ≤ 0.00034 := by
    have := big_exp (z:=1.6487) (M:=0.00034) (L:=0.5) 16 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    exact_mod_cast this
  exact h₁.trans ((Real.exp_le_exp.mpr (by linarith only [h])).trans h₂)
theorem sig_big (h : 3 ≤ t) : 0.952 ≤ sig t := by
  have h₂ : Real.exp (-(8*0.375)) ≤ 0.05 := by
    have := big_exp (z:=1.4549) (M:=0.05) (L:=0.375) 8 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h₁ : Real.exp (-t) ≤ 0.05 := (Real.exp_le_exp.mpr (by linarith only [h])).trans h₂
  unfold sig
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  norm_num at h₁ ⊢
  linarith only [h₁]

/-- To the left the terms fall by the factor `e^{-0.055}` a step. -/
theorem rate_left (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) {X : ℝ} (hX : X ≤ 0.86*y-4.5) (hI : ∀ x ∈ I, x ≤ X) (ht : ∀ x ∈ I, β+y*x-y^2/2 ≤ -8) :
    Rate (-1) I (-(0.1375*y)) (fun x => five k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have A := rate_A' (y:=y) I y₀ k₀'
  have G := rate_G (.inr rfl) I hy k₀' h₀ h₁ a₀ a₁ b₀ b₁
  have H := rate_H (.inr rfl) I k₀'
  have n := rate_nd (I:=I) (-1) X (fun x hx => by linarith only [hI x hx])
  have M (i j : ℕ) (hi : 1 ≤ i) (hij : i+j ≤ 7) : Rate (-1) I (-(0.9976*(i*y))) (fun x => mono i j (β+y*x-y^2/2)) := by
    refine rate_M _ _ i j fun x hx => ?_
    have s := sig_small (ht x hx)
    have : (0.9976:ℝ)*i ≤ slope i j (β+y*x-y^2/2) := by
      unfold slope
      have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
      have h₂ : (i:ℝ)+j ≤ 7 := by exact_mod_cast hij
      nlinarith only [h₁,h₂,s,sig_pos (β+y*x-y^2/2)]
    linarith only [mul_le_mul_of_nonneg_left this y₀]
  have cc (c : ℝ) (hc : 0 ≤ c) := Rate.const (-1) I hc
  have t₁ := ((A.mul A).mul (M 2 0 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have t₂ := (((cc 2 zero_le_two).mul (A.mul G)).mul (M 2 1 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have t₃ := ((G.mul G).mul (M 2 2 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have R (j : ℕ) (hj : j ≤ 5) := ((cc (1-l) (sub_nonneg.mpr l₁)).mul (M 1 j le_rfl (by omega))).add ((cc l l₀).mul (M 1 (j+1) le_rfl (by omega)))
  have t₄ := (((cc 2 zero_le_two).mul (A.mul H)).mul (R (m+1) (by omega))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have t₅ := (((cc 2 zero_le_two).mul (G.mul H)).mul (R (m+2) (by omega))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have := (((((t₁.add t₂).add t₃).add t₄).add t₅).mul n).mono (s:=-(0.1375*y)) (by linarith only)
  refine this.congr fun x => ?_
  unfold five;ring

/-- To the right by the factor `e^{-0.4/y}`. -/
theorem rate_right (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (hI : ∀ x ∈ I, 7 ≤ x) (ht : ∀ x ∈ I, 3 ≤ β+y*x-y^2/2) :
    Rate 1 I (-1) (fun x => five k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have A := rate_A (y:=y) (.inl rfl) I y₀ k₀'
  have G := rate_G (.inl rfl) I hy k₀' h₀ h₁ a₀ a₁ b₀ b₁
  have H := rate_H (.inl rfl) I k₀'
  have n := rate_nd (I:=I) 1 (-7) (fun x hx => by linarith only [hI x hx])
  have M₀ : Rate 1 I 2 (fun x => mono 2 0 (β+y*x-y^2/2)) := by
    refine rate_M _ _ 2 0 fun x hx => ?_
    have s := sig_big (ht x hx)
    have h₁ : slope 2 0 (β+y*x-y^2/2) ≤ 0.096 := by unfold slope;push_cast;linarith only [s]
    have h₂ := mul_le_mul_of_nonneg_left h₁ y₀
    linarith only [h₂,hy']
  have M (i j : ℕ) (hi : i ≤ 2) (hj : 1 ≤ j) : Rate 1 I 0 (fun x => mono i j (β+y*x-y^2/2)) := by
    refine rate_M _ _ i j fun x hx => ?_
    have s := sig_big (ht x hx)
    have : slope i j (β+y*x-y^2/2) ≤ 0 := by
      unfold slope
      have h₁ : (i:ℝ) ≤ 2 := by exact_mod_cast hi
      have h₂ : (1:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith only [h₁,h₂,s,sig_lt (β+y*x-y^2/2)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos y₀ this]
  have cc (c : ℝ) (hc : 0 ≤ c) := Rate.const 1 I hc
  have t₁ := ((A.mul A).mul M₀).mono (s:=6) (by norm_num)
  have t₂ := (((cc 2 zero_le_two).mul (A.mul G)).mul (M 2 1 le_rfl le_rfl)).mono (s:=6) (by norm_num)
  have t₃ := ((G.mul G).mul (M 2 2 le_rfl (by norm_num))).mono (s:=6) (by norm_num)
  have R (j : ℕ) (hj : 1 ≤ j) := ((cc (1-l) (sub_nonneg.mpr l₁)).mul (M 1 j (by norm_num) hj)).add ((cc l l₀).mul (M 1 (j+1) (by norm_num) (by omega)))
  have t₄ := (((cc 2 zero_le_two).mul (A.mul H)).mul (R (m+1) (by omega))).mono (s:=6) (by norm_num)
  have t₅ := (((cc 2 zero_le_two).mul (G.mul H)).mul (R (m+2) (by omega))).mono (s:=6) (by norm_num)
  have := (((((t₁.add t₂).add t₃).add t₄).add t₅).mul n).mono (s:=-1) (by norm_num)
  refine this.congr fun x => ?_
  unfold five;ring

/-- One term of the mesh sum. -/
def Tm (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y β : ℝ) (n : ℤ) : ℝ :=
  0.4/y*nd (kx y n)*five k l c₀ c₁ k₀ κ m y (kx y n) (β+0.4*n)

theorem up_sum (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hk' : k ≤ 0.0103) (hy : 4.2 ≤ y) (hy' : y ≤ 12.1)
    (hr : r ≤ Real.exp β) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3)
    (hS : ∀ x, 0 ≤ x → x ≤ y+1.65 → (m+l)*hiA x-y*loB x ≤ Sx c₀ c₁ k₀ κ x)
    (n₀ : ℤ) (N : ℕ) (hN : 0 < N) (e₁ : β+0.4*n₀ ≤ -8) (e₂ : kx y n₀ ≤ 0.86*y-4.5)
    (e₃ : 3 ≤ β+0.4*(n₀+N-1:ℤ)) (e₄ : 7 ≤ kx y (n₀+N-1)) :
    halfPaid Φ ≤ (∑ j ∈ Finset.range N, Tm k l c₀ c₁ k₀ κ m y β (n₀+j))+18*Tm k l c₀ c₁ k₀ κ m y β n₀+30*Tm k l c₀ c₁ k₀ κ m y β (n₀+N-1)+
      k^2*0.98366+farB y+(4.4e-11+4.95e-8*((k*c₀)^2+(k*c₁)^2)) := by
  have k₀' : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have y₀ : 0 < y := by linarith only [hy]
  obtain ⟨i,s,e⟩ := mesh_Sq (k₀:=k₀) (κ:=κ) (m:=m) hy hy' k₀' hk' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ β (q:=fun x => 1-sig (β+y*x-y^2/2)) (fun _ => rfl) (y/2)
    (f:=fun x => five k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)) (fun x => five_eq _ _ _ _ _ _ _ _ _ _)
  have p := half_up (m:=m) (S:=Sx c₀ c₁ k₀ κ) (q:=fun x => 1-sig (β+y*x-y^2/2)) h v₀ hv hk hy hr l₀ l₁ (fun x => Sx_nonneg h₀ h₁ x) hS (fun _ => rfl)
    (i.congr (.of_forall fun x => by simp only [five_eq]))
  have eI : ∫ x, Sq (Ax k y x) (Gx k y (Sx c₀ c₁ k₀ κ x) x) (Hx k x) (1-sig (β+y*x-y^2/2)) (qm m l (1-sig (β+y*x-y^2/2)))*nd x =
      ∫ x, five k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x := integral_congr_ae (.of_forall fun x => by simp only [five_eq])
  rw [eI] at p
  simp only [kx_eq] at s e
  have hh : 0 ≤ 0.4/y := by positivity
  have hs (n : ℤ) : kx y (n+1) = kx y n+0.4/y := by unfold kx;push_cast;ring
  have hs' (n : ℤ) : kx y (n-1) = kx y n-0.4/y := by unfold kx;push_cast;ring
  have mo {a b : ℤ} (hab : a ≤ b) : kx y a ≤ kx y b := by
    unfold kx
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have tx {x x' : ℝ} (hx : x ≤ x') : β+y*x-y^2/2 ≤ β+y*x'-y^2/2 := by linarith only [mul_le_mul_of_nonneg_left hx y₀.le]
  have hnn (n : ℤ) : 0 ≤ five k l c₀ c₁ k₀ κ m y (kx y n) (β+y*kx y n-y^2/2)*nd (kx y n) := by
    refine mul_nonneg ?_ (nd_pos _).le
    rw [five_eq]
    have q₀ := (sig_co (β+y*kx y n-y^2/2)).le
    have q₁ : 1-sig (β+y*kx y n-y^2/2) ≤ 1 := by linarith only [sig_pos (β+y*kx y n-y^2/2)]
    exact Sq_nonneg (Ax_nonneg k₀' y₀.le _) (Gx_nonneg k₀' hy (Sx_nonneg h₀ h₁ _) _) (Hx_nonneg k₀' _) q₀ q₁ (qm_range l₀ l₁ q₀ q₁).1
  have L := rate_left (I:=Set.Iic (kx y n₀)) (m:=m) (β:=β) hy k₀' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ e₂ (fun x hx => hx) (fun x hx => (tx hx).trans (by rw [kx_t y₀];exact e₁))
  have R := rate_right (I:=Set.Ici (kx y (n₀+N-1))) (m:=m) (β:=β) hy hy' k₀' h₀ h₁ l₀ l₁ a₀ a₁ b₀ b₁ (fun x hx => e₄.trans hx) (fun x hx => le_trans (by rw [kx_t y₀];exact e₃) (tx hx))
  have ex₁ : Real.exp (-(0.1375*y)*(0.4/y)) ≤ 0.947 := by
    rw [show -(0.1375*y)*(0.4/y) = -0.055 by field_simp;(try norm_num);(try ring)]
    have h : (1.056:ℝ) ≤ Real.exp 0.055 := by pexp
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h
  have ex₂ : Real.exp (-1*(0.4/y)) ≤ 0.9677 := by
    have h : (1.0335:ℝ) ≤ Real.exp 0.033 := by pexp
    have h' : 0.033 ≤ 0.4/y := by rw [le_div_iff₀ y₀];linarith only [hy']
    refine (Real.exp_le_exp.mpr (show -1*(0.4/y) ≤ -0.033 by linarith only [h'])).trans ?_
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h
  have W := window hnn s n₀ N hN (ρ₁:=0.947) (ρ₂:=0.9677) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n hn => by
      rw [hs']
      refine (L.back hh (fun z hz => hz.2.trans (mo hn))).trans ?_
      exact mul_le_mul_of_nonneg_right ex₁ (hnn n))
    (fun n hn => by
      rw [hs]
      refine (R.go hh (fun z hz => (mo hn).trans hz.1)).trans ?_
      exact mul_le_mul_of_nonneg_right ex₂ (hnn n))
  have eT (n : ℤ) : Tm k l c₀ c₁ k₀ κ m y β n = 0.4/y*(five k l c₀ c₁ k₀ κ m y (kx y n) (β+y*kx y n-y^2/2)*nd (kx y n)) := by
    rw [kx_t y₀];unfold Tm;ring
  simp only [eT]
  rw [←mul_sum]
  have W' := mul_le_mul_of_nonneg_left W hh
  have w₁ := mul_le_mul_of_nonneg_right (show (0.947:ℝ)/(1-0.947) ≤ 18 by norm_num) (hnn n₀)
  have w₂ := mul_le_mul_of_nonneg_right (show (0.9677:ℝ)/(1-0.9677) ≤ 30 by norm_num) (hnn (n₀+N-1))
  have w₁ := mul_le_mul_of_nonneg_left w₁ hh
  have w₂ := mul_le_mul_of_nonneg_left w₂ hh
  have e' := (abs_le.mp e).1
  linarith only [p,W',w₁,w₂,e']

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17LoA -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 1: the paid amount at one observation above an
analytic function, at the exact gap `y`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v k y r β x S s q l c : ℝ} {m : ℕ}

theorem loB_low (x : ℝ) : -(1/2) ≤ loB x := by
  unfold loB
  refine le_min (by linarith only [sq_nonneg (max (x-1/4) 0)]) ?_
  linarith only [Real.add_one_le_exp (-x/2-1/8)]

/-- Far term of the near pair. -/
def Zf (x : ℝ) : ℝ := 0.0315*Real.exp (-4*x)
theorem Zf_pos (x : ℝ) : 0 < Zf x := by unfold Zf;positivity
theorem Zf_far (hy : 0 ≤ y) (hy' : y ≤ 12.1) (hx : 0 ≤ x) : 8*cab y*Real.exp (-4.2*(x+1.65))/0.9949 ≤ Zf x := by
  have h₁ : Real.exp (-(24*0.28875)) ≤ 0.000979 := by
    have := big_exp (z:=1.33475) (M:=0.000979) (L:=0.28875) 24 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h₂ : Real.exp (-4.2*(x+1.65)) ≤ Real.exp (-(24*0.28875))*Real.exp (-4*x) := by
    rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [hx])
  have h₃ : cab y ≤ 4.0001 := by unfold cab;have : (y+0.5)/4.2 ≤ 3.0001 := (by rw [div_le_iff₀ (by norm_num)];norm_num;linarith only [hy']);linarith only [this]
  have h₄ := cab_pos hy
  have h₅ : Real.exp (-4.2*(x+1.65)) ≤ 0.000979*Real.exp (-4*x) := h₂.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  have h₆ := mul_le_mul h₃ h₅ (Real.exp_pos _).le (by norm_num)
  unfold Zf
  rw [div_le_iff₀ (by norm_num)]
  have := Real.exp_pos (-4*x)
  linarith only [h₆,this]

/-- The loss at the share `s`. -/
def Ls (k y S x s P : ℝ) : ℝ := s*(1-s)*(k*(S+y*hB x+hD x))+(1-s)*(k*hC x)+s*(k*hA (y-x)*P)

theorem low_mean (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y) (hy' : y ≤ 12.1)
    (hr : Real.exp β ≤ r) (x₀ : 0 ≤ x) (hx : x ≤ y+1.65) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (S₀ : 0 ≤ S) (hS : 0 ≤ y-x → (m+l)*hiA (y-x)-y*loB (y-x) ≤ S) (hS' : y-x < 0 → (m+l)/4+y/2 ≤ S) (hs : s = sig (β+y*x-y^2/2)) :
    y*s-Ls k y S x s (qm m l s)-Zf x ≤ post Φ x := by
  have sg : shareAt β y x = s := by rw [share_sig,hs]
  have s₀ : 0 ≤ s := by rw [hs];exact (sig_pos _).le
  have s₁ : s ≤ 1 := by rw [hs];exact (sig_lt _).le
  have q₀ : 0 ≤ 1-s := by linarith only [s₁]
  have y₀ : 0 ≤ y := by linarith only [hy]
  have k₀ : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have hb := hiB_le (z:=x) (by linarith only [x₀])
  rw [abs_of_nonneg x₀] at hb
  have hb := (le_max_left _ _).trans hb
  obtain ⟨_,_,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have k₁ := (h x ⟨x₀,hx⟩).1
  have t₀ := (Real.exp_pos β).le
  have k₂ := double_order hu hw (by linarith only [hy] : 1 ≤ y) t₀ hr x
  obtain ⟨g,m₀,m₁,⟨hDD,_⟩,_,hF⟩ := likelihood_box hu x
  obtain ⟨g',n₂,n₁,⟨hE,_⟩,hG,_⟩ := likelihood_box hw (x-y)
  rw [abs_of_nonneg x₀] at hF
  have hq := double_equation U V t₀ y x
  have ho := odds_shift β y x 0
  rw [zero_mul,add_zero,sub_zero] at ho
  have o₀ : 0 ≤ Adjacent.odds (Real.exp β) y x := by rw [ho];exact (Real.exp_pos _).le
  have sg' : lone (Adjacent.odds (Real.exp β) y x) = s := by rw [ho];exact sg
  have k₃ := low_real (e:=s) (f:=s) hu.pos hv o₀ hq (hu.lower _) (hw.lower _) m₀ m₁ n₂ n₁
    hDD hF hE hG s₀ sg'.ge sg'.le s₁ y₀ le_rfl le_rfl
  rw [max_self,min_self] at k₃
  have P := qm_range (m:=m) l₀ l₁ s₀ s₁
  have B := qm_bern (m:=m) l₀ l₁ s₀
  have A₀ : 0 ≤ hA (y-x) := by linarith only [hA_low (y-x)]
  have c₁ : -(hC x+s*(y*hB x+hD x)) ≤ min (loA x-y*s*hiB x) 0 := by
    refine le_min ?_ (by linarith only [(hC_pos x).le,mul_nonneg s₀ (BD_pos hy x)])
    have e : loA x = -hiA (-x) := hiA_neg x
    have := hiA_mix x s₀ s₁
    have := mul_le_mul_of_nonneg_left hb (mul_nonneg y₀ s₀)
    rw [e]
    linarith only [this,hiA_mix x s₀ s₁]
  have ab : |x-y| = |y-x| := abs_sub_comm _ _
  have c₂ : -(hA (y-x)*qm m l s+(1-s)*S) ≤ min (loA (x-y)+y*(1-s)*loB |x-y|) 0 := by
    have w₀ : 0 ≤ (1-s)*S := mul_nonneg q₀ S₀
    have w₁ : 0 ≤ hA (y-x)*qm m l s := mul_nonneg A₀ P.1
    refine le_min ?_ (by linarith only [w₀,w₁])
    have e : loA (x-y) = -hiA (y-x) := by rw [hiA_neg,neg_sub]
    rw [e,ab]
    have lb := mul_le_mul_of_nonneg_left (loB_low |y-x|) (mul_nonneg y₀ q₀)
    have hAA := hiA_le (y-x)
    rcases le_or_gt 0 (y-x) with d|d
    · have a₀ : 0 ≤ hiA (y-x) := le_trans (by linarith only [d]) (le_max_left _ _)
      have t₁ := mul_le_mul_of_nonneg_left B a₀
      have t₂ := mul_le_mul_of_nonneg_right hAA P.1
      have t₃ := mul_le_mul_of_nonneg_left (hS d) q₀
      rw [abs_of_nonneg d]
      linarith only [t₁,t₂,t₃]
    have t₃ := mul_le_mul_of_nonneg_left (hS' d) q₀
    have ml : 0 ≤ (m:ℝ)+l := by positivity
    rcases le_total 0 (hiA (y-x)) with a₀|a₀
    · have t₁ := mul_le_mul_of_nonneg_left B a₀
      have t₂ := mul_le_mul_of_nonneg_right hAA P.1
      have a₁ : hiA (y-x) ≤ 1/4 := by
        refine max_le (by linarith only [d]) ?_
        have : Real.exp ((y-x)/2-1/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [d])
        linarith only [this]
      have t₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a₁ ml) q₀
      linarith only [t₁,t₂,t₃,t₄,lb]
    have t₄ := mul_nonneg q₀ ml
    linarith only [t₃,t₄,lb,a₀,w₁]
  have c₃ : -((hC x+s*(y*hB x+hD x))*(1-s)+(hA (y-x)*qm m l s+(1-s)*S)*s) ≤
      min (loA x-y*s*hiB x) 0*(1-s)+min (loA (x-y)+y*(1-s)*loB |x-y|) 0*s := by
    linarith only [mul_le_mul_of_nonneg_right c₁ q₀,mul_le_mul_of_nonneg_right c₂ s₀]
  have L₀ : 0 ≤ (hC x+s*(y*hB x+hD x))*(1-s)+(hA (y-x)*qm m l s+(1-s)*S)*s := by
    have := (hC_pos x).le
    have := BD_pos hy x
    have := P.1
    positivity
  have K₀ : 0 ≤ v/(1-v/2) := div_nonneg v₀ (by linarith only [hv])
  have c₄ := mul_le_mul_of_nonneg_left c₃ K₀
  have c₅ := mul_le_mul_of_nonneg_right hk L₀
  have c₆ := Zf_far y₀ hy' x₀
  unfold Ls
  linarith only [k₁,k₂,k₃,c₄,c₅,c₆]

/-- The subtracted part. -/
def Ns (k y S x s P : ℝ) : ℝ := y*s*(Ls k y S x s P+Zf x)

theorem low_paid (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y) (hy' : y ≤ 12.1)
    (hr : Real.exp β ≤ r) (x₀ : 0 ≤ x) (hx : x ≤ y+1.65) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (S₀ : 0 ≤ S) (hS : 0 ≤ y-x → (m+l)*hiA (y-x)-y*loB (y-x) ≤ S) (hS' : y-x < 0 → (m+l)/4+y/2 ≤ S) (hs : s = sig (β+y*x-y^2/2)) (c₀ : 0 ≤ c) :
    (2*c-c^2)*(y*s)^2-2*c*Ns k y S x s (qm m l s) ≤ posPost Φ x := by
  have L := low_mean (m:=m) h v₀ hv hk hy hy' hr x₀ hx l₀ l₁ S₀ hS hS' hs
  have s₀ : 0 ≤ s := by rw [hs];exact (sig_pos _).le
  have y₀ : 0 ≤ y := by linarith only [hy]
  have a₀ : 0 ≤ c*(y*s) := by positivity
  have := mul_le_mul_of_nonneg_left (L.trans (le_max_left (post Φ x) 0)) a₀
  unfold posPost Ns
  nlinarith only [this,sq_nonneg (max (post Φ x) 0-c*(y*s))]

theorem Ns_nonneg {P : ℝ} (hy : 4.2 ≤ y) (k₀ : 0 ≤ k) (S₀ : 0 ≤ S) (s₀ : 0 ≤ s) (s₁ : s ≤ 1) (hP : 0 ≤ P) : 0 ≤ Ns k y S x s P := by
  have := (hC_pos x).le
  have b := BD_pos hy x
  have := (Zf_pos x).le
  have : 0 ≤ hA (y-x) := by linarith only [hA_low (y-x)]
  have : 0 ≤ 1-s := by linarith only [s₁]
  have : 0 ≤ y := by linarith only [hy]
  have : 0 ≤ S+y*hB x+hD x := by linarith only [S₀,b]
  unfold Ns Ls
  positivity

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17LoB -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 2: the half-line integral and the mesh. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
set_option exponentiation.threshold 2000   -- 4.36: norm_num leaves powers above 256 as they are
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v k y r β x S s q l c a c₀ c₁ k₀ κ b : ℝ} {m : ℕ} {f g : ℝ → ℝ}

theorem Q_mills (hc : 0 < c) : TableBound.Q c ≤ nd c/c := by
  obtain ⟨i₁,e₁⟩ := closed (Ψ:=nd) (g:=fun x => x) (a:=c) nd_deriv (fun x hx => (hc.trans hx).le) nd_lim
  obtain ⟨i₂,e₂⟩ := closed (Ψ:=TableBound.Q) (g:=fun _ => 1) (a:=c) (fun x => by rw [one_mul];exact Q_nd x) (fun _ _ => zero_le_one) Q_lim
  rw [le_div_iff₀ hc,←e₁,←e₂,←integral_mul_const]
  refine setIntegral_mono_on (i₂.mul_const c) i₁ measurableSet_Ioi fun x hx => ?_
  have : c ≤ x := (mem_Ioi.mp hx).le
  rw [one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right this (nd_pos x).le
theorem left_tail (hc : 0 < c) : IntegrableOn (fun x => Real.exp (c*x)*nd x) (Iic 0) ∧ ∫ x in Iic (0:ℝ), Real.exp (c*x)*nd x ≤ 0.398943/c := by
  refine ⟨(exp_integrable c).integrableOn,?_⟩
  obtain ⟨i,e⟩ := closed (Ψ:=fun x => Real.exp (c^2/2)*TableBound.Q (x+c)) (g:=fun x => Real.exp (-c*x)) (a:=0)
    (fun x => by
      have h := ((Q_nd (x+c)).comp x ((hasDerivAt_id' x).add_const c)).const_mul (Real.exp (c^2/2))
      have s := nd_shift (-c) x
      rw [sub_neg_eq_add,neg_sq] at s
      rw [s]
      refine HasDerivAt.congr_deriv h ?_
      ring) (fun _ _ => (Real.exp_pos _).le) (by
      have := (Q_lim.comp (tendsto_atTop_add_const_right _ c tendsto_id)).const_mul (Real.exp (c^2/2))
      rw [mul_zero] at this
      exact this)
  have n : nd = fun x => nd (-x) := by funext x;unfold nd;rw [neg_sq]
  have h : ∫ x in Iic (0:ℝ), Real.exp (c*x)*nd x = ∫ x in Ioi (0:ℝ), Real.exp (-c*x)*nd x := by
    have := integral_comp_neg_Ioi (0:ℝ) (fun x => Real.exp (c*x)*nd x)
    rw [neg_zero] at this
    rw [←this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : nd (-x) = nd x := (congrFun n x).symm
    simp only [this]
    ring_nf
  rw [h,e,zero_add]
  refine (mul_le_mul_of_nonneg_left (Q_mills hc) (Real.exp_pos _).le).trans ?_
  unfold nd
  rw [←mul_div_assoc,mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  exact div_le_div_of_nonneg_right root_range.2 hc.le

def farL (y : ℝ) : ℝ := 6.7e-7*Real.exp (-5*(y-4.2))
theorem farL_ok (hy : 4.2 ≤ y) : y^2*(Real.exp (-(5.85*(y+1.65)))*Real.exp (5.85^2/2)) ≤ farL y := by
  obtain ⟨d,rfl⟩ : ∃ d, y = 4.2+d := ⟨y-4.2,by ring⟩
  have d₀ : 0 ≤ d := by linarith only [hy]
  have h₁ : Real.exp (-(48*0.3564)) ≤ 3.73e-8 := by
    have := big_exp (z:=1.42815) (M:=3.73e-8) (L:=0.3564) 48 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h₂ : 1+d/4.2 ≤ Real.exp (d/4.2) := by linarith only [Real.add_one_le_exp (d/4.2)]
  have h₃ : (4.2+d)^2 ≤ 17.64*Real.exp (0.85*d) := by
    have := pow_le_pow_left₀ (by positivity) h₂ 2
    rw [←Real.exp_nat_mul] at this
    have e : Real.exp ((2:ℕ)*(d/4.2)) ≤ Real.exp (0.85*d) := Real.exp_le_exp.mpr (by
      have : d/4.2 ≤ 0.25*d := (by rw [div_le_iff₀ (by norm_num)];linarith only [d₀])
      push_cast;linarith only [d₀,this])
    have : (4.2+d)^2 = 17.64*(1+d/4.2)^2 := by ring
    rw [this]
    linarith only [e,‹(1+d/4.2)^2 ≤ _›]
  have h₄ : Real.exp (-(5.85*(4.2+d+1.65)))*Real.exp (5.85^2/2) ≤ 3.73e-8*Real.exp (-5.85*d) := by
    have : Real.exp (-(5.85*(4.2+d+1.65)))*Real.exp (5.85^2/2) ≤ Real.exp (-(48*0.3564))*Real.exp (-5.85*d) := by
      rw [←Real.exp_add,←Real.exp_add];exact Real.exp_le_exp.mpr (by norm_num;linarith only [d₀])
    exact this.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  have h₅ := mul_le_mul h₃ h₄ (by positivity) (by positivity)
  have e : Real.exp (0.85*d)*Real.exp (-5.85*d) = Real.exp (-5*d) := by rw [←Real.exp_add];ring_nf
  unfold farL
  rw [show 4.2+d-4.2 = d by ring,←e]
  have := Real.exp_pos (0.85*d)
  have := Real.exp_pos (-5.85*d)
  have p : 0 < Real.exp (0.85*d)*Real.exp (-5.85*d) := by positivity
  linarith only [h₅,p]

theorem sig_exp (t : ℝ) : sig t ≤ Real.exp t := by
  unfold sig
  rw [inv_le_comm₀ (by positivity) (Real.exp_pos _),←Real.exp_neg]
  linarith only

/-- The half-line integral above the integral over the line. -/
theorem half_low {A B : ℝ} {N : ℝ → ℝ} (h : sharpPacket v Φ y r) (hy : 4.2 ≤ y) (hA : A ≤ 1) (hB : 0 ≤ B) (hN : ∀ x, 0 ≤ N x)
    (iM : Integrable (fun x => sig (β+y*x-y^2/2)^2*nd x)) (iN : Integrable (fun x => N x*nd x))
    (hp : ∀ x, 0 ≤ x → x ≤ y+1.65 → A*(y^2*sig (β+y*x-y^2/2)^2)-B*N x ≤ posPost Φ x) :
    A*(y^2*∫ x, sig (β+y*x-y^2/2)^2*nd x)-B*∫ x, N x*nd x ≤ halfPaid Φ+0.1994715*y*Real.exp (2*β-y^2)+farL y := by
  letI := h.1
  have y₀ : 0 < y := by linarith only [hy]
  have X₀ : 0 ≤ y+1.65 := by linarith only [hy]
  have pi := noise_iff.mp (paid_integrable h.2.1)
  let F := fun x => (A*(y^2*sig (β+y*x-y^2/2)^2)-B*N x)*nd x
  have eF : F = fun x => A*y^2*(sig (β+y*x-y^2/2)^2*nd x)-B*(N x*nd x) := by funext x;simp only [F];ring
  have iF : Integrable F := by rw [eF];exact (iM.const_mul _).sub (iN.const_mul _)
  have e₀ : ∫ x, F x = A*(y^2*∫ x, sig (β+y*x-y^2/2)^2*nd x)-B*∫ x, N x*nd x := by
    rw [eF,integral_sub (iM.const_mul _) (iN.const_mul _),integral_const_mul,integral_const_mul];ring
  have hF (x : ℝ) : F x ≤ y^2*(sig (β+y*x-y^2/2)^2*nd x) := by
    have n := (nd_pos x).le
    have s := sq_nonneg (sig (β+y*x-y^2/2))
    have h₁ : A*(y^2*sig (β+y*x-y^2/2)^2)-B*N x ≤ y^2*sig (β+y*x-y^2/2)^2 := by
      have := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg y) s)
      linarith only [this,mul_nonneg hB (hN x)]
    have := mul_le_mul_of_nonneg_right h₁ n
    simp only [F]
    linarith only [this]
  have s₁ : ∫ x, F x = (∫ x in Iic 0, F x)+((∫ x in Ioc 0 (y+1.65), F x)+∫ x in Ioi (y+1.65), F x) := by
    rw [←setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi iF.integrableOn iF.integrableOn,Ioc_union_Ioi_eq_Ioi X₀,
      ←setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi iF.integrableOn iF.integrableOn,Iic_union_Ioi,setIntegral_univ]
  have t₁ : ∫ x in Iic 0, F x ≤ 0.1994715*y*Real.exp (2*β-y^2) := by
    obtain ⟨i,e⟩ := left_tail (c:=2*y) (by positivity)
    have : ∫ x in Iic 0, F x ≤ ∫ x in Iic 0, y^2*Real.exp (2*β-y^2)*(Real.exp (2*y*x)*nd x) := by
      refine setIntegral_mono_on iF.integrableOn (i.const_mul _) measurableSet_Iic fun x _ => (hF x).trans ?_
      have h₁ := pow_le_pow_left₀ (sig_pos _).le (sig_exp (β+y*x-y^2/2)) 2
      rw [←Real.exp_nat_mul] at h₁
      have h₂ : Real.exp ((2:ℕ)*(β+y*x-y^2/2)) = Real.exp (2*β-y^2)*Real.exp (2*y*x) := by rw [←Real.exp_add];push_cast;ring_nf
      rw [h₂] at h₁
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (nd_pos x).le) (sq_nonneg y)
      linarith only [this]
    refine this.trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans (le_of_eq ?_)
    field_simp;(try ring)
  have t₂ : ∫ x in Ioi (y+1.65), F x ≤ farL y := by
    have i : Integrable (fun x => y^2*Real.exp (-(5.85*(y+1.65)))*(Real.exp (5.85*x)*nd x)) := (exp_integrable _).const_mul _
    have : ∫ x in Ioi (y+1.65), F x ≤ ∫ x in Ioi (y+1.65), y^2*Real.exp (-(5.85*(y+1.65)))*(Real.exp (5.85*x)*nd x) := by
      refine setIntegral_mono_on iF.integrableOn i.integrableOn measurableSet_Ioi fun x hx => (hF x).trans ?_
      have hx : y+1.65 < x := hx
      have h₁ : sig (β+y*x-y^2/2)^2 ≤ 1 := pow_le_one₀ (sig_pos _).le (sig_lt _).le
      have h₂ : 1 ≤ Real.exp (-(5.85*(y+1.65)))*Real.exp (5.85*x) := by
        rw [←Real.exp_add];exact Real.one_le_exp (by linarith only [hx])
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h₁.trans h₂) (nd_pos x).le) (sq_nonneg y)
      linarith only [this]
    refine (this.trans (setIntegral_le_integral i (.of_forall fun x => ?_))).trans ?_
    · have := nd_pos x;positivity
    rw [integral_const_mul,exp_total,mul_assoc]
    exact farL_ok hy
  have t₃ : ∫ x in Ioc 0 (y+1.65), F x ≤ halfPaid Φ := by
    have e : halfPaid Φ = ∫ x in Ioi 0, posPost Φ x*nd x := by
      change (∫ x in Ioi 0, posPost Φ x ∂noise) = _
      exact noise_int _ measurableSet_Ioi _
    rw [e]
    refine (setIntegral_mono_on iF.integrableOn pi.integrableOn measurableSet_Ioc fun x hx => mul_le_mul_of_nonneg_right (hp x hx.1.le hx.2) (nd_pos x).le).trans ?_
    exact setIntegral_mono_set pi.integrableOn (.of_forall fun x => mul_nonneg (sq_nonneg _) (nd_pos x).le) (.of_forall fun x hx => hx.1)
  rw [←e₀,s₁]
  linarith only [t₁,t₂,t₃]

/-! ### The subtracted part in the strip -/
/-- The same as a function of the observation. -/
def Nv (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y β x : ℝ) : ℝ := Ns k y (Sx c₀ c₁ k₀ κ (y-x)) x (sig (β+y*x-y^2/2)) (qm m l (sig (β+y*x-y^2/2)))

def LN (C₀ C₁ k₀ κ : ℝ) : List (ℝ×ℝ) := [(100,0),(100,1/2),(6100,-(1/2)),(43,-1),(0.77,-4),(C₁,-κ),(C₀,k₀)]
theorem LN_ei {C₀ C₁ : ℝ} (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    0 < ei (LN C₀ C₁ k₀ κ) ∧ ei (LN C₀ C₁ k₀ κ) ≤ 9700+91*(C₀+C₁) := by
  have e₁ : Real.exp (1/8) ≤ 1.1334 := by
    have h := num_exp (p:=0.8824) (L:=-(1/8)) 48 (by norm_num) (by norm_num) (by norm_num)
    have h' : Real.exp (1/8)*Real.exp (-(1/8)) = 1 := by rw [←Real.exp_add];norm_num
    nlinarith only [h,h',Real.exp_pos (1/8)]
  have p₂ : Real.exp (1/2) ≤ 1.6503 := by
    have h : Real.exp (1/2) = Real.exp (1/8)^4 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le e₁ 4).trans (by norm_num)
  have f₁ : Real.exp (1/2) ≤ 1.64873 := by
    have h := num_exp (p:=0.60653) (L:=-(1/2)) 400 (by norm_num) (by norm_num) (by norm_num)
    have h' : Real.exp (1/2)*Real.exp (-(1/2)) = 1 := by rw [←Real.exp_add];norm_num
    nlinarith only [h,h',Real.exp_pos (1/2)]
  have e₈ : Real.exp 8 ≤ 2982 := by
    have h : Real.exp 8 = Real.exp (1/2)^16 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le f₁ 16).trans (by norm_num)
  have e₉ : Real.exp (9/2) ≤ 91 := by
    have h : Real.exp (9/2) = Real.exp (1/2)^9 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le f₁ 9).trans (by norm_num)
  have q₀ : Real.exp (k₀^2/2) ≤ 91 := (Real.exp_le_exp.mpr (by nlinarith only [a₀,a₁])).trans e₉
  have q₁ : Real.exp ((-κ)^2/2) ≤ 91 := (Real.exp_le_exp.mpr (by nlinarith only [b₀,b₁])).trans e₉
  have e : ei (LN C₀ C₁ k₀ κ) = 100+100*Real.exp (1/8)+6100*Real.exp (1/8)+43*Real.exp (1/2)+0.77*Real.exp 8+C₁*Real.exp ((-κ)^2/2)+C₀*Real.exp (k₀^2/2) := by
    simp only [LN,ei_cons]
    simp only [ei,List.map_nil,List.sum_nil]
    norm_num
    ring
  rw [e]
  have r₀ := mul_le_mul_of_nonneg_left q₀ h₀
  have r₁ := mul_le_mul_of_nonneg_left q₁ h₁
  constructor
  · positivity
  linarith only [r₀,r₁,e₁,f₁,e₈]

theorem majN (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (a₀ : 0 ≤ a) (ha : a ≤ 1) {T P : ℝ} (hT : 0 ≤ T) (P₀ : 0 ≤ P) (hP : P ≤ 16) (x : ℝ) :
    y*2*(2*2*(k*(T+y*(3.53*Real.exp (1/2*x)+4+2*(|x|+a)+3.5*Real.exp (-1*x))+(1.765*Real.exp (-(1/2)*x)+2)))+2*(k*(0.65*Real.exp (-1*x)))+
      2*(k*(1.765*Real.exp (y/2)*Real.exp (-(1/2)*x)+2+0.65*Real.exp (-(y/2))*Real.exp (1/2*x))*P)+0.0315*Real.exp (-4*x)) ≤
      100+100*Real.exp (1/2*x)+6100*Real.exp (-(1/2)*x)+43*Real.exp (-1*x)+0.77*Real.exp (-4*x)+T := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have e₁ : Real.exp (y/2) ≤ 424.2 := by
    have h : (424.2:ℝ)⁻¹ ≤ Real.exp (-6.05) := num_exp 400 (by norm_num) (by norm_num) (by norm_num)
    rw [Real.exp_neg] at h
    exact (Real.exp_le_exp.mpr (by linarith only [hy'])).trans ((inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h)
  have e₃ : Real.exp (-(y/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [y₀])
  have x₁ : |x| ≤ 2*Real.exp (1/2*x)+2*Real.exp (-(1/2)*x) := by
    have h₁ := Real.add_one_le_exp (1/2*x)
    have h₂ := Real.add_one_le_exp (-(1/2)*x)
    exact abs_le.mpr ⟨by linarith only [h₂,Real.exp_pos (1/2*x)],by linarith only [h₁,Real.exp_pos (-(1/2)*x)]⟩
  have p₁ := Real.exp_pos (-(1/2)*x)
  have p₂ := Real.exp_pos (1/2*x)
  have p₃ := Real.exp_pos (-1*x)
  have p₄ := Real.exp_pos (-4*x)
  have b₁ : 1.765*Real.exp (y/2)*Real.exp (-(1/2)*x) ≤ 1.765*424.2*Real.exp (-(1/2)*x) := by gcongr
  have b₂ : 0.65*Real.exp (-(y/2))*Real.exp (1/2*x) ≤ 0.65*1*Real.exp (1/2*x) := by gcongr
  have c₁ : y*(3.53*Real.exp (1/2*x)+4+2*(|x|+a)+3.5*Real.exp (-1*x)) ≤
      12.1*(3.53*Real.exp (1/2*x)+4+2*(2*Real.exp (1/2*x)+2*Real.exp (-(1/2)*x)+1)+3.5*Real.exp (-1*x)) :=
    mul_le_mul hy' (by linarith only [x₁,ha]) (by positivity) (by norm_num)
  have c₂ := mul_le_mul hk (add_le_add (add_le_add_right c₁ T) (le_refl (1.765*Real.exp (-(1/2)*x)+2))) (by positivity) (by norm_num)
  have c₃ := mul_le_mul_of_nonneg_right hk (show 0 ≤ 0.65*Real.exp (-1*x) by positivity)
  have c₄ : k*(1.765*Real.exp (y/2)*Real.exp (-(1/2)*x)+2+0.65*Real.exp (-(y/2))*Real.exp (1/2*x))*P ≤
      0.0103*(1.765*424.2*Real.exp (-(1/2)*x)+2+0.65*1*Real.exp (1/2*x))*16 :=
    mul_le_mul (mul_le_mul hk (by linarith only [b₁,b₂]) (by positivity) (by norm_num)) hP P₀ (by positivity)
  have c₅ := mul_le_mul_of_nonneg_right (show y*2 ≤ 24.2 by linarith only [hy'])
    (show 0 ≤ 2*2*(k*(T+y*(3.53*Real.exp (1/2*x)+4+2*(|x|+a)+3.5*Real.exp (-1*x))+(1.765*Real.exp (-(1/2)*x)+2)))+2*(k*(0.65*Real.exp (-1*x)))+
      2*(k*(1.765*Real.exp (y/2)*Real.exp (-(1/2)*x)+2+0.65*Real.exp (-(y/2))*Real.exp (1/2*x))*P)+0.0315*Real.exp (-4*x) by positivity)
  refine c₅.trans ?_
  linarith only [c₂,c₃,c₄,hT,p₁,p₂,p₃,p₄]

theorem Sx_flip (c₀ c₁ k₀ κ y x : ℝ) : Sx c₀ c₁ k₀ κ (y-x) = Sx (c₁*Real.exp (κ*y)) (c₀*Real.exp (-k₀*y)) κ k₀ x := by
  unfold Sx
  have e₁ : Real.exp (-k₀*(y-x)) = Real.exp (-k₀*y)*Real.exp (k₀*x) := by rw [←Real.exp_add];ring_nf
  have e₂ : Real.exp (κ*(y-x)) = Real.exp (κ*y)*Real.exp (-κ*x) := by rw [←Real.exp_add];ring_nf
  rw [e₁,e₂];ring

theorem wave_N (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (β : ℝ) :
    ∃ F g, Wave (5*Real.pi/(6*y)) F (Nv k l c₀ c₁ k₀ κ m y β) g ∧ ∀ x, g x ≤ es (LN (c₀*Real.exp (-k₀*y)) (c₁*Real.exp (κ*y)) k₀ κ) x := by
  have y₀ : 0 < y := by linarith only [hy]
  have p := Real.pi_pos
  have a₀ : 0 ≤ 5*Real.pi/(6*y) := by positivity
  have a₁ : 5*Real.pi/(6*y) ≤ 1 := by rw [div_le_one (by positivity)];linarith only [hy,Real.pi_lt_d6]
  have ay : 5*Real.pi/(6*y)*|y| ≤ 5*Real.pi/6 := by rw [abs_of_pos y₀];exact le_of_eq (by field_simp;(try ring))
  have ay' : 5*Real.pi/(6*y)*|(-y)| ≤ 5*Real.pi/6 := by rwa [abs_neg]
  generalize 5*Real.pi/(6*y) = a at *
  have s₁ := Wave.sigm (β-y^2/2) ay
  have s₂ := Wave.sigm (-(β-y^2/2)) ay'
  have C₀ : 0 ≤ c₀*Real.exp (-k₀*y) := by positivity
  have C₁ : 0 ≤ c₁*Real.exp (κ*y) := by positivity
  obtain ⟨_,wS⟩ := wave_Sx a₀ C₁ C₀ κ k₀
  have wB := (((((Wave.const a 3.53).mul (Wave.expo a (1/2)) a₀).add (Wave.const a (-4))).add ((Wave.const a (-2)).mul (Wave.lin a) a₀))).add
    ((Wave.const a 3.5).mul (Wave.expo a (-1)) a₀)
  have wD := ((Wave.const a 1.765).mul (Wave.expo a (-(1/2))) a₀).add (Wave.const a (-2))
  have wC := (Wave.const a 0.65).mul (Wave.expo a (-1)) a₀
  have wA := (((Wave.const a (1.765*Real.exp (y/2))).mul (Wave.expo a (-(1/2))) a₀).add (Wave.const a (-2))).add
    ((Wave.const a (0.65*Real.exp (-(y/2)))).mul (Wave.expo a (1/2)) a₀)
  have wZ := (Wave.const a 0.0315).mul (Wave.expo a (-4)) a₀
  obtain ⟨_,wp₁⟩ := Wave.pow s₁ a₀ m
  obtain ⟨_,wp₂⟩ := Wave.pow s₁ a₀ (m+1)
  have P := ((Wave.const a (1-l)).mul wp₁ a₀).add ((Wave.const a l).mul wp₂ a₀)
  have G := (Wave.const a k).mul ((wS.add ((Wave.const a y).mul wB a₀)).add wD) a₀
  have W := (((Wave.const a y).mul s₁ a₀).mul (((((s₁.mul s₂ a₀).mul G a₀).add (s₂.mul ((Wave.const a k).mul wC a₀) a₀)).add
    (s₁.mul (((Wave.const a k).mul wA a₀).mul P a₀) a₀)).add wZ) a₀)
  refine ⟨_,_,W.congr fun x => ?_,fun x => ?_⟩
  · have e₁ : sig (β+y*x-y^2/2) = sig (β-y^2/2+y*x) := by ring_nf
    have e₂ : sig (-(β-y^2/2)+-y*x) = 1-sig (β-y^2/2+y*x) := by rw [←sig_neg];ring_nf
    have e₃ : Real.exp ((y-x)/2) = Real.exp (y/2)*Real.exp (-(1/2)*x) := by rw [←Real.exp_add];ring_nf
    have e₄ : Real.exp (-((y-x)/2)) = Real.exp (-(y/2))*Real.exp (1/2*x) := by rw [←Real.exp_add];ring_nf
    have e₅ : Real.exp (x/2) = Real.exp (1/2*x) := by ring_nf
    have e₆ : Real.exp (-(x/2)) = Real.exp (-(1/2)*x) := by ring_nf
    have e₇ : Real.exp (-x) = Real.exp (-1*x) := by ring_nf
    simp only [e₂]
    unfold Nv Ns Ls
    rw [e₁,Sx_flip]
    unfold hB hD hC hA Zf qm
    rw [e₃,e₄,e₅,e₆,e₇]
    ring
  have P₀ : 0 ≤ |1-l| *2^m+|l| *2^(m+1) := by positivity
  have P₁ : |1-l| *2^m+|l| *2^(m+1) ≤ 16 := by
    rw [abs_of_nonneg (sub_nonneg.mpr l₁),abs_of_nonneg l₀]
    have h₁ : (2:ℝ)^m ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hm
    have h₂ : (0:ℝ) < 2^m := by positivity
    rw [pow_succ]
    nlinarith only [h₁,h₂,l₀,l₁]
  have M := majN hy hy' k₀' hk a₀ a₁ (Sx_nonneg (k₀:=κ) (κ:=k₀) C₁ C₀ x) P₀ P₁ x
  refine le_trans (le_of_eq ?_) (M.trans (le_of_eq ?_))
  · rw [abs_of_pos y₀,abs_of_nonneg k₀',abs_of_pos (show (0:ℝ) < 1.765*Real.exp (y/2) by positivity),abs_of_pos (show (0:ℝ) < 0.65*Real.exp (-(y/2)) by positivity)]
    norm_num [abs_of_pos]
  simp only [LN,es_cons]
  simp only [es,List.map_nil,List.sum_nil,zero_mul,Real.exp_zero]
  unfold Sx
  ring

/-- Mesh sums of the two parts. -/
theorem mesh_N (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (hc₀ : c₀ ≤ 2^16) (hc₁ : c₁*Real.exp (κ*y) ≤ 2^19) (β x₀ : ℝ) :
    Integrable (fun x => Nv k l c₀ c₁ k₀ κ m y β x*nd x) ∧ Summable (fun n : ℤ => Nv k l c₀ c₁ k₀ κ m y β (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀)) ∧
    |0.4/y*(∑' n : ℤ, Nv k l c₀ c₁ k₀ κ m y β (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀))-∫ x, Nv k l c₀ c₁ k₀ κ m y β x*nd x| ≤ 2.2e-10 := by
  obtain ⟨F,g,w,hg⟩ := wave_N (m:=m) (k₀:=k₀) (κ:=κ) hy hy' k₀' hk h₀ h₁ hm l₀ l₁ β
  have y₀ : 0 < y := by linarith only [hy]
  have u : Real.exp (-k₀*y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg a₀ y₀.le])
  have C₀ : 0 ≤ c₀*Real.exp (-k₀*y) := by positivity
  have C₁ : 0 ≤ c₁*Real.exp (κ*y) := by positivity
  obtain ⟨e₁,e₂⟩ := LN_ei C₀ C₁ a₀ a₁ b₀ b₁
  obtain ⟨i,s,e⟩ := mesh_es hy (by
    intro p hp
    simp only [LN,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | positivity | norm_num) w hg e₁ x₀
  refine ⟨i,s,e.trans ?_⟩
  have := (mul_le_of_le_one_right h₀ u).trans hc₀
  linarith only [e₂,hc₁,this]
theorem mesh_M (hy : 4.2 ≤ y) (β x₀ : ℝ) :
    Integrable (fun x => sig (β+y*x-y^2/2)^2*nd x) ∧ Summable (fun n : ℤ => sig (β+y*(n*(0.4/y)+x₀)-y^2/2)^2*nd (n*(0.4/y)+x₀)) ∧
    |0.4/y*(∑' n : ℤ, sig (β+y*(n*(0.4/y)+x₀)-y^2/2)^2*nd (n*(0.4/y)+x₀))-∫ x, sig (β+y*x-y^2/2)^2*nd x| ≤ 1.6e-17 := by
  have y₀ : 0 < y := by linarith only [hy]
  have p := Real.pi_pos
  have a₀ : 0 ≤ 5*Real.pi/(6*y) := by positivity
  have ay : 5*Real.pi/(6*y)*|y| ≤ 5*Real.pi/6 := by rw [abs_of_pos y₀];exact le_of_eq (by field_simp;(try ring))
  have s₁ := Wave.sigm (β-y^2/2) ay
  have w := (s₁.mul s₁ a₀).congr (f₁:=fun x => sig (β+y*x-y^2/2)^2) (fun x => by beta_reduce;rw [show β+y*x-y^2/2 = β-y^2/2+y*x by ring];ring)
  obtain ⟨i,s,e⟩ := mesh_es (L:=[(4,0)]) hy (by simp) w (fun x => by simp [es];norm_num) (by simp [ei]) x₀
  refine ⟨i,s,e.trans ?_⟩
  simp [ei]
  norm_num

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17LoSum -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 3: the paid amount above a finite sum over the knots. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v ε r s a c h x y k l β c₀ c₁ k₀ κ t : ℝ} {i j m : ℕ} {f g : ℝ → ℝ} {I J : Set ℝ}

def «GL» (k c₀ c₁ k₀ κ y x : ℝ) : ℝ := k*(Sx c₀ c₁ k₀ κ (y-x)+(y*hB x+hD x))
def EL (k x : ℝ) : ℝ := k*hC x+Zf x
/-- The subtracted part in monomials of the share. -/
def fvL (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y x t : ℝ) : ℝ :=
  y*(«GL» k c₀ c₁ k₀ κ y x*mono 2 1 t+EL k x*mono 1 1 t+Hx k (y-x)*((1-l)*mono (m+2) 0 t+l*mono (m+3) 0 t)+Zf x*mono 2 0 t)
theorem Nv_eq (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y β x : ℝ) : Nv k l c₀ c₁ k₀ κ m y β x = fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2) := by
  unfold Nv Ns Ls fvL «GL» EL Hx qm mono;ring

theorem Rate.refl {y : ℝ} (hf : Rate (-ε) univ r f) : Rate ε I r (fun x => f (y-x)) := by
  intro x _
  obtain ⟨f₀,f',d₁,b₁⟩ := hf (y-x) (mem_univ _)
  refine ⟨f₀,-f',?_,by linarith only [b₁]⟩
  have := d₁.comp x ((hasDerivAt_id' x).const_sub y)
  simpa using! this
theorem flip_sign (he : ε = 1 ∨ ε = -1) : -ε = 1 ∨ -ε = -1 := by rcases he with h|h <;> rw [h] <;> norm_num

theorem rate_GL (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    Rate ε I 3 («GL» k c₀ c₁ k₀ κ y) := by
  have R := (Rate.refl (I:=I) (y:=y) (rate_G (flip_sign he) univ hy k₀' h₀ h₁ a₀ a₁ b₀ b₁))
  refine R.congr fun x => ?_
  unfold «GL» Gx
  rw [sub_sub_cancel];ring
theorem rate_HL (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (k₀' : 0 ≤ k) : Rate ε I 1.5 (fun x => Hx k (y-x)) :=
  Rate.refl (rate_H (flip_sign he) univ k₀')
theorem rate_Z (he : ε = 1 ∨ ε = -1) (I : Set ℝ) : Rate ε I 4 Zf :=
  ((Rate.const ε I (show (0:ℝ) ≤ 0.0315 by norm_num)).mul (Rate.expo ε I (-4))).mono (by rcases he with h|h <;> rw [h] <;> norm_num)
theorem rate_EL (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (k₀' : 0 ≤ k) : Rate ε I 4 (EL k) := by
  have h := ((Rate.const ε I (show 0 ≤ k*0.65 by positivity)).mul (Rate.expo ε I (-1))).mono (s:=4) (by rcases he with h|h <;> rw [h] <;> norm_num)
  refine (h.add (rate_Z he I)).congr fun x => ?_
  unfold EL hC
  rw [neg_one_mul];ring

theorem rateL_left (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) {X : ℝ} (hX : X ≤ 0.86*y-4.5) (hI : ∀ x ∈ I, x ≤ X) (ht : ∀ x ∈ I, β+y*x-y^2/2 ≤ -8) :
    Rate (-1) I (-(0.1375*y)) (fun x => fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have G := rate_GL (.inr rfl) I hy k₀' h₀ h₁ a₀ a₁ b₀ b₁
  have H := rate_HL (y:=y) (.inr rfl) I k₀'
  have E := rate_EL (.inr rfl) I k₀'
  have Z := rate_Z (.inr rfl) I
  have n := rate_nd (I:=I) (-1) X (fun x hx => by linarith only [hI x hx])
  have M (i j : ℕ) (hi : 1 ≤ i) (hij : i+j ≤ 7) : Rate (-1) I (-(0.9976*(i*y))) (fun x => mono i j (β+y*x-y^2/2)) := by
    refine rate_M _ _ i j fun x hx => ?_
    have s := sig_small (ht x hx)
    have : (0.9976:ℝ)*i ≤ slope i j (β+y*x-y^2/2) := by
      unfold slope
      have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
      have h₂ : (i:ℝ)+j ≤ 7 := by exact_mod_cast hij
      nlinarith only [h₁,h₂,s,sig_pos (β+y*x-y^2/2)]
    linarith only [mul_le_mul_of_nonneg_left this y₀]
  have cc (c : ℝ) (hc : 0 ≤ c) := Rate.const (-1) I hc
  have t₁ := (G.mul (M 2 1 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have t₂ := (E.mul (M 1 1 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have M' (j : ℕ) (hj : j ≤ 4) : Rate (-1) I (-(0.9976*(2*y))) (fun x => mono (j+2) 0 (β+y*x-y^2/2)) :=
    (M (j+2) 0 (by omega) (by omega)).mono (by push_cast;linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) y₀])
  have t₃ := (H.mul (((cc (1-l) (sub_nonneg.mpr l₁)).mul (M' m (by omega))).add ((cc l l₀).mul (M' (m+1) (by omega))))).mono (s:=-(0.1375*y)-X) (by linarith only [hX,hy])
  have t₄ := (Z.mul (M 2 0 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have := (((cc y y₀).mul (((t₁.add t₂).add t₃).add t₄)).mul n).mono (s:=-(0.1375*y)) (by linarith only)
  exact this

theorem rateL_right (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (hI : ∀ x ∈ I, 7 ≤ x) (ht : ∀ x ∈ I, 3 ≤ β+y*x-y^2/2) :
    Rate 1 I (-1) (fun x => fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have G := rate_GL (.inl rfl) I hy k₀' h₀ h₁ a₀ a₁ b₀ b₁
  have H := rate_HL (y:=y) (.inl rfl) I k₀'
  have E := rate_EL (.inl rfl) I k₀'
  have Z := rate_Z (.inl rfl) I
  have n := rate_nd (I:=I) 1 (-7) (fun x hx => by linarith only [hI x hx])
  have M₀ (i : ℕ) (hi : i ≤ 6) : Rate 1 I (0.581*i) (fun x => mono i 0 (β+y*x-y^2/2)) := by
    refine rate_M _ _ i 0 fun x hx => ?_
    have s := sig_big (ht x hx)
    have h₁ : slope i 0 (β+y*x-y^2/2) ≤ 0.048*i := by
      unfold slope;push_cast
      linarith only [mul_le_mul_of_nonneg_left (show 1-sig (β+y*x-y^2/2) ≤ 0.048 by linarith only [s]) (Nat.cast_nonneg (α:=ℝ) i)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ y₀
    have h₃ := mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg (α:=ℝ) i)
    have i₀ := Nat.cast_nonneg (α:=ℝ) i
    linarith only [h₂,h₃,i₀]
  have M (i j : ℕ) (hi : i ≤ 2) (hj : 1 ≤ j) : Rate 1 I 0 (fun x => mono i j (β+y*x-y^2/2)) := by
    refine rate_M _ _ i j fun x hx => ?_
    have s := sig_big (ht x hx)
    have : slope i j (β+y*x-y^2/2) ≤ 0 := by
      unfold slope
      have h₁ : (i:ℝ) ≤ 2 := by exact_mod_cast hi
      have h₂ : (1:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith only [h₁,h₂,s,sig_lt (β+y*x-y^2/2)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos y₀ this]
  have cc (c : ℝ) (hc : 0 ≤ c) := Rate.const 1 I hc
  have t₁ := (G.mul (M 2 1 le_rfl le_rfl)).mono (s:=6) (by norm_num)
  have t₂ := (E.mul (M 1 1 (by norm_num) le_rfl)).mono (s:=6) (by norm_num)
  have M' (j : ℕ) (hj : j ≤ 4) : Rate 1 I 4 (fun x => mono (j+2) 0 (β+y*x-y^2/2)) :=
    (M₀ (j+2) (by omega)).mono (by have : (j:ℝ) ≤ 4 := (by exact_mod_cast hj);push_cast;linarith only [this])
  have t₃ := (H.mul (((cc (1-l) (sub_nonneg.mpr l₁)).mul (M' m (by omega))).add ((cc l l₀).mul (M' (m+1) (by omega))))).mono (s:=6) (by norm_num)
  have t₄ := (Z.mul (M₀ 2 (by norm_num))).mono (s:=6) (by norm_num)
  exact (((cc y y₀).mul (((t₁.add t₂).add t₃).add t₄)).mul n).mono (s:=-1) (by norm_num)

/-- One term of the subtracted sum. -/
def Tn (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y β : ℝ) (n : ℤ) : ℝ :=
  0.4/y*nd (kx y n)*fvL k l c₀ c₁ k₀ κ m y (kx y n) (β+0.4*n)

theorem fvL_nonneg (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (x β : ℝ) : 0 ≤ fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2) := by
  rw [←Nv_eq]
  have s₀ := (sig_pos (β+y*x-y^2/2)).le
  have s₁ := (sig_lt (β+y*x-y^2/2)).le
  exact Ns_nonneg hy k₀' (Sx_nonneg h₀ h₁ _) s₀ s₁ (qm_range l₀ l₁ s₀ s₁).1

theorem low_sum (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hk' : k ≤ 0.0103) (hy : 4.2 ≤ y) (hy' : y ≤ 12.1)
    (hr : Real.exp β ≤ r) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (hc₀ : c₀ ≤ 2^16) (hc₁ : c₁*Real.exp (κ*y) ≤ 2^19)
    (hS : ∀ x, 0 ≤ x → x ≤ y → (m+l)*hiA x-y*loB x ≤ Sx c₀ c₁ k₀ κ x) (hS' : (m+l)/4+y/2 ≤ c₀) (d₀ : 0 ≤ c) (d₁ : c ≤ 1)
    (n₀ : ℤ) (N N' : ℕ) (hN : 0 < N) (e₁ : β+0.4*n₀ ≤ -8) (e₂ : kx y n₀ ≤ 0.86*y-4.5)
    (e₃ : 3 ≤ β+0.4*(n₀+N-1:ℤ)) (e₄ : 7 ≤ kx y (n₀+N-1)) :
    (2*c-c^2)*(∑ j ∈ Finset.range N', 0.4/y*nd (kx y (n₀+j))*y^2*mono 2 0 (β+0.4*(n₀+j:ℤ)))-
      2*c*((∑ j ∈ Finset.range N, Tn k l c₀ c₁ k₀ κ m y β (n₀+j))+18*Tn k l c₀ c₁ k₀ κ m y β n₀+30*Tn k l c₀ c₁ k₀ κ m y β (n₀+N-1)) ≤
      halfPaid Φ+0.1994715*y*Real.exp (2*β-y^2)+farL y+5e-10 := by
  have k₀' : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have y₀ : 0 < y := by linarith only [hy]
  obtain ⟨i,s,e⟩ := mesh_N (k₀:=k₀) (κ:=κ) (m:=m) hy hy' k₀' hk' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ hc₀ hc₁ β (y/2)
  obtain ⟨i',s',e'⟩ := mesh_M hy β (y/2)
  have A₀ : 0 ≤ 2*c-c^2 := by nlinarith only [d₀,d₁]
  have p := half_low (N:=Nv k l c₀ c₁ k₀ κ m y β) (A:=2*c-c^2) (B:=2*c) h hy (by nlinarith only [sq_nonneg (c-1)]) (by positivity)
    (fun x => by rw [Nv_eq];exact fvL_nonneg hy k₀' h₀ h₁ l₀ l₁ x β) i' i (fun x x₀ hx => by
      have := low_paid (m:=m) (S:=Sx c₀ c₁ k₀ κ (y-x)) h v₀ hv hk hy hy' hr x₀ hx l₀ l₁ (Sx_nonneg h₀ h₁ _) (fun d => hS _ d (by linarith only [x₀])) (fun d => by
        refine hS'.trans ?_
        have : 1 ≤ Real.exp (-k₀*(y-x)) := Real.one_le_exp (by nlinarith only [a₀,d])
        have := mul_le_mul_of_nonneg_left this h₀
        have : 0 ≤ c₁*Real.exp (κ*(y-x)) := by positivity
        unfold Sx
        linarith only [this,‹c₀*1 ≤ _›]) rfl d₀
      unfold Nv
      rw [mul_pow] at this
      exact this)
  simp only [kx_eq,kx_t y₀,Nv_eq] at s e s' e'
  simp only [Nv_eq] at p
  have hh : 0 ≤ 0.4/y := by positivity
  have hs (n : ℤ) : kx y (n+1) = kx y n+0.4/y := by unfold kx;push_cast;ring
  have hs' (n : ℤ) : kx y (n-1) = kx y n-0.4/y := by unfold kx;push_cast;ring
  have mo {a b : ℤ} (hab : a ≤ b) : kx y a ≤ kx y b := by
    unfold kx
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have tx {x x' : ℝ} (hx : x ≤ x') : β+y*x-y^2/2 ≤ β+y*x'-y^2/2 := by linarith only [mul_le_mul_of_nonneg_left hx y₀.le]
  have hnn (n : ℤ) : 0 ≤ fvL k l c₀ c₁ k₀ κ m y (kx y n) (β+y*kx y n-y^2/2)*nd (kx y n) :=
    mul_nonneg (fvL_nonneg hy k₀' h₀ h₁ l₀ l₁ _ _) (nd_pos _).le
  have L := rateL_left (I:=Set.Iic (kx y n₀)) (m:=m) (β:=β) hy k₀' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ e₂ (fun x hx => hx) (fun x hx => (tx hx).trans (by rw [kx_t y₀];exact e₁))
  have R := rateL_right (I:=Set.Ici (kx y (n₀+N-1))) (m:=m) (β:=β) hy hy' k₀' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ (fun x hx => e₄.trans hx) (fun x hx => le_trans (by rw [kx_t y₀];exact e₃) (tx hx))
  have ex₁ : Real.exp (-(0.1375*y)*(0.4/y)) ≤ 0.947 := by
    rw [show -(0.1375*y)*(0.4/y) = -0.055 by field_simp;(try norm_num);(try ring)]
    have h : (1.056:ℝ) ≤ Real.exp 0.055 := by pexp
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h
  have ex₂ : Real.exp (-1*(0.4/y)) ≤ 0.9677 := by
    have h : (1.0335:ℝ) ≤ Real.exp 0.033 := by pexp
    have h' : 0.033 ≤ 0.4/y := by rw [le_div_iff₀ y₀];linarith only [hy']
    refine (Real.exp_le_exp.mpr (show -1*(0.4/y) ≤ -0.033 by linarith only [h'])).trans ?_
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h
  have W := window hnn (by simpa only [kx_t y₀] using s) n₀ N hN (ρ₁:=0.947) (ρ₂:=0.9677) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n hn => by
      rw [hs']
      refine (L.back hh (fun z hz => hz.2.trans (mo hn))).trans ?_
      exact mul_le_mul_of_nonneg_right ex₁ (hnn n))
    (fun n hn => by
      rw [hs]
      refine (R.go hh (fun z hz => (mo hn).trans hz.1)).trans ?_
      exact mul_le_mul_of_nonneg_right ex₂ (hnn n))
  have eT (n : ℤ) : Tn k l c₀ c₁ k₀ κ m y β n = 0.4/y*(fvL k l c₀ c₁ k₀ κ m y (kx y n) (β+0.4*n)*nd (kx y n)) := by unfold Tn;ring
  simp only [kx_t y₀] at W hnn
  have W' := mul_le_mul_of_nonneg_left W hh
  have w₁ := mul_le_mul_of_nonneg_right (show (0.947:ℝ)/(1-0.947) ≤ 18 by norm_num) (hnn n₀)
  have w₂ := mul_le_mul_of_nonneg_right (show (0.9677:ℝ)/(1-0.9677) ≤ 30 by norm_num) (hnn (n₀+N-1))
  have w₁ := mul_le_mul_of_nonneg_left w₁ hh
  have w₂ := mul_le_mul_of_nonneg_left w₂ hh
  have b₁' := (abs_le.mp e).1
  have b₂' := (abs_le.mp e').2
  have S₂ : ∑ j ∈ Finset.range N', sig (β+0.4*(n₀+j:ℤ))^2*nd (kx y (n₀+j)) ≤ ∑' n : ℤ, sig (β+0.4*n)^2*nd (kx y n) := by
    have := s'.sum_le_tsum ((Finset.range N').image fun j : ℕ => n₀+j) (fun n _ => mul_nonneg (sq_nonneg _) (nd_pos _).le)
    rwa [sum_image (fun a _ b _ h => by simpa using h)] at this
  have eM : ∑ j ∈ Finset.range N', 0.4/y*nd (kx y (n₀+j))*y^2*mono 2 0 (β+0.4*(n₀+j:ℤ)) = 0.4/y*(∑ j ∈ Finset.range N', sig (β+0.4*(n₀+j:ℤ))^2*nd (kx y (n₀+j)))*y^2 := by
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold mono;ring
  rw [eM]
  simp only [eT]
  rw [←mul_sum]
  have S₃ := mul_le_mul_of_nonneg_left S₂ hh
  have u₁ : 0.4/y*(∑ j ∈ Finset.range N', sig (β+0.4*(n₀+j:ℤ))^2*nd (kx y (n₀+j))) ≤ (∫ x, sig (β+y*x-y^2/2)^2*nd x)+1.6e-17 := by linarith only [S₃,b₂']
  have y₂ : y^2 ≤ 146.41 := by nlinarith only [hy',y₀]
  have A₁ : 2*c-c^2 ≤ 1 := by nlinarith only [sq_nonneg (c-1)]
  have u₂ := mul_le_mul_of_nonneg_left u₁ (mul_nonneg A₀ (sq_nonneg y))
  have u₃ : (2*c-c^2)*y^2 ≤ 1*146.41 := mul_le_mul A₁ y₂ (sq_nonneg _) zero_le_one
  have T' : 0.4/y*(∑ j ∈ Finset.range N, fvL k l c₀ c₁ k₀ κ m y (kx y (n₀+j)) (β+0.4*(n₀+j:ℤ))*nd (kx y (n₀+j)))+18*(0.4/y*(fvL k l c₀ c₁ k₀ κ m y (kx y n₀) (β+0.4*n₀)*nd (kx y n₀)))+
      30*(0.4/y*(fvL k l c₀ c₁ k₀ κ m y (kx y (n₀+N-1)) (β+0.4*(n₀+N-1:ℤ))*nd (kx y (n₀+N-1)))) ≥ (∫ x, fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x)-2.2e-10 := by
    linarith only [W',w₁,w₂,b₁']
  have u₄ := mul_le_mul_of_nonneg_left T' (show 0 ≤ 2*c by positivity)
  linarith only [u₂,u₃,u₄,p,d₁]

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17LC -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 10: functions of the gap `y` that are logarithmically
convex up to `ρ` on a short cell; every weight of a fixed knot is one, so it lies below its chord. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {a b c d ρ σ θ x y k s : ℝ} {f g f' f'' g' g'' : ℝ → ℝ}

theorem chord_on (h₀ : a ≤ b) (d₁ : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (d₂ : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Icc a b, -c ≤ f'' x) (u₀ : 0 ≤ θ) (u₁ : θ ≤ 1) :
    f ((1-θ)*a+θ*b) ≤ (1-θ)*f a+θ*f b+c*(θ*(1-θ))*(b-a)^2/2 := by
  let g := fun x : ℝ => f x+c*x^2/2
  have fd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt g (f' x+c*x) x := by
    have h₂ := (d₁ x hx).fun_add (((hasDerivAt_pow 2 x).const_mul c).div_const 2)
    refine HasDerivAt.congr_deriv h₂ ?_
    push_cast
    ring
  have gd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (fun x => f' x+c*x) (f'' x+c) x := by
    have h₂ := (d₂ x hx).fun_add ((hasDerivAt_id' x).const_mul c)
    refine HasDerivAt.congr_deriv h₂ ?_
    ring
  have hc : ConvexOn ℝ (Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f':=fun x => f' x+c*x) (f'':=fun x => f'' x+c)
      (fun x hx => (fd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (fd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => (gd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    linarith only [hC x (interior_subset hx)]
  have k := hc.2 (left_mem_Icc.mpr h₀) (right_mem_Icc.mpr h₀) (sub_nonneg.mpr u₁) u₀ (by ring)
  simp only [smul_eq_mul,g] at k
  linarith only [k]

/-- `g` lies below `e^{ρ θ (1-θ)}` times the geometric mean of its end values. -/
def LC (a b ρ : ℝ) (g : ℝ → ℝ) : Prop := 0 < g a ∧ 0 < g b ∧
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → g ((1-θ)*a+θ*b) ≤ Real.exp (ρ*(θ*(1-θ)))*(g a^(1-θ)*g b^θ)

theorem LC.mono (h : LC a b ρ g) (hr : ρ ≤ σ) : LC a b σ g :=
  ⟨h.1,h.2.1,fun θ h₀ h₁ => (h.2.2 θ h₀ h₁).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (mul_nonneg h₀ (sub_nonneg.mpr h₁))))
    (mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.2.1.le _)))⟩
theorem LC.mul (hf : LC a b ρ f) (hg : LC a b σ g) (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 0 ≤ g ((1-θ)*a+θ*b)) : LC a b (ρ+σ) (fun x => f x*g x) := by
  refine ⟨mul_pos hf.1 hg.1,mul_pos hf.2.1 hg.2.1,fun θ h₀ h₁ => ?_⟩
  have := mul_le_mul (hf.2.2 θ h₀ h₁) (hg.2.2 θ h₀ h₁) (h θ h₀ h₁) (by have := hf.1;have := hf.2.1;positivity)
  refine this.trans (le_of_eq ?_)
  rw [Real.mul_rpow hf.1.le hg.1.le,Real.mul_rpow hf.2.1.le hg.2.1.le,add_mul,Real.exp_add]
  ring
theorem holder_two {p q r s : ℝ} (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (s₀ : 0 < s) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    p^(1-θ)*q^θ+r^(1-θ)*s^θ ≤ (p+r)^(1-θ)*(q+s)^θ := by
  have P : 0 < p+r := add_pos p₀ r₀
  have Q : 0 < q+s := add_pos q₀ s₀
  have h₂ := sub_nonneg.mpr h₁
  have k₁ := Real.geom_mean_le_arith_mean2_weighted h₂ h₀ (div_nonneg p₀.le P.le) (div_nonneg q₀.le Q.le) (by ring)
  have k₂ := Real.geom_mean_le_arith_mean2_weighted h₂ h₀ (div_nonneg r₀.le P.le) (div_nonneg s₀.le Q.le) (by ring)
  rw [Real.div_rpow p₀.le P.le,Real.div_rpow q₀.le Q.le] at k₁
  rw [Real.div_rpow r₀.le P.le,Real.div_rpow s₀.le Q.le] at k₂
  have w₁ := Real.rpow_pos_of_pos P (1-θ)
  have w₂ := Real.rpow_pos_of_pos Q θ
  have e : (1-θ)*(p/(p+r))+θ*(q/(q+s))+((1-θ)*(r/(p+r))+θ*(s/(q+s))) = 1 := by field_simp;(try ring)
  have k := add_le_add k₁ k₂
  rw [e,div_mul_div_comm,div_mul_div_comm,←add_div,div_le_one (mul_pos w₁ w₂)] at k
  exact k
theorem LC.add (hf : LC a b ρ f) (hg : LC a b ρ g) : LC a b ρ (fun x => f x+g x) := by
  refine ⟨add_pos hf.1 hg.1,add_pos hf.2.1 hg.2.1,fun θ h₀ h₁ => ?_⟩
  refine (add_le_add (hf.2.2 θ h₀ h₁) (hg.2.2 θ h₀ h₁)).trans ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (holder_two hf.1 hf.2.1 hg.1 hg.2.1 h₀ h₁) (Real.exp_pos _).le
theorem LC.expo {h : ℝ → ℝ} (H : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → h ((1-θ)*a+θ*b) ≤ (1-θ)*h a+θ*h b+ρ*(θ*(1-θ))) : LC a b ρ (fun x => Real.exp (h x)) := by
  refine ⟨Real.exp_pos _,Real.exp_pos _,fun θ h₀ h₁ => ?_⟩
  rw [←Real.exp_mul,←Real.exp_mul,←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [H θ h₀ h₁])
theorem LC.const (hc : 0 < c) : LC a b 0 (fun _ => c) := by
  refine ⟨hc,hc,fun θ h₀ h₁ => ?_⟩
  rw [←Real.rpow_add hc,sub_add_cancel,Real.rpow_one,zero_mul,Real.exp_zero,one_mul]
theorem LC.congr (h : LC a b ρ f) (e : ∀ x, g x = f x) : LC a b ρ g := by
  have : g = f := funext e
  rwa [this]

/-- From two derivatives: `g'^2-g g'' ≤ c g^2`. -/
theorem LC.of (hab : a ≤ b) (p : ∀ x ∈ Icc a b, 0 < g x) (d₁ : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (d₂ : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hc : ∀ x ∈ Icc a b, g' x^2-g x*g'' x ≤ c*g x^2) (hr : c*(b-a)^2/2 ≤ ρ) : LC a b ρ g := by
  have ma := left_mem_Icc.mpr hab
  have mb := right_mem_Icc.mpr hab
  refine ⟨p a ma,p b mb,fun θ h₀ h₁ => ?_⟩
  have hx : (1-θ)*a+θ*b ∈ Icc a b := ⟨by nlinarith only [h₀,h₁,hab],by nlinarith only [h₀,h₁,hab]⟩
  have k := chord_on (f:=fun x => Real.log (g x)) (f':=fun x => g' x/g x) (f'':=fun x => (g'' x*g x-g' x*g' x)/g x^2) (c:=c) hab
    (fun x hx => (d₁ x hx).log (p x hx).ne') (fun x hx => (d₂ x hx).div (d₁ x hx) (p x hx).ne')
    (fun x hx => by
      have := pow_pos (p x hx) 2
      rw [le_div_iff₀ this]
      linarith only [hc x hx]) h₀ h₁
  rw [←Real.exp_log (p _ hx),←Real.exp_log (p a ma),←Real.exp_log (p b mb),←Real.exp_mul,←Real.exp_mul,←Real.exp_add,←Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right hr (mul_nonneg h₀ (sub_nonneg.mpr h₁))
  linarith only [k,this]

/-- The chord. -/
theorem LC.chord (h : LC a b ρ g) (r₀ : 0 ≤ ρ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) {E : ℝ} (hE : Real.exp (ρ/4) ≤ E) :
    g ((1-θ)*a+θ*b) ≤ E*((1-θ)*g a+θ*g b) := by
  have k := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr h₁) h₀ h.1.le h.2.1.le (by ring)
  have e : Real.exp (ρ*(θ*(1-θ))) ≤ E := (Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left (quarter θ) r₀;linarith only [this])).trans hE
  refine (h.2.2 θ h₀ h₁).trans (mul_le_mul e k ?_ ((Real.exp_pos _).le.trans hE))
  exact mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.2.1.le _)

/-! ### The knot as a function of the gap -/
def kv (s y : ℝ) : ℝ := y/2+s/y
theorem kx_kv (y : ℝ) (n : ℤ) : kx y n = kv (0.4*n) y := rfl
theorem kv_d (s : ℝ) (hy : 0 < y) : HasDerivAt (kv s) (1/2-s/y^2) y := by
  have h := ((hasDerivAt_id' y).div_const 2).fun_add ((hasDerivAt_inv hy.ne').const_mul s)
  refine HasDerivAt.congr_deriv h ?_
  field_simp;(try ring)
theorem kv_d2 (s : ℝ) (hy : 0 < y) : HasDerivAt (fun y => 1/2-s/y^2) (2*s/y^3) y := by
  have h := (((hasDerivAt_pow 2 y).fun_inv (by positivity : y^2 ≠ 0)).const_mul s).const_sub (1/2)
  refine HasDerivAt.congr_deriv h ?_
  push_cast
  field_simp;(try ring)

/-- What is known of the knot on the cell. -/
structure Cell (a b s : ℝ) : Prop where
  a₀ : 4.2 ≤ a
  ab : a ≤ b
  bb : b-a ≤ 0.01
  s₁ : -(1.34*a^2) ≤ s
  s₂ : s ≤ 1.34*a^2

theorem Cell.at (h : Cell a b s) (hy : y ∈ Icc a b) : 4.2 ≤ y ∧ ∃ w : ℝ, s = w*y^2 ∧ -1.34 ≤ w ∧ w ≤ 1.34 := by
  have y₀ : 4.2 ≤ y := h.a₀.trans hy.1
  have p : 0 < y^2 := by positivity
  have q : a^2 ≤ y^2 := pow_le_pow_left₀ (by linarith only [h.a₀]) hy.1 2
  refine ⟨y₀,s/y^2,by field_simp,?_,?_⟩
  · rw [le_div_iff₀ p];linarith only [h.s₁,q]
  rw [div_le_iff₀ p];linarith only [h.s₂,q]
theorem Cell.sq (h : Cell a b s) {c : ℝ} (hc : 0 ≤ c) : c*(b-a)^2/2 ≤ c*5e-5 := by
  have := pow_le_pow_left₀ (sub_nonneg.mpr h.ab) h.bb 2
  have := mul_le_mul_of_nonneg_left this hc
  norm_num at this ⊢
  linarith only [this]
theorem Cell.neg (h : Cell a b s) : Cell a b (-s) := ⟨h.a₀,h.ab,h.bb,by linarith only [h.s₂],by linarith only [h.s₁]⟩
theorem kv_neg (s : ℝ) (y : ℝ) : y-kv s y = kv (-s) y := by unfold kv;ring

/-- `e^{c x}` with `|c| ≤ 3`. -/
theorem lc_exp (h : Cell a b s) (hc : -3 ≤ c) (hc' : c ≤ 3) : LC a b (|c| *0.64*5e-5) (fun y => Real.exp (c*kv s y)) := by
  refine LC.expo fun θ h₀ h₁ => ?_
  have k := chord_on (f:=fun y => c*kv s y) (f':=fun y => c*(1/2-s/y^2)) (f'':=fun y => c*(2*s/y^3)) (c:=|c| *0.64) (θ:=θ) h.ab
    (fun y hy => (kv_d s (by linarith only [(h.at hy).1])).const_mul c) (fun y hy => (kv_d2 s (by linarith only [(h.at hy).1])).const_mul c)
    (fun y hy => by
      obtain ⟨y₀,w,rfl,w₁,w₂⟩ := h.at hy
      have p : 0 < y := by linarith only [y₀]
      have e : 2*(w*y^2)/y^3 = 2*w/y := by field_simp;(try ring)
      beta_reduce
      rw [e]
      have : |2*w/y| ≤ 0.64 := by
        rw [abs_div,abs_of_pos p,div_le_iff₀ p]
        exact abs_le.mpr ⟨by linarith only [w₁,y₀],by linarith only [w₂,y₀]⟩
      have h₂ := mul_le_mul_of_nonneg_left this (abs_nonneg c)
      rw [←abs_mul] at h₂
      linarith only [h₂,neg_abs_le (c*(2*w/y))]) h₀ h₁
  refine k.trans ?_
  have := mul_le_mul_of_nonneg_right (h.sq (show 0 ≤ |c| *0.64 by positivity)) (mul_nonneg h₀ (sub_nonneg.mpr h₁))
  linarith only [this]

theorem lc_nd (h : Cell a b s) : LC a b (5.64*5e-5) (fun y => nd (kv s y)) := by
  have w : LC a b (5.64*5e-5) (fun y => Real.exp (-(kv s y^2/2))) := by
    refine LC.expo fun θ h₀ h₁ => ?_
    have k := chord_on (f:=fun y => -(kv s y^2/2)) (f':=fun y => -(kv s y*(1/2-s/y^2))) (f'':=fun y => -((1/2-s/y^2)*(1/2-s/y^2)+kv s y*(2*s/y^3))) (c:=5.64) (θ:=θ) h.ab
      (fun y hy => by
        have := (((kv_d s (y:=y) (by linarith only [(h.at hy).1])).fun_pow 2).div_const 2).fun_neg
        refine HasDerivAt.congr_deriv this ?_
        push_cast;ring)
      (fun y hy => ((kv_d s (by linarith only [(h.at hy).1])).fun_mul (kv_d2 s (by linarith only [(h.at hy).1]))).fun_neg)
      (fun y hy => by
        obtain ⟨y₀,w,rfl,w₁,w₂⟩ := h.at hy
        have p : 0 < y := by linarith only [y₀]
        have e : (1/2-w*y^2/y^2)*(1/2-w*y^2/y^2)+kv (w*y^2) y*(2*(w*y^2)/y^3) = 1/4+3*w^2 := by unfold kv;field_simp;(try ring)
        beta_reduce
        rw [e]
        nlinarith only [w₁,w₂]) h₀ h₁
    refine k.trans ?_
    have := mul_le_mul_of_nonneg_right (h.sq (show (0:ℝ) ≤ 5.64 by norm_num)) (mul_nonneg h₀ (sub_nonneg.mpr h₁))
    linarith only [this]
  have p : 0 < (√(2*Real.pi))⁻¹ := by have := Real.pi_pos;positivity
  exact ((LC.const p).mul w (fun θ _ _ => (Real.exp_pos _).le)).mono (by norm_num)

theorem Cell.pos (h : Cell a b s) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : (1-θ)*a+θ*b ∈ Icc a b := by
  have := h.ab
  exact ⟨by nlinarith only [h₀,h₁,this],by nlinarith only [h₀,h₁,this]⟩

theorem lc_id (h : Cell a b s) : LC a b (0.64*5e-5) (fun y => y) :=
  LC.of (g':=fun _ => 1) (g'':=fun _ => 0) (c:=0.64) h.ab (fun y hy => by linarith only [(h.at hy).1]) (fun y _ => hasDerivAt_id y) (fun y _ => hasDerivAt_const y 1)
    (fun y hy => by have := (h.at hy).1;nlinarith only [this]) (h.sq (by norm_num))
theorem lc_inv (h : Cell a b s) : LC a b 0 (fun y => 0.4/y) := by
  have w : LC a b 0 (fun y => y⁻¹) := by
    refine LC.of (g':=fun y => -(y^2)⁻¹) (g'':=fun y => 2/y^3) (c:=0) h.ab (fun y hy => inv_pos.mpr (by linarith only [(h.at hy).1]))
      (fun y hy => hasDerivAt_inv (by linarith only [(h.at hy).1])) (fun y hy => ?_) (fun y hy => ?_) (by simp)
    · have p : 0 < y := by linarith only [(h.at hy).1]
      have := ((hasDerivAt_pow 2 y).fun_inv (by positivity : y^2 ≠ 0)).fun_neg
      refine HasDerivAt.congr_deriv this ?_
      push_cast;field_simp;(try ring)
    have p : 0 < y := by linarith only [(h.at hy).1]
    have : (-(y^2)⁻¹)^2-y⁻¹*(2/y^3) = -(y^2)⁻¹^2 := by field_simp;(try ring)
    rw [this,zero_mul]
    exact neg_nonpos.mpr (by positivity)
  exact ((LC.const (show (0:ℝ) < 0.4 by norm_num)).mul w (fun θ h₀ h₁ => (inv_pos.mpr (by linarith only [(h.at (h.pos h₀ h₁)).1])).le)).mono (by norm_num)

theorem lc_A (h : Cell a b s) (hk : 0 < k) : LC a b (0.64*5e-5) (fun y => Ax k y (kv s y)) := by
  have w := (LC.const (a:=a) (b:=b) (show 0 < k*0.65 by positivity)).mul (lc_exp h.neg (c:=-1) (by norm_num) (by norm_num)) (fun _ _ _ => (Real.exp_pos _).le)
  refine ((lc_id h).add (w.mono (by norm_num))).congr fun y => ?_
  unfold Ax hC
  rw [kv_neg,neg_one_mul];ring

theorem lc_H (h : Cell a b s) (hk : 0 < k) : LC a b (8.6*5e-5) (fun y => Hx k (kv s y)) := by
  have w : LC a b (8.6*5e-5) (fun y => hA (kv s y)) := by
    have d₂ (z : ℝ) : HasDerivAt hA' (1/4*(hA z+2)) z := by
      have h := ((half_d (1/2) z).const_mul 0.8825).fun_sub ((half_d (-(1/2)) z).const_mul 0.325)
      have e : (fun z => 0.8825*Real.exp (1/2*z)-0.325*Real.exp (-(1/2)*z)) = hA' := by funext z;unfold hA';ring_nf
      rw [e] at h
      refine HasDerivAt.congr_deriv h ?_
      unfold hA
      ring_nf
    refine LC.of (g':=fun y => hA' (kv s y)*(1/2-s/y^2)) (g'':=fun y => 1/4*(hA (kv s y)+2)*(1/2-s/y^2)*(1/2-s/y^2)+hA' (kv s y)*(2*s/y^3)) (c:=8.6) h.ab
      (fun y _ => by linarith only [hA_low (kv s y)]) (fun y hy => (hA_deriv _).comp y (kv_d s (by linarith only [(h.at hy).1])))
      (fun y hy => ((d₂ _).comp y (kv_d s (by linarith only [(h.at hy).1]))).fun_mul (kv_d2 s (by linarith only [(h.at hy).1]))) (fun y hy => ?_) (h.sq (by norm_num))
    obtain ⟨y₀,w,rfl,w₁,w₂⟩ := h.at hy
    have p : 0 < y := by linarith only [y₀]
    obtain ⟨b₁,b₂⟩ := hA'_abs (kv (w*y^2) y)
    have b₀ := hA_low (kv (w*y^2) y)
    have e₁ : w*y^2/y^2 = w := by field_simp
    have e₂ : 2*(w*y^2)/y^3 = 2*w/y := by field_simp;(try ring)
    beta_reduce
    rw [e₁,e₂]
    generalize hA (kv (w*y^2) y) = A at *
    generalize hA' (kv (w*y^2) y) = B at *
    have z₁ : |2*w/y| ≤ 0.64 := by
      rw [abs_div,abs_of_pos p,div_le_iff₀ p]
      exact abs_le.mpr ⟨by linarith only [w₁,y₀],by linarith only [w₂,y₀]⟩
    generalize 2*w/y = z at *
    have A₀ : 0 ≤ A := by linarith only [b₀]
    have c₁ : |B| ≤ 1.5*A := abs_le.mpr ⟨b₁,b₂⟩
    have c₂ : B^2 ≤ 2.25*A^2 := by
      have := pow_le_pow_left₀ (abs_nonneg B) c₁ 2
      rw [sq_abs] at this;linarith only [this]
    have c₃ : (1/2-w)^2 ≤ 3.3856 := by nlinarith only [w₁,w₂]
    have c₄ : |B*z| ≤ 1.5*A*0.64 := by rw [abs_mul];exact mul_le_mul c₁ z₁ (abs_nonneg _) (by positivity)
    have c₅ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le c₄) A₀
    have c₆ := mul_le_mul c₂ c₃ (sq_nonneg _) (by positivity)
    have c₇ : 0 ≤ A*(1/4*(A+2)*(1/2-w)*(1/2-w)) := by
      have : 0 ≤ (1/2-w)^2 := sq_nonneg _
      have e : A*(1/4*(A+2)*(1/2-w)*(1/2-w)) = A*(1/4*(A+2))*(1/2-w)^2 := by ring
      rw [e];positivity
    linarith only [c₅,c₆,c₇,sq_nonneg A]
  exact ((LC.const hk).mul w (fun θ _ _ => by linarith only [hA_low (kv s ((1-θ)*a+θ*b))])).mono (by norm_num)

theorem lc_BD (h : Cell a b s) : LC a b (42.3*5e-5) (fun y => y*hB (y-kv s y)+hD (y-kv s y)) := by
  have t := h.neg
  have e : (fun y => y*hB (y-kv s y)+hD (y-kv s y)) = fun y => y*hB (kv (-s) y)+hD (kv (-s) y) := funext fun y => by rw [kv_neg]
  rw [e]
  generalize -s = s' at *
  clear e h
  let hB2 := fun z : ℝ => 0.8825*Real.exp (z/2)+3.5*Real.exp (-z)
  have d₂ (z : ℝ) : HasDerivAt hB' (hB2 z) z := by
    have h := (((half_d (1/2) z).const_mul 1.765).sub_const 2).fun_sub ((half_d (-1) z).const_mul 3.5)
    have e : (fun z => 1.765*Real.exp (1/2*z)-2-3.5*Real.exp (-1*z)) = hB' := by funext z;unfold hB';ring_nf
    rw [e] at h
    refine HasDerivAt.congr_deriv h ?_
    simp only [hB2]
    ring_nf
  have d₃ (z : ℝ) : HasDerivAt hD' (1/4*(hD z+2)) z := by
    have h := ((half_d (-(1/2)) z).const_mul 0.8825).fun_neg
    have e : (fun z => -(0.8825*Real.exp (-(1/2)*z))) = hD' := by funext z;unfold hD';ring_nf
    rw [e] at h
    refine HasDerivAt.congr_deriv h ?_
    unfold hD
    ring_nf
  refine LC.of (g':=fun y => (1*hB (kv s' y)+y*(hB' (kv s' y)*(1/2-s'/y^2)))+hD' (kv s' y)*(1/2-s'/y^2))
    (g'':=fun y => (1*(hB' (kv s' y)*(1/2-s'/y^2))+(1*(hB' (kv s' y)*(1/2-s'/y^2))+y*(hB2 (kv s' y)*(1/2-s'/y^2)*(1/2-s'/y^2)+hB' (kv s' y)*(2*s'/y^3))))+
      (1/4*(hD (kv s' y)+2)*(1/2-s'/y^2)*(1/2-s'/y^2)+hD' (kv s' y)*(2*s'/y^3))) (c:=42.3) t.ab
    (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (t.sq (by norm_num))
  · have h₁ := hD_hB (kv s' y)
    have h₂ := hB_low (kv s' y)
    have h₃ := mul_le_mul_of_nonneg_right (t.at hy).1 (by linarith only [h₂] : 0 ≤ hB (kv s' y))
    linarith only [h₁,h₂,h₃]
  · have k := kv_d s' (y:=y) (by linarith only [(t.at hy).1])
    exact ((hasDerivAt_id' y).fun_mul ((hB_deriv _).comp y k)).fun_add ((hD_deriv _).comp y k)
  · have k := kv_d s' (y:=y) (by linarith only [(t.at hy).1])
    have k' := kv_d2 s' (y:=y) (by linarith only [(t.at hy).1])
    exact (((hB_deriv _).comp y k).const_mul 1 |>.fun_add ((hasDerivAt_id' y).fun_mul (((d₂ _).comp y k).fun_mul k'))).fun_add (((d₃ _).comp y k).fun_mul k')
  obtain ⟨y₀,w,rfl,w₁,w₂⟩ := t.at hy
  have p : 0 < y := by linarith only [y₀]
  obtain ⟨b₁,b₂⟩ := hB'_abs (kv (w*y^2) y)
  have b₀ := hB_low (kv (w*y^2) y)
  have b₃ := hD_hB (kv (w*y^2) y)
  have b₄ : hD' (kv (w*y^2) y) = -(1/2)*(hD (kv (w*y^2) y)+2) := by unfold hD hD';ring
  have b₅ : -2 ≤ hD (kv (w*y^2) y) := by unfold hD;linarith only [Real.exp_pos (-((kv (w*y^2) y)/2))]
  have b₆ : 0 ≤ hB2 (kv (w*y^2) y) := by simp only [hB2];positivity
  have e₁ : w*y^2/y^2 = w := by field_simp
  have e₂ : 2*(w*y^2)/y^3 = 2*w/y := by field_simp;(try ring)
  beta_reduce
  rw [e₁,e₂,b₄]
  generalize hB (kv (w*y^2) y) = A at *
  generalize hB' (kv (w*y^2) y) = B at *
  generalize hB2 (kv (w*y^2) y) = C at *
  generalize hD (kv (w*y^2) y) = D at *
  have z₁ : |2*w/y| ≤ 0.64 := by
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    exact abs_le.mpr ⟨by linarith only [w₁,y₀],by linarith only [w₂,y₀]⟩
  generalize 2*w/y = z at *
  have x₁ : |1/2-w| ≤ 1.84 := abs_le.mpr ⟨by linarith only [w₂],by linarith only [w₁]⟩
  generalize 1/2-w = X at *
  obtain ⟨G,hG⟩ : ∃ G, G = y*A+D := ⟨_,rfl⟩
  rw [←hG]
  have A₀ : 0 ≤ A := by linarith only [b₀]
  have q₁ : 4.2*A ≤ y*A := mul_le_mul_of_nonneg_right y₀ A₀
  have g₁ : y*A ≤ 1.33334*G := by linarith only [q₁,b₃,hG,A₀]
  have G₀ : 0 ≤ G := by linarith only [hG,q₁,b₃,A₀]
  have g₂ : A ≤ 0.31747*G := by linarith only [g₁,q₁,G₀]
  have g₃ : D+2 ≤ G := by linarith only [hG,q₁,b₀]
  have B₁ : |B| ≤ 2*A := abs_le.mpr ⟨by linarith only [b₁],by linarith only [b₂]⟩
  have B₂ : |B| ≤ 2*(0.31747*G) := B₁.trans (by linarith only [g₂])
  have B₃ : |y*B| ≤ 2*(1.33334*G) := by
    rw [abs_mul,abs_of_pos p]
    linarith only [mul_le_mul_of_nonneg_left B₁ p.le,g₁]
  have D₁ : |(-(1/2)*(D+2))| ≤ 1/2*G := abs_le.mpr ⟨by linarith only [g₃],by linarith only [b₅,G₀]⟩
  have t₁ : |y*B*X| ≤ 2*(1.33334*G)*1.84 := by rw [abs_mul];exact mul_le_mul B₃ x₁ (abs_nonneg _) (by positivity)
  have t₂ : |(-(1/2)*(D+2))*X| ≤ 1/2*G*1.84 := by rw [abs_mul];exact mul_le_mul D₁ x₁ (abs_nonneg _) (by positivity)
  have t₃ : |B*X| ≤ 2*(0.31747*G)*1.84 := by rw [abs_mul];exact mul_le_mul B₂ x₁ (abs_nonneg _) (by positivity)
  have t₄ : |y*B*z| ≤ 2*(1.33334*G)*0.64 := by rw [abs_mul];exact mul_le_mul B₃ z₁ (abs_nonneg _) (by positivity)
  have t₅ : |(-(1/2)*(D+2))*z| ≤ 1/2*G*0.64 := by rw [abs_mul];exact mul_le_mul D₁ z₁ (abs_nonneg _) (by positivity)
  have s₁ : |1*A+y*(B*X)+(-(1/2)*(D+2))*X| ≤ 6.1447*G := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [neg_le_of_abs_le t₁,neg_le_of_abs_le t₂,A₀,G₀]
    linarith only [le_of_abs_le t₁,le_of_abs_le t₂,g₂,G₀]
  have s₂ := pow_le_pow_left₀ (abs_nonneg _) s₁ 2
  rw [sq_abs] at s₂
  have s₃ : -(4.3636*G) ≤ (1*(B*X)+(1*(B*X)+y*(C*X*X+B*z)))+(1/4*(D+2)*X*X+(-(1/2)*(D+2))*z) := by
    have u₁ : 0 ≤ y*(C*(X*X)) := mul_nonneg p.le (mul_nonneg b₆ (mul_self_nonneg X))
    have u₂ : 0 ≤ 1/4*(D+2)*(X*X) := mul_nonneg (by linarith only [b₅]) (mul_self_nonneg X)
    linarith only [neg_le_of_abs_le t₃,neg_le_of_abs_le t₄,neg_le_of_abs_le t₅,u₁,u₂,G₀]
  have s₄ := mul_le_mul_of_nonneg_left s₃ G₀
  nlinarith only [s₂,s₄,sq_nonneg G]

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17Tab -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 4: tables of the monomials on the grid `t = m/10`
in units of `2^-44`; between two nodes the chord of the table is a bound. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 2000
variable {t u : ℝ} {i j n T : ℕ}

theorem enc_ok (hT : EOK T) (hn : n < 1001) :
    Enc (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))) ((n:ℝ)/10) ((n+1:ℕ)/10) := by
  have a₁ := pLo_ok hT (show n < 1002 by omega)
  have a₂ := pHi_ok hT (show n+1 < 1002 by omega)
  have b₁ (t : ℝ) (ht : t ∈ Icc ((n:ℝ)/10) ((n+1:ℕ)/10)) : (pLo T n:ℝ) ≤ sig t*2^64 :=
    a₁.trans (mul_le_mul_of_nonneg_right (sig_mono ht.1) (by positivity))
  have b₂ (t : ℝ) (ht : t ∈ Icc ((n:ℝ)/10) ((n+1:ℕ)/10)) : sig t*2^64 ≤ pHi T (n+1) :=
    (mul_le_mul_of_nonneg_right (sig_mono ht.2) (by positivity)).trans a₂
  refine ⟨b₁,b₂,fun t ht => ?_,fun t ht => ?_⟩
  · have := sub_real S64 (pLo T n)
    rw [S64_eq] at this
    linarith only [this,b₁ t ht]
  have k := b₂ t ht
  rcases le_total S64 (pHi T (n+1)) with h|h
  · rw [show Nat.sub S64 (pHi T (n+1)) = 0 from Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg (sig_co t).le (by positivity)
  rw [show ((Nat.sub S64 (pHi T (n+1)):ℕ):ℝ) = S64-pHi T (n+1) from Nat.cast_sub h,S64_eq]
  linarith only [k]

def K928 : ℕ := 272225893536750770770699685945414569164800
theorem K928_eq : (K928:ℝ) = 800*2^128 := by unfold K928;norm_num

/-! ### Upper tables -/
/-- `mono (node)+C/800 ≤ D*2^-44`. -/
def nodeUp (i j P Q C D : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul K928 (pw i j P Q)) C) (Nat.shiftLeft (Nat.mul 800 D) (Nat.add (Nat.mul 64 (Nat.add i j)) 84))
theorem nodeUp_ok {P Q C D : ℕ} (h : nodeUp i j P Q C D = true) (hp : sig t*2^64 ≤ P) (hq : (1-sig t)*2^64 ≤ Q) :
    mono i j t+(C:ℝ)/(2^64)^(i+j+2)/800 ≤ D/2^44 := by
  have h := le_of_ble h
  have h : ((Nat.add (Nat.mul K928 (pw i j P Q)) C:ℕ):ℝ) ≤ _ := Nat.cast_le.mpr h
  rw [shl_eq,Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,K928_eq,Nat.add_eq,Nat.mul_eq,Nat.add_eq] at h
  have k := pw_hi (i:=i) (j:=j) hp hq
  have e : (2:ℝ)^(64*(i+j)+84) = (2^64)^(i+j)*2^84 := by rw [pow_add,pow_mul]
  rw [e] at h
  have s : (0:ℝ) < (2^64)^(i+j) := by positivity
  rw [pow_add]
  generalize ((2:ℝ)^64)^(i+j) = S at *
  rw [div_div,le_div_iff₀ (by positivity),add_mul]
  have : (C:ℝ)/(S*(2^64)^2*800)*2^44 = C/S/2^84/800 := by field_simp;(try ring)
  rw [this]
  have k' : mono i j t ≤ (pw i j P Q:ℝ)/S := (le_div_iff₀ s).mpr k
  have h' : 800*2^128*((pw i j P Q:ℝ)/S)+C/S ≤ 800*D*2^84 := by
    rw [←mul_div_assoc,←add_div,div_le_iff₀ s]
    push_cast at h
    linarith only [h]
  have h'' : (C:ℝ)/S/2^84/800 = (C:ℝ)/S/(2^84*800) := by rw [div_div]
  rw [h'']
  have : (C:ℝ)/S/(2^84*800)*(2^84*800) = C/S := by field_simp;(try ring)
  linarith only [this,h',k']

/-- Test of one cell `[n/10,(n+1)/10]`; the enclosures are passed as arguments. -/
def cellUp (i j D₀ D₁ P₀ P₁ Q₀ Q₁ : ℕ) : Bool := force (cUp i j P₀ P₁ Q₀ Q₁) fun C =>
  also (nodeUp i j (Nat.add P₀ 2) Q₀ C D₀) (nodeUp i j P₁ (Nat.add Q₁ 2) C D₁)
def testUp (T i j n D₀ D₁ : ℕ) : Bool := force (pLo T n) fun p => force (pHi T (Nat.succ n)) fun q =>
  cellUp i j D₀ D₁ p q (Nat.sub S64 p) (Nat.sub S64 q)

/-- The two enclosures of one node differ by at most two units. -/
theorem gap_ok (hT : EOK T) (hn : n < 1002) : pHi T n ≤ pLo T n+2 := by
  unfold pHi pLo
  have h := (hT n hn).1
  have h' := (hT n hn).2
  set A := Nat.add S100 (Nat.sub (atE T n) 1048576) with hA
  set B := Nat.add S100 (atE T n) with hB
  have a₀ : S100 ≤ A := Nat.le_add_right _ _
  have ab : B ≤ A+1048576 := by
    have : atE T n ≤ Nat.sub (atE T n) 1048576+1048576 := Nat.sub_le_iff_le_add.mp le_rfl
    rw [hA,hB,Nat.add_eq,Nat.add_eq];omega
  have a₁ : 0 < A := lt_of_lt_of_le S_pos a₀
  have b₁ : 0 < B := S100_pos _
  change (V164/A).succ ≤ V164/B+2
  have e : V164/A ≤ V164/B+1 := by
    have h₁ : V164/A*A ≤ V164 := Nat.div_mul_le_self _ _
    have h₂ : V164 < V164/B*B+B := Nat.lt_div_mul_add b₁
    have h₃ : V164/A ≤ S64 := by
      apply Nat.div_le_of_le_mul
      have : V164 = S100*S64 := by unfold V164 S100 S64;norm_num
      rw [this]
      exact Nat.mul_le_mul_right _ a₀
    by_contra hc
    have hc : V164/B+2 ≤ V164/A := by omega
    have h₄ : V164/A*B ≤ V164/A*A+S64*1048576 := by
      calc V164/A*B ≤ V164/A*(A+1048576) := Nat.mul_le_mul_left _ ab
        _ = V164/A*A+V164/A*1048576 := by ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ h₃) _
    have h₅ : (V164/B+2)*B ≤ V164/A*B := Nat.mul_le_mul_right _ hc
    have h₆ : S64*1048576 ≤ S100 := by unfold S64 S100;norm_num
    have h₇ : S100 ≤ B := Nat.le_add_right _ _
    have : (V164/B+2)*B = V164/B*B+B+B := by ring
    omega
  exact Nat.succ_le_succ e

theorem node_lo (hT : EOK T) (hn : n < 1002) : sig ((n:ℝ)/10)*2^64 ≤ (Nat.add (pLo T n) 2:ℕ) :=
  (pHi_ok hT hn).trans (by exact_mod_cast gap_ok hT hn)
theorem node_hi (hT : EOK T) (hn : n < 1002) : (1-sig ((n:ℝ)/10))*2^64 ≤ (Nat.add (Nat.sub S64 (pHi T n)) 2:ℕ) := by
  have h₁ := pLo_ok hT hn
  have h₂ : ((pHi T n:ℕ):ℝ) ≤ pLo T n+2 := by exact_mod_cast gap_ok hT hn
  have h₃ := sub_real S64 (pHi T n)
  rw [S64_eq] at h₃
  rw [Nat.add_eq,Nat.cast_add]
  push_cast
  linarith only [h₁,h₂,h₃]

theorem tenth (n : ℕ) (u : ℝ) : ((n:ℝ)+u)/10 = (n:ℝ)/10+u*(1/10) := by ring
theorem tenth' (n : ℕ) : ((n+1:ℕ):ℝ)/10 = (n:ℝ)/10+1/10 := by push_cast;ring

/-- One cell to the right of the origin, for both orders of the exponents. -/
theorem testUp_ok {D₀ D₁ : ℕ} (hT : EOK T) (hn : n < 1001) (h : testUp T i j n D₀ D₁ = true) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    mono i j (((n:ℝ)+u)/10) ≤ (1-u)*(D₀/2^44)+u*(D₁/2^44) := by
  rw [testUp,force_eq,force_eq,cellUp,force_eq] at h
  obtain ⟨h₁,h₂⟩ := also_true h
  have E := enc_ok hT hn
  have k₁ := nodeUp_ok h₁ (node_lo hT (by omega)) (E.q₀ _ (left_mem_Icc.mpr (by rw [tenth'];linarith)))
  have k₂ := nodeUp_ok h₂ (pHi_ok hT (show n+1 < 1002 by omega)) (node_hi hT (show n+1 < 1002 by omega))
  have hc := chord_up (h:=1/10) (by norm_num) (mono_deriv i j) (mono_deriv2 i j)
    (fun x hx => by rw [←tenth'] at hx;have := cUp_ok (i:=i) (j:=j) E hx;rwa [neg_div] at this) u₀ u₁
  rw [←tenth,←tenth'] at hc
  refine hc.trans ?_
  have c₀ : (0:ℝ) ≤ (cUp i j (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℝ)/(2^64)^(i+j+2) := by positivity
  change mono i j _+((cUp i j (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℕ):ℝ)/_/800 ≤ _ at k₁
  change mono i j _+((cUp i j (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℕ):ℝ)/_/800 ≤ _ at k₂
  generalize ((cUp i j (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℕ):ℝ)/(2^64)^(i+j+2) = C at *
  have m₁ := mul_le_mul_of_nonneg_left k₁ (sub_nonneg.mpr u₁)
  have m₂ := mul_le_mul_of_nonneg_left k₂ u₀
  have m₃ := mul_le_mul_of_nonneg_left (quarter u) c₀
  linarith only [m₁,m₂,m₃]

/-! ### Lower tables, for sums of monomials -/
def psum (M : ℕ) (a b : ℕ → ℕ) (t : ℝ) : ℝ := ∑ k ∈ range M, mono (a k) (b k) t

/-- `D*2^-44+∑ C/800 ≤ ∑ mono (node)`, all in units `2^(-64 E)`. -/
def nodeDn (E M : ℕ) (a b : ℕ → ℕ) (P Q D P₀ P₁ Q₀ Q₁ : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => Nat.ble y x)
    (fun k f x y => f (Nat.add x (Nat.shiftLeft (Nat.mul K928 (pw (a k) (b k) P Q)) (Nat.sub E (Nat.mul 64 (Nat.add (a k) (b k))))))
      (Nat.add y (Nat.shiftLeft (cDn (a k) (b k) P₀ P₁ Q₀ Q₁) (Nat.sub E (Nat.mul 64 (Nat.add (a k) (b k)))))))
    M 0 (Nat.shiftLeft (Nat.mul 800 D) (Nat.add E 84))

theorem nodeDn_ok {E M : ℕ} {a b : ℕ → ℕ} {P Q D P₀ P₁ Q₀ Q₁ : ℕ} (hE : ∀ k < M, 64*(a k+b k) ≤ E)
    (h : nodeDn E M a b P Q D P₀ P₁ Q₀ Q₁ = true) (hp : (P:ℝ) ≤ sig t*2^64) (hq : (Q:ℝ) ≤ (1-sig t)*2^64) :
    (D:ℝ)/2^44+(∑ k ∈ range M, (cDn (a k) (b k) P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(a k+b k+2))/800 ≤ psum M a b t := by
  have key : ∀ (M x y : ℕ), (∀ k < M, 64*(a k+b k) ≤ E) → Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => Nat.ble y x)
    (fun k f x y => f (Nat.add x (Nat.shiftLeft (Nat.mul K928 (pw (a k) (b k) P Q)) (Nat.sub E (Nat.mul 64 (Nat.add (a k) (b k))))))
      (Nat.add y (Nat.shiftLeft (cDn (a k) (b k) P₀ P₁ Q₀ Q₁) (Nat.sub E (Nat.mul 64 (Nat.add (a k) (b k)))))))
    M x y = true → (y:ℝ)+2^(E+128)*∑ k ∈ range M, (cDn (a k) (b k) P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(a k+b k+2) ≤
      x+800*2^(E+128)*psum M a b t := by
    intro M
    induction M with
    | zero => intro x y _ h;have : (y:ℝ) ≤ x := by exact_mod_cast le_of_ble h
              simpa [psum] using this
    | succ k ih =>
      intro x y hE h
      have h' := ih _ _ (fun l hl => hE l (by omega)) h
      have e := hE k (by omega)
      have s : (2:ℝ)^E = 2^(E-64*(a k+b k))*(2^64)^(a k+b k) := by rw [←pow_mul,←pow_add];congr 1;omega
      rw [psum] at h' ⊢
      rw [sum_range_succ,sum_range_succ]
      simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.cast_add,shl_eq,Nat.cast_mul,K928_eq] at h'
      have m := pw_lo (i:=a k) (j:=b k) hp hq
      have p : (0:ℝ) < 2^(E-64*(a k+b k)) := by positivity
      have m' := mul_le_mul_of_nonneg_left m p.le
      have c : (2:ℝ)^(E+128)*((cDn (a k) (b k) P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(a k+b k+2)) = cDn (a k) (b k) P₀ P₁ Q₀ Q₁*2^(E-64*(a k+b k)) := by
        rw [pow_add,s,pow_add _ (a k+b k)]
        field_simp
        (try ring)
      have d : 800*(2:ℝ)^(E+128)*mono (a k) (b k) t = 800*2^128*(2^(E-64*(a k+b k))*(mono (a k) (b k) t*(2^64)^(a k+b k))) := by
        rw [pow_add,s];ring
      rw [mul_add,mul_add,c,d]
      have m'' := mul_le_mul_of_nonneg_left m' (show (0:ℝ) ≤ 800*2^128 by positivity)
      clear c d s m m' p
      generalize mono (a k) (b k) t*(2^64)^(a k+b k) = β at *
      generalize (2:ℝ)^(E-64*(a k+b k)) = α at *
      generalize (2:ℝ)^(E+128)*∑ k ∈ range k, (cDn (a k) (b k) P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(a k+b k+2) = γ at *
      generalize 800*(2:ℝ)^(E+128)*∑ k ∈ range k, mono (a k) (b k) t = δ at *
      linarith only [h',m'']
  have h := key M _ _ hE h
  rw [shl_eq,Nat.mul_eq,Nat.cast_mul,Nat.cast_zero,Nat.add_eq] at h
  have p : (0:ℝ) < 800*2^(E+128) := by positivity
  refine le_of_mul_le_mul_left ?_ p
  have e₁ : (2:ℝ)^(E+84) = 2^E*2^84 := pow_add _ _ _
  have e₂ : (2:ℝ)^(E+128) = 2^E*2^128 := pow_add _ _ _
  have e₃ : 800*((2:ℝ)^E*2^128)*((D:ℝ)/2^44) = 800*D*(2^E*2^84) := by ring
  rw [e₁] at h
  rw [e₂] at h ⊢
  rw [mul_add,e₃]
  push_cast at h
  linarith only [h]

def testDn (T E M : ℕ) (a b : ℕ → ℕ) (n D₀ D₁ : ℕ) : Bool := force (pLo T n) fun p => force (pHi T (Nat.succ n)) fun q =>
  also (nodeDn E M a b p (Nat.sub (Nat.sub S64 p) 2) D₀ p q (Nat.sub S64 p) (Nat.sub S64 q))
    (nodeDn E M a b (Nat.sub q 2) (Nat.sub S64 q) D₁ p q (Nat.sub S64 p) (Nat.sub S64 q))

theorem cut_two (x : ℕ) {z : ℝ} (h₀ : 0 ≤ z) (h : (x:ℝ)-2 ≤ z) : ((Nat.sub x 2:ℕ):ℝ) ≤ z := by
  rcases le_total x 2 with k|k
  · rw [show Nat.sub x 2 = 0 from Nat.sub_eq_zero_of_le k,Nat.cast_zero];exact h₀
  rw [show ((Nat.sub x 2:ℕ):ℝ) = x-(2:ℕ) from Nat.cast_sub k]
  push_cast;exact h

theorem psum_deriv (M : ℕ) (a b : ℕ → ℕ) (t : ℝ) : HasDerivAt (psum M a b) (∑ k ∈ range M, mono (a k) (b k) t*slope (a k) (b k) t) t := by
  unfold psum;exact HasDerivAt.fun_sum fun k _ => mono_deriv _ _ _
theorem psum_deriv2 (M : ℕ) (a b : ℕ → ℕ) (t : ℝ) : HasDerivAt (fun t => ∑ k ∈ range M, mono (a k) (b k) t*slope (a k) (b k) t)
    (∑ k ∈ range M, mono (a k) (b k) t*(slope (a k) (b k) t^2-((a k:ℝ)+b k)*(sig t*(1-sig t)))) t :=
  HasDerivAt.fun_sum fun k _ => mono_deriv2 _ _ _

theorem testDn_ok {E M : ℕ} {a b : ℕ → ℕ} {D₀ D₁ : ℕ} (hT : EOK T) (hE : ∀ k < M, 64*(a k+b k) ≤ E) (hn : n < 1001)
    (h : testDn T E M a b n D₀ D₁ = true) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    (1-u)*(D₀/2^44)+u*(D₁/2^44) ≤ psum M a b (((n:ℝ)+u)/10) := by
  rw [testDn,force_eq,force_eq] at h
  obtain ⟨h₁,h₂⟩ := also_true h
  have K := enc_ok hT hn
  have a₁ := pHi_ok hT (show n < 1002 by omega)
  have a₂ : ((pHi T n:ℕ):ℝ) ≤ pLo T n+2 := by exact_mod_cast gap_ok hT (show n < 1002 by omega)
  have b₁ := pLo_ok hT (show n+1 < 1002 by omega)
  have b₂ : ((pHi T (n+1):ℕ):ℝ) ≤ pLo T (n+1)+2 := by exact_mod_cast gap_ok hT (show n+1 < 1002 by omega)
  have ho : (0:ℝ) ≤ 1/10 := by norm_num
  have k₁ := nodeDn_ok hE h₁ (pLo_ok hT (show n < 1002 by omega)) (cut_two _ (mul_nonneg (sig_co _).le (by positivity)) (by
    have hp : pLo T n ≤ S64 := by
      have := (pLo_ok hT (show n < 1002 by omega)).trans (mul_le_of_le_one_left (by positivity) (sig_lt _).le)
      rw [←S64_eq] at this;exact_mod_cast this
    rw [show ((Nat.sub S64 (pLo T n):ℕ):ℝ) = S64-pLo T n from Nat.cast_sub hp,S64_eq]
    linarith only [a₁,a₂]))
  have k₂ := nodeDn_ok hE h₂ (cut_two _ (mul_nonneg (sig_pos _).le (by positivity)) (by linarith only [b₁,b₂]))
    (K.q₁ _ (right_mem_Icc.mpr (by rw [tenth'];linarith)))
  have hc := chord_dn (h:=1/10) (by norm_num) (psum_deriv M a b) (psum_deriv2 M a b)
    (fun x hx => by rw [←tenth'] at hx;exact sum_le_sum fun k _ => cDn_ok (i:=a k) (j:=b k) K hx) u₀ u₁
  rw [←tenth,←tenth'] at hc
  refine le_trans ?_ hc
  have c₀ : (0:ℝ) ≤ ∑ k ∈ range M, (cDn (a k) (b k) (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℝ)/(2^64)^(a k+b k+2) :=
    sum_nonneg fun _ _ => by positivity
  generalize ∑ k ∈ range M, (cDn (a k) (b k) (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℝ)/(2^64)^(a k+b k+2) = C at *
  have m₁ := mul_le_mul_of_nonneg_left k₁ (sub_nonneg.mpr u₁)
  have m₂ := mul_le_mul_of_nonneg_left k₂ u₀
  have m₃ := mul_le_mul_of_nonneg_left (quarter u) c₀
  linarith only [m₁,m₂,m₃]

/-! ### Whole tables: index `m` stands for `t = (m-1000)/10` -/
def UpTab (i j : ℕ) (D : ℕ → ℕ) : Prop := ∀ m : ℕ, m < 1700 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
  mono i j (((m:ℝ)-1000+u)/10) ≤ (1-u)*(D m/2^44)+u*(D (m+1)/2^44)
def LoTab (M : ℕ) (a b : ℕ → ℕ) (D : ℕ → ℕ) : Prop := ∀ m : ℕ, m < 1700 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
  (1-u)*(D m/2^44)+u*(D (m+1)/2^44) ≤ psum M a b (((m:ℝ)-1000+u)/10)

theorem psum_neg (M : ℕ) (a b : ℕ → ℕ) (t : ℝ) : psum M a b (-t) = psum M b a t :=
  sum_congr rfl fun _ _ => mono_neg _ _ _

theorem flip_at {m : ℕ} (h : m < 1000) (u : ℝ) : ((m:ℝ)-1000+u)/10 = -(((999-m:ℕ):ℝ)+(1-u))/10 := by
  rw [Nat.cast_sub (by omega)];push_cast;ring

theorem upTab_ok {D : ℕ → ℕ} (hT : EOK T) (h₁ : ∀ n < 700, testUp T i j n (D (1000+n)) (D (1001+n)) = true)
    (h₂ : ∀ n < 1000, testUp T j i n (D (1000-n)) (D (999-n)) = true) : UpTab i j D := by
  intro m hm u u₀ u₁
  rcases Nat.lt_or_ge m 1000 with h|h
  · have k := testUp_ok hT (by omega) (h₂ (999-m) (by omega)) (sub_nonneg.mpr u₁) (by linarith only [u₀])
    rw [flip_at h u,neg_div,mono_neg]
    rw [show 1000-(999-m) = m+1 by omega,show 999-(999-m) = m by omega] at k
    linarith only [k]
  have k := testUp_ok hT (by omega) (h₁ (m-1000) (by omega)) u₀ u₁
  rw [show 1000+(m-1000) = m by omega,show 1001+(m-1000) = m+1 by omega,Nat.cast_sub h] at k
  push_cast at k
  exact k
theorem loTab_ok {E M : ℕ} {a b : ℕ → ℕ} {D : ℕ → ℕ} (hT : EOK T) (hE : ∀ k < M, 64*(a k+b k) ≤ E)
    (h₁ : ∀ n < 700, testDn T E M a b n (D (1000+n)) (D (1001+n)) = true)
    (h₂ : ∀ n < 1000, testDn T E M b a n (D (1000-n)) (D (999-n)) = true) : LoTab M a b D := by
  intro m hm u u₀ u₁
  rcases Nat.lt_or_ge m 1000 with h|h
  · have k := testDn_ok hT (fun k hk => by rw [add_comm];exact hE k hk) (by omega) (h₂ (999-m) (by omega)) (sub_nonneg.mpr u₁) (by linarith only [u₀])
    rw [flip_at h u,neg_div,psum_neg]
    rw [show 1000-(999-m) = m+1 by omega,show 999-(999-m) = m by omega] at k
    linarith only [k]
  have k := testDn_ok hT hE (by omega) (h₁ (m-1000) (by omega)) u₀ u₁
  rw [show 1000+(m-1000) = m by omega,show 1001+(m-1000) = m+1 by omega,Nat.cast_sub h] at k
  push_cast at k
  exact k

end Wits.Gaussian.V14.R17
end
end

/- Source module: R17UpCell -/
@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 11: the paid amount for all gaps between two rows
and all log ratios between two columns, below the bilinear interpolation of four row sums. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v a b s x y k l u θ r c₀ c₁ k₀ κ t : ℝ} {m : ℕ}

theorem lc_S {c₀ c₁ : ℝ} (h : Cell a b s) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    LC a b (42.3*5e-5) (fun y => Sx c₀ c₁ k₀ κ (kv s y)) := by
  have w₁ := ((LC.const (a:=a) (b:=b) h₀).mul (lc_exp h (c:=-k₀) (by linarith) (by linarith)) (fun _ _ _ => (Real.exp_pos _).le)).mono (σ:=42.3*5e-5)
    (by rw [abs_neg,abs_of_nonneg a₀];linarith only [a₁])
  have w₂ := ((LC.const (a:=a) (b:=b) h₁).mul (lc_exp h (c:=κ) (by linarith) (by linarith)) (fun _ _ _ => (Real.exp_pos _).le)).mono (σ:=42.3*5e-5)
    (by rw [abs_of_nonneg b₀];linarith only [b₁])
  exact w₁.add w₂

/-- Parameters of one band of rows and one class. -/
structure Par where
  (k l c₀ c₁ k₀ κ : ℝ)
  m : ℕ
structure Par.Ok (p : Par) : Prop where
  k₁ : 0 < p.k
  k₂ : p.k ≤ 0.0103
  l₀ : 0 ≤ p.l
  l₁ : p.l ≤ 1
  c₀ : 0 < p.c₀
  c₁ : 0 < p.c₁
  a₀ : 0 ≤ p.k₀
  a₁ : p.k₀ ≤ 3
  b₀ : 0 ≤ p.κ
  b₁ : p.κ ≤ 3
  m₃ : p.m ≤ 3

def Pw (y : ℝ) (n : ℤ) : ℝ := 0.4/y*nd (kx y n)
def Par.A (p : Par) (y : ℝ) (n : ℤ) : ℝ := Ax p.k y (kx y n)
def Par.G (p : Par) (y : ℝ) (n : ℤ) : ℝ := Gx p.k y (Sx p.c₀ p.c₁ p.k₀ p.κ (kx y n)) (kx y n)
def Par.H (p : Par) (y : ℝ) (n : ℤ) : ℝ := Hx p.k (kx y n)

theorem Par.G_nonneg {p : Par} (o : p.Ok) (hy : 4.2 ≤ y) (n : ℤ) : 0 ≤ p.G y n := Gx_nonneg o.k₁.le hy (Sx_nonneg o.c₀.le o.c₁.le _) _
theorem Par.A_nonneg {p : Par} (o : p.Ok) (hy : 4.2 ≤ y) (n : ℤ) : 0 ≤ p.A y n := Ax_nonneg o.k₁.le (by linarith only [hy]) _
theorem Par.H_nonneg {p : Par} (o : p.Ok) (y : ℝ) (n : ℤ) : 0 ≤ p.H y n := Hx_nonneg o.k₁.le _
theorem Pw_nonneg (hy : 4.2 ≤ y) (n : ℤ) : 0 ≤ Pw y n := by have := nd_pos (kx y n);have : 0 < y := (by linarith only [hy]);unfold Pw;positivity

theorem lc_P {n : ℤ} (h : Cell a b (0.4*n)) : LC a b (5.64*5e-5) (fun y => Pw y n) :=
  ((lc_inv h).mul (lc_nd h) (fun _ _ _ => (nd_pos _).le)).mono (by norm_num)
theorem lc_G {p : Par} (o : p.Ok) {n : ℤ} (h : Cell a b (0.4*n)) : LC a b (42.3*5e-5) (fun y => p.G y n) := by
  have w := (LC.const (a:=a) (b:=b) o.k₁).mul ((lc_S h o.c₀ o.c₁ o.a₀ o.a₁ o.b₀ o.b₁).add (lc_BD h)) (fun θ h₀ h₁ =>
    add_nonneg (Sx_nonneg o.c₀.le o.c₁.le _) (BD_pos (h.at (h.pos h₀ h₁)).1 _))
  refine (w.mono (by norm_num)).congr fun y => ?_
  unfold Par.G Gx
  rw [kx_kv]
  ring

theorem small_exp {x E : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (h : 1+x+x^2 ≤ E) : Real.exp x ≤ E := (exp_quad h₀ h₁).trans h

/-- The five weights below their chords. -/
theorem chords {p : Par} (o : p.Ok) {n : ℤ} (h : Cell a b (0.4*n)) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    let y := (1-θ)*a+θ*b
    Pw y n*(p.A y n*p.A y n) ≤ 1.0001*((1-θ)*(Pw a n*(p.A a n*p.A a n))+θ*(Pw b n*(p.A b n*p.A b n))) ∧
    Pw y n*(p.A y n*p.G y n) ≤ 1.0007*((1-θ)*(Pw a n*(p.A a n*p.G a n))+θ*(Pw b n*(p.A b n*p.G b n))) ∧
    Pw y n*(p.G y n*p.G y n) ≤ 1.0012*((1-θ)*(Pw a n*(p.G a n*p.G a n))+θ*(Pw b n*(p.G b n*p.G b n))) ∧
    Pw y n*(p.A y n*p.H y n) ≤ 1.0002*((1-θ)*(Pw a n*(p.A a n*p.H a n))+θ*(Pw b n*(p.A b n*p.H b n))) ∧
    Pw y n*(p.G y n*p.H y n) ≤ 1.0008*((1-θ)*(Pw a n*(p.G a n*p.H a n))+θ*(Pw b n*(p.G b n*p.H b n))) := by
  have P := lc_P h
  have A : LC a b (0.64*5e-5) (fun y => p.A y n) := lc_A h o.k₁
  have H : LC a b (8.6*5e-5) (fun y => p.H y n) := lc_H h o.k₁
  have G := lc_G o h
  have y₀ (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := (h.at (h.pos h₀ h₁)).1
  have pA (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := Par.A_nonneg o (y₀ θ h₀ h₁) n
  have pG (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := Par.G_nonneg o (y₀ θ h₀ h₁) n
  have pH (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1) := Par.H_nonneg o ((1-θ)*a+θ*b) n
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (P.mul (A.mul A pA) (fun θ i j => mul_nonneg (pA θ i j) (pA θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (A.mul G pG) (fun θ i j => mul_nonneg (pA θ i j) (pG θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (G.mul G pG) (fun θ i j => mul_nonneg (pG θ i j) (pG θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (A.mul H pH) (fun θ i j => mul_nonneg (pA θ i j) (pH θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  exact (P.mul (G.mul H pH) (fun θ i j => mul_nonneg (pG θ i j) (pH θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))

/-- Six tables. -/
structure Tabs (m : ℕ) (D : ℕ → ℕ → ℕ) : Prop where
  t₀ : UpTab 2 0 (D 0)
  t₁ : UpTab 2 1 (D 1)
  t₂ : UpTab 2 2 (D 2)
  t₃ : UpTab 1 (m+1) (D 3)
  t₄ : UpTab 1 (m+2) (D 4)
  t₅ : UpTab 1 (m+3) (D 5)

def dg (D : ℕ → ℕ → ℕ) (j i : ℕ) : ℝ := (D j i:ℝ)/2^44
theorem dg_nonneg (D : ℕ → ℕ → ℕ) (j i : ℕ) : 0 ≤ dg D j i := by unfold dg;positivity
/-- One term of a row sum at the table index `i`. -/
def Par.Q (p : Par) (D : ℕ → ℕ → ℕ) (y : ℝ) (n : ℤ) (i : ℕ) : ℝ :=
  1.0001*(Pw y n*(p.A y n*p.A y n))*dg D 0 i+2*1.0007*(Pw y n*(p.A y n*p.G y n))*dg D 1 i+1.0012*(Pw y n*(p.G y n*p.G y n))*dg D 2 i+
    2*1.0002*(Pw y n*(p.A y n*p.H y n))*((1-p.l)*dg D 3 i+p.l*dg D 4 i)+2*1.0008*(Pw y n*(p.G y n*p.H y n))*((1-p.l)*dg D 4 i+p.l*dg D 5 i)
theorem Par.Q_nonneg {p : Par} (o : p.Ok) (D : ℕ → ℕ → ℕ) (hy : 4.2 ≤ y) (n : ℤ) (i : ℕ) : 0 ≤ p.Q D y n i := by
  have := Pw_nonneg hy n
  have := Par.A_nonneg o hy n
  have := Par.G_nonneg o hy n
  have := Par.H_nonneg o y n
  have := o.l₀
  have := sub_nonneg.mpr o.l₁
  have d := dg_nonneg D
  have := d 0 i;have := d 1 i;have := d 2 i;have := d 3 i;have := d 4 i;have := d 5 i
  unfold Par.Q
  positivity

theorem mix_le {A B X Y M : ℝ} (hM : M ≤ (1-u)*X+u*Y) (h : A ≤ B) (M₀ : 0 ≤ M) (B₀ : 0 ≤ B) : A*M ≤ (1-u)*(B*X)+u*(B*Y) :=
  (mul_le_mul h hM M₀ B₀).trans (le_of_eq (by ring))

theorem term_cell {p : Par} (o : p.Ok) {D : ℕ → ℕ → ℕ} (hD : Tabs p.m D) {n : ℤ} (h : Cell a b (0.4*n)) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (u₀ : 0 ≤ u) (u₁ : u ≤ 1) {i : ℕ} (hi : i < 1700) (ht : t = ((i:ℝ)-1000+u)/10) :
    0.4/((1-θ)*a+θ*b)*nd (kx ((1-θ)*a+θ*b) n)*five p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m ((1-θ)*a+θ*b) (kx ((1-θ)*a+θ*b) n) t ≤
      (1-u)*((1-θ)*p.Q D a n i+θ*p.Q D b n i)+u*((1-θ)*p.Q D a n (i+1)+θ*p.Q D b n (i+1)) := by
  obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := chords o h h₀ h₁
  have ya := h.a₀
  have yb : 4.2 ≤ b := h.a₀.trans h.ab
  have h₁' := sub_nonneg.mpr h₁
  have T (i' j' q : ℕ) (hT : UpTab i' j' (D q)) : mono i' j' t ≤ (1-u)*dg D q i+u*dg D q (i+1) := by rw [ht];exact hT i hi u u₀ u₁
  have Pa := Pw_nonneg ya n
  have Pb := Pw_nonneg yb n
  have Aa := Par.A_nonneg o ya n
  have Ab := Par.A_nonneg o yb n
  have Ga := Par.G_nonneg o ya n
  have Gb := Par.G_nonneg o yb n
  have Ha := Par.H_nonneg o a n
  have Hb := Par.H_nonneg o b n
  have l₀ := o.l₀
  have l₁ := sub_nonneg.mpr o.l₁
  have X (q r : ℕ) (hq : UpTab 1 (p.m+q) (D r)) (hq' : UpTab 1 (p.m+(q+1)) (D (r+1))) :
      (1-p.l)*mono 1 (p.m+q) t+p.l*mono 1 (p.m+(q+1)) t ≤ (1-u)*((1-p.l)*dg D r i+p.l*dg D (r+1) i)+u*((1-p.l)*dg D r (i+1)+p.l*dg D (r+1) (i+1)) :=
    (add_le_add (mul_le_mul_of_nonneg_left (T _ _ _ hq) l₁) (mul_le_mul_of_nonneg_left (T _ _ _ hq') l₀)).trans (le_of_eq (by ring))
  have d₁ := mix_le (T _ _ _ hD.t₀) c₁ (mono_pos _ _ _).le (by positivity)
  have d₂ := mix_le (T _ _ _ hD.t₁) c₂ (mono_pos _ _ _).le (by positivity)
  have d₃ := mix_le (T _ _ _ hD.t₂) c₃ (mono_pos _ _ _).le (by positivity)
  have d₄ := mix_le (X 1 3 hD.t₃ hD.t₄) c₄ (by have := mono_pos 1 (p.m+1) t;have := mono_pos 1 (p.m+(1+1)) t;positivity) (by positivity)
  have d₅ := mix_le (X 2 4 hD.t₄ hD.t₅) c₅ (by have := mono_pos 1 (p.m+2) t;have := mono_pos 1 (p.m+(2+1)) t;positivity) (by positivity)
  have e : 0.4/((1-θ)*a+θ*b)*nd (kx ((1-θ)*a+θ*b) n)*five p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m ((1-θ)*a+θ*b) (kx ((1-θ)*a+θ*b) n) t =
      Pw ((1-θ)*a+θ*b) n*(p.A ((1-θ)*a+θ*b) n*p.A ((1-θ)*a+θ*b) n)*mono 2 0 t+2*(Pw ((1-θ)*a+θ*b) n*(p.A ((1-θ)*a+θ*b) n*p.G ((1-θ)*a+θ*b) n)*mono 2 1 t)+
      Pw ((1-θ)*a+θ*b) n*(p.G ((1-θ)*a+θ*b) n*p.G ((1-θ)*a+θ*b) n)*mono 2 2 t+
      2*(Pw ((1-θ)*a+θ*b) n*(p.A ((1-θ)*a+θ*b) n*p.H ((1-θ)*a+θ*b) n)*((1-p.l)*mono 1 (p.m+1) t+p.l*mono 1 (p.m+(1+1)) t))+
      2*(Pw ((1-θ)*a+θ*b) n*(p.G ((1-θ)*a+θ*b) n*p.H ((1-θ)*a+θ*b) n)*((1-p.l)*mono 1 (p.m+2) t+p.l*mono 1 (p.m+(2+1)) t)) := by
    unfold five Pw Par.A Par.G Par.H;ring
  rw [e]
  clear e X T
  generalize Pw ((1-θ)*a+θ*b) n = P at *
  generalize p.A ((1-θ)*a+θ*b) n = A at *
  generalize p.G ((1-θ)*a+θ*b) n = G at *
  generalize p.H ((1-θ)*a+θ*b) n = H at *
  refine (add_le_add (add_le_add (add_le_add (add_le_add d₁ (mul_le_mul_of_nonneg_left d₂ zero_le_two)) d₃) (mul_le_mul_of_nonneg_left d₄ zero_le_two))
    (mul_le_mul_of_nonneg_left d₅ zero_le_two)).trans (le_of_eq ?_)
  unfold Par.Q
  ring

/-- A row sum: the window starts at the knot `-z` and has `N` knots; `i` is the table index of the first one. -/
def Par.R (p : Par) (D : ℕ → ℕ → ℕ) (z N i : ℕ) (y : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, p.Q D y (-z+j) (i+4*j))+18*p.Q D y (-z) i+30*p.Q D y (-z+(N-1:ℕ)) (i+4*(N-1))+
    p.k^2*0.98366+farB y+(4.4e-11+4.95e-8*((p.k*p.c₀)^2+(p.k*p.c₁)^2))

theorem farB_chord (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : farB ((1-θ)*a+θ*b) ≤ (1-θ)*farB a+θ*farB b := by
  have := (convexOn_exp).2 (mem_univ (-3.8*(a-4.2))) (mem_univ (-3.8*(b-4.2))) (sub_nonneg.mpr h₁) h₀ (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1-θ)*(-3.8*(a-4.2))+θ*(-3.8*(b-4.2)) = -3.8*((1-θ)*a+θ*b-4.2) by ring] at this
  unfold farB
  linarith only [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 4.8e-5 by norm_num)]

theorem up_cell {p : Par} (o : p.Ok) {D : ℕ → ℕ → ℕ} (hD : Tabs p.m D) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ p.k)
    {z N K : ℕ} (a₀ : 4.2 ≤ a) (hab : a ≤ b) (hb : b-a ≤ 0.01) (hb' : b ≤ 12.1) (hN : 0 < N) (hz : 36 ≤ z) (hz' : 0.4*(z:ℝ) ≤ 1.34*a^2)
    (hz₀ : 4*z ≤ K+840) (hM : 0.4*((N:ℝ)-1-z) ≤ 1.34*a^2) (hi : K+840+4*N ≤ 1700+4*z) (hK : (K:ℝ)+1+80-160 ≤ 4*z) (hK' : (160:ℝ)+30 ≤ K+4*((N:ℝ)-1-z))
    (hx : ∀ y ∈ Set.Icc a b, 7*y ≤ y^2/2+0.4*((N:ℝ)-1-z))
    (hS : ∀ y ∈ Set.Icc a b, ∀ x, 0 ≤ x → x ≤ y+1.65 → (p.m+p.l)*hiA x-y*loB x ≤ Sx p.c₀ p.c₁ p.k₀ p.κ x)
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (hy : y = (1-θ)*a+θ*b) (h : sharpPacket v Φ y r) (hr : r ≤ Real.exp (((K:ℝ)-160)/10+u/10)) :
    halfPaid Φ ≤ (1-u)*((1-θ)*p.R D z N (K+840-4*z) a+θ*p.R D z N (K+840-4*z) b)+u*((1-θ)*p.R D z N (K+840-4*z+1) a+θ*p.R D z N (K+840-4*z+1) b) := by
  have ym : y ∈ Set.Icc a b := by rw [hy];exact ⟨by nlinarith only [h₀,h₁,hab],by nlinarith only [h₀,h₁,hab]⟩
  have y₀ : 4.2 ≤ y := a₀.trans ym.1
  have yp : 0 < y := by linarith only [y₀]
  have hz1 : (36:ℝ) ≤ z := by exact_mod_cast hz
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have cN : (((-z:ℤ)+N-1:ℤ):ℝ) = N-1-z := by push_cast;ring
  have s := up_sum (β:=((K:ℝ)-160)/10+u/10) (m:=p.m) h v₀ hv hk o.k₂ y₀ (ym.2.trans hb') hr o.m₃ o.l₀ o.l₁ o.c₀.le o.c₁.le o.a₀ o.a₁ o.b₀ o.b₁ (hS y ym) (-z) N hN
    (by push_cast;linarith only [hK,u₁])
    (by
      unfold kx
      rw [show y/2+0.4*((-z:ℤ):ℝ)/y = (y^2/2-0.4*z)/y by push_cast;field_simp;(try ring),div_le_iff₀ yp]
      nlinarith only [hz1,sq_nonneg (y-6.25)])
    (by rw [cN];linarith only [hK',u₀])
    (by
      unfold kx
      rw [cN,show y/2+0.4*((N:ℝ)-1-z)/y = (y^2/2+0.4*((N:ℝ)-1-z))/y by field_simp;(try ring),le_div_iff₀ yp]
      exact hx y ym)
  have T (j : ℕ) (hj : j < N) : Tm p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z+j) ≤
      (1-u)*((1-θ)*p.Q D a (-z+j) (K+840-4*z+4*j)+θ*p.Q D b (-z+j) (K+840-4*z+4*j))+
      u*((1-θ)*p.Q D a (-z+j) (K+840-4*z+4*j+1)+θ*p.Q D b (-z+j) (K+840-4*z+4*j+1)) := by
    unfold Tm
    rw [hy]
    have hj' : (j:ℝ) ≤ N-1 := by have : j+1 ≤ N := hj;have : ((j+1:ℕ):ℝ) ≤ N := by exact_mod_cast this
                                 push_cast at this;linarith only [this]
    have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
    refine term_cell o hD ⟨a₀,hab,hb,?_,?_⟩ h₀ h₁ u₀ u₁ (by omega) ?_
    · push_cast;linarith only [hz',j₀]
    · push_cast;linarith only [hM,hj']
    push_cast [Nat.cast_sub hz₀]
    ring
  have S := sum_le_sum fun j hj => T j (Finset.mem_range.mp hj)
  have T₀ := T 0 hN
  have T₁ := T (N-1) (by omega)
  rw [Nat.cast_zero,add_zero,mul_zero,add_zero] at T₀
  have e₁ : (-z:ℤ)+N-1 = -z+((N-1:ℕ):ℤ) := by omega
  rw [e₁] at s
  have f := farB_chord (a:=a) (b:=b) h₀ h₁
  rw [←hy] at f
  simp only [sum_add_distrib,←mul_sum] at S
  unfold Par.R
  have i₁ (j : ℕ) : K+840-4*z+4*j+1 = K+840-4*z+1+4*j := by ring
  simp only [i₁] at S T₁
  linarith only [s,S,T₀,T₁,f]

end Wits.Gaussian.V14.R17
end
end
