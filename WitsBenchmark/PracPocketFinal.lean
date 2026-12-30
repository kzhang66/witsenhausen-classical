/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracDefect_M
public import WitsBenchmark.PracPocketProof

public import WitsBenchmark.PracRebase

public import WitsBenchmark.PracPocketRaw_M
public import WitsBenchmark.BWInl


public import WitsBenchmark.PracPocketPattern




public import WitsBenchmark.PracPocketSplit
public import WitsBenchmark.PracPocketWindow


public import WitsBenchmark.PracTraceLength

/- Source module: PracSidesBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

variable {s p q : Side}

theorem Far.cap (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b)
    (ha : 0.034 ≤ a) (_hm : 0 ≤ m) (hu : m ≤ s.ratio*a)
    (hz : a*Z ν z ≤ Z μ z) :
    pull μ ν σ m e z ≤ (max s.dist (e*z+1)+2*w)*s.ratio*
      exp (((|z|+2*w)^2-(max (s.dist-e*z) 0)^2)/2) := by
  have h0 : 0 ≤ a := by linarith
  have hW := (mul_le_mul_of_nonneg_left (hs.lower z) h0).trans hz
  have hd : 0 ≤ max s.dist (e*z+1)+2*w := by
    linarith only [le_max_left s.dist (e*z+1),s.far,hs.pos]
  have hr := s.mass
  have hh := mul_le_mul hu (he.kernel h1 hs z) (he.dist_nn hs h1 z) (by positivity)
  rw [pull,div_le_iff₀ (Zpos μ z)]
  refine le_trans hh (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hW (by positivity)))
  rw [mul_left_comm _ a,mul_assoc _ (exp _) (exp _),← Real.exp_add]
  ring_nf

theorem Far.enclose (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b)
    (ha : 0.034 ≤ a) (hm : 0 ≤ m) (hu : m ≤ s.ratio*a)
    (hz : a*Z ν z ≤ Z μ z) (hz' : m*Z σ z ≤ Z μ z) (hl : m*loss σ z z ≤ loss μ z z) :
    0 ≤ pull μ ν σ m e z ∧ (0 ≤ e*z → pull μ ν σ m e z ≤ L s w |z|) ∧
      (e*z ≤ 0 → pull μ ν σ m e z ≤ N s w |z|) := by
  have ht := he.cap h1 hs ha hm hu hz
  have hx : |e*z| = |z| := by rw [abs_mul,h1,one_mul]
  refine ⟨div_nonneg (mul_nonneg hm (he.dist_nn hs h1 z)) (Zpos _ _).le,?_,?_⟩
  · intro hy
    rw [abs_of_nonneg hy] at hx
    rw [hx] at ht
    exact le_min (linear_pull hs ha hz hm hl hz' h1) ht
  intro hy
  rw [abs_of_nonpos hy] at hx
  rw [max_eq_left (by linarith [s.far] : e*z+1 ≤ s.dist),
    max_eq_left (by linarith [s.far] : 0 ≤ s.dist-e*z),
    show s.dist-e*z=s.dist+|z| by linarith] at ht
  exact ht

theorem Population.enclose (h : Population μ ν σ τ a m n w b p q) (z : ℝ) :
    let P := pull μ ν σ m 1 z
    let Q := pull μ ν τ n (-1) z
    0 ≤ P ∧ 0 ≤ Q ∧
      (0 ≤ z → P ≤ L p w |z| ∧ Q ≤ N q w |z|) ∧
      (z ≤ 0 → Q ≤ L q w |z| ∧ P ≤ N p w |z|) := by
  obtain ⟨ha,hp,hq,hl,hr⟩ := h.mix.major z
  obtain ⟨h0,h1,h2⟩ := h.forward.enclose (by norm_num) h.inside h.mix.mass h.mix.pos h.massPos ha hp hl
  obtain ⟨h3,h4,h5⟩ := h.reverse.enclose (by norm_num) h.inside h.mix.mass h.mix.neg h.massNeg ha hq hr
  exact ⟨h0,h3,fun hz => ⟨h1 (by linarith),h5 (by linarith)⟩,
    fun hz => ⟨h4 (by linarith),h2 (by linarith)⟩⟩

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracOriented -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low
variable {p q : Side}

theorem Population.pointwise (h : Population μ ν σ τ a m n w b p q) (z : ℝ) :
    bend z (post ν z)-edgeD (tail (post μ) (post ν)) (tailRate (post μ) (post ν)) z ≤
    bend z (post μ z)+debit p q w z := by
  obtain ⟨hp,hq,hp',hq'⟩ := h.enclose z
  have ht := h.inside.abs_mean z
  have hv := h.variance z
  have he := h.mix.delta z
  have hh := h.inside.mean z
  have hC : C |z| = C z := by rw [C,C,sq_abs]
  by_cases hz : 0 ≤ z
  · have hi := oriented h.inside.pos h.inside.cap hp hq he (abs_nonneg z) ht
      (by linarith [h.backPos,hh.1]) (hp' hz) hv
    rw [hC] at hi
    rw [debit,if_pos hz]
    rcases lt_or_ge |z| 1 with hr|hr
    · rw [if_pos hr,abs_of_nonneg hz] at hi
      rw [edge_inside hr,abs_of_nonneg hz]
      unfold C at hi
      unfold bend
      linarith only [hi]
    rw [if_neg (not_lt.mpr hr),abs_of_nonneg hz] at hi
    rw [edge_outside hr,abs_of_nonneg hz]
    unfold C at hi
    unfold bend tailRate tail C
    linarith only [hi]
  have hh' : -(post μ z-post ν z)=pull μ ν τ n (-1) z-pull μ ν σ m 1 z := by linarith
  have hr' := hq' (le_of_not_ge hz)
  have hv' : extCoeff q w (-post ν z)*pull μ ν τ n (-1) z+
      extCoeff p w (- -post ν z)*pull μ ν σ m 1 z ≤
      (-(post μ z-post ν z))^2+(deriv (post μ) z-deriv (post ν) z) := by
    rw [neg_neg,neg_sq,add_comm];exact hv
  have hi := oriented h.inside.pos h.inside.cap hq hp hh' (abs_nonneg z)
    (show |-(post ν z)| ≤ 2*w by rwa [abs_neg]) (by linarith [h.backNeg,hh.2]) hr' hv'
  rw [hC] at hi
  rw [debit,if_neg hz]
  rcases lt_or_ge |z| 1 with hr|hr
  · rw [if_pos hr,abs_of_neg (lt_of_not_ge hz)] at hi
    rw [edge_inside hr,abs_of_neg (lt_of_not_ge hz)]
    unfold C at hi
    unfold bend
    linarith only [hi]
  rw [if_neg (not_lt.mpr hr),abs_of_neg (lt_of_not_ge hz)] at hi
  rw [edge_outside hr,abs_of_neg (lt_of_not_ge hz)]
  unfold C at hi
  unfold bend tailRate tail C
  linarith only [hi]

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: PracPacketBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low
variable {p q : Side}

theorem lemma_S4_2_centered (h : Population μ ν σ τ a m n w b p q) :
    1-2*w^2-(budget p w+budget q w) ≤ deriv (deriv (R (post μ))) 0/2 := by
  have hw := h.inside.pos
  have hc := h.inside.cap
  have ha := ((avg_const (1-2*w^2)).plus h.inside.core_zero).minus h.tail_zero
  have hb := (avg_bend (post_cont μ) (by norm_num : (0:ℝ) ≤ 4) (fun z => (h.growth z).1)).plus
    (avg_debit p q hw hc)
  have he := ha.mono hb fun z => (sub_le_sub_right (h.inside.core_lower z) _).trans (h.pointwise z)
  linarith only [he]

theorem lemma_S4_2 {u : ℝ} (h : Population (rebase μ u) ν σ τ a m n w b p q) :
    IntegrableOn (ell p w) (Ioi 0) noise ∧ IntegrableOn (ell q w) (Ioi 0) noise ∧
    1-2*w^2-((∫ z in Ioi 0, ell p w z ∂noise)+(∫ z in Ioi 0, ell q w z ∂noise)) ≤
      deriv (deriv (R (post μ))) u/2 := by
  rw [← transfer_curvature h]
  exact ⟨ell_int p h.inside.pos h.inside.cap,ell_int q h.inside.pos h.inside.cap,
    lemma_S4_2_centered h⟩

end Wits.Gaussian.Local.Scatter
end
end

/- Source module: BWPade -/
@[expose] public section

/-! The rounded Pade bound `roundTop` over the natural numbers. Numerator and denominator occur in fourth powers, so absolute
differences replace the signed polynomials and no sign condition is needed. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Pade
open Wits.Gaussian.Local.Low Wits.Gaussian.Local.Low.Rise
open BW
noncomputable section
/-- the upper bound `ceil (M / D)` -/
def cl (M D : Nat) : Nat := raw% (M+D-1)/D
theorem cl_eq (M D : Nat) : -((-(M:Int))/(D:Int)) = (cl M D : Int) := by
  show _ = (((M+D-1)/D : Nat) : Int)
  rcases Nat.eq_zero_or_pos D with h|h
  · subst h; simp
  · have h₁ := Nat.div_add_mod (M+D-1) D
    have h₂ := Nat.mod_lt (M+D-1) h
    generalize (M+D-1)/D = c at *
    generalize (M+D-1)%D = r at *
    have h₃ : (D:Int)*c+r = M+D-1 := by
      have : D*c+r+1 = M+D := by omega
      have : ((D*c+r+1 : Nat) : Int) = ((M+D : Nat) : Int) := by rw [this]
      push_cast at this
      linarith
    have := (Int.ediv_emod_unique (a := -(M:Int)) (b := D) (r := D-1-r) (q := -c) (by omega)).mpr ⟨by linarith,by omega,by omega⟩
    rw [this.1]; ring
/-- |a-b| -/
theorem ab_eq (a b : Nat) : ((((a-b)+(b-a) : Nat) : Int))^4 = ((a:Int)-b)^4 := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h]
def e₁ (x : Nat) : Nat := 15120*20000000000^5+1260*20000000000^3*x^2+5*20000000000*x^4
def o₁ (x : Nat) : Nat := 6720*20000000000^4*x+120*20000000000^2*x^3
def e₂ (x : Nat) : Nat := 15120*20000000000^5+2100*20000000000^3*x^2+25*20000000000*x^4
def o₂ (x : Nat) : Nat := 8400*20000000000^4*x+300*20000000000^2*x^3+x^5
theorem qp (x : Nat) : Q (-(x:Int)) = ((e₁ x+o₁ x : Nat) : Int) := by unfold Q e₁ o₁ den; push_cast; ring
theorem qn (x : Nat) : Q (x:Int) = (e₁ x : Int)-o₁ x := by unfold Q e₁ o₁ den; push_cast; ring
theorem pp (x : Nat) : P (x:Int) = ((e₂ x+o₂ x : Nat) : Int) := by unfold P e₂ o₂ den; push_cast; ring
theorem pn (x : Nat) : P (-(x:Int)) = (e₂ x : Int)-o₂ x := by unfold P e₂ o₂ den; push_cast; ring
/-- `roundTop m d x` -/
def tP (m d x : Nat) : Nat := cl (m*1000000000*(e₁ x+o₁ x)^4) (d*((e₂ x-o₂ x)+(o₂ x-e₂ x))^4)
/-- `roundTop m d (-x)` -/
def tN (m d x : Nat) : Nat := cl (m*1000000000*((e₁ x-o₁ x)+(o₁ x-e₁ x))^4) (d*(e₂ x+o₂ x)^4)
theorem tP_eq (m d x : Nat) : roundTop m d x = (tP m d x : Int) := by
  unfold roundTop tP scale
  rw [if_neg (by omega),← cl_eq,qp,pn]
  congr 2
  · push_cast; ring
  · rw [Nat.cast_mul,Nat.cast_pow,ab_eq]
theorem tN_eq (m d x : Nat) : roundTop m d (-(x:Int)) = (tN m d x : Int) := by
  unfold roundTop tN scale
  rw [if_neg (by omega),← cl_eq,neg_neg,qn,pp]
  congr 2
  · rw [Nat.cast_mul,Nat.cast_pow (((e₁ x-o₁ x)+(o₁ x-e₁ x))),ab_eq]; push_cast; ring
/-! the same in raw operations, `x` a literal -/
def fP (m d x : Nat) : Nat := inl%
  let y := Nat.mul x x; let z := Nat.mul y x; let w := Nat.mul y y;
  let a := 48384000000000000000000000000000000000000000000000000000+10080000000000000000000000000000000*y+100000000000*w;
  let b := 1075200000000000000000000000000000000000000000*x+48000000000000000000000*z;
  let c := 48384000000000000000000000000000000000000000000000000000+16800000000000000000000000000000000*y+500000000000*w;
  let f := 1344000000000000000000000000000000000000000000*x+120000000000000000000000*z+Nat.mul w x;
  let q := Nat.pow (a+b) 4; let D := d*Nat.pow ((c-f)+(f-c)) 4;
  (m*1000000000*q+D-1)/D
def fN (m d x : Nat) : Nat := inl%
  let y := Nat.mul x x; let z := Nat.mul y x; let w := Nat.mul y y;
  let a := 48384000000000000000000000000000000000000000000000000000+10080000000000000000000000000000000*y+100000000000*w;
  let b := 1075200000000000000000000000000000000000000000*x+48000000000000000000000*z;
  let c := 48384000000000000000000000000000000000000000000000000000+16800000000000000000000000000000000*y+500000000000*w;
  let f := 1344000000000000000000000000000000000000000000*x+120000000000000000000000*z+Nat.mul w x;
  let D := d*Nat.pow (c+f) 4;
  (m*1000000000*Nat.pow ((a-b)+(b-a)) 4+D-1)/D
theorem dv (a b : Nat) : Nat.div a b = a/b := rfl
theorem k₁ (x : Nat) : e₁ x = 48384000000000000000000000000000000000000000000000000000+10080000000000000000000000000000000*(x*x)+100000000000*(x*x*(x*x)) := by unfold e₁; ring
theorem k₂ (x : Nat) : o₁ x = 1075200000000000000000000000000000000000000000*x+48000000000000000000000*(x*x*x) := by unfold o₁; ring
theorem k₃ (x : Nat) : e₂ x = 48384000000000000000000000000000000000000000000000000000+16800000000000000000000000000000000*(x*x)+500000000000*(x*x*(x*x)) := by unfold e₂; ring
theorem k₄ (x : Nat) : o₂ x = 1344000000000000000000000000000000000000000000*x+120000000000000000000000*(x*x*x)+x*x*(x*x)*x := by unfold o₂; ring
theorem fP_eq (m d x : Nat) : fP m d x = tP m d x := by
  unfold fP tP cl
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,dv,k₁,k₂,k₃,k₄]
theorem fN_eq (m d x : Nat) : fN m d x = tN m d x := by
  unfold fN tN cl
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,dv,k₁,k₂,k₃,k₄]
/-- `roundTop m d (a-b)` -/
def fS (m d a b : Nat) : Nat := pick (Nat.ble b a) (force (Nat.sub a b) (fP m d)) (force (Nat.sub b a) (fN m d))
theorem fS_eq (m d a b : Nat) : roundTop m d ((a:Int)-b) = (fS m d a b : Int) := by
  unfold fS
  rw [pick_ble,force_eq,force_eq,fP_eq,fN_eq]
  split
  · rename_i h; rw [← tP_eq]; congr 1; exact (Nat.cast_sub h).symm
  · rename_i h; rw [← tN_eq]; congr 1; rw [Nat.sub_eq,Nat.cast_sub (by omega)]; ring
/-- sums -/
def Sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
theorem tile_eq {f : Nat → Int} {g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i = (g i : Int)) : Incoming.tile f 0 n = (Sm g n : Int) := by
  unfold Incoming.tile
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih fun i hi => h i (by omega)]
    show (Sm g n : Int)+(f (0+n)+0) = ((Sm g n+g n : Nat) : Int)
    rw [Nat.zero_add,h n (by omega)]; push_cast; ring
end
end BW.Pade
end

/- Source module: BWPock -/
@[expose] public section

/-! `receipt` (family PracPocket) in natural numbers -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Pock
open Wits.Gaussian.Local.Low Wits.Gaussian.Local.Low.Rise Wits.Gaussian.Local.Scatter.Narrow
open BW BW.Pade
noncomputable section
def K₆ : Nat := 60000000000
def K₁ : Nat := 1000
def K₃ : Nat := 6000
def K₂ : Nat := 200000000000000000000000000000
def eL (R G M j : Nat) : Nat := force (raw% 2500*Nat.pow (j+2*R) 2) fun a => force (raw% 2500*Nat.pow (G-j) 2) fun b => force (raw% (2*j+K₃)*1000000) fun c =>
  pick (Nat.ble (raw% a) (raw% b+K₆)) (force (fS (raw% ((G+((j+K₁)-G))+2*R)*M) 1000000 a b) fun v => raw% v-(v-c)) c
def eN (R G M i j : Nat) : Nat := force (raw% 2500*Nat.pow (j+2*R) 2) fun a => force (raw% 2500*Nat.pow (G+i) 2) fun b => fS (raw% (G+2*R)*M) 1000000 a b
def eF (R i j l n : Nat) : Nat := inl%
  let c := 1000000-i*i; 2000000*(2*j*1000000+2*R*c)*(l+n)+c*(l*l+n*n)
def eH (K G i j l : Nat) : Nat := force (raw% 1000*G) fun u => force (raw% K+1000*j) fun v =>
  raw% (pick (Nat.ble v u) (raw% 2*j*1000000000-(i*i-1000000)*(u-v)) (raw% 2*j*1000000000+(j*j-1000000)*(v-u)))*l*1000
def cell (R G M K n : Nat) : Nat := force (raw% 10*n) fun i => force (raw% i+10) fun j => force (eL R G M j) fun l =>
  raw% (pick (Nat.ble (raw% i+1) 1000) (force (eN R G M i j) (eF R i j l)) (eH K G i j l))*force (raw% 2500*i*i) (fN 39895 100000)
def test (R G M B A : Nat) : Bool := both (Nat.ble (raw% 2*R) G) (force (raw% 1000*B+1+(1000*R*R)/(G-2*R)) fun K =>
  Nat.ble (raw% Sm (cell R G M K) 800+K₂) (raw% A*K₂))
theorem frc {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
theorem mn_if (a b c v K : Nat) : (if (a:Int)-b > (K:Int) then (c:Int) else min (c:Int) v) = ((if a ≤ b+K then v-(v-c) else c : Nat) : Int) := by
  split <;> split <;> omega
theorem cM : (1000000:Int) = ((1000000:Nat):Int) := by norm_num
theorem cK : (60000000000:Int) = ((K₆:Nat):Int) := by unfold K₆; norm_num
theorem eL_eq (R G M B : Nat) (j : Nat) : ceilingL ⟨R,G,M,B⟩ j = (eL R G M j : Int) := by
  unfold ceilingL nearArg eL
  simp only [frc,pick_ble]
  have ha : (2500:Int)*(((j:Int)+2*R)^2-(max ((G:Int)-j) 0)^2) = ((2500*(j+2*R)^2 : Nat) : Int)-((2500*(G-j)^2 : Nat) : Int) := by
    have : (max ((G:Int)-j) 0) = ((G-j : Nat) : Int) := by omega
    rw [this]; push_cast; ring
  have hm : (max (G:Int) (j+1000)+2*R)*M = ((((G+((j+K₁)-G))+2*R)*M : Nat) : Int) := by
    have : max (G:Int) (j+1000) = ((G+((j+K₁)-G) : Nat) : Int) := by unfold K₁; omega
    rw [this]; push_cast; ring
  have hc : (2*(j:Int)+6000)*1000000 = (((2*j+K₃)*1000000 : Nat) : Int) := by unfold K₃; push_cast; ring
  rw [ha,hm,hc,cM,cK,fS_eq,mn_if]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq]
theorem eN_eq (R G M B i j : Nat) : ceilingN ⟨R,G,M,B⟩ i j = (eN R G M i j : Int) := by
  unfold ceilingN awayArg eN
  simp only [frc]
  have ha : (2500:Int)*(((j:Int)+2*R)^2-((G:Int)+i)^2) = ((2500*(j+2*R)^2 : Nat) : Int)-((2500*(G+i)^2 : Nat) : Int) := by push_cast; ring
  have hm : ((G:Int)+2*R)*M = (((G+2*R)*M : Nat) : Int) := by push_cast; ring
  rw [ha,hm,cM,fS_eq]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.pow_eq]
theorem eF_eq (R G M B i j l n : Nat) (h : i ≤ 1000) : feeInt ⟨R,G,M,B⟩ i j l n = (eF R i j l n : Int) := by
  unfold feeInt eF
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  have : ((1000000-i*i : Nat) : Int) = 1000000-(i:Int)^2 := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  push_cast [this]
  ring
set_option maxRecDepth 20000 in
theorem eH_eq (R G M B i j l : Nat) (hR : 2*R ≤ G) (hi : 1000 ≤ i) (hj : i ≤ j) : faceInt ⟨R,G,M,B⟩ i j l = (eH (1000*B+1+(1000*R*R)/(G-2*R)) G i j l : Int) := by
  unfold faceInt lowerArg eH
  simp only [frc,pick_ble,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  have hq : (1000*(R:Int)^2)/((G:Int)-2*R) = (((1000*R*R)/(G-2*R) : Nat) : Int) := by rw [Int.natCast_ediv,Nat.cast_sub hR]; push_cast; ring_nf
  rw [hq]
  generalize (1000*R*R)/(G-2*R) = q
  have hs : ((G:Int)-B-j)*1000-(1+(q:Int)) = ((1000*G : Nat) : Int)-((1000*B+1+q+1000*j : Nat) : Int) := by push_cast; ring
  rw [hs]
  generalize 1000*G = u
  generalize 1000*B+1+q+1000*j = v
  have h₁ : ((i*i-1000000 : Nat) : Int) = (i:Int)^2-1000000 := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have h₂ : ((j*j-1000000 : Nat) : Int) = (j:Int)^2-1000000 := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have h₃ : i*i-1000000 ≤ j*j-1000000 := Nat.sub_le_sub_right (Nat.mul_le_mul hj hj) _
  rw [← h₁,← h₂]
  obtain ⟨x,h_x⟩ : ∃ z, z = i*i-1000000 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_x] at *
  obtain ⟨y,h_y⟩ : ∃ z, z = j*j-1000000 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_y] at *
  rw [Nat.cast_mul,Nat.cast_mul]
  congr 2
  split
  · rename_i h
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ((v+w : Nat) : Int)-(v:Int) = (w:Int) := by push_cast; ring
    have m : x*w ≤ y*w := Nat.mul_le_mul_right _ h₃
    rw [e,Nat.add_sub_cancel_left,← Nat.cast_mul,← Nat.cast_mul,min_eq_left (by exact_mod_cast m)]
    omega
  · rename_i h
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    have e : (u:Int)-((u+w : Nat) : Int) = -(w:Int) := by push_cast; ring
    have m : x*w ≤ y*w := Nat.mul_le_mul_right _ h₃
    have m' : (x:Int)*w ≤ (y:Int)*w := by exact_mod_cast m
    rw [e,Nat.add_sub_cancel_left,min_eq_right (by linarith),Nat.cast_add,Nat.cast_mul y w]
    have : (0:Int) ≤ (y:Int)*w := by positivity
    rw [max_eq_left (by push_cast; nlinarith)]
    push_cast; ring
theorem cA : (39895:Int) = ((39895:Nat):Int) := by norm_num
theorem cB : (100000:Int) = ((100000:Nat):Int) := by norm_num
theorem cell_eq (R G M B n : Nat) (hR : 2*R ≤ G) : chargeCell ⟨R,G,M,B⟩ n = (cell R G M (1000*B+1+(1000*R*R)/(G-2*R)) n : Int) := by
  unfold chargeCell lossInt cell
  simp only [frc,pick_ble]
  have h₀ : (10:Int)*(n:Int) = ((10*n : Nat) : Int) := by push_cast; ring
  have h₁ : (((10*n : Nat) : Int))+10 = ((10*n+10 : Nat) : Int) := by push_cast; ring
  have h₂ : (-2500:Int)*(((10*n : Nat) : Int))^2 = -((2500*(10*n)*(10*n) : Nat) : Int) := by push_cast; ring
  have ht := tN_eq 39895 100000 (2500*(10*n)*(10*n))
  rw [h₀,h₁,h₂,eL_eq,eN_eq,cA,cB,ht,← fN_eq]
  simp only [Nat.mul_eq,Nat.add_eq]
  generalize 10*n = i
  rw [Nat.cast_mul]
  congr 1
  by_cases h : i < 1000
  · rw [if_pos (by exact_mod_cast h),if_pos (by omega),eF_eq _ _ _ _ _ _ _ _ (by omega)]
  · rw [if_neg (by exact_mod_cast h),if_neg (by omega),eH_eq _ _ _ _ _ _ _ hR (by omega) (by omega)]
theorem fin_of {t A : Nat} {T : Int} (e : T = (t : Int)) (h : Nat.ble (raw% t+K₂) (raw% A*K₂) = true) : decide (T+2*10^29 ≤ (A:Int)*(2*10^29)) = true := by
  rw [ble_iff] at h
  simp only [Nat.mul_eq,Nat.add_eq] at h
  apply decide_eq_true
  have k : (2*10^29:Int) = ((K₂:Nat):Int) := by unfold K₂; norm_num
  rw [e,k]
  exact_mod_cast h
theorem bill_of {R G M B A : Nat} (h : test R G M B A = true) : receipt ⟨R,G,M,B⟩ A = true := by
  have h' := both_iff.mp h
  have hR := ble_iff.mp h'.1
  have h₂ := h'.2
  rw [force_eq] at h₂
  exact fin_of (tile_eq 800 fun i _ => cell_eq R G M B i hR) h₂
end
end BW.Pock
end

/- Source module: BWPocketBill173_173_0_M -/
@[expose] public section

/-! ### BWPocketBill173_173_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg173_173_0 : Spec := ⟨173,4427,405,346⟩

theorem bill173_173_0 : receipt cfg173_173_0 9415 = true :=
  BW.Pock.bill_of (R := 173) (G := 4427) (M := 405) (B := 346) (A := 9415) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill173_173_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg173_173_1 : Spec := ⟨173,5817,30000,346⟩

theorem bill173_173_1 : receipt cfg173_173_1 615 = true :=
  BW.Pock.bill_of (R := 173) (G := 5817) (M := 30000) (B := 346) (A := 615) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill173_173_2 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg173_173_2 : Spec := ⟨173,5497,2600,346⟩

theorem bill173_173_2 : receipt cfg173_173_2 290 = true :=
  BW.Pock.bill_of (R := 173) (G := 5497) (M := 2600) (B := 346) (A := 290) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill180_180_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg180_180_0 : Spec := ⟨180,4420,405,360⟩

theorem bill180_180_0 : receipt cfg180_180_0 10178 = true :=
  BW.Pock.bill_of (R := 180) (G := 4420) (M := 405) (B := 360) (A := 10178) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill180_180_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg180_180_1 : Spec := ⟨180,5810,30000,360⟩

theorem bill180_180_1 : receipt cfg180_180_1 652 = true :=
  BW.Pock.bill_of (R := 180) (G := 5810) (M := 30000) (B := 360) (A := 652) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill190_190_2 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg190_190_2 : Spec := ⟨190,5480,2600,380⟩

theorem bill190_190_2 : receipt cfg190_190_2 340 = true :=
  BW.Pock.bill_of (R := 190) (G := 5480) (M := 2600) (B := 380) (A := 340) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill200_200_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg200_200_0 : Spec := ⟨200,4400,405,400⟩

theorem bill200_200_0 : receipt cfg200_200_0 12725 = true :=
  BW.Pock.bill_of (R := 200) (G := 4400) (M := 405) (B := 400) (A := 12725) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill200_200_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg200_200_1 : Spec := ⟨200,5790,30000,400⟩

theorem bill200_200_1 : receipt cfg200_200_1 775 = true :=
  BW.Pock.bill_of (R := 200) (G := 5790) (M := 30000) (B := 400) (A := 775) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill250_250_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg250_250_0 : Spec := ⟨250,4350,405,500⟩

theorem bill250_250_0 : receipt cfg250_250_0 22363 = true :=
  BW.Pock.bill_of (R := 250) (G := 4350) (M := 405) (B := 500) (A := 22363) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill250_250_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg250_250_1 : Spec := ⟨250,5740,30000,500⟩

theorem bill250_250_1 : receipt cfg250_250_1 1201 = true :=
  BW.Pock.bill_of (R := 250) (G := 5740) (M := 30000) (B := 500) (A := 1201) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill250_250_2 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg250_250_2 : Spec := ⟨250,5420,2600,500⟩

theorem bill250_250_2 : receipt cfg250_250_2 616 = true :=
  BW.Pock.bill_of (R := 250) (G := 5420) (M := 2600) (B := 500) (A := 616) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill360_360_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg360_360_0 : Spec := ⟨360,4240,405,720⟩

theorem bill360_360_0 : receipt cfg360_360_0 80883 = true :=
  BW.Pock.bill_of (R := 360) (G := 4240) (M := 405) (B := 720) (A := 80883) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill360_360_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg360_360_1 : Spec := ⟨360,5630,30000,720⟩

theorem bill360_360_1 : receipt cfg360_360_1 3327 = true :=
  BW.Pock.bill_of (R := 360) (G := 5630) (M := 30000) (B := 720) (A := 3327) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill360_360_2 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg360_360_2 : Spec := ⟨360,5310,2600,720⟩

theorem bill360_360_2 : receipt cfg360_360_2 2009 = true :=
  BW.Pock.bill_of (R := 360) (G := 5310) (M := 2600) (B := 720) (A := 2009) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill450_225_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg450_225_0 : Spec := ⟨450,4375,405,675⟩

theorem bill450_225_0 : receipt cfg450_225_0 48972 = true :=
  BW.Pock.bill_of (R := 450) (G := 4375) (M := 405) (B := 675) (A := 48972) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill450_225_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg450_225_1 : Spec := ⟨450,5765,30000,675⟩

theorem bill450_225_1 : receipt cfg450_225_1 2425 = true :=
  BW.Pock.bill_of (R := 450) (G := 5765) (M := 30000) (B := 675) (A := 2425) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: BWPocketBill450_450_0_M -/
@[expose] public section

/-! ### BWPocketBill450_450_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg450_450_0 : Spec := ⟨450,4200,405,900⟩

theorem bill450_450_0 : receipt cfg450_450_0 238560 = true :=
  BW.Pock.bill_of (R := 450) (G := 4200) (M := 405) (B := 900) (A := 238560) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill450_450_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg450_450_1 : Spec := ⟨450,5540,30000,900⟩

theorem bill450_450_1 : receipt cfg450_450_1 8149 = true :=
  BW.Pock.bill_of (R := 450) (G := 5540) (M := 30000) (B := 900) (A := 8149) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_125_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_125_0 : Spec := ⟨500,4475,405,625⟩

theorem bill500_125_0 : receipt cfg500_125_0 32113 = true :=
  BW.Pock.bill_of (R := 500) (G := 4475) (M := 405) (B := 625) (A := 32113) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_125_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_125_1 : Spec := ⟨500,5865,30000,625⟩

theorem bill500_125_1 : receipt cfg500_125_1 1798 = true :=
  BW.Pock.bill_of (R := 500) (G := 5865) (M := 30000) (B := 625) (A := 1798) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_250_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_250_0 : Spec := ⟨500,4350,405,750⟩

theorem bill500_250_0 : receipt cfg500_250_0 76621 = true :=
  BW.Pock.bill_of (R := 500) (G := 4350) (M := 405) (B := 750) (A := 76621) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_250_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_250_1 : Spec := ⟨500,5740,30000,750⟩

theorem bill500_250_1 : receipt cfg500_250_1 3512 = true :=
  BW.Pock.bill_of (R := 500) (G := 5740) (M := 30000) (B := 750) (A := 3512) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_375_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_375_0 : Spec := ⟨500,4225,405,875⟩

theorem bill500_375_0 : receipt cfg500_375_0 222785 = true :=
  BW.Pock.bill_of (R := 500) (G := 4225) (M := 405) (B := 875) (A := 222785) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill500_375_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg500_375_1 : Spec := ⟨500,5615,30000,875⟩

theorem bill500_375_1 : receipt cfg500_375_1 6911 = true :=
  BW.Pock.bill_of (R := 500) (G := 5615) (M := 30000) (B := 875) (A := 6911) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_130_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_130_0 : Spec := ⟨520,4470,405,650⟩

theorem bill520_130_0 : receipt cfg520_130_0 37038 = true :=
  BW.Pock.bill_of (R := 520) (G := 4470) (M := 405) (B := 650) (A := 37038) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_130_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_130_1 : Spec := ⟨520,5860,30000,650⟩

theorem bill520_130_1 : receipt cfg520_130_1 2033 = true :=
  BW.Pock.bill_of (R := 520) (G := 5860) (M := 30000) (B := 650) (A := 2033) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_260_0 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_260_0 : Spec := ⟨520,4340,405,780⟩

theorem bill520_260_0 : receipt cfg520_260_0 92588 = true :=
  BW.Pock.bill_of (R := 520) (G := 4340) (M := 405) (B := 780) (A := 92588) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_260_1 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_260_1 : Spec := ⟨520,5730,30000,780⟩

theorem bill520_260_1 : receipt cfg520_260_1 4089 = true :=
  BW.Pock.bill_of (R := 520) (G := 5730) (M := 30000) (B := 780) (A := 4089) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end

/-! ### BWPocketBill520_520_2 -/
section
namespace Wits.Gaussian.Local.Scatter.Narrow
open Low.Incoming
set_option maxRecDepth 48000

def cfg520_520_2 : Spec := ⟨520,5150,2600,1040⟩

theorem bill520_520_2 : receipt cfg520_520_2 13217 = true :=
  BW.Pock.bill_of (R := 520) (G := 5150) (M := 2600) (B := 1040) (A := 13217) (by decide +kernel)

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCurvature -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {S : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem sharpen (hh : Pattern μ S a) (hw : Radius S a w)
    (hc : Estimate w t k) (hx : x ∈ S) (hd : |x-a| ≤ t) :
    k ≤ deriv (deriv (R (post μ))) x/2 := by
  obtain ⟨ν,σ,τ,hν,hσ,hτ,A,m,n,hm,hs,hp⟩ := hh
  obtain ⟨h0,h1,o,i,od,om,ob,id',im,ib,kt,kt'⟩ := hc
  have hu : 1*(x-a) ≤ t := by linarith only [(abs_le.mp hd).2]
  have hv : -1*(x-a) ≤ t := by linarith only [(abs_le.mp hd).1]
  have method (p q : Side) (hp : Far (rebase σ x) 1 p ∧ m ≤ p.ratio*A)
      (hq : Far (rebase τ x) (-1) q ∧ n ≤ q.ratio*A)
      (ep : p.back=w+t) (eq : q.back=w+t)
      (hk : k ≤ 1-2*w^2-(budget p w+budget q w)) :
      k ≤ deriv (deriv (R (post μ))) x/2 := by
    have hy : Population (rebase μ x) (rebase ν x) (rebase σ x) (rebase τ x)
        A m n w (w+(x-a)) p q :=
      ⟨shift_mass hm x,shift_band hs h0 h1 hw hx,hp.1,hq.1,hp.2,hq.2,
      by linarith only [hu,ep],by linarith only [hv,eq]⟩
    exact hk.trans (lemma_S4_2 hy).2.2
  rcases hp with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
  · exact method o i (exposed_side h hx hu od om) (protected_side j hv id' im) ob ib kt
  · exact method i o (protected_side h hu id' im) (exposed_side j hx hv od om) ib ob
      (by rw [add_comm (budget i w)]; exact kt)
  exact method i i (protected_side h hu id' im) (protected_side j hv id' im) ib ib kt'

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketFrame -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {S : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def pressure (f : ℝ → ℝ) (a e z : ℝ) := e*deriv f (a+e*z)/2

structure Frame (μ : Measure ℝ) (S : Set ℝ) (a : ℝ) : Prop where
  cloud : Pattern μ S a
  interval : IsPreconnected S
  anchor : a ∈ S
  force : Forced (R (post μ))
  zero : deriv (R (post μ)) a = 0
  points : ∀ v ∈ S, |v-a| ≤ 0.52 ∧ 0.203 ≤ deriv (deriv (R (post μ))) v/2 ∧
    ∃ x, |x-a| ≤ 4.15 ∧ Opt 0.04 (R (post μ)) x v

structure Run (μ : Measure ℝ) (S : Set ℝ) (a e d : ℝ) : Prop where
  frame : Frame μ S a
  dir : |e|=1
  inside : ∀ z ∈ Icc (0:ℝ) d, a+e*z ∈ S
  start : pressure (R (post μ)) a e 0 = 0
  stop : pressure (R (post μ)) a e d ≤ 0.04*(4.15-d)

omit [IsProbabilityMeasure μ] in
theorem orient (hf : Frame μ S a) (hv : v ∈ S) :
    ∃ e, Run μ S a e |v-a| := by
  obtain ⟨_,_,x,hx,ho⟩ := hf.points v hv
  have hs := Wits.stationary ho (hf.force.diff _).hasDerivAt
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rcases le_total a v with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine ⟨1,hf,abs_one,?_,by simp [pressure,hf.zero],?_⟩
    · exact fun z hz => hf.interval.ordConnected.out hf.anchor hv
        ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    rw [pressure,one_mul,one_mul,show a+(v-a)=v by ring];linarith only [hr,hs]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  refine ⟨-1,hf,by norm_num,?_,by simp [pressure,hf.zero],?_⟩
  · exact fun z hz => hf.interval.ordConnected.out hv hf.anchor
      ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
  rw [pressure,show a+-1*(-(v-a))=v by ring];linarith only [hl,hs]

theorem pressure_deriv (hf : Forced F) (he : |e|=1) (a z : ℝ) :
    HasDerivAt (pressure F a e) (deriv (deriv F) (a+e*z)/2) z := by
  have he2 : e^2=1 := by rw [← sq_abs,he,one_pow]
  refine HasDerivAt.congr_deriv (((((hf.diff₂ _).hasDerivAt.comp z
    (((hasDerivAt_id' z).const_mul e).const_add a)).const_mul e).div_const 2)) (Eq.symm ?_)
  rw [mul_one];linear_combination -deriv (deriv F) (a+e*z)/2*he2

omit [IsProbabilityMeasure μ] in
theorem Run.gain (h : Run μ S a e d) (hlr : l < r)
    (hk : ∀ z ∈ Ioo l r, k ≤ deriv (deriv (R (post μ))) (a+e*z)/2) :
    k*(r-l) ≤ pressure (R (post μ)) a e r-pressure (R (post μ)) a e l := by
  have hd := pressure_deriv h.frame.force h.dir a
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope _ _ hlr
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hh := hk z hz
  rw [hz',le_div_iff₀ (sub_pos.mpr hlr)] at hh
  exact hh

omit [IsProbabilityMeasure μ] in
theorem Run.basic (h : Run μ S a e d) (hl : 0 ≤ l) (hr : l < d) :
    0.203*(d-l) ≤ pressure (R (post μ)) a e d-pressure (R (post μ)) a e l :=
  h.gain hr (fun z hz => (h.frame.points _ (h.inside z ⟨hl.trans hz.1.le,hz.2.le⟩)).2.1)

theorem Run.improve (h : Run μ S a e d) (hw : Radius S a w)
    (hg : Estimate w t k) (hl : 0 ≤ l) (hr : r ≤ d) (hlr : l < r) (hu : r ≤ t) :
    k*(r-l) ≤ pressure (R (post μ)) a e r-pressure (R (post μ)) a e l := by
  apply h.gain hlr
  intro z hz
  have hz' := hl.trans hz.1.le
  refine sharpen h.frame.cloud hw hg (h.inside z ⟨hz',hz.2.le.trans hr⟩) ?_
  rw [add_sub_cancel_left,abs_mul,h.dir,one_mul,abs_of_nonneg hz']
  exact hz.2.le.trans hu

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCost500 -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate500_125 : Estimate 0.500 0.125 0.466089 := by
  let o : Side := ⟨4.475,0.405,0.625,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.500 ≤ micro 32113 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg500_125_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill500_125_0
  let i : Side := ⟨5.865,30.000,0.625,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.500 ≤ micro 1798 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg500_125_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill500_125_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

theorem estimate500_250 : Estimate 0.500 0.250 0.419867 := by
  let o : Side := ⟨4.350,0.405,0.750,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.500 ≤ micro 76621 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg500_250_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill500_250_0
  let i : Side := ⟨5.740,30.000,0.750,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.500 ≤ micro 3512 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg500_250_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill500_250_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

theorem estimate500_375 : Estimate 0.500 0.375 0.270304 := by
  let o : Side := ⟨4.225,0.405,0.875,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.500 ≤ micro 222785 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg500_375_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill500_375_0
  let i : Side := ⟨5.615,30.000,0.875,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.500 ≤ micro 6911 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg500_375_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill500_375_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCost520 -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate520_130 : Estimate 0.520 0.130 0.420129 := by
  let o : Side := ⟨4.470,0.405,0.650,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.520 ≤ micro 37038 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg520_130_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill520_130_0
  let i : Side := ⟨5.860,30.000,0.650,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.520 ≤ micro 2033 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg520_130_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill520_130_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

theorem estimate520_260 : Estimate 0.520 0.260 0.362523 := by
  let o : Side := ⟨4.340,0.405,0.780,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.520 ≤ micro 92588 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg520_260_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill520_260_0
  let i : Side := ⟨5.730,30.000,0.780,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.520 ≤ micro 4089 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg520_260_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill520_260_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCost450 -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate450_225 : Estimate 0.450 0.225 0.543603 := by
  let o : Side := ⟨4.375,0.405,0.675,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.450 ≤ micro 48972 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg450_225_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill450_225_0
  let i : Side := ⟨5.765,30.000,0.675,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.450 ≤ micro 2425 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg450_225_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill450_225_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

theorem estimate450_450 : Estimate 0.450 0.450 0.348291 := by
  let o : Side := ⟨4.200,0.405,0.900,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.450 ≤ micro 238560 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg450_450_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill450_450_0
  let i : Side := ⟨5.540,30.000,0.900,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.450 ≤ micro 8149 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg450_450_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill450_450_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCost173 -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate173_173 : Estimate 0.173 0.173 0.930112 := by
  let o : Side := ⟨4.427,0.405,0.346,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.173 ≤ micro 9415 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg173_173_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill173_173_0
  let i : Side := ⟨5.817,30.000,0.346,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.173 ≤ micro 615 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg173_173_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill173_173_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCost180 -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate180_180 : Estimate 0.180 0.180 0.924370 := by
  let o : Side := ⟨4.420,0.405,0.360,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.180 ≤ micro 10178 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg180_180_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill180_180_0
  let i : Side := ⟨5.810,30.000,0.360,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.180 ≤ micro 652 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg180_180_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill180_180_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCost200 -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate200_200 : Estimate 0.200 0.200 0.906500 := by
  let o : Side := ⟨4.400,0.405,0.400,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.200 ≤ micro 12725 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg200_200_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill200_200_0
  let i : Side := ⟨5.790,30.000,0.400,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.200 ≤ micro 775 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg200_200_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill200_200_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCost250 -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate250_250 : Estimate 0.250 0.250 0.851436 := by
  let o : Side := ⟨4.350,0.405,0.500,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.250 ≤ micro 22363 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg250_250_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill250_250_0
  let i : Side := ⟨5.740,30.000,0.500,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.250 ≤ micro 1201 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg250_250_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill250_250_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCost360 -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate360_360 : Estimate 0.360 0.360 0.656590 := by
  let o : Side := ⟨4.240,0.405,0.720,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.360 ≤ micro 80883 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg360_360_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill360_360_0
  let i : Side := ⟨5.630,30.000,0.720,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.360 ≤ micro 3327 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg360_360_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill360_360_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketSequence -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {S : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem constrain (hf : Frame μ S a) (h : ∀ e d, Run μ S a e d → w < d → False) :
    Radius S a w := by
  intro v hv
  obtain ⟨e,he⟩ := orient hf hv
  exact le_of_not_gt (h e _ he)

theorem uniform (hf : Frame μ S a) (hw : Radius S a w) (hg : Estimate w w k)
    (hy : 0 < y) (hp : 0 < k+0.04) (hc : 0.04*4.15 ≤ (k+0.04)*y) :
    Radius S a y := by
  refine constrain hf (fun e d h hd => ?_)
  have hd' : 0 < d := hy.trans hd
  have hu : d ≤ w := by
    have hm := hw _ (h.inside d (right_mem_Icc.mpr hd'.le))
    rw [add_sub_cancel_left,abs_mul,h.dir,one_mul,abs_of_pos hd'] at hm
    exact hm
  have hh := h.improve hw hg (le_refl 0) (le_refl d) hd' hu
  linarith only [hh,h.start,h.stop,mul_lt_mul_of_pos_left hd hp,hc]

theorem first (hf : Frame μ S a) : Radius S a 0.500 := by
  have hw : Radius S a 0.520 := fun _ hv => by linarith only [(hf.points _ hv).1]
  refine constrain hf (fun e d h hd => ?_)
  have h1 := h.improve hw estimate520_130 (le_refl 0) (r:=0.130)
    (by linarith only [hd]) (by norm_num) le_rfl
  have h2 := h.improve hw estimate520_260 (l:=0.130) (r:=0.260)
    (by norm_num) (by linarith only [hd]) (by norm_num) le_rfl
  have h3 := h.basic (l:=0.260) (by norm_num) (by linarith only [hd])
  linarith only [h1,h2,h3,h.start,h.stop,hd]

theorem second (hf : Frame μ S a) : Radius S a 0.450 := by
  have hw := first hf
  refine constrain hf (fun e d h hd => ?_)
  have h1 := h.improve hw estimate500_125 (le_refl 0) (r:=0.125)
    (by linarith only [hd]) (by norm_num) le_rfl
  have h2 := h.improve hw estimate500_250 (l:=0.125) (r:=0.250)
    (by norm_num) (by linarith only [hd]) (by norm_num) le_rfl
  have h3 := h.improve hw estimate500_375 (l:=0.250) (r:=0.375)
    (by norm_num) (by linarith only [hd]) (by norm_num) le_rfl
  have h4 := h.basic (l:=0.375) (by norm_num) (by linarith only [hd])
  linarith only [h1,h2,h3,h4,h.start,h.stop,hd]

theorem third (hf : Frame μ S a) : Radius S a 0.360 := by
  have hw := second hf
  refine constrain hf (fun e d h hd => ?_)
  have hu : d ≤ 0.450 := by
    have hm := hw _ (h.inside d (right_mem_Icc.mpr (by linarith only [hd])))
    rw [add_sub_cancel_left,abs_mul,h.dir,one_mul,abs_of_pos (by linarith only [hd] : 0 < d)] at hm
    exact hm
  have h1 := h.improve hw estimate450_225 (le_refl 0) (r:=0.225)
    (by linarith only [hd]) (by norm_num) le_rfl
  have h2 := h.improve hw estimate450_450 (l:=0.225) (r:=d)
    (by norm_num) le_rfl (by linarith only [hd]) hu
  linarith only [h1,h2,h.start,h.stop,hd]

theorem refined (hf : Frame μ S a) (hv : v ∈ S) :
    |v-a| ≤ 0.173 ∧ 0.930112 ≤ deriv (deriv (R (post μ))) v/2 := by
  have h1 : Radius S a 0.250 := uniform hf (third hf) estimate360_360 (by norm_num)
    (by norm_num) (by norm_num)
  have h2 : Radius S a 0.200 := uniform hf h1 estimate250_250 (by norm_num)
    (by norm_num) (by norm_num)
  have h3 : Radius S a 0.180 := uniform hf h2 estimate200_200 (by norm_num)
    (by norm_num) (by norm_num)
  have h4 : Radius S a 0.173 := uniform hf h3 estimate180_180 (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨h4 v hv,sharpen hf.cloud h4 estimate173_173 hv (h4 v hv)⟩

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketPopulation -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

theorem central_floor (hp : p.σ=5) : 0.285 < share p 1.5 6.5 := by
  rw [share_eq _ (by norm_num),right_eq hp,right_eq hp,
    show (1.5:ℝ)/5=0.3 by norm_num, show (6.5:ℝ)/5=1.3 by norm_num]
  linarith only [at30000,at130000]

theorem outer_floor (hp : p.σ=5) : 0.034 < share p 8.9 13.55 := by
  rw [share_eq _ (by norm_num),right_eq hp,right_eq hp,
    show (8.9:ℝ)/5=1.78 by norm_num, show (13.55:ℝ)/5=2.71 by norm_num]
  linarith only [at178000,at271000]

theorem baseline (hp : p.σ=5) : right p 6.15 ≤ 0.405*share p 1.5 6.15 := by
  rw [share_eq _ (by norm_num),right_eq hp,right_eq hp,
    show (1.5:ℝ)/5=0.3 by norm_num, show (6.15:ℝ)/5=1.23 by norm_num]
  linarith only [at30000,at123000]

theorem centered_right (hp : p.σ=5) (ha : 0 ≤ a) (hb : a ≤ 4) :
    0.285 < share p (a-2.5) (a+2.5) := by
  have h := slide_window hp (t:=5) (x:=a-2.5) (y:=1.5) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])
  rw [show (1.5:ℝ)+5=6.5 by norm_num,show a-2.5+5=a+2.5 by ring] at h
  exact (central_floor hp).trans_le h

theorem centered (hp : p.σ=5) (ha : |a| ≤ 4) (hl : l ≤ a-2.5) (hr : a+2.5 ≤ r) :
    0.285 < share p l r := by
  apply lt_of_lt_of_le _ (measureReal_mono (Ioo_subset_Ioo hl hr))
  change 0.285 < share p (a-2.5) (a+2.5)
  rcases le_total 0 a with h|h
  · exact centered_right hp h (abs_le.mp ha).2
  have hh := centered_right hp (neg_nonneg.mpr h) (by linarith only [(abs_le.mp ha).1])
  rw [← reflect_share p (a-2.5) (a+2.5),
    show -(a+2.5) = -a-2.5 by ring,show -(a-2.5) = -a+2.5 by ring]
  exact hh

theorem exterior_floor (hp : p.σ=5) (ha : 4 ≤ a) (hb : a ≤ 11.4) :
    0.034 < share p (a-2.5) (a+2.15) := by
  have h := slide_window hp (t:=4.65) (x:=a-2.5) (y:=8.9) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])
  rw [show (8.9:ℝ)+4.65=13.55 by norm_num,show a-2.5+4.65=a+2.15 by ring] at h
  exact (outer_floor hp).trans_le h

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketInner -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3400000
set_option maxRecDepth 6300

def InnerEstimate (w k : ℝ) :=
  0 < w ∧ w ≤ 0.52 ∧ ∃ i : Side,
  i.dist=5.67-w ∧ i.ratio=2.6 ∧ i.back=2*w ∧
  k ≤ 1-2*w^2-(budget i w+budget i w)

theorem inner520 : InnerEstimate 0.52 0.432766 := by
  let i : Side := ⟨5.15,2.6,1.04,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.52 ≤ micro 13217 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg520_520_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill520_520_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

theorem inner360 : InnerEstimate 0.36 0.736782 := by
  let i : Side := ⟨5.31,2.6,0.72,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.36 ≤ micro 2009 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg360_360_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill360_360_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

theorem inner250 : InnerEstimate 0.25 0.873768 := by
  let i : Side := ⟨5.42,2.6,0.5,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.25 ≤ micro 616 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg250_250_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill250_250_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

theorem inner190 : InnerEstimate 0.19 0.92712 := by
  let i : Side := ⟨5.48,2.6,0.38,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.19 ≤ micro 340 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg190_190_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill190_190_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

theorem inner173 : InnerEstimate 0.173 0.939562 := by
  let i : Side := ⟨5.497,2.6,0.346,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.173 ≤ micro 290 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg173_173_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill173_173_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketSymmetric -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
def TwoSides (μ : Measure ℝ) (S : Set ℝ) (a : ℝ) : Prop :=
  ∃ (ν σ τ : Measure ℝ) (_ : IsProbabilityMeasure ν) (_ : IsProbabilityMeasure σ)
    (_ : IsProbabilityMeasure τ) (A m n : ℝ),
  Mix μ ν σ τ A m n ∧ (∀ᵐ v ∂ν, v ∈ S) ∧ m ≤ 2.6*A ∧ n ≤ 2.6*A ∧
  (∀ᵐ v ∂σ, 5.67 ≤ 1*(v-a)) ∧ ∀ᵐ v ∂τ, 5.67 ≤ -1*(v-a)

theorem central_curve (hs : TwoSides μ S a) (hw : Radius S a w)
    (hk : InnerEstimate w k) (hx : x ∈ S) :
    k ≤ deriv (deriv (R (post μ))) x/2 := by
  obtain ⟨ν,σ,τ,hν,hσ,hτ,A,m,n,hm,hh,hp,hn,hg,hg'⟩ := hs
  obtain ⟨h0,h1,i,id',im,ib,ik⟩ := hk
  obtain ⟨hl,hr⟩ := abs_le.mp (hw x hx)
  have h2 : Far (rebase σ x) 1 i := by
    apply shift_far
    filter_upwards [hg] with v hv
    linarith only [id',hv,hr]
  have h3 : Far (rebase τ x) (-1) i := by
    apply shift_far
    filter_upwards [hg'] with v hv
    linarith only [id',hv,hl]
  have h4 : Population (rebase μ x) (rebase ν x) (rebase σ x) (rebase τ x)
      A m n w (w+(x-a)) i i :=
    ⟨shift_mass hm x,shift_band hh h0 h1 hw hx,h2,h3,
      by rw [im];exact hp,by rw [im];exact hn,
      by linarith only [ib,hr],by linarith only [ib,hl]⟩
  exact ik.trans (lemma_S4_2 h4).2.2

def Valley (F : ℝ → ℝ) (S : Set ℝ) (a : ℝ) :=
  Forced F ∧ deriv F a = 0 ∧ a ∈ S ∧ IsPreconnected S ∧
    ∀ v ∈ S, ∃ x, |x-a| ≤ 4.15 ∧ Opt 0.04 F x v

theorem growth (hf : Valley F S a) (hb : ∀ v ∈ S, k ≤ deriv (deriv F) v/2)
    (hl : l ∈ S) (hr : r ∈ S) (hx : l < r) :
    k*(r-l) ≤ deriv F r/2-deriv F l/2 := by
  have hd (x : ℝ) := (hf.1.diff₂ x).hasDerivAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F)) hx
    hf.1.diff₂.continuous.continuousOn (fun z _ => hd z)
  rw [eq_div_iff (sub_ne_zero.mpr hx.ne')] at he
  have hm := hb z (hf.2.2.2.1.ordConnected.out hl hr (Ioo_subset_Icc_self hz))
  linarith only [he,mul_le_mul_of_nonneg_right hm (sub_pos.mpr hx).le]

theorem tighten (hf : Valley (R (post μ)) S a) (hs : TwoSides μ S a)
    (hw : Radius S a w) (hk : InnerEstimate w k)
    (hy : 0 < y) (hp : 0 < k+0.04) (hc : 0.04*4.15 ≤ (k+0.04)*y) :
    Radius S a y := by
  intro v hv
  obtain ⟨x,hx,ho⟩ := hf.2.2.2.2 v hv
  have he := Wits.stationary ho (hf.1.diff _).hasDerivAt
  rw [abs_le]
  constructor
  · by_contra! hi
    have hh := growth hf (fun _ h => central_curve hs hw hk h) hv hf.2.2.1 (by linarith only [hi,hy])
    linarith only [hh,hf.2.1,he,(abs_le.mp hx).1,hc,mul_lt_mul_of_pos_left hi hp]
  by_contra! hi
  have hh := growth hf (fun _ h => central_curve hs hw hk h) hf.2.2.1 hv (by linarith only [hi,hy])
  linarith only [hh,hf.2.1,he,(abs_le.mp hx).2,hc,mul_lt_mul_of_pos_left hi hp]

theorem central_sequence (hf : Valley (R (post μ)) S a) (hs : TwoSides μ S a)
    (hw : Radius S a 0.52) (hv : v ∈ S) :
    |v-a| ≤ 0.173 ∧ 0.939562 ≤ deriv (deriv (R (post μ))) v/2 := by
  have h1 : Radius S a 0.36 := tighten hf hs hw inner520 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Radius S a 0.25 := tighten hf hs h1 inner360 (by norm_num) (by norm_num) (by norm_num)
  have h3 : Radius S a 0.19 := tighten hf hs h2 inner250 (by norm_num) (by norm_num) (by norm_num)
  have h4 : Radius S a 0.173 := tighten hf hs h3 inner190 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h4 v hv,central_curve hs h4 inner173 hv⟩

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketApply -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}


def shell (F : ℝ → ℝ) (a l r : ℝ) : Set ℝ := inverseBranch F a '' Icc l r

structure Portion (F : ℝ → ℝ) (a l r : ℝ) : Prop where
  center : Center F a
  risk : F a < 0.16
  contains : a ∈ Ioo l r
  reach : ∀ x ∈ Icc l r, |x-a| ≤ 4.15
  inBasin : ∀ x ∈ Icc l r, ∃ u, Opt 0.04 F x u ∧ u ∈ basin F a

theorem data (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r)
    (hx : x ∈ Icc l r) : BranchData (R (p.fit T)) a x := by
  obtain ⟨u,ho,hu⟩ := h.inBasin x hx
  exact on_both_sides ht h.center h.risk ho hu (h.reach x hx)

theorem physical_frame (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r)
    (hp : Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a) :
    Frame (p.source.map T) (shell (R (p.fit T)) a l r) a := by
  let f := R (p.fit T)
  let F := inverseBranch f a
  have hf := actual ht
  have he : a ∈ Icc l r := Ioo_subset_Icc_self h.contains
  have hall (x : ℝ) (hx : x ∈ Icc l r) : BranchData f a x := data ht h hx
  have hc : ContinuousOn F (Icc l r) :=
    fun x hx => (hall x hx).2.2.2.2.1.continuousAt.continuousWithinAt
  refine ⟨hp,isPreconnected_Icc.image _ hc,?_,hf,h.center.2,?_⟩
  · refine ⟨a,he,?_⟩
    have hh := hall a he
    have h1 := hf.minimal h.center hh.2.1
    have h2 := hh.1 a
    unfold row at h2
    by_contra hn
    unfold f at h2
    linarith only [h1,h2,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  rintro _ ⟨x,hx,rfl⟩
  have hh := hall x hx
  exact ⟨hh.2.2.1.le,hh.2.2.2.1.le,x,h.reach x hx,hh.1⟩

theorem full_cap (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r)
    (hp : Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a) :
    ∀ x ∈ Icc l r, CapData (R (p.fit T)) a x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := physical_frame ht h hp
  intro x hx
  have he := refined hf (mem_image_of_mem (inverseBranch (R (p.fit T)) a) hx)
  refine ⟨data ht h hx,lt_of_le_of_lt he.1 (by norm_num),lt_of_lt_of_le (by norm_num) he.2⟩

theorem packet_strength (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r)
    (hp : Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a) (hx : x ∈ Icc l r) :
    let f := R (p.fit T)
    let F := inverseBranch f a
    |F x-a| < 0.175 ∧ 0.9294 < deriv (deriv f) (F x)/2 ∧
      0 < deriv F x ∧ deriv F x < 0.042 := by
  have hh := full_cap ht h hp
  have ha : a ∈ Icc l r := Ioo_subset_Icc_self h.contains
  exact ⟨(hh x hx).2.1,(hh x hx).2.2,(packet_bill ht h.center ha hx hh).1 x hx⟩

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketSupports -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {S E : Set ℝ}
def Edge (F : ℝ → ℝ) (r a e b : ℝ) :=
  ∃ v, Opt 0.04 F r v ∧ b ≤ e*(v-a)
def Exit (F : ℝ → ℝ) (r a e : ℝ) :=
  ∃ v, Opt 0.04 F r v ∧ 4.6 ≤ e*(v-a) ∧ 4.2 ≤ e*(v-inverseBranch F a r)

theorem actual_opt (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (x : ℝ) :
    Opt 0.04 (R (p.fit T)) x (T x) := by
  rw [← hk];exact (Remote.canonical_policy ht).opt x

theorem internal (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (h : Portion (R (p.fit T)) a l r) :
    ∀ᵐ v ∂group p T (Ioo l r), v ∈ shell (R (p.fit T)) a l r := by
  let F := inverseBranch (R (p.fit T)) a
  have hc : ContinuousOn F (Icc l r) :=
    fun x hx => (data ht h hx).2.2.2.2.1.continuousAt.continuousWithinAt
  have hs := (isCompact_Icc.image_of_continuousOn hc).measurableSet
  apply (ae_map_iff ht.1.sig.aemeasurable hs).mpr
  filter_upwards [ae_cond_mem measurableSet_Ioo] with x hx
  have hl : l ∈ Icc l r := left_mem_Icc.mpr (hx.1.trans hx.2).le
  have hr : r ∈ Icc l r := right_mem_Icc.mpr (hx.1.trans hx.2).le
  exact (isPreconnected_Icc.image F hc).ordConnected.out (mem_image_of_mem F hl)
    (mem_image_of_mem F hr)
    ⟨ordered (by norm_num) hx.1 (data ht h hl).1 (actual_opt ht hk x),
      ordered (by norm_num) hx.2 (actual_opt ht hk x) (data ht h hr).1⟩

theorem oriented_support (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hE : (e=1 ∧ E=Ioi r) ∨ (e=-1 ∧ E=Iio r)) (hv : Opt 0.04 (R (p.fit T)) r v) :
    ∀ᵐ y ∂group p T E, e*v ≤ e*y := by
  have hm : MeasurableSet E := by
    rcases hE with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact measurableSet_Ioi
    exact measurableSet_Iio
  have hm' : MeasurableSet {y : ℝ | e*v ≤ e*y} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  apply (ae_map_iff ht.1.sig.aemeasurable hm').mpr
  filter_upwards [ae_cond_mem hm] with x hx
  rcases hE with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa using (ordered (by norm_num) (mem_Ioi.mp hx) hv (actual_opt ht hk x))
  simpa using (ordered (by norm_num) (mem_Iio.mp hx) (actual_opt ht hk x) hv)

theorem support_edge (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hE : (e=1 ∧ E=Ioi r) ∨ (e=-1 ∧ E=Iio r))
    (h : Edge (R (p.fit T)) r a e b) :
    ∀ᵐ y ∂group p T E, b ≤ e*(y-a) := by
  obtain ⟨v,hv,hb⟩ := h
  filter_upwards [oriented_support ht hk hE hv] with y hy
  linarith only [hy,hb]

theorem support_exit (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (h : Portion (R (p.fit T)) a l r) (hx : Exit (R (p.fit T)) b a e)
    (hE : (e=1 ∧ E=Ioi r ∧ b=r) ∨ (e=-1 ∧ E=Iio l ∧ b=l))
    (hm : p.source.real E ≤ 0.405*share p l r) :
    Exposed (group p T E) (shell (R (p.fit T)) a l r) e a (p.source.real E) (share p l r) := by
  obtain ⟨v,hv,h1,h2⟩ := hx
  have he : (e=1 ∧ E=Ioi b) ∨ (e=-1 ∧ E=Iio b) := by
    rcases hE with ⟨g,q,rfl⟩|⟨g,q,rfl⟩
    · exact Or.inl ⟨g,q⟩
    exact Or.inr ⟨g,q⟩
  refine ⟨hm,?_⟩
  filter_upwards [oriented_support ht hk he hv] with y hy
  refine ⟨by linarith only [h1,hy],?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hh := (strict_piece (actual ht) (fun _ hz => data ht h hz)).monotoneOn
  rcases hE with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
  · linarith only [h2,hy,hh hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2]
  linarith only [h2,hy,hh (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketRelative -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

def tailTest (l r x : ℝ) :=
  (Ioi r).indicator (fun _ => (1:ℝ)) x - 0.405*(Ioo l r).indicator (fun _ => (1:ℝ)) x

theorem test_area (p : Parameters) (l r : ℝ) :
    Integrable (tailTest l r) p.source ∧
    (∫ x, tailTest l r x ∂p.source) = right p r-0.405*share p l r := by
  have h := (integrable_const (μ:=p.source) (1:ℝ)).indicator (measurableSet_Ioi (a:=r))
  have he := ((integrable_const (μ:=p.source) (1:ℝ)).indicator
    (measurableSet_Ioo (a:=l) (b:=r))).const_mul (0.405:ℝ)
  refine ⟨h.sub he,?_⟩
  rw [show tailTest l r = fun x => (Ioi r).indicator (fun _ => (1:ℝ)) x -
    0.405*(Ioo l r).indicator (fun _ => (1:ℝ)) x from rfl,integral_sub h he,
    integral_const_mul,integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioo,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  rfl

theorem right_ratio (hp : p.σ=5) (ha : 4 ≤ a) :
    right p (a+2.15) ≤ 0.405*share p (a-2.5) (a+2.15) := by
  have h1 := test_area p (a-2.5) (a+2.15)
  have h2 := test_area p 1.5 6.15
  rw [← sub_nonpos,← h1.2]
  refine signed_shift hp (t:=a-4) (a:=6.15) (sub_nonneg.mpr ha)
    h1.1 h2.1 ?_ ?_ ?_ (by rw [h2.2];exact sub_nonpos.mpr (baseline hp))
  · intro x
    have h : a-4+x ∈ Ioi (a+2.15) ↔ x ∈ Ioi (6.15:ℝ) := by
      simp only [mem_Ioi];constructor <;>intro h <;>linarith only [h]
    have g : a-4+x ∈ Ioo (a-2.5) (a+2.15) ↔ x ∈ Ioo (1.5:ℝ) 6.15 := by
      simp only [mem_Ioo];constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith only [hx,hy]
    simp only [tailTest,indicator,h,g,le_refl]
  · intro x hx
    rw [tailTest,indicator_of_notMem (show x ∉ Ioi (6.15:ℝ) from not_lt.mpr hx)]
    by_cases h : x ∈ Ioo (1.5:ℝ) 6.15
    · rw [indicator_of_mem h];norm_num
    rw [indicator_of_notMem h];norm_num
  intro x hx
  rw [tailTest,indicator_of_mem (mem_Ioi.mpr hx),
    indicator_of_notMem (show x ∉ Ioo (1.5:ℝ) 6.15 from fun h => not_lt.mpr hx.le h.2)]
  norm_num

theorem exterior (hp : p.σ=5) (ha : 4 ≤ a) (hb : a ≤ 11.4)
    (hl : l ≤ a-2.5) (hr : a+2.15 ≤ r) :
    0.034 < share p l r ∧ p.source.real (Ioi r) ≤ 0.405*share p l r := by
  have hs : share p (a-2.5) (a+2.15) ≤ share p l r := measureReal_mono (Ioo_subset_Ioo hl hr)
  exact ⟨(exterior_floor hp ha hb).trans_le hs,(measureReal_mono (Ioi_subset_Ioi hr)).trans
    ((right_ratio hp ha).trans (mul_le_mul_of_nonneg_left hs (by norm_num)))⟩

theorem exterior_left (hp : p.σ=5) (ha : a ≤ -4) (hb : -11.4 ≤ a)
    (hl : l ≤ a-2.15) (hr : a+2.5 ≤ r) :
    0.034 < share p l r ∧ p.source.real (Iio l) ≤ 0.405*share p l r := by
  have hh := exterior hp (a:=-a) (l:=-r) (r:=-l) (by linarith only [ha]) (by linarith only [hb])
    (by linarith only [hr]) (by linarith only [hl])
  rw [reflect_share] at hh
  rw [reflect_right]
  exact hh

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketCentral -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

structure Middle (F : ℝ → ℝ) (a l r : ℝ) : Prop where
  arc : Portion F a l r
  center : |a| ≤ 4
  left : l ≤ a-2.5
  right : a+2.5 ≤ r
  before : Edge F l a (-1) 5.67
  after : Edge F r a 1 5.67

theorem mass_ratio {E : Set ℝ} (ha : 0.285 < share p l r) (hd : Disjoint E (Ioo l r)) :
    p.source.real E ≤ 2.6*share p l r := by
  have h : p.source.real E + share p l r ≤ 1 := by
    rw [share,← measureReal_union hd measurableSet_Ioo]
    exact measureReal_le_one
  linarith only [ha,h]

theorem two_sides (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : Middle (R (p.fit T)) a l r) :
    TwoSides (p.source.map T) (shell (R (p.fit T)) a l r) a := by
  have hm := ht.1.sig
  have h1 := centered hp h.center h.left h.right
  have h2 := h.arc.contains.1.trans h.arc.contains.2
  refine ⟨_,_,_,grp_prob (open_mass p h2) hm,grp_prob (plus_mass p r) hm,
    grp_prob (minus_mass p l) hm,_,_,_,regroup_all p hm h2 (by
      change 0.034 ≤ share p l r;linarith only [h1]),
    internal ht hk h.arc, mass_ratio h1 ?_,mass_ratio h1 ?_,
    support_edge ht hk (Or.inl ⟨rfl,rfl⟩) h.after,
    support_edge ht hk (Or.inr ⟨rfl,rfl⟩) h.before⟩
  · exact disjoint_left.mpr (fun _ he hi => not_lt.mpr hi.2.le he)
  exact disjoint_left.mpr (fun _ he hi => not_lt.mpr hi.1.le he)

theorem valley_data (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r) :
    let f := R (p.fit T)
    Valley f (shell f a l r) a ∧ Radius (shell f a l r) a 0.52 := by
  let f := R (p.fit T)
  let F := inverseBranch f a
  have hf := actual ht
  have he : a ∈ Icc l r := Ioo_subset_Icc_self h.contains
  have hc : ContinuousOn F (Icc l r) :=
    fun x hx => (data ht h hx).2.2.2.2.1.continuousAt.continuousWithinAt
  refine ⟨⟨hf,h.center.2,?_,isPreconnected_Icc.image _ hc,?_⟩,?_⟩
  · refine ⟨a,he,?_⟩
    have hh := data ht h he
    have h1 := hf.minimal h.center hh.2.1
    have h2 := hh.1 a
    unfold row at h2
    by_contra hn
    linarith only [h1,h2,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,h.reach x hx,(data ht h hx).1⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (data ht h hx).2.2.1.le

theorem central_cap (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : Middle (R (p.fit T)) a l r) :
    ∀ x ∈ Icc l r, CapData (R (p.fit T)) a x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨hf,hw⟩ := valley_data ht h.arc
  intro x hx
  have he := central_sequence hf (two_sides ht hp hk h) hw
    (mem_image_of_mem (inverseBranch (R (p.fit T)) a) hx)
  exact ⟨data ht h.arc hx,lt_of_le_of_lt he.1 (by norm_num),lt_of_lt_of_le (by norm_num) he.2⟩

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketNeighbors -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

theorem separation_left (ho : CapData F b l) (hs : 6.193 ≤ a-b) :
    Edge F l a (-1) 5.99 :=
  ⟨_,ho.1.1,by linarith only [hs,(abs_lt.mp ho.2.1).2]⟩

theorem separation_right (ho : CapData F b r) (hs : 6.193 ≤ b-a) :
    Edge F r a 1 5.99 :=
  ⟨_,ho.1.1,by linarith only [hs,(abs_lt.mp ho.2.1).1]⟩

def East (F : ℝ → ℝ) (a l r : ℝ) :=
  a ∈ Icc (4:ℝ) 11.4 ∧ l ≤ a-2.5 ∧ a+2.15 ≤ r ∧
  Exit F r a 1 ∧ ∃ b y, Middle F b y l ∧ 6.193 ≤ a-b

def West (F : ℝ → ℝ) (a l r : ℝ) :=
  a ∈ Icc (-11.4:ℝ) (-4) ∧ l ≤ a-2.15 ∧ a+2.5 ≤ r ∧
  Exit F l a (-1) ∧ ∃ b y, Middle F b r y ∧ 6.193 ≤ b-a

theorem east_pattern (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : Portion (R (p.fit T)) a l r) (he : East (R (p.fit T)) a l r) :
    Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a := by
  obtain ⟨ha,hl,hr,hx,b,y,hm,hs⟩ := he
  have hh := exterior hp ha.1 ha.2 hl hr
  have hn := separation_left (central_cap ht hp hk hm l (right_mem_Icc.mpr
    (hm.arc.contains.1.trans hm.arc.contains.2).le)) hs
  have h1 := ht.1.sig
  have h2 := h.contains.1.trans h.contains.2
  refine ⟨_,_,_,grp_prob (open_mass p h2) h1,grp_prob (plus_mass p r) h1,
    grp_prob (minus_mass p l) h1,_,_,_,regroup_all p h1 h2 hh.1.le,internal ht hk h,
    Or.inl ⟨support_exit ht hk h hx (Or.inl ⟨rfl,rfl,rfl⟩) hh.2,
      ?_,support_edge ht hk (Or.inr ⟨rfl,rfl⟩) hn⟩⟩
  apply le_trans measureReal_le_one
  change 1 ≤ 30*share p l r
  linarith only [hh.1]

theorem west_pattern (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : Portion (R (p.fit T)) a l r) (he : West (R (p.fit T)) a l r) :
    Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a := by
  obtain ⟨ha,hl,hr,hx,b,y,hm,hs⟩ := he
  have hh := exterior_left hp ha.2 ha.1 hl hr
  have hn := separation_right (central_cap ht hp hk hm r (left_mem_Icc.mpr
    (hm.arc.contains.1.trans hm.arc.contains.2).le)) hs
  have h1 := ht.1.sig
  have h2 := h.contains.1.trans h.contains.2
  refine ⟨_,_,_,grp_prob (open_mass p h2) h1,grp_prob (plus_mass p r) h1,
    grp_prob (minus_mass p l) h1,_,_,_,regroup_all p h1 h2 hh.1.le,internal ht hk h,
    Or.inr (Or.inl ⟨⟨?_,support_edge ht hk (Or.inl ⟨rfl,rfl⟩) hn⟩,
      support_exit ht hk h hx (Or.inr ⟨rfl,rfl,rfl⟩) hh.2⟩)⟩
  apply le_trans measureReal_le_one
  change 1 ≤ 30*share p l r
  linarith only [hh.1]

end Wits.Gaussian.Local.Scatter.Narrow
end
end

/- Source module: PracPocketFinal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

def FullPiece (F : ℝ → ℝ) (a l r : ℝ) :=
  Portion F a l r ∧ (Middle F a l r ∨ East F a l r ∨ West F a l r)

theorem middle_of_adjacent (h : Portion F a l r) (ha : |a| ≤ 4)
    (hl : 2.5 ≤ a-l) (hr : 2.5 ≤ r-a)
    (hx : 6.193 ≤ a-x) (hy : 6.193 ≤ y-a)
    (h1 : BranchData F x l) (h2 : BranchData F y r) :
    Middle F a l r := by
  refine ⟨h,ha,by linarith only [hl],by linarith only [hr],⟨_,h1.1,?_⟩,⟨_,h2.1,?_⟩⟩
  · linarith only [hx,(abs_lt.mp h1.2.2.1).2]
  linarith only [hy,(abs_lt.mp h2.2.2.1).1]

theorem piece_cap (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : FullPiece (R (p.fit T)) a l r) :
    ∀ x ∈ Icc l r, CapData (R (p.fit T)) a x := by
  rcases h with ⟨ha,h⟩
  rcases h with h|h|h
  · exact central_cap ht hp hk h
  · exact full_cap ht ha (east_pattern ht hp hk ha h)
  exact full_cap ht ha (west_pattern ht hp hk ha h)

theorem lemma_S4_3 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : FullPiece (R (p.fit T)) a l r) :
    let f := R (p.fit T)
    let F := inverseBranch f a
    (∀ x ∈ Icc l r, |F x-a| < 0.175 ∧ 0.9294 < deriv (deriv f) (F x)/2 ∧
        0 < deriv F x ∧ deriv F x < 0.042) ∧
    (∀ b y, FullPiece f b r y → 6.193 ≤ b-a →
      5.843 < inverseBranch f b r-F r ∧ 2.7 < r-a ∧ 2.7 < b-r) := by
  have hl := piece_cap ht hp hk h
  have ha := h.1.contains
  have he : a ∈ Icc l r := Ioo_subset_Icc_self ha
  constructor
  · intro x hx
    exact ⟨(hl x hx).2.1,(hl x hx).2.2,(packet_bill ht h.1.center he hx hl).1 x hx⟩
  intro b y hb hs
  have hr := piece_cap ht hp hk hb
  have hd := hb.1.contains
  have hh := packet_length ht h.1.center hb.1.center h.1.risk hb.1.risk
    (show r ∈ Icc a b from ⟨ha.2.le,hd.1.le⟩) hs
    (fun z hz => hl z ⟨ha.1.le.trans hz.1,hz.2⟩) (fun z hz => hr z ⟨hz.1,hz.2.trans hd.2.le⟩)
  exact ⟨hh.2.2,hh.1,hh.2.1⟩

end Wits.Gaussian.Local.Scatter.Narrow
end
end
