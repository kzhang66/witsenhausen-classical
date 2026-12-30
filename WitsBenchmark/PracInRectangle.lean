/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracInPoly

public import WitsBenchmark.PracInDifferent

/- Source module: PracInChord_M -/
@[expose] public section

/-! ### PracInChord -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def blend (r a b : ℝ) := (1-r)*a+r*b

theorem blend_le (hr : r ∈ Icc (0:ℝ) 1) (hx : x ≤ a) (hy : y ≤ b) :
    blend r x y ≤ blend r a b :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2)) (mul_le_mul_of_nonneg_left hy hr.1)

theorem blend_high (hr : r ∈ Icc (0:ℝ) 1) (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ blend r a b := by
  have ht := blend_le hr ha hb
  rwa [show blend r x x = x by unfold blend;ring] at ht

theorem blend_pos (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ blend r a b := blend_high hr ha hb

theorem part_unit (hx : x ∈ Icc a (a+0.025)) : 40*(x-a) ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

theorem chord (h1 : ∀ x, HasDerivAt F (G x) x)
    (h2 : ∀ x, HasDerivAt G (H x) x)
    (hM : 0 ≤ B) (hp : ∀ x ∈ Icc a (a+0.025), H x ≤ B)
    (hx : x ∈ Icc a (a+0.025)) :
    blend (40*(x-a)) (F a) (F (a+0.025)) - B/12800 ≤ F x := by
  let f := fun y => F y - B*y^2/2
  let g := fun y => G y - B*y
  have h3 (y : ℝ) : HasDerivAt f (g y) y := by
    unfold f g
    convert (h1 y).fun_sub ((((hasDerivAt_id' y).pow 2).const_mul B).div_const 2) using 1
    ring
  have h4 (y : ℝ) : HasDerivAt g (H y-B) y := by
    simpa only [g,mul_one] using (h2 y).fun_sub ((hasDerivAt_id' y).const_mul B)
  have hc : ConcaveOn ℝ (Icc a (a+0.025)) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun y _ => (h3 y).continuousAt.continuousWithinAt)
      (fun y _ => (h3 y).hasDerivWithinAt) (fun y _ => (h4 y).hasDerivWithinAt)
      (fun y hy => sub_nonpos.mpr (hp y (interior_subset hy)))
  have hr := part_unit hx
  have hab : a ≤ a+0.025 := by linarith
  have ht := hc.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (sub_nonneg.mpr hr.2)
    hr.1 (sub_add_cancel 1 (40*(x-a)))
  simp only [smul_eq_mul,show (1-40*(x-a))*a+40*(x-a)*(a+0.025) = x by ring,f] at ht
  unfold blend
  linarith only [ht,mul_nonneg hM (sq_nonneg (x-a-0.0125))]

theorem chord_paid (h1 : ∀ x, HasDerivAt F (G x) x)
    (h2 : ∀ x, HasDerivAt G (H x) x)
    (h0 : 0 ≤ K) (h3 : 0 ≤ L) (hp : ∀ x ∈ Icc a (a+0.025), H x ≤ K ∧ H x ≤ L)
    (hx : x ∈ Icc a (a+0.025)) :
    blend (40*(x-a)) (F a-K/12800) (F (a+0.025)-L/12800) ≤ F x := by
  have h := chord h1 h2 (blend_pos (part_unit hx) h0 h3)
    (fun y hy => blend_high (part_unit hx) (hp y hy).1 (hp y hy).2) hx
  refine le_trans (le_of_eq ?_) h
  unfold blend;ring

end Wits.Gaussian.Local.Low.Incoming
end
end

/-! ### PracInEnclose -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem triangle_sum (ha : |x| ≤ a) (hb : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem triangle_sub (ha : |x| ≤ a) (hb : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add ha hb)

theorem box_mul (ha : |x| ≤ a) (hb : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem box_pos (ha : 0 ≤ a) : |a| ≤ a := (abs_of_nonneg ha).le

theorem box_pow (ha : |x| ≤ a) (n : ℕ) : |x^n| ≤ a^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ha _

theorem box_h2 (ha : |x| ≤ a) : |h2 x| ≤ u2 a :=
  triangle_sub (box_pow ha 2) (by norm_num)

theorem box_h3 (ha : |x| ≤ a) : |h3 x| ≤ u3 a :=
  triangle_sub (box_pow ha 3) (box_mul (by norm_num) ha)

theorem box_h4 (ha : |x| ≤ a) : |h4 x| ≤ u4 a := by
  have he := (le_abs_self (x^4)).trans (box_pow ha 4)
  unfold h4 u4
  rw [abs_le]
  constructor
  · linarith only [he,sq_nonneg (x^2-1.5)]
  linarith only [he,sq_nonneg x]

def allowed (k u z : ℝ) := z ∈ Icc (-5:ℝ) 0 ∨ (k=0 ∧ u=0)

theorem box_weight (hk : 0 ≤ k) (hu : 0 ≤ u) (hz : |z| ≤ a) (ha : allowed k u z) :
    |weight k u z| ≤ w0 k u a ∧ |wd k u z| ≤ w1 k u a ∧ |wdd k u z| ≤ w2 k u := by
  rcases ha with ⟨hl,hr⟩|⟨rfl,rfl⟩
  · have h0 : |1+z/5| ≤ 1 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    have h1 : |1+0.4*z| ≤ 1 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    have h2 : |2+0.6*z| ≤ 3 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    have h3 : |2+1.2*z| ≤ 4 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
    refine ⟨?_,?_,?_⟩
    · rw [weight,mul_comm _ (k-u*z)]
      apply box_mul (triangle_sub (box_pos hk) (box_mul (box_pos hu) hz))
      simpa only [abs_neg,mul_one] using box_mul (show |-z| ≤ a by rwa [abs_neg]) h0
    · rw [show wd k u z = u*z*(2+0.6*z)-k*(1+0.4*z) by unfold wd;ring]
      refine le_trans (triangle_sub (box_mul (box_mul (box_pos hu) hz) h2) (box_mul (box_pos hk) h1)) ?_
      unfold w1;exact le_of_eq (by ring)
    · rw [show wdd k u z = u*(2+1.2*z)-0.4*k by unfold wdd;ring]
      refine le_trans (triangle_sub (box_mul (box_pos hu) h3) (box_mul (box_pos (by norm_num : (0:ℝ)≤0.4)) (box_pos hk))) ?_
      unfold w2;exact le_of_eq (by ring)
  simp [weight,wd,wdd,w0,w1,w2]

end Wits.Gaussian.Local.Low.Incoming
end
end

/-! ### PracInVertex -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {N M : ℤ}

def proxy (t z e k u η g v : ℝ) :=
  let s := z-t
  (bell s*aPoly s k u z + bell z*aBase η z)*v^2 +
    (bell s*bPoly s t e k u z g + bell z*bBase e η z)*v

theorem code_eq (i : ℤ) : size (i*25) = coord i := by
  unfold size coord
  push_cast;ring

theorem coord_sub (i j : ℤ) : coord (i-j)=coord i-coord j := by
  unfold coord
  rw [Int.cast_sub,sub_div]

theorem add_coeff (i j : ℤ) : coeff (i+j) = coeff i+coeff j := by
  unfold coeff;rw [Int.cast_add,add_div]

theorem bound_point (c : Tune) (g i j e k u l : ℤ)
    (hi : |coord i| ≤ 8) (hj : |coord (i-j)| ≤ 8) (hv : v ∈ Icc (0:ℝ) (Rise.read l)) :
    money (bound c g i j e k u l) ≤
      proxy (coord j) (coord i) (e:ℝ) (size k) (size u) (size c.eta) (size g) v := by
  unfold bound
  refine (paid hv).trans ?_
  dsimp only [proxy]
  rw [add_coeff,add_coeff]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine le_trans (add_le_add (estimated hj) (estimated hi)) ?_
    rw [poly_a,base_a,code_eq,code_eq,coord_sub]
  apply mul_le_mul_of_nonneg_right _ hv.1
  refine le_trans (add_le_add (estimated hj) (estimated hi)) ?_
  rw [poly_b,base_b,code_eq,code_eq,code_eq,coord_sub]

theorem knot_bound (b : Region) (c : Tune) (i j a h w : ℤ)
    (hi : |coord a| ≤ 8) (hj : |coord (a-j)| ≤ 8)
    (hv : v ∈ Icc (-Rise.read w) (Rise.read h)) :
    money (knotCost b c i j a h w) ≤
      if 0 ≤ v then proxy (coord j) (coord a) 1 0 0 (size c.eta) (size b.jump) v
      else proxy (coord j) (coord a) (-1) (if patch i then size c.k else 0)
        (if patch i then size c.u else 0) (size c.eta) (size b.jump) (-v) := by
  have hm (x y : ℤ) : money (min x y) = min (money x) (money y) := by
    unfold money
    rw [Int.cast_min,min_div_div_right (by norm_num [total,amp])]
  rw [knotCost,hm]
  by_cases h' : 0 ≤ v
  · rw [if_pos h']
    apply min_le_of_left_le
    simpa only [Int.cast_one,show size 0=0 by norm_num [size]] using
      bound_point c b.jump a j 1 0 0 h hi hj (v:=v) ⟨h',hv.2⟩
  · rw [if_neg h']
    apply min_le_of_right_le
    have hh := bound_point c b.jump a j (-1) (if patch i then c.k else 0) (if patch i then c.u else 0)
      w hi hj (v:=-v) ⟨by linarith only [h'],by linarith only [hv.1]⟩
    by_cases hp : patch i <;> simpa [hp,show size 0=0 by norm_num [size]] using hh

end Wits.Gaussian.Local.Low.Incoming
end
end
end

/- Source module: PracInShift -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def extra1 (s k u z : ℝ) := wd k u z-s*weight k u z
def extra2 (s k u z : ℝ) := wdd k u z-2*s*wd k u z+h2 s*weight k u z
def extra3 (s k u z : ℝ) :=
  w3 u-3*s*wdd k u z+3*h2 s*wd k u z-h3 s*weight k u z

def atNode (t k u η g v z : ℝ) :=
  basic t z v + bell (z-t)*(-weight k u z*v^2+(extra1 (z-t) k u z-g*weight k u z)*v)
    + η*bell z*(z*v^2-2*v)
def atNodeZ (t k u η g v z : ℝ) :=
  bell (z-t)*((-h3 (z-t)/2-extra1 (z-t) k u z)*v^2+
     (2*h2 (z-t)+t*h3 (z-t)+extra2 (z-t) k u z-g*extra1 (z-t) k u z)*v)
    + η*bell z*(-h2 z*v^2+2*z*v)
def atNodeZZ (t k u η g v z : ℝ) :=
  bell (z-t)*((h4 (z-t)/2-extra2 (z-t) k u z)*v^2+
     (-2*h3 (z-t)-t*h4 (z-t)+extra3 (z-t) k u z-g*extra2 (z-t) k u z)*v)
    + η*bell z*(h3 z*v^2-2*h2 z*v)

theorem extra1_d (t k u z : ℝ) :
    HasDerivAt (fun x => extra1 (x-t) k u x)
      (wdd k u z-(weight k u z+(z-t)*wd k u z)) z := by
  simpa only [one_mul,extra1] using (wd_D k u z).fun_sub
    (((hasDerivAt_id' z).sub_const t).fun_mul (weight_D k u z))

theorem extra2_d (t k u z : ℝ) :
    HasDerivAt (fun x => extra2 (x-t) k u x)
      (w3 u-(2*wd k u z+2*(z-t)*wdd k u z)+
      (2*(z-t)*weight k u z+h2 (z-t)*wd k u z)) z := by
  have hs := (hasDerivAt_id' z).sub_const t
  have hq : HasDerivAt (fun x => h2 (x-t)) (2*(z-t)*1) z := by
    exact (h2_D (z-t)).comp z hs
  simpa only [mul_one,extra2] using ((wdd_D k u z).fun_sub
    ((hs.const_mul 2).fun_mul (wd_D k u z))).fun_add (hq.fun_mul (weight_D k u z))

theorem atNode_d (t k u η g v z : ℝ) :
    HasDerivAt (atNode t k u η g v) (atNodeZ t k u η g v z) z := by
  have he := hasDerivAt_id' z
  have hs := he.sub_const t
  have hq : HasDerivAt (fun x => h2 (x-t)) (2*(z-t)*1) z := by
    exact (h2_D (z-t)).comp z hs
  have hw := weight_D k u z
  have h0 := (density_z z t).mul (((hq.div_const 2).mul_const (v^2)).sub
    (((hs.const_mul 2).add (hq.const_mul t)).mul_const v))
  have h1 := (density_z z t).mul ((hw.neg.mul_const (v^2)).add
    (((extra1_d t k u z).sub (hw.const_mul g)).mul_const v))
  have h2' := ((density_D z).const_mul η).mul ((he.mul_const (v^2)).sub_const (2*v))
  convert (h0.add h1).add h2' using 1
  try any_goals (funext _; rfl)
  unfold atNodeZ extra1 extra2 h2 h3
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem atNode_dd (t k u η g v z : ℝ) :
    HasDerivAt (atNodeZ t k u η g v) (atNodeZZ t k u η g v z) z := by
  have he := hasDerivAt_id' z
  have hs := he.sub_const t
  have hq : HasDerivAt (fun x => h2 (x-t)) (2*(z-t)*1) z := by
    exact (h2_D (z-t)).comp z hs
  have hp : HasDerivAt (fun x => h3 (x-t)) (3*h2 (z-t)*1) z := by
    exact (h3_D (z-t)).comp z hs
  have hw := extra1_d t k u z
  have h0 := (density_z z t).mul ((((hp.neg.div_const 2).sub hw).mul_const (v^2)).add
    (((((hq.const_mul 2).add (hp.const_mul t)).add (extra2_d t k u z)).sub
      (hw.const_mul g)).mul_const v))
  have h2' := ((density_D z).const_mul η).mul (((h2_D z).neg.mul_const (v^2)).add
    ((he.const_mul 2).mul_const v))
  convert h0.add h2' using 1
  try any_goals (funext _; rfl)
  unfold atNodeZZ extra1 extra2 extra3 h2 h3 h4
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInDerivativeBounds -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem extra_bounds (hk : 0 ≤ k) (hu : 0 ≤ u) (hz : |z| ≤ b) (hs : |s| ≤ a)
    (ha : allowed k u z) :
    |extra2 s k u z| ≤ pay2 k u a b ∧ |extra3 s k u z| ≤ pay3 k u a b := by
  obtain ⟨hw,hp,hq⟩ := box_weight hk hu hz ha
  have h3 : |w3 u| ≤ w3 u := box_pos (by unfold w3;positivity)
  constructor
  · exact triangle_sum (triangle_sub hq (box_mul (box_mul (by norm_num) hs) hp))
      (box_mul (box_h2 hs) hw)
  exact triangle_sub (triangle_sum
    (triangle_sub h3 (box_mul (box_mul (by norm_num) hs) hq))
    (box_mul (box_mul (by norm_num) (box_h2 hs)) hp)) (box_mul (box_h3 hs) hw)

theorem box_half (ha : |x| ≤ a) : |x/2| ≤ a/2 := by
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact div_le_div_of_nonneg_right ha (by norm_num)

theorem box_bell (hx : |x| ≤ 8) (hy : |y-x| ≤ 0.05) : |bell y| ≤ 2*bell x := by
  rw [abs_of_nonneg (show 0 ≤ bell y from gaussianPDFReal_nonneg ..)]
  exact density_ratio hx hy

theorem close_abs (hy : |y-x| ≤ a) : |y| ≤ |x|+a := by
  have hh := triangle_sum (le_refl |x|) hy
  rwa [add_sub_cancel] at hh

def debitT (t z v : ℝ) :=
  let m := highS (z-t)
  2*bell (z-t)*(u4 m/2*v^2+(4*u3 m+0.6*u4 m)*|v|)

def debitZ (t z k u η g v : ℝ) :=
  let m := highS (z-t)
  let n := highZ z
  2*bell (z-t)*((u4 m/2+pay2 k u m n)*v^2+(2*u3 m+0.6*u4 m+pay3 k u m n+g*pay2 k u m n)*|v|)
    + 2*|η| * bell z*(u3 n*v^2+2*u2 n*|v|)

theorem pay_time (v : ℝ) (ht : |t| ≤ 0.6) (hb : |b-a| ≤ 8)
    (hs : |(z-t)-(b-a)| ≤ 0.05) :
    |basicTT t z v| ≤ debitT a b v := by
  have hh : |z-t| ≤ highS (b-a) := close_abs hs
  have h1 := box_h4 hh
  have h2 := box_h3 hh
  exact box_mul (box_bell hb hs)
    (triangle_sub (box_mul (box_half h1) (box_pos (sq_nonneg v)))
      (box_mul (triangle_sum (box_mul (by norm_num) h2) (box_mul ht h1)) le_rfl))

theorem pay_observation (v η : ℝ) (ht : |t| ≤ 0.6) (hb : |b-t| ≤ 8)
    (hb' : |b| ≤ 8) (hz : |z-b| ≤ 0.025) (hk : 0 ≤ k) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (ha : allowed k u z) : |atNodeZZ t k u η g v z| ≤ debitZ t b k u η g v := by
  have hs : |(z-t)-(b-t)| ≤ 0.05 := by rw [sub_sub_sub_cancel_right];linarith only [hz]
  have hh : |z-t| ≤ highS (b-t) := close_abs hs
  have h0 : |z| ≤ highZ b := close_abs hz
  have h1 := box_h4 hh
  have h2 := box_h3 hh
  obtain ⟨h3,h4⟩ := extra_bounds hk hu h0 hh ha
  have hη : |η*bell z| ≤ 2*|η| * bell b := by
    have he := box_mul (le_refl |η|) (box_bell hb' (y:=z) (by linarith only [hz]))
    linarith only [he]
  apply triangle_sum
  · exact box_mul (box_bell hb hs) (triangle_sum
      (box_mul (triangle_sub (box_half h1) h3) (box_pos (sq_nonneg v)))
      (box_mul (triangle_sub (triangle_sum
        (triangle_sub (box_mul (by norm_num) h2) (box_mul ht h1)) h4) (box_mul (box_pos hg) h3)) le_rfl))
  exact box_mul hη (triangle_sub (box_mul (box_h3 h0) (box_pos (sq_nonneg v)))
    (box_mul (box_mul (by norm_num) (box_h2 h0)) le_rfl))

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInAdjusted -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def adjusted (t z k u η g v : ℝ) :=
  atNode t k u η g v z - (debitT t z v+debitZ t z k u η g v)/12800

theorem adjusted_eq (hv : 0 ≤ v) (he : e=1 ∨ e= -1) (t z k u η g : ℝ) :
    adjusted t z k u η g (e*v) = proxy t z e k u η g v := by
  unfold adjusted atNode basic extra1 debitT debitZ proxy aPoly bPoly aBase bBase
  have h1 : |e*v| = v := by
    rcases he with rfl|rfl <;> simp [abs_of_nonneg hv]
  have h2' : (e*v)^2 = v^2 := by
    rcases he with rfl|rfl <;> ring
  simp only [h1,h2']
  ring

def cutK (i : ℤ) (v k : ℝ) :=
  if 0 ≤ v then 0 else if patch i then k else 0

theorem cut_pos (i : ℤ) (v : ℝ) (hk : 0 ≤ k) : 0 ≤ cutK i v k := by
  unfold cutK
  split_ifs <;> first | exact hk | exact le_rfl

theorem projected (b : Region) (c : Tune) (i j a h w : ℤ)
    (hi : |coord a| ≤ 8) (hj : |coord (a-j)| ≤ 8)
    (hv : v ∈ Icc (-Rise.read w) (Rise.read h)) :
    money (knotCost b c i j a h w) ≤
      adjusted (coord j) (coord a) (cutK i v (size c.k)) (cutK i v (size c.u))
        (size c.eta) (size b.jump) v := by
  refine le_trans (knot_bound b c i j a h w hi hj hv) (le_of_eq ?_)
  unfold cutK
  by_cases h0 : 0 ≤ v
  · simp only [if_pos h0]
    rw [← adjusted_eq h0 (Or.inl rfl),one_mul]
  simp only [if_neg h0]
  rw [← adjusted_eq (by linarith only [h0] : 0 ≤ -v) (Or.inr rfl),neg_one_mul,neg_neg]

theorem near_both (hx : x ∈ Icc a (a+0.025)) (hb : b=a ∨ b=a+0.025) : |x-b| ≤ 0.025 := by
  rcases hb with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [hx.1,hx.2]

def vertexCondition (a b : ℝ) :=
  |a| ≤ 0.6 ∧ |b| ≤ 8 ∧ |b-a| ≤ 8

theorem z_chord (v η : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (ha : ∀ y ∈ Icc b (b+0.025), allowed k u y)
    (hb : ∀ y : ℝ, y=b ∨ y=b+0.025 → vertexCondition t y)
    (hz : z ∈ Icc b (b+0.025)) :
    blend (40*(z-b)) (adjusted t b k u η g v) (adjusted t (b+0.025) k u η g v)
      ≤ atNode t k u η g v z -
        blend (40*(z-b)) (debitT t b v) (debitT t (b+0.025) v)/12800 := by
  have h0 (y : ℝ) (hy : y ∈ Icc b (b+0.025)) (a : ℝ) (ha' : a=b ∨ a=b+0.025) :
      |atNodeZZ t k u η g v y| ≤ debitZ t a k u η g v := by
    obtain ⟨ht,h1,h2⟩ := hb a ha'
    exact pay_observation v η ht h2 h1 (near_both hy ha') hk hu hg (ha y hy)
  have hc := chord_paid (atNode_d t k u η g v) (atNode_dd t k u η g v)
    ((abs_nonneg _).trans (h0 _ hz _ (Or.inl rfl))) ((abs_nonneg _).trans (h0 _ hz _ (Or.inr rfl)))
    (fun y hy => ⟨(le_abs_self _).trans (h0 y hy _ (Or.inl rfl)),
      (le_abs_self _).trans (h0 y hy _ (Or.inr rfl))⟩) hz
  unfold adjusted blend
  unfold blend at hc
  linarith only [hc]

end Wits.Gaussian.Local.Low.Incoming
end
end

/- Source module: PracInRectangle -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def portion (a x : ℝ) := 40*(x-a)
def shortInterval (a : ℝ) := Icc a (a+0.025)
def edge (a b : ℝ) := b=a ∨ b=a+0.025
def rectangle (a b : ℝ) :=
  (∀ y ∈ shortInterval a, |y| ≤ 0.6) ∧ ∀ u, edge a u → ∀ v, edge b v → vertexCondition u v

def timeDebit (b z v a : ℝ) :=
  blend (portion b z) (debitT a b v) (debitT a (b+0.025) v)

theorem t_chord (v : ℝ) (hr : rectangle a b) (ht : t ∈ shortInterval a) (hz : z ∈ shortInterval b) :
    blend (portion a t) (basic a z v-timeDebit b z v a/12800)
      (basic (a+0.025) z v-timeDebit b z v (a+0.025)/12800) ≤ basic t z v := by
  have h0 (y : ℝ) (hy : y ∈ shortInterval a) (p : ℝ) (hp : edge a p)
      (q : ℝ) (hq : edge b q) : |basicTT y z v| ≤ debitT p q v := by
    apply pay_time v (hr.1 y hy) (hr.2 p hp q hq).2.2
    rw [show z-y-(q-p) = z-q-(y-p) by ring]
    exact (triangle_sub (near_both hz hq) (near_both hy hp)).trans (by norm_num)
  have h1 (y : ℝ) (hy : y ∈ shortInterval a) (p : ℝ) (hp : edge a p) :
      |basicTT y z v| ≤ timeDebit b z v p :=
    blend_high (part_unit hz) (h0 y hy p hp _ (Or.inl rfl)) (h0 y hy p hp _ (Or.inr rfl))
  exact chord_paid (basic_t z v) (basic_tt z v)
    ((abs_nonneg _).trans (h1 t ht _ (Or.inl rfl))) ((abs_nonneg _).trans (h1 t ht _ (Or.inr rfl)))
    (fun y hy => ⟨(le_abs_self _).trans (h1 y hy _ (Or.inl rfl)),
      (le_abs_self _).trans (h1 y hy _ (Or.inr rfl))⟩) ht

def nodeDiff (t k u η g v z : ℝ) := atNode t k u η g v z - basic t z v
def line (b z k u η g v t : ℝ) :=
  blend (portion b z) (adjusted t b k u η g v) (adjusted t (b+0.025) k u η g v)

theorem rectangle_bound {k' u' η' : ℝ}
    (v η : ℝ) (hr : rectangle a b) (ht : t ∈ shortInterval a) (hz : z ∈ shortInterval b)
    (hk : 0 ≤ k) (hu : 0 ≤ u) (hg : 0 ≤ g) (ha : ∀ y ∈ shortInterval b, allowed k u y)
    (hk' : 0 ≤ k') (hu' : 0 ≤ u') (ha' : ∀ y ∈ shortInterval b, allowed k' u' y) :
    blend (portion a t) (line b z k u η g v a) (line b z k' u' η' g v (a+0.025))
      ≤ basic t z v + blend (portion a t) (nodeDiff a k u η g v z)
        (nodeDiff (a+0.025) k' u' η' g v z) := by
  have hc := t_chord v hr ht hz
  have he := blend_le (part_unit ht) (z_chord v η hk hu hg ha (hr.2 _ (Or.inl rfl)) hz)
    (z_chord v η' hk' hu' hg ha' (hr.2 _ (Or.inr rfl)) hz)
  unfold nodeDiff line
  simp only [timeDebit,portion,blend] at hc he ⊢
  linarith only [hc,he]

end Wits.Gaussian.Local.Low.Incoming
end
end
