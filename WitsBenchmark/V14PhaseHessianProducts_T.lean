/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathKMeasure_M
public import WitsBenchmark.PracRuleNode
public import WitsBenchmark.PracFarGrid_M

public import WitsBenchmark.CP85TallyTrialBins_M

/- Source module: V14PhaseHessianParts -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Hessian

def below (a : Parts) : ℝ := (a.lp:ℝ)-a.ln
def above (a : Parts) : ℝ := (a.hp:ℝ)-a.hn
def bounds (a : Parts) (x : ℝ) := below a ≤ x ∧ x ≤ above a

structure captures (a : Parts) (x : ℝ) : Prop where
  lowP : (a.lp:ℝ) ≤ max x 0
  highP : max x 0 ≤ a.hp
  lowN : (a.hn:ℝ) ≤ max (-x) 0
  highN : max (-x) 0 ≤ a.ln

variable {a b : Parts} {x y : ℝ}

theorem captures.bounds (h : captures a x) : bounds a x := by
  have he : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
    rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
  exact ⟨(sub_le_sub h.lowP h.highN).trans_eq he,he.symm.trans_le (sub_le_sub h.highP h.lowN)⟩

theorem cast_sub (m n : Nat) : ((m-n:Nat):ℝ) = max ((m:ℝ)-n) 0 := by
  rcases le_total m n with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
  rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]

theorem normalize_bounds (h : bounds a x) : captures (normalized a) x := by
  have h₁ : (a.lp:ℝ)-a.ln ≤ x := h.1
  have h₂ : x ≤ (a.hp:ℝ)-a.hn := h.2
  constructor
  · exact (cast_sub _ _).trans_le (max_le_max h₁ le_rfl)
  · exact (max_le_max h₂ le_rfl).trans_eq (cast_sub _ _).symm
  · exact (cast_sub _ _).trans_le (max_le_max (by linarith only [h₂]) le_rfl)
  · exact (max_le_max (by linarith only [h₁]) le_rfl).trans_eq (cast_sub _ _).symm

private theorem rawPlus (m n : Nat) : Nat.add m n = m+n := rfl
private theorem rawTimes (m n : Nat) : Nat.mul m n = m*n := rfl

theorem bounds_add (ha : bounds a x) (hb : bounds b y) : bounds (addRaw a b) (x+y) := by
  unfold bounds below above at *
  simp only [addRaw,rawPlus,Nat.cast_add]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem multiply_raw (ha : captures a x) (hb : captures b y) :
    bounds (partsProduct a b) (x*y) := by
  have he (z : ℝ) : max z 0 - max (-z) 0 = z := by
    rcases le_total 0 z with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have hh : x*y = (max x 0-max (-x) 0)*(max y 0-max (-y) 0) := by rw [he,he]
  have pos (z : ℝ) : 0 ≤ max z 0 := le_max_right _ _
  unfold bounds below above
  simp only [partsProduct,rawPlus,rawTimes,Nat.cast_add,Nat.cast_mul]
  constructor
  · linarith only [hh,
      mul_le_mul ha.lowP hb.lowP (Nat.cast_nonneg _) (pos _),
      mul_le_mul ha.lowN hb.lowN (Nat.cast_nonneg _) (pos _),
      mul_le_mul ha.highP hb.highN (pos _) (Nat.cast_nonneg _),
      mul_le_mul ha.highN hb.highP (pos _) (Nat.cast_nonneg _)]
  linarith only [hh,
    mul_le_mul ha.highP hb.highP (pos _) (Nat.cast_nonneg _),
    mul_le_mul ha.highN hb.highN (pos _) (Nat.cast_nonneg _),
    mul_le_mul ha.lowP hb.lowN (Nat.cast_nonneg _) (pos _),
    mul_le_mul ha.lowN hb.lowP (Nat.cast_nonneg _) (pos _)]

end Hessian

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseHessianScaled -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath
namespace Hessian
open V11 V13.Flow Ellipse
open Reference.Rule (floor_divided)
variable {x a b r t u y z : ℝ}


variable {A B : Parts}

def negRaw (d : Parts) : Parts := ⟨d.hn,d.hp,d.ln,d.lp⟩

theorem bounds_neg (h : bounds A x) : bounds (negRaw A) (-x) := by
  unfold bounds below above at *
  constructor <;> simp only [negRaw] <;> linarith only [h.1,h.2]

theorem bounds_sub (hx : bounds A x) (hy : bounds B y) :
    bounds (addRaw A (negRaw B)) (x-y) := by
  rw [sub_eq_add_neg]
  exact bounds_add hx (bounds_neg hy)

theorem captures_neg (h : captures A x) : captures (negRaw A) (-x) := by
  constructor
  · exact h.lowN
  · exact h.highN
  · rw [neg_neg]; exact h.lowP
  rw [neg_neg]; exact h.highP

variable {p q : ℕ}

theorem captures_scale (h : captures A x) (hp : (p:ℝ) ≤ y) (hq : y ≤ (q:ℝ)) :
    captures (scalePositive A p q) (x*y) := by
  have hy := (Nat.cast_nonneg p).trans hp
  have hh (z : ℝ) : max (z*y) 0 = max z 0 * y := by
    rw [max_mul_of_nonneg _ _ hy,zero_mul]
  have raw (m n : Nat) : Nat.mul m n = m*n := rfl
  constructor <;> simp only [scalePositive,raw,Nat.cast_mul,←neg_mul,hh]
  · exact mul_le_mul h.lowP hp (Nat.cast_nonneg _) (le_max_right _ _)
  · exact mul_le_mul h.highP hq hy (Nat.cast_nonneg _)
  · exact mul_le_mul h.lowN hp (Nat.cast_nonneg _) (le_max_right _ _)
  exact mul_le_mul h.highN hq hy (Nat.cast_nonneg _)

theorem bound_product (hx : bounds A x) (hy : bounds B y) :
    bounds (partsProduct (normalized A) (normalized B)) (x*y) :=
  multiply_raw (normalize_bounds hx) (normalize_bounds hy)

def singleton (n : ℕ) : Parts := ⟨n,0,n,0⟩

theorem singleton_bound (n : ℕ) : bounds (singleton n) n := by
  simp [bounds,singleton,below,above]

theorem capture_between {l h : ℕ} (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) :
    captures ⟨l,0,h,0⟩ x := by
  have hx := (Nat.cast_nonneg l).trans hl
  constructor <;> simp only [Nat.cast_zero,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
    <;> first | exact hl | exact hh | exact le_rfl

end Hessian
end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseHessianEngine -/
@[expose] public section

namespace Wits.Gaussian.V14.Phase.Hessian.Engine

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 20000

def width : Nat := 1536
def radix : Nat := 2^1536
def copies : Nat := (2^(1536*11)-1)/(radix-1)
def offset : Nat := 2^1535
def guard : Nat := 2^1000
def down : Nat := 964
def outMask : Nat := copies * (2^(1536-964)-1)
def band : Nat := 1536*11

def sat (u v : Nat) : Nat :=
  let w := Nat.sub (Nat.add (Nat.mul copies offset) u) v
  let m := Nat.land (Nat.shiftRight w 1535) copies
  Nat.land w (Nat.mul m (Nat.sub offset 1))

def signed (a : Parts) : Parts :=
  ⟨sat a.lp a.ln,sat a.ln a.lp,sat a.hp a.hn,sat a.hn a.hp⟩

def narrow (v : Nat) : Nat := Nat.land (Nat.shiftRight v down) outMask

def quotient (t : Parts) (p q : Nat) : Parts :=
  let h := scalePositive (signed t) p q
  ⟨narrow h.lp,Nat.add (narrow h.ln) copies,Nat.add (narrow h.hp) copies,narrow h.hn⟩

def flip (d : Parts) : Parts := ⟨d.hn,d.hp,d.ln,d.lp⟩

def diff (d h : Parts) := normalized (addRaw d (flip h))

def scale (d : Parts) (p : Nat) := scalePositive d p p

def mono (x : Nat) : Parts := ⟨x,0,x,0⟩

def signedMono (x y : Nat) : Parts :=
  let p := Nat.sub x y
  let q := Nat.sub y x
  ⟨p,q,p,q⟩

def pad (v : Nat) : Parts := ⟨0,v,v,0⟩

def inflate (d : Parts) (v : Nat) := normalized (addRaw d (pad v))

def upper (d : Parts) := Nat.max d.ln d.hp

def left (d : Parts) (s : Nat) : Parts :=
  ⟨Nat.shiftLeft d.lp s,Nat.shiftLeft d.ln s,Nat.shiftLeft d.hp s,Nat.shiftLeft d.hn s⟩

def concatenate (hi lo : Parts) (s : Nat) := addRaw (left hi s) lo

def T : Nat := 125*2^60
def pitch : Nat := 125*4096
def P : Nat := 40320*pitch^8
def phiScale : Nat := 2^384
def mScale : Nat := 2^104
def liftDen : Nat := 2^105

structure Powers where
  last : Nat
  moments : Nat
  even : Nat
  odd : Nat

def buildPower (s : Nat) : Nat → Powers
  | 0 => ⟨P,P,P,0⟩
  | n+1 =>
    let a := buildPower s n
    let b := Nat.div (Nat.mul a.last s) (Nat.mul (n+1) pitch)
    let c := Nat.add (Nat.shiftLeft a.moments 384) b
    let x := Nat.shiftLeft a.even band
    let y := Nat.shiftLeft a.odd band
    if n%2=0 then ⟨b,c,x,Nat.add y b⟩ else ⟨b,c,Nat.add x b,y⟩

def absN (x y : Nat) := Nat.add (Nat.sub x y) (Nat.sub y x)

def highError (s last hi : Nat) :=
  let a := Nat.mul (Nat.mul 5 s) last
  let d := Nat.mul 18 pitch
  Nat.mul hi (Nat.div (Nat.add a (Nat.sub d 1)) d)

def rowTerms (d₀ d₁ H : Parts) : Parts :=
  let u := partsProduct d₀ H
  let v := partsProduct d₁ H
  let w := flip (scale H (T*T))
  concatenate (concatenate u v band) w band

def allTerms (neg : Bool) (a : Powers) (p q : Nat) (terms : Parts) : Parts :=
  let x := scalePositive terms p q
  if neg then addRaw (scale x a.even) (scale (flip x) a.odd)
  else scale x (Nat.add a.even a.odd)

theorem packet_guard_sanity :
    sat (copies*15 + 17) (copies*18) = 14 ∧
      narrow (Nat.shiftLeft (copies*37) down) = copies*37 := by
  decide +kernel

end Wits.Gaussian.V14.Phase.Hessian.Engine
end

/- Source module: V14PhaseHessianProducts_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath
namespace Hessian
open V11 V13.Flow Ellipse
open Reference.Rule (floor_divided)
variable {x a b r t u y z : ℝ}


open Engine
variable {a b : Parts}

theorem positive_product (x y : ℝ) :
    max (x*y) 0 = max x 0*max y 0 + max (-x) 0*max (-y) 0 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · simp [max_eq_left hx,max_eq_left hy,max_eq_left (mul_nonneg hx hy),
      max_eq_right (neg_nonpos.mpr hx),max_eq_right (neg_nonpos.mpr hy)]
  · simp [max_eq_left hx,max_eq_right hy,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hx hy),
      max_eq_right (neg_nonpos.mpr hx)]
  · simp [max_eq_right hx,max_eq_left hy,max_eq_right (mul_nonpos_of_nonpos_of_nonneg hx hy),
      max_eq_right (neg_nonpos.mpr hy)]
  simp [max_eq_right hx,max_eq_right hy,max_eq_left (mul_nonneg_of_nonpos_of_nonpos hx hy),
    max_eq_left (neg_nonneg.mpr hx),max_eq_left (neg_nonneg.mpr hy)]

theorem negative_product (x y : ℝ) :
    max (-(x*y)) 0 = max x 0*max (-y) 0 + max (-x) 0*max y 0 := by
  rw [← mul_neg,positive_product,neg_neg]

theorem multiply (ha : captures a x) (hb : captures b y) :
    captures (partsProduct a b) (x*y) := by
  have raw (m n : Nat) : Nat.mul m n = m*n := rfl
  have plus (m n : Nat) : Nat.add m n = m+n := rfl
  have pos (z : ℝ) : 0 ≤ max z 0 := le_max_right _ _
  constructor <;> simp only [partsProduct,raw,plus,Nat.cast_add,Nat.cast_mul,
    positive_product,negative_product]
  · exact add_le_add (mul_le_mul ha.lowP hb.lowP (Nat.cast_nonneg _) (pos _))
      (mul_le_mul ha.lowN hb.lowN (Nat.cast_nonneg _) (pos _))
  · exact add_le_add (mul_le_mul ha.highP hb.highP (pos _) (Nat.cast_nonneg _))
      (mul_le_mul ha.highN hb.highN (pos _) (Nat.cast_nonneg _))
  · exact add_le_add (mul_le_mul ha.lowP hb.lowN (Nat.cast_nonneg _) (pos _))
      (mul_le_mul ha.lowN hb.lowP (Nat.cast_nonneg _) (pos _))
  exact add_le_add (mul_le_mul ha.highP hb.highN (pos _) (Nat.cast_nonneg _))
    (mul_le_mul ha.highN hb.highP (pos _) (Nat.cast_nonneg _))

theorem capture_diff (ha : bounds a x) (hb : bounds b y) :
    captures (Engine.diff a b) (x-y) :=
  normalize_bounds (bounds_sub ha hb)


theorem upper_bound (ha : captures a x) : |x| ≤ Engine.upper a := by
  rw [Engine.upper,show Nat.max a.ln a.hp = max a.ln a.hp by rfl,Nat.cast_max]
  exact abs_le.mpr
    ⟨neg_le.mp (((le_max_left _ _).trans ha.highN).trans (le_max_left _ _)),
      ((le_max_left _ _).trans ha.highP).trans (le_max_right _ _)⟩

end Hessian
end Wits.Gaussian.V14.Phase
end
end
