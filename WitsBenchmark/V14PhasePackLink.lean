/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Central
import WitsBenchmark.V14Names
public import WitsBenchmark.V13EndPathAASample_T

public import WitsBenchmark.CP52Digits


public import Wits.Central
public import WitsBenchmark.V13EndPathABScale
public import WitsBenchmark.V13EndPathZProfileBounds
public import WitsBenchmark.V13EndPathACTrunc_M
public import WitsBenchmark.V13EndPathADDerivative
public import WitsBenchmark.V13EndPathWBody
public import WitsBenchmark.V13EndPathABBand


/- Source module: V14PhaseMass -/
@[expose] public section

set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def rawExp (x d : ℤ) : ℤ :=
  phaseSquare (phaseStage (-(x^2)*d430/(50*d^2*1024)) 82) 10
def rawSource (x d : ℤ) : ℤ := (c430:ℤ)*rawExp x d/(5*(d430:ℤ))
def lengthZ (i : Fin 13) := cutZ i.succ - cutZ i.castSucc
def rightEdge (k : Fin 14) := rawSource (cutZ k) arcScale
def pointDen : ℤ := 2*arcScale*meshScale
def pointNum (i : Fin 13) (j : Fin 48) :=
  lengthZ i * rootW j + (cutZ i.succ+cutZ i.castSucc)*meshScale
def weightZ (i : Fin 13) (j : Fin 48) :=
  rawSource (pointNum i j) pointDen * lengthZ i * weightW j / pointDen

theorem raw_source (x d : ℤ) (hd : 0 < d) : source430 (x/(d:ℝ)) = rawSource x d := by
  have hh : sf430 (-((x/(d:ℝ))^2/50)/1024) =
      -(x^2)*(d430:ℤ)/(50*d^2*1024) := by
    rw [sf430,← Reference.Rule.floor_divided (show 0 < 50*d^2*1024 by positivity)]
    congr 1
    push_cast
    have hp : 0 < (d:ℝ) := by exact_mod_cast hd
    (simp only [div_pow,mul_pow]; field_simp)
  rw [source430,normalizer430_eq,rawSource,expa430,hh,rawExp]

theorem edge_eq (k : Fin 14) : source430 (phaseCut pinned k) = rightEdge k := by
  rw [switch_zero,cutRef,rightEdge,← raw_source _ _ (by decide +kernel),Int.cast_natCast]

theorem den_pos : 0 < pointDen := by decide +kernel

theorem site_eq (i : Fin 13) (j : Fin 48) :
    nodePoint pinned i j = (pointNum i j:ℝ)/pointDen := by
  have ha : 0 < (arcScale:ℝ) := by norm_num [arcScale]
  have hm : 0 < (meshScale:ℝ) := by norm_num [meshScale]
  simp only [nodePoint,pointW,spanW,ruleNode,switch_zero,cutRef,pointNum,pointDen,lengthZ]
  push_cast
  field_simp

theorem weight_eq (i : Fin 13) (j : Fin 48) :
    weight430 pinned i j = weightZ i j := by
  rw [weight430,weightZ,site_eq,raw_source _ _ den_pos,
    ← Reference.Rule.floor_divided den_pos]
  congr 1
  have ha : 0 < (arcScale:ℝ) := by norm_num [arcScale]
  have hm : 0 < (meshScale:ℝ) := by norm_num [meshScale]
  simp only [phaseLength,ruleCoeff,switch_zero,cutRef,lengthZ]
  rw [show (pointDen:ℝ) = 2*(arcScale:ℝ)*meshScale by simp [pointDen]]
  push_cast
  field_simp
  skip

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhasePackValue -/
@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200

def restored7 (h : ℤ → ℕ) (k : ℤ) := (h k:ℤ) - 64 * unit430

def coeff7 (q : Bool) (h : ℤ → ℕ) (u k : ℤ) :=
  let e := u - restored7 h k
  if q then e*(2*135*(unit430:ℤ)^2+e*(k*unit430-u*135)) else e*e

def evalCharge7 (p : RayRow) (s : ℤ) :=
  (if p.q then (p.u-p.x)/25 else (p.u-p.x)^2/(25*(unit430:ℤ))) +
  s/(if p.q then 2*135^2*(unit430:ℤ)^3 else 135*(unit430:ℤ)^2)

def rowSum7 (q : Bool) (h : ℤ → ℕ) (u m : ℤ) (a : Directions → ℕ) :=
  ∑ d, if label7 m d ∈ window7 then (a d:ℤ)*coeff7 q h u (label7 m d) else 0

private theorem keep_fee {x y z w : ℤ} (h : x = y) : z+x/w = z+y/w :=
  congrArg (fun t => z+t/w) h

private theorem value_formula {α : Type} (p : RayRow) (h : ℤ → ℕ)
    (s : Finset α) (a : α → ℕ) (l : α → ℤ) :
    (if p.q then (p.u-p.x)/25 +
      (2*135*(unit430:ℤ)^2*(∑ d ∈ s, (a d:ℤ)*modifier7 false (l d)*(p.u+64*unit430 - h (l d))) +
        (unit430:ℤ)*(∑ d ∈ s, (a d:ℤ)*modifier7 true (l d)*(p.u+64*unit430 - h (l d))^2) -
        (8100*(unit430:ℤ)+p.u*135)*(∑ d ∈ s, (a d:ℤ)*modifier7 false (l d)*(p.u+64*unit430 - h (l d))^2))
        /(2*135^2*(unit430:ℤ)^3)
    else (p.u-p.x)^2/(25*(unit430:ℤ)) +
      (∑ d ∈ s, (a d:ℤ)*modifier7 false (l d)*(p.u+64*unit430 - h (l d))^2)/(135*(unit430:ℤ)^2)) =
    evalCharge7 p (∑ d ∈ s, if l d ∈ window7 then (a d:ℤ)*coeff7 p.q h p.u (l d) else 0) := by
  rw [evalCharge7]
  cases p.q <;> simp only [if_true,if_false,Bool.false_eq_true]
  · apply keep_fee
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : l i ∈ window7
    · simp only [modifier7,if_pos hi,Bool.false_eq_true,if_false,coeff7,restored7,Nat.cast_one]
      ring
    · simp [modifier7,hi]
  · apply keep_fee
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : l i ∈ window7
    · have hn : 0 ≤ l i + 8100 := by
        have hk := (Finset.mem_Icc.mp hi).1
        omega
      simp only [modifier7,if_pos hi,Bool.false_eq_true,if_false,if_true,coeff7,restored7,
        Nat.cast_one,Int.toNat_of_nonneg hn]
      ring
    · simp [modifier7,hi]

theorem charge_formula (p : RayRow) {a : Directions → ℕ} {h : ℤ → ℕ}
    (ha : ∀ d, a d ≤ full7) (hh : ∀ k, h k ≤ hlimit)
    (h₀ : -7000 ≤ leftIndex p) (h₁ : leftIndex p ≤ 7000) :
    charge7 p (packet7 a) (wordH7 false h) (wordH7 true h) =
      evalCharge7 p (rowSum7 p.q h p.u (leftIndex p) a) := by
  have hm : leftIndex p ≤ 11204 := by omega
  have hf : 18204-anchor7 p = focus7 (leftIndex p) := by rw [anchor7,focus7];omega
  have hb := wordH7_result ha hh hm false p.u
  have ht := wordH7_result ha hh hm true p.u
  have hmul (x y : ℕ) : Nat.mul x y = x * y := rfl
  simp only [charge7,hf,hmul,hb.1,hb.2,ht.2,rowSum7]
  exact value_formula p h Finset.univ a (label7 (leftIndex p))

end Wits.Gaussian.V14.Phase
end

/- Source module: V14PhaseOffset -/
@[expose] public section

set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def rem7 (u : ℤ) := u*135-left135 u*(d430:ℤ)
def gap7 (u : ℤ) (r : Bool) := if r then (d430:ℤ)-rem7 u else rem7 u
def offset7 (u : ℤ) (r : Bool) := (gap7 u r:ℝ)/((d430:ℝ)*135)
def e7 (a : ℤ) := phaseSquare (phaseStage a 82) 10
def attenuation := e7 (-(d430:ℤ)/(135^2*1024))
def start7 (z : ℤ) := (c430:ℤ)*e7 (-(z^2)/(2*1024*135^2*(d430:ℤ)))/(d430:ℤ)
def ratio7 (z : ℤ) := e7 (-(2*z+(d430:ℤ))/(2*1024*135^2))

theorem offset_eq (u k : ℤ) :
    offset135 u k = offset7 u (decide (left135 u < k)) := by
  have hp := d430_pos
  simp only [offset135,offset7,gap7,rem7,val430,grid135]
  by_cases h : k ≤ left135 u
  · simp only [h,if_pos,not_lt.mpr h,decide_false,Bool.false_eq_true,if_false]
    push_cast
    field_simp
  · simp only [h,if_false,lt_of_not_ge h,decide_true,if_pos]
    push_cast
    field_simp
    ring

theorem offset_range (u : ℤ) (r : Bool) : offset7 u r ∈ Icc (0:ℝ) (1/135) := by
  cases r
  · simpa [offset_eq] using (phase_indices u (left135 u)).1
  · simpa [offset_eq] using (phase_indices u (left135 u + 1)).1

theorem attenuation_eq : expa430 (-(1/135^2)) = attenuation := by
  have he : sf430 (-(1/135^2)/1024) = -(d430:ℤ)/(135^2*1024) := by
    rw [sf430,← Reference.Rule.floor_divided (by decide : (0:ℤ) < 135^2*1024)]
    congr 1
    push_cast
    ring
  rw [expa430,he,attenuation,e7]

theorem start7_eq (u : ℤ) (r : Bool) : start430 (offset7 u r) = start7 (gap7 u r) := by
  have hd : (0:ℤ) < 2*1024*135^2*(d430:ℤ) := by decide +kernel
  have he : sf430 (-((offset7 u r)^2/2)/1024) =
      -((gap7 u r)^2)/(2*1024*135^2*(d430:ℤ)) := by
    rw [sf430,← Reference.Rule.floor_divided hd]
    congr 1
    have hp := d430_pos
    rw [offset7]
    push_cast
    field_simp
    ring
  rw [start430,normalizer430_eq,prod430,expa430,he,start7,e7]

theorem ratio7_eq (u : ℤ) (r : Bool) : ratio430 (offset7 u r) 0 = ratio7 (gap7 u r) := by
  have he : sf430 (ratioArg (offset7 u r)/1024) =
      -(2*gap7 u r+(d430:ℤ))/(2*1024*135^2) := by
    rw [sf430,← Reference.Rule.floor_divided (by decide : (0:ℤ) < 2*1024*135^2)]
    congr 1
    have hp := d430_pos
    rw [ratioArg,offset7]
    push_cast
    field_simp
    ring
  rw [ratio430,expa430,he,ratio7,e7]

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseRays -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def step7 (a : ℤ × ℤ) := (prod430 a.1 a.2, prod430 a.2 attenuation)

def walk7 (u : ℤ) (r : Bool) : ℕ → ℤ × ℤ
  | 0 => (start7 (gap7 u r),ratio7 (gap7 u r))
  | n+1 => step7 (walk7 u r n)

def mesh7 (u k : ℤ) : ℤ :=
  if distance135 u k < 3105 then
    (walk7 u (decide (left135 u < k)) (distance135 u k)).1
  else 0

theorem walk7_eq (u : ℤ) (r : Bool) (n : ℕ) :
    walk7 u r n = (ray430 (offset7 u r) n,ratio430 (offset7 u r) n) := by
  induction n with
  | zero => rw [walk7,ray430,start7_eq,ratio7_eq]
  | succ n ih => rw [walk7,ih,step7,ray430,ratio430,attenuation_eq]

theorem mesh7_eq (u k : ℤ) : mesh430 u k = mesh7 u k := by
  rw [mesh430,offset_eq,mesh7,walk7_eq]

def index7At (u : ℤ) (r : Bool) (j : ℕ) : ℤ :=
  if r then left135 u + 1 + j else left135 u - j

theorem distance_at (u : ℤ) (r : Bool) (j : ℕ) :
    distance135 u (index7At u r j) = j ∧
    decide (left135 u < index7At u r j) = r := by
  cases r <;> simp only [index7At, Bool.false_eq_true, if_false, if_true, distance135]
  all_goals
    split <;> simp <;> omega

theorem index_at (u k : ℤ) :
    index7At u (decide (left135 u < k)) (distance135 u k) = k := by
  rw [index7At,distance135]
  split <;> split <;> simp_all <;> omega

theorem mesh_at (u : ℤ) (r : Bool) {j : ℕ} (hj : j < 3105) :
    mesh430 u (index7At u r j) = (walk7 u r j).1 := by
  rw [mesh7_eq,mesh7,(distance_at u r j).1,(distance_at u r j).2,if_pos hj]

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseSum -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def scan7 (F : ℕ → ℤ) : ℕ → ℕ → ℤ × ℤ → ℤ
  | 0,_,_ => 0
  | n+1,j,s => s.1*F j + scan7 F n (j+1) (step7 s)

theorem scan7_eq (F : ℕ → ℤ) (u : ℤ) (r : Bool) (n j : ℕ) :
    scan7 F n j (walk7 u r j) =
      ∑ k ∈ Finset.range n, (walk7 u r (j+k)).1 * F (j+k) := by
  induction n generalizing j with
  | zero => simp [scan7]
  | succ n ih =>
    rw [scan7,← walk7,ih,Finset.sum_range_succ',add_comm]
    simp only [Nat.add_zero,show ∀ k, j+1+k=j+(k+1) from fun k => by omega]

def side7 (F : ℤ → ℤ) (s : Finset ℤ) (u : ℤ) (r : Bool) :=
  scan7 (fun j => if index7At u r j ∈ s then F (index7At u r j) else 0)
    3105 0 (walk7 u r 0)

def double7 (F : ℤ → ℤ) (s : Finset ℤ) (u : ℤ) := side7 F s u true + side7 F s u false

def locate (u : ℤ) (i : Bool × Fin 3105) := index7At u i.1 i.2.val

theorem locate_inj (u : ℤ) : Function.Injective (locate u) := by
  intro a b he
  have ha := distance_at u a.1 a.2.val
  have hb := distance_at u b.1 b.2.val
  unfold locate at he
  rw [he] at ha
  exact Prod.ext (ha.2.symm.trans hb.2) (Fin.ext (ha.1.symm.trans hb.1))

theorem side7_eq (F : ℤ → ℤ) (s : Finset ℤ) (u : ℤ) (r : Bool) :
    side7 F s u r = ∑ j : Fin 3105,
      if index7At u r j.val ∈ s then (walk7 u r j.val).1 * F (index7At u r j.val) else 0 := by
  rw [side7,scan7_eq]
  simp only [Nat.zero_add,mul_ite,mul_zero]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

theorem double7_eq (F : ℤ → ℤ) (s : Finset ℤ) (u : ℤ) :
    double7 F s u = ∑ k ∈ s, mesh430 u k * F k := by
  have hb : double7 F s u =
      ∑ i ∈ Finset.univ.filter (fun i : Bool × Fin 3105 => locate u i ∈ s),
        (walk7 u i.1 i.2.val).1 * F (locate u i) := by
    rw [Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,double7,side7_eq,side7_eq]
    rfl
  rw [hb,← Finset.sum_filter_of_ne (s:=s) (p:=fun k => distance135 u k < 3105)
    (f:=fun k => mesh430 u k * F k) (by
      intro k _ hn
      by_contra hh
      exact hn (by change mesh430 u k * F k = 0; rw [mesh7_eq,mesh7,if_neg hh,zero_mul]))]
  refine Finset.sum_bij (fun a _ => locate u a) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,by
      change distance135 u (index7At u i.1 i.2.val) < 3105
      rw [(distance_at _ _ _).1];exact i.2.isLt⟩
  · exact fun _ _ _ _ h => locate_inj u h
  · intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
    let i : Bool × Fin 3105 := (decide (left135 u < k),⟨distance135 u k,h₂⟩)
    have hi : locate u i = k := index_at u k
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ h₁⟩,hi⟩
  · intro i _
    exact congrArg (· * F (locate u i)) (mesh_at u i.1 i.2.isLt).symm

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhasePoly -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def ct (x d : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x
  | k+2 => 2*x*ct x d (k+1) - d^2*ct x d k

def cd (x d : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => d
  | k+2 => 2*d*ct x d (k+1) + 2*x*cd x d (k+1) - d^2*cd x d k

theorem ct_eq (x d : ℤ) (h : 0 < d) (n : ℕ) :
    (ct x d n:ℝ) = cheb n (x/(d:ℝ))*(d:ℝ)^n := by
  have hp : (d:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast h)
  induction n using Nat.twoStepInduction with
  | zero => simp [ct,cheb]
  | one => simp [ct,cheb,hp]
  | more n h₀ h₁ =>
    rw [ct,cheb]
    push_cast
    rw [h₁,h₀]
    field_simp
    ring

theorem cd_eq (x d : ℤ) (h : 0 < d) (n : ℕ) :
    (cd x d n:ℂ) = Ddisk n (↑(x/(d:ℝ))) * ((d:ℝ):ℂ)^n := by
  have hp : ((d:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by exact_mod_cast h))
  induction n using Nat.twoStepInduction with
  | zero => simp [cd,Ddisk]
  | one => simp [cd,Ddisk]
  | more n h₀ h₁ =>
    have hh := congrArg Complex.ofReal (ct_eq x d h (n+1))
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_intCast,← Treal] at hh
    rw [cd,Ddisk]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_pow]
    rw [hh,h₁,h₀]
    rw [Complex.ofReal_div,Complex.ofReal_intCast]
    simp only [Complex.ofReal_intCast] at hp ⊢
    field_simp
    ring

def τ7 (n : Fin 7) := sweep (sample7 n)
def ax7 (n : Fin 7) : ℤ := 7*((n.val:ℤ)-3)
def den7 : ℤ := 2400000
def scale7 : ℤ := den7^4*arcScale
theorem den7_pos : 0 < den7 := by decide +kernel
theorem scale7_pos : 0 < scale7 := by decide +kernel

theorem index7 (n : Fin 7) : phaseVar (τ7 n) = (ax7 n:ℝ)/den7 := by
  simp only [phaseVar,τ7,sweep,sample7,den7,ax7]
  push_cast
  ring

theorem within7 (n : Fin 7) : |τ7 n-pinned| ≤ 0.004 := by
  refine (sweep_range (r := sample7 n) ?_).trans (by norm_num)
  fin_cases n <;> norm_num [sample7,abs_le]

theorem high_zero : ∀ i : Fin 157, ∀ k : Fin 21, 5 ≤ k.val →
    atIndex (arcColumns i) k.val = 0 := by decide +kernel

theorem take5 {α : Type} [CommRing α] (i : Fin 157) (g : ℕ → α) :
    ∑ k ∈ Finset.range 21, (atIndex (arcColumns i) k:α) * g k =
    ∑ k ∈ Finset.range 5, (atIndex (arcColumns i) k:α) * g k := by
  symm
  refine Finset.sum_subset (Finset.range_mono (by decide : 5 ≤ 21)) ?_
  intro k hk hn
  have hz := high_zero i ⟨k,Finset.mem_range.mp hk⟩
    (le_of_not_gt (mt Finset.mem_range.mpr hn))
  simp only [hz,Int.cast_zero,zero_mul]

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseArc -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def blend (i : Fin 157) (v : ℕ → ℤ) : ℤ :=
  ((List.range 5).map fun k => atIndex (arcColumns i) k * v k * den7^(4-k)).sum
def value7 (n : Fin 7) (i : Fin 157) := blend i (ct (ax7 n) den7)
def speed7 (n : Fin 7) (i : Fin 157) := blend i (cd (ax7 n) den7) * 250

theorem range_sum (f : ℕ → ℤ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,ih,Finset.sum_range_succ]

theorem blend_eq (i : Fin 157) (v : ℕ → ℤ) :
    blend i v = ∑ k ∈ Finset.range 5, atIndex (arcColumns i) k * v k * den7^(4-k) :=
  range_sum _ _

theorem value_cast (n : Fin 7) (i : Fin 157) :
    arcSeries (arcColumns i) (phaseVar (τ7 n)) = (value7 n i:ℝ)/scale7 := by
  rw [arcSeries,take5 i,value7,blend_eq,index7,scale7]
  push_cast
  have hs : 0 < (den7:ℝ) := by exact_mod_cast den7_pos
  rw [div_mul_eq_div_div,eq_div_iff (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    div_mul_cancel₀ _ (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    eq_div_iff (by positivity),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [ct_eq _ _ den7_pos]
  rw [show (den7:ℝ)^4 = (den7:ℝ)^k*den7^(4-k) by
    rw [← pow_add,show k+(4-k) = 4 by omega]]
  ring

theorem speed_cast (n : Fin 7) (i : Fin 157) :
    phaseOp (atIndex (arcColumns i)) (phaseD (τ7 n)) =
        ((speed7 n i:ℝ)/scale7:ℝ) := by
  have he : sArg (τ7 n) = (((ax7 n:ℝ)/den7:ℝ):ℂ) := by
    rw [← index7,sArg,phaseVar]
    push_cast
    rfl
  rw [phaseOp,take5 i,speed7,blend_eq,scale7]
  push_cast
  have hd : (den7:ℂ) ≠ 0 := by norm_num [den7]
  have ha : (arcScale:ℂ) ≠ 0 := by norm_num [arcScale]
  rw [div_mul_eq_div_div,div_left_inj' ha,eq_div_iff (pow_ne_zero _ hd),Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hc := cd_eq (ax7 n) den7 den7_pos k
  rw [Complex.ofReal_intCast den7] at hc
  rw [phaseD,he,hc]
  rw [show (den7:ℂ)^4 = (den7:ℂ)^k*den7^(4-k) by
    rw [← pow_add,show k+(4-k) = 4 by omega]]
  ring

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseCell -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def sum11 (i : Fin 13) (w : Fin 157 → ℤ) (v : ℕ → ℤ) (d : ℤ) :=
  (List.ofFn fun k : Fin 11 => w (modeIndex i k) * v k.val * d^(10-k.val)).sum
def cellD (d : ℤ) := d^10*scale7
def signal7 (n : Fin 7) (i : Fin 13) (x d : ℤ) :=
  sum11 i (value7 n) (ct x d) d
def moving7 (n : Fin 7) (i : Fin 13) (x d : ℤ) :=
  sum11 i (speed7 n) (ct x d) d
def slope7 (n : Fin 7) (i : Fin 13) (x d : ℤ) :=
  sum11 i (value7 n) (cd x d) d

theorem double_cast (i : Fin 13) {w : Fin 157 → ℤ} {v : ℕ → ℤ}
    {g h : ℕ → ℂ} {d : ℤ} (hd : 0 < d)
    (hw : ∀ b, phaseOp (atIndex (arcColumns b)) g = (w b:ℂ)/scale7)
    (hv : ∀ k, (v k:ℂ) = h k * (d:ℂ)^k) :
    doubleOp i g h = (sum11 i w v d:ℂ)/cellD d := by
  have hs : (scale7:ℂ) ≠ 0 := by exact_mod_cast scale7_pos.ne'
  have ha : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [doubleOp,sum11,List.sum_ofFn,cellD]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,indexU,coeffRow,hw,hv]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ ha) hs),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (d:ℂ)^10 = (d:ℂ)^k.val*d^(10-k.val) by
    rw [← pow_add,show k.val+(10-k.val) = 10 by omega]]
  field_simp

theorem phase_value7 (n : Fin 7) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseT (τ7 n)) = (value7 n b:ℂ)/scale7 := by
  rw [original_extension,value_cast]
  push_cast
  rfl

theorem phase_speed7 (n : Fin 7) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseD (τ7 n)) = (speed7 n b:ℂ)/scale7 := by
  rw [speed_cast]
  push_cast
  rfl

theorem real_ct (x d : ℤ) (hd : 0 < d) (k : ℕ) :
    (ct x d k:ℂ) = rowT (↑(x/(d:ℝ))) k * (d:ℂ)^k := by
  rw [rowT,Treal,← Complex.ofReal_intCast,ct_eq _ _ hd]
  push_cast
  rfl

theorem real_cd (x d : ℤ) (hd : 0 < d) (k : ℕ) :
    (cd x d k:ℂ) = rowD (↑(x/(d:ℝ))) k * (d:ℂ)^k := by
  rw [cd_eq _ _ hd,Complex.ofReal_intCast d,rowD]

theorem series_cast (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    cellSeries (τ7 n) i (x/(d:ℝ)) = (signal7 n i x d:ℝ)/cellD d := by
  apply Complex.ofReal_injective
  rw [← profile_extension]
  rw [signalDisk,double_cast i hd (phase_value7 n) (real_ct x d hd),
      Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_intCast]
  rfl

theorem moving_cast (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argD (τ7 n) i (x/(d:ℝ)) = (moving7 n i x d:ℝ)/cellD d := by
  rw [argD,velocityDisk,double_cast i hd (phase_speed7 n) (real_ct x d hd)]
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast (cellD d),
    ← Complex.ofReal_div,Complex.ofReal_re]
  rfl

theorem slope_cast (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argZ (τ7 n) i (x/(d:ℝ)) = (slope7 n i x d:ℝ)/cellD d := by
  rw [argZ,slopeDisk,double_cast i hd (phase_value7 n) (real_cd x d hd)]
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast (cellD d),
    ← Complex.ofReal_div,Complex.ofReal_re]
  rfl

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseGeometry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def end7 (n : Fin 7) (b : Fin 14) := value7 n (initial b)
def rate7 (n : Fin 7) (b : Fin 14) := speed7 n (initial b)
def span7 (n : Fin 7) (i : Fin 13) := end7 n i.succ - end7 n i.castSucc
def coord7 (i : Fin 13) (w : Fin 14 → ℤ) (x d : ℤ) :=
  (w i.succ - w i.castSucc)*x+(w i.succ+w i.castSucc)*d

def ellNum (n : Fin 7) (i : Fin 13) (x d : ℤ) :=
  moving7 n i x d * d * span7 n i - coord7 i (rate7 n) x d * slope7 n i x d
def ellDen (n : Fin 7) (i : Fin 13) (d : ℤ) :=
  cellD d * d * span7 n i

theorem end_eq (n : Fin 7) (b : Fin 14) :
    phaseCut (τ7 n) b = (end7 n b:ℝ)/scale7 := value_cast n _

theorem rate_eq (n : Fin 7) (b : Fin 14) :
    argB (τ7 n) b = (rate7 n b:ℝ)/scale7 := by
  rw [argB,indexCut,speed_cast,Complex.ofReal_re]
  rfl

theorem span_eq (n : Fin 7) (i : Fin 13) :
    phaseLength (τ7 n) i = (span7 n i:ℝ)/scale7 := by
  rw [phaseLength,end_eq,end_eq,← sub_div,span7,Int.cast_sub]

theorem span7_pos (n : Fin 7) (i : Fin 13) : 0 < span7 n i := by
  have hh := wide_len (within7 n) i
  rw [span_eq] at hh
  have hp : (0:ℝ) < scale7 := by exact_mod_cast scale7_pos
  have := (lt_div_iff₀ hp).mp hh
  rw [zero_mul] at this
  exact_mod_cast this

theorem point_eq (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    pointW (phaseCut (τ7 n)) i (x/(d:ℝ)) =
    (coord7 i (end7 n) x d:ℝ)/(2*scale7*d) := by
  have hs : (0:ℝ) < scale7 := by exact_mod_cast scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  simp only [pointW,spanW,end_eq,coord7]
  push_cast
  field_simp

theorem rate_point (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argV (τ7 n) i (x/(d:ℝ)) =
    (coord7 i (rate7 n) x d:ℝ)/(2*scale7*d) := by
  have hs : (0:ℝ) < scale7 := by exact_mod_cast scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  have hx := (argL_diff (τ7 n) i).unique
    ((argB_diff (τ7 n) i.succ).sub (argB_diff (τ7 n) i.castSucc))
  simp only [argV_affine,hx,rate_eq,coord7]
  push_cast
  field_simp

theorem ell_cast (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argE (τ7 n) i (x/(d:ℝ)) = (ellNum n i x d:ℝ)/ellDen n i d := by
  have hs : (0:ℝ) < scale7 := by exact_mod_cast scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  have hl : (0:ℝ) < span7 n i := by exact_mod_cast span7_pos n i
  have hc : (0:ℝ) < cellD d := by
    rw [cellD,Int.cast_mul,Int.cast_pow]
    positivity
  rw [ell_formula,moving_cast _ _ _ _ hd,rate_point _ _ _ _ hd,slope_cast _ _ _ _ hd,
    span_eq,ellNum,ellDen]
  push_cast
  field_simp

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseNodes -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def nodeD7 : ℤ := 2*scale7*meshScale
def nodeX7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  coord7 i (end7 n) (rootW j) meshScale
def source7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  rawSource (nodeX7 n i j) nodeD7
def mass7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  source7 n i j * span7 n i * weightW j / nodeD7
def nodeL7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  ellNum n i (rootW j) meshScale * (d430:ℤ) / ellDen n i meshScale
def nodeS7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  signal7 n i (rootW j) meshScale * (d430:ℤ) / cellD meshScale
def nodeA7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  nodeX7 n i j * (d430:ℤ) / nodeD7

theorem nodeD_pos : 0 < nodeD7 := by decide +kernel
theorem mesh_pos : 0 < meshScale := by decide +kernel

theorem scaled (x d : ℤ) (hd : 0 < d) :
    sf430 (x/(d:ℝ)) = x*(d430:ℤ)/d := by
  rw [sf430,div_mul_eq_mul_div,← Reference.Rule.floor_divided hd]
  push_cast
  rfl

theorem site7_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    nodePoint (τ7 n) i j = (nodeX7 n i j:ℝ)/nodeD7 := by
  rw [nodePoint,ruleNode,point_eq _ _ _ _ mesh_pos,nodeX7,nodeD7]
  push_cast
  rfl

theorem nodeA_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    sf430 (nodePoint (τ7 n) i j) = nodeA7 n i j := by
  rw [site7_eq,scaled _ _ nodeD_pos,nodeA7]

theorem nodeS_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeSignal (τ7 n) i j) = nodeS7 n i j := by
  rw [nodeSignal,nodePoint,phase_cell_value (within7 n),ruleNode,
    series_cast _ _ _ _ mesh_pos,scaled _ _ (by decide +kernel : 0 < cellD meshScale),nodeS7]

theorem nodeL_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeEll (τ7 n) i j) = nodeL7 n i j := by
  have hd : 0 < ellDen n i meshScale :=
    mul_pos (by decide +kernel) (span7_pos _ _)
  change sf430 (argE (τ7 n) i (ruleNode j)) = _
  rw [ruleNode,ell_cast _ _ _ _ mesh_pos,scaled _ _ hd,nodeL7]

theorem mass7_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    weight430 (τ7 n) i j = mass7 n i j := by
  rw [weight430,mass7,source7,site7_eq,raw_source _ _ nodeD_pos,
    ← Reference.Rule.floor_divided nodeD_pos]
  congr 1
  have ha : 0 < (scale7:ℝ) := by exact_mod_cast scale7_pos
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  rw [span_eq,ruleCoeff,show (nodeD7:ℝ) = 2*(scale7:ℝ)*meshScale by simp [nodeD7]]
  push_cast
  ring_nf

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhaseRows -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def entry7 (n : Fin 7) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  mesh7 (nodeS7 n i j) k * mass7 n i j

def density7 (n : Fin 7) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn (entry7 n k i)).sum).sum

def moment7 (n : Fin 7) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j => entry7 n k i j * nodeS7 n i j).sum).sum

def fit7 (n : Fin 7) (k : ℤ) := moment7 n k / density7 n k

def rowCoeff7 (q : Bool) (h : ℤ → ℤ) (u k : ℤ) :=
  let e := u-h k
  let z := k*d430-u*135
  if q then e*(2*135*(d430:ℤ)^2+e*z) else e*e

def row7 (q : Bool) (h : ℤ → ℤ) (x u : ℤ) :=
  (if q then (u-x)/25 else (u-x)^2/(25*(d430:ℤ))) +
  double7 (rowCoeff7 q h u) retained135 u / divisor430 q

theorem entry7_eq (n : Fin 7) (k : ℤ) (i : Fin 13) (j : Fin 48) :
    entry430 (τ7 n) k i j = entry7 n k i j := by
  rw [entry430,entry7,nodeS_eq,mass7_eq,mesh7_eq]

theorem density7_eq (n : Fin 7) (k : ℤ) : mass430 (τ7 n) k = density7 n k := by
  simp only [mass430,density7,List.sum_ofFn,entry7_eq]

theorem moment7_eq (n : Fin 7) (k : ℤ) : mean430 (τ7 n) k = moment7 n k := by
  simp only [mean430,moment7,List.sum_ofFn,entry7_eq,nodeS_eq]

theorem fit7_eq (n : Fin 7) : fit430 (τ7 n) = fit7 n := by
  funext k
  rw [fit430,fit7,density7_eq,moment7_eq]

theorem row7_eq (q : Bool) (θ x u : ℝ) :
    row430 q θ x u = row7 q (fit430 θ) (sf430 x) (sf430 u) := by
  rw [row430,noise430,effort430,row7,double7_eq]
  cases q <;> simp only [tally430,rowCoeff7,mul_assoc,if_true,if_false,Bool.false_eq_true]

def g7 (n : Fin 7) (h : ℤ → ℤ) (i : Fin 13) (j : Fin 48) :=
  row7 true h (nodeA7 n i j) (nodeS7 n i j)

def edgeX7 (n : Fin 7) (k : Fin 12) :=
  end7 n k.succ.castSucc * (d430:ℤ) / scale7

def edgeU7 (n : Fin 7) (i : Fin 13) (v : ℤ) :=
  signal7 n i v 1 * (d430:ℤ) / cellD 1

def d7 (n : Fin 7) (h : ℤ → ℤ) (k : Fin 12) :=
  row7 false h (edgeX7 n k) (edgeU7 n k.castSucc 1) -
  row7 false h (edgeX7 n k) (edgeU7 n k.succ (-1))

theorem edgeU_eq (n : Fin 7) (i : Fin 13) (v : ℤ) :
    sf430 (realSignal (τ7 n) i (pointW (phaseCut (τ7 n)) i v)) = edgeU7 n i v := by
  have h := series_cast n i v 1 (by norm_num)
  rw [Int.cast_one,div_one] at h
  rw [phase_cell_value (within7 n),h,scaled _ _ (by decide +kernel : 0 < cellD 1),edgeU7]

theorem edge_limits (n : Fin 7) (k : Fin 12) :
    sf430 (realSignal (τ7 n) k.castSucc (seam (τ7 n) k)) = edgeU7 n k.castSucc 1 ∧
    sf430 (realSignal (τ7 n) k.succ (seam (τ7 n) k)) = edgeU7 n k.succ (-1) := by
  have hl := edgeU_eq n k.castSucc 1
  have hr := edgeU_eq n k.succ (-1)
  rw [Int.cast_one,(phase_endpoints _ _).1] at hl
  rw [Int.cast_neg,Int.cast_one,(phase_endpoints _ _).2] at hr
  exact ⟨hl,hr⟩

theorem g7_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    g430 (τ7 n) i j = g7 n (fit7 n) i j := by
  rw [g430,g7,row7_eq,fit7_eq,nodeA_eq,nodeS_eq]

theorem d7_eq (n : Fin 7) (k : Fin 12) :
    jump430 (τ7 n) k = d7 n (fit7 n) k := by
  have hx : sf430 (seam (τ7 n) k) = edgeX7 n k := by
    rw [seam,end_eq,scaled _ _ scale7_pos,edgeX7]
  rw [jump430,d7,row7_eq,row7_eq,fit7_eq,hx,(edge_limits n k).1,(edge_limits n k).2]

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhasePackRays -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

def A7 (u : ℤ) (r : Bool) (j : ℕ) := (walk7 u r j).1.toNat
def B7 (u : ℤ) (r : Bool) (j : ℕ) := (walk7 u r j).2.toNat

theorem e7_nonneg (a : ℤ) : 0 ≤ e7 a := by
  change 0 ≤ phaseSquare _ (9+1)
  rw [phaseSquare,prod430]
  exact Int.ediv_nonneg (mul_self_nonneg _) (Int.natCast_nonneg _)

theorem attenuation_nonneg : 0 ≤ attenuation := e7_nonneg _

theorem step_nonneg (u : ℤ) (r : Bool) (j : ℕ) :
    0 ≤ (walk7 u r j).1 ∧ 0 ≤ (walk7 u r j).2 := by
  induction j with
  | zero =>
    rw [walk7]
    exact ⟨Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (e7_nonneg _))
      (Int.natCast_nonneg _),e7_nonneg _⟩
  | succ j ih =>
    rw [walk7,step7]
    exact ⟨Int.ediv_nonneg (mul_nonneg ih.1 ih.2) (Int.natCast_nonneg _),
      Int.ediv_nonneg (mul_nonneg ih.2 attenuation_nonneg) (Int.natCast_nonneg _)⟩

set_option exponentiation.threshold 1024 in
theorem nextNat_eq (a b : ℕ) :
    (nextNat a b:ℤ) = prod430 a b := by
  change (((a*b) >>> 430:ℕ):ℤ) = _
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Int.natCast_mul,prod430,d430]

theorem A7_eq (u : ℤ) (r : Bool) (j : ℕ) : (A7 u r j:ℤ) = (walk7 u r j).1 :=
  Int.toNat_of_nonneg (step_nonneg u r j).1
theorem B7_eq (u : ℤ) (r : Bool) (j : ℕ) : (B7 u r j:ℤ) = (walk7 u r j).2 :=
  Int.toNat_of_nonneg (step_nonneg u r j).2

theorem AB_steps (u : ℤ) (r : Bool) :
    Steps attenuation.toNat (A7 u r) (B7 u r) := by
  intro j
  constructor
  · apply Int.ofNat_inj.mp
    rw [nextNat_eq,A7_eq,B7_eq,A7_eq]
    rfl
  · apply Int.ofNat_inj.mp
    rw [nextNat_eq,B7_eq,Int.toNat_of_nonneg attenuation_nonneg,B7_eq]
    rfl

def ribbon7 (u : ℤ) :=
  ribbon attenuation.toNat (A7 u false 0) (B7 u false 0) (A7 u true 0) (B7 u true 0)

theorem ribbon7_eq (u : ℤ) :
    ribbon7 u = word7 false 3105 (A7 u false) 0 +
      word7 true 3105 (A7 u true) 0 * R7^3105 := by
  rw [ribbon7,ribbon,run3105_spec (AB_steps u false) false 0,
    run3105_spec (AB_steps u true) true 0,append_formula,if_pos rfl]

end Wits.Gaussian.V14.Phase
end
end

/- Source module: V14PhasePackLink -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

def coeffs7 (u : ℤ) (p : Directions) := A7 u p.1 p.2.val

theorem locate7_eq (u : ℤ) (p : Directions) :
    label7 (left135 u) p = locate u p := by
  rcases p with ⟨_|_,i⟩ <;>
    simp only [label7,place,locate,index7At,Bool.false_eq_true,if_true,if_false] <;> omega

theorem double_formula (q : Bool) (h : ℤ → ℕ) (u : ℤ) :
    rowSum7 q h u (left135 u) (coeffs7 u) =
      double7 (rowCoeff7 q (restored7 h) u) retained135 u := by
  rw [rowSum7,Fintype.sum_prod_type,Fintype.sum_bool,double7,side7_eq,side7_eq]
  simp only [locate7_eq,coeffs7,A7_eq]
  rfl

def seeds7 (u : ℤ) := (A7 u false 0,B7 u false 0,A7 u true 0,B7 u true 0)
def isSeed7 (p : RayRow) := seeds7 p.u = (p.a,p.b,p.d,p.e)

theorem pulse_formula (p : RayRow) (hp : isSeed7 p) :
    rawPulse attenuation.toNat p = packet7 (coeffs7 p.u) := by
  have hf : rawPulse attenuation.toNat p = ribbon7 p.u := by
    simp only [isSeed7,seeds7,Prod.mk.injEq] at hp
    rw [rawPulse,ribbon7,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]
  rw [hf,ribbon7_eq]
  exact (packet_sum (A7 p.u)).symm

theorem charge_row (p : RayRow) (hp : isSeed7 p)
    (ha : ∀ d, coeffs7 p.u d ≤ full7)
    {h : ℤ → ℕ} (hh : ∀ k, h k ≤ hlimit)
    (h₀ : -7000 ≤ leftIndex p) (h₁ : leftIndex p ≤ 7000) :
    charge7 p (rawPulse attenuation.toNat p) (wordH7 false h) (wordH7 true h) =
      row7 p.q (restored7 h) p.x p.u := by
  rw [pulse_formula p hp,charge_formula p ha hh h₀ h₁]
  exact congrArg (evalCharge7 p) (double_formula p.q h p.u)

end Wits.Gaussian.V14.Phase
end
end
