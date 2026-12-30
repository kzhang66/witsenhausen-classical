/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracFloor
public import WitsBenchmark.PracStationary
public import Wits.BoxRounding


public import WitsBenchmark.PracWeights







public import WitsBenchmark.PracHeight


/- Source module: PracBill_M -/
@[expose] public section

/-! ### PracBill -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem major_formula (hd : 0 < d) (hb : d ≤ b) (hw : w ≤ 1)
    (hc : c=1/2+q*w) (hx : x=z-d/2) (hw' : ladder z=w)
    (hl : 0 ≤ l) (hu : l ≤ |x|) (ht : |x| ≤ H)
    (hs : 0 ≤ a) (hs' : a ≤ G (d*x)) (hf : F (d*x) ≤ t)
    (hj : 0 < (1-w)+b^2*(l^2*a-c)) :
    0 < penalty d q z ∧ quotient d q z ≤
      b^2*H^2*t^2/((1-w)+b^2*(l^2*a-c)) := by
  have hg := G_nn (d*x)
  have hk := F_nn (d*x)
  have he : likelihood d z=exp (d*x) := by rw [likelihood,hx];ring_nf
  have hh : penalty d q z=1-w+d^2*(x^2*G (d*x)-c) := by
    rw [penalty,hw',he,hc]
    have hj' := G_eq (d*x)
    have hv : d*x=d*z-d^2/2 := by rw [hx]; ring
    linarith only [hj',hv]
  have hsx : l^2*a ≤ x^2*G (d*x) := by
    have hp := pow_le_pow_left₀ hl hu 2
    rw [sq_abs] at hp
    exact mul_le_mul hp hs' hs (sq_nonneg _)
  have hi : d^2*((1-w)+b^2*(l^2*a-c)) ≤ b^2*penalty d q z := by
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hb 2) (sub_nonneg.mpr hw),
      mul_le_mul_of_nonneg_left hsx (mul_nonneg (sq_nonneg b) (sq_nonneg d))]
  have hp : 0 < penalty d q z :=
    pos_of_mul_pos_right ((mul_pos (sq_pos_of_pos hd) hj).trans_le hi) (sq_nonneg _)
  refine ⟨hp,?_⟩
  have hv := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hv
  have ht' := mul_le_mul hv (pow_le_pow_left₀ hk hf 2) (sq_nonneg _) (sq_nonneg _)
  rw [quotient,he,← F_eq,mul_pow,mul_pow,div_le_div_iff₀ hp hj]
  linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg (sq_nonneg H) (sq_nonneg t)),
    mul_le_mul_of_nonneg_left ht' (mul_nonneg (sq_nonneg d) hj.le)]

theorem front_eq (b w l s : ℕ) (hw : w ≤ 100) :
    (front b w l s:ℝ) =
    (mesh:ℝ)^2*twice^2*scale*((1-w/100:ℝ)+((b:ℝ)/mesh)^2*
      (((l:ℝ)/twice)^2*((s:ℝ)/scale))) := by
  rw [front,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hw]
  norm_num [mesh,twice,scale]
  ring

theorem back_eq (b q w : ℕ) :
    (back b q w:ℝ) =
    (mesh:ℝ)^2*twice^2*scale*((b:ℝ)/mesh)^2*(1/2+((q:ℝ)/100)*(w/100)) := by
  norm_num [back,mesh,twice,scale]
  ring

end Wits.Gaussian.Local.Low.GridBound
end
end

/-! ### PracSecond -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem second_upper {u : ℕ} (hu : 0 < (u:ℝ)) :
    (((below u*base-(base+u)*unit)*base*scale/(unit*u^2):ℕ):ℝ)/scale ≤ G ((u:ℝ)/base) := by
  have hb := base_pos
  have hs := scale_pos
  have ho := unit_pos
  have hr := round_down ((below u*base-(base+u)*unit)*base*scale) (unit*u^2)
  have he := G_eq ((u:ℝ)/base)
  field_simp [hb.ne'] at he
  have hg := G_nn ((u:ℝ)/base)
  have hx : (((below u*base-(base+u)*unit:ℕ)):ℝ)*base ≤
      unit*(u:ℝ)^2*G ((u:ℝ)/base) := by
    rw [← le_div_iff₀ hb]
    apply trim_down (by positivity)
    rw [le_div_iff₀ hb]
    push_cast
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_right (low_pow u) (pow_nonneg hb.le 3),
      congrArg (fun x : ℝ => x*(unit*base)) he]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at hr
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos ho (sq_pos_of_pos hu))
  linarith only [hr,mul_le_mul_of_nonneg_right hx hs.le]

theorem second_lower {u : ℕ} (hu : 0 < (u:ℝ)) :
    (((before u*base+u*unit-base*unit)*base*scale/(unit*u^2):ℕ):ℝ)/scale ≤ G (-((u:ℝ)/base)) := by
  have hb := base_pos
  have hs := scale_pos
  have ho := unit_pos
  have hr := round_down ((before u*base+u*unit-base*unit)*base*scale) (unit*u^2)
  have he := G_eq (-((u:ℝ)/base))
  rw [neg_sq,sub_neg_eq_add] at he
  field_simp [hb.ne'] at he
  try simp only [neg_div] at he
  have hg := G_nn (-((u:ℝ)/base))
  have hx : (((before u*base+u*unit-base*unit:ℕ)):ℝ)*base ≤
      unit*(u:ℝ)^2*G (-((u:ℝ)/base)) := by
    rw [← le_div_iff₀ hb]
    apply trim_down (by positivity)
    rw [le_div_iff₀ hb]
    push_cast
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_right (before_pow u) (pow_nonneg hb.le 3),
      congrArg (fun x : ℝ => x*(unit*base)) he]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at hr
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos ho (sq_pos_of_pos hu))
  linarith only [hr,mul_le_mul_of_nonneg_right hx hs.le]

theorem first_valid {i j : ℕ} (hb : (i:ℝ)-j ≤ arg)
    (hx : x ≤ ((i:ℝ)-j)/base) : F x ≤ (first i j:ℝ)/scale := by
  apply le_trans (F_mono hx)
  unfold first
  split
  next h =>
    rw [← Nat.cast_sub h.le]
    rw [← Nat.cast_sub h.le] at hb
    exact first_upper (by exact_mod_cast Nat.sub_pos_of_lt h) (by exact_mod_cast hb)
  split
  next h =>
    rw [← neg_sub,← Nat.cast_sub h.le,neg_div]
    exact first_lower (by exact_mod_cast Nat.sub_pos_of_lt h)
  have : i=j := by omega
  rw [this,sub_self,zero_div,F_base,div_self scale_pos.ne']

theorem second_valid {i j : ℕ} (hx : ((i:ℝ)-j)/base ≤ x) :
    (second i j:ℝ)/scale ≤ G x := by
  refine le_trans ?_ (G_mono hx)
  unfold second
  split
  next h =>
    rw [← Nat.cast_sub h.le]
    exact second_upper (by exact_mod_cast Nat.sub_pos_of_lt h)
  split
  next h =>
    rw [← neg_sub,← Nat.cast_sub h.le,neg_div]
    exact second_lower (by exact_mod_cast Nat.sub_pos_of_lt h)
  have : i=j := by omega
  rw [this,sub_self,zero_div,G_base]
  norm_num [scale]

end Wits.Gaussian.Local.Low.GridBound
end
end
end

/- Source module: PracAlign -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem aligned {i h n : ℕ} (hh : h ∣ n) (hz : (i:ℝ)*h/mesh ≤ |z|)
    (hz' : |z| < ((i:ℝ)+1)*h/mesh) :
    |z| < (n:ℝ)/mesh ↔ i*h < n := by
  constructor
  · intro hu
    have ht := (div_lt_div_iff_of_pos_right mesh_pos).mp (hz.trans_lt hu)
    exact_mod_cast ht
  intro hn
  apply hz'.trans_le
  rw [div_le_div_iff_of_pos_right mesh_pos]
  obtain ⟨k,rfl⟩ := hh
  have hv : i < k := lt_of_mul_lt_mul_right (hn.trans_eq (mul_comm _ _)) (Nat.zero_le _)
  exact_mod_cast ((Nat.mul_le_mul_right h hv).trans_eq (mul_comm k h))

theorem segment_w {i h : ℕ} (hh : h ∣ 6000)
    (hz : ((i*h:ℕ):ℝ)/mesh ≤ |z|) (hz' : |z| < (((i+1)*h:ℕ):ℝ)/mesh) :
    ladder z = (stepW (i*h):ℝ)/100 ∧ stepW (i*h) ≤ 100 := by
  push_cast at hz hz'
  have h1 := aligned (hh.trans (by decide : 6000 ∣ 240000)) hz hz'
  have h2 := aligned (hh.trans (by decide : 6000 ∣ 270000)) hz hz'
  have h3 := aligned (hh.trans (by decide : 6000 ∣ 288000)) hz hz'
  have h4 := aligned (hh.trans (by decide : 6000 ∣ 312000)) hz hz'
  have h5 := aligned (hh.trans (by decide : 6000 ∣ 336000)) hz hz'
  norm_num [mesh] at h1 h2 h3 h4 h5
  unfold ladder stepW
  norm_num
  simp only [h1,h2,h3,h4,h5]
  split_ifs <;> norm_num

theorem diff_cast (m n : ℕ) : ((m-n:ℕ):ℝ)=max ((m:ℝ)-n) 0 := by
  rcases le_total n m with h|h
  · rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast h)),Nat.cast_sub h]
  rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast h)),Nat.sub_eq_zero_of_le h,Nat.cast_zero]

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracCellBox_M -/
@[expose] public section

/-! ### PracCellBox -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem cap_distance {a b j k : ℕ} (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh)
    (hj : (j:ℝ)/mesh ≤ z) (hk : z ≤ (k:ℝ)/mesh) :
    ((((2*j-b)+(a-2*k)):ℕ):ℝ)/twice ≤ |z-d/2| ∧
    |z-d/2| ≤ ((max (2*k-a) (b-2*j):ℕ):ℝ)/twice := by
  norm_num [mesh] at ha hb hj hk
  rw [Nat.cast_add,diff_cast,diff_cast,Nat.cast_max,diff_cast,diff_cast]
  norm_num [mesh,twice]
  constructor
  · rcases le_total (b:ℝ) (2*j) with h|h
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
      linarith [le_abs_self (z-d/2)]
    rw [max_eq_right (by linarith)]
    rcases le_total (a:ℝ) (2*k) with e|e
    · rw [max_eq_right (by linarith)]
      linarith [abs_nonneg (z-d/2)]
    rw [max_eq_left (by linarith)]
    linarith [neg_le_abs (z-d/2)]
  rw [abs_le]
  constructor
  · linarith [le_max_right (max (2*(k:ℝ)-a) 0) (max ((b:ℝ)-2*j) 0),
      le_max_left ((b:ℝ)-2*j) 0]
  linarith [le_max_left (max (2*(k:ℝ)-a) 0) (max ((b:ℝ)-2*j) 0),
    le_max_left (2*(k:ℝ)-a) 0]

theorem face_exp {a b j k : ℕ} (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh)
    (hb' : b ≤ 115200) (hj : (j:ℝ)/mesh ≤ z) (hk : z ≤ (k:ℝ)/mesh) (hk' : k ≤ 720000) :
    (second (2*a*j) (b*b):ℝ)/scale ≤ G (d*(z-d/2)) ∧
    F (d*(z-d/2)) ≤ (first (2*b*k) (a*a):ℝ)/scale := by
  have hd := le_trans (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha
  have h0 := le_trans (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hj
  have h1 := mul_le_mul ha hj (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hd
  have h2 := mul_le_mul hb hk h0 (div_nonneg (Nat.cast_nonneg b) mesh_pos.le)
  have h3 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha 2
  have h4 := pow_le_pow_left₀ hd hb 2
  norm_num [mesh,div_pow] at h1 h2 h3 h4
  constructor
  · apply second_valid
    norm_num [base,mesh]
    linarith only [h1,h4]
  apply first_valid
  · have hu : (b:ℝ)*k ≤ 115200*720000 := by exact_mod_cast Nat.mul_le_mul hb' hk'
    norm_num [arg,base,mesh]
    linarith only [hu,sq_nonneg (a:ℝ)]
  norm_num [base,mesh]
  linarith only [h2,h3]

end Wits.Gaussian.Local.Low.GridBound
end
end

/-! ### PracReverseBox -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem away_exp {a b j k : ℕ} (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh)
    (hj : (j:ℝ)/mesh ≤ z) (hk : z ≤ (k:ℝ)/mesh) :
    (second 0 (2*b*k+b*b):ℝ)/scale ≤ G (d*(-z-d/2)) ∧
    F (d*(-z-d/2)) ≤ (first 0 (2*a*j+a*a):ℝ)/scale := by
  have hd := le_trans (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha
  have h0 := le_trans (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hj
  have h1 := mul_le_mul ha hj (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hd
  have h2 := mul_le_mul hb hk h0 (div_nonneg (Nat.cast_nonneg b) mesh_pos.le)
  have h3 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha 2
  have h4 := pow_le_pow_left₀ hd hb 2
  norm_num [mesh,div_pow] at h1 h2 h3 h4
  constructor
  · apply second_valid
    norm_num [base,mesh]
    linarith only [h2,h3,h4]
  apply first_valid
  · rw [Nat.cast_zero]
    exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  norm_num [base,mesh]
  linarith only [h1,h3]

theorem away_distance {a b j k : ℕ} (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh)
    (hj : (j:ℝ)/mesh ≤ z) (hk : z ≤ (k:ℝ)/mesh) :
    ((2*j+a:ℕ):ℝ)/twice ≤ |-z-d/2| ∧ |-z-d/2| ≤ ((2*k+b:ℕ):ℝ)/twice := by
  have hd := le_trans (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha
  have h0 := le_trans (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hj
  rw [abs_of_nonpos (by linarith : -z-d/2 ≤ 0)]
  norm_num [mesh,twice] at ha hb hj hk ⊢
  constructor <;> linarith

end Wits.Gaussian.Local.Low.GridBound
end
end
end

/- Source module: PracBillBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 1600
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem bill_bound {b q w l h s t r : ℕ} (hw : w ≤ 100)
    (hv : bill b q w l h s t r < scale*mesh)
    (hd : 0 < d) (hb : d ≤ (b:ℝ)/mesh) (hw' : ladder z=(w:ℝ)/100)
    (hl : (l:ℝ)/twice ≤ |z-d/2|) (hh : |z-d/2| ≤ (h:ℝ)/twice)
    (hs : (s:ℝ)/scale ≤ G (d*(z-d/2))) (ht : F (d*(z-d/2)) ≤ (t:ℝ)/scale)
    (hr : TableBound.bell z ≤ (r:ℝ)/scale) :
    0 < penalty d ((q:ℝ)/100) z ∧ quotient d ((q:ℝ)/100) z * TableBound.bell z ≤
      (bill b q w l h s t r:ℝ)/scale := by
  let D := front b w l s-back b q w
  have hd' : D ≠ 0 := by
    intro he
    simp only [bill,show front b w l s-back b q w=0 from he,if_true,lt_self_iff_false] at hv
  have hnn : back b q w ≤ front b w l s := le_of_not_gt fun h =>
    hd' (Nat.sub_eq_zero_of_le h.le)
  have hhD : 0 < (D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd'
  let A := (1-(w:ℝ)/100)+((b:ℝ)/mesh)^2*(((l:ℝ)/twice)^2*((s:ℝ)/scale)-
    (1/2+((q:ℝ)/100)*(w/100)))
  have hA : (D:ℝ) = ((mesh:ℝ)^2*twice^2*scale)*A := by
    rw [show (D:ℝ)=(front b w l s:ℝ)-(back b q w:ℝ) from Nat.cast_sub hnn,
      front_eq _ _ _ _ hw, back_eq]
    unfold A;ring
  have hAp : 0 < A := by
    have hz := hhD
    rw [hA] at hz
    exact pos_of_mul_pos_right hz (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) scale_pos.le)
  have hu : (w:ℝ)/100 ≤ 1 := by rw [div_le_one (by norm_num : (0:ℝ)<100)];exact_mod_cast hw
  obtain ⟨hp,hu'⟩ := major_formula hd hb hu (q := (q:ℝ)/100) rfl rfl hw' (div_nonneg (Nat.cast_nonneg _) twice_pos.le) hl hh
    (div_nonneg (Nat.cast_nonneg _) scale_pos.le) hs ht hAp
  refine ⟨hp,le_trans (mul_le_mul hu' hr (show 0 ≤ TableBound.bell z from gaussianPDFReal_nonneg ..) (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hAp.le)) ?_⟩
  have hi := round_up (b^2*h^2*t^2*r) (scale*D) (by rw [Nat.cast_mul];exact mul_pos scale_pos hhD)
  have he : bill b q w l h s t r = b^2*h^2*t^2*r/(scale*D)+1 := by
    unfold bill
    exact if_neg hd'
  rw [← he] at hi
  push_cast at hi
  rw [hA] at hi
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hAp scale_pos]
  norm_num [mesh,twice,scale] at hi ⊢
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 82944000000000000000000000000000000000000)
  convert hi using 1 <;> ring_nf

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracCellPair -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

def part (d q z : ℝ) := quotient d q z * TableBound.bell z
def paired (d q z : ℝ) := part d q z + part d q (-z)

theorem two_charges {a b j k h i q : ℕ} (hd : 0 < d)
    (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh) (hb' : b ≤ 115200)
    (hh : h ∣ 6000) (hj : (j:ℝ)/mesh ≤ z) (hk : z < (k:ℝ)/mesh)
    (hk' : k ≤ 720000) (he : j=i*h) (he' : k=(i+1)*h)
    (hu : plus a b q j k + minus a b q j k < scale*mesh) :
    0 < penalty d ((q:ℝ)/100) z ∧ 0 < penalty d ((q:ℝ)/100) (-z) ∧
    paired d ((q:ℝ)/100) z ≤ ((plus a b q j k:ℝ)+(minus a b q j k:ℝ))/scale := by
  have hz : 0 ≤ z := (div_nonneg (Nat.cast_nonneg _) mesh_pos.le).trans hj
  have hp := (Nat.le_add_right _ _).trans_lt hu
  have hn := (Nat.le_add_left _ _).trans_lt hu
  have hj' : (j:ℝ)/mesh ≤ |z| := by rwa [abs_of_nonneg hz]
  have hk'' : |z| < (k:ℝ)/mesh := by rwa [abs_of_nonneg hz]
  have hw : ladder z = (stepW j:ℝ)/100 ∧ stepW j ≤ 100 := by
    subst j k
    exact segment_w hh hj' hk''
  have hw' : ladder (-z) = (stepW j:ℝ)/100 := by
    simpa only [ladder,abs_neg] using hw.1
  obtain ⟨hl,ht⟩ := cap_distance ha hb hj hk.le
  obtain ⟨hL,hT⟩ := away_distance ha hb hj hk.le
  obtain ⟨he1,he2⟩ := face_exp ha hb hb' hj hk.le hk'
  obtain ⟨he3,he4⟩ := away_exp ha hb hj hk.le
  have hr := height_upper hj'
  have hr' : TableBound.bell (-z) ≤ (height j:ℝ)/scale := by rwa [TableBound.bell_neg]
  obtain ⟨hp',hf⟩ := bill_bound hw.2 hp hd hb hw.1 hl ht he1 he2 hr
  obtain ⟨hn',hg⟩ := bill_bound hw.2 hn hd hb hw' hL hT he3 he4 hr'
  rw [add_div]
  exact ⟨hp',hn',add_le_add hf hg⟩

end Wits.Gaussian.Local.Low.GridBound
end
end
