/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoTrigPrice



/- Source module: V14GeoSineBand -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {A L U K J H c : ℕ}

theorem freq_recip : 100000000 ≤ 61847000*freq := by
  have hf := freq_sq
  nlinarith only [freq_pos,hf]

theorem sine_control (hl : j ≤ n) (hu : n ≤ J) (hJ : J < 194) :
    let l := (n:ℝ)/100
    let u := ((n:ℝ)+1)/100
    let W := (sineCost j J:ℝ)*freq
    (0 ≤ min (sin (freq*l)) (sin (freq*u)) ∧ min (sin (freq*l)) (sin (freq*u))*100000000 ≤ W) ∧
      0 ≤ sineMax l u ∧ sineMax l u*100000000 ≤ W := by
  have h1 : (j:ℝ) ≤ n := by exact_mod_cast hl
  have h2 : (n:ℝ) ≤ J := by exact_mod_cast hu
  have h3 : (J:ℝ)+1 ≤ 194 := by exact_mod_cast (by omega : J+1 ≤ 194)
  have hu' : ((J:ℝ)+1)/100 ≤ 1.94 := by linarith only [h3]
  have nn {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1.94) : 0 ≤ sin (freq*x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg freq_pos.le hx.1)
      (by linarith only [mul_le_mul_of_nonneg_left hx.2 freq_pos.le,freq_limits.2,Real.pi_gt_d20])
  have hh {x : ℝ} (hx : x ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100)) :
      sin (freq*x)*100000000 ≤ (sineCost j J:ℝ)*freq := by
    have he := (distance_angles (by positivity) hu' hx).2.2
    unfold sineMax at he
    unfold sineCost
    split
    · rename_i h
      have hb : (J:ℝ)+1 ≤ 97 := by exact_mod_cast (by omega : J+1 ≤ 97)
      rw [if_pos (by linarith only [hb])] at he
      have hr := (trig_box (by omega : J+1 ≤ 194)).2.2
      rw [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,div_le_iff₀ freq_pos] at hr
      linarith only [hr,he]
    rename_i h
    split
    · rename_i h'
      have hb : 98 ≤ (j:ℝ) := by exact_mod_cast h'
      rw [if_neg (by linarith only [hb,h1,h2]),if_pos (by linarith only [hb])] at he
      have hr := (trig_box (by omega : j ≤ 194)).2.2
      rw [div_mul_eq_mul_div,div_le_iff₀ freq_pos] at hr
      linarith only [hr,he]
    rw [Nat.cast_ofNat]
    linarith only [freq_recip,Real.sin_le_one (freq*x)]
  have hl' : (n:ℝ)/100 ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100) :=
    ⟨by linarith only [h1],by linarith only [h2]⟩
  have ht' : ((n:ℝ)+1)/100 ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100) :=
    ⟨by linarith only [h1],by linarith only [h2]⟩
  have h4 := nn (x:=(n:ℝ)/100) ⟨by positivity,hl'.2.trans hu'⟩
  have h5 := nn (x:=((n:ℝ)+1)/100) ⟨by positivity,ht'.2.trans hu'⟩
  refine ⟨⟨le_min h4 h5,le_trans (mul_le_mul_of_nonneg_right (min_le_left ..)
    (by norm_num)) (hh hl')⟩,?_⟩
  dsimp only [sineMax]
  split
  · exact ⟨h5,hh ht'⟩
  split
  · exact ⟨h4,hh hl'⟩
  rename_i h h'
  have ha : ¬ J < 97 := by
    intro hc
    have : (J:ℝ)+1 ≤ 97 := by exact_mod_cast (by omega : J+1 ≤ 97)
    linarith only [this,h2,h]
  have hb : ¬ 98 ≤ j := by
    intro hc
    have : 98 ≤ (j:ℝ) := by exact_mod_cast hc
    linarith only [this,h1,h']
  rw [sineCost,if_neg ha,if_neg hb,Nat.cast_ofNat,one_mul]
  exact ⟨zero_le_one,freq_recip⟩

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoAngleBound -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {A K J c : ℕ}

theorem angle_price (hk : K ≤ 95) (hv : k ≤ K) (hj : j ≤ n)
    (hn : n ≤ J) (hJ : J < 194) (ha : a+120 ≤ A) (hb : b ∈ Icc (k:ℝ) K)
    (h : testAngle A k K j J c) :
    (c:ℝ)/1000000 ≤ trigMin (a/40) ((a+1)/40) (b/100) ((b+1)/100)
      ((n:ℝ)/100) (((n:ℝ)+1)/100) := by
  let B := (n:ℝ)/100
  let C := ((n:ℝ)+1)/100
  have h1 : (j:ℝ) ≤ n := by exact_mod_cast hj
  have h2 : (n:ℝ) ≤ J := by exact_mod_cast hn
  have h3 : (k:ℝ) ≤ b := hb.1
  have h4 := hb.2
  let den : ℝ := ((cosineCost k K j J:ℝ)-16500000000) / 10000000000
  have hc : den ≤ rectangleMin (b/100-0.35) ((b+1)/100-0.35)
      (cos (freq*C)) (cos (freq*B)) := by
    unfold rectangleMin
    exact le_min (le_min
      (cos_floor hk hv (hj.trans hn) hJ ⟨by linarith,by linarith⟩ ⟨by unfold C;linarith,by unfold C;linarith⟩)
      (cos_floor hk hv (hj.trans hn) hJ ⟨by linarith,by linarith⟩ ⟨by unfold C;linarith,by unfold C;linarith⟩))
      (le_min
      (cos_floor hk hv (hj.trans hn) hJ ⟨by linarith,by linarith⟩ ⟨by unfold B;linarith,by unfold B;linarith⟩)
      (cos_floor hk hv (hj.trans hn) hJ ⟨by linarith,by linarith⟩ ⟨by unfold B;linarith,by unfold B;linarith⟩))
  let S := (sineCost j J:ℝ)
  let R := ((A-119:ℕ):ℝ)
  have hs := sine_control hj hn hJ
  have hr : a+1 ≤ R := by
    have hh : (A:ℝ) ≤ R+119 := by unfold R;exact_mod_cast (by omega : A ≤ A-119+119)
    linarith only [ha,hh]
  have he {u v : ℝ} (hu : -R/40 ≤ u) (hv : 0 ≤ v ∧ v*100000000 ≤ S*freq) :
      -(R*S)*freq/4000000000 ≤ u*v := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hu hv.1)
    linarith only [mul_le_mul_of_nonneg_left hv.2 (show 0 ≤ R from Nat.cast_nonneg _)]
  have ht : -(R*S)*freq/4000000000 ≤ rectangleMin (-((a+1)/40)) (-(a/40))
      (min (sin (freq*B)) (sin (freq*C))) (sineMax B C) :=
    le_min (le_min (he (by linarith only [hr]) hs.1) (he (by linarith only [hr]) hs.1))
      (le_min (he (by linarith only [hr]) hs.2) (he (by linarith only [hr]) hs.2))
  have hz : -(R*S)/50000000000 ≤ 0.08*rectangleMin (-((a+1)/40)) (-(a/40))
      (min (sin (freq*B)) (sin (freq*C))) (sineMax B C)/freq := by
    rw [le_div_iff₀ freq_pos]
    linarith only [ht]
  have ht' : 65000000000 + 50000*(c:ℝ) + R*S ≤ 5*(cosineCost k K j J:ℝ) := by
    unfold testAngle at h
    unfold R S
    exact_mod_cast h
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hc) hz)
  unfold den
  linarith only [ht']

end Wits.Gaussian.V14.Geo
end
end
