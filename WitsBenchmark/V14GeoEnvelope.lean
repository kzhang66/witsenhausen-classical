/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracInverse

public import WitsBenchmark.V14GeoConvex_M

public import WitsBenchmark.V14GeoWindows

/- Source module: V14GeoCells -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}

theorem gamma_zero : gamma 0 = 0 := by
  have ha : (0:ℝ) ∈ Icc (0:ℝ) 4.2 := by norm_num
  exact (gamma_unique ha).unique (gamma_spec ha) ⟨by norm_num,by simp [disp]⟩

theorem gamma_order : StrictMonoOn gamma (Icc 0 4.2) := by
  intro x hx y hy hxy
  obtain ⟨⟨h1,h2⟩,h3⟩ := gamma_spec hx
  obtain ⟨⟨h4,h5⟩,h6⟩ := gamma_spec hy
  exact (disp_mono.lt_iff_lt ⟨h1,by linarith⟩ ⟨h4,by linarith⟩).mp (by rwa [h3,h6])

def active (q D V : ℝ) :=
  q ∈ Icc (1.5:ℝ) 4.2 ∧ 3.2 < q+D ∧ 0 ≤ V ∧
    0.036*q^2 ≤ V+0.04*D^2 ∧ V+0.04*D^2 ≤ 0.16+0.04*q^2

theorem active_box {D V : ℝ} (h : active q D V) :
    D^2 ≤ q^2+4 ∧ D ∈ Ico (-3:ℝ) 5 ∧ q+D < 9 ∧ V ∈ Ico (0:ℝ) 0.96 := by
  obtain ⟨⟨h1,h2⟩,h3,h4,_,h5⟩ := h
  have h6 : D^2 ≤ q^2+4 := by linarith
  have h7 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ q) h2 2
  have h8 : D < 4.8 := by nlinarith only [h6,h7]
  exact ⟨h6,⟨by linarith,by linarith⟩,by linarith,h4,by linarith [sq_nonneg D]⟩

def covered (q D V j α k : ℝ) :=
    j ∈ Icc (60:ℝ) 167 ∧ α ∈ Icc (-120:ℝ) 199 ∧ k ∈ Icc (0:ℝ) 95 ∧
    40*q ∈ Icc j (j+1) ∧ 40*D ∈ Icc α (α+1) ∧ 100*V ∈ Ico k (k+1) ∧
    (q ≥ 4.15 → 166 ≤ j) ∧ (V ≥ 0.32 → 32 ≤ k)

theorem lower_index {x : ℝ} {l r : ℤ} (hl : l ≤ x) (hr : x < r) :
    (⌊x⌋:ℝ) ∈ Icc (l:ℝ) (r-1:ℝ) ∧ x ∈ Ico (⌊x⌋:ℝ) (⌊x⌋+1:ℝ) := by
  have h1 : l ≤ ⌊x⌋ := Int.le_floor.mpr hl
  have h2 : ⌊x⌋ ≤ r-1 := Int.le_sub_one_of_lt (Int.floor_lt.mpr hr)
  exact ⟨⟨by exact_mod_cast h1,by exact_mod_cast h2⟩,Int.floor_le x,Int.lt_floor_add_one _⟩

theorem q_index (hq : q ∈ Icc (1.5:ℝ) 4.2) :
    ∃ j : ℤ, (j:ℝ) ∈ Icc (60:ℝ) 167 ∧ 40*q ∈ Icc (j:ℝ) (j+1) ∧ (q ≥ 4.15 → 166 ≤ (j:ℝ)) := by
  rcases hq.2.eq_or_lt with he|he
  · exact ⟨167,by norm_num,by rw [he];norm_num,by norm_num⟩
  obtain ⟨h1,h2,h3⟩ := lower_index (l:=60) (r:=168) (x:=40*q)
    (by norm_num;linarith [hq.1]) (by norm_num;linarith)
  norm_num at h1
  refine ⟨⌊40*q⌋,h1,⟨h2,h3.le⟩,fun hh => ?_⟩
  have hx : (166:ℤ) ≤ ⌊40*q⌋ := Int.le_floor.mpr (by norm_num;linarith)
  exact_mod_cast hx

theorem cover {D V : ℝ} (h : active q D V) :
    ∃ j α k : ℤ, covered q D V j α k := by
  obtain ⟨_,hD,_,hV⟩ := active_box h
  obtain ⟨j,h1,h2,h3⟩ := q_index h.1
  obtain ⟨h4,h5,h6⟩ := lower_index (l:=-120) (r:=200) (x:=40*D)
    (by norm_num;linarith [hD.1]) (by norm_num;linarith [hD.2])
  obtain ⟨h7,h8⟩ := lower_index (l:=0) (r:=96) (x:=100*V)
    (by norm_num;linarith [hV.1]) (by norm_num;linarith [hV.2])
  norm_num at h4 h7
  refine ⟨j,⌊40*D⌋,⌊100*V⌋,h1,h4,⟨by exact_mod_cast h7.1,h7.2⟩,h2,⟨h5,h6.le⟩,h8,h3,?_⟩
  intro hh
  have hx : (32:ℤ) ≤ ⌊100*V⌋ := Int.le_floor.mpr (by norm_num;linarith)
  exact_mod_cast hx

def retained (j α k : ℝ) :=
  let p := max (max 0 α) (-α-1)
  let z := max |α| |α+1|
  128 ≤ j+α+2 ∧ j+α ≤ 360 ∧ 10*(400*(k+1)+z^2) ≥ 9*j^2 ∧ 400*k+p^2 ≤ 6400+(j+1)^2

theorem retain {D V j α k : ℝ} (h : active q D V) (hc : covered q D V j α k) :
    retained j α k := by
  have h9d := (active_box h).2.2.1
  obtain ⟨_,hd,_,hl,hu⟩ := h
  obtain ⟨⟨hj,_⟩,_,_,⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩,_⟩ := hc
  have h7 : max (max 0 α) (-α-1) ≤ |40*D| :=
    max_le (max_le (abs_nonneg _) (h3.trans (le_abs_self _)))
      (le_trans (by linarith : -α-1 ≤ -(40*D)) (neg_le_abs _))
  have h8 : |40*D| ≤ max |α| |α+1| :=
    abs_le.mpr ⟨by linarith [le_max_left |α| |α+1|,neg_le_abs α],
      h4.trans ((le_abs_self _).trans (le_max_right ..))⟩
  have h9 := pow_le_pow_left₀ (abs_nonneg _) h8 2
  have h10 := pow_le_pow_left₀ (by simp : (0:ℝ) ≤ max (max 0 α) (-α-1)) h7 2
  rw [sq_abs] at h9 h10
  exact ⟨by linarith, by linarith,
    by linarith only [h9,hl,h6,pow_le_pow_left₀ (by linarith : 0 ≤ j) h1 2],
    by linarith only [h10,hu,h5,pow_le_pow_left₀ (by linarith : 0 ≤ 40*q) h2 2]⟩

def excluded (j α k : ℝ) :=
    j+α ≤ 184 ∨ 324 ≤ j+α ∨ (j+α)/40-gamma ((j+1)/40) ≤ 4.20 ∨
    j ≤ 86 ∨ 166 ≤ j ∨ 32 ≤ k

theorem safe_outcome {D V j α k : ℝ} (hc : covered q D V j α k) (he : ¬excluded j α k) :
    q ∈ Ioo (2.15:ℝ) 4.15 ∧ q+D ∈ Ioo (4.60:ℝ) 8.15 ∧ 0 < D ∧
    V < 0.32 ∧ 4.20 < q+D-gamma q := by
  obtain ⟨⟨hj,hj'⟩,_,_,⟨h1,h2⟩,⟨h3,h4⟩,⟨_,_⟩,ht,hv⟩ := hc
  unfold excluded at he
  push_neg at he
  obtain ⟨h7,h8,h9,h10,h11,h12⟩ := he
  have h13 := lt_of_not_ge (fun hh => (not_le_of_gt h11) (ht hh))
  have h14 := gamma_order.monotoneOn
    (show q ∈ Icc (0:ℝ) 4.2 by constructor <;> linarith)
    (show (j+1)/40 ∈ Icc (0:ℝ) 4.2 by constructor <;> linarith)
    (show q ≤ (j+1)/40 by linarith)
  exact ⟨⟨by linarith,h13⟩,⟨by linarith,by linarith⟩,by linarith,
    lt_of_not_ge (fun hh => (not_le_of_gt h12) (hv hh)),by linarith⟩

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoBlocks -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q L U c : ℝ}

theorem step_upper (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hl : L ≤ U) (hu : U ≤ Q) (hs : ∀ x ∈ Ioc (a+L) (a+U), x<a+q → T x-a ≤ c)
    (hy : y ≤ z) (hc : c ≤ y) :
    (accum p T (a+q) (a+z) (a+U)-accum p T (a+q) (a+z) (a+L))/tail p (a+q)
      ≤ weight p A Q L U * bell (y-c) := by
  rw [increment ht p _ _ (by linarith : a+L ≤ a+U),weight_eq p A Q hl]
  have hφ : 0 ≤ bell (y-c) := (phi_pos 0 _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (block_mono (L:=L) hp ha hq hu) hφ)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  exact piece_upper ht p measurableSet_Ioc hs hy hc

theorem step_lower (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a) (hq : Q ≤ q)
    (hl : L ≤ U) (hu : U ≤ Q)
    (hs : ∀ x ∈ Ioc (a+L) (a+U), x<a+q → -c ≤ T x-a ∧ T x-a ≤ y) :
    weight p A Q L U * bell (y+c) ≤
      (accum p T (a+q) (a+y) (a+U)-accum p T (a+q) (a+y) (a+L))/tail p (a+q) := by
  rw [increment ht p _ _ (by linarith : a+L ≤ a+U),weight_eq p A Q hl]
  have hφ : 0 ≤ bell (y+c) := (phi_pos 0 _).le
  refine le_trans (mul_le_mul_of_nonneg_right (block_mono (L:=L) hp ha hq (hu.trans hq)) hφ) ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  exact piece_lower ht p measurableSet_Ioc (fun x hx => by linarith [hx.2]) hs

theorem remote_prefix (ht : Measurable T) (p : Parameters) (a q : ℝ)
    (hs : ∀ x ≤ a+(-4.1), T x-a ≤ -5.59) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    accum p T (a+q) (a+z) (a+(-4.1)) ≤ 150*bell (y+5.59) := by
  have hφ : 0 ≤ bell (y+5.59) := (phi_pos 0 _).le
  have hu : p.source.real (Iic (a+(-4.1))) ≤ 150 := by
    apply le_trans (measureReal_mono (subset_univ _))
    rw [probReal_univ]
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hφ)
  rw [show y+5.59 = y-(-5.59) by ring]
  exact piece_upper ht p measurableSet_Iic (fun x hx _ => hs x hx) hy (by linarith)

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoEnvelope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q : ℝ}
def knot (Q : ℝ) (i : ℕ) := min (i/10:ℝ) Q

theorem knot_le (hQ : Q ∈ Icc (0:ℝ) 4.2) (i : ℕ) :
    knot Q i ∈ Icc 0 Q ∧ knot Q i ≤ knot Q (i+1) := by
  unfold knot
  exact ⟨⟨le_min (by positivity) hQ.1,min_le_right ..⟩,min_le_min_right _ (by push_cast;linarith)⟩

def slab (p : Parameters) (A Q y : ℝ) (i : ℕ) :=
  weight p A Q (knot Q i) (knot Q (i+1))*bell (y-gamma (knot Q (i+1)))

def envelope (p : Parameters) (A Q y : ℝ) :=
  (150*bell (y+5.59) + (tail p (A-4.1)-tail p A)*bell y +
    ∑ i ∈ Finset.range 42, (tail p (A+knot Q i)-tail p (A+knot Q (i+1)))*
      bell (y-gamma (knot Q (i+1))))/tail p (A+Q)

theorem slab_control (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    (accum p T (a+q) (a+z) (a+Q)-accum p T (a+q) (a+z) a)/tail p (a+q) ≤
      ∑ i ∈ Finset.range 42, slab p A Q y i := by
  let F := fun i => accum p T (a+q) (a+z) (a+knot Q i)/tail p (a+q)
  have h' : F 42-F 0 ≤ ∑ i ∈ Finset.range 42, slab p A Q y i := by
    rw [← Finset.sum_range_sub F 42]
    apply Finset.sum_le_sum
    intro i _
    have hd := (knot_le hQ i).1
    have he := (knot_le hQ (i+1)).1
    have hh : knot Q (i+1) ∈ Icc (0:ℝ) 4.2 := ⟨he.1,he.2.trans hQ.2⟩
    unfold F slab
    rw [← sub_div]
    apply step_upper ht hp ha hq (knot_le hQ i).2 he.2 _ hy
      (by linarith only [hc,(gamma_spec hh).1.2])
    intro x hx hr
    have hv := hw.active x ⟨by linarith [hx.1,hd.1],hr⟩
    exact hv.2.trans (gamma_order.monotoneOn
      ⟨by linarith [hx.1,hd.1],by linarith [hx.2,hh.2]⟩ hh (by linarith [hx.2]))
  have h0 : knot Q 0 = 0 := by simp [knot,hQ.1]
  have h1 : knot Q 42 = Q := by unfold knot;exact min_eq_right (by norm_num; linarith [hQ.2])
  unfold F at h'
  rwa [h1,h0,add_zero,← sub_div] at h'

theorem envelope_sum (p : Parameters) (A Q y : ℝ) :
    envelope p A Q y = 150*bell (y+5.59)/tail p (A+Q) + weight p A Q (-4.1) 0*bell y +
      ∑ i ∈ Finset.range 42, slab p A Q y i := by
  unfold envelope slab weight
  rw [add_div,add_div,Finset.sum_div,add_zero,show A+(-4.1)=A-4.1 by ring]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem prefix_bound (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    Packet.P p.source (Iic (a+q)) T (a+z) ≤ envelope p A Q y := by
  have h0 := remote_prefix ht p a q hw.remote hy hc
  have h1 := step_upper ht hp ha hq (by norm_num : (-4.1:ℝ) ≤ 0) hQ.1
    (c:=0) (fun x hx _ => hw.prior x (by linarith [hx.2])) hy (by linarith)
  rw [add_zero,sub_zero] at h1
  have h2 := slab_control ht hp ha hq hQ hw hy hc
  have hφ : 0 ≤ bell (y+5.59) := (phi_pos 0 _).le
  have h3 : tail p (A+Q) ≤ tail p (a+q) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h4 := (div_le_div_of_nonneg_right h0 (tpos p (a+q)).le).trans
    (div_le_div_of_nonneg_left (by positivity) (tpos p _) h3)
  rw [prefix_integral ht,envelope_sum,← piece_whole T p (by linarith : a+q ≤ a+Q)]
  unfold accum at h1 h2 h4
  rw [sub_div] at h1 h2
  linarith only [h1,h2,h4]

end Wits.Gaussian.V14.Geo
end
end
