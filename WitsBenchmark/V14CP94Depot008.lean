/- Toolchain port of an existing v14 module; statements unchanged. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.TightTab
public import WitsBenchmark.V14CP94Depot007_T
@[expose] public section

/- V14NewAtlasEntry30 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (i j : ℕ) := min 27 ((9199+(j+1)*(j+1)-(i-j)*(i-j))/400)

theorem upper_index {next : Bool} (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v) : k < ask i j := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hh := risk_max s j
  have hm := Nat.mul_le_mul (show i-j ≤ base i j by unfold base;omega)
    (show i-j ≤ base i j by unfold base;omega)
  unfold ask
  omega

theorem rectangle {next : Bool} (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v)
    (hx : ¬(93 ≤ j ∧ j+76 ≤ i)) : i ≤ 224 ∧ j ≤ 143 := by
  by_cases hl : 93 ≤ j
  · have hh : j ≤ 143 := signed_gate (d:=76) (g:=900) hn.gate hn.indices.2.1
      hn.indices.2.2.2.2.1 hk (by decide) (by decide) (by decide)
      (fun h => hx ⟨hl,h.1⟩)
    omega
  have hh := upper_index hk hn
  have hu := Nat.mul_le_mul (show j+1 ≤ 93 by omega) (show j+1 ≤ 93 by omega)
  unfold ask at hh
  by_cases hb : i ≤ 224
  · omega
  have hm := Nat.mul_le_mul (show 133 ≤ i-j by omega) (show 133 ≤ i-j by omega)
  omega

structure Mark where
  l : ℕ
  q : ℕ
  n : ℕ
  f : ℕ

def bottom (a i : ℕ) := max a ((577-i)/10)

def Valid (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin (a) ∧ 0 < t.q+t.n ∧
    Lift.Valid (origin (a)-w) (origin (a)+t.l) t.q t.n ∧
    t.f ≤ Aligned.score (t.q+t.n) (i+b)

def Meets (_a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (a b w _h i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid a b w i t) ∧
  ∀ u : Fin 78, let j := 66 + u.val
                (j < 93 ∨ i < j+76) → 0 < ask i j → ∃ t ∈ xs, Meets a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (Valid a b w i t) := by unfold Valid;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b w h i : ℕ) (xs : List Mark) : Decidable (Tested a b w h i xs) := by
  unfold Tested
  infer_instance

def Rows (a b w h lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested a b w h i xs

theorem add_rows {x : ℕ} (hl : Rows a b w h lo x) (hr : Rows a b w h (x+1) hi) :
    Rows a b w h lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested a b w h (lo+u.val) (f (lo+u.val))) :
    Rows a b w h lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

/-- the fast test of a row -/
def rowF (a b w i : Nat) (ms : List BW.Tab.M) : Bool := BW.force (raw% 400+10*a) fun O => BW.both (Nat.ble (Nat.succ w) O)
  (BW.Tab.cv (fun L z n => BW.Tab.lv O w L z n) BW.Tab.aT 409 (Nat.add i b) (fun fs => BW.all (fun u => BW.force (raw% 66+u) fun j => BW.Tab.imp (BW.Tab.orb (Nat.ble (Nat.succ j) 93) (Nat.ble (Nat.succ i) (raw% j+76))) (BW.force (BW.Tab.mn 27 (raw% (9199+(j+1)*(j+1)-(i-j)*(i-j))/400)) fun k => BW.Tab.imp (Nat.ble 1 k) (BW.Tab.ht i j k fs))) 0 78) ms [])
theorem rowF_ok (a b w i : ℕ) (ms : List BW.Tab.M) (hh : rowF a b w i ms = true) : ∃ xs, Tested a b w 0 i xs := by
  unfold rowF at hh; rw [BW.Debit.fe,BW.both_iff,BW.ble_iff] at hh
  obtain ⟨hw,h⟩ := hh
  obtain ⟨Q,hQ,h⟩ := BW.Tab.cv_ok BW.Tab.a_good ms [] (fun _ h => absurd h List.not_mem_nil) h
  refine ⟨Q.map fun t => ⟨t.1,t.2.1-t.2.2.1,t.2.2.1,t.2.2.2⟩,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h₁,h₂⟩ := hQ t ht
    obtain ⟨h₁,h₃,h₄⟩ := BW.Tab.lv_ok h₁
    refine ⟨hw,h₁,h₃,?_⟩
    show t.2.2.2 ≤ Aligned.score (t.2.1-t.2.2.1+t.2.2.1) (i+b)
    rw [h₄]; exact h₂
  · intro u
    have h := (BW.all_iff _ _ _).mp h u.val u.isLt
    rw [Nat.zero_add] at h
    rw [BW.Debit.fe,BW.Tab.imp_iff,BW.Tab.orb_iff,BW.ble_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.mn_eq,BW.Tab.imp_iff,BW.ble_iff] at h
    intro j hc h₀
    obtain ⟨t,ht,h₁,h₂⟩ := BW.Tab.ht_ok (h hc h₀)
    exact ⟨_,List.mem_map_of_mem ht,h₁,h₂⟩

theorem fast_rows (L : List (List BW.Tab.M)) (hh : BW.Tab.go (rowF a b w ) hi L lo = true) : Rows a b w h lo hi :=
  fun i h₁ h₂ => BW.Tab.go_ok (P := fun i => ∃ xs, Tested a b w h i xs) (rowF_ok a b w ) L lo hh i h₁ h₂



theorem accept {next : Bool} (hp : p.σ=5) (hs : a ≤ s)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hj : 66 ≤ j) (hk : k < 27) (ht : Rows a b w 0 101 224)
    (hn : Necessary p next s i j k m L β ξ e y v) : 93 ≤ j ∧ j+76 ≤ i := by
  by_contra hx
  obtain ⟨hu,hj'⟩ := rectangle hj hk hn hx
  obtain ⟨xs,hr,ht'⟩ := ht i hn.indices.2.1 hu
  have ht'' := ht' ⟨j-66,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  have hh := upper_index hk hn
  obtain ⟨t,htm,hl,hq⟩ := ht'' (by omega) (by omega)
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (Lift.mass hp hw hm hmass).trans (north hp hs hl hm')
  exact fine hb hM hz le_rfl (hq.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ he))) hh (fromCell hn)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
end
end

/- V14NewAtlasDense -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Calc
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j w z A B i l : ℕ} {m : ℝ}

def trial (z : ℕ) := (z:ℝ)/1000

theorem positive (hz : 0 < z) : 0 < trial z := by unfold trial;positivity

def Certified (i l z : ℕ) : Prop :=
  below (frac (1000+z) 1000 * hiM l * hiH i * fall i l) (Calc.k 25)

instance (i l z : ℕ) : Decidable (Certified i l z) := by
  unfold Certified below
  infer_instance

theorem reverse (hp : p.σ=5) (hi : 0 < i) (hl : i ≤ l) (h : Certified i l z) :
    (1000+(z:ℝ))/1000 < tail p (pt i) / tail p (pt l) := by
  have hh := below_val h
  rw [val_k,val_times,val_times,val_times,val_frac _ (by positivity),Nat.cast_add] at hh
  push_cast at hh
  have hd : difference l i = -difference i l := by unfold difference;ring
  have h₁ : (1000+(z:ℝ))/1000 * (tail p (pt l) / tail p (pt i)) < 1 := by
    rw [ratio_eq hp,hd,←mul_assoc,←mul_assoc,←mul_assoc]
    have H := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (high_mass hp (hi.trans_le hl))
        (by positivity : 0 ≤ (1000+(z:ℝ))/1000)) (high_rate hp hi)
        (positive_rate p _).le (mul_nonneg (by positivity) (nonneg _)))
      (fall_upper hl) (exp_pos _).le
      (mul_nonneg (mul_nonneg (by positivity) (nonneg _)) (nonneg _))
    linarith only [H,hh]
  rw [←mul_div_assoc,div_lt_iff₀ (tpos p _),one_mul] at h₁
  exact (lt_div_iff₀ (tpos p _)).2 h₁

theorem mass (hp : p.σ=5) (hw : w < origin s) (hm : (w:ℝ)/40 ≤ m)
    (hh : Certified (25*(origin s-w)) (25*(origin s+j)) z) :
    trial z ≤ floorProb p s j m := by
  have H := reverse hp (by omega) (by omega) hh
  have h₁ : pt (25*(origin s-w)) = centerLo s - (w:ℝ)/40 := by
    unfold pt centerLo
    rw [Nat.cast_mul,Nat.cast_sub hw.le,origin]
    push_cast
    ring
  have h₂ : pt (25*(origin s+j)) = centerLo s + node j := by
    unfold pt centerLo node origin
    push_cast
    ring
  rw [h₁,h₂] at H
  have hv := H.le.trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left hm _)) (tpos p _).le)
  unfold trial floorProb
  linarith only [hv]

variable {t b h k : ℕ} {β L ξ c y v : ℝ} {next : Bool}

def odds (z l t : ℕ) := z * ar (Sharp.tilt l t) / 1000
def share (z l t : ℕ) := odds z l t * unit / (unit+odds z l t)
theorem share_lower {P : ℝ} (h : val (odds z i t) ≤ P) :
    val (share z i t) ≤ P/(1+P) := by
  have hz := val_nonneg (odds z i t)
  have hp := hz.trans h
  refine le_trans ?_ (show val (odds z i t) / (1+val (odds z i t)) ≤ P/(1+P) from ?_)
  · have hm := lower_div (odds z i t*unit) (unit+odds z i t)
    rw [Nat.cast_add,Nat.cast_mul] at hm
    have hu := unit_pos
    unfold val share
    rw [show (1:ℝ)+odds z i t/(unit:ℝ) = (unit+odds z i t)/(unit:ℝ) by
      rw [add_div,div_self hu.ne'],div_div_div_cancel_right₀ hu.ne',
      div_le_div_iff₀ hu (by positivity)]
    exact hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]
def count (l : ℕ) := min 520 ((5*l-415)/2)
def ratio (z l t : ℕ) := adjusted (l-57) (share z (l-10) t) t
def piece (z l t : ℕ) :=
  let r := ratio z l t
  3989*ar ((t+1)^2)*r*r/(1000000*unit^2)
def score (z l : ℕ) := block (fun u => piece z l (80+u)) (count l)
def radius (z i b h : ℕ) := (narrowSpan i h)^2*score z (i+b)/(40000*unit)

theorem usable (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) :
    1.275 - baseP i β ≤ edge (80+count (i+b)) := by
  have h : 2*(80+count (i+b))+255 ≤ 5*(i+b) := by unfold count;omega
  have hx := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hx
  unfold edge baseP node
  push_cast
  linarith only [hw,hx]

theorem matched (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (odds z (i+b-10) t) ≤ baseOdds (trial z) (baseP i β+0.05) (edge t) := by
  have he : baseP i β+0.05 = (((i+b-10:ℕ):ℝ)+12)/40 := by
    rw [Nat.cast_sub (by omega)]
    unfold baseP node
    push_cast
    linarith only [hw]
  rw [baseOdds,edge,he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Sharp.tilt_bound (l:=i+b-10) (t:=t)) (positive hz).le)
  have hx := lower_div (z*ar (Sharp.tilt (i+b-10) t)) 1000
  rw [Nat.cast_mul] at hx
  push_cast at hx
  rw [trial,val,val,←mul_div_assoc,div_le_div_iff_of_pos_right unit_pos,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact hx

theorem single (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : 0 < t) :
    val (piece z (i+b) t) ≤
      rateRect (trial z) (baseP i β+0.05) (pressGap i β) t / 100 := by
  have hg : ((i+b-57:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    linarith only [hw]
  have hs := share_lower (matched (t:=t) hi hw hz)
  have h := relative (by omega : 0 < i+b-57) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z (i+b) t * ratio z (i+b) t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ Outer.Gap.tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem p94_69_sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

theorem price (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (score z (i+b)) ≤ debitRows (trial z) β i (count (i+b)) := by
  apply p94_69_sum_le (count (i+b)) (fun u => piece z (i+b) (80+u))
    (fun t => rateRect (trial z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro t _
  exact single hi hw hz (by omega)

theorem radius_le (hi : 101 ≤ i) (hj : j ≤ h) (hu : h ≤ 119) :
    floorV (radius z i b h) ≤ (gapFloor i j)^2 * val (score z (i+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((narrowSpan i h)^2 * score z (i+b)) (40000*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have hs : (narrowSpan i h:ℝ)/2000 ≤ gapFloor i j := by
    have hu' : (h:ℝ) ≤ 119 := by exact_mod_cast hu
    have hj' := Nat.cast_le (α:=ℝ) |>.mpr hj
    unfold narrowSpan gapFloor slopeEdge Saving.Near.rate node
    have h₃ : (j:ℝ)/40+0.025 ≤ 3 := by linarith only [hu',hj']
    rw [Nat.cast_sub (by omega),if_pos h₃]
    push_cast
    linarith only [hj']
  have hn := pow_le_pow_left₀ (by positivity) hs 2
  unfold floorV radius val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) (score z (i+b)))]

theorem reject (hw : β=(b:ℝ)/40) (hm : trial z ≤ floorProb p s j m) (hz : 0 < z)
    (hu : j ≤ 119) (hk : k < radius z i b j)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hi := hn.indices.2.1
  have hg := (radius_le (z:=z) (b:=b) hi le_rfl hu).trans
    (mul_le_mul_of_nonneg_left (price hi hw hz) (sq_nonneg _))
  have hx := (hn.pressure _ 1 _ hm (positive hz) (usable hi hw) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ radius z i b j := by exact_mod_cast (show k+1 ≤ radius z i b j from hk)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
end
end

/- V14NewAtlasWindow -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}

def ask (a i j : ℕ) : ℕ :=
  if i < j+82 ∨ spanGap i j < 1020 then 22 else
  if i < j+89 then 20 else
  if spanGap i j < 1040 then 19 else
  if i < j+96 ∨ 42 ≤ a then 18 else
  if spanGap i j < 1060 ∨ 36 ≤ a then 17 else 16

structure Mark where
  l : ℕ
  q : ℕ
  n : ℕ
  f : ℕ

def bottom (a i : ℕ) := max a ((577-i)/10)

def Valid (a b w i : ℕ) (t : Mark) : Prop :=
  w < origin (bottom a i) ∧ 0 < t.q+t.n ∧
    Lift.Valid (origin (bottom a i)-w) (origin (bottom a i)+t.l) t.q t.n ∧
    t.f ≤ Aligned.score (t.q+t.n) (i+b)

def Meets (a i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask a i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (a b w h i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid a b w i t) ∧
  ∀ u : Fin 24, let j := i-(76+u.val)
                h ≤ j → j ≤ 153 →
                2000*ask a i j+5*(i-j+1)^2 ≤ 4*j^2 ∨ ∃ t ∈ xs, Meets a i j t

instance (a b w i : ℕ) (t : Mark) : Decidable (Valid a b w i t) := by unfold Valid;infer_instance
instance (a i j : ℕ) (t : Mark) : Decidable (Meets a i j t) := by unfold Meets;infer_instance
instance (a b w h i : ℕ) (xs : List Mark) : Decidable (Tested a b w h i xs) := by
  unfold Tested
  infer_instance

def Rows (a b w h lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested a b w h i xs

theorem add_rows {x : ℕ} (hl : Rows a b w h lo x) (hr : Rows a b w h (x+1) hi) :
    Rows a b w h lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested a b w h (lo+u.val) (f (lo+u.val))) :
    Rows a b w h lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

def askF (a i j : Nat) : Nat := BW.force (raw% 5*i-(j+1)) fun s => BW.pick (BW.Tab.orb (Nat.ble (Nat.succ i) (raw% j+82)) (Nat.ble (Nat.succ s) 1020)) 22
  (BW.pick (Nat.ble (Nat.succ i) (raw% j+89)) 20 (BW.pick (Nat.ble (Nat.succ s) 1040) 19 (BW.pick (BW.Tab.orb (Nat.ble (Nat.succ i) (raw% j+96)) (Nat.ble 42 a)) 18
  (BW.pick (BW.Tab.orb (Nat.ble (Nat.succ s) 1060) (Nat.ble 36 a)) 17 16))))
theorem askF_eq (a i j : ℕ) : askF a i j = ask a i j := by
  unfold askF ask spanGap; rw [BW.Debit.fe]
  simp only [BW.Tab.pick_if,BW.Tab.orb_iff,BW.ble_iff,Nat.succ_le_iff,Nat.sub_eq,Nat.mul_eq,Nat.add_eq]

/-- the fast test of a row -/
def rowF (a b w h i : Nat) (ms : List BW.Tab.M) : Bool := BW.force (raw% 400+10*BW.Tab.mx a ((577-i)/10)) fun O => BW.both (Nat.ble (Nat.succ w) O)
  (BW.Tab.cv (fun L z n => BW.Tab.lv O w L z n) BW.Tab.aT 409 (Nat.add i b) (fun fs => BW.all (fun u => BW.force (raw% i-(76+u)) fun j => BW.Tab.imp (BW.both (Nat.ble h j) (Nat.ble j 153)) (BW.force (askF a i j) fun k => BW.Tab.orb (Nat.ble (raw% 2000*k+5*((i-j+1)*(i-j+1))) (raw% 4*(j*j))) (BW.Tab.ht i j k fs))) 0 24) ms [])
theorem rowF_ok (a b w h i : ℕ) (ms : List BW.Tab.M) (hh : rowF a b w h i ms = true) : ∃ xs, Tested a b w h i xs := by
  unfold rowF at hh; rw [BW.Debit.fe,BW.both_iff,BW.ble_iff] at hh
  obtain ⟨hw,h⟩ := hh
  have e : Nat.add 400 (Nat.mul 10 (BW.Tab.mx a (Nat.div (Nat.sub 577 i) 10))) = origin (bottom a i) := by
    rw [BW.Tab.mx_eq]; rfl
  rw [e] at hw h
  obtain ⟨Q,hQ,h⟩ := BW.Tab.cv_ok BW.Tab.a_good ms [] (fun _ h => absurd h List.not_mem_nil) h
  refine ⟨Q.map fun t => ⟨t.1,t.2.1-t.2.2.1,t.2.2.1,t.2.2.2⟩,?_,?_⟩
  · intro t' ht'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h₁,h₂⟩ := hQ t ht
    obtain ⟨h₁,h₃,h₄⟩ := BW.Tab.lv_ok h₁
    refine ⟨hw,h₁,h₃,?_⟩
    show t.2.2.2 ≤ Aligned.score (t.2.1-t.2.2.1+t.2.2.1) (i+b)
    rw [h₄]; exact h₂
  · intro u
    have h := (BW.all_iff _ _ _).mp h u.val u.isLt
    rw [Nat.zero_add] at h
    rw [BW.Debit.fe,BW.Tab.imp_iff,BW.both_iff,BW.ble_iff,BW.ble_iff,BW.Debit.fe,BW.Tab.orb_iff,BW.ble_iff,askF_eq] at h
    intro j h₁ h₂
    rcases h ⟨h₁,h₂⟩ with h | h
    · left; rw [Nat.pow_two,Nat.pow_two]; exact h
    · right
      obtain ⟨t,ht,h₁,h₂⟩ := BW.Tab.ht_ok h
      exact ⟨_,List.mem_map_of_mem ht,h₁,h₂⟩

theorem fast_rows (L : List (List BW.Tab.M)) (hh : BW.Tab.go (rowF a b w h) hi L lo = true) : Rows a b w h lo hi :=
  fun i h₁ h₂ => BW.Tab.go_ok (P := fun i => ∃ xs, Tested a b w h i xs) (rowF_ok a b w h) L lo hh i h₁ h₂

theorem demand (hp : p.σ=5) (hs : a ≤ s) (hg : 2838 ≤ 50*s+5*i)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hl : j+76 ≤ i) (hd : i < j+100) (hj : h ≤ j) (hu : j ≤ 153)
    (ht : ∃ xs, Tested a b w h i xs) (hn : Pressure p s i j k m β) :
    ask a i j ≤ k := by
  by_contra! hk
  obtain ⟨xs,hr,he⟩ := ht
  have hz := he ⟨i-j-76,by omega⟩
  simp only [Fin.val_mk,show i-(76+(i-j-76))=j by omega] at hz
  rcases hz hj hu with ht|⟨t,ht,hh,hq⟩
  · have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
        5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hn.gate.2.2
    rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
    have he' := Nat.cast_le (α:=ℤ) |>.mpr ht
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
        Nat.cast_sub (by omega : j ≤ i)] at he'
    push_cast at he'
    have hkc : (k:ℤ)+1 ≤ ask a i j := by omega
    linarith only [hh,he',hkc]
  obtain ⟨hw,hz,hmass,he'⟩ := hr t ht
  have hM := (Lift.mass hp hw hm hmass).trans
    (north hp (show bottom a i ≤ s by unfold bottom;omega) hh hm')
  exact fine hb hM hz le_rfl (hq.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ he'))) hk hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasRoute0 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private theorem p94_71_route32_5_218 : Rows 32 5 76 119 218 223 :=
  fast_rows [[(119,0,323)],[(120,0,328)],[(121,0,333)],[(122,0,337)],[(123,0,342)],[(124,1,346)]] (by decide +kernel)

private theorem p94_71_route32_5_224 : Rows 32 5 76 119 224 229 :=
  fast_rows [[(125,2,350)],[(126,1,352)],[(127,2,355)],[(128,2,358)],[(129,2,360)],[(130,2,363)]] (by decide +kernel)

private theorem p94_71_route32_5_230 : Rows 32 5 76 119 230 235 :=
  fast_rows [[(133,2,366),(131,2,365)],[(133,2,369),(141,2,370),(132,2,368)],[(133,2,372),(140,2,373)],[(134,2,375)],[(135,2,377)],[(136,2,379)]] (by decide +kernel)

private theorem p94_71_route32_5_236 : Rows 32 5 76 119 236 241 :=
  fast_rows [[(138,2,382),(137,1,381)],[(138,2,384)],[(139,2,387),(143,2,388)],[(140,2,390)],[(141,2,392)],[(142,2,394)]] (by decide +kernel)

private theorem p94_71_route32_5_242 : Rows 32 5 76 119 242 247 :=
  fast_rows [[(143,2,397)],[],[],[],[],[]] (by decide +kernel)

private theorem p94_71_route32_5_248 : Rows 32 5 76 119 248 252 :=
  fast_rows [[],[],[],[],[]] (by decide +kernel)

theorem route32_5 : Rows 32 5 76 119 218 252 :=
  (add_rows (add_rows p94_71_route32_5_218 (add_rows p94_71_route32_5_224 p94_71_route32_5_230)) (add_rows p94_71_route32_5_236 (add_rows p94_71_route32_5_242 p94_71_route32_5_248)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute1 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private theorem p94_72_route36_5_195 : Rows 36 5 76 119 195 200 :=
  fast_rows [[(119,0,215)],[(119,0,219)],[(119,0,224)],[(119,0,229)],[(119,0,234)],[(119,0,239)]] (by decide +kernel)

private theorem p94_72_route36_5_201 : Rows 36 5 76 119 201 206 :=
  fast_rows [[(119,0,244)],[(119,0,249)],[(119,0,253)],[(119,0,259)],[(119,0,264)],[(119,0,269)]] (by decide +kernel)

private theorem p94_72_route36_5_207 : Rows 36 5 76 119 207 212 :=
  fast_rows [[(119,0,274)],[(119,0,279)],[(119,0,284)],[(119,0,288)],[(119,0,293)],[(119,0,297)]] (by decide +kernel)

private theorem p94_72_route36_5_213 : Rows 36 5 76 119 213 218 :=
  fast_rows [[(119,0,301)],[(119,0,305)],[(119,0,309)],[(119,0,313)],[(119,0,318)],[(119,0,323)]] (by decide +kernel)

private theorem p94_72_route36_5_219 : Rows 36 5 76 119 219 224 :=
  fast_rows [[(120,0,328)],[(121,0,333)],[(122,0,337)],[(123,0,342)],[(124,0,346)],[(125,1,350)]] (by decide +kernel)

private theorem p94_72_route36_5_225 : Rows 36 5 76 119 225 230 :=
  fast_rows [[(126,1,352)],[(127,2,355)],[(128,1,358)],[(129,1,360)],[(130,1,363)],[(131,2,366)]] (by decide +kernel)

private theorem p94_72_route36_5_231 : Rows 36 5 76 119 231 236 :=
  fast_rows [[(133,2,370),(132,1,368)],[(133,2,373)],[(134,1,375)],[(135,1,377)],[(136,1,379)],[(137,1,382)]] (by decide +kernel)

private theorem p94_72_route36_5_237 : Rows 36 5 76 119 237 242 :=
  fast_rows [[(138,1,384)],[(139,1,388)],[(140,1,390)],[(141,1,392)],[(142,2,395)],[(143,2,398)]] (by decide +kernel)

private theorem p94_72_route36_5_243 : Rows 36 5 76 119 243 248 :=
  fast_rows [[(144,2,400)],[],[],[],[],[]] (by decide +kernel)

private theorem p94_72_route36_5_249 : Rows 36 5 76 119 249 252 :=
  fast_rows [[],[],[],[]] (by decide +kernel)

theorem route36_5 : Rows 36 5 76 119 195 252 :=
  (add_rows (add_rows (add_rows p94_72_route36_5_195 p94_72_route36_5_201) (add_rows p94_72_route36_5_207 (add_rows p94_72_route36_5_213 p94_72_route36_5_219))) (add_rows (add_rows p94_72_route36_5_225 p94_72_route36_5_231) (add_rows p94_72_route36_5_237 (add_rows p94_72_route36_5_243 p94_72_route36_5_249))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute2 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private theorem p94_73_route32_7_218 : Rows 32 7 108 119 218 223 :=
  fast_rows [[(119,0,333)],[(120,0,337)],[(121,0,342)],[(122,0,346)],[(123,0,350)],[(124,0,352)]] (by decide +kernel)

private theorem p94_73_route32_7_224 : Rows 32 7 108 119 224 229 :=
  fast_rows [[(125,0,355)],[(126,0,358)],[(127,0,360)],[(128,0,363),(138,2,364)],[(129,0,366)],[(130,0,370)]] (by decide +kernel)

private theorem p94_73_route32_7_230 : Rows 32 7 108 119 230 235 :=
  fast_rows [[(131,3,374)],[(132,1,376)],[(133,0,377),(140,3,378)],[(134,0,379)],[(135,0,382)],[(136,1,385)]] (by decide +kernel)

private theorem p94_73_route32_7_236 : Rows 32 7 108 119 236 241 :=
  fast_rows [[(140,3,389),(137,0,387)],[(138,1,391)],[(139,1,393)],[(140,0,395)],[(141,0,398)],[(142,0,400)]] (by decide +kernel)

private theorem p94_73_route32_7_242 : Rows 32 7 108 119 242 247 :=
  fast_rows [[(143,1,403)],[],[],[],[],[]] (by decide +kernel)

private theorem p94_73_route32_7_248 : Rows 32 7 108 119 248 252 :=
  fast_rows [[],[],[],[],[]] (by decide +kernel)

theorem route32_7 : Rows 32 7 108 119 218 252 :=
  (add_rows (add_rows p94_73_route32_7_218 (add_rows p94_73_route32_7_224 p94_73_route32_7_230)) (add_rows p94_73_route32_7_236 (add_rows p94_73_route32_7_242 p94_73_route32_7_248)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute3 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private theorem p94_74_route36_7_195 : Rows 36 7 108 119 195 200 :=
  fast_rows [[(119,0,224)],[(119,0,229)],[(119,0,234)],[(119,0,239)],[(119,0,244)],[(119,0,249)]] (by decide +kernel)

private theorem p94_74_route36_7_201 : Rows 36 7 108 119 201 206 :=
  fast_rows [[(119,0,254)],[(119,0,259)],[(119,0,264)],[(119,0,269)],[(119,0,274)],[(119,0,279)]] (by decide +kernel)

private theorem p94_74_route36_7_207 : Rows 36 7 108 119 207 212 :=
  fast_rows [[(119,0,284)],[(119,0,288)],[(119,0,293)],[(119,0,297)],[(119,0,301)],[(119,0,305)]] (by decide +kernel)

private theorem p94_74_route36_7_213 : Rows 36 7 108 119 213 218 :=
  fast_rows [[(119,0,309)],[(119,0,314)],[(119,0,318)],[(119,0,323)],[(119,0,328)],[(119,0,333)]] (by decide +kernel)

private theorem p94_74_route36_7_219 : Rows 36 7 108 119 219 224 :=
  fast_rows [[(120,0,337)],[(121,0,342)],[(122,0,346)],[(123,0,350)],[(124,0,352)],[(125,0,355)]] (by decide +kernel)

private theorem p94_74_route36_7_225 : Rows 36 7 108 119 225 230 :=
  fast_rows [[(126,0,358)],[(127,0,360)],[(128,0,363),(138,2,364)],[(129,0,366)],[(130,0,370)],[(131,1,374)]] (by decide +kernel)

private theorem p94_74_route36_7_231 : Rows 36 7 108 119 231 236 :=
  fast_rows [[(132,0,376)],[(134,3,378),(133,0,377)],[(134,0,379)],[(135,0,382)],[(136,0,385)],[(137,2,389)]] (by decide +kernel)

private theorem p94_74_route36_7_237 : Rows 36 7 108 119 237 242 :=
  fast_rows [[(138,0,391)],[(139,0,393)],[(140,0,395)],[(141,0,398)],[(142,0,401)],[(143,0,403)]] (by decide +kernel)

private theorem p94_74_route36_7_243 : Rows 36 7 108 119 243 248 :=
  fast_rows [[(144,0,405)],[],[],[],[],[]] (by decide +kernel)

private theorem p94_74_route36_7_249 : Rows 36 7 108 119 249 252 :=
  fast_rows [[],[],[],[]] (by decide +kernel)

theorem route36_7 : Rows 36 7 108 119 195 252 :=
  (add_rows (add_rows (add_rows p94_74_route36_7_195 p94_74_route36_7_201) (add_rows p94_74_route36_7_207 (add_rows p94_74_route36_7_213 p94_74_route36_7_219))) (add_rows (add_rows p94_74_route36_7_225 p94_74_route36_7_231) (add_rows p94_74_route36_7_237 (add_rows p94_74_route36_7_243 p94_74_route36_7_249))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute4 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private theorem p94_75_route32_10_218 : Rows 32 10 146 119 218 223 :=
  fast_rows [[(119,0,346)],[(120,0,350)],[(121,0,352)],[(122,0,355)],[(123,0,358)],[(124,0,360),(138,3,361)]] (by decide +kernel)

private theorem p94_75_route32_10_224 : Rows 32 10 146 119 224 229 :=
  fast_rows [[(125,0,364)],[(131,3,367),(126,0,366)],[(127,0,370),(138,3,371)],[(128,0,374)],[(129,0,376)],[(130,0,378)]] (by decide +kernel)

private theorem p94_75_route32_10_230 : Rows 32 10 146 119 230 235 :=
  fast_rows [[(131,3,380)],[(134,3,383),(132,0,382)],[(133,0,385),(140,3,386)],[(134,0,389)],[(135,0,391)],[(136,0,393)]] (by decide +kernel)

private theorem p94_75_route32_10_236 : Rows 32 10 146 119 236 241 :=
  fast_rows [[(138,3,396),(137,0,395)],[(138,0,399)],[(139,0,401),(143,3,402)],[(140,0,403)],[(141,0,405)],[(142,0,406)]] (by decide +kernel)

private theorem p94_75_route32_10_242 : Rows 32 10 146 119 242 247 :=
  fast_rows [[(143,3,407)],[],[],[],[],[]] (by decide +kernel)

private theorem p94_75_route32_10_248 : Rows 32 10 146 119 248 252 :=
  fast_rows [[],[],[],[],[]] (by decide +kernel)

theorem route32_10 : Rows 32 10 146 119 218 252 :=
  (add_rows (add_rows p94_75_route32_10_218 (add_rows p94_75_route32_10_224 p94_75_route32_10_230)) (add_rows p94_75_route32_10_236 (add_rows p94_75_route32_10_242 p94_75_route32_10_248)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute5 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private theorem p94_76_route36_10_195 : Rows 36 10 146 119 195 200 :=
  fast_rows [[(119,0,239)],[(119,0,244)],[(119,0,249)],[(119,0,254)],[(119,0,259)],[(119,0,264)]] (by decide +kernel)

private theorem p94_76_route36_10_201 : Rows 36 10 146 119 201 206 :=
  fast_rows [[(119,0,269)],[(119,0,274)],[(119,0,279)],[(119,0,284)],[(119,0,288)],[(119,0,293)]] (by decide +kernel)

private theorem p94_76_route36_10_207 : Rows 36 10 146 119 207 212 :=
  fast_rows [[(119,0,297)],[(119,0,301)],[(119,0,305)],[(119,0,310)],[(119,0,314)],[(119,0,319)]] (by decide +kernel)

private theorem p94_76_route36_10_213 : Rows 36 10 146 119 213 218 :=
  fast_rows [[(119,0,323)],[(119,0,328)],[(119,0,333)],[(119,0,337)],[(119,0,342)],[(119,0,346)]] (by decide +kernel)

private theorem p94_76_route36_10_219 : Rows 36 10 146 119 219 224 :=
  fast_rows [[(120,0,350)],[(121,0,352)],[(122,0,355)],[(123,0,358)],[(124,0,360),(138,2,361)],[(125,0,364)]] (by decide +kernel)

private theorem p94_76_route36_10_225 : Rows 36 10 146 119 225 230 :=
  fast_rows [[(128,3,367),(126,0,366)],[(127,0,370),(138,2,371)],[(128,0,374)],[(129,0,376)],[(130,0,378)],[(131,1,380)]] (by decide +kernel)

private theorem p94_76_route36_10_231 : Rows 36 10 146 119 231 236 :=
  fast_rows [[(132,2,383)],[(133,3,386)],[(134,0,389)],[(135,0,391)],[(136,0,393)],[(137,2,396)]] (by decide +kernel)

private theorem p94_76_route36_10_237 : Rows 36 10 146 119 237 242 :=
  fast_rows [[(138,0,399)],[(139,2,402)],[(140,0,403)],[(141,0,405)],[(142,0,406)],[(143,1,407)]] (by decide +kernel)

private theorem p94_76_route36_10_243 : Rows 36 10 146 119 243 248 :=
  fast_rows [[(144,2,408)],[],[],[],[],[]] (by decide +kernel)

private theorem p94_76_route36_10_249 : Rows 36 10 146 119 249 252 :=
  fast_rows [[],[],[],[]] (by decide +kernel)

theorem route36_10 : Rows 36 10 146 119 195 252 :=
  (add_rows (add_rows (add_rows p94_76_route36_10_195 p94_76_route36_10_201) (add_rows p94_76_route36_10_207 (add_rows p94_76_route36_10_213 p94_76_route36_10_219))) (add_rows (add_rows p94_76_route36_10_225 p94_76_route36_10_231) (add_rows p94_76_route36_10_237 (add_rows p94_76_route36_10_243 p94_76_route36_10_249))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute6 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private theorem p94_77_route40_6_200 : Rows 40 6 76 124 200 205 :=
  fast_rows [[(124,0,244)],[(124,0,249)],[(124,0,253)],[(124,0,259)],[(124,0,264)],[(124,0,269)]] (by decide +kernel)

private theorem p94_77_route40_6_206 : Rows 40 6 76 124 206 211 :=
  fast_rows [[(124,0,274)],[(124,0,279)],[(124,0,284)],[(124,0,288)],[(124,0,293)],[(124,0,297)]] (by decide +kernel)

private theorem p94_77_route40_6_212 : Rows 40 6 76 124 212 217 :=
  fast_rows [[(124,0,301)],[(124,0,305)],[(124,0,309)],[(124,0,313)],[(124,0,318)],[(124,0,323)]] (by decide +kernel)

private theorem p94_77_route40_6_218 : Rows 40 6 76 124 218 223 :=
  fast_rows [[(124,0,328)],[(124,0,333)],[(124,0,337)],[(124,0,342)],[(124,0,346)],[(124,0,350)]] (by decide +kernel)

private theorem p94_77_route40_6_224 : Rows 40 6 76 124 224 229 :=
  fast_rows [[(125,0,352)],[(126,0,355)],[(127,0,358)],[(128,0,360)],[(129,0,363)],[(130,0,366)]] (by decide +kernel)

private theorem p94_77_route40_6_230 : Rows 40 6 76 124 230 235 :=
  fast_rows [[(131,1,370)],[(132,0,373),(143,2,374)],[(137,2,376),(133,0,375)],[(134,0,377)],[(135,0,379)],[(136,0,382)]] (by decide +kernel)

private theorem p94_77_route40_6_236 : Rows 40 6 76 124 236 241 :=
  fast_rows [[(137,2,385)],[(138,0,388)],[(139,0,390),(143,2,391)],[(140,0,392)],[(141,0,395)],[(142,0,398)]] (by decide +kernel)

private theorem p94_77_route40_6_242 : Rows 40 6 76 124 242 247 :=
  fast_rows [[(143,2,401)],[(144,2,403)],[],[],[],[]] (by decide +kernel)

private theorem p94_77_route40_6_248 : Rows 40 6 76 124 248 252 :=
  fast_rows [[],[],[],[],[]] (by decide +kernel)

theorem route40_6 : Rows 40 6 76 124 200 252 :=
  (add_rows (add_rows (add_rows p94_77_route40_6_200 p94_77_route40_6_206) (add_rows p94_77_route40_6_212 p94_77_route40_6_218)) (add_rows (add_rows p94_77_route40_6_224 p94_77_route40_6_230) (add_rows p94_77_route40_6_236 (add_rows p94_77_route40_6_242 p94_77_route40_6_248))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewAtlasRoute7 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
set_option maxHeartbeats 380000000
set_option maxRecDepth 58000
set_option Elab.async false

private theorem p94_78_route42_6_200 : Rows 42 6 76 124 200 205 :=
  fast_rows [[(124,0,244)],[(124,0,249)],[(124,0,253)],[(124,0,259)],[(124,0,264)],[(124,0,269)]] (by decide +kernel)

private theorem p94_78_route42_6_206 : Rows 42 6 76 124 206 211 :=
  fast_rows [[(124,0,274)],[(124,0,279)],[(124,0,284)],[(124,0,288)],[(124,0,293)],[(124,0,297)]] (by decide +kernel)

private theorem p94_78_route42_6_212 : Rows 42 6 76 124 212 217 :=
  fast_rows [[(124,0,301)],[(124,0,305)],[(124,0,309)],[(124,0,313)],[(124,0,318)],[(124,0,323)]] (by decide +kernel)

private theorem p94_78_route42_6_218 : Rows 42 6 76 124 218 223 :=
  fast_rows [[(124,0,328)],[(124,0,333)],[(124,0,337)],[(124,0,342)],[(124,0,346)],[(124,0,350)]] (by decide +kernel)

private theorem p94_78_route42_6_224 : Rows 42 6 76 124 224 229 :=
  fast_rows [[(125,0,352)],[(126,0,355)],[(127,0,358)],[(128,0,360)],[(129,0,363)],[(130,0,366)]] (by decide +kernel)

private theorem p94_78_route42_6_230 : Rows 42 6 76 124 230 235 :=
  fast_rows [[(131,0,370)],[(132,0,373),(143,1,374)],[(133,2,376)],[(134,0,377)],[(135,0,379)],[(136,0,382)]] (by decide +kernel)

private theorem p94_78_route42_6_236 : Rows 42 6 76 124 236 241 :=
  fast_rows [[(137,1,385)],[(138,0,388)],[(139,2,391)],[(140,1,393)],[(141,0,395)],[(142,2,399)]] (by decide +kernel)

private theorem p94_78_route42_6_242 : Rows 42 6 76 124 242 247 :=
  fast_rows [[(143,1,401)],[(144,2,404)],[(145,2,405)],[(146,2,406)],[],[]] (by decide +kernel)

private theorem p94_78_route42_6_248 : Rows 42 6 76 124 248 252 :=
  fast_rows [[],[],[],[],[]] (by decide +kernel)

theorem route42_6 : Rows 42 6 76 124 200 252 :=
  (add_rows (add_rows (add_rows p94_78_route42_6_200 p94_78_route42_6_206) (add_rows p94_78_route42_6_212 p94_78_route42_6_218)) (add_rows (add_rows p94_78_route42_6_224 p94_78_route42_6_230) (add_rows p94_78_route42_6_236 (add_rows p94_78_route42_6_242 p94_78_route42_6_248))))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end

/- V14NewRapidRayD000 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_79_cost0_157 : Range (Verified 0) 157 158 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_158 : Range (Verified 0) 158 159 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_159 : Range (Verified 0) 159 160 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_160 : Range (Verified 0) 160 161 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_161 : Range (Verified 0) 161 162 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_162 : Range (Verified 0) 162 163 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_163 : Range (Verified 0) 163 165 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_165 : Range (Verified 0) 165 167 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_167 : Range (Verified 0) 167 169 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_169 : Range (Verified 0) 169 171 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_171 : Range (Verified 0) 171 173 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_173 : Range (Verified 0) 173 175 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_175 : Range (Verified 0) 175 177 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_177 : Range (Verified 0) 177 179 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_179 : Range (Verified 0) 179 181 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_79_cost0_181 : Range (Verified 0) 181 182 :=
  BW.Ray.verified (by decide +kernel)
theorem full0 : Full 0 := fromRange (appendRange (appendRange (appendRange (appendRange p94_79_cost0_157 p94_79_cost0_158) (appendRange p94_79_cost0_159 p94_79_cost0_160)) (appendRange (appendRange p94_79_cost0_161 p94_79_cost0_162) (appendRange p94_79_cost0_163 p94_79_cost0_165))) (appendRange (appendRange (appendRange p94_79_cost0_167 p94_79_cost0_169) (appendRange p94_79_cost0_171 p94_79_cost0_173)) (appendRange (appendRange p94_79_cost0_175 p94_79_cost0_177) (appendRange p94_79_cost0_179 p94_79_cost0_181)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD001 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_80_cost1_157 : Range (Verified 1) 157 158 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_158 : Range (Verified 1) 158 159 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_159 : Range (Verified 1) 159 160 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_160 : Range (Verified 1) 160 161 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_161 : Range (Verified 1) 161 162 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_162 : Range (Verified 1) 162 163 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_163 : Range (Verified 1) 163 165 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_165 : Range (Verified 1) 165 167 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_167 : Range (Verified 1) 167 169 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_169 : Range (Verified 1) 169 171 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_171 : Range (Verified 1) 171 173 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_173 : Range (Verified 1) 173 175 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_175 : Range (Verified 1) 175 177 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_177 : Range (Verified 1) 177 179 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_80_cost1_179 : Range (Verified 1) 179 181 :=
  BW.Ray.verified (by decide +kernel)
theorem full1 : Full 1 := fromRange (appendRange (appendRange (appendRange p94_80_cost1_157 (appendRange p94_80_cost1_158 p94_80_cost1_159)) (appendRange (appendRange p94_80_cost1_160 p94_80_cost1_161) (appendRange p94_80_cost1_162 p94_80_cost1_163))) (appendRange (appendRange (appendRange p94_80_cost1_165 p94_80_cost1_167) (appendRange p94_80_cost1_169 p94_80_cost1_171)) (appendRange (appendRange p94_80_cost1_173 p94_80_cost1_175) (appendRange p94_80_cost1_177 p94_80_cost1_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD002 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_81_cost2_157 : Range (Verified 2) 157 158 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_158 : Range (Verified 2) 158 159 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_159 : Range (Verified 2) 159 160 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_160 : Range (Verified 2) 160 161 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_161 : Range (Verified 2) 161 162 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_162 : Range (Verified 2) 162 163 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_163 : Range (Verified 2) 163 165 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_165 : Range (Verified 2) 165 167 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_167 : Range (Verified 2) 167 169 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_169 : Range (Verified 2) 169 171 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_171 : Range (Verified 2) 171 173 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_173 : Range (Verified 2) 173 175 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_175 : Range (Verified 2) 175 177 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_177 : Range (Verified 2) 177 179 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_81_cost2_179 : Range (Verified 2) 179 181 :=
  BW.Ray.verified (by decide +kernel)
theorem full2 : Full 2 := fromRange (appendRange (appendRange (appendRange p94_81_cost2_157 (appendRange p94_81_cost2_158 p94_81_cost2_159)) (appendRange (appendRange p94_81_cost2_160 p94_81_cost2_161) (appendRange p94_81_cost2_162 p94_81_cost2_163))) (appendRange (appendRange (appendRange p94_81_cost2_165 p94_81_cost2_167) (appendRange p94_81_cost2_169 p94_81_cost2_171)) (appendRange (appendRange p94_81_cost2_173 p94_81_cost2_175) (appendRange p94_81_cost2_177 p94_81_cost2_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD003 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_82_cost3_157 : Range (Verified 3) 157 158 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_158 : Range (Verified 3) 158 159 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_159 : Range (Verified 3) 159 160 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_160 : Range (Verified 3) 160 161 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_161 : Range (Verified 3) 161 162 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_162 : Range (Verified 3) 162 163 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_163 : Range (Verified 3) 163 165 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_165 : Range (Verified 3) 165 167 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_167 : Range (Verified 3) 167 169 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_169 : Range (Verified 3) 169 171 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_171 : Range (Verified 3) 171 173 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_173 : Range (Verified 3) 173 175 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_175 : Range (Verified 3) 175 177 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_177 : Range (Verified 3) 177 179 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_82_cost3_179 : Range (Verified 3) 179 180 :=
  BW.Ray.verified (by decide +kernel)
theorem full3 : Full 3 := fromRange (appendRange (appendRange (appendRange p94_82_cost3_157 (appendRange p94_82_cost3_158 p94_82_cost3_159)) (appendRange (appendRange p94_82_cost3_160 p94_82_cost3_161) (appendRange p94_82_cost3_162 p94_82_cost3_163))) (appendRange (appendRange (appendRange p94_82_cost3_165 p94_82_cost3_167) (appendRange p94_82_cost3_169 p94_82_cost3_171)) (appendRange (appendRange p94_82_cost3_173 p94_82_cost3_175) (appendRange p94_82_cost3_177 p94_82_cost3_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD004 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_83_cost4_157 : Range (Verified 4) 157 158 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_158 : Range (Verified 4) 158 159 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_159 : Range (Verified 4) 159 160 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_160 : Range (Verified 4) 160 161 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_161 : Range (Verified 4) 161 162 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_162 : Range (Verified 4) 162 163 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_163 : Range (Verified 4) 163 165 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_165 : Range (Verified 4) 165 167 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_167 : Range (Verified 4) 167 169 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_169 : Range (Verified 4) 169 171 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_171 : Range (Verified 4) 171 173 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_173 : Range (Verified 4) 173 175 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_175 : Range (Verified 4) 175 177 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_177 : Range (Verified 4) 177 179 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_83_cost4_179 : Range (Verified 4) 179 180 :=
  BW.Ray.verified (by decide +kernel)
theorem full4 : Full 4 := fromRange (appendRange (appendRange (appendRange p94_83_cost4_157 (appendRange p94_83_cost4_158 p94_83_cost4_159)) (appendRange (appendRange p94_83_cost4_160 p94_83_cost4_161) (appendRange p94_83_cost4_162 p94_83_cost4_163))) (appendRange (appendRange (appendRange p94_83_cost4_165 p94_83_cost4_167) (appendRange p94_83_cost4_169 p94_83_cost4_171)) (appendRange (appendRange p94_83_cost4_173 p94_83_cost4_175) (appendRange p94_83_cost4_177 p94_83_cost4_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD005 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_84_cost5_156 : Range (Verified 5) 156 157 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_157 : Range (Verified 5) 157 158 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_158 : Range (Verified 5) 158 159 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_159 : Range (Verified 5) 159 160 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_160 : Range (Verified 5) 160 161 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_161 : Range (Verified 5) 161 162 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_162 : Range (Verified 5) 162 163 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_163 : Range (Verified 5) 163 165 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_165 : Range (Verified 5) 165 167 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_167 : Range (Verified 5) 167 169 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_169 : Range (Verified 5) 169 171 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_171 : Range (Verified 5) 171 173 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_173 : Range (Verified 5) 173 175 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_175 : Range (Verified 5) 175 177 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_177 : Range (Verified 5) 177 179 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_84_cost5_179 : Range (Verified 5) 179 180 :=
  BW.Ray.verified (by decide +kernel)
theorem full5 : Full 5 := fromRange (appendRange (appendRange (appendRange (appendRange p94_84_cost5_156 p94_84_cost5_157) (appendRange p94_84_cost5_158 p94_84_cost5_159)) (appendRange (appendRange p94_84_cost5_160 p94_84_cost5_161) (appendRange p94_84_cost5_162 p94_84_cost5_163))) (appendRange (appendRange (appendRange p94_84_cost5_165 p94_84_cost5_167) (appendRange p94_84_cost5_169 p94_84_cost5_171)) (appendRange (appendRange p94_84_cost5_173 p94_84_cost5_175) (appendRange p94_84_cost5_177 p94_84_cost5_179)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD006 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_85_cost6_156 : Range (Verified 6) 156 157 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_157 : Range (Verified 6) 157 158 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_158 : Range (Verified 6) 158 159 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_159 : Range (Verified 6) 159 160 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_160 : Range (Verified 6) 160 161 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_161 : Range (Verified 6) 161 162 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_162 : Range (Verified 6) 162 163 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_163 : Range (Verified 6) 163 165 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_165 : Range (Verified 6) 165 167 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_167 : Range (Verified 6) 167 169 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_169 : Range (Verified 6) 169 171 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_171 : Range (Verified 6) 171 173 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_173 : Range (Verified 6) 173 175 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_175 : Range (Verified 6) 175 177 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_85_cost6_177 : Range (Verified 6) 177 179 :=
  BW.Ray.verified (by decide +kernel)
theorem full6 : Full 6 := fromRange (appendRange (appendRange (appendRange p94_85_cost6_156 (appendRange p94_85_cost6_157 p94_85_cost6_158)) (appendRange (appendRange p94_85_cost6_159 p94_85_cost6_160) (appendRange p94_85_cost6_161 p94_85_cost6_162))) (appendRange (appendRange (appendRange p94_85_cost6_163 p94_85_cost6_165) (appendRange p94_85_cost6_167 p94_85_cost6_169)) (appendRange (appendRange p94_85_cost6_171 p94_85_cost6_173) (appendRange p94_85_cost6_175 p94_85_cost6_177)))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD007 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_86_cost7_150 : Range (Verified 7) 150 151 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_151 : Range (Verified 7) 151 152 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_152 : Range (Verified 7) 152 153 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_153 : Range (Verified 7) 153 154 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_154 : Range (Verified 7) 154 155 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_155 : Range (Verified 7) 155 156 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_156 : Range (Verified 7) 156 157 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_157 : Range (Verified 7) 157 158 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_158 : Range (Verified 7) 158 159 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_159 : Range (Verified 7) 159 160 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_160 : Range (Verified 7) 160 161 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_161 : Range (Verified 7) 161 162 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_162 : Range (Verified 7) 162 163 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_163 : Range (Verified 7) 163 165 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_165 : Range (Verified 7) 165 167 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_167 : Range (Verified 7) 167 169 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_169 : Range (Verified 7) 169 171 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_171 : Range (Verified 7) 171 173 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_173 : Range (Verified 7) 173 175 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_175 : Range (Verified 7) 175 177 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_86_cost7_177 : Range (Verified 7) 177 179 :=
  BW.Ray.verified (by decide +kernel)
theorem full7 : Full 7 := fromRange (appendRange (appendRange (appendRange (appendRange p94_86_cost7_150 p94_86_cost7_151) (appendRange p94_86_cost7_152 (appendRange p94_86_cost7_153 p94_86_cost7_154))) (appendRange (appendRange p94_86_cost7_155 p94_86_cost7_156) (appendRange p94_86_cost7_157 (appendRange p94_86_cost7_158 p94_86_cost7_159)))) (appendRange (appendRange (appendRange p94_86_cost7_160 p94_86_cost7_161) (appendRange p94_86_cost7_162 (appendRange p94_86_cost7_163 p94_86_cost7_165))) (appendRange (appendRange p94_86_cost7_167 (appendRange p94_86_cost7_169 p94_86_cost7_171)) (appendRange p94_86_cost7_173 (appendRange p94_86_cost7_175 p94_86_cost7_177))))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD008 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_87_cost8_162 : Range (Verified 8) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost8_164 : Range (Verified 8) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost8_166 : Range (Verified 8) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost8_168 : Range (Verified 8) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost8_170 : Range (Verified 8) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost8_172 : Range (Verified 8) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost8_174 : Range (Verified 8) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost8_176 : Range (Verified 8) 176 178 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost8_178 : Range (Verified 8) 178 179 :=
  BW.Ray.verified (by decide +kernel)
theorem full8 : Full 8 := fromRange (appendRange (appendRange (appendRange p94_87_cost8_162 p94_87_cost8_164) (appendRange p94_87_cost8_166 p94_87_cost8_168)) (appendRange (appendRange p94_87_cost8_170 p94_87_cost8_172) (appendRange p94_87_cost8_174 (appendRange p94_87_cost8_176 p94_87_cost8_178)))) (by decide) (by decide)

private theorem p94_87_cost9_162 : Range (Verified 9) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost9_164 : Range (Verified 9) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost9_166 : Range (Verified 9) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost9_168 : Range (Verified 9) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost9_170 : Range (Verified 9) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost9_172 : Range (Verified 9) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost9_174 : Range (Verified 9) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost9_176 : Range (Verified 9) 176 178 :=
  BW.Ray.verified (by decide +kernel)
theorem full9 : Full 9 := fromRange (appendRange (appendRange (appendRange p94_87_cost9_162 p94_87_cost9_164) (appendRange p94_87_cost9_166 p94_87_cost9_168)) (appendRange (appendRange p94_87_cost9_170 p94_87_cost9_172) (appendRange p94_87_cost9_174 p94_87_cost9_176))) (by decide) (by decide)

private theorem p94_87_cost10_162 : Range (Verified 10) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost10_164 : Range (Verified 10) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost10_166 : Range (Verified 10) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost10_168 : Range (Verified 10) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost10_170 : Range (Verified 10) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost10_172 : Range (Verified 10) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost10_174 : Range (Verified 10) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost10_176 : Range (Verified 10) 176 178 :=
  BW.Ray.verified (by decide +kernel)
theorem full10 : Full 10 := fromRange (appendRange (appendRange (appendRange p94_87_cost10_162 p94_87_cost10_164) (appendRange p94_87_cost10_166 p94_87_cost10_168)) (appendRange (appendRange p94_87_cost10_170 p94_87_cost10_172) (appendRange p94_87_cost10_174 p94_87_cost10_176))) (by decide) (by decide)

private theorem p94_87_cost11_162 : Range (Verified 11) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost11_164 : Range (Verified 11) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost11_166 : Range (Verified 11) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost11_168 : Range (Verified 11) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost11_170 : Range (Verified 11) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost11_172 : Range (Verified 11) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost11_174 : Range (Verified 11) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_87_cost11_176 : Range (Verified 11) 176 178 :=
  BW.Ray.verified (by decide +kernel)
theorem full11 : Full 11 := fromRange (appendRange (appendRange (appendRange p94_87_cost11_162 p94_87_cost11_164) (appendRange p94_87_cost11_166 p94_87_cost11_168)) (appendRange (appendRange p94_87_cost11_170 p94_87_cost11_172) (appendRange p94_87_cost11_174 p94_87_cost11_176))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD012 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_88_cost12_162 : Range (Verified 12) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost12_164 : Range (Verified 12) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost12_166 : Range (Verified 12) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost12_168 : Range (Verified 12) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost12_170 : Range (Verified 12) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost12_172 : Range (Verified 12) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost12_174 : Range (Verified 12) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost12_176 : Range (Verified 12) 176 178 :=
  BW.Ray.verified (by decide +kernel)
theorem full12 : Full 12 := fromRange (appendRange (appendRange (appendRange p94_88_cost12_162 p94_88_cost12_164) (appendRange p94_88_cost12_166 p94_88_cost12_168)) (appendRange (appendRange p94_88_cost12_170 p94_88_cost12_172) (appendRange p94_88_cost12_174 p94_88_cost12_176))) (by decide) (by decide)

private theorem p94_88_cost13_162 : Range (Verified 13) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost13_164 : Range (Verified 13) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost13_166 : Range (Verified 13) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost13_168 : Range (Verified 13) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost13_170 : Range (Verified 13) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost13_172 : Range (Verified 13) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost13_174 : Range (Verified 13) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost13_176 : Range (Verified 13) 176 178 :=
  BW.Ray.verified (by decide +kernel)
theorem full13 : Full 13 := fromRange (appendRange (appendRange (appendRange p94_88_cost13_162 p94_88_cost13_164) (appendRange p94_88_cost13_166 p94_88_cost13_168)) (appendRange (appendRange p94_88_cost13_170 p94_88_cost13_172) (appendRange p94_88_cost13_174 p94_88_cost13_176))) (by decide) (by decide)

private theorem p94_88_cost14_162 : Range (Verified 14) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost14_164 : Range (Verified 14) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost14_166 : Range (Verified 14) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost14_168 : Range (Verified 14) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost14_170 : Range (Verified 14) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost14_172 : Range (Verified 14) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost14_174 : Range (Verified 14) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost14_176 : Range (Verified 14) 176 177 :=
  BW.Ray.verified (by decide +kernel)
theorem full14 : Full 14 := fromRange (appendRange (appendRange (appendRange p94_88_cost14_162 p94_88_cost14_164) (appendRange p94_88_cost14_166 p94_88_cost14_168)) (appendRange (appendRange p94_88_cost14_170 p94_88_cost14_172) (appendRange p94_88_cost14_174 p94_88_cost14_176))) (by decide) (by decide)

private theorem p94_88_cost15_162 : Range (Verified 15) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost15_164 : Range (Verified 15) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost15_166 : Range (Verified 15) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost15_168 : Range (Verified 15) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost15_170 : Range (Verified 15) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost15_172 : Range (Verified 15) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost15_174 : Range (Verified 15) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_88_cost15_176 : Range (Verified 15) 176 177 :=
  BW.Ray.verified (by decide +kernel)
theorem full15 : Full 15 := fromRange (appendRange (appendRange (appendRange p94_88_cost15_162 p94_88_cost15_164) (appendRange p94_88_cost15_166 p94_88_cost15_168)) (appendRange (appendRange p94_88_cost15_170 p94_88_cost15_172) (appendRange p94_88_cost15_174 p94_88_cost15_176))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD016 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_89_cost16_162 : Range (Verified 16) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost16_164 : Range (Verified 16) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost16_166 : Range (Verified 16) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost16_168 : Range (Verified 16) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost16_170 : Range (Verified 16) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost16_172 : Range (Verified 16) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost16_174 : Range (Verified 16) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost16_176 : Range (Verified 16) 176 177 :=
  BW.Ray.verified (by decide +kernel)
theorem full16 : Full 16 := fromRange (appendRange (appendRange (appendRange p94_89_cost16_162 p94_89_cost16_164) (appendRange p94_89_cost16_166 p94_89_cost16_168)) (appendRange (appendRange p94_89_cost16_170 p94_89_cost16_172) (appendRange p94_89_cost16_174 p94_89_cost16_176))) (by decide) (by decide)

private theorem p94_89_cost17_162 : Range (Verified 17) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost17_164 : Range (Verified 17) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost17_166 : Range (Verified 17) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost17_168 : Range (Verified 17) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost17_170 : Range (Verified 17) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost17_172 : Range (Verified 17) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost17_174 : Range (Verified 17) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost17_176 : Range (Verified 17) 176 177 :=
  BW.Ray.verified (by decide +kernel)
theorem full17 : Full 17 := fromRange (appendRange (appendRange (appendRange p94_89_cost17_162 p94_89_cost17_164) (appendRange p94_89_cost17_166 p94_89_cost17_168)) (appendRange (appendRange p94_89_cost17_170 p94_89_cost17_172) (appendRange p94_89_cost17_174 p94_89_cost17_176))) (by decide) (by decide)

private theorem p94_89_cost18_162 : Range (Verified 18) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost18_164 : Range (Verified 18) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost18_166 : Range (Verified 18) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost18_168 : Range (Verified 18) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost18_170 : Range (Verified 18) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost18_172 : Range (Verified 18) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost18_174 : Range (Verified 18) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost18_176 : Range (Verified 18) 176 177 :=
  BW.Ray.verified (by decide +kernel)
theorem full18 : Full 18 := fromRange (appendRange (appendRange (appendRange p94_89_cost18_162 p94_89_cost18_164) (appendRange p94_89_cost18_166 p94_89_cost18_168)) (appendRange (appendRange p94_89_cost18_170 p94_89_cost18_172) (appendRange p94_89_cost18_174 p94_89_cost18_176))) (by decide) (by decide)

private theorem p94_89_cost19_162 : Range (Verified 19) 162 164 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost19_164 : Range (Verified 19) 164 166 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost19_166 : Range (Verified 19) 166 168 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost19_168 : Range (Verified 19) 168 170 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost19_170 : Range (Verified 19) 170 172 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost19_172 : Range (Verified 19) 172 174 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost19_174 : Range (Verified 19) 174 176 :=
  BW.Ray.verified (by decide +kernel)
private theorem p94_89_cost19_176 : Range (Verified 19) 176 178 :=
  BW.Ray.verified (by decide +kernel)
theorem full19 : Full 19 := fromRange (appendRange (appendRange (appendRange p94_89_cost19_162 p94_89_cost19_164) (appendRange p94_89_cost19_166 p94_89_cost19_168)) (appendRange (appendRange p94_89_cost19_170 p94_89_cost19_172) (appendRange p94_89_cost19_174 p94_89_cost19_176))) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end
