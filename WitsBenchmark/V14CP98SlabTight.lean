/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP98Proof007Base

public import WitsBenchmark.V14CP98Pure006_F_M


/- Source module: V14CP98SlabRows -/
@[expose] public section

/-! The rows of `V14CP98Slab` are lower bounds for the bills of the shapes. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
open Wits.Gaussian.V14.FitPath Wits.Gaussian.V14.FitPath.Affine Pool
set_option maxRecDepth 8800
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 270000
set_option linter.deprecated false
set_option Elab.async false
variable {x y a b i j n l r t k C : ℕ}

/-! ### mass rows -/
theorem off_eq (b : Bool) (d : ℕ) : off b d = Gallop.atOffset b d := by
  cases b
  · rfl
  · rw [Gallop.atOffset,if_pos rfl]; exact full_eq _
theorem cum_eq (b : Bool) (w : ℕ → ℕ) (n : ℕ) : cum b w n = Gallop.fold b w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Gallop.fold,← ih,← off_eq]; rfl
theorem cumOne_eq (b : Bool) (n : ℕ) : cumOne b n = Gallop.fold b (fun _ => 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Gallop.fold,← ih,← off_eq,one_mul]; rfl
theorem m33_eq : (2^33-1)*Lane.ones = m33 := by decide +kernel
theorem shape_false (p q z c e : ℕ) : Nat.add (Nat.add (BW.pick false e 0) p) (Nat.land (Nat.shiftRight (Nat.add (BW.pick false (Nat.mul c e) 0) q) 31) z)
    = ((if (false:Bool) then 1*e else 0) + p) + ((((if (false:Bool) then c*e else 0) + q) >>> 31) &&& z) := rfl
theorem shape_true (p q z c e : ℕ) : Nat.add (Nat.add (BW.pick true e 0) p) (Nat.land (Nat.shiftRight (Nat.add (BW.pick true (Nat.mul c e) 0) q) 31) z)
    = ((if (true:Bool) then 1*e else 0) + p) + ((((if (true:Bool) then c*e else 0) + q) >>> 31) &&& z) := by
  rw [if_pos rfl,if_pos rfl,one_mul]; rfl
theorem mass_eq (b : Bool) (t n : ℕ) : mass b t n = Gallop.directed b t n := by
  unfold mass Gallop.directed Gallop.inclusive Gallop.adjusted
  rw [cum_eq,cumOne_eq,m33_eq]
  cases b
  · exact shape_false _ _ _ _ _
  · exact shape_true _ _ _ _ _
def M (b : Bool) (t n i : ℕ) : ℕ := read (Gallop.directed b t n) i
theorem M_le (b : Bool) (t : ℕ) (hn : n ≤ 88) (hi : i < 1203) : M b t n i ≤ 30000000000 := by
  unfold M
  rw [Gallop.directed_read _ _ hn hi]
  have hh := Gallop.sum_cap (a:=1) b (fun _ => 1) hn (fun _ _ => le_rfl) i
  have hu := Gallop.sum_cap b _ hn (Gallop.tilted_limit b t) i
  have hz := Local.Table.point_max ((i:ℤ)-600)
  have hv := Nat.mul_le_mul (Gallop.tilted_limit b t 0 (by decide)) hz
  unfold Gallop.inclusiveSum
  split
  · simp only [one_mul]
    omega
  omega
theorem mt_all (t : ℕ) (hl : l < 51) : Ok (mt t l) 30000000000 ∧ ∀ i < 1203, read (mt t l) i = M true t (38+l) (Polar.source i) := by
  unfold mt
  rw [show Nat.add 38 l = 38+l from rfl,mass_eq]
  exact dup_all (fun i hi => M_le true t (by omega) hi) (by decide)
theorem mf_all (t : ℕ) (hr : r < 51) : Ok (mf t r) 30000000000 ∧ ∀ i < 1203, read (mf t r) i = M false t (38+r) (Polar.source i) := by
  unfold mf
  rw [show Nat.add 38 r = 38+r from rfl,mass_eq]
  exact dup_all (fun i hi => M_le false t (by omega) hi) (by decide)

theorem left_ok (hl : l < 51) : Ok (leftPage l) 68719476736 := ⟨(left_small hl).1,fun _ hi => (left_bound hl hi).trans (by decide)⟩
theorem right_ok (hr : r < 51) : Ok (rightPage r) 68719476736 := ⟨(right_small hr).1,fun _ hi => (right_bound hr hi).trans (by decide)⟩
theorem cost_ok (hr : r < 51) : Ok (Ends.cost r) 4500000000 := ⟨(Ends.small_cost hr).1,fun _ hi => Ends.bound_cost hr hi⟩

theorem near_all (hk : k ≤ C) (hC : C ≤ 16777216) (t : ℕ) :
    Ok (near C k t) (C*98719476736) ∧ ∀ l < 51, ∀ i < 1203, read (near C k t) i ≤ k*M true t (38+l) (Polar.source i) + C*read (leftPage l) i := by
  have h : ∀ l ≤ 50, Ok (k*mt t l + C*leftPage l) (C*98719476736) := fun l hl =>
    (comb (mt_all t (by omega)).1 (left_ok (by omega)) hk hC (by decide) (by decide)).1
  have ha : C*98719476736 < 9223372036854775808 := by omega
  refine ⟨lo_ok (f:=fun l => k*mt t l + C*leftPage l) ha h,fun l hl i hi => ?_⟩
  refine (lo_le (f:=fun l => k*mt t l + C*leftPage l) ha h (by omega : l ≤ 50) hi).trans (le_of_eq ?_)
  show read (k*mt t l + C*leftPage l) i = _
  rw [(comb (mt_all t hl).1 (left_ok hl) hk hC (by decide) (by decide)).2 i hi,(mt_all t hl).2 i hi]

theorem fore_all (hk : k ≤ C) (hC : C ≤ 16777216) (hr : r < 51) :
    Ok (fore C k r) (C*200000000000) ∧ ∀ t < 4, ∀ l < 51, ∀ i ≤ 1200, read (fore C k r) i ≤
      C*(read (leftPage l) (zone i r) + read (rightPage r) i) + k*(M true t (38+l) i + M false t (38+r) i) := by
  obtain ⟨f,hfe⟩ : ∃ f : ℕ → ℕ, f = fun t => adj (near C k t) (cls r) + k*mf t r := ⟨_,rfl⟩
  have hfa : ∀ t, f t = adj (near C k t) (cls r) + k*mf t r := fun t => by rw [hfe]
  have hn := near_all hk hC
  have h1 := fun t => (adj_all r (hn t).1 (by omega))
  have h2 := fun t => (pay_ok (mf_all t hr).1 hk hC (by decide)).1
  have h2r := fun t => (pay_ok (mf_all t hr).1 hk hC (by decide)).2
  have hf : ∀ t < 4, Ok (f t) (C*128719476736) := fun t _ => by rw [hfa]; exact ((h1 t).1.add (h2 t) (by omega)).weaken (by omega)
  have h3 := mn4_ok (by omega) hf
  have h4 := (right_ok hr).mul (c:=C) (by omega)
  have e : fore C k r = mn4 f + C*rightPage r := by rw [hfe]; rfl
  refine ⟨by rw [e]; exact (h3.add h4 (by omega)).weaken (by omega),fun t ht l hl i hi => ?_⟩
  have hz := Polar.zone_size hi r
  have g1 := mn4_le (by omega) hf ht (show i < 1203 by omega)
  have g2 := (hn t).2 l hl _ hz
  rw [Polar.source_zone hi] at g2
  rw [hfa,(h1 t).1.add_read (h2 t) (by omega) (by omega),(h1 t).2 i hi,
    h2r t i (by omega),(mf_all t hr).2 i (by omega),Polar.source_base hi] at g1
  rw [e,h3.add_read h4 (by omega) (by omega),(right_ok hr).mul_read (by omega) (by omega)]
  linarith only [g1,g2]

/-! ### the other side -/
theorem two_ok : Ok two 68719476736 := ok_same (by decide)
theorem two_read (hi : i < 1203) : read two i = 68719476736 := same_read (by decide) hi
theorem gate_all (r : ℕ) : Ok (gate r) wall ∧ ∀ i ≤ 1200, read (gate r) (zone i r) = 0 := by
  let p := if 42 ≤ r then 700 else 1201
  let q := if 40 ≤ r then 763 else 1202
  have e : gate r = spot wall p + spot wall q := by unfold gate; rw [BW.pick_ble,BW.pick_ble]; rfl
  have hp : p < 1203 := by unfold p; split <;> decide
  have hq : q < 1203 := by unfold q; split <;> decide
  have hpq : p ≠ q := by unfold p q; split_ifs <;> decide
  have hw : wall < 18446744073709551616 := by decide
  have s1 := spot_ok (le_refl wall) hw hp
  have s2 := spot_ok (le_refl wall) hw hq
  obtain ⟨m,rd⟩ := sum_lanes s1.1 s2.1 (fun i hi => by
    rw [spot_read hw,spot_read hw]; unfold wall; split <;> split <;> omega)
  rw [e]
  refine ⟨⟨m,fun i hi => ?_⟩,fun i hi => ?_⟩
  · rw [rd i hi,spot_read hw,spot_read hw]; split <;> split <;> omega
  · have hz := Polar.zone_size hi r
    rw [rd _ hz,spot_read hw,spot_read hw,if_neg,if_neg]
    · unfold q zone; split_ifs <;> omega
    · unfold p zone; split_ifs <;> omega

/-- the credit of a right column -/
def credR (r i : ℕ) : ℕ := 68719476736 + read (Ends.cost r) i - read (rightPage r) i
theorem inR (hr : r < 51) : Ok (two + Ends.cost r - rightPage r) 73219476736 ∧
    ∀ i < 1203, read (two + Ends.cost r - rightPage r) i = credR r i := by
  have h1 := two_ok.add (cost_ok hr) (by decide)
  have h2 := fun i (hi : i < 1203) => two_ok.add_read (cost_ok hr) (by decide) hi
  have h3 : ∀ i < 1203, read (rightPage r) i ≤ read (two + Ends.cost r) i := fun i hi => by
    rw [h2 i hi,two_read hi]; exact ((right_ok hr).2 i hi).trans (Nat.le_add_right _ _)
  exact ⟨h1.sub (right_ok hr).1 h3,fun i hi => by rw [h1.sub_read (right_ok hr).1 h3 hi,h2 i hi,two_read hi]; rfl⟩
theorem debR_all (hC : C ≤ 16777216) (hr : r < 51) : Ok (debR C r) (C*73219476736+wall) ∧
    ∀ i ≤ 1200, read (debR C r) (zone i r) = C*credR r i := by
  have hw : wall = 2305843009213693952 := rfl
  obtain ⟨o,rd⟩ := dup_all (fun i hi => (inR hr).1.2 i hi) (by decide)
  have h1 := o.mul (c:=C) (by omega)
  have e : debR C r = C*dup (two + Ends.cost r - rightPage r) + gate r := rfl
  rw [e]
  refine ⟨h1.add (gate_all r).1 (by omega),fun i hi => ?_⟩
  have hz := Polar.zone_size hi r
  rw [h1.add_read (gate_all r).1 (by omega) hz,(gate_all r).2 i hi,Nat.add_zero,o.mul_read (by omega) hz,rd _ hz,Polar.source_zone hi,
    (inR hr).2 i (by omega)]
/-- the credit of a left column at lane `z` for the place `i` -/
def credL (l z i : ℕ) : ℕ := 68719476736 + read (Ends.cost l) (1200-i) - read (leftPage l) z
theorem debL_all (hC : C ≤ 16777216) (hl : l < 51) : Ok (debL C l) (C*73219476736) ∧
    ∀ z < 1203, read (debL C l) z = C*credL l z (Polar.source z) := by
  have hf := flip_ok (x:=Ends.cost l) (fun i hi => (cost_ok hl).2 i (by omega))
  obtain ⟨o,rd⟩ := dup_all (fun i hi => hf.2 i hi) (by decide)
  have h1 := two_ok.add o (by decide)
  have h2 : ∀ i < 1203, read (two + dup (flip (Ends.cost l))) i = 68719476736 + read (Ends.cost l) (1200-Polar.source i) := fun i hi => by
    rw [two_ok.add_read o (by decide) hi,two_read hi,rd i hi,flip_read _ (Polar.source_le hi)]
  have h3 : ∀ i < 1203, read (leftPage l) i ≤ read (two + dup (flip (Ends.cost l))) i := fun i hi => by
    rw [h2 i hi]; exact ((left_ok hl).2 i hi).trans (Nat.le_add_right _ _)
  have h4 := h1.sub (left_ok hl).1 h3
  have e : debL C l = C*(two + dup (flip (Ends.cost l)) - leftPage l) := rfl
  rw [e]
  refine ⟨h4.mul (by omega),fun z hz => ?_⟩
  rw [h4.mul_read (by omega) hz,h1.sub_read (left_ok hl).1 h3 hz,h2 z hz]; rfl

theorem far_all (hk : k ≤ C) (hC : C ≤ 16777216) (t : ℕ) :
    Ok (far C k t) (C*103219476736+wall) ∧ ∀ r < 51, ∀ i ≤ 1200, read (far C k t) (zone i r) ≤ k*M false t (38+r) i + C*credR r i := by
  have hw : wall = 2305843009213693952 := rfl
  have h2 := fun r (hr : r < 51) => (pay_ok (mf_all t hr).1 hk hC (by decide)).1
  have h2r := fun r (hr : r < 51) => (pay_ok (mf_all t hr).1 hk hC (by decide)).2
  have h : ∀ r ≤ 50, Ok (k*mf t r + debR C r) (C*103219476736+wall) := fun r hr =>
    ((h2 r (by omega)).add (debR_all hC (by omega)).1 (by omega)).weaken (by omega)
  refine ⟨lo_ok (f:=fun r => k*mf t r + debR C r) (by omega) h,fun r hr i hi => ?_⟩
  have hz := Polar.zone_size hi r
  refine (lo_le (f:=fun r => k*mf t r + debR C r) (by omega) h (by omega : r ≤ 50) hz).trans (le_of_eq ?_)
  show read (k*mf t r + debR C r) _ = _
  rw [(h2 r hr).add_read (debR_all hC hr).1 (by omega) hz,h2r r hr _ hz,(mf_all t hr).2 _ hz,Polar.source_zone hi,
    (debR_all hC hr).2 i hi]

theorem raw_all (hk : k ≤ C) (hC : C ≤ 16777216) (hl : l < 51) :
    Ok (raw C k l) (C*206438953472+wall) ∧ ∀ t < 4, ∀ r < 51, ∀ i ≤ 1200, read (raw C k l) (zone i r) ≤
      C*(credL l (zone i r) i + credR r i) + k*(M true t (38+l) i + M false t (38+r) i) := by
  have hw : wall = 2305843009213693952 := rfl
  obtain ⟨f,hfe⟩ : ∃ f : ℕ → ℕ, f = fun t => far C k t + k*mt t l := ⟨_,rfl⟩
  have hfa : ∀ t, f t = far C k t + k*mt t l := fun t => by rw [hfe]
  have hn := far_all hk hC
  have h2 := fun t => (pay_ok (mt_all t hl).1 hk hC (by decide)).1
  have h2r := fun t => (pay_ok (mt_all t hl).1 hk hC (by decide)).2
  have hf : ∀ t < 4, Ok (f t) (C*133219476736+wall) := fun t _ => by rw [hfa]; exact ((hn t).1.add (h2 t) (by omega)).weaken (by omega)
  have h3 := mn4_ok (by omega) hf
  have h4 := (debL_all hC hl).1
  have e : raw C k l = mn4 f + debL C l := by rw [hfe]; rfl
  refine ⟨by rw [e]; exact (h3.add h4 (by omega)).weaken (by omega),fun t ht r hr i hi => ?_⟩
  have hz := Polar.zone_size hi r
  have g1 := mn4_le (by omega) hf ht hz
  have g2 := (hn t).2 r hr i hi
  rw [hfa,(hn t).1.add_read (h2 t) (by omega) hz,
    h2r t _ hz,(mt_all t hl).2 _ hz,Polar.source_zone hi] at g1
  rw [e,h3.add_read h4 (by omega) hz,(debL_all hC hl).2 _ hz,Polar.source_zone hi]
  linarith only [g1,g2]

theorem back_all (hk : k ≤ C) (hC : C ≤ 16777216) (hl : l < 51) :
    Ok (back C k l) (C*210000000000) ∧ ∀ t < 4, ∀ r < 51, ∀ i ≤ 1200, read (back C k l) i ≤
      C*(credL l (zone i r) i + credR r i) + k*(M true t (38+l) i + M false t (38+r) i) := by
  have hw : wall = 2305843009213693952 := rfl
  obtain ⟨o,rd⟩ := raw_all hk hC hl
  have ho : C*206438953472+wall < 9223372036854775808 := by omega
  obtain ⟨o1,r1⟩ := sw_all o ho (show 763 < 1203 by decide) (show 1202 < 1203 by decide)
  obtain ⟨o2,r2⟩ := sw_all o1 ho (show 700 < 1203 by decide) (show 1201 < 1203 by decide)
  have e : ∀ i ≤ 1200, read (back C k l) i = min (read (raw C k l) i) (read (raw C k l) (zone i 42)) := by
    intro i hi
    unfold back
    rw [body_read,if_pos hi,mn_read o o2 ho ho (by omega),r2 i (by omega),r1 i (by omega),r1 1201 (by decide),zone]
    split_ifs <;> omega
  have g : ∀ t < 4, ∀ r < 51, ∀ i ≤ 1200, read (back C k l) i ≤
      C*(credL l (zone i r) i + credR r i) + k*(M true t (38+l) i + M false t (38+r) i) := by
    intro t ht r hr i hi
    refine le_trans ?_ (rd t ht r hr i hi)
    rw [e i hi]
    rcases (show zone i r = i ∨ zone i r = zone i 42 by unfold zone; split_ifs <;> omega) with h|h <;> rw [h]
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨body_ok_of fun i hi => ?_,g⟩
  show read (back C k l) i ≤ _
  have h1 := g 0 (by decide) 0 (by decide) i hi
  have h2 := M_le true 0 (show 38+l ≤ 88 by omega) (show i < 1203 by omega)
  have h3 := M_le false 0 (show 38+0 ≤ 88 by omega) (show i < 1203 by omega)
  have h4 := (cost_ok hl).2 (1200-i) (by omega)
  have h5 := (cost_ok (show 0 < 51 by decide)).2 i (by omega)
  have h6 : credL l (zone i 0) i + credR 0 i ≤ 146438953472 := by unfold credL credR; omega
  have h7 := Nat.mul_le_mul_left C h6
  have h8 : k*(M true 0 (38+l) i + M false 0 (38+0) i) ≤ C*60000000000 := Nat.mul_le_mul hk (by omega)
  omega

theorem turned_all (hk : k ≤ C) (hC : C ≤ 16777216) (hl : l < 51) :
    Ok (turned C k l) (C*210000000000) ∧ ∀ i ≤ 1200, read (turned C k l) i = read (fore C k l) (1200-i) := by
  have h := (fore_all hk hC hl).1
  exact ⟨flip_ok fun i hi => (h.2 i (by omega)).trans (by omega),fun i hi => flip_read _ hi⟩

/-! ### the prices of the bridge -/
theorem discA_all (r : ℕ) : Ok (discA r) 50000000000 ∧ ∀ i < 1203, read (discA r) i = Wide.read (Polar.disc false r) i := by
  have hs : Polar.rateB < Lane.modulus := by decide +kernel
  have h : ∀ i, read (discA r) i = read Polar.rateB (38+r+i) := fun i => Lane.shift _ _ _
  exact ⟨⟨(Nat.shiftRight_le _ _).trans_lt hs,fun i _ => by rw [h]; exact Polar.global_rate false _⟩,
    fun i hi => by rw [h,Polar.disc_read _ _ _ hi]; rfl⟩
theorem discB_all (l : ℕ) : Ok (discB l) 50000000000 ∧ ∀ i ≤ 1200, read (discB l) i = Wide.read (Polar.disc true l) (1200-i) := by
  have h : ∀ i, read (Nat.shiftRight Polar.rateA (Nat.mul 64 (Nat.add 38 l))) i = read Polar.rateA (38+l+i) := fun i => Lane.shift _ _ _
  refine ⟨flip_ok fun i _ => by rw [h]; exact Polar.global_rate true _,fun i hi => ?_⟩
  unfold discB
  rw [flip_read _ hi,h,Polar.disc_read _ _ _ (by omega)]; rfl

theorem deep_all {f : ℕ → ℕ} (hC : C ≤ 16777216) (hf : ∀ l < 51, Ok (f l) (C*210000000000)) (hj : j ≤ 23) :
    Ok (lo (fun n => Nat.add (f (Nat.add n 27)) (Nat.mul C (discB (Nat.add n 27)))) j) (C*260000000000) ∧
    ∀ l, 27 ≤ l → l ≤ j+27 → ∀ i < 1203, read (lo (fun n => Nat.add (f (Nat.add n 27)) (Nat.mul C (discB (Nat.add n 27)))) j) i ≤
      read (f l) i + C*read (discB l) i := by
  let g := fun n => f (n+27) + C*discB (n+27)
  have h2 := fun l => (discB_all l).1.mul (c:=C) (by omega)
  have hg : ∀ n ≤ j, Ok (g n) (C*260000000000) := fun n hn =>
    ((hf (n+27) (by omega)).add (h2 (n+27)) (by omega)).weaken (by omega)
  have e : (fun n => Nat.add (f (Nat.add n 27)) (Nat.mul C (discB (Nat.add n 27)))) = g := rfl
  rw [e]
  refine ⟨lo_ok (by omega) hg,fun l h1 h3 i hi => ?_⟩
  refine (lo_le (by omega) hg (by omega : l-27 ≤ j) hi).trans (le_of_eq ?_)
  show read (f (l-27+27) + C*discB (l-27+27)) i = _
  rw [Nat.sub_add_cancel h1,(hf l (by omega)).add_read (h2 l) (by omega) hi,(discB_all l).1.mul_read (by omega) hi]

/-! ### the targets -/
theorem goal_all {s : ℕ} (hs : s ≤ 199) : Ok (goal s) 20000000000 ∧ ∀ i < 1203, read (goal s) i = Wide.read (Polar.targets s) i := by
  obtain ⟨ha,hb,hc,hd⟩ := Polar.listed s
  obtain ⟨o1,r1⟩ := seg_all (l:=500) (r:=700+s) ha (by omega) (by omega)
  obtain ⟨o2,r2⟩ := seg_all (l:=470) (r:=730+s) hb (by omega) (by omega)
  obtain ⟨o3,r3⟩ := seg_all (l:=730+s) (r:=763+s) hc (by omega) (by omega)
  obtain ⟨o4,r4⟩ := seg_all (l:=763+s) (r:=800+s) hd (by omega) (by omega)
  have m1 := fun i (hi : i < 1203) => mx_read o1 o2 (by decide) hi
  have m2 := fun i (hi : i < 1203) => mx_read o3 o4 (by decide) hi
  have m := fun i (hi : i < 1203) => mx_read (m1 0 (by decide)).2 (m2 0 (by decide)).2 (by decide) hi
  refine ⟨(m 0 (by decide)).2,fun i hi => ?_⟩
  rw [Polar.target_read s i hi]
  refine (m i hi).1.trans ?_
  rw [(m1 i hi).1,(m2 i hi).1,r1 i hi,r2 i hi,r3 i hi,r4 i hi]
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98Mask -/
@[expose] public section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar.Masked
open Wits.Gaussian.V14.FitPath.Affine Wits.Gaussian.V14.FitPath.Affine.Polar Wits.Gaussian.V14.FitPath.Affine.Polar.Pocket
set_option maxRecDepth 8800
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 270000
set_option Elab.async false
set_option simprocs false

/-! The band test of `V14CP98Pure006_F_M` with bit masks in place of remainders by powers of two. -/

/-- `x % 2^k`, computed with a mask. -/
def low (x k : Nat) : Nat := Nat.land x (Nat.sub (Nat.shiftLeft 1 k) 1)
theorem low_eq (x k : Nat) : low x k = x % (1 <<< k) := by
  show x &&& ((1 <<< k) - 1) = _
  rw [Nat.one_shiftLeft]; exact Nat.and_two_pow_sub_one_eq_mod x k

def dbl : Nat → Nat
  | 0 => 1
  | n+1 => let y := dbl n; y ||| (y <<< (128*2^n))

def ones : Nat := low (dbl 11) (128*1203)
theorem ones_eq : ones = Wide.ones := by decide +kernel

def mask : Nat := Wide.top*ones
theorem mask_eq : mask = Wide.mask := by unfold mask Wide.mask; rw [ones_eq]

def test (x y : Nat) : Bool := ((mask-y+x) &&& mask) == mask
theorem test_eq : test = Wide.test := by funext x y; unfold test Wide.test; rw [mask_eq]

def sign (x y : Nat) : Nat := ((mask + low y (128*1203) - low x (128*1203)) >>> 127) &&& ones
theorem sign_eq : sign = Wide.sign := by
  funext x y; unfold sign Wide.sign Wide.modulus; rw [mask_eq,ones_eq,low_eq,low_eq]

def select (x y : Nat) : Nat := (x ^^^ y) &&& ((Wide.base-1)*sign x y)
theorem select_eq : select = Wide.select := by funext x y; unfold select Wide.select; rw [sign_eq]

def minimum (x y : Nat) : Nat := y ^^^ select x y
theorem minimum_eq : minimum = Wide.minimum := by funext x y; unfold minimum Wide.minimum; rw [select_eq]

def maximum (x y : Nat) : Nat := x ^^^ select x y
theorem maximum_eq : maximum = Wide.maximum := by funext x y; unfold maximum Wide.maximum; rw [select_eq]

def read (x j : Nat) : Nat := low (x >>> (128*j)) 128
theorem read_eq : read = Wide.read := by
  funext x j; unfold read Wide.read Wide.base; rw [low_eq,Nat.one_shiftLeft]

def spread (x : Nat) : Nat → Nat
  | 0 => low x (64*2048)
  | n+1 =>
    let h := 2^(10-n)
    let y := spread x n
    (y ||| (y <<< (64*h))) &&& Wide.weave h (n+1)
theorem spread_eq (x n : Nat) : spread x n = Wide.spread x n := by
  induction n with
  | zero => exact low_eq _ _
  | succ n ih => unfold spread Wide.spread; rw [ih]

def expand (x : Nat) : Nat := spread x 11
theorem expand_eq : expand = Wide.expand := by funext x; exact spread_eq x 11

def fixed (x : Nat) := x*ones
theorem fixed_eq : fixed = Polar.fixed := by funext x; unfold fixed Polar.fixed; rw [ones_eq]

def free (x : Nat) := low x (128*1201)
theorem free_eq : free = Polar.free := by funext x; exact low_eq _ _

def shifted (v i x : Nat) := v ^^^ digit (read v i ^^^ x) i
theorem shifted_eq : shifted = Polar.shifted := by
  funext v i x; unfold shifted Polar.shifted; rw [read_eq]

def addRows (x : Nat) := free x ||| digit (read x 700) 1201 ||| digit (read x 763) 1202
theorem addRows_eq : addRows = Polar.addRows := by
  funext x; unfold addRows Polar.addRows; rw [free_eq,read_eq]

def switchOne (v : Nat) := shifted v 700 (read v 1201)
theorem switchOne_eq : switchOne = Polar.switchOne := by
  funext x; unfold switchOne Polar.switchOne; rw [shifted_eq,read_eq]

def switchTwo (v : Nat) := shifted v 763 (read v 1202)
theorem switchTwo_eq : switchTwo = Polar.switchTwo := by
  funext x; unfold switchTwo Polar.switchTwo; rw [shifted_eq,read_eq]

def adjusted (v r : Nat) :=
  if r < 40 then v else if r < 42 then switchTwo v else switchOne (switchTwo v)
theorem adjusted_eq : adjusted = Polar.adjusted := by
  funext v r; unfold adjusted Polar.adjusted; rw [switchTwo_eq,switchOne_eq]

def shadow (v : Nat) := switchOne (switchTwo v)
theorem shadow_eq : shadow = Polar.shadow := by
  funext v; unfold shadow Polar.shadow; rw [switchTwo_eq,switchOne_eq]

def invert (x : Nat) := low (mirrorWord x 2) (128*1201)
theorem invert_eq : invert = Polar.invert := by funext x; exact low_eq _ _

def segment (l r v : Nat) := (low (fixed v) (128*(r+1-l))) <<< (128*l)
theorem segment_eq : segment = Polar.segment := by
  funext l r v; unfold segment Polar.segment; rw [low_eq,fixed_eq]

def targets (s : Nat) := maximum
  (maximum (segment 500 (700+s) (inner s)) (segment 470 (730+s) (outer s)))
  (maximum (segment (730+s) (763+s) (if s ≤ 145 then 16722773451 else 0))
    (segment (763+s) (800+s) (if s ≤ 140 then 16715569584 else 0)))
theorem targets_eq : targets = Polar.targets := by
  funext s; unfold targets Polar.targets; rw [maximum_eq,segment_eq]

def threshold (s x : Nat) := low (fixed x) (128*(1201-s))
theorem threshold_eq : threshold = Polar.threshold := by
  funext s x; unfold threshold Polar.threshold; rw [low_eq,fixed_eq]

def advance (x s : Nat) := (low x (128*1203)) >>> (128*s)
theorem advance_eq : advance = Polar.advance := by
  funext x s; unfold advance Polar.advance Wide.modulus; rw [low_eq]

def disc (q : Bool) (r : Nat) := expand ((if q then rateA else rateB) >>> (64*(38+r)))
theorem disc_eq : disc = Polar.disc := by funext q r; unfold disc Polar.disc; rw [expand_eq]

def floorPage (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => minimum (floorPage f k) (f (k+1))
theorem floorPage_eq : floorPage = Polar.floorPage := by
  funext f k
  induction k with
  | zero => rfl
  | succ k ih => unfold floorPage Polar.floorPage; rw [ih,minimum_eq]

def sides (f : Nat → Nat) := minimum (minimum (f 0) (f 1)) (minimum (f 2) (f 3))
theorem sides_eq : sides = Polar.sides := by funext f; unfold sides Polar.sides; rw [minimum_eq]

def massSeed : Nat := expand Gallop.stations
theorem massSeed_eq : massSeed = Polar.massSeed := by unfold massSeed Polar.massSeed; rw [expand_eq]

def massMove (b : Bool) (d : Nat) := if b then massSeed <<< (128*d) else massSeed >>> (128*d)
theorem massMove_eq : massMove = Polar.massMove := by
  funext b d; unfold massMove Polar.massMove; rw [massSeed_eq]

def grain (b : Bool) (t d : Nat) := (100000000+480*Gallop.tilt b t d) * massMove b d
theorem grain_eq : grain = Polar.grain := by
  funext b t d; unfold grain Polar.grain; rw [massMove_eq]

def bag (b : Bool) (t : Nat) : Nat → Nat
  | 0 => if b then grain b t 0 else 0
  | d+1 => bag b t d + grain b t (d+1)
theorem bag_eq : bag = Polar.bag := by
  funext b t d
  induction d with
  | zero => unfold bag Polar.bag; rw [grain_eq]
  | succ d ih => unfold bag Polar.bag; rw [ih,grain_eq]

def liftFast (b : Bool) (t n : Nat) := if t<4 ∧ n<51 then bag b t (38+n) else grams b t n
theorem lift_eq : liftFast = Pocket.liftFast := by
  funext b t n; unfold liftFast Pocket.liftFast gramsFast; rw [bag_eq]

def deposit (ol : Nat → Nat) (g : Bool → Nat → Nat → Nat) (C a t l : Nat) :=
  C * ol l + a * addRows (g true t l)
theorem deposit_eq : deposit = Pocket.deposit := by
  funext ol g C a t l; unfold deposit Pocket.deposit; rw [addRows_eq]

def payment (br : Nat → Nat) (g : Bool → Nat → Nat → Nat) (C a t r : Nat) :=
  addRows (C * br r + a * g false t r) + gateword r
theorem payment_eq : payment = Pocket.payment := by
  funext br g C a t r; unfold payment Pocket.payment; rw [addRows_eq]

def savings (ol orr : Nat → Nat) (g : Bool → Nat → Nat → Nat) (C a r : Nat) :=
  sides (fun t => adjusted (floorPage (deposit ol g C a t) 50) r +
    (C * orr r + a * g false t r))
theorem savings_eq : savings = Pocket.savings := by
  funext ol orr g C a r; unfold savings Pocket.savings
  rw [sides_eq,adjusted_eq,floorPage_eq,deposit_eq]

def spending (bl br : Nat → Nat) (g : Bool → Nat → Nat → Nat) (C a l : Nat) :=
  let y := sides (fun t => floorPage (payment br g C a t) 50 +
    (C * bl l + a * addRows (g true t l)))
  minimum y (shadow y)
theorem spending_eq : spending = Pocket.spending := by
  funext bl br g C a l; unfold spending Pocket.spending
  rw [sides_eq,shadow_eq,floorPage_eq,payment_eq,addRows_eq,minimum_eq]

def debt (f h : Nat → Nat → Nat → Nat) (C b s l : Nat) :=
  minimum (h C b l + fixed (C*(2*bias)))
    (invert (f C b l) + C*(fixed (2*bias) - (low (targets s) (128*1203))))
theorem debt_eq : debt = Pocket.debt := by
  funext f h C b s l; unfold debt Pocket.debt Wide.modulus
  rw [minimum_eq,invert_eq,fixed_eq,targets_eq,low_eq]

def close (f h : Nat → Nat → Nat → Nat) (s C a b r : Nat) :=
  if r ≤ s-77 ∧ s-77-r ≤ 50 ∧ s-77-r ≤ r+31 ∧ r ≤ s-77-r+31 then
    test (f C a r + advance (debt f h C b s (s-77-r)) s)
      (threshold s (6*bias*C+(a+b)*100000000))
  else true
theorem close_eq : close = Pocket.close := by
  funext f h s C a b r; unfold close Pocket.close
  rw [test_eq,advance_eq,debt_eq,threshold_eq]

def remote (f h : Nat → Nat → Nat → Nat) (s C a b : Nat) (q : Bool) (r : Nat) :=
  if 27 ≤ r ∧ r+27+78 ≤ s then
    test (f C a r + C*disc q r +
      advance (floorPage (fun j => debt f h C b s (j+27) + C * invert (disc (!q) (j+27)))
        (min 23 (s-r-105))) s)
      (threshold s ((6*bias+bridgeTax)*C+(a+b)*100000000))
  else true
theorem remote_eq : remote = Pocket.remote := by
  funext f h s C a b q r; unfold remote Pocket.remote
  rw [test_eq,advance_eq,floorPage_eq,debt_eq,invert_eq,disc_eq,threshold_eq]

def success (f h : Nat → Nat → Nat → Nat) (s C a b : Nat) (q : Bool) : Nat → Bool
  | 0 => true
  | n+1 => close f h s C a b n && remote f h s C a b q n && success f h s C a b q n
theorem success_eq : success = Pocket.success := by
  funext f h s C a b q n
  induction n with
  | zero => rfl
  | succ n ih => unfold success Pocket.success; rw [ih,close_eq,remote_eq]

def combined (f h : Nat → Nat → Nat → Nat) (s p q u v : Nat) (d : Bool) :=
  if d then success f h s (scale p q) (little u v) (large p q u v) true 51
  else success f h s (scale p q) (large p q u v) (little u v) false 51
theorem combined_eq : combined = Pocket.combined := by
  funext f h s p q u v d; unfold combined Pocket.combined; rw [success_eq]

/-! The columns with masks. -/
def columnL (l : Nat) : Nat := expand (leftPage l)
def columnR (r : Nat) : Nat := expand (rightPage r)
def creditL (l : Nat) : Nat := fixed (2*bias) + addRows (invert (expand (Ends.cost l))) - low (expand (leftPage l)) (128*1203)
def creditR (r : Nat) : Nat := fixed (2*bias) + expand (Ends.cost r) - low (expand (rightPage r)) (128*1203)
theorem columnL_eq : columnL = fun i => Wide.expand (leftPage i) := by funext l; unfold columnL; rw [expand_eq]
theorem columnR_eq : columnR = fun i => Wide.expand (rightPage i) := by funext l; unfold columnR; rw [expand_eq]
theorem creditL_eq : creditL = creditLeft := by
  funext l; unfold creditL creditLeft Wide.modulus; rw [fixed_eq,addRows_eq,invert_eq,expand_eq,low_eq]
theorem creditR_eq : creditR = creditRight := by
  funext l; unfold creditR creditRight Wide.modulus; rw [fixed_eq,expand_eq,low_eq]

end Wits.Gaussian.V14.FitPath.Affine.Polar.Masked
end

/- Source module: V14CP98SlabTight -/
@[expose] public section

/-! Three bands without room for rounded rates: the exact test with masks instead of remainders. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab.Tight
open Wits.Gaussian.V14.FitPath Wits.Gaussian.V14.FitPath.Affine Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

noncomputable def heap (b : Bool) (t n : Nat) : Nat := Nat.add (BW.pick b (Nat.mul (Gallop.tilt b t 0) Gallop.stations) 0) (cum b (Gallop.tilt b t) (Nat.add 38 n))
noncomputable def heapOne (b : Bool) (n : Nat) : Nat := Nat.add (BW.pick b Gallop.stations 0) (cumOne b (Nat.add 38 n))
noncomputable def pile (b : Bool) (t n : Nat) : Nat := Nat.add (Nat.mul 100000000 (Masked.expand (heapOne b n))) (Nat.mul 480 (Masked.expand (heap b t n)))
theorem heapOne_eq (b : Bool) (n : Nat) : heapOne b n = Gallop.inclusive b (fun _ => 1) (38+n) := by
  unfold heapOne Gallop.inclusive
  rw [cumOne_eq]
  cases b
  · rfl
  · rw [if_pos rfl,one_mul]; rfl
theorem heap_eq (b : Bool) (t n : Nat) : heap b t n = Gallop.inclusive b (Gallop.tilt b t) (38+n) := by
  unfold heap Gallop.inclusive
  rw [cum_eq]
  cases b
  · rfl
  · rw [if_pos rfl]; rfl
theorem pile_eq : pile = grams := by
  funext b t n
  unfold pile grams
  rw [heapOne_eq,heap_eq,Masked.expand_eq]; rfl

noncomputable def quick : Nat → Nat → Nat → Nat → Nat → Bool → Bool :=
  Masked.combined (Masked.savings Masked.columnL Masked.columnR pile) (Masked.spending Masked.creditL Masked.creditR pile)
theorem quick_eq : quick = covers := by
  unfold quick
  rw [Masked.combined_eq,Masked.savings_eq,Masked.spending_eq,Masked.columnL_eq,Masked.columnR_eq,Masked.creditL_eq,Masked.creditR_eq,pile_eq]
  exact Pocket.exact_price

theorem run0 : BW.both (quick 163 206 207 2929559 2944035 false) (quick 163 206 207 2929559 2944035 true) = true := by decide +kernel
theorem band163_206_0 : covers 163 206 207 2929559 2944035 false = true := quick_eq ▸ (BW.both_iff.mp run0).1
theorem band163_206_1 : covers 163 206 207 2929559 2944035 true = true := quick_eq ▸ (BW.both_iff.mp run0).2
theorem run1 : BW.both (quick 163 208 209 2958506 2972973 false) (quick 163 208 209 2958506 2972973 true) = true := by decide +kernel
theorem band163_208_0 : covers 163 208 209 2958506 2972973 false = true := quick_eq ▸ (BW.both_iff.mp run1).1
theorem band163_208_1 : covers 163 208 209 2958506 2972973 true = true := quick_eq ▸ (BW.both_iff.mp run1).2
theorem run2 : BW.both (quick 167 95 96 1029147 1040840 false) (quick 167 95 96 1029147 1040840 true) = true := by decide +kernel
theorem band167_95_0 : covers 167 95 96 1029147 1040840 false = true := quick_eq ▸ (BW.both_iff.mp run2).1
theorem band167_95_1 : covers 167 95 96 1029147 1040840 true = true := quick_eq ▸ (BW.both_iff.mp run2).2
end Wits.Gaussian.V14.FitPath.Affine.Slab.Tight
end
