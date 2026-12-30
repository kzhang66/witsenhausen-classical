/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.N17Def













public import WitsBenchmark.K17Row_M




/- Source module: N17A -/
@[expose] public section

/-! Fast E.17: the meaning of the natural numbers of `N17Def`: survival function, exponentials, far-field tables. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Col (seqN seqN_eq BT colV clip)
open Red (pB mB kapE extE farE capE kapS extS farS capS kapS_eq tabs tabs_ok blt_iff ble_iff)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000

/-! ### Natural numbers as reals -/
def rn (n : ℕ) : ℝ := (n:ℝ)/2097152000
theorem rn_rd (n : ℕ) : rd (n:ℤ) = rn n := by unfold rd rn;rw [Int.cast_natCast]
theorem rn_nn (n : ℕ) : 0 ≤ rn n := by unfold rn;positivity
theorem rn_mono {a b : ℕ} (h : a ≤ b) : rn a ≤ rn b := by
  have : (a:ℝ) ≤ b := by exact_mod_cast h
  unfold rn;linarith
theorem rn_add (a b : ℕ) : rn (a+b) = rn a+rn b := by unfold rn;push_cast;ring
theorem rn_pos {a : ℕ} (h : 0 < a) : 0 < rn a := by
  have : (0:ℝ) < a := by exact_mod_cast h
  unfold rn;positivity
theorem nmax (a b : ℕ) : a+(b-a) = max a b := by omega
theorem nmin (a b : ℕ) : a-(a-b) = min a b := by omega
theorem rn_max (a b : ℕ) : rn (max a b) = max (rn a) (rn b) := by
  rw [←rn_rd,←rn_rd,←rn_rd,Nat.cast_max,rd_max]
theorem rn_min (a b : ℕ) : rn (min a b) = min (rn a) (rn b) := by
  rw [←rn_rd,←rn_rd,←rn_rd,Nat.cast_min,rd_min]
theorem sub_ge (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := Red.sub_real
theorem rn_sub_ge (a b : ℕ) : rn a-rn b ≤ rn (a-b) := by have := sub_ge a b;unfold rn;linarith
theorem rn_sub {a b : ℕ} (h : b ≤ a) : rn (a-b) = rn a-rn b := by unfold rn;rw [Nat.cast_sub h];ring
theorem div_dn (n d : ℕ) : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := Nat.cast_div_le
theorem div_up {n d : ℕ} (h : 0 < d) : (n:ℝ)/d ≤ (((n+(d-1))/d:ℕ):ℝ) := by
  have h' : (0:ℝ) < d := by exact_mod_cast h
  rw [div_le_iff₀ h']
  have := Nat.lt_div_mul_add h (a:=n+(d-1))
  have : n ≤ (n+(d-1))/d*d := by omega
  exact_mod_cast this
theorem div_lt {n d : ℕ} (h : 0 < d) : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  have h' : (0:ℝ) < d := by exact_mod_cast h
  rw [div_le_iff₀ h']
  have := Nat.lt_div_mul_add h (a:=n)
  have : n ≤ (n/d+1)*d := by rw [Nat.add_mul];omega
  exact_mod_cast this

/-! ### Survival function -/
theorem two_mod (x k : ℕ) : Nat.land x (2^k-1) = x%2^k := Nat.and_two_pow_sub_one_eq_mod x k
theorem shr (x k : ℕ) : Nat.shiftRight x k = x/2^k := Nat.shiftRight_eq_div_pow x k
theorem entW_eq (k : ℕ) : entW k = (Nat.shiftRight (Src.chunk (k/128)) (228*(k%128)))%2^228 := by
  unfold entW
  rw [seqN_eq,show 431359146674410236714672241392314090778194310760649159697657763987455 = 2^228-1 by norm_num,two_mod]
  rfl
theorem jO_eq (k : ℕ) : jO (entW k) = Src.jt k := by
  unfold jO Src.jt
  rw [entW_eq,show (0xfffffffffffffffffffffffffffff:ℕ) = 2^116-1 by norm_num,two_mod,shr]
  have : Nat.shiftRight (Src.chunk (Nat.div k 128)) (Nat.add 112 (Nat.mul 228 (Nat.mod k 128))) =
      Nat.shiftRight (Src.chunk (k/128)) (228*(k%128))/2^112 := by
    rw [shr,shr,Nat.div_div_eq_div_mul,←pow_add,Nat.add_comm];rfl
  rw [this,show (2:ℕ)^228 = 2^112*2^116 by norm_num,Nat.mod_mul_right_div_self]
theorem wO_eq (k : ℕ) : wO (entW k) = Src.wt k := by
  unfold wO Src.wt
  rw [entW_eq,show (5192296858534827628530496329220095:ℕ) = 2^112-1 by norm_num,two_mod,two_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]
  rfl
theorem upF_zero (w n : ℕ) : Src.upF w (Src.turnF n 0) = (w+w/67108864)+1 := by
  unfold Src.upF Src.turnF
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
  change (w*80000000000000000+79999999999999999)/80000000000000000+w/67108864+1 = w+w/67108864+1
  rw [show (w*80000000000000000+79999999999999999)/80000000000000000 = w by omega]
theorem tlN_eq (m : ℕ) : tlN m = Src.tlF m := by
  unfold tlN tl₁ Src.tlF Src.fhN
  rw [show Nat.shiftRight (entW (Nat.div m 5)) 112 = jO (entW (m/5)) from rfl,jO_eq]
  rw [show Nat.land (entW (Nat.div m 5)) 5192296858534827628530496329220095 = wO (entW (m/5)) from rfl,wO_eq]
  change tl₂ (Src.gapF (m/5)) _ (m%5) = cond (Nat.beq (m%5) 0) (Src.tlG (Src.gapF (m/5)) 0 0) (Src.tlG (Src.gapF (m/5)) (Src.upF (Src.wt (m/5)) (Src.turnF (m/5) 0)) (m%5))
  rw [upF_zero]
  cases h : Nat.beq (m%5) 0
  · rfl
  rw [Nat.eq_of_beq_eq_true h]
  unfold tl₂ Src.tlG
  simp only [Nat.mul_eq,Nat.zero_mul,Bool.cond_true]
theorem thN_eq (m : ℕ) : thN m = Src.thF m := by
  unfold thN th₁ Src.thF Src.flN
  rw [show Nat.shiftRight (entW (Nat.div m 5)) 112 = jO (entW (m/5)) from rfl,jO_eq]
  rw [show Nat.land (entW (Nat.div m 5)) 5192296858534827628530496329220095 = wO (entW (m/5)) from rfl,wO_eq]
  change th₂ (Src.gapF (m/5)) _ (m%5) _ = cond (Nat.beq (m%5) 0) (Src.thG (Src.gapF (m/5)) 0 0) (Src.thG (Src.gapF (m/5)) _ (m%5))
  cases h : Nat.beq (m%5) 0
  · rfl
  rw [Nat.eq_of_beq_eq_true h]
  unfold th₂ th₃ Src.thG
  simp only [Nat.mul_eq,Nat.zero_mul,Bool.cond_true]
theorem rec_cond {b : Bool} {X Y X' Y' : ℕ} (h : X = X') (h' : Y = Y') : (Bool.rec (motive := fun _ => ℕ) X Y b : ℕ) = cond b Y' X' := by
  subst h h';cases b <;> rfl
theorem qlP_eq (m : ℕ) : qlP m = Src.tlP m := rec_cond rfl (tlN_eq m)
theorem qhP_eq (m : ℕ) : qhP m = Src.thP m := rec_cond (thN_eq _) (thN_eq m)
theorem br₁ {c k X Y : ℕ} (h : c ≤ k) : (Bool.rec (motive := fun _ => ℕ) X Y (Nat.ble c k) : ℕ) = Y := by rw [ble_iff.mpr h]
theorem br₀ {c k X Y : ℕ} (h : k < c) : (Bool.rec (motive := fun _ => ℕ) X Y (Nat.ble c k) : ℕ) = X := by
  rw [show Nat.ble c k = false by rw [Bool.eq_false_iff];exact fun hh => absurd (ble_iff.mp hh) (not_le.mpr h)]
theorem qlo_of (m : ℕ) : Src.qlo (Int.ofNat m) = ((Src.tlP m:ℕ):ℤ) := by simp only [Src.qlo,Int.ofNat_eq_coe]
theorem qlo_neg (m : ℕ) : Src.qlo (Int.negSucc m) = ((Nat.sub 16268947644851398842265889446024042 (Src.thP (Nat.succ m)):ℕ):ℤ) := by
  simp only [Src.qlo,Int.ofNat_eq_coe]
theorem qhi_of (m : ℕ) : Src.qhi (Int.ofNat m) = ((Src.thP m:ℕ):ℤ) := by simp only [Src.qhi,Int.ofNat_eq_coe]
theorem qhi_neg (m : ℕ) : Src.qhi (Int.negSucc m) = ((Nat.sub 16268947644851398842291782391998185 (Src.tlP (Nat.succ m)):ℕ):ℤ) := by
  simp only [Src.qhi,Int.ofNat_eq_coe]
theorem qlB_a {k m : ℕ} (h : k = m+131072) : qlB k = qlP m := (br₁ (by omega)).trans (congrArg qlP (by rw [Nat.sub_eq];omega))
theorem qhB_a {k m : ℕ} (h : k = m+131072) : qhB k = qhP m := (br₁ (by omega)).trans (congrArg qhP (by rw [Nat.sub_eq];omega))
theorem qlB_b {k m : ℕ} (h : k+(m+1) = 131072) : qlB k = Nat.sub 16268947644851398842265889446024042 (qhP (m+1)) :=
  (br₀ (by omega)).trans (congrArg (fun a => Nat.sub 16268947644851398842265889446024042 (qhP a)) (by rw [Nat.sub_eq];omega))
theorem qhB_b {k m : ℕ} (h : k+(m+1) = 131072) : qhB k = Nat.sub 16268947644851398842291782391998185 (qlP (m+1)) :=
  (br₀ (by omega)).trans (congrArg (fun a => Nat.sub 16268947644851398842291782391998185 (qlP a)) (by rw [Nat.sub_eq];omega))
theorem qlB_eq {k : ℕ} {z : ℤ} (h : (k:ℤ) = z+131072) : ((qlB k:ℕ):ℤ) = Src.qlo z := by
  cases z with
  | ofNat m => rw [qlo_of,qlB_a (m:=m) (by rw [Int.ofNat_eq_coe] at h;omega),qlP_eq]
  | negSucc m => rw [qlo_neg,qlB_b (m:=m) (by rw [Int.negSucc_eq] at h;omega),qhP_eq]
theorem qhB_eq {k : ℕ} {z : ℤ} (h : (k:ℤ) = z+131072) : ((qhB k:ℕ):ℤ) = Src.qhi z := by
  cases z with
  | ofNat m => rw [qhi_of,qhB_a (m:=m) (by rw [Int.ofNat_eq_coe] at h;omega),qhP_eq]
  | negSucc m => rw [qhi_neg,qhB_b (m:=m) (by rw [Int.negSucc_eq] at h;omega),qlP_eq]

/-- The scale of the survival table. -/
structure Tail (κ : ℝ) : Prop where
  pos : 0 < κ
  lo : ∀ n : ℕ, (qlP ((n+1048575)/1048576):ℝ) ≤ κ*Q₀ (rn n)
  hi : ∀ n : ℕ, κ*Q₀ (rn n) ≤ qhP (n/1048576)
  loB : ∀ c L : ℕ, L ≤ c+137440002047 → (qlB ((c+137440002047-L)/1048576):ℝ) ≤ κ*Q₀ (rn c-rn L)
  hiB : ∀ c L : ℕ, L ≤ c+137438953472 → κ*Q₀ (rn c-rn L) ≤ qhB ((c+137438953472-L)/1048576)
theorem kup_nat (n : ℕ) : kup n = (((n+1048575)/1048576:ℕ):ℤ) := Red.nc_cup (d:=1048576) (by norm_num) rfl rfl
theorem tail_ok : ∃ κ, Tail κ := by
  obtain ⟨κ,h,_,hk⟩ := Src.src_fast
  have hlo : ∀ z : ℤ, (Src.qlo (kup z):ℝ) ≤ κ*Q₀ (rd z) := fun z =>
    ((hk (kup z)).1.1).trans (mul_le_mul_of_nonneg_left (tail_anti (le_kup z)) h.le)
  have hhi : ∀ z : ℤ, κ*Q₀ (rd z) ≤ (Src.qhi (kdn z):ℝ) := fun z =>
    (mul_le_mul_of_nonneg_left (tail_anti (kdn_le z)) h.le).trans (hk (kdn z)).1.2
  refine ⟨κ,h,?_,?_,?_,?_⟩
  · intro n
    have := hlo n
    rw [kup_nat,rn_rd] at this
    rw [qlP_eq]
    exact this
  · intro n
    have := hhi n
    rw [rn_rd] at this
    rw [qhP_eq]
    exact this
  · intro c L hL
    have := hlo ((c:ℤ)-L)
    rw [rd_sub,rn_rd,rn_rd] at this
    have e : (((c+137440002047-L)/1048576:ℕ):ℤ) = kup ((c:ℤ)-L)+131072 := by
      unfold kup cup
      omega
    have h' := qlB_eq e
    rw [←Int.cast_natCast (R:=ℝ),h']
    exact this
  intro c L hL
  have := hhi ((c:ℤ)-L)
  rw [rd_sub,rn_rd,rn_rd] at this
  have e : (((c+137438953472-L)/1048576:ℕ):ℤ) = kdn ((c:ℤ)-L)+131072 := by
    unfold kdn
    omega
  have h' := qhB_eq e
  rw [←Int.cast_natCast (R:=ℝ),h']
  exact this

/-! ### Exponentials -/
def rh (n : ℕ) : ℝ := (n:ℝ)/2199023255552000
theorem rh_rx (n : ℕ) : rx (n:ℤ) = rh n := by unfold rx rh;rw [Int.cast_natCast]
theorem rh_nn (n : ℕ) : 0 ≤ rh n := by unfold rh;positivity
theorem pp_eq (n w : ℕ) : pp n w = pB n w := rfl
theorem mm_eq (n w : ℕ) : mm n w = mB n w := rfl
theorem pp_up {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) : Real.exp (th n w/2) ≤ rh (Nat.succ (pp n w)) := by
  have := (Red.pB_ok hn hw).1;rwa [rh_rx] at this
theorem pp_dn {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) : rh (Nat.pred (pp n w)) ≤ Real.exp (th n w/2) := by
  have := (Red.pB_ok hn hw).2;rwa [rh_rx] at this
theorem mm_up {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) : Real.exp (-(th n w/2)) ≤ rh (Nat.succ (mm n w)) := by
  have := (Red.mB_ok hn hw).1;rwa [rh_rx] at this
theorem mm_dn {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) : rh (Nat.pred (mm n w)) ≤ Real.exp (-(th n w/2)) := by
  have := (Red.mB_ok hn hw).2;rwa [rh_rx] at this
theorem cx_ge (s P : ℕ) : rn s*rh P ≤ rn (cx s P) := by
  have h : ((s*P:ℕ):ℝ)/(2199023255552000:ℕ) ≤ ((cx s P:ℕ):ℝ) := div_up (by norm_num)
  push_cast at h
  unfold rn rh
  calc _ = (s:ℝ)*P/2199023255552000/2097152000 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)
theorem fx_le (s P : ℕ) : rn (fx s P) ≤ rn s*rh P := by
  have h : ((fx s P:ℕ):ℝ) ≤ ((s*P:ℕ):ℝ)/(2199023255552000:ℕ) := div_dn _ _
  push_cast at h
  unfold rn rh
  calc _ ≤ (s:ℝ)*P/2199023255552000/2097152000 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

/-! ### Far-field tables -/
theorem clip_nat (lo n : ℕ) : clip lo (Int.ofNat n) = if n ≤ lo then lo else if n ≤ 1000 then n else 1000 := by
  unfold clip
  simp only [seqN_eq]
  change cond (Nat.ble n lo) lo (cond (Nat.ble n 1000) n 1000) = _
  by_cases h₁ : n ≤ lo
  · rw [if_pos h₁,Nat.ble_eq_true_of_le h₁];rfl
  rw [if_neg h₁,show Nat.ble n lo = false by rw [Bool.eq_false_iff];exact fun h => h₁ (Nat.le_of_ble_eq_true h)]
  by_cases h₂ : n ≤ 1000
  · rw [if_pos h₂,Nat.ble_eq_true_of_le h₂];rfl
  rw [if_neg h₂,show Nat.ble n 1000 = false by rw [Bool.eq_false_iff];exact fun h => h₂ (Nat.le_of_ble_eq_true h)]
  rfl
theorem clip_ix {lo b n : ℕ} (h : lo+b = 1000) : clip lo (Int.ofNat n)-lo = (n-lo)-((n-lo)-b) := by
  rw [clip_nat];split_ifs <;> omega
theorem kapN_eq (d : ℕ) : kapN d = kapS (Int.ofNat (d/32768000)) := by
  unfold kapN kapS;rw [seqN_eq,show Nat.sub (clip _ (Int.ofNat (d/32768000))) _ = _ from clip_ix (b:=812) (by norm_num)];rfl
theorem extN_eq (d : ℕ) : extN d = extS (Int.ofNat (d/32768000)) := by
  unfold extN extS;rw [seqN_eq,show Nat.sub (clip _ (Int.ofNat (d/32768000))) _ = _ from clip_ix (b:=463) (by norm_num)];rfl
theorem farN_eq (d : ℕ) : farN d = farS (Int.ofNat (d/32768000)) := by
  unfold farN farS;rw [seqN_eq,show Nat.sub (clip _ (Int.ofNat (d/32768000))) _ = _ from clip_ix (b:=463) (by norm_num)];rfl
theorem capN_eq (d : ℕ) : capN d = capS (Int.ofNat (d/32768000)) := by
  unfold capN capS;rw [seqN_eq,show Nat.sub (clip _ (Int.ofNat (d/32768000))) _ = _ from clip_ix (b:=732) (by norm_num)];rfl
theorem ix_rn {d : ℕ} {x : ℝ} (h : rn d ≤ x) : ((Int.ofNat (d/32768000):ℤ):ℝ)/64 ≤ x := by
  refine le_trans ?_ h
  have := div_dn d 32768000
  rw [Int.ofNat_eq_coe,Int.cast_natCast]
  unfold rn
  push_cast at this
  linarith
theorem kap_le {d : ℕ} {x : ℝ} (hx : 2.94 ≤ x) (h : rn d ≤ x) : (x+2/x)*bell x ≤ (kapN d:ℝ)/2^80 := by
  have := Col.kap_tab (Int.ofNat (d/32768000)) x hx (ix_rn h)
  rw [kapN_eq,kapS_eq];exact this
theorem ext_le {d : ℕ} {x : ℝ} (hx : 8.4 ≤ x) (h : rn d ≤ x) : 25*((x-0.131)^2+3)*bell (x-0.131) ≤ (extN d:ℝ)/2^80 := by
  have := Col.ext_tab (Int.ofNat (d/32768000)) x hx (ix_rn h)
  rw [extN_eq,Red.extS_eq];exact this
theorem far_le {d : ℕ} {x : ℝ} (hx : 8.4 ≤ x) (h : rn d ≤ x) : 8.84*Real.exp (-x^2/8)*farPolynomial (x+1) ≤ (farN d:ℝ)/2^80 := by
  have := Col.far_tab (Int.ofNat (d/32768000)) x hx (ix_rn h)
  rw [farN_eq,Red.farS_eq];exact this
theorem cap_le {d : ℕ} {x : ℝ} (hx : 4.2 ≤ x) (h : rn d ≤ x) : capKernel (x-Adjacent.margin x) ≤ (capN d:ℝ)/2^80 := by
  have := Col.cap_tab (Int.ofNat (d/32768000)) x hx (ix_rn h)
  rw [capN_eq,Red.capS_eq];exact this
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
end
end

/- Source module: N17B -/
@[expose] public section

/-! Fast E.17: what the numbers of an interval mean, the states, and one-sided force bounds. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim)
open Red (find find_at pick_in split_e colI blt_iff ble_iff dn_nat up_nat dn_mono_nn dn_mono_np up_neg)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The numbers of `C` belong to the interval `x`, whose ends are `c₁` and `c₂`. -/
structure FB (C : FN) (x : Env) (c₁ c₂ : ℕ) : Prop where
  c₁e : x.k.c.lo = (c₁:ℤ)
  c₂e : x.k.c.hi = (c₂:ℤ)
  c₂s : c₂ ≤ 72351744000
  ca : C.ca = c₁+137440002047
  cr : C.cr = c₁
  cx : C.cx = c₂+137438953472
  cy : C.cy = c₂+1048575
  l₁ : x.k.l.lo = (C.l₁:ℤ)
  l₂ : x.k.l.hi = (C.l₂:ℤ)
  r₁ : x.k.r.lo = (C.r₁:ℤ)
  r₂ : x.k.r.hi = (C.r₂:ℤ)
  a₁ : x.k.va.lo = (C.a₁:ℤ)
  a₂ : x.k.va.hi = (C.a₂:ℤ)
  b₁ : x.k.vb.lo = (C.b₁:ℤ)
  b₂ : x.k.vb.hi = (C.b₂:ℤ)
  a₃ : C.a₁ ≤ C.a₂
  b₃ : C.b₁ ≤ C.b₂
  a₄ : C.a₂ ≤ Risk.vz x.cls
  b₄ : C.b₂ ≤ Risk.vz x.cls
  Qa : C.Qa = qhP (c₁/1048576)
  Qb : C.Qb = qlP ((c₁+1048575)/1048576)
  Qc : C.Qc = qhP (c₂/1048576)
  Qd : C.Qd = qlP ((c₂+1048575)/1048576)
  pb : 0 < C.Qb
  pd : 0 < C.Qd
  P₁ : x.k.piece.lo = (C.P₁:ℤ)
  P₂ : x.k.piece.hi = (C.P₂:ℤ)
  t₁ : (C.t₁:ℤ) = 68719476736-x.k.tau.hi
  t₂ : 68719476736-x.k.tau.lo ≤ (C.t₂:ℤ)
  Bm : x.k.Bm = (C.Bm:ℤ)
  sl : (C.sl:ℤ) = max 8808038400 (x.k.gl-1048576000)-1048576000
  sr : (C.sr:ℤ) = max 8808038400 (x.k.gr-1048576000)-1048576000
  E : x.k.E = (C.E:ℤ)
  q₁ : x.k.q₁ = (C.q₁:ℤ)
  q₂ : x.k.q₂ = (C.q₂:ℤ)
  q₃ : x.k.q₃ = (C.q₃:ℤ)
  j₁ : (C.j₁:ℤ) = if 32505856000 ≤ x.k.c.lo then 9646899200 else 8808038400
  j₂ : (C.j₂:ℤ) = if 13526630400 ≤ x.k.c.lo then 1279262720 else 2097152000
  el : x.east.lo = (C.el:ℤ)
  eh : x.east.hi+247464 = (C.eh:ℤ)
  wl : x.west.lo = (C.wl:ℤ)
  wh : x.west.hi+247464 = (C.wh:ℤ)
  vL : 84*x.VL = (C.vL:ℤ)
  vR : 84*x.VR = (C.vR:ℤ)
  i₁ : C.i₁ = c₁/5242880
  w₁ : C.w₁ = Src.wt (c₁/5242880)
  J₁ : C.J₁ = Src.jt (c₁/5242880)
  i₂ : C.i₂ = (c₂+5242879)/5242880
  w₂ : C.w₂ = Src.wt ((c₂+5242879)/5242880)
  J₂ : C.J₂ = Src.jt ((c₂+5242879)/5242880)
  m₁ : x.k.L₀ = (C.m₁:ℤ)
  m₂ : x.k.U₀ = (C.m₂:ℤ)
  m₃ : x.k.R₀ = (C.m₃:ℤ)
  m₄ : x.k.S₀ = (C.m₄:ℤ)
  n₁ : 0 < C.m₁
  n₃ : 0 < C.m₃
  n₂ : C.m₂ ≤ 68719476736
  n₄ : C.m₄ ≤ 68719476736
  Bs : C.Bm ≤ 14680064000000000
  pr : qhB ((C.cx-C.m₂)/1048576)*2097152000 ≤ (C.Bm+2097152000)*C.Qd

/-- The actual cut lies in the box; the offset has the bias `2^36`. -/
structure Hs (x : Cut) (g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Prop where
  g₁ : rn g₁ ≤ x.g
  g₂ : x.g ≤ rn g₂
  o₁ : rn o₁ ≤ x.e+32.768
  o₂ : x.e+32.768 ≤ rn o₂
  d₁ : rn d₁ ≤ x.dl
  d₂ : x.dl ≤ rn d₂
  e₁ : rn e₁ ≤ x.dr
  e₂ : x.dr ≤ rn e₂
  L₁ : rn L₁ ≤ x.L
  L₂ : x.L ≤ rn L₂
  R₁ : rn R₁ ≤ x.R
  R₂ : x.R ≤ rn R₂
/-- The box lies in the widths of the interval. -/
structure Iv (C : FN) (g₁ L₁ L₂ R₁ R₂ : ℕ) : Prop where
  g : 8808038400 ≤ g₁
  l₁ : C.m₁ ≤ L₁
  l₂ : L₂ ≤ C.m₂
  r₁ : C.m₃ ≤ R₁
  r₂ : R₂ ≤ C.m₄

variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ}

/-! ### Columns -/
theorem fd_lt (v j : ℕ) : fd v j < 281474976710656 := by
  unfold fd
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
theorem claim_fd (v j : ℕ) : claim v j = (fd v j:ℤ)-140737488355328 := by
  unfold claim fd
  rw [Col.zd_eq,Int.subNatNat_eq_coe]
  rfl
theorem term_lo {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (x : ℕ) :
    ((a₁*(x-140737488355328)/2097152000:ℕ):ℤ)-(((a₂*(140737488355328-x)+2097151999)/2097152000:ℕ):ℤ) =
      min (dn a₁ ((x:ℤ)-140737488355328)) (dn a₂ ((x:ℤ)-140737488355328)) := by
  have h' : (a₁:ℤ) ≤ a₂ := by exact_mod_cast h
  rcases le_total 140737488355328 x with hx|hx
  · have e : (x:ℤ)-140737488355328 = ((x-140737488355328:ℕ):ℤ) := by omega
    rw [e,min_eq_left (dn_mono_nn h' (Int.natCast_nonneg _)),dn_nat,Nat.sub_eq_zero_of_le hx,
      Nat.mul_zero,Nat.zero_add,Nat.div_eq_of_lt (show 2097151999 < 2097152000 by decide),Nat.cast_zero,sub_zero]
  have e : (x:ℤ)-140737488355328 = -((140737488355328-x:ℕ):ℤ) := by omega
  rw [e,min_eq_right (dn_mono_np h' (by simp)),Nat.sub_eq_zero_of_le hx,←up_nat,up_neg]
  norm_num
theorem term_hi {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (x : ℕ) :
    max (up a₁ ((x:ℤ)-140737488355328)) (up a₂ ((x:ℤ)-140737488355328)) =
    (((a₂*(x-140737488355328)+2097151999)/2097152000:ℕ):ℤ)-((a₁*(140737488355328-x)/2097152000:ℕ):ℤ) := by
  have h' : (a₁:ℤ) ≤ a₂ := by exact_mod_cast h
  rcases le_total 140737488355328 x with hx|hx
  · have e : (x:ℤ)-140737488355328 = ((x-140737488355328:ℕ):ℤ) := by omega
    rw [e,max_eq_right (by rw [up_neg,up_neg];exact neg_le_neg (dn_mono_np h' (neg_nonpos.mpr (Int.natCast_nonneg _)))),up_nat,Nat.sub_eq_zero_of_le hx,
      Nat.mul_zero,Nat.zero_div,Nat.cast_zero,sub_zero]
  have e : (x:ℤ)-140737488355328 = -((140737488355328-x:ℕ):ℤ) := by omega
  rw [e,up_neg,up_neg,neg_neg,max_eq_left (neg_le_neg (dn_mono_nn h' (Int.natCast_nonneg _))),dn_nat,Nat.sub_eq_zero_of_le hx]
  norm_num
theorem cost_ge (x : ℕ) : cup (4*((x:ℤ)-140737488355328)) 10000 ≤ (((4*(x-140737488355328)+9999)/10000:ℕ):ℤ) := by
  unfold cup;omega
theorem part_le {a x : ℕ} (h : a ≤ 2097152000) : (a*(140737488355328-x)+2097151999)/2097152000 ≤ 140737488355328 := by
  have h₁ : a*(140737488355328-x) ≤ 2097152000*140737488355328 := Nat.mul_le_mul h (Nat.sub_le _ _)
  omega
theorem fl₁_le (h : C.a₁ ≤ C.a₂) (h' : C.b₁ ≤ C.b₂) (ha : C.a₂ ≤ 2097152000) (hb : C.b₂ ≤ 2097152000) (v : ℕ) :
    ((fl₁ C v:ℕ):ℤ) ≤ 9223372036854775808000+(colI v).floor ⟨C.a₁,C.a₂⟩ ⟨C.b₁,C.b₂⟩ := by
  unfold fl₁ fl₂ IC.floor colI
  simp only [claim_fd,←term_lo h,←term_lo h']
  have := cost_ge (fd v 6)
  have h₁ := part_le (x:=fd v 2) ha
  have h₂ := part_le (x:=fd v 4) hb
  have h₃ := fd_lt v 6
  change (((9223372036854775808000+fd v 0+C.a₁*(fd v 2-140737488355328)/2097152000+C.b₁*(fd v 4-140737488355328)/2097152000-
    (140737488355328+(C.a₂*(140737488355328-fd v 2)+2097151999)/2097152000+(C.b₂*(140737488355328-fd v 4)+2097151999)/2097152000+
      (4*(fd v 6-140737488355328)+9999)/10000):ℕ)):ℤ) ≤ _
  generalize C.a₁*(fd v 2-140737488355328)/2097152000 = y₁ at *
  generalize C.b₁*(fd v 4-140737488355328)/2097152000 = y₂ at *
  generalize (C.a₂*(140737488355328-fd v 2)+2097151999)/2097152000 = y₃ at *
  generalize (C.b₂*(140737488355328-fd v 4)+2097151999)/2097152000 = y₄ at *
  omega
theorem ro₁_ge (h : C.a₁ ≤ C.a₂) (h' : C.b₁ ≤ C.b₂) (v : ℕ) :
    9223372036854775808000+(colI v).roof ⟨C.a₁,C.a₂⟩ ⟨C.b₁,C.b₂⟩ ≤ ((ro₁ C v:ℕ):ℤ) := by
  unfold ro₁ ro₂ IC.roof colI
  simp only [claim_fd,term_hi h,term_hi h']
  have := cost_ge (fd v 6)
  change _ ≤ (((9223372036854775808000+fd v 1+(C.a₂*(fd v 3-140737488355328)+2097151999)/2097152000+(C.b₂*(fd v 5-140737488355328)+2097151999)/2097152000+
      (4*(fd v 6-140737488355328)+9999)/10000-(140737488355328+C.a₁*(140737488355328-fd v 3)/2097152000+C.b₁*(140737488355328-fd v 5)/2097152000):ℕ)):ℤ)
  generalize (C.a₂*(fd v 3-140737488355328)+2097151999)/2097152000 = y₁ at *
  generalize (C.b₂*(fd v 5-140737488355328)+2097151999)/2097152000 = y₂ at *
  generalize C.a₁*(140737488355328-fd v 3)/2097152000 = y₃ at *
  generalize C.b₁*(140737488355328-fd v 5)/2097152000 = y₄ at *
  omega

theorem mesh_dn {s w F F' : ℕ} {f g : ℤ} (hw : w ≤ 512) (h : (F:ℤ) ≤ 9223372036854775808000+f) (h' : (F':ℤ) ≤ 9223372036854775808000+g) :
    ((s*((512-w)*F+w*F')/4294967296000:ℕ):ℤ) ≤ meshLo s w f g+s*1099511627776 := by
  have e : ((512-w:ℕ):ℤ) = 512-w := by omega
  unfold meshLo mix
  rw [←Int.add_mul_ediv_right _ _ (by norm_num : (2048*2097152000:ℤ) ≠ 0)]
  push_cast
  rw [e]
  refine Int.ediv_le_ediv (by norm_num) ?_
  have h₁ : (512-(w:ℤ))*F ≤ (512-w)*(9223372036854775808000+f) := mul_le_mul_of_nonneg_left h (by omega)
  have h₂ : (w:ℤ)*F' ≤ w*(9223372036854775808000+g) := mul_le_mul_of_nonneg_left h' (by omega)
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Int.natCast_nonneg s)
  refine h₃.trans (le_of_eq ?_)
  ring
theorem mesh_up {s w F F' : ℕ} {f g : ℤ} (hw : w ≤ 512) (h : 9223372036854775808000+f ≤ (F:ℤ)) (h' : 9223372036854775808000+g ≤ (F':ℤ)) :
    meshHi s w f g+s*1099511627776 ≤ (((s*((512-w)*F+w*F')+4294967295999)/4294967296000:ℕ):ℤ) := by
  have e : ((512-w:ℕ):ℤ) = 512-w := by omega
  have h₀ : (((s*((512-w)*F+w*F')+4294967295999)/4294967296000:ℕ):ℤ) = cup (s*((512-w)*F+w*F')) 4294967296000 := by
    refine (Red.nc_cup (d:=4294967296000) (by norm_num) ?_ rfl).symm
    push_cast
    rw [e]
  rw [h₀]
  unfold meshHi mix cup
  have e₁ : -(-(s*((512-(w:ℤ))*f+w*g))/(2048*2097152000))+s*1099511627776 =
      -((-(s*((512-(w:ℤ))*f+w*g))+(-(s*1099511627776))*(2048*2097152000))/(2048*2097152000)) := by
    rw [Int.add_mul_ediv_right _ _ (by norm_num : (2048*2097152000:ℤ) ≠ 0)];ring
  rw [e₁]
  refine neg_le_neg (Int.ediv_le_ediv (by norm_num) ?_)
  have h₁ : (512-(w:ℤ))*(9223372036854775808000+f) ≤ (512-w)*F := mul_le_mul_of_nonneg_left h (by omega)
  have h₂ : (w:ℤ)*(9223372036854775808000+g) ≤ w*F' := mul_le_mul_of_nonneg_left h' (by omega)
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Int.natCast_nonneg s)
  have h₄ := neg_le_neg h₃
  refine h₄.trans (le_of_eq ?_)
  ring

/-- The two columns of a hint without a violation. -/
theorem cols_ok (hT : C.T.Good) {e w s g₁ g₂ : ℕ} (h : bad₂ C e w s g₁ g₂ = 0) :
    w ≤ 512 ∧ 0 < s ∧ (Nat.land e 255) < 180 ∧ ∃ v v', colE C e 0 = v ∧ colE C e 1 = v' ∧
      ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ], Narrow ρ 0.0102 → Narrow ξ 0.0102 →
        ∀ y ∈ Icc (rn g₁) (rn g₂), (colI v).re.holds ρ ξ y (tn (Nat.land e 255)) ∧ (colI v').re.holds ρ ξ y (tn (Nat.land e 255)+0.1) := by
  unfold bad₂ gLo gHi bad at h
  have hb : blk C e = find C.T (Nat.shiftRight e 8) := by unfold blk;rw [seqN_eq]
  simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq] at h
  cases hf : find C.T (Nat.shiftRight e 8) with
  | node => rw [hb,hf] at h;exact absurd h (by simp)
  | leaf R G n₀ V k =>
    rw [hb,hf] at h
    change 2097152*(G-R)-g₁+(g₂-2097152*(G+R))+bad₁ R G n₀ k (Nat.land e 255)+(w-512+(1-s)) = 0 at h
    unfold bad₁ at h
    simp only [Nat.add_eq,Nat.sub_eq] at h
    generalize hn : Nat.land e 255 = n at *
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ : 2097152*(G-R) ≤ g₁ ∧ g₂ ≤ 2097152*(G+R) ∧ n₀ ≤ n ∧ n+2 ≤ n₀+k ∧ n < 180 ∧ R ≤ G ∧ w ≤ 512 ∧ 0 < s := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
    obtain ⟨s₁,s₂⟩ := split_e hn.symm h₅
    have a₁ : Col.entOf C.T e = ⟨Col.gapOf R G,n,colI (colV V (n-n₀))⟩ := by
      change C.T.at _ _ = _
      rw [find_at,hn,hf]
      exact pick_in h₃ (by omega)
    have a₂ : Col.entOf C.T (e+1) = ⟨Col.gapOf R G,n+1,colI (colV V (n+1-n₀))⟩ := by
      change C.T.at _ _ = _
      rw [find_at,s₁,s₂,hf]
      exact pick_in (by omega) (by omega)
    refine ⟨h₇,h₈,h₅,colV V (n-n₀),colV V (n+1-n₀),?_,?_,?_⟩
    · unfold colE;rw [hb,hf,hn];rfl
    · unfold colE;rw [hb,hf,hn];rfl
    intro ρ ξ _ _ hρ hξ y hy
    have e₁ := Col.entOf_ok hT e ρ ξ hρ hξ y
    have e₂ := Col.entOf_ok hT (e+1) ρ ξ hρ hξ y
    rw [a₁] at e₁
    rw [a₂] at e₂
    have hG : (Col.gapOf R G).re.has y := by
      have f₁ : ((G:ℤ)-R)*2097152 ≤ (g₁:ℤ) := by
        have : ((2097152*(G-R):ℕ):ℤ) ≤ g₁ := by exact_mod_cast h₁
        push_cast [Nat.cast_sub h₆] at this;linarith
      have f₂ : (g₂:ℤ) ≤ ((G:ℤ)+R)*2097152 := by
        have : (g₂:ℤ) ≤ ((2097152*(G+R):ℕ):ℤ) := by exact_mod_cast h₂
        push_cast at this;linarith
      constructor
      · refine (rd_mono f₁).trans ?_
        rw [rn_rd];exact hy.1
      refine le_trans ?_ (rd_mono f₂)
      rw [rn_rd];exact hy.2
    have e₂' := e₂ hG
    simp only [tn_succ] at e₂'
    exact ⟨e₁ hG,e₂'⟩

/-! ### One-sided force bounds -/
theorem stencil_lo {F : ForceFrame} (s : Spot G TT a p q) (hs : F.valid) (hl : 0 < F.L) (hr : 0 < F.R)
    (hx : F.hit (leftN s.ht a) a p q (μ TT p q-μ TT a p) (μ TT a p-μ TT (leftN s.ht a) a) (rightGap s.ht p q))
    {u : Stencil} (hu : u.valid F F.b F.j) : F.pressureLo u ≤ averageForce classical TT p := by
  have ho := orientations_of_passages all_passages103
  have h₀ := ForceFrame.physical s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm hs hx
  obtain ⟨w,x⟩ := pair s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm
  have h₁ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw.1 (s.hn.1.le.trans s.hw.2) s.ha s.hp s.hn
  have h₂ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) (s.hw.1.trans s.hm.1.le) s.hw.2 s.hp s.hq s.hm
  obtain ⟨hc',hg,hL,hR,_⟩ := hx
  have h₃ := (stencil_mesh s.ht w x h₁ h₂ hc' hg hL hR hl hr hu).1
  exact (sub_le_sub_right h₃ _).trans h₀.1
theorem stencil_hi {F : ForceFrame} (s : Spot G TT a p q) (hs : F.valid) (hl : 0 < F.L) (hr : 0 < F.R)
    (hx : F.hit (leftN s.ht a) a p q (μ TT p q-μ TT a p) (μ TT a p-μ TT (leftN s.ht a) a) (rightGap s.ht p q))
    {u : Stencil} {b j : ℝ} (hu : u.valid F b j) (hb : F.B ≤ b) (hj : F.J ≤ j) (eb : b = F.B) (ej : j = F.J) :
    averageForce classical TT p ≤ F.pressureHi u := by
  subst eb ej
  have ho := orientations_of_passages all_passages103
  have h₀ := ForceFrame.physical s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm hs hx
  obtain ⟨w,x⟩ := pair s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm
  have h₁ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw.1 (s.hn.1.le.trans s.hw.2) s.ha s.hp s.hn
  have h₂ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) (s.hw.1.trans s.hm.1.le) s.hw.2 s.hp s.hq s.hm
  obtain ⟨hc',hg,hL,hR,_⟩ := hx
  have h₃ := (stencil_mesh s.ht w x h₁ h₂ hc' hg hL hR hl hr hu).2
  exact h₀.2.trans (add_le_add h₃ le_rfl)
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
end
end

/- Source module: N17C -/
@[expose] public section

/-! Fast E.17: the losses and the source part in natural numbers. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ}

theorem rn_mul_up (a b : ℕ) : rn a*rn b ≤ rn ((a*b+2097151999)/2097152000) := by
  have h : ((a*b:ℕ):ℝ)/(2097152000:ℕ) ≤ (((a*b+2097151999)/2097152000:ℕ):ℝ) := div_up (by norm_num)
  push_cast at h
  unfold rn
  calc _ = (a:ℝ)*b/2097152000/2097152000 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
theorem rn_mul_dn (a b : ℕ) : rn (a*b/2097152000) ≤ rn a*rn b := by
  have h : ((a*b/2097152000:ℕ):ℝ) ≤ ((a*b:ℕ):ℝ)/(2097152000:ℕ) := div_dn _ _
  push_cast at h
  unfold rn
  calc _ ≤ (a:ℝ)*b/2097152000/2097152000 := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
    _ = _ := by ring
theorem rn_frac_up (a : ℕ) {d : ℕ} (hd : 0 < d) : (a:ℝ)/d ≤ rn ((a*2097152000+(d-1))/d) := by
  have h := div_up (n:=a*2097152000) hd
  unfold rn
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) h
  push_cast;ring
theorem rn_frac_dn (a d : ℕ) : rn (a*2097152000/d) ≤ (a:ℝ)/d := by
  have h := div_dn (a*2097152000) d
  unfold rn
  rw [div_le_iff₀ (by norm_num)]
  refine h.trans (le_of_eq ?_)
  push_cast;ring
theorem rn_sub_le {a b : ℕ} {y : ℝ} (h : rn a-rn b ≤ y) (h₀ : 0 ≤ y) : rn (a-b) ≤ y := by
  rcases le_total b a with hh|hh
  · rw [rn_sub hh];exact h
  rw [Nat.sub_eq_zero_of_le hh]
  exact (by norm_num [rn] : rn 0 ≤ 0).trans h₀
theorem rn_half_up (g : ℕ) : rn g/2 ≤ rn ((g+1)/2) := by
  have : (g:ℝ) ≤ 2*(((g+1)/2:ℕ):ℝ) := by exact_mod_cast (by omega : g ≤ 2*((g+1)/2))
  unfold rn;linarith
theorem rn_half_dn (g : ℕ) : rn (g/2) ≤ rn g/2 := by
  have : 2*((g/2:ℕ):ℝ) ≤ g := by exact_mod_cast (by omega : 2*(g/2) ≤ g)
  unfold rn;linarith
theorem Qp (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _

/-! ### The survival numbers of the interval -/
theorem FB.hQa (f : FB C x c₁ c₂) (t : Tail κ) : κ*Q₀ (rn c₁) ≤ C.Qa := by rw [f.Qa];exact t.hi c₁
theorem FB.hQb (f : FB C x c₁ c₂) (t : Tail κ) : (C.Qb:ℝ) ≤ κ*Q₀ (rn c₁) := by rw [f.Qb];exact t.lo c₁
theorem FB.hQc (f : FB C x c₁ c₂) (t : Tail κ) : κ*Q₀ (rn c₂) ≤ C.Qc := by rw [f.Qc];exact t.hi c₂
theorem FB.hQd (f : FB C x c₁ c₂) (t : Tail κ) : (C.Qd:ℝ) ≤ κ*Q₀ (rn c₂) := by rw [f.Qd];exact t.lo c₂
theorem FB.lo (f : FB C x c₁ c₂) : rd x.k.c.lo = rn c₁ := by rw [f.c₁e,rn_rd]
theorem FB.hi (f : FB C x c₁ c₂) : rd x.k.c.hi = rn c₂ := by rw [f.c₂e,rn_rd]
theorem FB.pos (f : FB C x c₁ c₂) {s : Spot G TT a p q} (kn : Known s x.k) : p ∈ Icc (rn c₁) (rn c₂) := by
  have := kn.pos
  rw [←f.lo,←f.hi];exact this
theorem FB.prior (f : FB C x c₁ c₂) (t : Tail κ) {L : ℕ} (h : L ≤ C.m₂) : priorRatio (rn c₂-rn L) (rn c₂) ≤ rn C.Bm := by
  have h₁ := t.hiB c₂ C.m₂ (by have := f.n₂;omega)
  have h₂ : (qhB ((C.cx-C.m₂)/1048576):ℝ)*2097152000 ≤ (C.Bm+2097152000)*C.Qd := by exact_mod_cast f.pr
  rw [f.cx] at h₂
  have h₃ := f.hQd t
  have h₄ : Q₀ (rn c₂-rn L) ≤ Q₀ (rn c₂-rn C.m₂) := tail_anti (by linarith only [rn_mono h])
  have h₅ := Qp (rn c₂)
  have h₆ : (0:ℝ) ≤ C.Bm := Nat.cast_nonneg _
  unfold priorRatio
  rw [div_le_iff₀ h₅]
  have h₇ : κ*(Q₀ (rn c₂-rn C.m₂)*2097152000) ≤ κ*((C.Bm+2097152000)*Q₀ (rn c₂)) := by
    have := mul_le_mul_of_nonneg_left h₃ (by linarith only [h₆] : (0:ℝ) ≤ C.Bm+2097152000)
    linarith only [this,h₂,h₁]
  have h₈ := le_of_mul_le_mul_left h₇ t.pos
  have e : rn C.Bm*Q₀ (rn c₂) = C.Bm*Q₀ (rn c₂)/2097152000 := by unfold rn;ring
  rw [e,le_div_iff₀ (by norm_num)]
  linarith only [h₈,mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2097152000)]
theorem FB.Bs' (f : FB C x c₁ c₂) : rn C.Bm ≤ 7*10^6 := (rn_mono f.Bs).trans (by unfold rn;norm_num)

/-! ### Losses -/
theorem gridL {g : ℕ} (h : 8808038400 ≤ g) : 4194304*(g/4194304) ≤ g ∧ 8808038400 ≤ 4194304*(g/4194304) := by omega
theorem sepN_ok {g s : ℕ} {z : ℤ} (h : (s:ℤ) = max 8808038400 (z-1048576000)-1048576000) {y : ℝ} (hy : rn g ≤ y) :
    rn (sepN g s) ≤ separation y (rd z) := by
  have e : ((sepN g s:ℕ):ℤ) = sep g z := by
    unfold sepN sep
    change ((17616076800+(g+s-17616076800):ℕ):ℤ) = _
    rw [nmax,Nat.cast_max,Nat.cast_add,h]
    congr 1
    ring
  rw [←rn_rd,e,sep_ok]
  refine separation_le ?_ le_rfl
  rw [rn_rd];exact hy
theorem sep_big (y z : ℝ) : 8.4 ≤ separation y z := le_max_left _ _
theorem jump_nat (f : FB C x c₁ c₂) {g : ℕ} (hg : 8808038400 ≤ g) {y : ℝ} (hy : rn g ≤ y) :
    rn (C.j₁+(g-C.j₂-C.j₁)-545259520) ≤ baseJump (rn c₁) y-0.26 := by
  have h₁ := f.j₁
  have h₂ := f.j₂
  have h₃ : 8808038400 ≤ C.j₁ := by split_ifs at h₁ <;> omega
  have h₄ : C.j₂ ≤ g := by split_ifs at h₂ <;> omega
  have e : ((C.j₁+(g-C.j₂-C.j₁):ℕ):ℤ) = jump x.k.c.lo g := by
    rw [nmax,Nat.cast_max,Nat.cast_sub h₄,h₁,h₂];rfl
  have k : rn 545259520 = 0.26 := by norm_num [rn]
  rw [rn_sub (by rw [nmax];exact (by omega : 545259520 ≤ C.j₁).trans (le_max_left _ _)),k,←rn_rd,e,jump_ok,f.lo]
  refine sub_le_sub_right (jump_le le_rfl ?_) _
  rw [rn_rd];exact hy
theorem jump_big (l g : ℝ) : 4.2 ≤ baseJump l g := le_max_of_le_left (by split <;> norm_num)
theorem eps_le : (10:ℝ)^(-11:ℤ) ≤ rn 1 := by norm_num [rn]

/-- The prior mass of the box. -/
theorem FB.mBd_ok (f : FB C x c₁ c₂) (t : Tail κ) {L qx : ℕ} (h : L ≤ C.m₂) (hq : qx = qhB ((c₂+137438953472-L)/1048576)) :
    priorRatio (rn c₂-rn L) (rn c₂) ≤ rn (mBd C qx) := by
  unfold mBd
  change _ ≤ rn (C.Bm-(C.Bm-(ce₁ (qx*2097152000) C.Qd-2097152000)))
  rw [nmin,rn_min]
  refine le_min (f.prior t h) ?_
  have h₁ := t.hiB c₂ L (by have := f.n₂;omega)
  rw [←hq] at h₁
  have pd : (0:ℝ) < C.Qd := by exact_mod_cast f.pd
  have h₂ : Q₀ (rn c₂-rn L)/Q₀ (rn c₂) ≤ (qx:ℝ)/C.Qd := by
    rw [←mul_div_mul_left (Q₀ (rn c₂-rn L)) _ t.pos.ne']
    exact div_le_div₀ (Nat.cast_nonneg _) h₁ pd (f.hQd t)
  have h₃ : (qx:ℝ)/C.Qd ≤ rn (ce₁ (qx*2097152000) C.Qd) := rn_frac_up qx f.pd
  have h₄ := rn_sub_ge (ce₁ (qx*2097152000) C.Qd) 2097152000
  have h₅ : rn 2097152000 = 1 := by norm_num [rn]
  unfold priorRatio
  rw [sub_div,div_self (Qp _).ne']
  linarith only [h₂,h₃,h₄,h₅]
theorem mBd_le (qx : ℕ) : mBd C qx ≤ C.Bm := Nat.sub_le _ _
theorem ded_ok (f : FB C x c₁ c₂) (num : x.k.Num) {Bn g₁ g₂ : ℕ} (hg : 8808038400 ≤ g₁) {b j : ℝ} (b₀ : 0 ≤ b) (j₀ : 0 ≤ j)
    (b₁ : b ≤ rn Bn) (j₁ : j ≤ 1) :
    contactLoss (rn g₂) (rn Bn) 1 (baseJump (rn c₁) (rn g₁))+
      exteriorLoss (rn c₂) (min (separation (rn g₁) (rd x.k.gl)) (separation (rn g₁) (rd x.k.gr)))+
      outsideBox j (rn g₁) (rn g₂)+outsideBox b (rn g₁) (rn g₂)+10^(-11:ℤ) ≤
    rn ((g₂+2097152000)*((Bn+2097152000)*lsA C (g₁/4194304))/202824096036516704239472512860160000+lsB C (g₁/4194304)) := by
  obtain ⟨h₁,h₂⟩ := gridL hg
  set g := 4194304*(g₁/4194304) with hgd
  have hy := rn_mono h₁
  -- the three tables
  have k₁ := kap_le (by linarith only [jump_big (rn c₁) (rn g₁)]) (jump_nat f h₂ hy)
  have g4 : 4.2 ≤ rn g₁ := le_trans (by norm_num [rn]) (rn_mono hg)
  have k₂ := cap_le g4 hy
  have sL := sepN_ok f.sl hy
  have sR := sepN_ok f.sr hy
  have k₃ : 25*((min (separation (rn g₁) (rd x.k.gl)) (separation (rn g₁) (rd x.k.gr))-0.131)^2+3)*
      bell (min (separation (rn g₁) (rd x.k.gl)) (separation (rn g₁) (rd x.k.gr))-0.131) ≤
      (extN (mnE (sepN g C.sl) (sepN g C.sr)):ℝ)/2^80 := by
    refine ext_le (le_min (sep_big _ _) (sep_big _ _)) ?_
    unfold mnE
    change rn (sepN g C.sl-(sepN g C.sl-sepN g C.sr)) ≤ _
    rw [nmin,rn_min]
    exact min_le_min sL sR
  have hE := num.E
  rw [f.hi,f.E,rn_rd] at hE
  -- numbers
  have eA : lsA C (g₁/4194304) = (1000*kapN (C.j₁+(g-C.j₂-C.j₁)-545259520)+1451*capN g) := rfl
  have eB : lsB C (g₁/4194304) = (C.E*extN (mnE (sepN g C.sl) (sepN g C.sr))+1208925819614629174706175)/1208925819614629174706176+2 := rfl
  rw [eA,eB]
  set K := kapN (C.j₁+(g-C.j₂-C.j₁)-545259520)
  set P := capN g
  set X := extN (mnE (sepN g C.sl) (sepN g C.sr))
  have n₁ := div_lt (n:=(g₂+2097152000)*((Bn+2097152000)*(1000*K+1451*P))) (d:=202824096036516704239472512860160000) (by norm_num)
  have n₂ : ((C.E*X:ℕ):ℝ)/(1208925819614629174706176:ℕ) ≤ (((C.E*X+1208925819614629174706175)/1208925819614629174706176:ℕ):ℝ) := div_up (by norm_num)
  generalize (g₂+2097152000)*((Bn+2097152000)*(1000*K+1451*P))/202824096036516704239472512860160000 = N₁ at n₁ ⊢
  generalize (C.E*X+1208925819614629174706175)/1208925819614629174706176 = N₂ at n₂ ⊢
  have hA : 0 ≤ rn g₂+1 := by have := rn_nn g₂;linarith only [this]
  have hB : 0 ≤ rn Bn+1 := by have := rn_nn Bn;linarith only [this]
  have hq : 0 < Q₀ (rn c₂) := Qp _
  -- the three real bounds
  have r₁ : contactLoss (rn g₂) (rn Bn) 1 (baseJump (rn c₁) (rn g₁)) ≤ (rn g₂+1)*(rn Bn+1)/0.08*((K:ℝ)/2^80) := by
    rw [contactLoss,mul_assoc (_/0.08)]
    exact mul_le_mul_of_nonneg_left k₁ (by positivity)
  have r₂ : exteriorLoss (rn c₂) (min (separation (rn g₁) (rd x.k.gl)) (separation (rn g₁) (rd x.k.gr))) ≤ (X:ℝ)/2^80*rn C.E := by
    rw [exteriorLoss,div_eq_mul_one_div]
    exact mul_le_mul k₃ hE (by positivity) (by positivity)
  have r₃ : outsideBox j (rn g₁) (rn g₂)+outsideBox b (rn g₁) (rn g₂) ≤ (rn Bn+1)*(rn g₂+1)*1.451/0.08*((P:ℝ)/2^80) := by
    rw [outsideBox,outsideBox,←add_mul,show j*(rn g₂+1)*1.451/0.08+b*(rn g₂+1)*1.451/0.08 =
      (b+j)*(rn g₂+1)*1.451/0.08 by ring]
    refine (mul_le_mul_of_nonneg_left k₂ (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add b₁ j₁) hA)
      (by norm_num)) (by norm_num)
  have e₁ : (rn g₂+1)*(rn Bn+1)/0.08*((K:ℝ)/2^80)+(rn Bn+1)*(rn g₂+1)*1.451/0.08*((P:ℝ)/2^80) =
      (((g₂+2097152000)*((Bn+2097152000)*(1000*K+1451*P)):ℕ):ℝ)/(202824096036516704239472512860160000:ℕ)/2097152000 := by
    unfold rn;push_cast;ring
  have e₂ : (X:ℝ)/2^80*rn C.E = ((C.E*X:ℕ):ℝ)/(1208925819614629174706176:ℕ)/2097152000 := by
    unfold rn;push_cast;ring
  have e₃ : rn (N₁+(N₂+2)) = ((N₁:ℝ)+1)/2097152000+(N₂:ℝ)/2097152000+rn 1 := by unfold rn;push_cast;ring
  have h₃ := div_le_div_of_nonneg_right n₁ (by norm_num : (0:ℝ) ≤ 2097152000)
  have h₄ := div_le_div_of_nonneg_right n₂ (by norm_num : (0:ℝ) ≤ 2097152000)
  rw [e₃]
  rw [←e₁] at h₃
  rw [←e₂] at h₄
  have k := add_le_add (add_le_add (add_le_add r₁ r₂) r₃) eps_le
  exact le_trans (le_of_eq (by ring)) (k.trans ((le_of_eq (by ring)).trans (add_le_add (add_le_add h₃ h₄) (le_refl (rn 1)))))

theorem far_real {R D : ℝ} {q d : ℕ} (hD : 8.4 ≤ D) (hd : rn d ≤ D) (hq : √R ≤ rn q) : omittedMass R D ≤ rn (far₁ q d) := by
  have h₁ := far_le hD hd
  have hp : 0 ≤ 8.84*Real.exp (-D^2/8)*farPolynomial (D+1) := by
    have : 0 ≤ D := by linarith only [hD]
    unfold farPolynomial;positivity
  have h₂ : ((q*farN d:ℕ):ℝ)/(1208925819614629174706176:ℕ) ≤ ((far₁ q d:ℕ):ℝ) := div_up (by norm_num)
  have h₃ := div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2097152000)
  rw [omittedMass,show 8.84*√R*Real.exp (-D^2/8)*farPolynomial (D+1) = √R*(8.84*Real.exp (-D^2/8)*farPolynomial (D+1)) by ring]
  refine (mul_le_mul hq h₁ hp ((Real.sqrt_nonneg _).trans hq)).trans (le_trans (le_of_eq ?_) h₃)
  unfold rn;push_cast;ring

theorem add_ok (f : FB C x c₁ c₂) (num : x.k.Num) (hK : 0 ≤ rd x.k.K) {g₁ g₂ L₁ R₁ : ℕ} (hg : 8808038400 ≤ g₁) (hL : C.m₁ ≤ L₁) (hR : C.m₃ ≤ R₁)
    {B J : ℝ} (B₀ : 0 ≤ B) (J₀ : 0 ≤ J) (B₁ : B ≤ rn C.Bm) {M : ℕ} (hM : B+J ≤ rn M) :
    contactLoss (rn g₂) B J (rn g₁-1)+
      (omittedMass (priorRatio (rn c₂-rn L₁-rd x.k.K) (rn c₂-rn L₁)*(1+B)) (separation (rn g₁) (rd x.k.gl))+
        omittedMass (1/Q₀ (rn c₂)) (separation (rn g₁) (rd x.k.gl)+4.2)+
        omittedMass (B*ratioQ (rn c₁) (rn c₁+rn R₁)) (separation (rn g₁) (rd x.k.gr)))+10^(-11:ℤ) ≤
    rn ((g₂+2097152000)*(M*hsA (g₁/4194304))/5070602400912917605986812821504000+hsB C (g₁/4194304)) := by
  obtain ⟨h₁,h₂⟩ := gridL hg
  set g := 4194304*(g₁/4194304) with hgd
  have hy := rn_mono h₁
  have g4 : 4.2 ≤ rn g₁ := le_trans (by norm_num [rn]) (rn_mono hg)
  have k₀ : rn (g-2642411520) ≤ rn g₁-1-0.26 := by
    rw [rn_sub (by omega)]
    have : rn 2642411520 = 1.26 := by norm_num [rn]
    rw [this];linarith only [hy]
  have k₁ := kap_le (by linarith only [g4]) k₀
  have sL := sepN_ok f.sl hy
  have sR := sepN_ok f.sr hy
  have q₁ := num.far (rn L₁) (by rw [f.m₁,rn_rd];exact rn_mono hL)
  have q₂ := num.top
  have q₃ := num.next (rn R₁) (by rw [f.m₃,rn_rd];exact rn_mono hR)
  rw [f.hi,f.Bm,f.q₁,rn_rd,rn_rd] at q₁
  rw [f.hi,f.q₂,rn_rd] at q₂
  rw [f.lo,f.Bm,f.q₃,rn_rd,rn_rd] at q₃
  have p₀ : 0 ≤ priorRatio (rn c₂-rn L₁-rd x.k.K) (rn c₂-rn L₁) :=
    div_nonneg (sub_nonneg.mpr (tail_anti (by linarith only [hK]))) (Qp _).le
  have q₁ := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) B₁) p₀)).trans q₁
  have q₃ : √(B*ratioQ (rn c₁) (rn c₁+rn R₁)) ≤ _ := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right B₁ (div_pos (Qp _) (Qp _)).le)).trans q₃
  have b₁ := far_real (sep_big _ _) sL q₁
  have b₂ := far_real (D:=separation (rn g₁) (rd x.k.gl)+4.2) (d:=sepN g C.sl+8808038400) (by linarith only [sep_big (rn g₁) (rd x.k.gl)])
    (by rw [rn_add,show rn 8808038400 = 4.2 by norm_num [rn]];linarith only [sL]) q₂
  have b₃ := far_real (sep_big _ _) sR q₃
  have eA : hsA (g₁/4194304) = 25*kapN (g-2642411520) := rfl
  have eB : hsB C (g₁/4194304) = far₁ C.q₁ (sepN g C.sl)+far₁ C.q₂ (sepN g C.sl+8808038400)+far₁ C.q₃ (sepN g C.sr)+2 := rfl
  rw [eA,eB]
  set K := kapN (g-2642411520)
  have n₁ := div_lt (n:=(g₂+2097152000)*(M*(25*K))) (d:=5070602400912917605986812821504000) (by norm_num)
  generalize (g₂+2097152000)*(M*(25*K))/5070602400912917605986812821504000 = N₁ at n₁ ⊢
  have hA : 0 ≤ rn g₂+1 := by have := rn_nn g₂;linarith only [this]
  have hB : 0 ≤ rn C.Bm+1 := by have := rn_nn C.Bm;linarith only [this]
  have r₁ : contactLoss (rn g₂) B J (rn g₁-1) ≤ (rn g₂+1)*rn M/0.08*((K:ℝ)/2^80) := by
    rw [contactLoss,mul_assoc (_/0.08)]
    refine (mul_le_mul_of_nonneg_left k₁ (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hA) (by norm_num)
  have e₁ : (rn g₂+1)*rn M/0.08*((K:ℝ)/2^80) =
      (((g₂+2097152000)*(M*(25*K)):ℕ):ℝ)/(5070602400912917605986812821504000:ℕ)/2097152000 := by
    unfold rn;push_cast;ring
  have h₃ := div_le_div_of_nonneg_right n₁ (by norm_num : (0:ℝ) ≤ 2097152000)
  have e₃ : ∀ a b c : ℕ, rn (N₁+(a+b+c+2)) = ((N₁:ℝ)+1)/2097152000+(rn a+rn b+rn c)+rn 1 := fun a b c => by unfold rn;push_cast;ring
  rw [e₃]
  rw [←e₁] at h₃
  exact add_le_add (add_le_add (r₁.trans h₃) (add_le_add (add_le_add b₁ b₂) b₃)) eps_le

/-! ### The source part -/
theorem src_up (f : FB C x c₁ c₂) (t : Tail κ) {s : Spot G TT a p q} (kn : Known s x.k) (hP : 0 ≤ x.k.piece.lo) {R₁ : ℕ} (hR : rn R₁ ≤ q-p) {S : ℕ}
    (hS : S = (((qhP ((c₁+R₁)/1048576)*2097152000+(C.Qb-1))/C.Qb)*C.P₂+2097151999)/2097152000) :
    averageForce classical TT p-(stats TT a p q).dr+32.768 ≤ rn S+rn C.t₂ := by
  obtain ⟨y,⟨y₁,y₂⟩,he⟩ := kn.src
  change rd x.k.piece.lo ≤ y at y₁
  change y ≤ rd x.k.piece.hi at y₂
  rw [f.P₂,rn_rd] at y₂
  have hy := (rd_nonneg hP).trans y₁
  have hp := f.pos kn
  have h₁ : forwardQ (stats TT a p q) ≤ Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) := by
    have h := (next_box (q:=q) (U:=q-p) hp ⟨hR,le_rfl⟩ (rn_nn R₁)).2
    have e : forwardQ (stats TT a p q) = ratioQ p q := by
      change ratioQ p (p+(q-p)) = _
      rw [add_sub_cancel]
    rw [e];exact h
  have h₂ := t.hi (c₁+R₁)
  rw [rn_add] at h₂
  have pb : (0:ℝ) < C.Qb := by exact_mod_cast f.pb
  have h₃ : Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) ≤ (qhP ((c₁+R₁)/1048576):ℝ)/C.Qb := by
    rw [←mul_div_mul_left (Q₀ (rn c₁+rn R₁)) _ t.pos.ne']
    exact div_le_div₀ (Nat.cast_nonneg _) h₂ pb (f.hQb t)
  have h₄ := rn_frac_up (qhP ((c₁+R₁)/1048576)) f.pb
  have h₅ := rn_mul_up ((qhP ((c₁+R₁)/1048576)*2097152000+(C.Qb-1))/C.Qb) C.P₂
  rw [←hS] at h₅
  have h₆ := mul_le_mul ((h₁.trans h₃).trans h₄) y₂ hy (rn_nn _)
  have t₁ : rd x.k.tau.lo ≤ τ p := kn.tau.1
  have t₂ := rd_mono f.t₂
  rw [rd_sub,rn_rd,show rd 68719476736 = 32.768 by norm_num [rd]] at t₂
  linarith only [he,h₅,h₆,t₁,t₂]
theorem src_dn (f : FB C x c₁ c₂) (t : Tail κ) {s : Spot G TT a p q} (kn : Known s x.k) {R₂ : ℕ} (hR : q-p ≤ rn R₂) {S : ℕ}
    (hS : S = ((qlP ((c₂+R₂+1048575)/1048576)*2097152000/C.Qc)*C.P₁)/2097152000) :
    rn S+rn C.t₁ ≤ averageForce classical TT p-(stats TT a p q).dr+32.768 := by
  obtain ⟨y,⟨y₁,y₂⟩,he⟩ := kn.src
  change rd x.k.piece.lo ≤ y at y₁
  rw [f.P₁,rn_rd] at y₁
  have hp := f.pos kn
  have h₁ : Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) ≤ forwardQ (stats TT a p q) := by
    have hw : p < q := s.hm.1
    have h := (next_box (q:=q) (L:=0) hp ⟨by linarith only [hw],hR⟩ le_rfl).1
    have e : forwardQ (stats TT a p q) = ratioQ p q := by
      change ratioQ p (p+(q-p)) = _
      rw [add_sub_cancel]
    rw [e];exact h
  have h₂ := t.lo (c₂+R₂)
  rw [rn_add] at h₂
  have pc : 0 < κ*Q₀ (rn c₂) := mul_pos t.pos (Qp _)
  have h₃ : (qlP ((c₂+R₂+1048575)/1048576):ℝ)/C.Qc ≤ Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) := by
    rw [←mul_div_mul_left (Q₀ (rn c₂+rn R₂)) _ t.pos.ne']
    exact div_le_div₀ (mul_pos t.pos (Qp _)).le h₂ pc (f.hQc t)
  have h₄ := rn_frac_dn (qlP ((c₂+R₂+1048575)/1048576)) C.Qc
  have h₅ := rn_mul_dn (qlP ((c₂+R₂+1048575)/1048576)*2097152000/C.Qc) C.P₁
  rw [←hS] at h₅
  have h₆ := mul_le_mul ((h₄.trans h₃).trans h₁) y₁ (rn_nn _) (((rn_nn _).trans h₄).trans (h₃.trans h₁))
  have t₁ : τ p ≤ rd x.k.tau.hi := kn.tau.2
  have t₂ : rn C.t₁ = 32.768-rd x.k.tau.hi := by
    rw [←rn_rd,f.t₁,rd_sub,show rd 68719476736 = 32.768 by norm_num [rd]]
  linarith only [he,h₅,h₆,t₁,t₂]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
end
end

/- Source module: N17D -/
@[expose] public section

/-! Fast E.17: the two bounds of the offset from the force. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim)
open Red (colI)
open Wits.Gaussian.V14.Outer (interval_mass_pos)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ} {g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ}

theorem tail_strict {r s : ℝ} (h : r < s) : Q₀ s < Q₀ r := by
  have h₁ : 0 < weight r s := interval_mass_pos classical h
  have h₂ := weight_tail h
  linarith only [h₁,h₂]
/-- Everything that is known about one interval and one cut. -/
structure Sit (C : FN) (x : Env) (c₁ c₂ : ℕ) (κ : ℝ) (s : Spot G TT a p q) : Prop where
  f : FB C x c₁ c₂
  t : Tail κ
  T : C.T.Good
  num : x.k.Num
  kn : Known s x.k
  pc : 0 ≤ x.k.piece.lo
  K : 0 ≤ rd x.k.K

theorem va_ok (f : FB C x c₁ c₂) : x.k.va = ⟨(C.a₁:ℤ),(C.a₂:ℤ)⟩ := by rw [←f.a₁,←f.a₂]
theorem vb_ok (f : FB C x c₁ c₂) : x.k.vb = ⟨(C.b₁:ℤ),(C.b₂:ℤ)⟩ := by rw [←f.b₁,←f.b₂]
theorem vz_le (c : ℕ) : Risk.vz c ≤ 2097152000 := by unfold Risk.vz;cases Nat.ble 2 c <;> cases Nat.ble 1 c <;> norm_num

/-- The columns of a hint form a stencil. -/
theorem sten_ok {e w s n : ℕ} (hs : 0 < s) (hw : w ≤ 512) (hn : n = Nat.land e 255) {v v' : ℕ} {F : ForceFrame} (h₁ : F.g = rn g₁) (h₂ : F.H = rn g₂)
    (h : ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ], Narrow ρ 0.0102 → Narrow ξ 0.0102 →
        ∀ y ∈ Icc (rn g₁) (rn g₂), (colI v).re.holds ρ ξ y (tn (Nat.land e 255)) ∧ (colI v').re.holds ρ ξ y (tn (Nat.land e 255)+0.1)) :
    (Stencil.mk (tn n) (colI v).re (colI v').re).valid F (big s n w) (small s n w) := by
  have hs' : (0:ℤ) < s := by exact_mod_cast hs
  have hp := rd_pos hs'
  refine ⟨mul_pos hp (Real.exp_pos _),mul_pos hp (Real.exp_pos _),?_,?_⟩
  · rw [mass_log hs'];exact th_mem hw
  intro ρ ξ _ _ hρ hξ y hy
  rw [h₁,h₂] at hy
  rw [hn]
  exact h ρ ξ hρ hξ y hy

theorem lin_lo {FL DD FO M Y N RD SR T HG E DR G₀ G₂ : ℝ} (h₁ : FL-DD ≤ FO) (h₂ : M ≤ FL) (h₃ : Y ≤ M+N) (h₄ : DD ≤ RD)
    (h₅ : FO-DR+32.768 ≤ SR+T) (h₆ : G₂/2 ≤ HG) (h₇ : DR = G₀/2-E) (h₈ : G₀ ≤ G₂) : E+32.768 ≤ HG+SR+(RD+(N+T))-Y := by linarith
theorem lin_hi {FL DD FO M Y N RD SR T HG E DR G₀ G₂ : ℝ} (h₁ : FO ≤ FL+DD) (h₂ : FL ≤ M) (h₃ : M+N ≤ Y) (h₄ : DD ≤ RD)
    (h₅ : SR+T ≤ FO-DR+32.768) (h₆ : HG ≤ G₂/2) (h₇ : DR = G₀/2-E) (h₈ : G₂ ≤ G₀) : HG+(SR+(T+N))-(Y+RD) ≤ E+32.768 := by linarith

theorem lo_ok {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (v : ℕ) :
    (stats TT a p q).e+32.768 ≤ rn (loN C v g₁ g₂ o₂ L₁ L₂ R₁) := by
  obtain ⟨f,t,hT,num,kn,pc,_⟩ := S
  unfold loN lo₁ lo₂ lo₃ lo₄
  simp only [seqN_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  generalize Nat.land (Nat.shiftRight v 3) 1048575 = e
  generalize Nat.land (Nat.shiftRight v 23) 1023 = w
  generalize Nat.shiftRight v 33 = m
  generalize hB : cx m (Nat.succ (pp (Nat.land e 255) w)) = b
  generalize hJ : cx m (Nat.succ (mm (Nat.land e 255) w)) = j
  have hL₁ : 0 < L₁ := lt_of_lt_of_le f.n₁ iv.l₁
  have hR₁ : 0 < R₁ := lt_of_lt_of_le f.n₃ iv.r₁
  have hL : p-a ∈ Icc (rn L₁) (rn L₂) := ⟨h.L₁,h.L₂⟩
  have hR : q-p ∈ Icc (rn R₁) (rn R₂) := ⟨h.R₁,h.R₂⟩
  have hL₂ : L₁ ≤ L₂ := by
    have := hL.1.trans hL.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  have hR₂ : R₁ ≤ R₂ := by
    have := hR.1.trans hR.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  rw [show Nat.shiftRight (C.cx-L₂) 20 = (c₂+137438953472-L₂)/1048576 by rw [f.cx];exact shr _ 20,
    show Nat.shiftRight (C.ca-L₁) 20 = (c₁+137440002047-L₁)/1048576 by rw [f.ca];exact shr _ 20,
    show Nat.shiftRight (C.cr+R₁) 20 = (c₁+R₁)/1048576 by rw [f.cr];exact shr _ 20,show Nat.shiftRight g₁ 22 = g₁/4194304 from shr _ 22]
  generalize hqa : qlB ((c₁+137440002047-L₁)/1048576) = qa
  generalize hV : (b+2097152000)*C.Qa-qa*2097152000+(j-2097152000+(qhP ((c₁+R₁)/1048576)*2097152000-(2097152000-j)*C.Qb))+bad₂ C e w m g₁ g₂ = V
  change _ ≤ rn (o₂-(o₂-(_+V*o₂)))
  rw [nmin,rn_min]
  refine le_min h.o₂ ?_
  rcases Nat.eq_zero_or_pos V with hV₀|hV₀
  swap
  · refine h.o₂.trans (rn_mono ?_)
    exact (Nat.le_mul_of_pos_left o₂ hV₀).trans (Nat.le_add_left _ _)
  subst hV₀
  obtain ⟨v₁,v₂,v₃,v₄⟩ : (b+2097152000)*C.Qa ≤ qa*2097152000 ∧ j ≤ 2097152000 ∧ qhP ((c₁+R₁)/1048576)*2097152000 ≤ (2097152000-j)*C.Qb ∧
      bad₂ C e w m g₁ g₂ = 0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  obtain ⟨hw,hm,hn,y₁,y₂,ey₁,ey₂,hcol⟩ := cols_ok hT v₄
  have e₀ : flE C e 0 = fl₁ C y₁ := by unfold flE;rw [ey₁]
  have e₁ : flE C e 1 = fl₁ C y₂ := by unfold flE;rw [ey₂]
  rw [e₀,e₁]
  -- masses
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have sp := rd_pos hm'
  have eb : big m (Nat.land e 255) w ≤ rn b := by
    rw [←hB]
    refine le_trans ?_ (cx_ge _ _)
    unfold big
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (pp_up hn hw) (rn_nn _)
  have ej : small m (Nat.land e 255) w ≤ rn j := by
    rw [←hJ]
    refine le_trans ?_ (cx_ge _ _)
    unfold small
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (mm_up hn hw) (rn_nn _)
  have pb : 0 < big m (Nat.land e 255) w := mul_pos sp (Real.exp_pos _)
  have pj : 0 < small m (Nat.land e 255) w := mul_pos sp (Real.exp_pos _)
  have cp := f.pos kn
  have b₂ : rn b ≤ priorRatio (rn c₁-rn L₁) (rn c₁) := by
    have k₁ := t.loB c₁ L₁ (by have := iv.l₂;have := f.n₂;omega)
    rw [hqa] at k₁
    have k₂ : ((b:ℝ)+2097152000)*C.Qa ≤ qa*2097152000 := by exact_mod_cast v₁
    have k₃ := mul_le_mul_of_nonneg_left (f.hQa t) (by positivity : (0:ℝ) ≤ (b:ℝ)+2097152000)
    have k₄ : κ*((b+2097152000)*Q₀ (rn c₁)) ≤ κ*(Q₀ (rn c₁-rn L₁)*2097152000) := by linarith only [k₁,k₂,k₃]
    have k₅ := le_of_mul_le_mul_left k₄ t.pos
    unfold priorRatio
    rw [le_div_iff₀ (Qp _)]
    have k₆ : rn b*Q₀ (rn c₁) = b*Q₀ (rn c₁)/2097152000 := by unfold rn;ring
    rw [k₆,div_le_iff₀ (by norm_num)]
    linarith only [k₅]
  have j₂ : rn j ≤ 1-ratioQ (rn c₁) (rn c₁+rn R₁) := by
    have k₁ := t.hi (c₁+R₁)
    rw [rn_add] at k₁
    have k₂ : (qhP ((c₁+R₁)/1048576):ℝ)*2097152000 ≤ (2097152000-(j:ℝ))*C.Qb := by
      have : ((qhP ((c₁+R₁)/1048576)*2097152000:ℕ):ℝ) ≤ (((2097152000-j)*C.Qb:ℕ):ℝ) := by exact_mod_cast v₃
      push_cast [Nat.cast_sub v₂] at this
      exact this
    have k₀ : (j:ℝ) ≤ 2097152000 := by exact_mod_cast v₂
    have k₃ := mul_le_mul_of_nonneg_left (f.hQb t) (by linarith only [k₀] : (0:ℝ) ≤ 2097152000-(j:ℝ))
    have k₄ : κ*(Q₀ (rn c₁+rn R₁)*2097152000) ≤ κ*((2097152000-(j:ℝ))*Q₀ (rn c₁)) := by linarith only [k₁,k₂,k₃]
    have k₅ := le_of_mul_le_mul_left k₄ t.pos
    change rn j ≤ 1-Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁)
    have k₆ : Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) ≤ 1-rn j := by
      rw [div_le_iff₀ (Qp _)]
      have : (1-rn j)*Q₀ (rn c₁) = (2097152000-(j:ℝ))*Q₀ (rn c₁)/2097152000 := by unfold rn;ring
      rw [this,le_div_iff₀ (by norm_num)]
      exact k₅
    linarith only [k₆]
  -- the frame
  have c₁₂ : rn c₁ ≤ rn c₂ := cp.1.trans cp.2
  have pr₁ := f.mBd_ok t iv.l₂ rfl
  have hBn : mBd C (qhB ((c₂+137438953472-L₂)/1048576)) ≤ C.Bm := mBd_le _
  generalize mBd C (qhB ((c₂+137438953472-L₂)/1048576)) = Bn at *
  have pr₂ : priorRatio (rn c₁-rn L₁) (rn c₁) ≤ priorRatio (rn c₂-rn L₂) (rn c₂) :=
    (prior_box cp hL (rn_nn _)).1.trans (prior_box cp hL (rn_nn _)).2
  have hx₀ : (F : ForceFrame) → F = ⟨rn c₁,rn c₂,rn g₁,rn g₂,rn L₁,rn L₂,rn R₁,rn R₂,rd x.k.K,rd x.k.gl,rd x.k.gr,
      big m (Nat.land e 255) w,rn Bn,small m (Nat.land e 255) w,1⟩ →
      F.pressureLo ⟨tn (Nat.land e 255),(colI y₁).re,(colI y₂).re⟩ ≤ averageForce classical TT p := by
    intro F hF
    subst hF
    refine stencil_lo s ?_ (rn_pos hL₁) (rn_pos hR₁) ?_ (sten_ok hm hw rfl rfl rfl hcol)
    · refine ⟨?_,rn_nn _,rn_nn _,pb,pj,(rn_mono hBn).trans f.Bs',le_rfl,eb.trans b₂,?_,ej.trans j₂,?_⟩
      · exact le_trans (by norm_num [rn]) (rn_mono iv.g)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans pr₁
      change 1-Q₀ _/Q₀ _ ≤ 1
      have : 0 ≤ Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) := (div_pos (Qp _) (Qp _)).le
      linarith only [this]
    exact ⟨cp,⟨h.g₁,h.g₂⟩,hL,hR,kn.width,kn.lgap,kn.rgap⟩
  have main := hx₀ _ rfl
  have va := num.left (rn L₁) (rn L₂) (by rw [f.m₁,rn_rd];exact rn_mono iv.l₁) (by rw [f.m₂,rn_rd];exact rn_mono iv.l₂) (rn_pos hL₁) (rn_mono hL₂)
  have vb := num.right (rn R₁) (rn R₂) (by rw [f.m₃,rn_rd];exact rn_mono iv.r₁) (by rw [f.m₄,rn_rd];exact rn_mono iv.r₂) (rn_pos hR₁) (rn_mono hR₂)
  rw [f.lo,f.hi] at va vb
  have a4 := f.a₄.trans (vz_le _)
  have b4 := f.b₄.trans (vz_le _)
  have m₁ : rd (meshLo m w ((colI y₁).floor x.k.va x.k.vb) ((colI y₂).floor x.k.va x.k.vb)) ≤
      (Stencil.mk (tn (Nat.land e 255)) (colI y₁).re (colI y₂).re).floor
        ⟨rn c₁,rn c₂,rn g₁,rn g₂,rn L₁,rn L₂,rn R₁,rn R₂,rd x.k.K,rd x.k.gl,rd x.k.gr,
          big m (Nat.land e 255) w,rn Bn,small m (Nat.land e 255) w,1⟩
        (big m (Nat.land e 255) w) (small m (Nat.land e 255) w) := by
    unfold Stencil.floor lowMesh
    rw [mass_root hm',mass_log hm']
    exact mesh_lo hm' hw (IC.floor_ok _ va.1 va.2 vb.1 vb.2) (IC.floor_ok _ va.1 va.2 vb.1 vb.2)
  have m₂ := mesh_dn (s:=m) hw (fl₁_le f.a₃ f.b₃ a4 b4 y₁) (fl₁_le f.a₃ f.b₃ a4 b4 y₂)
  rw [←va_ok f,←vb_ok f] at m₂
  have m₃ := rd_mono m₂
  rw [rd_add,rn_rd] at m₃
  have dd := ded_ok (g₂:=g₂) f num iv.g pb.le pj.le ((eb.trans b₂).trans (pr₂.trans pr₁)) (ej.trans (j₂.trans (by
    change 1-Q₀ _/Q₀ _ ≤ 1
    have : 0 ≤ Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) := (div_pos (Qp _) (Qp _)).le
    linarith only [this])))
  unfold ForceFrame.pressureLo ForceFrame.deducted at main
  (try dsimp only at main)
  have sr := src_up f t kn pc hR.1 rfl
  have hf := rn_half_up g₂
  have hl := (Sweep.law TT a p q).right
  have hg := h.g₂
  rw [Nat.zero_mul,Nat.add_zero]
  refine le_trans ?_ (rn_sub_ge _ _)
  change _ ≤ rn ((g₂+1)/2+((qhP ((c₁+R₁)/1048576)*2097152000+(C.Qb-1))/C.Qb*C.P₂+2097151999)/2097152000+
    ((g₂+2097152000)*((Bn+2097152000)*lsA C (g₁/4194304))/202824096036516704239472512860160000+(lsB C (g₁/4194304)+(m*1099511627776+C.t₂))))-
      rn (m*((512-w)*fl₁ C y₁+w*fl₁ C y₂)/4294967296000)
  rw [←Nat.add_assoc ((g₂+2097152000)*((Bn+2097152000)*lsA C (g₁/4194304))/202824096036516704239472512860160000),rn_add,rn_add,rn_add (_+_) (_+_),rn_add (m*1099511627776)]
  have e₅ : rd ((m:ℤ)*1099511627776) = rn (m*1099511627776) := by rw [←rn_rd];push_cast;rfl
  rw [e₅] at m₃
  exact lin_lo main m₁ m₃ dd sr hf hl hg

theorem hi_ok {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (v : ℕ) :
    rn (hiN C v g₁ g₂ o₁ L₂ R₂) ≤ (stats TT a p q).e+32.768 := by
  obtain ⟨f,t,hT,num,kn,pc,hK⟩ := S
  unfold hiN hi₁ hi₂ hi₃
  simp only [seqN_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  generalize Nat.land (Nat.shiftRight v 3) 1048575 = e
  generalize Nat.land (Nat.shiftRight v 23) 1023 = w
  generalize Nat.shiftRight v 33 = m
  generalize hB : fx m (Nat.pred (pp (Nat.land e 255) w)) = b
  generalize hJ : fx m (Nat.pred (mm (Nat.land e 255) w)) = j
  generalize hB' : cx m (Nat.succ (pp (Nat.land e 255) w)) = b'
  generalize hJ' : cx m (Nat.succ (mm (Nat.land e 255) w)) = j'
  have hL₁ : 0 < L₁ := lt_of_lt_of_le f.n₁ iv.l₁
  have hR₁ : 0 < R₁ := lt_of_lt_of_le f.n₃ iv.r₁
  have hL : p-a ∈ Icc (rn L₁) (rn L₂) := ⟨h.L₁,h.L₂⟩
  have hR : q-p ∈ Icc (rn R₁) (rn R₂) := ⟨h.R₁,h.R₂⟩
  have hL₂ : L₁ ≤ L₂ := by
    have := hL.1.trans hL.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  have hR₂ : R₁ ≤ R₂ := by
    have := hR.1.trans hR.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  have he₀ : 0 ≤ (stats TT a p q).e+32.768 := (rn_nn o₁).trans h.o₁
  rw [show Nat.shiftRight (C.cx-L₂) 20 = (c₂+137438953472-L₂)/1048576 by rw [f.cx];exact shr _ 20,
    show Nat.shiftRight (C.cy+R₂) 20 = (c₂+R₂+1048575)/1048576 by rw [f.cy,Nat.add_right_comm];exact shr _ 20,show Nat.shiftRight g₁ 22 = g₁/4194304 from shr _ 22]
  generalize hqa : qhB ((c₂+137438953472-L₂)/1048576) = qx
  generalize hqy : qlP ((c₂+R₂+1048575)/1048576) = qy
  generalize hV : qx*2097152000-(b+2097152000)*C.Qd+((2097152000-j)*C.Qc-qy*2097152000)+(b'-C.Bm+(j'-2097152000))+bad₂ C e w m g₁ g₂ = V
  change rn (o₁+(_*(1-V)-o₁)) ≤ _
  rw [nmax,rn_max]
  refine max_le h.o₁ ?_
  rcases Nat.eq_zero_or_pos V with hV₀|hV₀
  swap
  · rw [Nat.sub_eq_zero_of_le hV₀,Nat.mul_zero]
    exact (by norm_num [rn] : rn 0 ≤ 0).trans he₀
  subst hV₀
  obtain ⟨v₁,v₂,v₃,v₄,v₅⟩ : qx*2097152000 ≤ (b+2097152000)*C.Qd ∧ (2097152000-j)*C.Qc ≤ qy*2097152000 ∧ b' ≤ C.Bm ∧ j' ≤ 2097152000 ∧
      bad₂ C e w m g₁ g₂ = 0 := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega
  obtain ⟨hw,hm,hn,y₁,y₂,ey₁,ey₂,hcol⟩ := cols_ok hT v₅
  have e₀ : roE C e 0 = ro₁ C y₁ := by unfold roE;rw [ey₁]
  have e₁ : roE C e 1 = ro₁ C y₂ := by unfold roE;rw [ey₂]
  rw [e₀,e₁,Nat.sub_zero,Nat.mul_one]
  -- masses
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have sp := rd_pos hm'
  have eb : big m (Nat.land e 255) w ≤ rn b' := by
    rw [←hB']
    refine le_trans ?_ (cx_ge _ _)
    unfold big
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (pp_up hn hw) (rn_nn _)
  have ej : small m (Nat.land e 255) w ≤ rn j' := by
    rw [←hJ']
    refine le_trans ?_ (cx_ge _ _)
    unfold small
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (mm_up hn hw) (rn_nn _)
  have fb : rn b ≤ big m (Nat.land e 255) w := by
    rw [←hB]
    refine (fx_le _ _).trans ?_
    unfold big
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (pp_dn hn hw) (rn_nn _)
  have fj : rn j ≤ small m (Nat.land e 255) w := by
    rw [←hJ]
    refine (fx_le _ _).trans ?_
    unfold small
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (mm_dn hn hw) (rn_nn _)
  have pb : 0 < big m (Nat.land e 255) w := mul_pos sp (Real.exp_pos _)
  have pj : 0 < small m (Nat.land e 255) w := mul_pos sp (Real.exp_pos _)
  have B₁ : big m (Nat.land e 255) w ≤ rn C.Bm := eb.trans (rn_mono v₃)
  have J₁ : small m (Nat.land e 255) w ≤ 1 := ej.trans ((rn_mono v₄).trans (by norm_num [rn]))
  have cp := f.pos kn
  have b₂ : priorRatio (rn c₂-rn L₂) (rn c₂) ≤ rn b := by
    have k₁ := t.hiB c₂ L₂ (by have := iv.l₂;have := f.n₂;omega)
    rw [hqa] at k₁
    have k₂ : (qx:ℝ)*2097152000 ≤ ((b:ℝ)+2097152000)*C.Qd := by exact_mod_cast v₁
    have k₃ := mul_le_mul_of_nonneg_left (f.hQd t) (by positivity : (0:ℝ) ≤ (b:ℝ)+2097152000)
    have k₄ : κ*(Q₀ (rn c₂-rn L₂)*2097152000) ≤ κ*((b+2097152000)*Q₀ (rn c₂)) := by linarith only [k₁,k₂,k₃]
    have k₅ := le_of_mul_le_mul_left k₄ t.pos
    unfold priorRatio
    rw [div_le_iff₀ (Qp _)]
    have k₆ : rn b*Q₀ (rn c₂) = b*Q₀ (rn c₂)/2097152000 := by unfold rn;ring
    rw [k₆,le_div_iff₀ (by norm_num)]
    linarith only [k₅]
  have j₂ : 1-ratioQ (rn c₂) (rn c₂+rn R₂) ≤ rn j := by
    have k₁ := t.lo (c₂+R₂)
    rw [rn_add,hqy] at k₁
    have k₂ : ((2097152000-j:ℕ):ℝ)*C.Qc ≤ (qy:ℝ)*2097152000 := by exact_mod_cast v₂
    have k₀ := sub_ge 2097152000 j
    have k₃ := mul_le_mul_of_nonneg_left (f.hQc t) (Nat.cast_nonneg (2097152000-j) : (0:ℝ) ≤ _)
    have k₄ : κ*(((2097152000-j:ℕ):ℝ)*Q₀ (rn c₂)) ≤ κ*(Q₀ (rn c₂+rn R₂)*2097152000) := by linarith only [k₁,k₂,k₃]
    have k₅ := le_of_mul_le_mul_left k₄ t.pos
    change 1-Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) ≤ rn j
    have k₆ : ((2097152000-j:ℕ):ℝ)/2097152000 ≤ Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) := by
      rw [div_le_div_iff₀ (by norm_num) (Qp _)]
      exact k₅
    have k₇ : 1-rn j ≤ ((2097152000-j:ℕ):ℝ)/2097152000 := by
      rw [le_div_iff₀ (by norm_num)]
      unfold rn
      push_cast at k₀
      linarith only [k₀]
    linarith only [k₆,k₇]
  -- the frame
  have wide : leftN s.ht a < a := (leftN_spec s.ht a).2.1
  have pb' : 0 < priorRatio (rn c₁-rn L₁) (rn c₁) := by
    have := rn_pos hL₁
    exact div_pos (sub_pos.mpr (tail_strict (by linarith only [this]))) (Qp _)
  have pj' : 0 < 1-ratioQ (rn c₁) (rn c₁+rn R₁) := by
    have h₀ := rn_pos hR₁
    have : Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) < 1 := (div_lt_one (Qp _)).mpr (tail_strict (by linarith only [h₀]))
    exact sub_pos.mpr this
  have hx₀ : (F : ForceFrame) → F = ⟨rn c₁,rn c₂,rn g₁,rn g₂,rn L₁,rn L₂,rn R₁,rn R₂,rd x.k.K,rd x.k.gl,rd x.k.gr,
      priorRatio (rn c₁-rn L₁) (rn c₁),big m (Nat.land e 255) w,1-ratioQ (rn c₁) (rn c₁+rn R₁),small m (Nat.land e 255) w⟩ →
      averageForce classical TT p ≤ F.pressureHi ⟨tn (Nat.land e 255),(colI y₁).re,(colI y₂).re⟩ := by
    intro F hF
    subst hF
    refine stencil_hi s ?_ (rn_pos hL₁) (rn_pos hR₁) ?_ (sten_ok hm hw rfl rfl rfl hcol) le_rfl le_rfl rfl rfl
    · refine ⟨?_,rn_nn _,rn_nn _,pb',pj',B₁.trans f.Bs',J₁,le_rfl,?_,le_rfl,j₂.trans fj⟩
      · exact le_trans (by norm_num [rn]) (rn_mono iv.g)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (b₂.trans fb)
    exact ⟨cp,⟨h.g₁,h.g₂⟩,hL,hR,kn.width,kn.lgap,kn.rgap⟩
  have main := hx₀ _ rfl
  have va := num.left (rn L₁) (rn L₂) (by rw [f.m₁,rn_rd];exact rn_mono iv.l₁) (by rw [f.m₂,rn_rd];exact rn_mono iv.l₂) (rn_pos hL₁) (rn_mono hL₂)
  have vb := num.right (rn R₁) (rn R₂) (by rw [f.m₃,rn_rd];exact rn_mono iv.r₁) (by rw [f.m₄,rn_rd];exact rn_mono iv.r₂) (rn_pos hR₁) (rn_mono hR₂)
  rw [f.lo,f.hi] at va vb
  have m₁ : (Stencil.mk (tn (Nat.land e 255)) (colI y₁).re (colI y₂).re).roof
        ⟨rn c₁,rn c₂,rn g₁,rn g₂,rn L₁,rn L₂,rn R₁,rn R₂,rd x.k.K,rd x.k.gl,rd x.k.gr,
          priorRatio (rn c₁-rn L₁) (rn c₁),big m (Nat.land e 255) w,1-ratioQ (rn c₁) (rn c₁+rn R₁),small m (Nat.land e 255) w⟩
        (big m (Nat.land e 255) w) (small m (Nat.land e 255) w) ≤
      rd (meshHi m w ((colI y₁).roof x.k.va x.k.vb) ((colI y₂).roof x.k.va x.k.vb)) := by
    unfold Stencil.roof highMesh
    rw [mass_root hm',mass_log hm']
    exact mesh_hi hm' hw (IC.roof_ok _ va.1 va.2 vb.1 vb.2) (IC.roof_ok _ va.1 va.2 vb.1 vb.2)
  have m₂ := mesh_up (s:=m) hw (ro₁_ge f.a₃ f.b₃ y₁) (ro₁_ge f.a₃ f.b₃ y₂)
  rw [←va_ok f,←vb_ok f] at m₂
  have m₃ := rd_mono m₂
  rw [rd_add,rn_rd] at m₃
  have dd := add_ok (g₂:=g₂) f num hK iv.g iv.l₁ iv.r₁ pb.le pj.le B₁ (M:=b'+j') (by rw [rn_add];exact add_le_add eb ej)
  unfold ForceFrame.pressureHi ForceFrame.added ForceFrame.external at main
  (try dsimp only at main)
  have sr := src_dn f t kn hR.2 rfl
  rw [hqy] at sr
  have hf := rn_half_dn g₁
  have hl := (Sweep.law TT a p q).right
  have hg := h.g₁
  change rn (g₁/2+(qy*2097152000/C.Qc*C.P₁/2097152000+(C.t₁+m*1099511627776))-
    ((m*((512-w)*ro₁ C y₁+w*ro₁ C y₂)+4294967295999)/4294967296000+
      ((g₂+2097152000)*((b'+j')*hsA (g₁/4194304))/5070602400912917605986812821504000+hsB C (g₁/4194304)))) ≤ _
  refine rn_sub_le ?_ he₀
  rw [rn_add (g₁/2),rn_add (qy*2097152000/C.Qc*C.P₁/2097152000),rn_add C.t₁,rn_add ((m*((512-w)*ro₁ C y₁+w*ro₁ C y₂)+4294967295999)/4294967296000)]
  have e₅ : rd ((m:ℤ)*1099511627776) = rn (m*1099511627776) := by rw [←rn_rd];push_cast;rfl
  rw [e₅] at m₃
  exact lin_hi main m₁ m₃ dd sr hf hl hg
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
end
end

/- Source module: N17E -/
@[expose] public section

/-! Fast E.17: risk rows, mass ratios and credits in natural numbers. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Outer (interval_mass_pos)
open Col (seqN seqN_eq BT colV claim)
open Risk (RT valHi valLo leafHi leafLo dHi dLo)
open Red (blt_iff ble_iff risks)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ} {g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ}

/-! ### Rows of the risk tables -/
theorem enc_eq (x : ℕ) : ((enc x:ℕ):ℤ) = dLo x+4503599627370496 := by
  unfold enc dLo
  change ((x+4503599627370496*(1-(1-x)):ℕ):ℤ) = _
  rcases Nat.eq_zero_or_pos x with h|h
  · subst h;rfl
  rw [show Nat.ble 1 x = true from ble_iff.mpr h,show 1-(1-x) = 1 by omega]
  simp
def rlT (i : ℕ) (t : RT) : ℕ := RT.rec (motive := fun _ => ℕ) 0 (fun s m N => enc (Nat.mul (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub i s))) 1099511627775) (Nat.sub 1 (Nat.sub i m))))
  (fun _ _ _ _ _ => 0) t
theorem rlT_row (i K : ℕ) (t : RT) : rlT i (Red.row t K) = enc (t.at leafLo K i) := by
  induction t with
  | nil => rfl
  | leaf s m N =>
    change enc (Nat.land (Nat.shiftRight N (40*(i-s))) 1099511627775*(1-(i-m))) = enc (leafLo s m N i)
    unfold leafLo
    cases h : Nat.ble i m
    · have : ¬ i ≤ m := fun hh => by rw [ble_iff.mpr hh] at h;exact Bool.noConfusion h
      rw [show 1-(i-m) = 0 by omega,Nat.mul_zero];rfl
    have := ble_iff.mp h
    rw [show 1-(i-m) = 1 by omega,Nat.mul_one];rfl
  | node p a b ha hb =>
    change rlT i (cond (Nat.ble p K) (Red.row b K) (Red.row a K)) = enc (cond (Nat.ble p K) (b.at leafLo K i) (a.at leafLo K i))
    cases Nat.ble p K
    · exact ha
    exact hb
theorem rlE_eq {K i : ℕ} (hK : K < 320) : ((rlE C K i:ℕ):ℤ) = valLo C.L i ((K:ℤ)-160)+4503599627370496 := by
  change ((rlT i (Red.row C.L K):ℕ):ℤ) = _
  rw [rlT_row,enc_eq]
  unfold valLo
  rw [show Int.toNat ((K:ℤ)-160+160) = K by omega,show Nat.ble 320 K = false by
    rw [Bool.eq_false_iff];exact fun h => absurd (ble_iff.mp h) (by omega)]
  rfl
def rhT (i : ℕ) (t : RT) : ℕ := RT.rec (motive := fun _ => ℕ) 281474976710656 (fun s m N => dcH (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub (Nat.sub i (Nat.sub i m)) s))) 1099511627775) (Nat.sub s i))
  (fun _ _ _ _ _ => 281474976710656) t
theorem dcH_ge (x y : ℕ) : dHi x ≤ dcH x y ∧ (0 < y → 281474976710656 ≤ dcH x y) := by
  unfold dcH dHi
  change _ ≤ x+281474976710656*((1-x)+y) ∧ (_ → _ ≤ x+281474976710656*((1-x)+y))
  refine ⟨?_,fun h => by omega⟩
  cases h : Nat.ble 1 x
  · have : ¬ 1 ≤ x := fun hh => by rw [ble_iff.mpr hh] at h;exact Bool.noConfusion h
    change 281474976710656 ≤ _
    omega
  exact Nat.le_add_right _ _
theorem rhT_row (i K : ℕ) (t : RT) : dHi (t.at leafHi K i) ≤ rhT i (Red.row t K) := by
  induction t with
  | nil => exact le_rfl
  | leaf s m N =>
    change dHi (leafHi s m N i) ≤ dcH (Nat.land (Nat.shiftRight N (40*(i-(i-m)-s))) 1099511627775) (s-i)
    unfold leafHi
    cases h : Nat.ble s i
    · have : ¬ s ≤ i := fun hh => by rw [ble_iff.mpr hh] at h;exact Bool.noConfusion h
      exact (dcH_ge _ _).2 (by omega)
    refine le_trans (le_of_eq ?_) (dcH_ge _ _).1
    change dHi (Nat.land (Nat.shiftRight N (40*(cond (Nat.ble i m) i m-s))) 1099511627775) = _
    congr 5
    cases h' : Nat.ble i m
    · have : ¬ i ≤ m := fun hh => by rw [ble_iff.mpr hh] at h';exact Bool.noConfusion h'
      change m = _
      omega
    have := ble_iff.mp h'
    change i = _
    omega
  | node p a b ha hb =>
    change dHi (cond (Nat.ble p K) (b.at leafHi K i) (a.at leafHi K i)) ≤ rhT i (cond (Nat.ble p K) (Red.row b K) (Red.row a K))
    cases Nat.ble p K
    · exact ha
    exact hb
theorem rhE_ge {K i : ℕ} (hK : K < 320) : valHi C.H i ((K:ℤ)-160) ≤ ((rhE C K i:ℕ):ℤ) := by
  change _ ≤ ((rhT i (Red.row C.H K):ℕ):ℤ)
  unfold valHi
  rw [show Int.toNat ((K:ℤ)-160+160) = K by omega,show Nat.ble 320 K = false by
    rw [Bool.eq_false_iff];exact fun h => absurd (ble_iff.mp h) (by omega)]
  exact Int.ofNat_le.mpr (rhT_row i K C.H)
theorem chord_lo {w a b : ℕ} {f g : ℤ} (hw : w ≤ 512) (ha : (a:ℤ) = f+4503599627370496) (hb : (b:ℤ) = g+4503599627370496) :
    ((((512-w)*a+w*b)/512-4503599627370496:ℕ):ℤ) = max 0 (chordDn w f g) := by
  have e : (((512-w)*a+w*b:ℕ):ℤ) = mix w f g+4503599627370496*512 := by
    unfold mix;push_cast [Nat.cast_sub hw];rw [ha,hb];ring
  have h : ((((512-w)*a+w*b)/512:ℕ):ℤ) = chordDn w f g+4503599627370496 := by
    unfold chordDn
    omega
  omega
theorem chord_hi {w a b : ℕ} {f g : ℤ} (hw : w ≤ 512) (ha : f ≤ (a:ℤ)) (hb : g ≤ (b:ℤ)) :
    chordUp w f g ≤ ((((512-w)*a+w*b+511)/512:ℕ):ℤ) := by
  have e : (((512-w)*a+w*b:ℕ):ℤ) = (512-(w:ℤ))*a+w*b := by push_cast [Nat.cast_sub hw];ring
  have h₁ : (512-(w:ℤ))*f ≤ (512-w)*a := mul_le_mul_of_nonneg_left ha (by omega)
  have h₂ : (w:ℤ)*g ≤ w*b := mul_le_mul_of_nonneg_left hb (by omega)
  have h₃ : mix w f g ≤ (((512-w)*a+w*b:ℕ):ℤ) := by rw [e];unfold mix;exact add_le_add h₁ h₂
  unfold chordUp cup
  omega

/-- The two facing risks when the mass ratio is at least `exp (th n w)`. -/
theorem face_lo {H L : ℕ → RT} {c n w : ℕ} (rk : (risks H L).OK) (hH : C.H = H c) (hL : C.L = L c) (s : Spot G TT a p q)
    (hn : n ≤ 178) (hw : w ≤ 512) (h₁ : rn g₁ ≤ μ TT p q-μ TT a p) (h₂ : μ TT p q-μ TT a p ≤ rn g₂)
    (hd : Real.exp (th n w) ≤ weight a p/weight p q)
    (v₁ : rawMoment (centered TT a p) 2 ≤ rd (Risk.vz c:ℤ)) (v₂ : rawMoment (centered TT p q) 2 ≤ rd (Risk.vz c:ℤ)) :
    rn (((512-w)*rlE C (n+140) ((g₂+20971519)/20971520)+w*rlE C (n+141) ((g₂+20971519)/20971520))/512-4503599627370496) ≤
      halfPaid (Adjacent.turn (signal TT p q) 0) ∧
    halfPaid (signal TT a p) ≤ rn ((w*rhE C (179-n) (g₁/20971520)+(512-w)*rhE C (180-n) (g₁/20971520)+511)/512) := by
  have hw' : p ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [s.hw.1],s.hw.2⟩
  have f₁ : Faced (rd (Risk.vz c:ℤ)) (signal TT a p) (μ TT p q-μ TT a p) (weight p q/weight a p) :=
    ⟨TT,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw',rfl,v₁,v₂,.inl ⟨s.hw.1,rfl,rfl⟩⟩
  have f₂ : Faced (rd (Risk.vz c:ℤ)) (Adjacent.turn (signal TT p q) 0) (μ TT p q-μ TT a p) (weight a p/weight p q) :=
    ⟨TT,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw',rfl,v₁,v₂,.inr ⟨rfl,rfl⟩⟩
  have i₁ : (((g₁/20971520:ℕ):ℤ):ℝ)/100 ≤ μ TT p q-μ TT a p := by
    refine le_trans ?_ h₁
    have := gdn_le (g₁:ℤ)
    rw [rn_rd] at this
    exact this
  have i₂ : μ TT p q-μ TT a p ≤ ((((g₂+20971519)/20971520:ℕ):ℤ):ℝ)/100 := by
    refine h₂.trans ?_
    have := le_gup (g₂:ℤ)
    rw [rn_rd,Red.gup_nat] at this
    exact this
  have wa : 0 < weight a p := interval_mass_pos classical s.hn.1
  have wb : 0 < weight p q := interval_mass_pos classical s.hm.1
  have wi : weight p q/weight a p = (weight a p/weight p q)⁻¹ := (inv_div _ _).symm
  have k₁ : weight p q/weight a p ≤ Real.exp (xr (19-(n:ℤ)) (512-w)) := by
    rw [wi,←th_turn hw,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hd
  rw [th_xr] at hd
  constructor
  · have h := floor_nn (rk.lo c _ _ _ hw _ _ _ f₂ i₂ hd)
    refine le_trans (le_of_eq ?_) h
    rw [←rn_rd]
    congr 1
    refine chord_lo hw ?_ ?_
    · rw [rlE_eq (by omega),hL]
      congr 1
      change valLo _ _ _ = valLo _ _ _
      congr 1;push_cast;ring
    rw [rlE_eq (by omega),hL]
    congr 1
    change valLo _ _ _ = valLo _ _ _
    congr 1;push_cast;ring
  have h := rk.hi c _ _ _ (Nat.sub_le 512 w) _ _ _ f₁ i₁ k₁
  refine h.trans ?_
  rw [←rn_rd]
  refine rd_mono ?_
  have e : w*rhE C (179-n) (g₁/20971520)+(512-w)*rhE C (180-n) (g₁/20971520) =
      (512-(512-w))*rhE C (179-n) (g₁/20971520)+(512-w)*rhE C (180-n) (g₁/20971520) := by rw [Nat.sub_sub_self hw]
  rw [e]
  refine chord_hi (Nat.sub_le _ _) ?_ ?_
  · refine le_trans (le_of_eq ?_) (rhE_ge (by omega))
    rw [hH]
    change valHi _ _ _ = valHi _ _ _
    congr 1;omega
  refine le_trans (le_of_eq ?_) (rhE_ge (by omega))
  rw [hH]
  change valHi _ _ _ = valHi _ _ _
  congr 1;omega
/-- The two facing risks when the mass ratio is at most `exp (th n w)`. -/
theorem face_hi {H L : ℕ → RT} {c n w : ℕ} (rk : (risks H L).OK) (hH : C.H = H c) (hL : C.L = L c) (s : Spot G TT a p q)
    (hn : n ≤ 178) (hw : w ≤ 512) (h₁ : rn g₁ ≤ μ TT p q-μ TT a p) (h₂ : μ TT p q-μ TT a p ≤ rn g₂)
    (hu : weight a p/weight p q ≤ Real.exp (th n w))
    (v₁ : rawMoment (centered TT a p) 2 ≤ rd (Risk.vz c:ℤ)) (v₂ : rawMoment (centered TT p q) 2 ≤ rd (Risk.vz c:ℤ)) :
    rn ((w*rlE C (179-n) ((g₂+20971519)/20971520)+(512-w)*rlE C (180-n) ((g₂+20971519)/20971520))/512-4503599627370496) ≤
      halfPaid (signal TT a p) ∧
    halfPaid (Adjacent.turn (signal TT p q) 0) ≤ rn (((512-w)*rhE C (n+140) (g₁/20971520)+w*rhE C (n+141) (g₁/20971520)+511)/512) := by
  have hw' : p ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [s.hw.1],s.hw.2⟩
  have f₁ : Faced (rd (Risk.vz c:ℤ)) (signal TT a p) (μ TT p q-μ TT a p) (weight p q/weight a p) :=
    ⟨TT,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw',rfl,v₁,v₂,.inl ⟨s.hw.1,rfl,rfl⟩⟩
  have f₂ : Faced (rd (Risk.vz c:ℤ)) (Adjacent.turn (signal TT p q) 0) (μ TT p q-μ TT a p) (weight a p/weight p q) :=
    ⟨TT,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw',rfl,v₁,v₂,.inr ⟨rfl,rfl⟩⟩
  have i₁ : (((g₁/20971520:ℕ):ℤ):ℝ)/100 ≤ μ TT p q-μ TT a p := by
    refine le_trans ?_ h₁
    have := gdn_le (g₁:ℤ)
    rw [rn_rd] at this
    exact this
  have i₂ : μ TT p q-μ TT a p ≤ ((((g₂+20971519)/20971520:ℕ):ℤ):ℝ)/100 := by
    refine h₂.trans ?_
    have := le_gup (g₂:ℤ)
    rw [rn_rd,Red.gup_nat] at this
    exact this
  have wa : 0 < weight a p := interval_mass_pos classical s.hn.1
  have wb : 0 < weight p q := interval_mass_pos classical s.hm.1
  have hr : 0 < weight a p/weight p q := div_pos wa wb
  have wi : weight p q/weight a p = (weight a p/weight p q)⁻¹ := (inv_div _ _).symm
  have k₂ : Real.exp (xr (19-(n:ℤ)) (512-w)) ≤ weight p q/weight a p := by
    rw [wi,←th_turn hw,Real.exp_neg]
    exact inv_anti₀ hr hu
  rw [th_xr] at hu
  have e : ∀ A B : ℕ, w*A+(512-w)*B = (512-(512-w))*A+(512-w)*B := fun A B => by rw [Nat.sub_sub_self hw]
  constructor
  · have h := floor_nn (rk.lo c _ _ _ (Nat.sub_le 512 w) _ _ _ f₁ i₂ k₂)
    refine le_trans (le_of_eq ?_) h
    rw [←rn_rd,e]
    congr 1
    refine chord_lo (Nat.sub_le _ _) ?_ ?_
    · rw [rlE_eq (by omega),hL]
      congr 1
      change valLo _ _ _ = valLo _ _ _
      congr 1;omega
    rw [rlE_eq (by omega),hL]
    congr 1
    change valLo _ _ _ = valLo _ _ _
    congr 1;omega
  have h := rk.hi c _ _ _ hw _ _ _ f₂ i₁ hu
  refine h.trans ?_
  rw [←rn_rd]
  refine rd_mono ?_
  refine chord_hi hw ?_ ?_
  · refine le_trans (le_of_eq ?_) (rhE_ge (by omega))
    rw [hH]
    change valHi _ _ _ = valHi _ _ _
    congr 1;omega
  refine le_trans (le_of_eq ?_) (rhE_ge (by omega))
  rw [hH]
  change valHi _ _ _ = valHi _ _ _
  congr 1;omega

/-! ### Mass ratios -/
theorem ratio_eq (s : Spot G TT a p q) : weight a p/weight p q = priorRatio a p/(1-ratioQ p q) ∧ 0 < 1-ratioQ p q ∧ 0 < priorRatio a p := by
  have hQ := Qp p
  have h₁ : Q₀ q < Q₀ p := tail_strict s.hm.1
  have h₂ : Q₀ p < Q₀ a := tail_strict s.hn.1
  have e₃ : 1-ratioQ p q = (Q₀ p-Q₀ q)/Q₀ p := by
    have e₅ : ratioQ p q = Q₀ q/Q₀ p := rfl
    rw [e₅];field_simp
  have e₄ : priorRatio a p = (Q₀ a-Q₀ p)/Q₀ p := rfl
  refine ⟨?_,?_,?_⟩
  · rw [weight_tail s.hn.1,weight_tail s.hm.1,e₃,e₄,div_div_div_cancel_right₀ hQ.ne']
  · rw [e₃];exact div_pos (sub_pos.mpr h₁) hQ
  rw [e₄];exact div_pos (sub_pos.mpr h₂) hQ
theorem ratio_lo {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (hL : rn L₁ ≤ p-a) (hL' : p-a ≤ rn L₂) (hR : q-p ≤ rn R₂) {n w : ℕ} (hn : n < 180) (hw : w ≤ 512)
    (hV : (Nat.succ (pp n w)*Nat.succ (pp n w))*((C.Qc-qlP ((c₂+R₂+1048575)/1048576))*C.Qa) ≤
      (qlB ((c₁+137440002047-L₁)/1048576)-C.Qa)*C.Qc*4835703278458516698824704000000) :
    Real.exp (th n w) ≤ weight a p/weight p q := by
  obtain ⟨f,t,_,_,kn,_,_⟩ := S
  obtain ⟨e₀,pj,pb⟩ := ratio_eq s
  have cp := f.pos kn
  have hp₀ : 0 ≤ q-p := by have := s.hm.1;linarith only [this]
  have b₁ := (prior_box cp ⟨hL,hL'⟩ (rn_nn _)).1
  have j₁ := (next_box cp (L:=0) ⟨hp₀,hR⟩ le_rfl).1
  have hR₂ : 0 < rn R₂ := by have := s.hm.1;linarith only [this,hR]
  have k₁ := t.lo (c₂+R₂)
  rw [rn_add] at k₁
  have hL₂ : L₁ ≤ L₂ := by
    have := hL.trans hL'
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  have k₂ := t.loB c₁ L₁ (by have := iv.l₂;have := f.n₂;omega)
  generalize qlP ((c₂+R₂+1048575)/1048576) = qy at *
  generalize qlB ((c₁+137440002047-L₁)/1048576) = qa at *
  have qA := f.hQa t
  have qC := f.hQc t
  have pA : (0:ℝ) < C.Qa := (mul_pos t.pos (Qp _)).trans_le qA
  have pC : (0:ℝ) < C.Qc := (mul_pos t.pos (Qp _)).trans_le qC
  have r₁ : 1-ratioQ p q ≤ ((C.Qc-qy:ℕ):ℝ)/C.Qc := by
    have h₁ : (qy:ℝ)/C.Qc ≤ Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) := by
      rw [←mul_div_mul_left (Q₀ (rn c₂+rn R₂)) _ t.pos.ne']
      exact div_le_div₀ (mul_pos t.pos (Qp _)).le k₁ (mul_pos t.pos (Qp _)) qC
    have h₂ : Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) ≤ ratioQ p q := j₁
    have h₃ := div_le_div_of_nonneg_right (sub_ge C.Qc qy) pC.le
    rw [sub_div,div_self pC.ne'] at h₃
    linarith only [h₁,h₂,h₃]
  have hD : (0:ℝ) < ((C.Qc-qy:ℕ):ℝ) := by
    have := pj.trans_le r₁
    rwa [lt_div_iff₀ pC,zero_mul] at this
  have hE : Real.exp (th n w) ≤ rh (Nat.succ (pp n w))*rh (Nat.succ (pp n w)) := by
    rw [←half_sq]
    exact mul_le_mul (pp_up hn hw) (pp_up hn hw) (Real.exp_pos _).le (rh_nn _)
  have h₄ : (rh (Nat.succ (pp n w))*rh (Nat.succ (pp n w)))*(((C.Qc-qy:ℕ):ℝ)*C.Qa) ≤ ((qa-C.Qa:ℕ):ℝ)*C.Qc := by
    have h : (((Nat.succ (pp n w)*Nat.succ (pp n w))*((C.Qc-qy)*C.Qa):ℕ):ℝ) ≤ (((qa-C.Qa)*C.Qc*4835703278458516698824704000000:ℕ):ℝ) := by exact_mod_cast hV
    have e : (rh (Nat.succ (pp n w))*rh (Nat.succ (pp n w)))*(((C.Qc-qy:ℕ):ℝ)*C.Qa) =
        (((Nat.succ (pp n w)*Nat.succ (pp n w))*((C.Qc-qy)*C.Qa):ℕ):ℝ)/4835703278458516698824704000000 := by
      unfold rh;push_cast;ring
    rw [e,div_le_iff₀ (by norm_num)]
    refine h.trans (le_of_eq ?_)
    push_cast;ring
  have h₅ := (mul_le_mul_of_nonneg_right hE (mul_pos hD pA).le).trans h₄
  have h₆ : 0 < ((qa-C.Qa:ℕ):ℝ) := by
    have := (mul_pos (Real.exp_pos (th n w)) (mul_pos hD pA)).trans_le h₅
    exact (mul_pos_iff_of_pos_right pC).mp this
  have h₇ : C.Qa < qa := by
    have : 0 < qa-C.Qa := by exact_mod_cast h₆
    omega
  rw [Nat.cast_sub h₇.le] at h₅
  have r₂ : ((qa:ℝ)-C.Qa)/C.Qa ≤ priorRatio a p := by
    refine le_trans ?_ b₁
    unfold priorRatio
    have h₁ : (qa:ℝ)/C.Qa ≤ Q₀ (rn c₁-rn L₁)/Q₀ (rn c₁) := by
      rw [←mul_div_mul_left (Q₀ (rn c₁-rn L₁)) _ t.pos.ne']
      exact div_le_div₀ (mul_pos t.pos (Qp _)).le k₂ (mul_pos t.pos (Qp _)) qA
    rw [sub_div,sub_div,div_self pA.ne',div_self (Qp _).ne']
    exact sub_le_sub_right h₁ _
  rw [e₀,le_div_iff₀ pj]
  refine (mul_le_mul_of_nonneg_left r₁ (Real.exp_pos _).le).trans (le_trans ?_ r₂)
  rw [le_div_iff₀ pA,mul_assoc,mul_comm (_/_) _,mul_div_assoc',←mul_div_assoc,div_le_iff₀ pC]
  refine le_trans (le_of_eq (by ring)) h₅
theorem ratio_hi {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (hL : rn L₁ ≤ p-a) (hL' : p-a ≤ rn L₂) (hR : rn R₁ ≤ q-p) {n w : ℕ} (hn : n < 180) (hw : w ≤ 512)
    (hV : (qhB ((c₂+137438953472-L₂)/1048576)-C.Qd)*C.Qb*4835703278458516698824704000000 ≤
      (Nat.pred (pp n w)*Nat.pred (pp n w))*((C.Qb-qhP ((c₁+R₁)/1048576))*C.Qd)) :
    weight a p/weight p q ≤ Real.exp (th n w) := by
  obtain ⟨f,t,_,_,kn,_,_⟩ := S
  obtain ⟨e₀,pj,pb⟩ := ratio_eq s
  have cp := f.pos kn
  have b₁ := (prior_box cp ⟨hL,hL'⟩ (rn_nn _)).2
  have j₁ := (next_box (U:=q-p) cp ⟨hR,le_rfl⟩ (rn_nn _)).2
  have k₁ := t.hi (c₁+R₁)
  rw [rn_add] at k₁
  have k₂ := t.hiB c₂ L₂ (by have := iv.l₂;have := f.n₂;omega)
  generalize qhP ((c₁+R₁)/1048576) = qr at *
  generalize qhB ((c₂+137438953472-L₂)/1048576) = qx at *
  have qB := f.hQb t
  have qD := f.hQd t
  have pB : (0:ℝ) < C.Qb := by exact_mod_cast f.pb
  have pD : (0:ℝ) < C.Qd := by exact_mod_cast f.pd
  have r₁ : ((C.Qb:ℝ)-qr)/C.Qb ≤ 1-ratioQ p q := by
    have h₁ : Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) ≤ (qr:ℝ)/C.Qb := by
      rw [←mul_div_mul_left (Q₀ (rn c₁+rn R₁)) _ t.pos.ne']
      exact div_le_div₀ (Nat.cast_nonneg _) k₁ pB qB
    have h₂ : ratioQ p q ≤ Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) := j₁
    rw [sub_div,div_self pB.ne']
    linarith only [h₁,h₂]
  have r₂ : priorRatio a p ≤ ((qx-C.Qd:ℕ):ℝ)/C.Qd := by
    refine b₁.trans ?_
    unfold priorRatio
    have h₁ : Q₀ (rn c₂-rn L₂)/Q₀ (rn c₂) ≤ (qx:ℝ)/C.Qd := by
      rw [←mul_div_mul_left (Q₀ (rn c₂-rn L₂)) _ t.pos.ne']
      exact div_le_div₀ (Nat.cast_nonneg _) k₂ pD qD
    refine le_trans ?_ (div_le_div_of_nonneg_right (sub_ge qx C.Qd) pD.le)
    rw [sub_div,sub_div,div_self pD.ne',div_self (Qp _).ne']
    exact sub_le_sub_right h₁ _
  have hX : (0:ℝ) < ((qx-C.Qd:ℕ):ℝ) := by
    have := pb.trans_le r₂
    rwa [lt_div_iff₀ pD,zero_mul] at this
  have hE : rh (Nat.pred (pp n w))*rh (Nat.pred (pp n w)) ≤ Real.exp (th n w) := by
    rw [←half_sq]
    exact mul_le_mul (pp_dn hn hw) (pp_dn hn hw) (rh_nn _) (Real.exp_pos _).le
  have h₄ : ((qx-C.Qd:ℕ):ℝ)*C.Qb ≤ (rh (Nat.pred (pp n w))*rh (Nat.pred (pp n w)))*(((C.Qb-qr:ℕ):ℝ)*C.Qd) := by
    have h : (((qx-C.Qd)*C.Qb*4835703278458516698824704000000:ℕ):ℝ) ≤ (((Nat.pred (pp n w)*Nat.pred (pp n w))*((C.Qb-qr)*C.Qd):ℕ):ℝ) := by exact_mod_cast hV
    have e : (rh (Nat.pred (pp n w))*rh (Nat.pred (pp n w)))*(((C.Qb-qr:ℕ):ℝ)*C.Qd) =
        (((Nat.pred (pp n w)*Nat.pred (pp n w))*((C.Qb-qr)*C.Qd):ℕ):ℝ)/4835703278458516698824704000000 := by
      unfold rh;push_cast;ring
    rw [e,le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) h
    push_cast;ring
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right hE (mul_nonneg (Nat.cast_nonneg (C.Qb-qr)) pD.le))
  have h₆ : 0 < ((C.Qb-qr:ℕ):ℝ) := by
    have h := (mul_pos hX pB).trans_le h₅
    exact (mul_pos_iff_of_pos_right pD).mp ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h)
  have h₇ : qr < C.Qb := by
    have : 0 < C.Qb-qr := by exact_mod_cast h₆
    omega
  rw [Nat.cast_sub h₇.le] at h₅
  rw [e₀,div_le_iff₀ pj]
  refine r₂.trans (le_trans ?_ (mul_le_mul_of_nonneg_left r₁ (Real.exp_pos _).le))
  rw [div_le_iff₀ pD,mul_assoc,mul_comm (_/_) _,mul_div_assoc',←mul_div_assoc,le_div_iff₀ pB]
  refine h₅.trans (le_of_eq (by ring))
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
end
end

/- Source module: N17T -/
@[expose] public section

/-! Fast E.17: credits of the two middle cells and the bounds of the offset from the tie. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Outer (interval_mass_pos)
open Col (seqN seqN_eq BT colV claim)
open Risk (RT)
open Red (risks)
open Src (gm gp er qHi qLo mHi mLo wA wB wG inside dLoG dHiG distLo distHi Jz Wz jt gdown gupp dLo_ok dHi_ok cut_left cut_right var_right)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ} {g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ}

/-! ### One grid cell -/
theorem gmN_eq (G : ℕ) : ((gmN G:ℕ):ℤ) = max 0 (gm G) := by
  unfold gmN gm
  change ((G-(G/8388608+1):ℕ):ℤ) = _
  omega
theorem gpN_eq (G : ℕ) : ((gpN G:ℕ):ℤ) = gp G := by
  unfold gpN gp
  change ((G+G/8388608+1:ℕ):ℤ) = _
  omega
theorem ce₁_eq (a : ℕ) {d : ℕ} (hd : 0 < d) : ((ce₁ a d:ℕ):ℤ) = cup a d := by
  unfold ce₁
  change (((a+(d-1))/d:ℕ):ℤ) = -(-(a:ℤ)/d)
  have h : ((a+(d-1)))/d = (a+d-1)/d := by congr 1;omega
  rw [h]
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  rw [Int.natCast_div,Nat.cast_sub (by omega)]
  push_cast
  symm
  rw [neg_eq_iff_eq_neg]
  refine Int.ediv_eq_iff_of_pos hd' |>.mpr ?_
  have h₁ := Int.ediv_mul_le ((a:ℤ)+d-1) hd'.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self ((a:ℤ)+d-1) hd'
  constructor <;> nlinarith
/-- `K*(S-B)/G` upwards as the difference used in the test. -/
theorem quo_hi (S B G : ℕ) (h : 0 < gm G) : ((ce₁ (52428800000*(S-B)) (gmN G):ℕ):ℤ)-((52428800000*(B-S)/gpN G:ℕ):ℤ) = qHi (52428800000*((S:ℤ)-B)) G := by
  have hg : ((gmN G:ℕ):ℤ) = gm G := by rw [gmN_eq];exact max_eq_right h.le
  have hg' : 0 < gmN G := by omega
  have hp : ((gpN G:ℕ):ℤ) = gp G := gpN_eq G
  rw [ce₁_eq _ hg',Int.natCast_div,hg,hp]
  unfold qHi
  rcases le_or_gt B S with hh|hh
  · rw [if_pos (by omega),Nat.sub_eq_zero_of_le hh]
    push_cast [Nat.cast_sub hh]
    simp
  rw [if_neg (by omega),Nat.sub_eq_zero_of_le hh.le]
  push_cast [Nat.cast_sub hh.le]
  unfold cup
  rw [show -(52428800000*((S:ℤ)-B)) = 52428800000*((B:ℤ)-S) by ring]
  simp
theorem quo_lo (S A G : ℕ) (h : 0 < gm G) : ((52428800000*(A-S)/gpN G:ℕ):ℤ)-((ce₁ (52428800000*(S-A)) (gmN G):ℕ):ℤ) = qLo (52428800000*((A:ℤ)-S)) G := by
  have hg : ((gmN G:ℕ):ℤ) = gm G := by rw [gmN_eq];exact max_eq_right h.le
  have hg' : 0 < gmN G := by omega
  have hp : ((gpN G:ℕ):ℤ) = gp G := gpN_eq G
  rw [ce₁_eq _ hg',Int.natCast_div,hg,hp]
  unfold qLo
  rcases le_or_gt S A with hh|hh
  · rw [if_pos (by omega),Nat.sub_eq_zero_of_le hh]
    push_cast [Nat.cast_sub hh]
    simp [cup]
  rw [if_neg (by omega),Nat.sub_eq_zero_of_le hh.le]
  push_cast [Nat.cast_sub hh.le]
  unfold cup
  rw [show -(52428800000*((S:ℤ)-A)) = 52428800000*((A:ℤ)-S) by ring]
  simp
theorem er_nat (A B : ℕ) : (((A+B)/134217728+1:ℕ):ℤ) = er ((A:ℤ)+B) := by unfold er;push_cast;rfl
theorem dl_ok (X Y A B G V : ℕ) (h : V = 0 → 0 < gm G → False) : dl₁ X Y A B G V = 0 := by
  unfold dl₁ dl₂
  have : 1-(V+(1-gmN G)) = 0 := by
    by_contra hh
    have h₁ : V = 0 := by omega
    have h₂ := gmN_eq G
    exact h h₁ (by omega)
  change _*(1-(V+(1-gmN G))) = 0
  rw [this,Nat.mul_zero]
theorem dl_eq (X Y A B G : ℕ) (h : 0 < gm G) : ((dl₁ X Y A B G 0:ℕ):ℤ) = max 0 ((X:ℤ)-Y-mHi A B G) := by
  have h₂ := gmN_eq G
  have k := quo_hi (A+((A+B)/134217728+1)) B G h
  have e : mHi A B G = qHi (52428800000*(((A+((A+B)/134217728+1):ℕ):ℤ)-B)) G := by
    unfold mHi
    rw [Nat.cast_add A,er_nat]
    congr 2;ring
  rw [e,←k]
  unfold dl₁ dl₂
  change (((X+52428800000*(B-(A+((A+B)/134217728+1)))/gpN G-(Y+ce₁ (52428800000*((A+((A+B)/134217728+1))-B)) (gmN G)))*(1-(0+(1-gmN G))):ℕ):ℤ) = _
  rw [show 1-(0+(1-gmN G)) = 1 by omega,Nat.mul_one]
  omega
theorem dh_bad (X Y A B G V : ℕ) (h : V = 0 → 0 < gm G → False) : 1125899906842624 ≤ dh₁ X Y A B G V := by
  have h₂ := gmN_eq G
  have : 1 ≤ V+(1-gmN G) := by
    by_contra hh
    have h₁ : V = 0 := by omega
    exact h h₁ (by omega)
  unfold dh₁ dh₂
  change _ ≤ _+1125899906842624*(V+(1-gmN G))
  omega
theorem dh_ge (X Y A B G V : ℕ) (h : 0 < gm G) : (X:ℤ)-Y-mLo A B G ≤ ((dh₁ X Y A B G V:ℕ):ℤ) := by
  have k := quo_lo (B+((A+B)/134217728+1)) A G h
  have e : mLo A B G = qLo (52428800000*((A:ℤ)-((B+((A+B)/134217728+1):ℕ):ℤ))) G := by
    unfold mLo
    rw [Nat.cast_add B,er_nat]
    congr 2;ring
  rw [e,←k]
  unfold dh₁ dh₂
  change _ ≤ ((X+ce₁ (52428800000*(B+((A+B)/134217728+1)-A)) (gmN G)-(Y+52428800000*(A-(B+((A+B)/134217728+1)))/gpN G)+1125899906842624*(V+(1-gmN G)):ℕ):ℤ)
  omega
theorem near_lo {i : ℤ} {j X Y A B G V : ℕ} (hA : wA i j = A) (hB : wB i = B) (hG : 0 < G → wG i j = G) (hV : V = 0 → 0 < j ∧ -18561 ≤ i-j)
    (hi : i ≤ 18561) (hX : (X:ℤ)-Y = i*5242880) : ((dl₁ X Y A B G V:ℕ):ℤ) ≤ dLoG i j := by
  have nn : 0 ≤ dLoG i j := by unfold dLoG distLo;split_ifs <;> [exact le_max_left _ _;exact le_rfl]
  by_cases h : V = 0 ∧ 0 < gm G
  · obtain ⟨h₁,h₂⟩ := h
    have h₃ : 0 < G := by
      rcases Nat.eq_zero_or_pos G with hh|hh
      · subst hh;exact absurd h₂ (by decide)
      exact hh
    obtain ⟨h₄,h₅⟩ := hV h₁
    subst h₁
    rw [dl_eq _ _ _ _ _ h₂,hX]
    unfold dLoG distLo
    rw [hG h₃,if_pos (by unfold inside;rw [decide_eq_true_eq];exact ⟨by exact_mod_cast h₄,h₅,hi,h₂⟩),hA,hB]
  rw [dl_ok _ _ _ _ _ _ (fun a b => h ⟨a,b⟩)]
  exact nn
theorem near_hi {N : ℕ} (hN : N = 1125899906842624) {i : ℤ} {j X Y A B G V : ℕ} {z : ℤ} (hA : wA i j = A) (hB : wB i = B) (hG : 0 < G → wG i j = G) (hV : V = 0 → 0 < j ∧ -18561 ≤ i-j)
    (hi : i ≤ 18561) (hX : (X:ℤ)-Y = i*5242880) : dHiG i j z ≤ ((dh₁ X Y A B G V:ℕ):ℤ) ∨ N ≤ dh₁ X Y A B G V := by
  by_cases h : V = 0 ∧ 0 < gm G
  · obtain ⟨h₁,h₂⟩ := h
    have h₃ : 0 < G := by
      rcases Nat.eq_zero_or_pos G with hh|hh
      · subst hh;exact absurd h₂ (by decide)
      exact hh
    obtain ⟨h₄,h₅⟩ := hV h₁
    left
    refine le_trans (le_of_eq ?_) (dh_ge _ _ _ _ _ _ h₂)
    unfold dHiG distHi
    rw [hG h₃,if_pos (by unfold inside;rw [decide_eq_true_eq];exact ⟨by exact_mod_cast h₄,h₅,hi,h₂⟩),hA,hB,hX]
  exact .inr (hN.trans_le (dh_bad _ _ _ _ _ _ (fun a b => h ⟨a,b⟩)))

/-! ### Symmetry of the table -/
theorem jt_zero : jt 0 = 0 := by decide +kernel
theorem Jz_nat (n : ℕ) : Jz jt (n:ℤ) = jt n := by unfold Jz;rw [if_pos (by omega)];rfl
theorem Jz_neg (n : ℕ) : Jz jt (-(n:ℤ)) = -(jt n:ℤ) := by
  unfold Jz
  rcases Nat.eq_zero_or_pos n with h|h
  · subst h
    change (if (0:ℤ) ≤ 0 then ((jt 0:ℕ):ℤ) else _) = _
    rw [if_pos le_rfl,jt_zero];rfl
  rw [if_neg (by omega),Int.natAbs_neg];rfl
theorem Wz_nat (n : ℕ) : Wz Src.wt (n:ℤ) = Src.wt n := rfl
theorem Wz_neg (n : ℕ) : Wz Src.wt (-(n:ℤ)) = Src.wt n := by unfold Wz;rw [Int.natAbs_neg];rfl

theorem FB.i₁s (f : FB C x c₁ c₂) (h : c₁ ≤ c₂) : c₁/5242880 ≤ 18561 := by have := f.c₂s;omega
theorem FB.i₂s (f : FB C x c₁ c₂) : (c₂+5242879)/5242880 ≤ 18561 := by have := f.c₂s;omega

theorem bif_ble {α : Type} (j i : ℕ) (a b : α) : (Bool.rec (motive := fun _ => α) a b (Nat.ble j i)) = if j ≤ i then b else a := by
  cases h : Nat.ble j i
  · rw [if_neg (fun hh => by rw [Red.ble_iff.mpr hh] at h;exact Bool.noConfusion h)]
  rw [if_pos (Red.ble_iff.mp h)]
theorem west_wA {i j : ℕ} : wA (i:ℤ) j = if j ≤ i then (Src.wt (i-j):ℤ) else Src.wt (j-i) := by
  unfold wA
  split_ifs with h
  · rw [←Nat.cast_sub h,Wz_nat]
  rw [show (i:ℤ)-j = -((j-i:ℕ):ℤ) by omega,Wz_neg]
theorem west_wG {i j : ℕ} : wG (i:ℤ) j = if j ≤ i then (jt i:ℤ)-jt (i-j) else (jt i:ℤ)+jt (j-i) := by
  unfold wG
  rw [Jz_nat]
  split_ifs with h
  · rw [←Nat.cast_sub h,Jz_nat]
  rw [show (i:ℤ)-j = -((j-i:ℕ):ℤ) by omega,Jz_neg];ring
theorem east_wA {i j : ℕ} : wA (-(i:ℤ)) j = Src.wt (i+j) := by
  unfold wA
  rw [show -(i:ℤ)-j = -((i+j:ℕ):ℤ) by push_cast;ring,Wz_neg]
theorem east_wG {i j : ℕ} : wG (-(i:ℤ)) j = (jt (i+j):ℤ)-jt i := by
  unfold wG
  rw [show -(i:ℤ)-j = -((i+j:ℕ):ℤ) by push_cast;ring,Jz_neg,Jz_neg];ring

theorem crA₁_le (f : FB C x c₁ c₂) (h : c₁ ≤ c₂) (j : ℕ) :
    ((crA₁ C j (j-C.i₁) (entW (C.i₁-j)) (entW (j-C.i₁)):ℕ):ℤ) ≤ dLoG ((c₁/5242880:ℕ):ℤ) j := by
  unfold crA₁
  rw [bif_ble,f.i₁,f.w₁,f.J₁,wO_eq,wO_eq,jO_eq,jO_eq]
  have hi := f.i₁s h
  generalize c₁/5242880 = i at *
  split_ifs with hj
  · refine near_lo (by rw [west_wA,if_pos hj]) rfl (fun hG => ?_) (fun hV => ?_) (by exact_mod_cast hi) (by change ((5242880*i:ℕ):ℤ)-((0:ℕ):ℤ) = _;push_cast;ring)
    · rw [west_wG,if_pos hj]
      change 0 < jt i-jt (i-j) at hG
      change _ = ((jt i-jt (i-j):ℕ):ℤ)
      omega
    change 1-j = 0 at hV
    omega
  refine near_lo (by rw [west_wA,if_neg hj]) rfl (fun _ => ?_) (fun hV => ?_) (by exact_mod_cast hi) (by change ((5242880*i:ℕ):ℤ)-((0:ℕ):ℤ) = _;push_cast;ring)
  · rw [west_wG,if_neg hj];exact (Nat.cast_add _ _).symm
  change j-i-18561 = 0 at hV
  omega
theorem crC₁_eq (f : FB C x c₁ c₂) {i : ℕ} (hi : i = (c₂+5242879)/5242880) (j : ℕ) : crC₁ C j (j-C.i₂) (entW (C.i₂-j)) (entW (j-C.i₂)) =
    if j ≤ i then dh₁ (5242880*i) 0 (Src.wt (i-j)) (Src.wt i) (jt i-jt (i-j)) (1-j) else dh₁ (5242880*i) 0 (Src.wt (j-i)) (Src.wt i) (jt i+jt (j-i)) (j-i-18561) := by
  unfold crC₁
  rw [bif_ble,f.i₂,f.w₂,f.J₂,wO_eq,wO_eq,jO_eq,jO_eq,hi]
  exact rfl
theorem crC₁_aux {N : ℕ} (hN : N = 1125899906842624) {i j : ℕ} (hi : i ≤ 18561) (z : ℤ) {v : ℕ}
    (hv : v = if j ≤ i then dh₁ (5242880*i) 0 (Src.wt (i-j)) (Src.wt i) (jt i-jt (i-j)) (1-j) else dh₁ (5242880*i) 0 (Src.wt (j-i)) (Src.wt i) (jt i+jt (j-i)) (j-i-18561)) :
    dHiG (i:ℤ) j z ≤ (v:ℤ) ∨ N ≤ v := by
  have hX : ((5242880*i:ℕ):ℤ)-((0:ℕ):ℤ) = i*5242880 := by push_cast;ring
  have hi' : (i:ℤ) ≤ 18561 := by exact_mod_cast hi
  split_ifs at hv with hj
  · rw [hv]
    refine near_hi hN (by rw [west_wA,if_pos hj]) rfl (fun hG => ?_) (fun hV => ?_) hi' hX
    · rw [west_wG,if_pos hj]
      omega
    omega
  rw [hv]
  refine near_hi hN (by rw [west_wA,if_neg hj]) rfl (fun _ => ?_) (fun hV => ?_) hi' hX
  · rw [west_wG,if_neg hj];exact (Nat.cast_add _ _).symm
  omega
theorem crC₁_ge {N : ℕ} (hN : N = 1125899906842624) (f : FB C x c₁ c₂) (j : ℕ) (z : ℤ) :
    dHiG (((c₂+5242879)/5242880:ℕ):ℤ) j z ≤ ((crC₁ C j (j-C.i₂) (entW (C.i₂-j)) (entW (j-C.i₂)):ℕ):ℤ) ∨
      N ≤ crC₁ C j (j-C.i₂) (entW (C.i₂-j)) (entW (j-C.i₂)) := crC₁_aux hN f.i₂s z (crC₁_eq f rfl j)
theorem crD₁_le (f : FB C x c₁ c₂) (j : ℕ) :
    ((crD₁ C j (C.i₂+j) (entW (C.i₂+j)):ℕ):ℤ) ≤ dLoG (-(((c₂+5242879)/5242880:ℕ):ℤ)) j := by
  unfold crD₁
  rw [f.i₂,f.w₂,f.J₂,wO_eq,jO_eq]
  generalize (c₂+5242879)/5242880 = i at *
  refine near_lo east_wA (by unfold wB;rw [Wz_neg]) (fun hG => ?_) (fun hV => ?_) (by omega) (by change ((0:ℕ):ℤ)-((5242880*i:ℕ):ℤ) = _;push_cast;ring)
  · rw [east_wG]
    change 0 < jt (i+j)-jt i at hG
    change _ = ((jt (i+j)-jt i:ℕ):ℤ)
    omega
  change i+j-18561+(1-j) = 0 at hV
  omega
theorem crB₁_ge {N : ℕ} (hN : N = 1125899906842624) (f : FB C x c₁ c₂) (j : ℕ) (z : ℤ) :
    dHiG (-((c₁/5242880:ℕ):ℤ)) j z ≤ ((crB₁ C j (C.i₁+j) (entW (C.i₁+j)):ℕ):ℤ) ∨ N ≤ crB₁ C j (C.i₁+j) (entW (C.i₁+j)) := by
  unfold crB₁
  rw [f.i₁,f.w₁,f.J₁,wO_eq,jO_eq]
  generalize c₁/5242880 = i at *
  refine near_hi hN east_wA (by unfold wB;rw [Wz_neg]) (fun hG => ?_) (fun hV => ?_) (by omega) (by change ((0:ℕ):ℤ)-((5242880*i:ℕ):ℤ) = _;push_cast;ring)
  · rw [east_wG]
    change 0 < jt (i+j)-jt i at hG
    change _ = ((jt (i+j)-jt i:ℕ):ℤ)
    omega
  change i+j-18561+(1-j) = 0 at hV
  omega

/-! ### The two credits in reals -/
theorem cdL_ok {x : ℕ} {D : ℝ} (h : rn x ≤ D) : rn (cdL x) ≤ 0.04*0.021*D^2 := by
  have h₁ := rn_mul_dn x x
  have h₂ := div_dn (84*(x*x/2097152000)) 100000
  have h₃ : rn x*rn x ≤ D^2 := by rw [sq];exact mul_le_mul h h (rn_nn _) ((rn_nn _).trans h)
  have h₄ : rn (cdL x) ≤ 0.00084*rn (x*x/2097152000) := by
    unfold cdL rn
    change ((84*(x*x/2097152000)/100000:ℕ):ℝ)/_ ≤ _
    push_cast at h₂ ⊢
    linarith only [h₂]
  linarith only [h₁,h₃,h₄]
theorem cdH_ok {x v : ℕ} {D V : ℝ} (h₀ : 0 ≤ D) (h : D ≤ rn x) (hv : 84*V ≤ rn v) : 0.04*(0.042*D^2+(0.042-0.021)*V) ≤ rn (cdH v x) := by
  have h₁ := rn_mul_up x x
  have h₂ := div_up (n:=168*((x*x+2097151999)/2097152000)+v) (d:=100000) (by norm_num)
  have h₃ : D^2 ≤ rn x*rn x := by rw [sq];exact mul_le_mul h h h₀ (rn_nn _)
  have h₄ : 0.00168*rn ((x*x+2097151999)/2097152000)+rn v/100000 ≤ rn (cdH v x) := by
    unfold cdH rn
    change _ ≤ (((168*((x*x+2097151999)/2097152000)+v+99999)/100000:ℕ):ℝ)/_
    change _ ≤ (((168*((x*x+2097151999)/2097152000)+v+99999)/100000:ℕ):ℝ) at h₂
    push_cast at h₂ ⊢
    linarith only [h₂]
  linarith only [h₁,h₃,h₄,hv]
theorem gdown_nat (n : ℕ) : gdown (n:ℤ) = ((n/5242880:ℕ):ℤ) := by unfold gdown;push_cast;rfl
theorem gupp_nat (n : ℕ) : gupp (n:ℤ) = (((n+5242879)/5242880:ℕ):ℤ) := by unfold gupp cup;omega
theorem gdown_neg (n : ℕ) : gdown (-(n:ℤ)) = -(((n+5242879)/5242880:ℕ):ℤ) := by unfold gdown;omega
theorem gupp_neg (n : ℕ) : gupp (-(n:ℤ)) = -((n/5242880:ℕ):ℤ) := by unfold gupp cup;omega
theorem far_dist {D : ℝ} (h : D ≤ 32.768) {n : ℕ} (hn : 1125899906842624 ≤ n) : D ≤ rn n :=
  h.trans (le_trans (by norm_num [rn]) (rn_mono hn))

theorem crA_ok (f : FB C x c₁ c₂) (hc : c₁ ≤ c₂) (hp : rn c₁ ≤ p) (ha : a < p) {L : ℕ} (hL : rn L ≤ p-a) :
    rn (crA C (L/5242880)) ≤ 0.04*0.021*|p-meanX classical a p|^2 := by
  unfold crA
  refine cdL_ok ?_
  have h := (dLo_ok (c:=(c₁:ℤ)) (z:=(L:ℤ)) (p:=p) (by rw [rn_rd];exact hp) (sub_pos.mpr ha) (by rw [rn_rd];exact hL)).2
  rw [←cut_left ha] at h
  refine le_trans ?_ h
  rw [←rn_rd]
  refine rd_mono ?_
  unfold Src.dLo
  rw [gdown_nat,gdown_nat]
  exact crA₁_le f hc _
theorem crD_ok (f : FB C x c₁ c₂) (hp : p ≤ rn c₂) (hq : p < q) {R : ℕ} (hR : rn R ≤ q-p) :
    rn (crD C (R/5242880)) ≤ 0.04*0.021*|p-meanX classical p q|^2 := by
  unfold crD
  refine cdL_ok ?_
  have h := (dLo_ok (c:=-(c₂:ℤ)) (z:=(R:ℤ)) (p:=-p) (by rw [rd_neg,rn_rd];exact neg_le_neg hp) (sub_pos.mpr hq) (by rw [rn_rd];exact hR)).2
  rw [←cut_right hq] at h
  refine le_trans ?_ h
  rw [←rn_rd]
  refine rd_mono ?_
  unfold Src.dLo
  rw [gdown_neg,gdown_nat]
  exact crD₁_le f _
theorem crC_ok (f : FB C x c₁ c₂) (hp : p ≤ rn c₂) (ha : a < p) {L : ℕ} (hL : p-a ≤ rn L) (hs : L ≤ C.m₂) {V : ℝ} (hV : 84*V ≤ rn C.vL) :
    0.04*(0.042*|p-meanX classical a p|^2+(0.042-0.021)*V) ≤ rn (crC C ((L+5242879)/5242880)) := by
  unfold crC
  refine cdH_ok (abs_nonneg _) ?_ hV
  have h := dHi_ok (c:=(c₂:ℤ)) (z:=(L:ℤ)) (p:=p) (by rw [rn_rd];exact hp) (sub_pos.mpr ha) (by rw [rn_rd];exact hL)
  have k : |p-meanX classical a p| ≤ 32.768 := by
    rw [cut_left ha]
    have h₁ := (mean_inside (p:=classical) rfl (sub_lt_self p (sub_pos.mpr ha))).1
    have h₂ := rn_mono (hs.trans f.n₂)
    have : rn 68719476736 = 32.768 := by norm_num [rn]
    linarith only [h₁,h₂,hL,this]
  rw [←cut_left ha] at h
  rcases crC₁_ge rfl f ((L+5242879)/5242880) L with h₁|h₁
  · refine h.trans ?_
    rw [←rn_rd]
    refine rd_mono ?_
    unfold Src.dHi
    rw [gupp_nat,gupp_nat]
    exact h₁
  exact far_dist k h₁
theorem crB_ok (f : FB C x c₁ c₂) (hp : rn c₁ ≤ p) (hq : p < q) {R : ℕ} (hR : q-p ≤ rn R) (hs : R ≤ C.m₄) {V : ℝ} (hV : 84*V ≤ rn C.vR) :
    0.04*(0.042*|p-meanX classical p q|^2+(0.042-0.021)*V) ≤ rn (crB C ((R+5242879)/5242880)) := by
  unfold crB
  refine cdH_ok (abs_nonneg _) ?_ hV
  have h := dHi_ok (c:=-(c₁:ℤ)) (z:=(R:ℤ)) (p:=-p) (by rw [rd_neg,rn_rd];exact neg_le_neg hp) (sub_pos.mpr hq) (by rw [rn_rd];exact hR)
  have k : |p-meanX classical p q| ≤ 32.768 := by
    rw [cut_right hq]
    have h₁ := (mean_inside (p:=classical) rfl (sub_lt_self (-p) (sub_pos.mpr hq))).1
    have h₂ := rn_mono (hs.trans f.n₄)
    have : rn 68719476736 = 32.768 := by norm_num [rn]
    linarith only [h₁,h₂,hR,this]
  rw [←cut_right hq] at h
  rcases crB₁_ge rfl f ((R+5242879)/5242880) R with h₁|h₁
  · refine h.trans ?_
    rw [←rn_rd]
    refine rd_mono ?_
    unfold Src.dHi
    rw [gupp_neg,gupp_nat]
    exact h₁
  exact far_dist k h₁

/-! ### The tie with the actual risks -/
theorem tie_true (s : Spot G TT a p q) (hg : 0 < (stats TT a p q).g) :
    halfPaid (Adjacent.turn (signal TT p q) 0)+halfPaid (signal TT p q)-
      min 0.30 (halfPaid (Adjacent.turn (signal TT a p) 0)+halfPaid (signal TT a p)+0.000118)+0.04*0.021*|p-meanX classical a p|^2-
      0.04*(0.042*|p-meanX classical p q|^2+(0.042-0.021)*Outer.Debit.Source.variance classical p q) ≤ 0.08*(stats TT a p q).g*(stats TT a p q).e ∧
    0.08*(stats TT a p q).g*(stats TT a p q).e ≤ min 0.30 (halfPaid (Adjacent.turn (signal TT p q) 0)+halfPaid (signal TT p q)+0.000118)-
      (halfPaid (Adjacent.turn (signal TT a p) 0)+halfPaid (signal TT a p))+
      0.04*(0.042*|p-meanX classical a p|^2+(0.042-0.021)*Outer.Debit.Source.variance classical a p)-0.04*0.021*|p-meanX classical p q|^2 := by
  have ho := orientations_of_passages all_passages103
  let W : Debit := ⟨⟨|p-meanX classical a p|,|p-meanX classical a p|⟩,Outer.Debit.Source.variance classical a p,
    ⟨halfPaid (Adjacent.turn (signal TT a p) 0),halfPaid (Adjacent.turn (signal TT a p) 0)⟩,⟨halfPaid (signal TT a p),halfPaid (signal TT a p)⟩⟩
  let U : Debit := ⟨⟨|p-meanX classical p q|,|p-meanX classical p q|⟩,Outer.Debit.Source.variance classical p q,
    ⟨halfPaid (Adjacent.turn (signal TT p q) 0),halfPaid (Adjacent.turn (signal TT p q) 0)⟩,⟨halfPaid (signal TT p q),halfPaid (signal TT p q)⟩⟩
  have tw : W.test TT a p p := ⟨abs_nonneg _,⟨le_rfl,le_rfl⟩,le_rfl,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  have tu : U.test TT p q p := ⟨abs_nonneg _,⟨le_rfl,le_rfl⟩,le_rfl,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  have h8 : 0 < 0.08*(stats TT a p q).g := by positivity
  have h := tie_bounds (A:=⟨(stats TT a p q).g,(stats TT a p q).g⟩) (B:=⟨(score W U).lo/(0.08*(stats TT a p q).g),(score W U).hi/(0.08*(stats TT a p q).g)⟩)
    s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm tw tu ⟨le_rfl,le_rfl⟩
    ⟨hg,(mul_div_cancel₀ _ h8.ne').le,(mul_div_cancel₀ _ h8.ne').le,(mul_div_cancel₀ _ h8.ne').ge,(mul_div_cancel₀ _ h8.ne').ge⟩
  obtain ⟨h₁,h₂⟩ := h
  change _/_ ≤ _ at h₁
  change _ ≤ _/_ at h₂
  rw [div_le_iff₀' h8] at h₁
  rw [le_div_iff₀' h8] at h₂
  exact ⟨h₁,h₂⟩

theorem div_lo {p q : ℕ} {g e : ℝ} (h₁ : 0 < g₁) (hg : rn g₁ ≤ g) (hg' : g ≤ rn g₂) (he : 0 ≤ e+32.768) (h : rn p-rn q ≤ 0.08*g*e) :
    rn (68719476736+(p-q)*26214400000/g₂-((q-p)*26214400000+(g₁-1))/g₁) ≤ e+32.768 := by
  have p₁ := rn_pos h₁
  have pg := p₁.trans_le hg
  have p₂ := pg.trans_le hg'
  have q₂ : (0:ℝ) < g₂ := by unfold rn at p₂;linarith only [p₂]
  refine rn_sub_le ?_ he
  have c : rn 68719476736 = 32.768 := by norm_num [rn]
  rw [rn_add,c]
  rcases le_total q p with hh|hh
  · have k₁ : rn ((p-q)*26214400000/g₂) ≤ rn (p-q)/(0.08*rn g₂) := by
      rw [le_div_iff₀ (by positivity)]
      have := div_dn ((p-q)*26214400000) g₂
      rw [le_div_iff₀ q₂] at this
      unfold rn
      push_cast at this ⊢
      linarith only [this]
    have k₂ := rn_nn (((q-p)*26214400000+(g₁-1))/g₁)
    have k₃ : rn (p-q)/(0.08*rn g₂) ≤ e := by
      have n := rn_nn (p-q)
      refine (div_le_div_of_nonneg_left n (by positivity : 0 < 0.08*g) (by linarith only [hg'])).trans ?_
      rw [div_le_iff₀ (by positivity),rn_sub hh]
      linarith only [h]
    linarith only [k₁,k₂,k₃]
  rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul,Nat.zero_div,show rn 0 = 0 by norm_num [rn]]
  have k₁ : rn (q-p)/(0.08*rn g₁) ≤ rn (((q-p)*26214400000+(g₁-1))/g₁) := by
    rw [div_le_iff₀ (by positivity)]
    have := div_up (n:=(q-p)*26214400000) h₁
    rw [div_le_iff₀ (by exact_mod_cast h₁)] at this
    unfold rn
    push_cast at this ⊢
    linarith only [this]
  have k₂ : -e ≤ rn (q-p)/(0.08*rn g₁) := by
    have n := rn_nn (q-p)
    refine le_trans ?_ (div_le_div_of_nonneg_left n (by positivity : 0 < 0.08*rn g₁) (by linarith only [hg] : 0.08*rn g₁ ≤ 0.08*g))
    rw [le_div_iff₀ (by positivity),rn_sub hh]
    linarith only [h]
  linarith only [k₁,k₂]
theorem div_hi {p q : ℕ} {g e : ℝ} (h₁ : 0 < g₁) (hg : rn g₁ ≤ g) (hg' : g ≤ rn g₂) (h : 0.08*g*e ≤ rn p-rn q) :
    e+32.768 ≤ rn (68719476736+((p-q)*26214400000+(g₁-1))/g₁-(q-p)*26214400000/g₂) := by
  have p₁ := rn_pos h₁
  have pg := p₁.trans_le hg
  have p₂ := pg.trans_le hg'
  have q₂ : (0:ℝ) < g₂ := by unfold rn at p₂;linarith only [p₂]
  refine le_trans ?_ (rn_sub_ge _ _)
  have c : rn 68719476736 = 32.768 := by norm_num [rn]
  rw [rn_add,c]
  rcases le_total q p with hh|hh
  · rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul,Nat.zero_div,show rn 0 = 0 by norm_num [rn]]
    have k₁ : rn (p-q)/(0.08*rn g₁) ≤ rn (((p-q)*26214400000+(g₁-1))/g₁) := by
      rw [div_le_iff₀ (by positivity)]
      have := div_up (n:=(p-q)*26214400000) h₁
      rw [div_le_iff₀ (by exact_mod_cast h₁)] at this
      unfold rn
      push_cast at this ⊢
      linarith only [this]
    have k₂ : e ≤ rn (p-q)/(0.08*rn g₁) := by
      have n := rn_nn (p-q)
      refine le_trans ?_ (div_le_div_of_nonneg_left n (by positivity : 0 < 0.08*rn g₁) (by linarith only [hg] : 0.08*rn g₁ ≤ 0.08*g))
      rw [le_div_iff₀ (by positivity),rn_sub hh]
      linarith only [h]
    linarith only [k₁,k₂]
  have k₀ := rn_nn (((p-q)*26214400000+(g₁-1))/g₁)
  have k₁ : rn ((q-p)*26214400000/g₂) ≤ rn (q-p)/(0.08*rn g₂) := by
    rw [le_div_iff₀ (by positivity)]
    have := div_dn ((q-p)*26214400000) g₂
    rw [le_div_iff₀ q₂] at this
    unfold rn
    push_cast at this ⊢
    linarith only [this]
  have k₃ : rn (q-p)/(0.08*rn g₂) ≤ -e := by
    have n := rn_nn (q-p)
    refine (div_le_div_of_nonneg_left n (by positivity : 0 < 0.08*g) (by linarith only [hg'])).trans ?_
    rw [div_le_iff₀ (by positivity),rn_sub hh]
    linarith only [h]
  linarith only [k₀,k₁,k₃]

/-! ### The bounds -/
def tcD (x : Env) : TC := ⟨x.west,x.east,x.cls,Src.dLo x.k.c.lo,Src.dHi x.k.c.hi,fun _ => x.VL,Src.dLo (-x.k.c.hi),Src.dHi (-x.k.c.lo),fun _ => x.VR⟩
structure Sit' (C : FN) (x : Env) (c₁ c₂ : ℕ) (κ : ℝ) (H L : ℕ → RT) (s : Spot G TT a p q) : Prop extends Sit C x c₁ c₂ κ s where
  rk : (risks H L).OK
  hH : C.H = H x.cls
  hL : C.L = L x.cls
  sd : Sided TT a p q (tcD x)
  vl : ∀ (z : ℤ) (a p : ℝ), z ≤ x.k.U₀ → x.k.c.re.has p → a < p → p-a ≤ rd z → Outer.Debit.Source.variance classical a p ≤ rd x.VL
  vr : ∀ (z : ℤ) (p q : ℝ), z ≤ x.k.S₀ → x.k.c.re.has p → p < q → q-p ≤ rd z → Outer.Debit.Source.variance classical p q ≤ rd x.VR
theorem Hs.gpos (iv : Iv C g₁ L₁ L₂ R₁ R₂) (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) : 0 < (stats TT a p q).g :=
  (rn_pos (lt_of_lt_of_le (by norm_num) iv.g)).trans_le h.g₁
theorem vars_ok {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) :
    rawMoment (centered TT a p) 2 ≤ rd (Risk.vz x.cls:ℤ) ∧ rawMoment (centered TT p q) 2 ≤ rd (Risk.vz x.cls:ℤ) := by
  have ho := orientations_of_passages all_passages103
  obtain ⟨f,_,_,num,kn,_,_⟩ := S
  have hL₁ := rn_pos (lt_of_lt_of_le f.n₁ iv.l₁)
  have hR₁ := rn_pos (lt_of_lt_of_le f.n₃ iv.r₁)
  have hL : p-a ∈ Icc (rn L₁) (rn L₂) := ⟨h.L₁,h.L₂⟩
  have hR : q-p ∈ Icc (rn R₁) (rn R₂) := ⟨h.R₁,h.R₂⟩
  obtain ⟨w,y⟩ := pair s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm
  have s₁ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    s.hw.1 (s.hn.1.le.trans s.hw.2) s.ha s.hp s.hn
  have s₂ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    (s.hw.1.trans s.hm.1.le) s.hw.2 s.hp s.hq s.hm
  have va := num.left (rn L₁) (rn L₂) (by rw [f.m₁,rn_rd];exact rn_mono iv.l₁) (by rw [f.m₂,rn_rd];exact rn_mono iv.l₂) hL₁ (hL.1.trans hL.2)
  have vb := num.right (rn R₁) (rn R₂) (by rw [f.m₃,rn_rd];exact rn_mono iv.r₁) (by rw [f.m₄,rn_rd];exact rn_mono iv.r₂) hR₁ (hR.1.trans hR.2)
  have a4 : rd x.k.va.hi ≤ rd (Risk.vz x.cls:ℤ) := rd_mono (by rw [f.a₂];exact_mod_cast f.a₄)
  have b4 : rd x.k.vb.hi ≤ rd (Risk.vz x.cls:ℤ) := rd_mono (by rw [f.b₂];exact_mod_cast f.b₄)
  constructor
  · exact (packet_variances s.ht w s₁ (source_variance_box kn.pos hL hL₁)).2.trans (va.2.2.trans a4)
  have h₇ := (turned_variances s.ht y s₂ kn.pos hR hR₁).2.trans (vb.2.2.trans b4)
  have he : rawMoment (Adjacent.turn (centered TT p q) 0) 2 = rawMoment (centered TT p q) 2 := by
    rw [rawMoment,Adjacent.turn,integral_map (by fun_prop)
      (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable]
    simp only [zero_sub,neg_sq,rawMoment]
  rwa [he] at h₇

theorem cap_rn : (0.30:ℝ) = rn 629145600 := by norm_num [rn]
theorem rem_rn : (0.000118:ℝ) ≤ rd 247464 := by norm_num [rd]
theorem ta₃_ok {u₁ u₂ : ℕ} {V : ℕ} {g e : ℝ} (h₁ : 0 < g₁) (hg : rn g₁ ≤ g) (hg' : g ≤ rn g₂) (ho : rn o₁ ≤ e+32.768) (h : V = 0 → rn u₁-rn u₂ ≤ 0.08*g*e) :
    rn (ta₃ g₁ g₂ o₁ V u₁ u₂) ≤ e+32.768 := by
  unfold ta₃
  change rn (o₁+(_*(1-V)-o₁)) ≤ _
  rw [nmax,rn_max]
  refine max_le ho ?_
  have he := (rn_nn o₁).trans ho
  rcases Nat.eq_zero_or_pos V with hV|hV
  · rw [hV,Nat.sub_zero,Nat.mul_one]
    exact div_lo h₁ hg hg' he (h hV)
  rw [Nat.sub_eq_zero_of_le hV,Nat.mul_zero]
  exact (by norm_num [rn] : rn 0 ≤ 0).trans he
theorem tb₃_ok {u₁ u₂ : ℕ} {V : ℕ} {g e : ℝ} (h₁ : 0 < g₁) (hg : rn g₁ ≤ g) (hg' : g ≤ rn g₂) (ho : e+32.768 ≤ rn o₂) (h : V = 0 → 0.08*g*e ≤ rn u₁-rn u₂) :
    e+32.768 ≤ rn (tb₃ g₁ g₂ o₂ V u₁ u₂) := by
  unfold tb₃
  change _ ≤ rn (o₂-(o₂-(_+V*o₂)))
  rw [nmin,rn_min]
  refine le_min ho ?_
  rcases Nat.eq_zero_or_pos V with hV|hV
  · rw [hV,Nat.zero_mul,Nat.add_zero]
    exact div_hi h₁ hg hg' (h hV)
  exact ho.trans (rn_mono ((Nat.le_mul_of_pos_left o₂ hV).trans (Nat.le_add_left _ _)))

theorem lin_ta {R₁ R₂ W₁ E₂ T CA CB rF rE rW rG rA rB : ℝ} (h : R₂+E₂-min 0.30 (W₁+R₁+0.000118)+CA-CB ≤ T)
    (h₁ : rF ≤ R₂) (h₂ : rE ≤ E₂) (h₃ : W₁+0.000118 ≤ rW) (h₄ : R₁ ≤ rG) (h₅ : rA ≤ CA) (h₆ : CB ≤ rB) :
    rF+(rE+rA)-(min 0.30 (rW+rG)+rB) ≤ T := by
  have := min_le_min (le_refl (0.30:ℝ)) (by linarith only [h₃,h₄] : W₁+R₁+0.000118 ≤ rW+rG)
  linarith only [h,h₁,h₂,h₅,h₆,this]
theorem lin_tb {R₁ R₂ W₁ E₂ T CA CB rF rE rW rG rA rB : ℝ} (h : T ≤ min 0.30 (R₂+E₂+0.000118)-(W₁+R₁)+CA-CB)
    (h₁ : R₂ ≤ rF) (h₂ : E₂+0.000118 ≤ rE) (h₃ : rW ≤ W₁) (h₄ : rG ≤ R₁) (h₅ : CA ≤ rA) (h₆ : rB ≤ CB) :
    T ≤ min 0.30 (rE+rF)+rA-(rW+rG+rB) := by
  have := min_le_min (le_refl (0.30:ℝ)) (by linarith only [h₁,h₂] : R₂+E₂+0.000118 ≤ rE+rF)
  linarith only [h,h₃,h₄,h₅,h₆,this]

theorem ta_ok {H L : ℕ → RT} {s : Spot G TT a p q} (S : Sit' C x c₁ c₂ κ H L s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (v : ℕ) :
    rn (taN C v g₁ g₂ o₁ L₁ R₂) ≤ (stats TT a p q).e+32.768 := by
  have f := S.f
  obtain ⟨v₁,v₂⟩ := vars_ok S.toSit iv h
  have hg := h.gpos iv
  have cp := f.pos S.kn
  have cc : c₁ ≤ c₂ := by
    have := cp.1.trans cp.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  unfold taN ta₁ ta₂
  simp only [seqN_eq]
  generalize Nat.land (Nat.shiftRight v 3) 255 = n
  generalize Nat.shiftRight v 11 = w
  refine ta₃_ok (lt_of_lt_of_le (by norm_num) iv.g) h.g₁ h.g₂ h.o₁ fun hV => ?_
  rw [show Nat.shiftRight (Nat.sub C.ca L₁) 20 = (c₁+137440002047-L₁)/1048576 by rw [f.ca];exact shr _ 20,
    show Nat.shiftRight (Nat.add C.cy R₂) 20 = (c₂+R₂+1048575)/1048576 by rw [f.cy];exact (shr _ 20).trans (by congr 1;exact Nat.add_right_comm _ _ _)] at hV
  change _-_+(n-178+(w-512)) = 0 at hV
  obtain ⟨hV,hn,hw⟩ : (Nat.succ (pp n w)*Nat.succ (pp n w))*((C.Qc-qlP ((c₂+R₂+1048575)/1048576))*C.Qa) ≤
      (qlB ((c₁+137440002047-L₁)/1048576)-C.Qa)*C.Qc*4835703278458516698824704000000 ∧ n ≤ 178 ∧ w ≤ 512 := by
    refine ⟨?_,?_,?_⟩
    · exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_add_eq_zero_right hV)
    · have := Nat.eq_zero_of_add_eq_zero_left hV;omega
    have := Nat.eq_zero_of_add_eq_zero_left hV;omega
  have hr := ratio_lo S.toSit iv h.L₁ h.L₂ h.R₂ (by omega) hw hV
  obtain ⟨r₁,r₂⟩ := face_lo S.rk S.hH S.hL s hn hw h.g₁ h.g₂ hr v₁ v₂
  have t := (tie_true s hg).1
  have b₁ := crA_ok f cc cp.1 s.hn.1 h.L₁
  have V' : 84*Outer.Debit.Source.variance classical p q ≤ rn C.vR := by
    have := S.vr (C.m₄:ℤ) p q (le_of_eq f.m₄.symm) S.kn.pos s.hm.1 (by rw [rn_rd];exact h.R₂.trans (rn_mono iv.r₂))
    rw [←rn_rd,←f.vR]
    have e : rd (84*x.VR) = 84*rd x.VR := by unfold rd;push_cast;ring
    rw [e];linarith only [this]
  have b₂ := crB_ok f cp.1 s.hm.1 h.R₂ iv.r₂ V'
  have e₁ : rn C.el ≤ halfPaid (signal TT p q) := by rw [←rn_rd,←f.el];exact S.sd.east.1
  have e₂ : halfPaid (Adjacent.turn (signal TT a p) 0)+0.000118 ≤ rn C.wh := by
    rw [←rn_rd,←f.wh,rd_add]
    exact add_le_add S.sd.west.2 rem_rn
  change rn (_+(C.el+crA C (L₁/5242880)))-rn (629145600-(629145600-(C.wh+_))+crB C ((R₂+5242879)/5242880)) ≤ _
  rw [nmin,rn_add,rn_add,rn_add,rn_min,rn_add,←cap_rn]
  exact lin_ta t r₁ e₁ e₂ r₂ b₁ b₂
theorem tb_ok {H L : ℕ → RT} {s : Spot G TT a p q} (S : Sit' C x c₁ c₂ κ H L s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (v : ℕ) :
    (stats TT a p q).e+32.768 ≤ rn (tbN C v g₁ g₂ o₂ L₂ R₁) := by
  have f := S.f
  obtain ⟨v₁,v₂⟩ := vars_ok S.toSit iv h
  have hg := h.gpos iv
  have cp := f.pos S.kn
  unfold tbN tb₁ tb₂
  simp only [seqN_eq]
  generalize Nat.land (Nat.shiftRight v 3) 255 = n
  generalize Nat.shiftRight v 11 = w
  refine tb₃_ok (lt_of_lt_of_le (by norm_num) iv.g) h.g₁ h.g₂ h.o₂ fun hV => ?_
  rw [show Nat.shiftRight (Nat.sub C.cx L₂) 20 = (c₂+137438953472-L₂)/1048576 by rw [f.cx];exact shr _ 20,
    show Nat.shiftRight (Nat.add C.cr R₁) 20 = (c₁+R₁)/1048576 by rw [f.cr];exact shr _ 20] at hV
  change _-_+(n-178+(w-512)) = 0 at hV
  obtain ⟨hV,hn,hw⟩ : (qhB ((c₂+137438953472-L₂)/1048576)-C.Qd)*C.Qb*4835703278458516698824704000000 ≤
      (Nat.pred (pp n w)*Nat.pred (pp n w))*((C.Qb-qhP ((c₁+R₁)/1048576))*C.Qd) ∧ n ≤ 178 ∧ w ≤ 512 := by
    refine ⟨?_,?_,?_⟩
    · exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_add_eq_zero_right hV)
    · have := Nat.eq_zero_of_add_eq_zero_left hV;omega
    have := Nat.eq_zero_of_add_eq_zero_left hV;omega
  have hr := ratio_hi S.toSit iv h.L₁ h.L₂ h.R₁ (by omega) hw hV
  obtain ⟨r₁,r₂⟩ := face_hi S.rk S.hH S.hL s hn hw h.g₁ h.g₂ hr v₁ v₂
  have t := (tie_true s hg).2
  have b₁ := crD_ok f cp.2 s.hm.1 h.R₁
  have V' : 84*Outer.Debit.Source.variance classical a p ≤ rn C.vL := by
    have := S.vl (C.m₂:ℤ) a p (le_of_eq f.m₂.symm) S.kn.pos s.hn.1 (by rw [rn_rd];exact h.L₂.trans (rn_mono iv.l₂))
    rw [←rn_rd,←f.vL]
    have e : rd (84*x.VL) = 84*rd x.VL := by unfold rd;push_cast;ring
    rw [e];linarith only [this]
  have b₂ := crC_ok f cp.2 s.hn.1 h.L₂ iv.l₂ V'
  have e₁ : rn C.wl ≤ halfPaid (Adjacent.turn (signal TT a p) 0) := by rw [←rn_rd,←f.wl];exact S.sd.west.1
  have e₂ : halfPaid (signal TT p q)+0.000118 ≤ rn C.eh := by
    rw [←rn_rd,←f.eh,rd_add]
    exact add_le_add S.sd.east.2 rem_rn
  change _ ≤ rn (629145600-(629145600-(C.eh+_))+crC C ((L₂+5242879)/5242880))-rn (C.wl+_+crD C (R₁/5242880))
  rw [nmin,rn_add,rn_add (C.wl+_),rn_add C.wl,rn_min,rn_add,←cap_rn]
  exact lin_tb t r₂ e₂ e₁ r₁ b₂ b₁
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
end
end

/- Source module: N17R -/
@[expose] public section

/-! Fast E.17: soundness of the run of a plan. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim)
open Risk (RT)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {W : WN} {x : Env} {c₁ c₂ : ℕ} {g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ}
variable {g₁' g₂' o₁' o₂' d₁' d₂' e₁' e₂' L₁' L₂' R₁' R₂' : ℕ}

theorem Iv.mono (h : Iv C g₁ L₁ L₂ R₁ R₂) (h₁ : g₁ ≤ g₁') (h₂ : L₁ ≤ L₁') (h₃ : L₂' ≤ L₂) (h₄ : R₁ ≤ R₁') (h₅ : R₂' ≤ R₂) :
    Iv C g₁' L₁' L₂' R₁' R₂' := ⟨h.g.trans h₁,h.l₁.trans h₂,h₃.trans h.l₂,h.r₁.trans h₄,h₅.trans h.r₂⟩
theorem mx_ok {a b : ℕ} {y : ℝ} (h₁ : rn a ≤ y) (h₂ : rn b ≤ y) : rn (Nat.add a (Nat.sub b a)) ≤ y := by
  change rn (a+(b-a)) ≤ y
  rw [nmax,rn_max];exact max_le h₁ h₂
theorem mn_ok {a b : ℕ} {y : ℝ} (h₁ : y ≤ rn a) (h₂ : y ≤ rn b) : y ≤ rn (Nat.sub a (Nat.sub a b)) := by
  change y ≤ rn (a-(a-b))
  rw [nmin,rn_min];exact le_min h₁ h₂
theorem mx_le (a b : ℕ) : a ≤ Nat.add a (Nat.sub b a) := Nat.le_add_right _ _
theorem mn_le (a b : ℕ) : Nat.sub a (Nat.sub a b) ≤ a := Nat.sub_le _ _
theorem c36 : rn 68719476736 = 32.768 := by norm_num [rn]

/-- What a continuation has to be told. -/
def Cont (C : FN) (y : Cut) (k : St) (Q : Prop) : Prop := ∀ g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ,
  Hs y g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ → Iv C g₁ L₁ L₂ R₁ R₂ → k g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ = true → Q
/-- What is known about the neighbours. -/
structure Nb (C : FN) (y : Cut) : Prop where
  law : Law y
  l₁ : y.dl+rn C.l₁ ≤ y.L
  l₂ : y.L ≤ y.dl+rn C.l₂
  r₁ : y.dr+rn C.r₁ ≤ y.R
  r₂ : y.R ≤ y.dr+rn C.r₂
theorem Nb.of (f : FB C x c₁ c₂) {s : Spot G TT a p q} (kn : Known s x.k) : Nb C (stats TT a p q) := by
  have hl := Sweep.law TT a p q
  have e : (stats TT a p q).dl+(stats TT (leftN s.ht a) a p).dr = (stats TT a p q).L := by
    simp only [stats,Outer.Ranking.atCut];ring
  have e' : (stats TT a p q).dr+(stats TT p q (rightN s.ht q)).dl = (stats TT a p q).R := by
    simp only [stats,Outer.Ranking.atCut];ring
  obtain ⟨k₁,k₂⟩ := kn.prev
  obtain ⟨k₃,k₄⟩ := kn.next
  change rd x.k.l.lo ≤ _ at k₁
  change _ ≤ rd x.k.l.hi at k₂
  change rd x.k.r.lo ≤ _ at k₃
  change _ ≤ rd x.k.r.hi at k₄
  rw [f.l₁,rn_rd] at k₁
  rw [f.l₂,rn_rd] at k₂
  rw [f.r₁,rn_rd] at k₃
  rw [f.r₂,rn_rd] at k₄
  exact ⟨hl,by linarith only [e,k₁],by linarith only [e,k₂],by linarith only [e',k₃],by linarith only [e',k₄]⟩

theorem td_gen {y : Cut} (nb : Nb C y) {k : St} (h : Hs y g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂)
    (ht : td C k g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ = true) : ∃ g₁' g₂' o₁' o₂' d₁' d₂' e₁' e₂' L₁' L₂' R₁' R₂' : ℕ,
      Hs y g₁' g₂' o₁' o₂' d₁' d₂' e₁' e₂' L₁' L₂' R₁' R₂' ∧ (g₁ ≤ g₁' ∧ L₁ ≤ L₁' ∧ L₂' ≤ L₂ ∧ R₁ ≤ R₁' ∧ R₂' ≤ R₂) ∧
        k g₁' g₂' o₁' o₂' d₁' d₂' e₁' e₂' L₁' L₂' R₁' R₂' = true := by
  have k₁ := nb.law.left
  have k₂ := nb.law.right
  have hO : 0 ≤ y.e+32.768 := (rn_nn _).trans h.o₁
  have hD : 0 ≤ y.dl := (rn_nn _).trans h.d₁
  have hE : 0 ≤ y.dr := (rn_nn _).trans h.e₁
  -- gap
  have g₁' : rn (Nat.add g₁ (Nat.sub (Nat.add d₁ e₁) g₁)) ≤ y.g := mx_ok h.g₁ (by
    change rn (d₁+e₁) ≤ _;rw [rn_add];linarith only [h.d₁,h.e₁,k₁,k₂])
  have g₂' : y.g ≤ rn (Nat.sub g₂ (Nat.sub g₂ (Nat.add d₂ e₂))) := mn_ok h.g₂ (by
    change _ ≤ rn (d₂+e₂);rw [rn_add];linarith only [h.d₂,h.e₂,k₁,k₂])
  -- offset
  have hd₁ := rn_half_dn g₁
  have hu₂ := rn_half_up g₂
  have o₁' := mx_ok (mx_ok h.o₁ (show rn (d₁+68719476736-(g₂+1)/2) ≤ y.e+32.768 from rn_sub_le (by
      rw [rn_add,c36];linarith only [h.d₁,h.g₂,hu₂,k₁]) hO))
    (show rn (g₁/2+68719476736-e₂) ≤ y.e+32.768 from rn_sub_le (by rw [rn_add,c36];linarith only [h.e₂,h.g₁,hd₁,k₂]) hO)
  have o₂' := mn_ok (mn_ok h.o₂ (show y.e+32.768 ≤ rn (d₂+68719476736-g₁/2) from le_trans (by
      rw [rn_add,c36];linarith only [h.d₂,h.g₁,hd₁,k₁]) (rn_sub_ge _ _)))
    (show y.e+32.768 ≤ rn ((g₂+1)/2+68719476736-e₁) from le_trans (by rw [rn_add,c36];linarith only [h.e₁,h.g₂,hu₂,k₂]) (rn_sub_ge _ _))
  have m₁ := mx_le g₁ (Nat.add d₁ e₁)
  unfold td at ht
  revert g₁' g₂' o₁' o₂' m₁ ht
  change _ → _ → _ → rn (Nat.add (Nat.add o₁ (Nat.sub (Nat.sub (Nat.add d₁ 68719476736) (Nat.div (Nat.succ g₂) 2)) o₁))
    (Nat.sub (Nat.sub (Nat.add (Nat.div g₁ 2) 68719476736) e₂) (Nat.add o₁ (Nat.sub (Nat.sub (Nat.add d₁ 68719476736) (Nat.div (Nat.succ g₂) 2)) o₁)))) ≤ _ →
    _ ≤ rn (Nat.sub (Nat.sub o₂ (Nat.sub o₂ (Nat.sub (Nat.add d₂ 68719476736) (Nat.div g₁ 2)))) (Nat.sub (Nat.sub o₂ (Nat.sub o₂ (Nat.sub (Nat.add d₂ 68719476736) (Nat.div g₁ 2))))
      (Nat.sub (Nat.add (Nat.div (Nat.succ g₂) 2) 68719476736) e₁))) → _ → _
  clear hd₁ hu₂
  generalize Nat.add g₁ (Nat.sub (Nat.add d₁ e₁) g₁) = G₁
  generalize Nat.sub g₂ (Nat.sub g₂ (Nat.add d₂ e₂)) = G₂
  generalize Nat.add (Nat.add o₁ (Nat.sub (Nat.sub (Nat.add d₁ 68719476736) (Nat.div (Nat.succ g₂) 2)) o₁))
    (Nat.sub (Nat.sub (Nat.add (Nat.div g₁ 2) 68719476736) e₂) (Nat.add o₁ (Nat.sub (Nat.sub (Nat.add d₁ 68719476736) (Nat.div (Nat.succ g₂) 2)) o₁))) = O₁
  generalize Nat.sub (Nat.sub o₂ (Nat.sub o₂ (Nat.sub (Nat.add d₂ 68719476736) (Nat.div g₁ 2)))) (Nat.sub (Nat.sub o₂ (Nat.sub o₂ (Nat.sub (Nat.add d₂ 68719476736) (Nat.div g₁ 2))))
      (Nat.sub (Nat.add (Nat.div (Nat.succ g₂) 2) 68719476736) e₁)) = O₂
  intro ht hg₁ hg₂ ho₁ ho₂ m₁
  have hd₁ := rn_half_dn G₁
  have hu₂ := rn_half_up G₂
  have d₁' := mx_ok h.d₁ (show rn (G₁/2+O₁-68719476736) ≤ y.dl from rn_sub_le (by rw [rn_add,c36];linarith only [hg₁,ho₁,hd₁,k₁]) hD)
  have d₂' := mn_ok h.d₂ (show y.dl ≤ rn ((G₂+1)/2+O₂-68719476736) from le_trans (by rw [rn_add,c36];linarith only [hg₂,ho₂,hu₂,k₁]) (rn_sub_ge _ _))
  have e₁' := mx_ok h.e₁ (show rn (G₁/2+68719476736-O₂) ≤ y.dr from rn_sub_le (by rw [rn_add,c36];linarith only [hg₁,ho₂,hd₁,k₂]) hE)
  have e₂' := mn_ok h.e₂ (show y.dr ≤ rn ((G₂+1)/2+68719476736-O₁) from le_trans (by rw [rn_add,c36];linarith only [hg₂,ho₁,hu₂,k₂]) (rn_sub_ge _ _))
  have l₁' := mx_ok h.L₁ (show rn (_+C.l₁) ≤ y.L by rw [rn_add];exact (add_le_add d₁' le_rfl).trans nb.l₁)
  have l₂' := mn_ok h.L₂ (show y.L ≤ rn (_+C.l₂) by rw [rn_add];exact nb.l₂.trans (add_le_add d₂' le_rfl))
  have r₁' := mx_ok h.R₁ (show rn (_+C.r₁) ≤ y.R by rw [rn_add];exact (add_le_add e₁' le_rfl).trans nb.r₁)
  have r₂' := mn_ok h.R₂ (show y.R ≤ rn (_+C.r₂) by rw [rn_add];exact nb.r₂.trans (add_le_add e₂' le_rfl))
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨hg₁,hg₂,ho₁,ho₂,d₁',d₂',e₁',e₂',l₁',l₂',r₁',r₂'⟩,⟨m₁,mx_le _ _,mn_le _ _,mx_le _ _,mn_le _ _⟩,ht⟩
theorem td_ok {y : Cut} (nb : Nb C y) {k : St} {Q : Prop} (hk : Cont C y k Q) : Cont C y (td C k) Q := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h',⟨m₁,m₂,m₃,m₄,m₅⟩,ht'⟩ := td_gen nb h ht
  exact hk _ _ _ _ _ _ _ _ _ _ _ _ h' (iv.mono m₁ m₂ m₃ m₄ m₅) ht'

/-- The target. -/
def WN.has (W : WN) (y : Cut) : Prop := Hs y W.g₁ W.g₂ W.o₁ W.o₂ W.d₁ W.d₂ W.e₁ W.e₂ W.L₁ W.L₂ W.R₁ W.R₂
theorem rn_le {a b : ℕ} {y : ℝ} (h₁ : rn a ≤ y) (h₂ : y ≤ rn b) : a ≤ b := by
  have := h₁.trans h₂
  rw [←rn_rd,←rn_rd,rd_le_iff] at this
  exact_mod_cast this
theorem bif_true {b : Bool} {c d : Bool} (h : Bool.rec (motive := fun _ => Bool) c d b = true) : b = false ∧ c = true ∨ b = true ∧ d = true := by
  cases b
  · exact .inl ⟨rfl,h⟩
  exact .inr ⟨rfl,h⟩
theorem end_ok {y : Cut} : Cont C y (endN W) (W.has y) := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  rcases bif_true ht with ⟨_,h₁⟩|⟨h₁,_⟩
  · exfalso
    have h₂ := Nat.le_of_ble_eq_true h₁
    change 1 ≤ g₁-g₂+(o₁-o₂)+(d₁-d₂+(e₁-e₂))+(L₁-L₂+(R₁-R₂)) at h₂
    have := rn_le h.g₁ h.g₂
    have := rn_le h.o₁ h.o₂
    have := rn_le h.d₁ h.d₂
    have := rn_le h.e₁ h.e₂
    have := rn_le h.L₁ h.L₂
    have := rn_le h.R₁ h.R₂
    omega
  have h₂ := Nat.eq_of_beq_eq_true h₁
  simp only [Nat.add_eq,Nat.sub_eq,Nat.add_eq_zero_iff,Nat.sub_eq_zero_iff_le] at h₂
  obtain ⟨⟨⟨⟨⟨a₁,a₂⟩,a₃,a₄⟩,a₅,a₆⟩,a₇,a₈⟩,⟨b₁,b₂⟩,b₃,b₄⟩ := h₂
  show Hs y W.g₁ W.g₂ W.o₁ W.o₂ W.d₁ W.d₂ W.e₁ W.e₂ W.L₁ W.L₂ W.R₁ W.R₂
  exact ⟨(rn_mono a₁).trans h.g₁,h.g₂.trans (rn_mono a₂),(rn_mono a₃).trans h.o₁,h.o₂.trans (rn_mono a₄),
    (rn_mono a₅).trans h.d₁,h.d₂.trans (rn_mono a₆),(rn_mono a₇).trans h.e₁,h.e₂.trans (rn_mono a₈),
    (rn_mono b₁).trans h.L₁,h.L₂.trans (rn_mono b₂),(rn_mono b₃).trans h.R₁,h.R₂.trans (rn_mono b₄)⟩
theorem cut_ok {y : Cut} (nb : Nb C y) {k : St} {Q : Prop} (hk : Cont C y k Q) : Cont C y (cutL C k) Q := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  rcases bif_true ht with ⟨h₁,_⟩|⟨_,h₁⟩
  · rw [Nat.ble_eq_true_of_le (rn_le h.o₁ h.o₂)] at h₁
    exact Bool.noConfusion h₁
  exact td_ok nb hk _ _ _ _ _ _ _ _ _ _ _ _ h iv h₁
theorem two_iff {a b : Bool} (h : two a b = true) : a = true ∧ b = true := by
  rcases bif_true h with ⟨_,h₁⟩|⟨h₁,h₂⟩
  · exact Bool.noConfusion h₁
  exact ⟨h₁,h₂⟩
theorem nG_ok {y : Cut} (nb : Nb C y) {k k' : St} {Q : Prop} (hk : Cont C y k Q) (hk' : Cont C y k' Q) (s : ℕ) : Cont C y (nG C k k' s) Q := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  obtain ⟨h₁,h₂⟩ := two_iff ht
  rcases le_total y.g (rn s) with hs|hs
  · exact td_ok nb hk _ _ _ _ _ _ _ _ _ _ _ _ ⟨h.g₁,hs,h.o₁,h.o₂,h.d₁,h.d₂,h.e₁,h.e₂,h.L₁,h.L₂,h.R₁,h.R₂⟩ iv h₁
  exact td_ok nb hk' _ _ _ _ _ _ _ _ _ _ _ _ ⟨mx_ok h.g₁ hs,h.g₂,h.o₁,h.o₂,h.d₁,h.d₂,h.e₁,h.e₂,h.L₁,h.L₂,h.R₁,h.R₂⟩
    (iv.mono (mx_le _ _) le_rfl le_rfl le_rfl le_rfl) h₂
theorem nO_ok {y : Cut} (nb : Nb C y) {k k' : St} {Q : Prop} (hk : Cont C y k Q) (hk' : Cont C y k' Q) (s : ℕ) : Cont C y (nO C k k' s) Q := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  obtain ⟨h₁,h₂⟩ := two_iff ht
  rcases le_total (y.e+32.768) (rn s) with hs|hs
  · exact td_ok nb hk _ _ _ _ _ _ _ _ _ _ _ _ ⟨h.g₁,h.g₂,h.o₁,hs,h.d₁,h.d₂,h.e₁,h.e₂,h.L₁,h.L₂,h.R₁,h.R₂⟩ iv h₁
  exact td_ok nb hk' _ _ _ _ _ _ _ _ _ _ _ _ ⟨h.g₁,h.g₂,hs,h.o₂,h.d₁,h.d₂,h.e₁,h.e₂,h.L₁,h.L₂,h.R₁,h.R₂⟩ iv h₂

variable {H L : ℕ → RT} {s : Spot G TT a p q}
theorem nd_ok (S : Sit' C x c₁ c₂ κ H L s) {ih : ℕ → St} {Q : Prop} (hW : W.has (stats TT a p q) → Q)
    (hk : ∀ i, Cont C (stats TT a p q) (ih i) Q) (i v : ℕ) : Cont C (stats TT a p q) (nd C W ih i v) Q := by
  have nb : Nb C (stats TT a p q) := Nb.of S.f S.kn
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  unfold nd at ht
  generalize Nat.land v 7 = m at ht
  match m,ht with
  | 0,ht => exact hW (end_ok (C:=C) _ _ _ _ _ _ _ _ _ _ _ _ h iv ht)
  | 1,ht => exact nG_ok nb (hk _) (hk _) _ _ _ _ _ _ _ _ _ _ _ _ _ h iv ht
  | 2,ht => exact nO_ok nb (hk _) (hk _) _ _ _ _ _ _ _ _ _ _ _ _ _ h iv ht
  | 3,ht => exact cut_ok nb (hk _) _ _ _ _ _ _ _ _ _ _ _ _ {h with o₂ := lo_ok S.toSit iv h v} iv ht
  | 4,ht => exact cut_ok nb (hk _) _ _ _ _ _ _ _ _ _ _ _ _ {h with o₁ := hi_ok S.toSit iv h v} iv ht
  | 5,ht => exact cut_ok nb (hk _) _ _ _ _ _ _ _ _ _ _ _ _ {h with o₁ := ta_ok S iv h v} iv ht
  | n+6,ht => exact cut_ok nb (hk _) _ _ _ _ _ _ _ _ _ _ _ _ {h with o₂ := tb_ok S iv h v} iv ht
theorem runN_ok (S : Sit' C x c₁ c₂ κ H L s) : ∀ n i, Cont C (stats TT a p q) (runN C W n i) (W.has (stats TT a p q))
  | 0,_ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => Bool.noConfusion h
  | n+1,i => by
    intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
    change seqN (Nat.land (Nat.shiftRight C.P (Nat.mul 80 i)) 1208925819614629174706175) (fun v =>
      nd C W (runN C W n) (Nat.succ i) v g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) = true at ht
    rw [seqN_eq] at ht
    exact nd_ok S id (runN_ok S n) _ _ _ _ _ _ _ _ _ _ _ _ _ _ h iv ht
/-- The plan proves the target. -/
theorem root_ok (S : Sit' C x c₁ c₂ κ H L s) {n : ℕ} (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂)
    (ht : root C W n g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ = true) : W.has (stats TT a p q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h',_,ht'⟩ := td_gen (Nb.of S.f S.kn) h ht
  rcases bif_true ht' with ⟨_,h₁⟩|⟨h₁,h₂⟩
  · exact Bool.noConfusion h₁
  have h₃ := Nat.eq_of_beq_eq_true h₁
  refine runN_ok S n 0 _ _ _ _ _ _ _ _ _ _ _ _ h' ?_ h₂
  simp only [Nat.add_eq,Nat.sub_eq] at h₃
  constructor <;> omega
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
end
end

/- Source module: K17Ctx_T -/
@[expose] public section

/-! Reduced E.17: the test of one source interval with the fast scans, and the whole group. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
open Col (seqN seqZ seqN_eq seqZ_eq zm za zd zle zm_eq za_eq BT)
open Risk (RT)
set_option autoImplicit false
def outN' (a b : IS) : Bool := outIS a b
def ctxN (B : Box) (t : Tree) (Z : IB) (x : Env) : Bool :=
  cond (numTest B.t B.d x) (cond (sideTest B.t B.r B.o x)
  (cond (backN t (x.k.c.lo-Z.left.hi) (x.k.c.hi-Z.left.lo) x.F₁) (cond (frontN t (x.k.c.lo+Z.right.lo) (x.k.c.hi+Z.right.hi) x.F₂)
  (cond ((Z.left.clip (Z.dl.plus x.F₁.dr)).sub ⟨x.k.L₀,x.k.U₀⟩) (cond ((Z.right.clip (Z.dr.plus x.F₂.dl)).sub ⟨x.k.R₀,x.k.S₀⟩)
  (cond (backN t (x.k.c.lo-x.k.U₀) (x.k.c.hi-x.k.L₀) x.V₁) (cond (frontN t x.at₂.lo x.at₂.hi x.V₂)
  (cond (cond (decide (44040192000 < x.k.c.hi)) true (frontN t x.at₃.lo x.at₃.hi x.V₃)) (cond (x.V₁.dr.sub x.k.l) (cond (x.V₂.dl.sub x.k.r)
  (cond (decide (x.V₁.left.hi ≤ x.k.K ∧ x.k.gl ≤ x.V₁.gap.lo ∧ (x.k.gr ≤ 0 ∧ 0 ≤ x.V₂.gap.lo ∨ x.k.c.hi ≤ 44040192000 ∧ x.k.gr ≤ x.V₂.gap.lo) ∧
    0 < B.t.qhi (kup x.k.c.hi) ∧ 0 ≤ B.d.flo (kup x.k.c.hi) ∧ 0 < B.t.qlo (kdn x.k.c.lo) ∧
    x.k.tau.lo ≤ tauDn B.t B.d x.k.c.hi ∧ tauUp B.t B.d x.k.c.lo ≤ x.k.tau.hi)) (pieceTest B.t x)
  false) false) false) false) false) false) false) false) false) false) false) false
theorem ctxN_ok {B : Box} {t : Tree} {Z : IB} {x : Env} (h : ctxN B t Z x = true) : ctxTest B (bookOf t) Z x = true := by
  unfold ctxN at h
  simp only [cond_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,g₁,g₂,g₃,g₄⟩ := h
  have h₉' : (decide (44040192000 < x.k.c.hi) || frontTest (bookOf t) x.at₃.lo x.at₃.hi x.V₃) = true := by
    cases hd : decide (44040192000 < x.k.c.hi) with
    | true => rfl
    | false => rw [hd] at h₉;exact frontN_ok h₉
  unfold ctxTest hullTest nearTest
  (try dsimp only)
  rw [h₁,h₂,backN_ok h₃,frontN_ok h₄,h₅,h₆,backN_ok h₇,frontN_ok h₈,h₉',g₁,g₂,g₃,g₄]
  rfl
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
end
end

/- Source module: N17G_T -/
@[expose] public section

/-! Fast E.17: the whole test of a group. The signs of the numbers of an interval, the rows of the two books, the plan. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim zle)
open Risk (RT)
open Red (nt nt_eq zs zs_eq mx mx_eq cond_iff zle_iff blt_iff ble_iff ctxN ctxN_ok msk grd rep geT geT_ok msk_eq V V_rep per per_six per_add per_le p6 bz okB inR_ok
  pkL pkH chunkT chunkT_ok getF getF_eq fd_field slot_lt field_eq inRI)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! `_root_.cond` is written out: with the whole of Mathlib loaded the opened namespaces contain other constants called `cond`. -/

/-! ### Signs -/
theorem le_nt (z : ℤ) : z ≤ ((nt z:ℕ):ℤ) := by
  rcases le_total 0 z with h|h
  · exact (nt_eq h).ge
  exact h.trans (Int.natCast_nonneg _)
theorem j1N_eq (z : ℤ) : ((j1N z:ℕ):ℤ) = if 32505856000 ≤ z then 9646899200 else 8808038400 := by
  unfold j1N
  cases h : zle 32505856000 z
  · rw [if_neg (fun hh => by rw [zle_iff.mpr hh] at h;exact Bool.noConfusion h)];rfl
  rw [if_pos (zle_iff.mp h)];rfl
theorem j2N_eq (z : ℤ) : ((j2N z:ℕ):ℤ) = if 13526630400 ≤ z then 1279262720 else 2097152000 := by
  unfold j2N
  cases h : zle 13526630400 z
  · rw [if_neg (fun hh => by rw [zle_iff.mpr hh] at h;exact Bool.noConfusion h)];rfl
  rw [if_pos (zle_iff.mp h)];rfl
def signN (C : FN) (x : Env) : Bool :=
  _root_.cond (zle 0 (x.k.c.lo)) ( _root_.cond (zle 0 (x.k.c.hi)) ( _root_.cond (zle 0 (x.k.l.lo)) ( _root_.cond (zle 0 (x.k.l.hi)) (
  _root_.cond (zle 0 (x.k.r.lo)) ( _root_.cond (zle 0 (x.k.r.hi)) ( _root_.cond (zle 0 (x.k.va.lo)) ( _root_.cond (zle 0 (x.k.va.hi)) (
  _root_.cond (zle 0 (x.k.vb.lo)) ( _root_.cond (zle 0 (x.k.vb.hi)) ( _root_.cond (zle 0 (x.k.piece.lo)) ( _root_.cond (zle 0 (x.k.piece.hi)) (
  _root_.cond (zle x.k.tau.hi 68719476736) ( _root_.cond (zle 0 (x.k.Bm)) ( _root_.cond (zle 0 (x.k.E)) ( _root_.cond (zle 0 (x.k.q₁)) (
  _root_.cond (zle 0 (x.k.q₂)) ( _root_.cond (zle 0 (x.k.q₃)) ( _root_.cond (zle 0 (x.east.lo)) ( _root_.cond (zle 0 (x.east.hi)) (
  _root_.cond (zle 0 (x.west.lo)) ( _root_.cond (zle 0 (x.west.hi)) ( _root_.cond (zle 0 (x.VL)) ( _root_.cond (zle 0 (x.VR)) (
  _root_.cond (zle 0 (x.k.U₀)) ( _root_.cond (zle 0 (x.k.S₀)) ( _root_.cond (zle 0 (x.k.K)) ( _root_.cond (zle 1 x.k.L₀) (
  _root_.cond (zle 1 x.k.R₀) ( _root_.cond (zle x.k.c.hi 72351744000) ( _root_.cond (zle x.k.va.lo x.k.va.hi) ( _root_.cond (zle x.k.vb.lo x.k.vb.hi) (
  _root_.cond (zle x.k.va.hi (Int.ofNat (Risk.vz x.cls))) ( _root_.cond (zle x.k.vb.hi (Int.ofNat (Risk.vz x.cls))) ( _root_.cond (zle x.k.U₀ 68719476736) ( _root_.cond (zle x.k.S₀ 68719476736) (
  _root_.cond (zle x.k.Bm 14680064000000000) ( _root_.cond (Nat.blt 0 C.Qb) ( _root_.cond (Nat.blt 0 C.Qd) ( _root_.cond (Nat.ble (Nat.mul (qhB (Nat.shiftRight (Nat.sub C.cx C.m₂) 20)) 2097152000) (Nat.mul (Nat.add C.Bm 2097152000) C.Qd)) (
  true) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false
theorem signN_ok {T : BT} {H L : ℕ → RT} {P : ℕ} {x : Env} {C : FN} (hC : C = mkN T H L P x) (h : signN C x = true) :
    FB C x (nt x.k.c.lo) (nt x.k.c.hi) ∧ 0 ≤ x.k.piece.lo ∧ 0 ≤ x.k.K := by
  unfold signN at h
  simp only [cond_iff,zle_iff,blt_iff,ble_iff] at h
  obtain ⟨h_c1,h_c2,h_l1,h_l2,h_r1,h_r2,h_a1,h_a2,h_b1,h_b2,h_p1,h_p2,h_t1,h_bm,h_e,h_q1,h_q2,h_q3,h_el,h_eh,h_wl,h_wh,h_vl,h_vr,h_u0,h_s0,h_kk,h_L0,h_R0,h_c3,h_aa,h_bb,h_av,h_bv,h_u1,h_s1,h_bs,h_pb,h_pd,h_pr,_⟩ := h
  have m₁ : ∀ a : ℤ, 0 ≤ max 8808038400 (a-1048576000)-1048576000 := fun a => by
    have := le_max_left 8808038400 (a-1048576000);omega
  have hv : ((Int.ofNat (Risk.vz x.cls):ℤ)) = (Risk.vz x.cls:ℕ) := rfl
  rw [hv] at h_av h_bv
  refine ⟨?_,h_p1,h_kk⟩
  subst hC
  exact
    { c₁e := (nt_eq h_c1).symm
      c₂e := (nt_eq h_c2).symm
      c₂s := by have := nt_eq h_c2;omega
      ca := rfl
      cr := rfl
      cx := rfl
      cy := rfl
      l₁ := (nt_eq h_l1).symm
      l₂ := (nt_eq h_l2).symm
      r₁ := (nt_eq h_r1).symm
      r₂ := (nt_eq h_r2).symm
      a₁ := (nt_eq h_a1).symm
      a₂ := (nt_eq h_a2).symm
      b₁ := (nt_eq h_b1).symm
      b₂ := (nt_eq h_b2).symm
      a₃ := by have a := nt_eq h_a1;have b := nt_eq h_a2;show nt _ ≤ nt _;omega
      b₃ := by have a := nt_eq h_b1;have b := nt_eq h_b2;show nt _ ≤ nt _;omega
      a₄ := by have b := nt_eq h_a2;show nt _ ≤ _;omega
      b₄ := by have b := nt_eq h_b2;show nt _ ≤ _;omega
      Qa := congrArg qhP (shr _ 20)
      Qb := congrArg qlP (shr _ 20)
      Qc := congrArg qhP (shr _ 20)
      Qd := congrArg qlP (shr _ 20)
      pb := h_pb
      pd := h_pd
      P₁ := (nt_eq h_p1).symm
      P₂ := (nt_eq h_p2).symm
      t₁ := by show ((nt (zs _ _):ℕ):ℤ) = _;rw [zs_eq,nt_eq (by omega)]
      t₂ := by show _ ≤ ((nt (zs _ _):ℕ):ℤ);rw [zs_eq];exact le_nt _
      Bm := (nt_eq h_bm).symm
      sl := by
        show ((nt (zs (mx _ (zs _ _)) _):ℕ):ℤ) = _
        rw [zs_eq,mx_eq,zs_eq,nt_eq (m₁ _)]
      sr := by
        show ((nt (zs (mx _ (zs _ _)) _):ℕ):ℤ) = _
        rw [zs_eq,mx_eq,zs_eq,nt_eq (m₁ _)]
      E := (nt_eq h_e).symm
      q₁ := (nt_eq h_q1).symm
      q₂ := (nt_eq h_q2).symm
      q₃ := (nt_eq h_q3).symm
      j₁ := j1N_eq _
      j₂ := j2N_eq _
      el := (nt_eq h_el).symm
      eh := by show _ = ((nt _+247464:ℕ):ℤ);rw [Nat.cast_add,nt_eq h_eh];rfl
      wl := (nt_eq h_wl).symm
      wh := by show _ = ((nt _+247464:ℕ):ℤ);rw [Nat.cast_add,nt_eq h_wh];rfl
      vL := by show _ = ((84*nt _:ℕ):ℤ);rw [Nat.cast_mul,nt_eq h_vl];rfl
      vR := by show _ = ((84*nt _:ℕ):ℤ);rw [Nat.cast_mul,nt_eq h_vr];rfl
      i₁ := rfl
      w₁ := wO_eq _
      J₁ := jO_eq _
      i₂ := rfl
      w₂ := wO_eq _
      J₂ := jO_eq _
      m₁ := (nt_eq (by omega)).symm
      m₂ := (nt_eq h_u0).symm
      m₃ := (nt_eq (by omega)).symm
      m₄ := (nt_eq h_s0).symm
      n₁ := by have := nt_eq (z:=x.k.L₀) (by omega);show 0 < nt _;omega
      n₃ := by have := nt_eq (z:=x.k.R₀) (by omega);show 0 < nt _;omega
      n₂ := by have := nt_eq h_u0;show nt _ ≤ _;omega
      n₄ := by have := nt_eq h_s0;show nt _ ≤ _;omega
      Bs := by have := nt_eq h_bm;show nt _ ≤ _;omega
      pr := by have h := h_pr;rw [shr] at h;exact h }

/-! ### The two boxes -/
def bO (z : ℤ) : ℕ := nt (Col.za z 68719476736)
def ps (a : IS) : Bool := _root_.cond (zle 0 a.lo) (zle 0 a.hi) false
def psB (Z : IB) : Bool := _root_.cond (ps Z.gap) (_root_.cond (zle (-68719476736) Z.off.lo) (_root_.cond (zle (-68719476736) Z.off.hi) (_root_.cond (ps Z.dl) (_root_.cond (ps Z.dr) (_root_.cond (ps Z.left) (ps Z.right)
  false) false) false) false) false) false
def wnO (Z : IB) : WN := ⟨nt Z.gap.lo,nt Z.gap.hi,bO Z.off.lo,bO Z.off.hi,nt Z.dl.lo,nt Z.dl.hi,nt Z.dr.lo,nt Z.dr.hi,nt Z.left.lo,nt Z.left.hi,nt Z.right.lo,nt Z.right.hi⟩
theorem ps_iff {A : IS} {y : ℝ} (h : ps A = true) : A.re.has y ↔ rn (nt A.lo) ≤ y ∧ y ≤ rn (nt A.hi) := by
  unfold ps at h
  rw [cond_iff,zle_iff,zle_iff] at h
  rw [←rn_rd,←rn_rd,nt_eq h.1,nt_eq h.2]
  exact Iff.rfl
theorem bO_eq {z : ℤ} (h : -68719476736 ≤ z) : rn (bO z) = rd z+32.768 := by
  unfold bO
  rw [←rn_rd,Col.za_eq,nt_eq (by omega),rd_add]
  norm_num [rd]
theorem box_iff {Z : IB} (h : psB Z = true) {y : Cut} : (wnO Z).has y ↔ Z.re.holds y := by
  unfold psB at h
  simp only [cond_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  rw [zle_iff] at h₂ h₃
  have e₁ : Z.re.gap.has y.g ↔ _ := ps_iff h₁
  have e₂ : Z.re.off.has y.e ↔ rn (bO Z.off.lo) ≤ y.e+32.768 ∧ y.e+32.768 ≤ rn (bO Z.off.hi) := by
    rw [bO_eq h₂,bO_eq h₃,add_le_add_iff_right,add_le_add_iff_right];exact Iff.rfl
  have e₃ : Z.re.dl.has y.dl ↔ _ := ps_iff h₄
  have e₄ : Z.re.dr.has y.dr ↔ _ := ps_iff h₅
  have e₅ : Z.re.left.has y.L ↔ _ := ps_iff h₆
  have e₆ : Z.re.right.has y.R ↔ _ := ps_iff h₇
  constructor
  · intro h
    exact ⟨e₁.mpr ⟨h.g₁,h.g₂⟩,e₂.mpr ⟨h.o₁,h.o₂⟩,e₃.mpr ⟨h.d₁,h.d₂⟩,e₄.mpr ⟨h.e₁,h.e₂⟩,e₅.mpr ⟨h.L₁,h.L₂⟩,e₆.mpr ⟨h.R₁,h.R₂⟩⟩
  intro ⟨k₁,k₂,k₃,k₄,k₅,k₆⟩
  have k₁ := e₁.mp k₁
  have k₂ := e₂.mp k₂
  have k₃ := e₃.mp k₃
  have k₄ := e₄.mp k₄
  have k₅ := e₅.mp k₅
  have k₆ := e₆.mp k₆
  exact ⟨k₁.1,k₁.2,k₂.1,k₂.2,k₃.1,k₃.2,k₄.1,k₄.2,k₅.1,k₅.2,k₆.1,k₆.2⟩

/-! ### Rows: every row of `t` lies in `Z`, and its part in `W` lies in the row of `t'` -/
/-- `l i ≤ a i` for the digits of `a = min (g,w)` and `l = k`, upper ends by complement. -/
def clipT (c c' r n wl wh : ℕ) : Bool := seqN (Nat.mul 6 n) fun K => seqN (msk K) fun M => seqN (grd K) fun g => seqN (rep 432 n) fun R =>
  seqN (Nat.shiftRight c (Nat.mul 432 r)) fun X => seqN (Nat.shiftRight c' (Nat.mul 432 r)) fun Y =>
    _root_.cond (geT (Nat.land X M) (Nat.mul wl R) (Nat.land Y M) g)
      (geT (Nat.sub M (Nat.land (Nat.shiftRight X 36) M)) (Nat.sub M (Nat.mul wh R)) (Nat.sub M (Nat.land (Nat.shiftRight Y 36) M)) g) false
theorem V_sub {a b : ℕ → ℕ} : ∀ {K : ℕ}, (∀ i, b i ≤ a i) → V a K-V b K = V (fun i => a i-b i) K
  | 0,_ => rfl
  | K+1,h => by
    have ih := V_sub (K:=K) fun i => h (i+1)
    have m := Red.V_le (K:=K) fun i => h (i+1)
    have h₀ := h 0
    change a 0+4722366482869645213696*V (fun i => a (i+1)) K-(b 0+4722366482869645213696*V (fun i => b (i+1)) K) =
      a 0-b 0+4722366482869645213696*V (fun i => a (i+1)-b (i+1)) K
    omega
theorem msk_V (K : ℕ) : msk K = V (Red.cst 68719476735) K := (Red.V_cst _ _).symm
theorem lo_f {a b c : ℕ} {z : ℤ} (h : b ≤ a ∨ b ≤ c) (hc : (c:ℤ) = z+34359738368) : (b:ℤ)-34359738368 ≤ max ((a:ℤ)-34359738368) z := by omega
theorem hi_f {a b c : ℕ} {z : ℤ} (h : a ≤ b ∨ c ≤ b) (hc : (c:ℤ) = z+34359738368) : min ((a:ℤ)-34359738368) z ≤ (b:ℤ)-34359738368 := by omega
theorem clipT_ok {c c' r n : ℕ} {W : IB} (hW : okB W = true) (h : clipT c c' r n (pkL W) (pkH W) = true) {i : ℕ} (hi : i < n) :
    ((rowOf (slot 432 c (r+i))).clip W).sub (rowOf (slot 432 c' (r+i))) = true := by
  unfold okB inRI at hW
  simp only [cond_iff] at hW
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩,⟨a₅,a₆⟩,⟨a₇,a₈⟩,⟨b₁,b₂⟩,b₃,b₄⟩ := hW
  replace a₁ := inR_ok a₁
  replace a₂ := inR_ok a₂
  replace a₃ := inR_ok a₃
  replace a₄ := inR_ok a₄
  replace a₅ := inR_ok a₅
  replace a₆ := inR_ok a₆
  replace a₇ := inR_ok a₇
  replace a₈ := inR_ok a₈
  replace b₁ := inR_ok b₁
  replace b₂ := inR_ok b₂
  replace b₃ := inR_ok b₃
  replace b₄ := inR_ok b₄
  unfold clipT at h
  simp only [seqN_eq,cond_iff] at h
  obtain ⟨h₁,h₂⟩ := h
  have K₀ : ∀ j < 6, 6*i+j < 6*n := by intro j hj;omega
  unfold pkL at h₁
  unfold pkH at h₂
  rw [msk_eq,msk_eq,←per_six,←V_rep (per_add _ _ _ _ _ _)] at h₁
  rw [msk_eq,msk_eq,←per_six,←V_rep (per_add _ _ _ _ _ _),msk_V] at h₂
  have q : ∀ X i, Red.fd X i ≤ Red.cst 68719476735 i := fun X i => Nat.le_of_lt_succ (Red.fd_lt X i)
  have q' := per_le (m:=68719476735) (a:=bz W.gap.hi) (b:=bz W.off.hi) (c:=bz W.dl.hi) (d:=bz W.dr.hi) (e:=bz W.left.hi) (f:=bz W.right.hi)
    ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  simp only [Nat.sub_eq,show 6*n = Nat.mul 6 n from rfl] at h₂
  rw [V_sub (q _),V_sub (q _),V_sub (a:=Red.cst 68719476735) q'] at h₂
  have g₁ := geT_ok (Red.fd_lt _) (fun i => Nat.lt_succ_of_le (per_le (m:=68719476735) ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩ i))
    (fun i => (Red.fd_lt _ i).le) h₁
  have g₂ := geT_ok (fun i => Nat.lt_succ_of_le (Nat.sub_le _ _)) (fun i => Nat.lt_succ_of_le (Nat.sub_le _ _)) (fun i => (Nat.sub_le _ _).trans (by unfold Red.cst;norm_num)) h₂
  have p (a b c d e f j : ℕ) (hj : j < 6) : per a b c d e f (6*i+j) = per a b c d e f j := by
    unfold per;rw [Nat.mul_add_mod]
  have l (j : ℕ) (hj : j < 6) := g₁ _ (K₀ j hj)
  have u (j : ℕ) (hj : j < 6) := g₂ _ (K₀ j hj)
  have l' (j : ℕ) (hj : j < 6) := (p _ _ _ _ _ _ j hj) ▸ (fd_field c r i j hj).1 ▸ (fd_field c' r i j hj).1 ▸ l j hj
  have u' (j : ℕ) (hj : j < 6) : slot 36 (slot 432 c (r+i)) (2*j+1) ≤ slot 36 (slot 432 c' (r+i)) (2*j+1) ∨
      per (bz W.gap.hi) (bz W.off.hi) (bz W.dl.hi) (bz W.dr.hi) (bz W.left.hi) (bz W.right.hi) j ≤ slot 36 (slot 432 c' (r+i)) (2*j+1) := by
    have k := u j hj
    have k₁ := q (Nat.shiftRight (Nat.shiftRight c (Nat.mul 432 r)) 36) (6*i+j)
    have k₂ := q (Nat.shiftRight (Nat.shiftRight c' (Nat.mul 432 r)) 36) (6*i+j)
    have k₃ := q' (6*i+j)
    rw [(fd_field c r i j hj).2,(fd_field c' r i j hj).2,p _ _ _ _ _ _ j hj] at k
    rw [(fd_field c r i j hj).2] at k₁
    rw [(fd_field c' r i j hj).2] at k₂
    rw [p _ _ _ _ _ _ j hj] at k₃
    simp only [Red.cst] at k k₁ k₂ k₃
    omega
  have l₀ : slot 36 (slot 432 c' (r+i)) 0 ≤ slot 36 (slot 432 c (r+i)) 0 ∨ slot 36 (slot 432 c' (r+i)) 0 ≤ bz W.gap.lo := l' 0 (by norm_num)
  have l₁ : slot 36 (slot 432 c' (r+i)) 2 ≤ slot 36 (slot 432 c (r+i)) 2 ∨ slot 36 (slot 432 c' (r+i)) 2 ≤ bz W.off.lo := l' 1 (by norm_num)
  have l₂ : slot 36 (slot 432 c' (r+i)) 4 ≤ slot 36 (slot 432 c (r+i)) 4 ∨ slot 36 (slot 432 c' (r+i)) 4 ≤ bz W.dl.lo := l' 2 (by norm_num)
  have l₃ : slot 36 (slot 432 c' (r+i)) 6 ≤ slot 36 (slot 432 c (r+i)) 6 ∨ slot 36 (slot 432 c' (r+i)) 6 ≤ bz W.dr.lo := l' 3 (by norm_num)
  have l₄ : slot 36 (slot 432 c' (r+i)) 8 ≤ slot 36 (slot 432 c (r+i)) 8 ∨ slot 36 (slot 432 c' (r+i)) 8 ≤ bz W.left.lo := l' 4 (by norm_num)
  have l₅ : slot 36 (slot 432 c' (r+i)) 10 ≤ slot 36 (slot 432 c (r+i)) 10 ∨ slot 36 (slot 432 c' (r+i)) 10 ≤ bz W.right.lo := l' 5 (by norm_num)
  have u₀ : slot 36 (slot 432 c (r+i)) 1 ≤ slot 36 (slot 432 c' (r+i)) 1 ∨ bz W.gap.hi ≤ slot 36 (slot 432 c' (r+i)) 1 := u' 0 (by norm_num)
  have u₁ : slot 36 (slot 432 c (r+i)) 3 ≤ slot 36 (slot 432 c' (r+i)) 3 ∨ bz W.off.hi ≤ slot 36 (slot 432 c' (r+i)) 3 := u' 1 (by norm_num)
  have u₂ : slot 36 (slot 432 c (r+i)) 5 ≤ slot 36 (slot 432 c' (r+i)) 5 ∨ bz W.dl.hi ≤ slot 36 (slot 432 c' (r+i)) 5 := u' 2 (by norm_num)
  have u₃ : slot 36 (slot 432 c (r+i)) 7 ≤ slot 36 (slot 432 c' (r+i)) 7 ∨ bz W.dr.hi ≤ slot 36 (slot 432 c' (r+i)) 7 := u' 3 (by norm_num)
  have u₄ : slot 36 (slot 432 c (r+i)) 9 ≤ slot 36 (slot 432 c' (r+i)) 9 ∨ bz W.left.hi ≤ slot 36 (slot 432 c' (r+i)) 9 := u' 4 (by norm_num)
  have u₅ : slot 36 (slot 432 c (r+i)) 11 ≤ slot 36 (slot 432 c' (r+i)) 11 ∨ bz W.right.hi ≤ slot 36 (slot 432 c' (r+i)) 11 := u' 5 (by norm_num)
  clear l u l' u' g₁ g₂ h₁ h₂ q q' p K₀
  generalize slot 432 c (r+i) = v at *
  generalize slot 432 c' (r+i) = v' at *
  unfold IB.sub IB.clip IS.sub IS.clip rowOf
  simp only [Bool.and_eq_true,decide_eq_true_eq,field_eq]
  exact ⟨⟨lo_f l₀ a₁.1,hi_f u₀ a₂.1⟩,⟨lo_f l₁ a₃.1,hi_f u₁ a₄.1⟩,⟨lo_f l₂ a₅.1,hi_f u₂ a₆.1⟩,⟨lo_f l₃ a₇.1,hi_f u₃ a₈.1⟩,⟨lo_f l₄ b₁.1,hi_f u₄ b₂.1⟩,lo_f l₅ b₃.1,hi_f u₅ b₄.1⟩

theorem piece_len (i n : ℕ) : (_root_.cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60))) ≤ 60-i%60 ∧
    (_root_.cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60))) ≤ n := by
  change (_root_.cond (Nat.ble n (60-i%60)) n (60-i%60)) ≤ 60-i%60 ∧ (_root_.cond (Nat.ble n (60-i%60)) n (60-i%60)) ≤ n
  cases hh : Nat.ble n (60-i%60)
  · have : ¬ n ≤ 60-i%60 := fun h' => by rw [Nat.ble_eq_true_of_le h'] at hh;exact Bool.noConfusion hh
    exact ⟨le_rfl,by change 60-i%60 ≤ n;omega⟩
  exact ⟨Nat.le_of_ble_eq_true hh,le_rfl⟩
/-- A test of pairs of rows, chunk by chunk. -/
def walk (t t' : Tree) (f : ℕ → ℕ → ℕ → ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ n => Nat.beq n 0) (fun _ ih i n => _root_.cond (Nat.beq n 0) true
    (seqN (Nat.div i 60) fun q => seqN (Nat.mod i 60) fun r => seqN (Nat.sub 60 r) fun s => seqN (_root_.cond (Nat.ble n s) n s) fun k =>
      _root_.cond (f (getF t q) (getF t' q) r k) (seqN (Nat.add i k) fun i => seqN (Nat.sub n k) fun n => ih i n) false)) fuel
theorem walk_ok {t t' : Tree} {f : ℕ → ℕ → ℕ → ℕ → Bool} {Q : IB → IB → Prop}
    (hf : ∀ c c' r k, f c c' r k = true → ∀ i < k, Q (rowOf (slot 432 c (r+i))) (rowOf (slot 432 c' (r+i)))) :
    ∀ {m i n : ℕ}, walk t t' f m i n = true → ∀ j, i ≤ j → j < i+n → Q (bookOf t j) (bookOf t' j)
  | 0,i,n,h,j,h₁,h₂ => by
    have : n = 0 := Nat.eq_of_beq_eq_true h
    omega
  | m+1,i,n,h,j,h₁,h₂ => by
    change _root_.cond (Nat.beq n 0) true (seqN (Nat.div i 60) fun q => seqN (Nat.mod i 60) fun r => seqN (Nat.sub 60 r) fun s =>
      seqN (_root_.cond (Nat.ble n s) n s) fun k => _root_.cond (f (getF t q) (getF t' q) r k)
        (seqN (Nat.add i k) fun i => seqN (Nat.sub n k) fun n => walk t t' f m i n) false) = true at h
    cases hn : Nat.beq n 0 with
    | true =>
      have : n = 0 := Nat.eq_of_beq_eq_true hn
      omega
    | false =>
      rw [hn] at h
      simp only [seqN_eq,Bool.cond_false,cond_iff,getF_eq] at h
      obtain ⟨h₃,h₄⟩ := h
      have hk := piece_len i n
      generalize _root_.cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60)) = k at *
      rcases lt_or_ge j (i+k) with hj|hj
      · have e₁ : j/60 = i/60 := by omega
        have e₂ : j%60 = i%60+(j-i) := by omega
        unfold bookOf
        rw [e₁,e₂]
        exact hf _ _ _ _ h₃ (j-i) (by omega)
      exact walk_ok hf h₄ j hj (by change j < i+k+(n-k);omega)
/-- The rows `j,…,j+w-1` of a group. -/
def rowsN (t t' : Tree) (Z W : IB) (j w : ℕ) : Bool := _root_.cond (okB Z) (_root_.cond (okB W) (seqN (pkL Z) fun zl => seqN (pkH Z) fun zh => seqN (pkL W) fun wl => seqN (pkH W) fun wh =>
  walk t t' (fun c c' r k => _root_.cond (chunkT c r k zl zh) (clipT c c' r k wl wh) false) 60 j w) false) false
theorem done_sub {Z W : IB} (h : Z.sub W = true) : Z.done W = true := by unfold IB.done;rw [h,Bool.or_true]
theorem rowsN_ok {t t' : Tree} {Z W : IB} {j w : ℕ} (h : rowsN t t' Z W j w = true) : ∀ i, j ≤ i → i < j+w →
    (bookOf t i).done Z = true ∧ ((bookOf t i).clip W).done (bookOf t' i) = true := by
  unfold rowsN at h
  simp only [cond_iff,seqN_eq] at h
  obtain ⟨h₁,h₂,h⟩ := h
  refine walk_ok (Q:=fun a b => a.done Z = true ∧ (a.clip W).done b = true) ?_ h
  intro c c' r k h i hi
  rw [cond_iff] at h
  exact ⟨done_sub (chunkT_ok h₁ h.1 hi),done_sub (clipT_ok h₂ h.2 hi)⟩
/-- Rows that do not change. -/
def sameT (c c' r k : ℕ) : Bool := _root_.cond (Nat.beq c c') true (Nat.beq (Nat.mod (Nat.shiftRight c (Nat.mul 432 r)) (Nat.pow 2 (Nat.mul 432 k)))
  (Nat.mod (Nat.shiftRight c' (Nat.mul 432 r)) (Nat.pow 2 (Nat.mul 432 k))))
theorem slot_cut (c r k i : ℕ) (hi : i < k) : slot 432 c (r+i) = c/2^(432*r)%2^(432*k)/2^(432*i)%2^432 := by
  unfold slot
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hj : j < 432
  · have : j+432*i < 432*k := by
      have := Nat.mul_le_mul_left 432 (Nat.succ_le_of_lt hi)
      omega
    simp only [hj,this,decide_true,Bool.true_and]
    congr 1
    ring
  simp [hj]
theorem sameT_ok {c c' r k : ℕ} (h : sameT c c' r k = true) (i : ℕ) (hi : i < k) : slot 432 c (r+i) = slot 432 c' (r+i) := by
  unfold sameT at h
  cases h₁ : Nat.beq c c' with
  | true => rw [Nat.eq_of_beq_eq_true h₁]
  | false =>
    rw [h₁] at h
    have h₂ := Nat.eq_of_beq_eq_true h
    rw [shr,shr] at h₂
    have h₃ : c/2^(432*r)%2^(432*k) = c'/2^(432*r)%2^(432*k) := h₂
    rw [slot_cut c r k i hi,slot_cut c' r k i hi,h₃]
theorem sub_refl (Z : IB) : Z.sub Z = true := by
  unfold IB.sub IS.sub
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega
/-- The rows outside the groups `l` (first row and length, in increasing order) from row `i` on. -/
def restN (t t' : Tree) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun i => walk t t' sameT 60 i (Nat.sub 2760 i))
    (fun g _ ih i => _root_.cond (Nat.ble i g.1) (_root_.cond (walk t t' sameT 60 i (Nat.sub g.1 i)) (seqN (Nat.add g.1 g.2) fun i => ih i) false) false) l
def AllG (Q : ℕ → ℕ → Prop) : List (ℕ × ℕ) → Prop
  | [] => True
  | g::l => Q g.1 g.2 ∧ AllG Q l
/-- What a tested group says. -/
def Rows (t t' : Tree) (j w : ℕ) : Prop := ∀ i, j ≤ i → i < j+w → RowOk (bookOf t) (bookOf t') i
theorem rest_same {t t' : Tree} {i n : ℕ} (h : walk t t' sameT 60 i n = true) (k : ℕ) (h₁ : i ≤ k) (h₂ : k < i+n) : RowOk (bookOf t) (bookOf t') k :=
  row_same (done_sub ((walk_ok (Q:=fun a b => a.sub b = true) (fun c c' r k h i hi => by rw [sameT_ok h i hi];exact sub_refl _) h) k h₁ h₂))
theorem rest_ok {t t' : Tree} : ∀ {l : List (ℕ × ℕ)} {i : ℕ}, restN t t' l i = true → AllG (Rows t t') l → ∀ k, i ≤ k → k < 2760 → RowOk (bookOf t) (bookOf t') k
  | [],i,h,_,k,h₁,h₂ => rest_same h k h₁ (by change k < i+(2760-i);omega)
  | g::l,i,h,ha,k,h₁,h₂ => by
    change _root_.cond (Nat.ble i g.1) (_root_.cond (walk t t' sameT 60 i (Nat.sub g.1 i)) (seqN (Nat.add g.1 g.2) fun i => restN t t' l i) false) false = true at h
    simp only [cond_iff,ble_iff,seqN_eq] at h
    obtain ⟨e₁,e₂,e₃⟩ := h
    rcases lt_or_ge k g.1 with h₃|h₃
    · exact rest_same e₂ k h₁ (by change k < i+(g.1-i);omega)
    rcases lt_or_ge k (g.1+g.2) with h₄|h₄
    · exact ha.1 k h₃ h₄
    exact rest_ok e₃ ha.2 k h₄ h₂
/-- One stage of the run. -/
theorem stage_new {t t' : Tree} {l : List (ℕ × ℕ)} (hl : AllG (Rows t t') l) (h : restN t t' l 0 = true) (hG : Actual (hit (real (bookOf t)))) :
    Actual (hit (real (bookOf t'))) := stage_ok (fun i hi => rest_ok h hl i (Nat.zero_le _) hi) hG

/-! ### The group -/
/-- One source interval with its plan `P` of depth `n`. -/
structure Pc where
  x : Env
  P : ℕ
  n : ℕ
def rootW (C : FN) (W : WN) (n : ℕ) (Z : WN) : Bool := root C W n Z.g₁ Z.g₂ Z.o₁ Z.o₂ Z.d₁ Z.d₂ Z.e₁ Z.e₂ Z.L₁ Z.L₂ Z.R₁ Z.R₂
def pcN (B : Box) (T : BT) (H L : ℕ → RT) (t : Tree) (Z W : IB) (g : Pc) : Bool :=
  _root_.cond (ctxN B t Z g.x) (_root_.cond (signN (mkN T H L g.P g.x) g.x) (rootW (mkN T H L g.P g.x) (wnO W) g.n (wnO Z)) false) false
/-- The intervals cover the rows. -/
def chain (hi : ℤ) (l : List Pc) : ℤ → Bool := List.rec (motive := fun _ => ℤ → Bool) (fun _ => false)
  (fun g _ ih lo => _root_.cond (zle g.x.k.c.lo lo) (_root_.cond (zle hi g.x.k.c.hi) true (ih g.x.k.c.hi)) false) l
theorem chain_ok {hi : ℤ} {p : ℝ} (hp : p ≤ rd hi) : ∀ {l : List Pc} {lo : ℤ}, chain hi l lo = true → rd lo ≤ p → ∃ g ∈ l, g.x.k.c.re.has p
  | [],_,h,_ => Bool.noConfusion h
  | g::l,lo,h,h₁ => by
    change _root_.cond (zle g.x.k.c.lo lo) (_root_.cond (zle hi g.x.k.c.hi) true (chain hi l g.x.k.c.hi)) false = true at h
    rw [cond_iff,zle_iff] at h
    have h₀ := (rd_mono h.1).trans h₁
    cases hh : zle hi g.x.k.c.hi with
    | true => exact ⟨g,List.mem_cons_self,⟨h₀,hp.trans (rd_mono (zle_iff.mp hh))⟩⟩
    | false =>
      rw [hh] at h
      rcases le_total p (rd g.x.k.c.hi) with h₂|h₂
      · exact ⟨g,List.mem_cons_self,⟨h₀,h₂⟩⟩
      obtain ⟨g',h₃,h₄⟩ := chain_ok hp h.2 h₂
      exact ⟨g',List.mem_cons_of_mem _ h₃,h₄⟩
def grpN (B : Box) (T : BT) (H L : ℕ → RT) (t t' : Tree) (Z W : IB) (j w : ℕ) (l : List Pc) : Bool :=
  _root_.cond (rowsN t t' Z W j w) (_root_.cond (psB Z) (_root_.cond (psB W) (_root_.cond (chain (26214400*(j+w)) l (26214400*j)) (l.all (pcN B T H L t Z W)) false) false) false) false
theorem rd_cell (n : ℕ) : rd (26214400*n) = (n:ℝ)/80 := by unfold rd;push_cast;ring
theorem grpN_ok {B : Box} {T : BT} {H L : ℕ → RT} (ok : B.OK) (hT : T.Good) (rk : (Red.risks H L).OK) {t t' : Tree} {Z W : IB} {j w : ℕ} {l : List Pc}
    (h : grpN B T H L t t' Z W j w l = true) : Rows t t' j w := by
  intro i g₁ g₂ TT ht a p q hw ha hp hq hn hm hG hs hz
  unfold grpN at h
  simp only [cond_iff,List.all_eq_true] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨k₁,k₂⟩ := rowsN_ok h₁ i g₁ g₂
  have s : Spot (real (bookOf t)) TT a p q := ⟨ht,hw,ha,hp,hq,hn,hm,hG⟩
  have hZ := IB.done_ok k₁ hz
  refine IB.done_ok k₂ (IB.clip_ok hz ?_)
  have c₁ : (i:ℝ)/80 ≤ p := hs.1
  have d₁ : (j:ℝ) ≤ i := by exact_mod_cast g₁
  have c₂ : p ≤ ((i:ℝ)+1)/80 := hs.2
  have d₂ : (i:ℝ)+1 ≤ j+w := by exact_mod_cast g₂
  obtain ⟨g,hg,hp'⟩ : ∃ g ∈ l, g.x.k.c.re.has p := chain_ok (by unfold rd;push_cast;linarith only [c₂,d₂]) h₄ (by rw [rd_cell];linarith only [c₁,d₁])
  have k := h₅ g hg
  unfold pcN at k
  simp only [cond_iff] at k
  obtain ⟨e₁,e₂,e₃⟩ := k
  have v := ctx_ok ok s hZ (ctxN_ok e₁)
  obtain ⟨f,f₁,f₂⟩ := signN_ok rfl e₂
  obtain ⟨κ,hκ⟩ := tail_ok
  obtain ⟨kn,sd⟩ := v.real hp'
  have S : Sit' (mkN T H L g.P g.x) g.x _ _ κ H L s :=
    { f := f
      t := hκ
      T := hT
      num := v.num
      kn := kn
      pc := f₁
      K := rd_nonneg f₂
      rk := rk
      hH := rfl
      hL := rfl
      sd := ⟨sd.west,sd.east⟩
      vl := fun z a p hz hp ha hl => (v.tie.left_hi z a p hz hp ha hl).2
      vr := fun z p q hz hp hq hr => (v.tie.right_hi z p q hz hp hq hr).2 }
  exact (box_iff h₃).mp (root_ok S ((box_iff h₂).mpr hZ) e₃)
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
end
end
