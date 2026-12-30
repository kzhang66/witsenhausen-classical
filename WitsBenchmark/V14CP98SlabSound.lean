/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP98SlabTight
@[expose] public section

/-! The test `Slab.pair` gives the price of a band of mass ratios. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
open Wits.Gaussian.V14.FitPath Wits.Gaussian.V14.FitPath.Affine Pool Polar
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxRecDepth 8800
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 270000
set_option linter.deprecated false
set_option Elab.async false
variable {C D s k w k' w' p v p' v' : ℕ}

/-! ### bills -/
theorem fore_price (hk : k ≤ C) (hC : C ≤ 16777216) (i : Fin 1201) (l r : Fin 51) (t : Fin 4) :
    (Pool.read (fore C k r.val) i.val:ℤ) ≤ (C:ℤ)*(potential (greenAt i l r) + 2*(bias:ℤ)) +
      (k:ℤ)*(M true t.val (38+l.val) i.val + M false t.val (38+r.val) i.val:ℕ) := by
  have h := (fore_all hk hC r.isLt).2 t.val t.isLt l.val l.isLt i.val (by omega)
  have hu : potential (greenAt i l r) + 2*(bias:ℤ) = ((leftRaw (zone i.val r.val) l.val + rightRaw i.val r.val:ℕ):ℤ) := by
    simp only [affine_green,greenBill,lhs,rhs,Int.ofNat_eq_natCast]; omega
  rw [hu]
  exact_mod_cast h

theorem credit (i : Fin 1201) (l r : Fin 51) :
    redCost potential (greenAt i l r) + 2*(bias:ℤ) = ((credL l.val (zone i.val r.val) i.val + credR r.val i.val:ℕ):ℤ) := by
  have hz := zone_size (show i.val ≤ 1200 by omega) r.val
  have hp : i.val < 1203 := by omega
  rw [redCost,Ends.price_eq,affine_green,greenBill,lhs,rhs]
  have h1 := left_bound l.isLt hz
  have h2 := right_bound r.isLt hp
  change leftRaw (zone i.val r.val) l.val ≤ _ at h1
  change rightRaw i.val r.val ≤ _ at h2
  unfold credL credR
  simp only [leftRaw,rightRaw,Ends.bus,Pool.read,base,bias,Int.ofNat_eq_natCast,
    show (2:ℕ)^64=18446744073709551616 by decide] at *
  omega

theorem back_price (hk : k ≤ C) (hC : C ≤ 16777216) (i : Fin 1201) (l r : Fin 51) (t : Fin 4) :
    (Pool.read (back C k l.val) i.val:ℤ) ≤ (C:ℤ)*(redCost potential (greenAt i l r) + 2*(bias:ℤ)) +
      (k:ℤ)*(M true t.val (38+l.val) i.val + M false t.val (38+r.val) i.val:ℕ) := by
  have h := (back_all hk hC l.isLt).2 t.val t.isLt r.val r.isLt i.val (by omega)
  rw [credit]
  exact_mod_cast h

/-- a convex combination of two bills -/
theorem mixed {x y : ℕ} {P N : ℤ} (hD : C*(w+w') = D) (h1 : (x:ℤ) ≤ C*P+k*N) (h2 : (y:ℤ) ≤ C*P+k'*N) :
    ((w*x+w'*y:ℕ):ℤ) ≤ D*P+((w*k+w'*k':ℕ):ℤ)*N := by
  have g1 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg w)
  have g2 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg w')
  rw [← hD]; push_cast
  linarith only [g1,g2]

/-! ### the tests of one lane -/
theorem bar_all {c : ℕ} (hs : s ≤ 199) (hD : D ≤ 16777216) (hc : c ≤ 200000000000) :
    Ok (barA D s c) 9223372036854775808 ∧ Ok (barB D s c) 9223372036854775808 ∧
    ∀ i, i+s ≤ 1200 → Pool.read (barA D s c) i + D*c = 9223372036854775808 ∧
      Pool.read (barB D s c) i + D*c + D*Pool.read (goal s) (s+i) = 9223372036854775808 := by
  have hDc : D*c ≤ 16777216*200000000000 := Nat.mul_le_mul hD hc
  obtain ⟨ou,ru⟩ := used_all s (by omega)
  have o1 := ou.mul (c:=D*c) (by omega)
  have r1 := fun i (hi : i < 1203) => ou.mul_read (c:=D*c) (by omega) hi
  have l1 : ∀ i < 1203, Pool.read (D*c*used s) i ≤ Pool.read top i := fun i hi => by
    rw [top_read hi]; have := o1.2 i hi; omega
  have oa : Ok (barA D s c) 9223372036854775808 := ok_top.sub o1.1 l1
  have ra : ∀ i < 1203, Pool.read (barA D s c) i = 9223372036854775808 - Pool.read (D*c*used s) i := fun i hi => by
    rw [← top_read hi]; exact ok_top.sub_read o1.1 l1 hi
  have og := (goal_all hs).1.right s
  have o2 := og.mul (c:=D) (by omega)
  have r2 := fun i (hi : i < 1203) => og.mul_read (c:=D) (by omega) hi
  have l2 : ∀ i < 1203, Pool.read (D*(goal s >>> (64*s))) i ≤ Pool.read (barA D s c) i := fun i hi => by
    rw [ra i hi]; have := o2.2 i hi; have := o1.2 i hi; omega
  have ob : Ok (barB D s c) 9223372036854775808 := oa.sub o2.1 l2
  have rb : ∀ i < 1203, Pool.read (barB D s c) i = Pool.read (barA D s c) i - Pool.read (D*(goal s >>> (64*s))) i := fun i hi =>
    oa.sub_read o2.1 l2 hi
  refine ⟨oa,ob,fun i hi => ?_⟩
  have e1 := r1 i (by omega)
  have e2 := r2 i (by omega)
  have e3 := ra i (by omega)
  have e4 := rb i (by omega)
  have e5 := l2 i (by omega)
  rw [ru i hi,Nat.mul_one] at e1
  rw [Lane.shift] at e2
  constructor <;> omega

/-- the numbers of a test -/
structure Fair (C D k w k' w' : ℕ) : Prop where
  sum : C*(w+w') = D
  one : k ≤ C
  two : k' ≤ C

theorem rowF_all {r : ℕ} (hC : C ≤ 16777216) (hD : D ≤ 16777216) (h : Fair C D k w k' w') (hr : r < 51) :
    Ok (rowF C r k w k' w') (D*200000000000) ∧ ∀ i < 1203, Pool.read (rowF C r k w k' w') i =
      w*Pool.read (fore C k r) i + w'*Pool.read (fore C k' r) i :=
  mix_all (f:=fun k => fore C k r) (fore_all h.one hC hr).1 (fore_all h.two hC hr).1 h.sum hD (by decide)

theorem close_sound {r l i : ℕ} (hC : C ≤ 16777216) (hD : D ≤ 16777216) (h : Fair C D k w k' w') (g : Fair C D p v p' v') (hs : s ≤ 199)
    (hr : r < 51) (hl : l < 51) (hi : s+i ≤ 1200) (ht : closeAt C D s k w k' w' p v p' v' r l = true) :
    D*137438953472 ≤ (w*Pool.read (fore C k r) i + w'*Pool.read (fore C k' r) i) + (v*Pool.read (back C p l) (s+i) + v'*Pool.read (back C p' l) (s+i)) ∧
    D*137438953472 + D*Pool.read (goal s) (s+i) ≤ (w*Pool.read (fore C k r) i + w'*Pool.read (fore C k' r) i) +
      (v*Pool.read (fore C p l) (1200-(s+i)) + v'*Pool.read (fore C p' l) (1200-(s+i))) := by
  obtain ⟨h1,h2⟩ := BW.both_iff.mp ht
  obtain ⟨of,rf⟩ := rowF_all hC hD h hr
  obtain ⟨o1,r1⟩ := mix_all (f:=fun k => back C k l) (back_all g.one hC hl).1 (back_all g.two hC hl).1 g.sum hD (by decide)
  obtain ⟨o2,r2⟩ := mix_all (f:=fun k => turned C k l) (turned_all g.one hC hl).1 (turned_all g.two hC hl).1 g.sum hD (by decide)
  obtain ⟨oa,ob,rb⟩ := bar_all (D:=D) (c:=137438953472) hs hD (by decide)
  have e1 := test_sound of o1 oa (by omega) h1 (show i < 1203 by omega)
  have e2 := test_sound of o2 ob (by omega) h2 (show i < 1203 by omega)
  rw [rf i (by omega),r1 _ (by omega)] at e1
  rw [rf i (by omega),r2 _ (by omega)] at e2
  simp only [(turned_all g.one hC hl).2 _ hi,(turned_all g.two hC hl).2 _ hi] at e2
  obtain ⟨b1,b2⟩ := rb i (by omega)
  constructor <;> omega

theorem open_sound {r l i j : ℕ} (hC : C ≤ 16777216) (hD : D ≤ 16777216) (h : Fair C D k w k' w') (g : Fair C D p v p' v') (hs : s ≤ 199)
    (hr : r < 51) (hj : j ≤ 23) (hl : 27 ≤ l) (hl' : l ≤ j+27) (hi : s+i ≤ 1200) (ht : openAt C D s k w k' w' p v p' v' r j = true) :
    D*192441756437 ≤ (w*Pool.read (fore C k r) i + w'*Pool.read (fore C k' r) i) + (v*Pool.read (back C p l) (s+i) + v'*Pool.read (back C p' l) (s+i))
      + D*(Wide.read (disc false r) i + Wide.read (disc true l) (1200-(s+i))) ∧
    D*192441756437 + D*Pool.read (goal s) (s+i) ≤ (w*Pool.read (fore C k r) i + w'*Pool.read (fore C k' r) i) +
      (v*Pool.read (fore C p l) (1200-(s+i)) + v'*Pool.read (fore C p' l) (1200-(s+i)))
      + D*(Wide.read (disc false r) i + Wide.read (disc true l) (1200-(s+i))) := by
  obtain ⟨h1,h2⟩ := BW.both_iff.mp ht
  obtain ⟨of,rf⟩ := rowF_all hC hD h hr
  have od := (discA_all r).1.mul (c:=D) (by omega)
  have ox := (of.add od (by omega)).weaken (show D*200000000000+D*50000000000 ≤ D*250000000000 by omega)
  have rx : Pool.read (rowF C r k w k' w' + D*discA r) i = (w*Pool.read (fore C k r) i + w'*Pool.read (fore C k' r) i) + D*Wide.read (disc false r) i := by
    rw [of.add_read od (by omega) (by omega),rf i (by omega),(discA_all r).1.mul_read (by omega) (by omega),(discA_all r).2 i (by omega)]
  have b1 := fun {k : ℕ} (hk : k ≤ C) => deep_all (f:=back C k) hC (fun l hl => (back_all hk hC hl).1) hj
  have b2 := fun {k : ℕ} (hk : k ≤ C) => deep_all (f:=turned C k) hC (fun l hl => (turned_all hk hC hl).1) hj
  obtain ⟨o1,r1⟩ := mix_all (f:=fun k => deepB C k j) (b1 g.one).1 (b1 g.two).1 g.sum hD (by decide)
  obtain ⟨o2,r2⟩ := mix_all (f:=fun k => deepT C k j) (b2 g.one).1 (b2 g.two).1 g.sum hD (by decide)
  obtain ⟨oa,ob,rb⟩ := bar_all (D:=D) (c:=192441756437) hs hD (by decide)
  have e1 := test_sound ox o1 oa (by omega) h1 (show i < 1203 by omega)
  have e2 := test_sound ox o2 ob (by omega) h2 (show i < 1203 by omega)
  rw [rx,r1 _ (by omega)] at e1
  rw [rx,r2 _ (by omega)] at e2
  have join : ∀ {x y x' y' d : ℕ}, x' ≤ x + C*d → y' ≤ y + C*d → v*x'+v'*y' ≤ v*x+v'*y + D*d := by
    intro x y x' y' d h1 h2
    have g1 := Nat.mul_le_mul_left v h1
    have g2 := Nat.mul_le_mul_left v' h2
    have : D*d = v*(C*d)+v'*(C*d) := by rw [← g.sum]; ring
    rw [Nat.mul_add] at g1 g2
    omega
  have c1 := join ((b1 g.one).2 l hl hl' (s+i) (by omega)) ((b1 g.two).2 l hl hl' (s+i) (by omega))
  have c2 := join ((b2 g.one).2 l hl hl' (s+i) (by omega)) ((b2 g.two).2 l hl hl' (s+i) (by omega))
  rw [(discB_all l).2 _ hi] at c1 c2
  rw [(turned_all g.one hC (show l < 51 by omega)).2 _ hi,(turned_all g.two hC (show l < 51 by omega)).2 _ hi] at c2
  change v*Pool.read (deepB C p j) (s+i) + v'*Pool.read (deepB C p' j) (s+i) ≤ _ at c1
  change v*Pool.read (deepT C p j) (s+i) + v'*Pool.read (deepT C p' j) (s+i) ≤ _ at c2
  obtain ⟨b1,b2⟩ := rb i (by omega)
  constructor
  · rw [Nat.mul_add]; omega
  · rw [Nat.mul_add]; omega

theorem small_eq (a b : ℕ) : small a b = min a b := by
  unfold small; rw [BW.pick_ble]; split <;> omega
theorem big_eq (a b : ℕ) : big a b = max a b := by
  unfold big; rw [BW.pick_ble]; split <;> omega
theorem firstR_eq (s : ℕ) : firstR s = max (s-127) ((s+1)/2-54) := by unfold firstR; rw [big_eq]; rfl
theorem countR_eq (s : ℕ) : countR s = min 50 (min (s-77) (s/2-23)) + 1 - firstR s := by unfold countR; rw [small_eq,small_eq]; rfl

/-! ### the price -/
theorem deal_sound (hs : 117 ≤ s) (ht : s ≤ 199) (hd : deal C D s k w k' w' p v p' v' = true)
    (i j : Fin 1201) (l r L R : Fin 51) (he : i.val+s=j.val) (hf : legal (greenAt i l r) (greenAt j L R)) :
    (D:ℤ)*wanted (greenAt i l r) (greenAt j L R) ≤
      ((w*k+w'*k':ℕ):ℤ)*massKey (greenAt i l r) + ((v*p+v'*p':ℕ):ℤ)*massKey (greenAt j L R) := by
  unfold deal at hd
  simp only [BW.both_iff,BW.ble_iff] at hd
  obtain ⟨d1,d2,⟨hC,hD⟩,⟨⟨k1,k2⟩,p1,p2⟩,hc,ho⟩ := hd
  have F : Fair C D k w k' w' := ⟨Nat.eq_of_beq_eq_true d1,k1,k2⟩
  have G : Fair C D p v p' v' := ⟨Nat.eq_of_beq_eq_true d2,p1,p2⟩
  have hj : s+i.val = j.val := by omega
  have hj' : s+i.val ≤ 1200 := by omega
  let B := (baseline (betweenSet (greenAt i l r) (greenAt j L R)) 45000000:ℤ)
  have hB : 0 ≤ B := by unfold B; positivity
  let f := w*Pool.read (fore C k r.val) i.val + w'*Pool.read (fore C k' r.val) i.val
  let b := v*Pool.read (back C p L.val) j.val + v'*Pool.read (back C p' L.val) j.val
  let u := v*Pool.read (fore C p L.val) (1200-j.val) + v'*Pool.read (fore C p' L.val) (1200-j.val)
  have main : (D:ℤ)*137438953472 ≤ f+b+D*B ∧ (D:ℤ)*137438953472 + D*Pool.read (goal s) j.val ≤ f+u+D*B := by
    have hd : coord (greenAt j L R) - coord (greenAt i l r) = (s:ℤ) := by
      simp only [coord,greenAt]
      omega
    have h0 := (hf.2 (by omega)).2
    change FitsShort (coord (greenAt i l r)) (coord (greenAt j L R)) ((r.val:ℤ)+38) ((L.val:ℤ)+38) at h0
    rw [FitsShort,hd] at h0
    obtain ⟨_,hcol,h0⟩ := h0
    have hr := r.isLt
    have hL := L.isLt
    split at h0
    · rw [abs_le] at h0
      have hq := (BW.all_iff _ _ _).mp hc (r.val-firstR s) (by
        rw [countR_eq,firstR_eq]; omega)
      rw [show firstR s + (r.val-firstR s) = r.val by
        rw [firstR_eq]; omega] at hq
      change closeAt C D s k w k' w' p v p' v' r.val (s-77-r.val) = true at hq
      rw [show s-77-r.val = L.val by omega] at hq
      obtain ⟨e1,e2⟩ := close_sound hC hD F G ht r.isLt L.isLt hj' hq
      rw [hj] at e1 e2
      have e3 : 0 ≤ (D:ℤ)*B := mul_nonneg (Int.natCast_nonneg _) hB
      have e1' := Nat.cast_le (α:=ℤ) |>.mpr e1
      have e2' := Nat.cast_le (α:=ℤ) |>.mpr e2
      unfold f b u
      push_cast at e1' e2' ⊢
      constructor <;> linarith only [e1',e2',e3]
    · have hq := (BW.all_iff _ _ _).mp ho (r.val-27) (by
        simp only [small,BW.pick_ble]
        simp only [Nat.sub_eq]
        split_ifs <;> omega)
      rw [show 27 + (r.val-27) = r.val by omega] at hq
      have ej : small 23 (Nat.sub (Nat.sub s r.val) 105) = min 23 (s-r.val-105) := by
        simp only [small,BW.pick_ble]
        simp only [Nat.sub_eq]
        split_ifs <;> omega
      rw [ej] at hq
      obtain ⟨e1,e2⟩ := open_sound (l:=L.val) hC hD F G ht r.isLt (by omega) (by omega) (by omega) hj' hq
      rw [hj] at e1 e2
      have h2 := mul_le_mul_of_nonneg_left (bridge_tax i j l r L R false (by omega)) (Int.natCast_nonneg D)
      rw [show bridgeTax = 55002802965 by decide] at h2
      have e1' := Nat.cast_le (α:=ℤ) |>.mpr e1
      have e2' := Nat.cast_le (α:=ℤ) |>.mpr e2
      change (D:ℤ)*((Wide.read (disc false r.val) i.val:ℤ) + Wide.read (disc true L.val) (1200-j.val) - _) ≤ D*B at h2
      unfold f b u
      push_cast at e1' e2' h2 ⊢
      constructor <;> linarith only [e1',e2',h2]
  obtain ⟨m1,m2⟩ := main
  obtain ⟨t,hM⟩ := Gallop.oriented i l r
  have q1 : (f:ℤ) ≤ D*(potential (greenAt i l r) + 2*(bias:ℤ)) + ((w*k+w'*k':ℕ):ℤ)*(M true t.val (38+l.val) i.val + M false t.val (38+r.val) i.val:ℕ) :=
    mixed F.sum (fore_price F.one hC i l r t) (fore_price F.two hC i l r t)
  have q2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℤ) |>.mpr hM) (Int.natCast_nonneg (w*k+w'*k'))
  change _*((M true t.val (38+l.val) i.val + M false t.val (38+r.val) i.val:ℕ):ℤ) ≤ _ at q2
  have hbias : (bias:ℤ) = 34359738368 := rfl
  rw [hbias] at q1
  unfold wanted complement
  rcases le_total (redCost potential (greenAt j L R))
    (potential (mirror (greenAt j L R)) - edgeTarget (greenAt i l r) (greenAt j L R)) with hp|hp
  · rw [min_eq_left hp]
    obtain ⟨t',hM'⟩ := Gallop.oriented j L R
    have q3 : (b:ℤ) ≤ D*(redCost potential (greenAt j L R) + 2*(bias:ℤ)) + ((v*p+v'*p':ℕ):ℤ)*(M true t'.val (38+L.val) j.val + M false t'.val (38+R.val) j.val:ℕ) :=
      mixed G.sum (back_price G.one hC j L R t') (back_price G.two hC j L R t')
    have q4 := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℤ) |>.mpr hM') (Int.natCast_nonneg (v*p+v'*p'))
    change _*((M true t'.val (38+L.val) j.val + M false t'.val (38+R.val) j.val:ℕ):ℤ) ≤ _ at q4
    rw [hbias] at q3
    change (D:ℤ)*(-(_+B+_)) ≤ _
    linarith only [m1,q1,q2,q3,q4]
  · rw [min_eq_right hp]
    let y : Fin 1201 := ⟨1200-j.val,by omega⟩
    have hy : greenAt y R L = mirror (greenAt j L R) := rfl
    obtain ⟨t',hM'⟩ := Gallop.oriented y R L
    have q3 : (u:ℤ) ≤ D*(potential (greenAt y R L) + 2*(bias:ℤ)) + ((v*p+v'*p':ℕ):ℤ)*(M true t'.val (38+R.val) y.val + M false t'.val (38+L.val) y.val:ℕ) :=
      mixed G.sum (fore_price G.one hC y R L t') (fore_price G.two hC y R L t')
    have q4 := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℤ) |>.mpr hM') (Int.natCast_nonneg (v*p+v'*p'))
    change _*((M true t'.val (38+R.val) y.val + M false t'.val (38+L.val) y.val:ℕ):ℤ) ≤ _ at q4
    rw [hy] at q3 q4
    rw [mass_mirror] at q4
    rw [hbias] at q3
    have q5 := mul_le_mul_of_nonneg_left (target_lower i j l r L R s ht he) (Int.natCast_nonneg D)
    rw [← (goal_all ht).2 j.val (by omega)] at q5
    change (D:ℤ)*(-(_+B+_)) ≤ _
    linarith only [m2,q1,q2,q3,q4,q5]

/-- on the band the rates of the test stay below the slopes: checked at the two extreme mass ratios -/
def below (T A B a b u v : ℕ) : Prop := 0 < T ∧ (A*65536+B*a^2)*cover a b ≤ (large a b u v*65536+little u v*a^2)*T ∧
  (A*65536+B*b^2)*cover a b ≤ (large a b u v*65536+little u v*b^2)*T
instance (T A B a b u v : ℕ) : Decidable (below T A B a b u v) := by unfold below; infer_instance

theorem cone {α β p q x y : ℤ} (hx : 0 ≤ x) (h1 : 0 ≤ α*65536+β*p) (h2 : 0 ≤ α*65536+β*q)
    (h3 : x*p ≤ 65536*y) (h4 : 65536*y ≤ x*q) : 0 ≤ α*x+β*y := by
  have g1 := mul_nonneg hx h1
  have g2 := mul_nonneg hx h2
  rcases le_total 0 β with h|h
  · have g3 := mul_nonneg h (sub_nonneg.mpr h3)
    linarith only [g1,g3]
  · have g3 := mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr h4)
    linarith only [g2,g3]

theorem slope {T A B a b u v x y : ℕ} {L : ℤ} (h : balance a b u v) (hb : below T A B a b u v)
    (h3 : x*a^2 ≤ 65536*y) (h4 : 65536*y ≤ x*b^2)
    (hL : (T:ℤ)*L ≤ (A:ℤ)*x+(B:ℤ)*y) : L ≤ (((large a b u v*x+little u v*y)/cover a b:ℕ):ℤ) := by
  obtain ⟨h0,h1,h2⟩ := hb
  apply Polar.compare_integers (Polar.scale_pos h)
  have g3 := mul_le_mul_of_nonneg_left hL (Int.natCast_nonneg (cover a b))
  have h0' : (0:ℤ) < T := by exact_mod_cast h0
  have k1 := Nat.cast_le (α:=ℤ) |>.mpr h1
  have k2 := Nat.cast_le (α:=ℤ) |>.mpr h2
  have k3 := Nat.cast_le (α:=ℤ) |>.mpr h3
  have k4 := Nat.cast_le (α:=ℤ) |>.mpr h4
  push_cast at k1 k2 k3 k4 g3 ⊢
  have key := cone (α:=(large a b u v:ℤ)*T-A*cover a b) (β:=(little u v:ℤ)*T-B*cover a b) (Int.natCast_nonneg x)
    (p:=(a:ℤ)^2) (q:=(b:ℤ)^2) (by linarith only [k1]) (by linarith only [k2]) k3 k4
  refine le_of_mul_le_mul_left ?_ h0'
  linarith only [key,g3]

/-- the band `[a,b]` of the root of the mass ratio, from one test with interpolated rows -/
theorem segment_of {W a b u v₁ : ℕ} (hs : 117 ≤ s) (ht : s ≤ 199) (hu : priced s a u) (hv : priced s b v₁) (h : balance a b u v₁)
    (hb : below (C*W) (w*k+w'*k') (v*p+v'*p') a b u v₁) (hd : pair C W s k w k' w' p v p' v' = true) : Segment s a b := by
  obtain ⟨d1,d2⟩ := BW.both_iff.mp hd
  intro i j l r L R he hf hi hj
  have hd : coord (greenAt j L R) - coord (greenAt i l r) = (s:ℤ) := by
    simp only [coord,greenAt]
    omega
  suffices hz : wanted (greenAt i l r) (greenAt j L R) ≤
      (charge (tableList s) (massKey (greenAt i l r)) (massKey (greenAt j L R)):ℤ) by
    change 0 ≤ potential (greenAt i l r) +
      (↑(baseline (betweenSet (greenAt i l r) (greenAt j L R)) 45000000 +
        pairFee (greenAt i l r) (greenAt j L R)):ℤ) +
      complement potential (greenAt i l r) (greenAt j L R)
    rw [pairFee,hd,Int.toNat_natCast,Nat.cast_add]
    unfold wanted at hz
    omega
  have hx := Pool.Shield.line_bound (Curve.valid hs (ht.trans (by decide))) h.1 h.2.1 h.2.2.1 hu hv hi hj
  rw [bridge h hi] at hx
  refine le_trans ?_ (Int.ofNat_le.mpr hx)
  rcases le_total (massKey (greenAt j L R)) (massKey (greenAt i l r)) with hm|hm
  · rw [max_eq_left hm,min_eq_right hm]
    rw [max_eq_left hm,min_eq_right hm] at hi hj
    exact slope h hb hi hj (deal_sound hs ht d1 i j l r L R he hf)
  · rw [max_eq_right hm,min_eq_left hm]
    rw [max_eq_right hm,min_eq_left hm] at hi hj
    refine slope h hb hi hj ?_
    have := deal_sound hs ht d2 i j l r L R he hf
    rw [add_comm]
    exact this
end Wits.Gaussian.V14.FitPath.Affine.Slab
