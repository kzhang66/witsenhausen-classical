/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracPocketRaw_M
public import WitsBenchmark.BWRaw


public import WitsBenchmark.PracBlockCore_M
public import WitsBenchmark.BWCash115Sky_M
public import WitsBenchmark.PracInStop

/- Source module: BWWidth -/
@[expose] public section

/-! Fast form of `Incoming.valid`: 560 cells of the reward slope test. All arithmetic in raw `Nat`; a signed number is a
pair (positive part, negative part). Statement: `valid_of`. Used for the tables PracWidth and V14CP93Cash. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 100000
namespace BW.Width
open Wits.Gaussian.Local.Low Wits.Gaussian.Local.Low.Incoming
def D : Nat := 0x1000000010000000100000001000000020000000200000003000000030000000400000005000000050000000600000008000000090000000b0000000d0000000f0000001100000014000000180000001c00000021000000260000002c000000340000003c00000046000000510000005f0000006e0000007f00000093000000aa000000c5000000e400000107000001300000015f00000195000001d2000002190000026a000002c600000331000003aa00000434000004d30000058800000656000007410000084d0000097e00000ad800000c6300000e230000102000001262000014f1000017d700001b2000001ed70000230c000027cd00002d2c0000333c00003a13000041c900004a790000544200005f4500006ba7000079910000893200009abc0000ae690000c4760000dd2a0000f8d1000117c100013a57000160fb00018c1f0001bc430001f1f000022dc00002705c0002ba7c00030cec0003688c0003ce4f00043f420004bc8c0005476d0005e14500068b95000747ff0008184e0008fe730009fc8e000b14ef000c4a17000d9ec3000f15e80010b2be001278c000146bb600168fb60018e92a001b7cdb001e4fef002167f70024caf400287f59002c8c1c0030f8b60035cd30003b12290040d0e200471344004de3ec00554e37005d5e4800662117006fa47a0079f733008528f900914a85009e6da100aca53300bc054900cca32800de955800f1f3b50106d776011d5b4301359b3c014fb509016bc7e90189f4be01aa5e1801cd284701f27963021a795a024551fb02732eff02a43e1602d8aef00310b343034c7ed2038c477703d045250418b1ea0465c9f304b7cb8f050ef727056b8f4105cdd8760636197006a49ada0719a75b07958b80081895b308a3162309355eac09cfc2c20a7297520b1e32a50bd2ec390c911ca10d591d560e2b48910f07f9150fef8a0110e2569611e0b9fe12eb0f101401b00c1524f65c16553a471792d2ab18de14ab1a3753651b9edf991d1507541e9a159d202e521221d20095238560e62548ae47271c1f1d28ffe48a2af42a102cf9152a2f0ec4ee313551a9336ccc8035b53f11380eab153a790a073cf44cc83f805b4f421d145644ca4d0b4787d0cb4a5560d94d32b429501f771d531b4b5e5625c7a9593e77b15c64dc015f9869e962d88b7266249f5c697bf9276cdde11d7049947473be4569773b1b777abf33837e49a02a81d96a05856d9003890507ca8c9ebe219039976593d4700d976e1d2a9b056d029e9927a9a2280fa0a5b0e28ba93259ddacab2b98b01a0b11b37da9b4b6d4b7d7ba1de58cbd57e378c08163afc3991a8fc69dbfa5c98e0e89cc68c7c3cf2cb1a6d1d89937d46b5301d6e3bbf8d940ba45db813e20dda44293dfa8ce43e18df430e352d462e4f69c9be67888f9e7d7e48ee91409ebea2c63a4eb206cc8ebefb142ec99ce40ed1e7278ed7d5e6dedb664a3edc969c0
def U : Nat := 0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000020000000200000002000000020000000300000003000000040000000400000005000000060000000600000007000000090000000a0000000c0000000e000000100000001200000015000000190000001d00000022000000270000002d000000350000003d0000004700000052000000600000006f0000008000000094000000ab000000c6000000e500000108000001310000016000000196000001d30000021a0000026b000002c700000332000003ab00000435000004d40000058900000657000007420000084e0000097f00000ad900000c6400000e240000102100001263000014f2000017d800001b2100001ed90000230d000027ce00002d2d0000333d00003a14000041ca00004a7b0000544400005f4700006ba8000079930000893400009abe0000ae6b0000c4790000dd2d0000f8d4000117c400013a5a000160fe00018c230001bc470001f1f400022dc5000270610002ba8200030cf2000368920003ce5600043f4a0004bc95000547770005e15000068ba10007480c0008185c0008fe830009fca0000b1502000c4a2d000d9eda000f16020010b2da001278e000146bd900168fdc0018e954001b7d09001e50220021682f0024cb3100287f9d002c8c660030f9080035cd8a003b128b0040d14d004713b9004de46d00554ec4005d5ee2006621c0006fa5330079f7fc008529d400914b74009e6ea600aca65000bc067f00cca47900de96c700f1f5430106d927011d5d1901359d3a014fb732016bca400189f74601aa60d501cd2b3e01f27c97021a7cd0024555b70273330602a4426e02d8b39e0310b84d034c843e038c4d4d03d04b6a0418b8a50465d12e04b7d350050eff77056b982905cde200063623a506a4a5c50719b306079597f70818a30108a3245409356dcd09cfd2e10a72a87d0b1e44ea0bd2ffa70c9131470d5933450e2b5fd90f0811c70fefa43010e2725311e0d75d12eb2e251401d0eb1525191916555ef81792f96518de3d861a377e771b9f0cf91d15371c1e9a47e3202e86f121d2382523859b412548eb87271c5f5d290027e52af470a12cf95f0c2f0f123c3135a280336d20fc35b5974d380f072d3a796a163cf4b0eb3f80c3a1421d80f344cabe0e4788464d4a55daf74d3332fb501ffabe531bd3e55626552f593f0a4d5c6573ca5f9906f462d92dd466254729697ca6706cde93f5704a4cea73bf038e773bdf557abffd297e4a6fa181da3f56856e6b358905e8e28c9fa523903a845393d562e7976f15ee9b066bad9e9a2c33a2291a03a5b1f2bca9336fd0acac4740b01b2c5cb37ed091b6d5e431ba1f174cbd591a85c0829fedc39a5be2c69f05edc98f59a5cc6a178fcf2e05fdd1d9f1f1d46caff6d6e51cfcd9421f2bdb82a6b8dda5aeaedfaa3dafe18f66b9e35449d2e4f814bde67a0395e7d9616be91588d0ea2de456eb21ef0aebf134d9ec9b52eeed1ff800ed7ee491edb7eb25edcaf061
/-! ### The functions. `J = 280+j`, `t = 25 j`, knot `x` is the point `25 (x-280)` -/
def dg (T n : Nat) : Nat := raw% (T >>> (32*n)) &&& 4294967295
def ab (J x : Nat) : Nat := raw% (x-J)+(J-x)
def mF (J x : Nat) : Nat := raw% 25*ab J x+50
def nF (x : Nat) : Nat := raw% 25*ab 280 x+25
def s2 (J x : Nat) : Nat := raw% 625*(ab J x*ab J x)
def a2F (m : Nat) : Nat := raw% m*m+1000000
def a3F (m : Nat) : Nat := raw% m*(m*m+3000000)
def a4F (m : Nat) : Nat := raw% (m*m)*(m*m)+3000000000000
def y0F (k u x : Nat) : Nat := raw% (k*1000+u*nF x)*nF x
def y1F (k u x : Nat) : Nat := raw% k*1000+3*(u*nF x)
def y2F (k u : Nat) : Nat := raw% 400*k+4000*u
def dTwoF (J k u x : Nat) : Nat := raw% 1000000000*y2F k u+2000000*(mF J x*y1F k u x)+a2F (mF J x)*y0F k u x
def dThreeF (J k u x : Nat) : Nat := raw% 1200000000000000*u+3000000000*(mF J x*y2F k u)+3000000*(a2F (mF J x)*y1F k u x)+a3F (mF J x)*y0F k u x
def p0F (k u x : Nat) : Nat := raw% (25*ab 280 x)*((5000-25*ab 280 x)*(1000*k+u*(25*ab 280 x)))
def xP (J x : Nat) : Nat := raw% 16000000000000000*s2 J x
def xN (J k u x : Nat) : Nat := raw% 16000000000000000000000+6400000000*p0F k u x+(5000000*a4F (mF J x)+5000*dTwoF J k u x)
def yP (J t x : Nat) : Nat := raw% 32000000000000*(50000000*(J-x)+1000000*t)
def yN (J t x : Nat) : Nat := raw% 32000000000000*(50000000*(x-J)+t*s2 J x)
def rest (J x : Nat) : Nat := raw% 30000000000*a3F (mF J x)+6000000*a4F (mF J x)
def zP (J t g k u x : Nat) : Nat := raw% yN J t x+6400000000000*(5000000*k+250000*(u*ab 280 x))+6400000*((25*(x-J)+g)*p0F k u x)
def zN (J t g k u x : Nat) : Nat := raw% yP J t x+6400000000000*((50000*k+1875*(u*ab 280 x))*ab 280 x)+6400000*((25*(J-x))*p0F k u x)+
  (rest J x+5*(dThreeF J k u x+g*dTwoF J k u x))
def aP (hp hn x : Nat) : Nat := raw% 800000000000000000*(hp*(x-280)+hn*(280-x))
def aN (hp hn x : Nat) : Nat := raw% 800000000000000000*(hp*(280-x)+hn*(x-280))+5000000*((hp+hn)*a3F (nF x))
def bR (hp hn x : Nat) : Nat := raw% 10000000000*((hp+hn)*a2F (nF x))
def mix (d _u p n d' _u' p' n' : Nat) : Nat := raw% d*(p-n)+d'*(p'-n')
/-- curvature, positive and negative part -/
def Ap (J hp hn k u x : Nat) : Nat := mix (dg D (ab J x)) 0 (xP J x) (xN J k u x) (dg D (ab 280 x)) 0 (aP hp hn x) (aN hp hn x)
def An (J hp hn k u x : Nat) : Nat := mix (dg U (ab J x)) 0 (xN J k u x) (xP J x) (dg U (ab 280 x)) 0 (aN hp hn x) (aP hp hn x)
/-- slope to the right -/
def Bp (J t hp hn x : Nat) : Nat := raw% dg D (ab J x)*(yP J t x-(yN J t x+rest J x))+
  dg D (ab 280 x)*(64000000000000000000*hn-(64000000000000000000*hp+bR hp hn x))
def Bn (J t hp hn x : Nat) : Nat := raw% dg U (ab J x)*(yN J t x+rest J x-yP J t x)+
  dg U (ab 280 x)*(64000000000000000000*hp+bR hp hn x-64000000000000000000*hn)
/-- slope to the left -/
def Cp (J t g hp hn k u x : Nat) : Nat := raw% dg D (ab J x)*(zP J t g k u x-zN J t g k u x)+
  dg D (ab 280 x)*(64000000000000000000*hp-(64000000000000000000*hn+bR hp hn x))
def Cn (J t g hp hn k u x : Nat) : Nat := raw% dg U (ab J x)*(zN J t g k u x-zP J t g k u x)+
  dg U (ab 280 x)*(64000000000000000000*hn+bR hp hn x-64000000000000000000*hp)
def quG (a b p n q r l : Nat) : Nat :=
  pick (Nat.ble (raw% b*10000+(1-a)) (raw% 2*(a*l))) (raw% (b*b*25000000+(a-1))/a) (raw% (n*(l*l)+r*(l*10000))-(p*(l*l)+q*(l*10000)))
def quF (p n q r l : Nat) : Nat := quG (raw% p-n) (raw% r-q) p n q r l
def mx (a b : Nat) : Nat := raw% a+(b-a)
/-- knot `y` with the lengths of cell `x` -/
def knot (H W J t g hp hn k u y x : Nat) : Nat := mx (quF (Ap J hp hn 0 0 y) (An J hp hn 0 0 y) (Bp J t hp hn y) (Bn J t hp hn y) (dg H x))
  (quF (Ap J hp hn k u y) (An J hp hn k u y) (Cp J t g hp hn k u y) (Cn J t g hp hn k u y) (dg W x))
def cell (H W J t g hp hn k u x : Nat) : Nat := Nat.add (knot H W J t g hp hn k u x x)
  (force (Nat.succ x) fun y => knot H W J t g hp hn k u y x)
def total (H W J t g hp hn k u : Nat) : Nat := raw% sum (cell H W J t g hp hn 0 0) 0 80+sum (cell H W J t g hp hn k u) 80 200+sum (cell H W J t g hp hn 0 0) 280 280
/-- the whole test -/
def test (H W : Nat) (b : Region) (c : Tune) (j : Nat) (v : Int) : Bool :=
  force (total H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat c.k.toNat c.u.toNat) fun S =>
    decide (0 ≤ b.jump ∧ -700 ≤ c.eta ∧ c.eta ≤ 700 ∧ 0 ≤ c.k ∧ 0 ≤ c.u ∧ j ≤ 19 ∧
      (v + 1 - 10000)*800*Incoming.total ≤ 100000*(-(S:Int)) + 64*min (b.lo*c.eta) (b.hi*c.eta)*Incoming.total)
/-! ### Tables -/
def leadOK (A : List Int) (H : Nat) : Bool := (List.range 560).all fun x => decide (lead A ((x:Int)-280) = (dg H x : Int))
def rearOK (g q : Int) (W : Nat) : Bool := (List.range 560).all fun x => decide (rear ⟨g,q,0,0⟩ ((x:Int)-280) = (dg W x : Int))
theorem down_tab : ((List.range 300).all fun x => decide (downPdf (x:Int) = (dg D x : Int))) = true := by decide +kernel
theorem up_tab : ((List.range 300).all fun x => decide (upPdf (x:Int) = (dg U x : Int))) = true := by decide +kernel
theorem le_tab : ((List.range 300).all fun x => Nat.ble (dg D x) (dg U x)) = true := by decide +kernel
theorem of_range {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem ab_abs (J x : Nat) : ((ab J x : Nat) : Int) = (((x:Int)-J).natAbs : Int) := by
  show (((x-J)+(J-x) : Nat) : Int) = _
  omega
theorem down_eq {i : Int} {n : Nat} (h : i.natAbs = n) (hn : n < 300) : downPdf i = (dg D n : Int) := by
  have e := of_decide_eq_true (of_range down_tab hn)
  rw [← e]; subst h; unfold downPdf pdfArg; rw [Int.natAbs_sq]
theorem up_eq {i : Int} {n : Nat} (h : i.natAbs = n) (hn : n < 300) : upPdf i = (dg U n : Int) := by
  have e := of_decide_eq_true (of_range up_tab hn)
  rw [← e]; subst h; unfold upPdf pdfArg; rw [Int.natAbs_sq]
theorem dig_le {n : Nat} (hn : n < 300) : dg D n ≤ dg U n := ble_iff.mp (of_range le_tab hn)
/-! ### Algebra -/
theorem sub_cast (a b : Nat) : ((a-b : Nat) : Int) = max ((a:Int)-b) 0 := by omega
theorem weigh_eq {d u p n : Nat} (h : d ≤ u) {c : Int} (hc : c = (p:Int)-n) :
    weigh d u c = ((d*(p-n) : Nat) : Int) - ((u*(n-p) : Nat) : Int) := by
  subst hc
  unfold weigh
  have hd : (d:Int) ≤ u := by exact_mod_cast h
  rcases le_total n p with k | k
  · rw [Nat.sub_eq_zero_of_le k,Nat.mul_zero,Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_sub k]
    exact min_eq_left (mul_le_mul_of_nonneg_right hd (by have : (n:Int) ≤ p := by exact_mod_cast k
                                                         linarith))
  · rw [Nat.sub_eq_zero_of_le k,Nat.mul_zero,Nat.cast_zero,zero_sub,Nat.cast_mul,Nat.cast_sub k,← mul_neg,neg_sub]
    exact min_eq_right (mul_le_mul_of_nonpos_right hd (by have : (p:Int) ≤ n := by exact_mod_cast k
                                                          linarith))
theorem mx_eq (a b : Nat) : mx a b = max a b := by show a+(b-a) = _; omega
theorem quad_eq (p n q r l : Nat) : quad ((p:Int)-n) ((q:Int)-r) l = -((quF p n q r l : Nat) : Int) := by
  unfold quF quG
  rw [pick_ble]
  show _ = -(((if (r-q)*10000+(1-(p-n)) ≤ 2*((p-n)*l) then ((r-q)*(r-q)*25000000+((p-n)-1))/(p-n)
    else (n*(l*l)+r*(l*10000))-(p*(l*l)+q*(l*10000)) : Nat)) : Int)
  unfold quad
  by_cases ha : n < p
  · obtain ⟨a,rfl⟩ : ∃ a, p = n+(a+1) := ⟨p-n-1,by omega⟩
    rw [show n+(a+1)-n = a+1 by omega,show (((n+(a+1) : Nat) : Int)-n) = ((a+1 : Nat) : Int) by push_cast; ring]
    by_cases hb : r ≤ q
    · rw [if_neg (by omega),Nat.sub_eq_zero_of_le hb]
      have e : (0:Int) ≤ ((a+1 : Nat) : Int)*(l:Int)^2+((q:Int)-r)*l*10000 := by
        have : (0:Int) ≤ (q:Int)-r := by omega
        positivity
      rw [min_eq_left e]
      have z : (if 0*10000+(1-(a+1)) ≤ 2*((a+1)*l) then (0*0*25000000+(a+1-1))/(a+1)
        else n*(l*l)+r*(l*10000)-((n+(a+1))*(l*l)+q*(l*10000))) = 0 := by
        rw [if_pos (by omega)]; exact Nat.div_eq_of_lt (by omega)
      rw [z]; rfl
    · obtain ⟨b,rfl⟩ : ∃ b, r = q+(b+1) := ⟨r-q-1,by omega⟩
      rw [show q+(b+1)-q = b+1 by omega,show ((q:Int)-((q+(b+1) : Nat) : Int)) = -((b+1 : Nat) : Int) by push_cast; ring]
      have key : (0 < ((a+1 : Nat) : Int) ∧ -((b+1 : Nat) : Int) < 0 ∧ - -((b+1 : Nat) : Int)*10000 ≤ 2*((a+1 : Nat) : Int)*l) ↔
          (b+1)*10000+(1-(a+1)) ≤ 2*((a+1)*l) := by
        rw [neg_neg]
        constructor
        · rintro ⟨_,_,h⟩
          have h' : (((b+1)*10000 : Nat) : Int) ≤ ((2*((a+1)*l) : Nat) : Int) := by push_cast at h ⊢; linarith
          have := Int.ofNat_le.mp h'; omega
        · intro h
          refine ⟨by omega,by omega,?_⟩
          have h' : (((b+1)*10000 : Nat) : Int) ≤ ((2*((a+1)*l) : Nat) : Int) := by exact_mod_cast (by omega : (b+1)*10000 ≤ 2*((a+1)*l))
          push_cast at h' ⊢; linarith
      by_cases h : (b+1)*10000+(1-(a+1)) ≤ 2*((a+1)*l)
      · rw [if_pos (key.mpr h),if_pos h,show a+1-1 = a by omega]
        generalize hc : (b+1)*(b+1)*25000000 = N
        have hN : (((b+1 : Nat) : Int))^2*100000000 = 4*(N:Int) := by rw [← hc]; push_cast; ring
        have d1 := Nat.div_mul_le_self (N+a) (a+1)
        have d2 := Nat.lt_div_mul_add (a:=N+a) (b:=a+1) (by omega)
        generalize (N+a)/(a+1) = Q at d1 d2 ⊢
        have d1' : (Q:Int)*(a+1) ≤ N+a := by exact_mod_cast d1
        have d2' : (N:Int)+a < Q*(a+1)+(a+1) := by exact_mod_cast d2
        rw [show -(-((b+1 : Nat) : Int))^2*100000000 = -(4*(N:Int)) by rw [← hN]; ring]
        refine le_antisymm ?_ ?_
        · refine Int.lt_add_one_iff.mp (Int.ediv_lt_of_lt_mul (by push_cast; positivity) ?_)
          push_cast; nlinarith
        · refine Int.le_ediv_of_mul_le (by push_cast; positivity) ?_
          push_cast; nlinarith
      · rw [if_neg (fun k => h (key.mp k)),if_neg h,sub_cast]
        have e : ((n*(l*l)+(q+(b+1))*(l*10000) : Nat) : Int)-(((n+(a+1))*(l*l)+q*(l*10000) : Nat) : Int) = -((((a+1 : Nat) : Int))*(l:Int)^2+(-((b+1 : Nat) : Int))*l*10000) := by push_cast; ring
        rw [e]
        generalize (((a+1 : Nat) : Int))*(l:Int)^2+(-((b+1 : Nat) : Int))*l*10000 = w
        omega
  · have hp : p ≤ n := by omega
    rw [if_neg (by omega),Nat.sub_eq_zero_of_le hp,if_neg (by omega),sub_cast]
    have e : ((n*(l*l)+r*(l*10000) : Nat) : Int)-((p*(l*l)+q*(l*10000) : Nat) : Int) = -((((p:Int)-n)*(l:Int)^2+((q:Int)-r)*l*10000)) := by push_cast; ring
    rw [e]
    generalize ((p:Int)-n)*(l:Int)^2+((q:Int)-r)*l*10000 = w
    omega
/-! ### The bounds of one knot -/
section Knot
variable {x j : Nat} {s z : Int}
theorem s_eq (hs : s = ((x:Int)-280-j)*25) : s = 25*(((x-(280+j) : Nat) : Int)-((280+j-x : Nat) : Int)) := by omega
theorem s_abs (hs : s = ((x:Int)-280-j)*25) : (s.natAbs : Int) = 25*(ab (280+j) x : Nat) := by have := ab_abs (280+j) x; omega
theorem z_abs (hz : z = ((x:Int)-280)*25) : (z.natAbs : Int) = 25*(ab 280 x : Nat) := by have := ab_abs 280 x; omega
theorem s_sq (hs : s = ((x:Int)-280-j)*25) : s^2 = ((s2 (280+j) x : Nat) : Int) := by
  rw [show s2 (280+j) x = 625*(ab (280+j) x*ab (280+j) x) from rfl,← Int.natAbs_sq,s_abs hs]; push_cast; ring
theorem m_cast (hs : s = ((x:Int)-280-j)*25) : (s.natAbs : Int)+50 = (mF (280+j) x : Nat) := by
  rw [s_abs hs,show mF (280+j) x = 25*ab (280+j) x+50 from rfl]; push_cast; ring
theorem n_cast (hz : z = ((x:Int)-280)*25) : (z.natAbs : Int)+25 = (nF x : Nat) := by
  rw [z_abs hz,show nF x = 25*ab 280 x+25 from rfl]; push_cast; ring
theorem a2_cast (m : Nat) : a2 (m:Int) = (a2F m : Nat) := by
  rw [show a2F m = m*m+1000000 from rfl]; unfold a2; push_cast; ring
theorem a3_cast (m : Nat) : a3 (m:Int) = (a3F m : Nat) := by
  rw [show a3F m = m*(m*m+3000000) from rfl]; unfold a3; push_cast; ring
theorem a4_cast (m : Nat) : a4 (m:Int) = (a4F m : Nat) := by
  rw [show a4F m = (m*m)*(m*m)+3000000000000 from rfl]; unfold a4; push_cast; ring
theorem two_cast (J k u x : Nat) : dTwo k u (mF J x : Nat) (nF x : Nat) = (dTwoF J k u x : Nat) := by
  rw [show dTwoF J k u x = 1000000000*(400*k+4000*u)+2000000*(mF J x*(k*1000+3*(u*nF x)))+a2F (mF J x)*((k*1000+u*nF x)*nF x) from rfl]
  unfold dTwo; rw [a2_cast]; unfold y2 y1 y0; push_cast; ring
theorem three_cast (J k u x : Nat) : dThree k u (mF J x : Nat) (nF x : Nat) = (dThreeF J k u x : Nat) := by
  rw [show dThreeF J k u x = 1200000000000000*u+3000000000*(mF J x*(400*k+4000*u))+3000000*(a2F (mF J x)*(k*1000+3*(u*nF x)))+a3F (mF J x)*((k*1000+u*nF x)*nF x) from rfl]
  unfold dThree; rw [a2_cast,a3_cast]; unfold y3 y2 y1 y0; push_cast; ring
/-- outside the patch both numbers vanish; inside, the knot is on the left within 5000 -/
def Flag (k u x : Nat) : Prop := (k = 0 ∧ u = 0) ∨ (80 ≤ x ∧ x ≤ 280)
theorem p0_cast {k u : Nat} (hf : Flag k u x) (hz : z = ((x:Int)-280)*25) : p0 k u z = (p0F k u x : Nat) := by
  rw [show p0F k u x = (25*ab 280 x)*((5000-25*ab 280 x)*(1000*k+u*(25*ab 280 x))) from rfl]
  unfold p0
  rcases hf with ⟨rfl,rfl⟩ | ⟨h,h'⟩
  · push_cast; ring
  · have e : z = -(25*(ab 280 x : Nat) : Int) := by have := z_abs hz; omega
    have l : 25*ab 280 x ≤ 5000 := by have := ab_abs 280 x; omega
    rw [e]; push_cast [Nat.cast_sub l]; ring
theorem p1_cast {k u : Nat} (hf : Flag k u x) (hz : z = ((x:Int)-280)*25) :
    p1 k u z = (((50000*k+1875*(u*ab 280 x))*ab 280 x : Nat) : Int)-((5000000*k+250000*(u*ab 280 x) : Nat) : Int) := by
  unfold p1
  rcases hf with ⟨rfl,rfl⟩ | ⟨h,h'⟩
  · push_cast; ring
  · have e : z = -(25*(ab 280 x : Nat) : Int) := by have := z_abs hz; omega
    rw [e]; push_cast; ring
theorem polyA_cast {k u : Nat} (hf : Flag k u x) (hs : s = ((x:Int)-280-j)*25) (hz : z = ((x:Int)-280)*25) :
    polyA s k u z = ((xP (280+j) x : Nat) : Int)-((xN (280+j) k u x : Nat) : Int) := by
  have h2 := s_sq hs
  unfold polyA
  simp only [m_cast hs,n_cast hz,a4_cast,two_cast,p0_cast hf hz]
  rw [show xP (280+j) x = 16000000000000000*s2 (280+j) x from rfl,
    show xN (280+j) k u x = 16000000000000000000000+6400000000*p0F k u x+(5000000*a4F (mF (280+j) x)+5000*dTwoF (280+j) k u x) from rfl]
  push_cast
  linear_combination 16000000000000000*h2
theorem right_cast {t : Nat} {g : Int} (hs : s = ((x:Int)-280-j)*25) (hz : z = ((x:Int)-280)*25) :
    polyB s t 1 0 0 z g = ((yP (280+j) t x : Nat) : Int)-((yN (280+j) t x+rest (280+j) x : Nat) : Int) := by
  have h2 := s_sq hs
  have h1 := s_eq hs
  unfold polyB
  simp only [m_cast hs,n_cast hz,a4_cast,a3_cast]
  rw [show yP (280+j) t x = 32000000000000*(50000000*(280+j-x)+1000000*t) from rfl,
    show yN (280+j) t x = 32000000000000*(50000000*(x-(280+j))+t*s2 (280+j) x) from rfl,
    show rest (280+j) x = 30000000000*a3F (mF (280+j) x)+6000000*a4F (mF (280+j) x) from rfl]
  have t2 : dTwo 0 0 ((mF (280+j) x : Nat) : Int) ((nF x : Nat) : Int) = 0 := by unfold dTwo y0 y1 y2; ring
  have t3 : dThree 0 0 ((mF (280+j) x : Nat) : Int) ((nF x : Nat) : Int) = 0 := by unfold dThree y0 y1 y2 y3; ring
  rw [t2,t3]
  unfold p1 p0
  push_cast
  linear_combination (-32000000000000*(t:Int))*h2-64000000000000000000*h1
theorem left_cast {k u t g : Nat} (hf : Flag k u x) (hs : s = ((x:Int)-280-j)*25) (hz : z = ((x:Int)-280)*25) :
    polyB s t (-1) k u z g = ((zP (280+j) t g k u x : Nat) : Int)-((zN (280+j) t g k u x : Nat) : Int) := by
  have h2 := s_sq hs
  have h1 := s_eq hs
  unfold polyB
  simp only [m_cast hs,n_cast hz,a4_cast,a3_cast,two_cast,three_cast,p0_cast hf hz,p1_cast hf hz]
  rw [show zP (280+j) t g k u x = 32000000000000*(50000000*(x-(280+j))+t*s2 (280+j) x)+6400000000000*(5000000*k+250000*(u*ab 280 x))+6400000*((25*(x-(280+j))+g)*p0F k u x) from rfl,
    show zN (280+j) t g k u x = 32000000000000*(50000000*(280+j-x)+1000000*t)+6400000000000*((50000*k+1875*(u*ab 280 x))*ab 280 x)+6400000*((25*(280+j-x))*p0F k u x)+
      (30000000000*a3F (mF (280+j) x)+6000000*a4F (mF (280+j) x)+5*(dThreeF (280+j) k u x+g*dTwoF (280+j) k u x)) from rfl]
  push_cast
  linear_combination (32000000000000*(t:Int))*h2+(64000000000000000000+6400000*((p0F k u x : Nat) : Int))*h1
variable {h : Int}
theorem baseA_cast (hz : z = ((x:Int)-280)*25) :
    baseA h z = ((aP h.toNat (-h).toNat x : Nat) : Int)-((aN h.toNat (-h).toNat x : Nat) : Int) := by
  unfold baseA
  rw [n_cast hz,a3_cast]
  rw [show aP h.toNat (-h).toNat x = 800000000000000000*(h.toNat*(x-280)+(-h).toNat*(280-x)) from rfl,
    show aN h.toNat (-h).toNat x = 800000000000000000*(h.toNat*(280-x)+(-h).toNat*(x-280))+5000000*((h.toNat+(-h).toNat)*a3F (nF x)) from rfl]
  have e₁ : h = (h.toNat:Int)-(-h).toNat := by omega
  have e₂ : (h.natAbs:Int) = (h.toNat:Int)+(-h).toNat := by omega
  have e₃ : z = 25*(((x-280 : Nat) : Int)-((280-x : Nat) : Int)) := by omega
  rw [e₂,e₃]
  push_cast
  linear_combination (800000000000000000*(((x-280 : Nat) : Int)-((280-x : Nat) : Int)))*e₁
theorem baseB_right (hz : z = ((x:Int)-280)*25) :
    baseB 1 h z = ((64000000000000000000*(-h).toNat : Nat) : Int)-((64000000000000000000*h.toNat+bR h.toNat (-h).toNat x : Nat) : Int) := by
  unfold baseB
  rw [n_cast hz,a2_cast,show bR h.toNat (-h).toNat x = 10000000000*((h.toNat+(-h).toNat)*a2F (nF x)) from rfl]
  have e₁ : h = (h.toNat:Int)-(-h).toNat := by omega
  have e₂ : (h.natAbs:Int) = (h.toNat:Int)+(-h).toNat := by omega
  rw [e₂]
  push_cast
  linear_combination (-64000000000000000000)*e₁
theorem baseB_left (hz : z = ((x:Int)-280)*25) :
    baseB (-1) h z = ((64000000000000000000*h.toNat : Nat) : Int)-((64000000000000000000*(-h).toNat+bR h.toNat (-h).toNat x : Nat) : Int) := by
  unfold baseB
  rw [n_cast hz,a2_cast,show bR h.toNat (-h).toNat x = 10000000000*((h.toNat+(-h).toNat)*a2F (nF x)) from rfl]
  have e₁ : h = (h.toNat:Int)-(-h).toNat := by omega
  have e₂ : (h.natAbs:Int) = (h.toNat:Int)+(-h).toNat := by omega
  rw [e₂]
  push_cast
  linear_combination 64000000000000000000*e₁
end Knot
theorem weigh_pdf {i : Int} {n p q : Nat} {c : Int} (hi : i.natAbs = n) (hn : n < 300) (hc : c = (p:Int)-q) :
    weigh (downPdf i) (upPdf i) c = ((dg D n*(p-q) : Nat) : Int)-((dg U n*(q-p) : Nat) : Int) := by
  rw [down_eq hi hn,up_eq hi hn]; exact weigh_eq (dig_le hn) hc
section Bound
variable {c : Tune} {g k u j y l : Nat} (hy : y ≤ 560) (hj : j ≤ 19)
include hy hj
theorem bound_right : bound c g ((y:Int)-280) j 1 0 0 l = -((quF (Ap (280+j) c.eta.toNat (-c.eta).toNat 0 0 y) (An (280+j) c.eta.toNat (-c.eta).toNat 0 0 y)
    (Bp (280+j) (25*j) c.eta.toNat (-c.eta).toNat y) (Bn (280+j) (25*j) c.eta.toNat (-c.eta).toNat y) l : Nat) : Int) := by
  have hm : ((y:Int)-280-j).natAbs = ab (280+j) y := by have := ab_abs (280+j) y; omega
  have hn : ((y:Int)-280).natAbs = ab 280 y := by have := ab_abs 280 y; omega
  have hm' : ab (280+j) y < 300 := by have := ab_abs (280+j) y; omega
  have hn' : ab 280 y < 300 := by have := ab_abs 280 y; omega
  have pA : polyA (((y:Int)-280-j)*25) 0 0 (((y:Int)-280)*25) = ((xP (280+j) y : Nat) : Int)-((xN (280+j) 0 0 y : Nat) : Int) :=
    polyA_cast (k:=0) (u:=0) (.inl ⟨rfl,rfl⟩) rfl rfl
  unfold bound
  simp only
  rw [weigh_pdf hm hm' pA,weigh_pdf hn hn' (baseA_cast rfl),
    show ((j:Int)*25) = ((25*j : Nat) : Int) by push_cast; ring,
    weigh_pdf hm hm' (right_cast rfl rfl),weigh_pdf hn hn' (baseB_right rfl),← quad_eq]
  congr 1
  · rw [show Ap (280+j) c.eta.toNat (-c.eta).toNat 0 0 y = dg D (ab (280+j) y)*(xP (280+j) y-xN (280+j) 0 0 y)+
        dg D (ab 280 y)*(aP c.eta.toNat (-c.eta).toNat y-aN c.eta.toNat (-c.eta).toNat y) from rfl,
      show An (280+j) c.eta.toNat (-c.eta).toNat 0 0 y = dg U (ab (280+j) y)*(xN (280+j) 0 0 y-xP (280+j) y)+
        dg U (ab 280 y)*(aN c.eta.toNat (-c.eta).toNat y-aP c.eta.toNat (-c.eta).toNat y) from rfl,Nat.cast_add,Nat.cast_add]
    ring
  · rw [show Bp (280+j) (25*j) c.eta.toNat (-c.eta).toNat y = dg D (ab (280+j) y)*(yP (280+j) (25*j) y-(yN (280+j) (25*j) y+rest (280+j) y))+
        dg D (ab 280 y)*(64000000000000000000*(-c.eta).toNat-(64000000000000000000*c.eta.toNat+bR c.eta.toNat (-c.eta).toNat y)) from rfl,
      show Bn (280+j) (25*j) c.eta.toNat (-c.eta).toNat y = dg U (ab (280+j) y)*(yN (280+j) (25*j) y+rest (280+j) y-yP (280+j) (25*j) y)+
        dg U (ab 280 y)*(64000000000000000000*c.eta.toNat+bR c.eta.toNat (-c.eta).toNat y-64000000000000000000*(-c.eta).toNat) from rfl,Nat.cast_add,Nat.cast_add]
    ring
theorem bound_left (hf : Flag k u y) : bound c g ((y:Int)-280) j (-1) k u l = -((quF (Ap (280+j) c.eta.toNat (-c.eta).toNat k u y) (An (280+j) c.eta.toNat (-c.eta).toNat k u y)
    (Cp (280+j) (25*j) g c.eta.toNat (-c.eta).toNat k u y) (Cn (280+j) (25*j) g c.eta.toNat (-c.eta).toNat k u y) l : Nat) : Int) := by
  have hm : ((y:Int)-280-j).natAbs = ab (280+j) y := by have := ab_abs (280+j) y; omega
  have hn : ((y:Int)-280).natAbs = ab 280 y := by have := ab_abs 280 y; omega
  have hm' : ab (280+j) y < 300 := by have := ab_abs (280+j) y; omega
  have hn' : ab 280 y < 300 := by have := ab_abs 280 y; omega
  unfold bound
  simp only
  rw [weigh_pdf hm hm' (polyA_cast hf rfl rfl),weigh_pdf hn hn' (baseA_cast rfl),
    show ((j:Int)*25) = ((25*j : Nat) : Int) by push_cast; ring,
    weigh_pdf hm hm' (left_cast hf rfl rfl),weigh_pdf hn hn' (baseB_left rfl),← quad_eq]
  congr 1
  · rw [show Ap (280+j) c.eta.toNat (-c.eta).toNat k u y = dg D (ab (280+j) y)*(xP (280+j) y-xN (280+j) k u y)+
        dg D (ab 280 y)*(aP c.eta.toNat (-c.eta).toNat y-aN c.eta.toNat (-c.eta).toNat y) from rfl,
      show An (280+j) c.eta.toNat (-c.eta).toNat k u y = dg U (ab (280+j) y)*(xN (280+j) k u y-xP (280+j) y)+
        dg U (ab 280 y)*(aN c.eta.toNat (-c.eta).toNat y-aP c.eta.toNat (-c.eta).toNat y) from rfl,Nat.cast_add,Nat.cast_add]
    ring
  · rw [show Cp (280+j) (25*j) g c.eta.toNat (-c.eta).toNat k u y = dg D (ab (280+j) y)*(zP (280+j) (25*j) g k u y-zN (280+j) (25*j) g k u y)+
        dg D (ab 280 y)*(64000000000000000000*c.eta.toNat-(64000000000000000000*(-c.eta).toNat+bR c.eta.toNat (-c.eta).toNat y)) from rfl,
      show Cn (280+j) (25*j) g c.eta.toNat (-c.eta).toNat k u y = dg U (ab (280+j) y)*(zN (280+j) (25*j) g k u y-zP (280+j) (25*j) g k u y)+
        dg U (ab 280 y)*(64000000000000000000*(-c.eta).toNat+bR c.eta.toNat (-c.eta).toNat y-64000000000000000000*c.eta.toNat) from rfl,Nat.cast_add,Nat.cast_add]
    ring
end Bound
/-! ### Cells and the sum -/
theorem knot_eq {b : Region} {c : Tune} {H W j k u y x : Nat} {i : Int} (hb : 0 ≤ b.jump) (hy : y ≤ 560) (hj : j ≤ 19) (hf : Flag k u y)
    (hk : (if patch i then c.k else 0) = (k:Int)) (hu : (if patch i then c.u else 0) = (u:Int)) :
    knotCost b c i j ((y:Int)-280) (dg H x : Nat) (dg W x : Nat) =
      -((knot H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u y x : Nat) : Int) := by
  unfold knotCost
  rw [hk,hu,show b.jump = (b.jump.toNat : Int) by omega,bound_right hy hj,bound_left hy hj hf]
  rw [show ((b.jump.toNat : Int)).toNat = b.jump.toNat by omega]
  unfold knot
  rw [mx_eq,Nat.cast_max,min_neg_neg]
theorem cell_eq {A : List Int} {b : Region} {c : Tune} {H W j k u x : Nat} (hb : 0 ≤ b.jump) (hj : j ≤ 19) (hx : x < 560)
    (hH : leadOK A H = true) (hW : rearOK b.jump b.q W = true)
    (h : ((80 ≤ x ∧ x < 280) ∧ (k:Int) = c.k ∧ (u:Int) = c.u) ∨ (¬(80 ≤ x ∧ x < 280) ∧ k = 0 ∧ u = 0)) :
    area A b c j x = -((cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u x : Nat) : Int) := by
  have e₁ : lead A ((x:Int)-280) = (dg H x : Int) := of_decide_eq_true (of_range hH hx)
  have e₂ : rear b ((x:Int)-280) = (dg W x : Int) := of_decide_eq_true (of_range hW hx)
  have hk : (if patch ((x:Int)-280) then c.k else 0) = (k:Int) := by
    unfold patch
    rcases h with ⟨h,e,_⟩ | ⟨h,e,_⟩
    · rw [if_pos (decide_eq_true (by omega)),e]
    · rw [if_neg (by rw [decide_eq_true_eq]; omega),e]; rfl
  have hu : (if patch ((x:Int)-280) then c.u else 0) = (u:Int) := by
    unfold patch
    rcases h with ⟨h,_,e⟩ | ⟨h,_,e⟩
    · rw [if_pos (decide_eq_true (by omega)),e]
    · rw [if_neg (by rw [decide_eq_true_eq]; omega),e]; rfl
  have f₁ : Flag k u x := by rcases h with ⟨h,_⟩ | ⟨_,h⟩; exacts [.inr (by omega),.inl h]
  have f₂ : Flag k u (x+1) := by rcases h with ⟨h,_⟩ | ⟨_,h⟩; exacts [.inr (by omega),.inl h]
  unfold area
  simp only [Int.ofNat_eq_natCast]
  rw [e₁,e₂,knot_eq hb (by omega) hj f₁ hk hu,show (x:Int)-280+1 = ((x+1 : Nat) : Int)-280 by push_cast; ring,knot_eq hb (by omega) hj f₂ hk hu]
  rw [show cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u x = knot H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u x x+
    knot H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u (x+1) x from rfl]
  push_cast; ring
theorem sum_eq {F : Nat → Int} {f : Nat → Nat} (a n : Nat) (h : ∀ x, a ≤ x → x < a+n → F x = -((f x : Nat) : Int)) :
    tile F a n = -((sum f a n : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ]
    unfold tile at ih ⊢
    rw [List.range_succ,List.map_append,List.sum_append,ih fun x p q => h x p (by omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [h _ (by omega) (by omega)]; push_cast; ring
/-- The fast test implies the old one. -/
theorem valid_of {A : List Int} {b : Region} {c : Tune} {j : Nat} {v : Int} {H W : Nat} (hH : leadOK A H = true)
    (hW : rearOK b.jump b.q W = true) (h : test H W b c j v = true) : valid A b c j v = true := by
  unfold test at h
  rw [force_eq,decide_eq_true_eq] at h
  obtain ⟨hb,h₁,h₂,hk,hu,hj,h⟩ := h
  refine end_tile (y:=-((total H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat c.k.toNat c.u.toNat : Nat) : Int)) ?_
    (decide_eq_true ⟨h₁,h₂,hk,hu,h⟩)
  rw [show (560:Nat) = 80+200+280 from rfl,← split_tile,← split_tile]
  rw [show total H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat c.k.toNat c.u.toNat =
    sum (cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat 0 0) 0 80+
    sum (cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat c.k.toNat c.u.toNat) 80 200+
    sum (cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat 0 0) 280 280 from rfl]
  rw [sum_eq 0 80 fun x p q => cell_eq (k:=0) (u:=0) hb hj (by omega) hH hW (.inr ⟨by omega,rfl,rfl⟩),
    sum_eq 80 200 fun x p q => cell_eq (k:=c.k.toNat) (u:=c.u.toNat) hb hj (by omega) hH hW (.inl ⟨by omega,by omega,by omega⟩),
    sum_eq (80+200) 280 fun x p q => cell_eq (k:=0) (u:=0) hb hj (by omega) hH hW (.inr ⟨by omega,rfl,rfl⟩)]
  push_cast; ring
/-- the statement for the packed table -/
theorem rear_any {g q a d : Int} {W : Nat} (h : rearOK g q W = true) : rearOK (Region.mk g q a d).jump (Region.mk g q a d).q W = true := h
end BW.Width
end
end

/- Source module: BWWidthTab -/
@[expose] public section

/-! packed tables of BWWidth; generated by gen in b-width -/
namespace BW.Width
open Wits.Gaussian.Local.Low.Incoming
set_option maxRecDepth 48000
set_option exponentiation.threshold 100000
def g219 : List Int := [3769, 3794, 3819, 3844, 3870, 3897, 3924, 3951, 3979, 4007, 4036, 4066, 4096, 4127, 4158, 4190, 4222, 4256, 4290, 4325, 4360, 4397, 4434, 4472, 4511, 4551, 4592, 4634, 4677, 4721, 4767, 4814, 4861, 4910, 4961, 5013, 5066, 5122, 5178, 5237, 5297, 5359, 5423, 5489, 5557, 5627, 5700, 5775, 5852, 5933, 6015, 6103, 6197, 6298, 6405, 6516, 6632, 6752, 6877, 7007, 7143, 7286, 7437, 7595, 7762, 7940, 8128, 8327, 8539, 8766, 9007, 9265, 9540, 9835, 10151, 10491, 10855, 11246, 11667, 12120, 12593, 13078, 13575, 14085, 14607, 15140, 15685, 16239, 16804, 17377, 17960, 18550, 19147, 19751, 20360, 20974, 21591, 22212, 22835, 23459, 24087, 24719, 25356, 25996, 26640, 27286, 27935, 28586, 29239, 29894, 30549, 31206, 31863, 32520, 33178, 33836, 34494, 35151, 35808, 36464, 37119, 37773, 38426, 39078, 39729, 40379, 41027, 41674, 42319]
def Hg219 : Nat := (Nat.add (Nat.add 0xeb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb9 (Nat.shiftLeft 0xf8b00000f6f00000f5400000f3900000f1e00000f0400000eeb00000ed200000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb900000eb9 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb140000a54f0000a2ca0000a04300009dbb00009b31000098a60000961a0000938d000090ff00008e7000008be00000894f000086be0000842c0000819a00007f0800007c77000079e600007755000074c60000723700006faa00006d1f00006a96000068100000658c0000630c0000608f00005e1700005ba300005933000056c400005457000051ee00004f8800004d2700004acb0000487600004628000043e1000041a400003f6f00003d4500003b240000390f0000370500003507000033160000313100002f5800002d9300002bee00002a67000028fb000027a70000266b00002544000024310000232f0000223e0000215b0000208700001fc000001f0400001e5200001dab00001d0d00001c7600001be700001b5f00001add00001a60000019e800001974000019050000189a00001835000017d70000177f0000172d000016dc0000168f00001644000015fb000015b5000015710000152f000014ef000014b1000014750000143a00001402000013ca00001395000013610000132e000012fd000012ce0000129f00001271000012450000121a000011f0000011c70000119f00001178000011520000112d00001108000010e5000010c2000010a00000107e0000105e0000103e0000101f0000100000000fe200000fc400000fa7 (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg219_ok : leadOK g219 Hg219 = true := by decide +kernel
def g225 : List Int := [3647, 3670, 3693, 3716, 3740, 3764, 3789, 3814, 3840, 3866, 3892, 3919, 3946, 3974, 4002, 4031, 4060, 4090, 4121, 4151, 4183, 4216, 4249, 4282, 4317, 4352, 4388, 4425, 4463, 4501, 4541, 4581, 4622, 4665, 4708, 4753, 4799, 4846, 4895, 4944, 4996, 5048, 5103, 5158, 5216, 5275, 5336, 5399, 5464, 5531, 5600, 5672, 5746, 5822, 5902, 5984, 6070, 6163, 6261, 6363, 6469, 6579, 6694, 6813, 6939, 7071, 7210, 7357, 7512, 7676, 7850, 8035, 8231, 8441, 8664, 8902, 9158, 9430, 9722, 10036, 10371, 10732, 11120, 11537, 11985, 12467, 12969, 13484, 14013, 14554, 15107, 15673, 16250, 16837, 17435, 18042, 18658, 19281, 19912, 20549, 21192, 21839, 22490, 23146, 23808, 24474, 25145, 25819, 26497, 27178, 27861, 28546, 29232, 29920, 30608, 31297, 31987, 32676, 33364, 34052, 34740, 35426, 36111, 36795, 37477, 38157, 38836, 39514, 40189]
def Hg225 : Nat := (Nat.add (Nat.add 0xe3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f (Nat.shiftLeft 0xf0000000ee600000ecd00000eb400000e9c00000e8400000e6d00000e5600000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f00000e3f 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb1400009cfd00009a5a000097b40000950d0000926500008fbb00008d0f00008a62000087b4000085040000825400007fa400007cf300007a4100007790000074e00000723000006f8200006cd500006a2a00006781000064db0000623900005f9a00005d0000005a6a000057da0000554f000052c80000504500004dc800004b51000048e20000467a0000441b000041c500003f7a00003d3900003b03000038da000036bd000034ac000032a9000030b300002ed100002d1100002b70000029ec0000288300002734000025fa000024d6000023c6000022c6000021d8000020f90000202700001f6300001eaa00001dfc00001d5800001cbd00001c2a00001b9f00001b1b00001a9d00001a26000019b300001945000018db0000187500001813000017b6000017600000170e000016be0000167200001628000015e00000159b0000155800001517000014d80000149b0000146000001426000013ef000013b800001384000013500000131f000012ee000012bf0000129100001264000012390000120e000011e5000011bd000011950000116f000011490000112400001100000010dd000010ba000010990000107800001057000010370000101900000ffa00000fdc00000fbf00000fa200000f8600000f6a00000f4f00000f3400000f1a (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg225_ok : leadOK g225 Hg225 = true := by decide +kernel
def g235 : List Int := [3463, 3484, 3505, 3526, 3547, 3569, 3591, 3613, 3636, 3659, 3682, 3706, 3730, 3754, 3778, 3803, 3829, 3855, 3881, 3908, 3935, 3963, 3991, 4019, 4048, 4078, 4108, 4139, 4171, 4203, 4235, 4269, 4303, 4338, 4373, 4410, 4447, 4485, 4524, 4564, 4605, 4646, 4689, 4733, 4778, 4825, 4872, 4921, 4972, 5023, 5077, 5132, 5188, 5246, 5307, 5369, 5433, 5499, 5567, 5638, 5711, 5787, 5866, 5948, 6034, 6123, 6215, 6311, 6411, 6517, 6627, 6744, 6867, 6996, 7132, 7277, 7430, 7593, 7766, 7950, 8146, 8355, 8578, 8816, 9071, 9344, 9636, 9950, 10288, 10650, 11040, 11459, 11910, 12396, 12918, 13466, 14029, 14608, 15200, 15806, 16426, 17058, 17702, 18357, 19023, 19699, 20384, 21077, 21778, 22486, 23201, 23922, 24648, 25378, 26112, 26848, 27588, 28329, 29071, 29814, 30557, 31299, 32042, 32783, 33522, 34260, 34997, 35731, 36463]
def Hg235 : Nat := (Nat.add (Nat.add 0xd8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d87 (Nat.shiftLeft 0xe3400000e1d00000e0700000df100000ddb00000dc600000db100000d9c00000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d8700000d87 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb1400008e6f00008b93000088b5000085d4000082f20000800f00007d2a00007a430000775d000074760000718f00006ea900006bc4000068e000006600000063220000604800005d7200005aa1000057d6000055120000525500004fa000004cf300004a4f000047b500004526000042a20000402a00003dbe00003b6000003910000036cd0000349a000032760000306c00002e8600002cc300002b200000299a00002830000026de000025a4000024800000236f0000227000002182000020a300001fd200001f0e00001e5600001da900001d0600001c6d00001bdc00001b5400001ad300001a58000019e3000019750000190b000018a700001847000017eb000017920000173c000016ea0000169b0000164f00001606000015bf0000157b00001539000014f9000014bb0000147e000014440000140c000013d50000139f0000136c0000133900001308000012d9000012aa0000127d0000125100001226000011fd000011d4000011ac000011850000115f0000113a00001115000010f2000010cf000010ad0000108b0000106b0000104b0000102b0000100c00000fee00000fd000000fb300000f9700000f7b00000f5f00000f4400000f2900000f0f00000ef500000edb00000ec200000eaa00000e9200000e7a00000e6200000e4b (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg235_ok : leadOK g235 Hg235 = true := by decide +kernel
def g246 : List Int := [3283, 3302, 3321, 3340, 3359, 3379, 3399, 3418, 3439, 3459, 3480, 3501, 3522, 3544, 3566, 3588, 3611, 3633, 3657, 3680, 3704, 3728, 3752, 3777, 3802, 3828, 3854, 3880, 3907, 3934, 3962, 3990, 4019, 4048, 4078, 4108, 4139, 4171, 4203, 4236, 4269, 4303, 4338, 4374, 4410, 4447, 4485, 4524, 4564, 4605, 4647, 4690, 4734, 4779, 4826, 4874, 4923, 4973, 5026, 5079, 5135, 5192, 5250, 5311, 5374, 5439, 5506, 5575, 5647, 5721, 5799, 5879, 5962, 6049, 6141, 6237, 6339, 6445, 6558, 6676, 6802, 6934, 7076, 7225, 7384, 7553, 7733, 7926, 8131, 8350, 8585, 8837, 9107, 9397, 9708, 10044, 10405, 10794, 11214, 11667, 12155, 12682, 13249, 13849, 14467, 15101, 15752, 16418, 17100, 17795, 18504, 19226, 19959, 20702, 21455, 22217, 22986, 23762, 24544, 25331, 26121, 26914, 27709, 28506, 29303, 30101, 30897, 31693, 32486]
def Hg246 : Nat := (Nat.add (Nat.add 0xcd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd3 (Nat.shiftLeft 0xd6f00000d5a00000d4700000d3300000d1f00000d0c00000cf900000ce600000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd300000cd3 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb1400007ee600007bcd000078b1000075950000727700006f5a00006c3d0000692200006609000062f300005fe000005cd2000059ca000056c9000053cf000050de00004df700004b1a0000484800004583000042cc0000402200003d8800003afd0000388300003619000033c10000318a00002f7b00002d9300002bce00002a2a000028a50000273c000025ec000024b50000239300002285000021890000209e00001fc300001ef600001e3500001d8100001cd800001c3900001ba400001b1600001a9200001a140000199e0000192d000018c30000185d000017fd000017a10000174a000016f7000016a7000016590000160f000015c7000015820000153f000014fe000014bf00001482000014480000140f000013d7000013a20000136d0000133b0000130a000012da000012ab0000127e0000125200001227000011fd000011d4000011ac000011850000115f0000113a00001116000010f2000010cf000010ad0000108c0000106b0000104b0000102b0000100c00000fee00000fd000000fb300000f9600000f7a00000f5e00000f4300000f2800000f0e00000ef400000eda00000ec100000ea800000e9000000e7800000e6000000e4900000e3100000e1b00000e0400000dee00000dd800000dc200000dad00000d9800000d83 (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg246_ok : leadOK g246 Hg246 = true := by decide +kernel
def g115 : List Int := [3091, 3108, 3126, 3144, 3163, 3182, 3201, 3220, 3240, 3260, 3281, 3302, 3323, 3344, 3366, 3389, 3412, 3436, 3460, 3484, 3509, 3535, 3561, 3588, 3615, 3644, 3672, 3702, 3732, 3763, 3795, 3828, 3862, 3896, 3932, 3969, 4006, 4045, 4085, 4126, 4169, 4212, 4258, 4304, 4353, 4403, 4455, 4511, 4572, 4638, 4710, 4789, 4874, 4967, 5068, 5177, 5291, 5410, 5536, 5668, 5806, 5952, 6105, 6266, 6435, 6612, 6802, 7005, 7221, 7454, 7703, 7972, 8263, 8578, 8920, 9291, 9695, 10133, 10606, 11099, 11607, 12131, 12669, 13222, 13789, 14368, 14959, 15561, 16173, 16794, 17421, 18055, 18694, 19336, 19979, 20623, 21266, 21906, 22543, 23173, 23802, 24436, 25075, 25717, 26363, 27011, 27662, 28316, 28972, 29629, 30287, 30947, 31607, 32268, 32928, 33589, 34250, 34910, 35570, 36229, 36887, 37545, 38201, 38856, 39510, 40162, 40814, 41463, 42112]
def Hg115 : Nat := (Nat.add (Nat.add 0xc1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c13 (Nat.shiftLeft 0xca800000c9400000c8100000c6e00000c5b00000c4800000c3600000c2400000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c1300000c13 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb140000a4800000a1f700009f6e00009ce200009a56000097c800009539000092a90000901700008d8500008af20000885e000085ca00008335000080a000007e0c00007b77000078e30000764f000073bd0000712c00006e9c00006c0e00006983000066fb00006475000061f300005f7400005cfa00005a850000580f00005592000053120000508f00004e0b00004b8800004906000046870000440d0000419a00003f2d00003cc900003a6f00003820000035dd000033a60000317d00002f6300002d5700002b5b0000296e00002795000025df0000244b000022d8000021820000204700001f2400001e1700001d1e00001c3500001b5d00001a92000019d4000019230000187a000017d900001740000016ae00001624000015a000001522000014ab00001439000013cc000013670000130a000012b5000012660000121e000011dc0000119f000011670000113300001101000010d0000010a200001074000010490000101e00000ff500000fcd00000fa600000f8100000f5c00000f3800000f1600000ef400000ed300000eb300000e9400000e7600000e5800000e3c00000e1f00000e0400000de900000dcf00000db500000d9c00000d8400000d6c00000d5400000d3d00000d2600000d1000000cfb00000ce600000cd100000cbc (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg115_ok : leadOK g115 Hg115 = true := by decide +kernel
def g125 : List Int := [2954, 2969, 2985, 3001, 3017, 3034, 3051, 3068, 3085, 3103, 3120, 3138, 3157, 3175, 3194, 3213, 3233, 3253, 3273, 3294, 3315, 3336, 3358, 3380, 3403, 3426, 3450, 3474, 3498, 3524, 3549, 3575, 3602, 3630, 3658, 3687, 3717, 3747, 3778, 3810, 3843, 3877, 3912, 3947, 3984, 4022, 4061, 4101, 4143, 4185, 4230, 4275, 4323, 4372, 4426, 4484, 4549, 4619, 4696, 4779, 4867, 4960, 5056, 5158, 5265, 5378, 5496, 5620, 5751, 5889, 6033, 6187, 6351, 6526, 6714, 6915, 7131, 7364, 7616, 7889, 8184, 8505, 8853, 9231, 9642, 10087, 10569, 11085, 11619, 12169, 12735, 13316, 13911, 14520, 15141, 15774, 16416, 17068, 17726, 18391, 19059, 19731, 20404, 21076, 21747, 22422, 23103, 23790, 24481, 25177, 25877, 26580, 27286, 27994, 28704, 29415, 30126, 30839, 31551, 32263, 32974, 33684, 34393, 35101, 35808, 36512, 37215, 37916, 38615]
def Hg125 : Nat := (Nat.add (Nat.add 0xb8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a (Nat.shiftLeft 0xc0d00000bfc00000beb00000bda00000bc900000bb900000ba900000b9900000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a00000b8a 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb14000096d70000941c0000915f00008ea000008be00000891d0000865900008394000080ce00007e0700007b3f00007877000075ae000072e70000702000006d5a00006a96000067d4000065150000625900005fa100005cee00005a3f00005796000054f30000525400004fb400004d1300004a73000047d70000453e000042ac0000402000003d9e00003b25000038b80000365700003404000031bf00002f8900002d6300002b4d0000294900002767000025aa0000240f000022950000213900001ff800001ed100001dc000001cc400001bdb00001b0300001a3a0000197e000018cf0000182b000017910000170100001677000015f400001578000015020000149100001426000013c00000136000001303000012ab000012580000120b000011c5000011840000114a00001114000010e3000010b300001086000010590000102f0000100500000fdd00000fb600000f9000000f6b00000f4800000f2500000f0300000ee200000ec200000ea300000e8500000e6700000e4a00000e2e00000e1200000df700000ddd00000dc400000daa00000d9200000d7a00000d6200000d4b00000d3400000d1e00000d0800000cf300000cde00000cc900000cb500000ca100000c8d00000c7a00000c6700000c5500000c4200000c3000000c1f (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg125_ok : leadOK g125 Hg125 = true := by decide +kernel
def g135 : List Int := [2832, 2846, 2860, 2875, 2889, 2905, 2920, 2935, 2950, 2966, 2982, 2998, 3014, 3031, 3047, 3064, 3082, 3099, 3117, 3135, 3153, 3172, 3190, 3210, 3229, 3249, 3269, 3289, 3310, 3332, 3353, 3375, 3398, 3421, 3444, 3468, 3492, 3517, 3542, 3568, 3595, 3622, 3650, 3679, 3708, 3738, 3769, 3800, 3833, 3866, 3900, 3936, 3972, 4009, 4048, 4088, 4128, 4171, 4215, 4263, 4315, 4372, 4435, 4501, 4571, 4644, 4721, 4801, 4885, 4974, 5067, 5164, 5267, 5375, 5488, 5608, 5734, 5869, 6014, 6167, 6332, 6509, 6700, 6905, 7126, 7366, 7625, 7906, 8211, 8543, 8903, 9294, 9718, 10179, 10676, 11213, 11774, 12353, 12949, 13561, 14189, 14830, 15485, 16151, 16828, 17513, 18206, 18905, 19608, 20317, 21035, 21762, 22496, 23238, 23985, 24738, 25494, 26255, 27018, 27784, 28551, 29318, 30086, 30854, 31621, 32387, 33151, 33913, 34673]
def Hg135 : Nat := (Nat.add (Nat.add 0xb1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b10 (Nat.shiftLeft 0xb8600000b7700000b6800000b5900000b4900000b3b00000b2c00000b1e00000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b1000000b10 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb1400008771000084790000817f00007e8300007b8500007886000075860000728600006f8700006c880000698a0000668f00006396000060a200005db100005ac6000057e0000055020000522b00004f5d00004c98000049d90000471e00004469000041bc00003f1700003c7d000039ee0000376d000034f9000032950000304100002dfe00002bcd000029b4000027c3000025f60000244e000022c70000215f0000201300001ee200001dc900001cc600001bd600001af900001a2c0000196d000018bc000018170000177e000016ed00001666000015e800001570000014ff000014930000142c000013cb0000136e00001315000012c10000127100001224000011db000011950000115300001114000010db000010a7000010770000104b0000102000000ff800000fd000000fa900000f8400000f6000000f3c00000f1a00000ef900000ed800000eb900000e9a00000e7c00000e5f00000e4200000e2600000e0b00000df000000dd600000dbd00000da400000d8c00000d7400000d5d00000d4600000d2f00000d1900000d0400000cee00000cd900000cc500000cb100000c9d00000c8a00000c7600000c6400000c5100000c3f00000c2d00000c1b00000c0a00000bf800000be700000bd700000bc600000bb600000ba600000b96 (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg135_ok : leadOK g135 Hg135 = true := by decide +kernel
def g146 : List Int := [2709, 2722, 2735, 2749, 2762, 2775, 2789, 2803, 2817, 2831, 2846, 2860, 2875, 2890, 2905, 2920, 2935, 2951, 2966, 2982, 2998, 3014, 3031, 3048, 3065, 3082, 3100, 3117, 3135, 3153, 3172, 3191, 3210, 3229, 3249, 3269, 3289, 3310, 3331, 3353, 3375, 3397, 3420, 3443, 3467, 3491, 3515, 3541, 3567, 3593, 3620, 3647, 3676, 3705, 3734, 3765, 3796, 3828, 3861, 3896, 3930, 3967, 4004, 4043, 4085, 4132, 4181, 4233, 4287, 4344, 4403, 4464, 4529, 4596, 4667, 4741, 4818, 4900, 4985, 5075, 5169, 5269, 5375, 5487, 5608, 5736, 5873, 6020, 6178, 6348, 6531, 6729, 6943, 7174, 7425, 7697, 7992, 8313, 8662, 9042, 9454, 9902, 10387, 10911, 11474, 12072, 12689, 13326, 13980, 14650, 15336, 16035, 16748, 17472, 18211, 18964, 19730, 20508, 21297, 22095, 22902, 23717, 24537, 25362, 26191, 27024, 27858, 28693, 29528]
def Hg146 : Nat := (Nat.add (Nat.add 0xa9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a95 (Nat.shiftLeft 0xb0100000af300000ae500000ad700000aca00000abd00000aaf00000aa200000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a9500000a95 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb14000073580000701500006cd2000069900000664f0000631200005fd900005ca5000059760000564f000053310000501c00004d1200004a1400004723000044400000416c00003ea300003be80000393a0000369c0000340e0000319100002f2800002cd200002a9f00002893000026ae000024ee00002352000021d60000207900001f3800001e1100001d0100001c0600001b1f00001a4900001983000018cc0000182200001784000016f100001668000015e80000156f000014ff0000149500001431000013d30000137900001324000012d2000012850000123b000011f4000011b10000117000001133000010f8000010bf00001089000010550000102400000ff500000fcb00000fa400000f7f00000f5a00000f3800000f1500000ef400000ed400000eb500000e9600000e7900000e5c00000e3f00000e2400000e0900000def00000dd500000dbb00000da300000d8b00000d7300000d5c00000d4500000d2f00000d1900000d0300000cee00000cd900000cc500000cb100000c9d00000c8a00000c7700000c6400000c5100000c3f00000c2d00000c1c00000c0a00000bf900000be800000bd700000bc600000bb600000ba600000b9600000b8700000b7700000b6800000b5900000b4a00000b3b00000b2c00000b1e00000b0f (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg146_ok : leadOK g146 Hg146 = true := by decide +kernel
def g20 : List Int := [4055, 4082, 4110, 4138, 4167, 4197, 4226, 4257, 4288, 4320, 4352, 4385, 4419, 4453, 4488, 4524, 4560, 4598, 4636, 4675, 4715, 4756, 4798, 4841, 4886, 4931, 4977, 5025, 5074, 5124, 5176, 5229, 5283, 5339, 5397, 5456, 5517, 5580, 5645, 5711, 5780, 5851, 5926, 6005, 6090, 6181, 6277, 6381, 6492, 6611, 6739, 6873, 7013, 7158, 7310, 7468, 7633, 7807, 7990, 8184, 8389, 8606, 8837, 9083, 9347, 9629, 9932, 10259, 10610, 10989, 11400, 11843, 12302, 12774, 13258, 13754, 14262, 14781, 15310, 15849, 16398, 16956, 17521, 18093, 18672, 19255, 19844, 20435, 21028, 21623, 22218, 22811, 23403, 23991, 24575, 25159, 25747, 26339, 26933, 27531, 28132, 28735, 29340, 29947, 30556, 31166, 31777, 32390, 33003, 33617, 34232, 34847, 35463, 36078, 36694, 37309, 37924, 38540, 39154, 39768, 40382, 40995, 41608, 42220, 42831, 43441, 44051, 44659, 45267]
def Hg20 : Nat := (Nat.add (Nat.add 0xfd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd7 (Nat.shiftLeft 0x10c0000010a10000108200001065000010470000102a0000100e00000ff200000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd700000fd7 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb140000b0d30000ae730000ac130000a9b10000a74f0000a4ec0000a2880000a02300009dbe00009b58000098f20000968c00009424000091bd00008f5600008cee00008a870000881f000085b800008351000080eb00007e8600007c21000079be0000775c000074fb0000729c0000703f00006de400006b8b00006935000066e3000064930000624700005fff00005db700005b6b0000591b000056ca000054770000522400004fd300004d8400004b37000048f0000046ad000044710000423c0000400e00003de900003bce000039bd000037b6000035ba000033ca000031e60000300e00002e4300002c8800002aed0000297200002813000026cc0000259d000024830000237b000022850000219e000020c500001ff800001f3600001e7f00001dd100001d2c00001c8e00001bf600001b6500001ad900001a53000019d30000195c000018ed0000188500001825000017ca0000177500001726000016db000016940000164f0000160d000015cc0000158d0000155000001515000014db000014a30000146d0000143800001404000013d2000013a1000013710000134300001316000012e9000012be000012940000126b000012430000121c000011f6000011d0000011ac0000118800001165000011430000112100001100000010e0 (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg20_ok : leadOK g20 Hg20 = true := by decide +kernel
def g12 : List Int := [3891, 3916, 3941, 3966, 3992, 4018, 4045, 4072, 4099, 4128, 4156, 4185, 4214, 4244, 4275, 4306, 4338, 4370, 4403, 4437, 4471, 4506, 4542, 4579, 4616, 4655, 4694, 4734, 4775, 4817, 4860, 4904, 4949, 4995, 5043, 5092, 5142, 5193, 5246, 5300, 5356, 5414, 5473, 5534, 5597, 5662, 5729, 5798, 5869, 5943, 6021, 6105, 6196, 6293, 6399, 6512, 6631, 6756, 6886, 7021, 7163, 7312, 7470, 7636, 7812, 7998, 8197, 8408, 8634, 8874, 9133, 9410, 9707, 10027, 10372, 10745, 11148, 11585, 12058, 12549, 13053, 13570, 14100, 14642, 15195, 15759, 16333, 16915, 17506, 18105, 18710, 19320, 19935, 20553, 21173, 21794, 22414, 23034, 23651, 24270, 24894, 25521, 26153, 26787, 27424, 28064, 28706, 29350, 29995, 30641, 31289, 31937, 32586, 33235, 33885, 34534, 35183, 35831, 36479, 37127, 37773, 38419, 39064, 39707, 40350, 40991, 41631, 42270, 42908]
def Hg12 : Nat := (Nat.add (Nat.add 0xf3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f33 (Nat.shiftLeft 0x100300000fe800000fcd00000fb200000f9800000f7e00000f6500000f4c00000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f3300000f33 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb140000a79c0000a51e0000a29f0000a01f00009d9e00009b1b00009898000096130000938d0000910700008e7f00008bf70000896f000086e60000845d000081d300007f4a00007cc100007a39000077b10000752b000072a60000702200006da000006b20000068a300006629000063b10000613e00005ece00005c63000059fa0000578e00005522000052b50000504900004ddf00004b7800004916000046b9000044620000421300003fcd00003d8f00003b5b000039320000371400003502000032fd0000310500002f1a00002d4100002b8c000029f9000028840000272b000025eb000024c2000023ad000022aa000021ba000020d80000200500001f3e00001e8400001dd400001d2e00001c9000001bfb00001b6d00001ae600001a64000019e700001970000018ff0000189500001834000017d90000178500001737000016ed000016a6000016610000161e000015dd0000159e0000156100001526000014ec000014b40000147e0000144900001416000013e4000013b3000013830000135500001328000012fc000012d1000012a70000127e000012560000122f00001208000011e3000011be0000119a00001177000011550000113300001112000010f2000010d2000010b30000109400001076000010590000103c00001020 (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg12_ok : leadOK g12 Hg12 = true := by decide +kernel
def g25 : List Int := [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102]
def Hg25 : Nat := (Nat.add (Nat.add 0xf8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f83 (Nat.shiftLeft 0x105f00001042000010250000100900000fed00000fd200000fb700000f9d00000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f8300000f83 4096)) (Nat.shiftLeft (Nat.add 0x3c8c00003c6cc0003c4d80003c2e40003c0f00003befc0003bd080003bb140000ac460000a9d80000a7680000a4f80000a2870000a01500009da100009b2d000098b800009643000093cd0000915600008edf00008c67000089ef00008777000084ff000082870000801000007d9900007b22000078ad00007639000073c60000715500006ee600006c7900006a0e000067a600006541000062e00000608200005e2900005bd00000597400005716000054b70000525900004ffb00004d9f00004b47000048f4000046a50000445d0000421d00003fe400003db400003b8e00003973000037620000355d000033630000317600002f9600002dc300002c0b00002a75000028fe000027a20000265f000025330000241c0000231800002224000021400000206a00001fa100001ee300001e3000001d8600001ce500001c4c00001bba00001b2e00001aa700001a26000019aa00001936000018c90000186500001807000017b00000175e00001712000016c9000016830000163e000015fc000015bc0000157d0000154100001506000014cd00001495000014600000142b000013f8000013c60000139500001366000013380000130b000012e0000012b50000128b000012630000123b00001214000011ee000011c9000011a4000011810000115e0000113c0000111a000010fa000010da000010ba0000109b0000107d (Nat.shiftLeft 0x4e2000004e00c0004de180004dc240004da300004d83c0004d6480004d4540004d2600004d06c0004ce780004cc840004ca900004c89c0004c6a80004c4b40004c2c00004c0cc0004bed80004bce40004baf00004b8fc0004b7080004b5140004b3200004b12c0004af380004ad440004ab500004a95c0004a7680004a5740004a3800004a18c00049f9800049da400049bb0000499bc000497c8000495d4000493e0000491ec00048ff800048e0400048c1000048a1c0004882800048634000484400004824c0004805800047e6400047c7000047a7c0004788800047694000474a0000472ac000470b800046ec400046cd000046adc000468e8000466f4000465000004630c0004611800045f2400045d3000045b3c0004594800045754000455600004536c0004517800044f8400044d9000044b9c000449a8000447b4000445c0000443cc000441d800043fe400043df000043bfc00043a0800043814000436200004342c000432380004304400042e5000042c5c00042a6800042874000426800004248c00042298000420a400041eb000041cbc00041ac8000418d4000416e0000414ec000412f80004110400040f1000040d1c00040b2800040934000407400004054c00040358000401640003ff700003fd7c0003fb880003f9940003f7a00003f5ac0003f3b80003f1c40003efd00003eddc0003ebe80003e9f40003e8000003e60c0003e4180003e2240003e0300003de3c0003dc480003da540003d8600003d66c0003d4780003d2840003d0900003ce9c0003cca80003cab4 4096)) 9216))
theorem Hg25_ok : leadOK g25 Hg25 = true := by decide +kernel
def W660 : Nat := (Nat.add (Nat.add 0x3e9f40003ebe80003eddc0003efd00003f1c40003f3b80003f5ac0003f7a00003f9940003fb880003fd7c0003ff7000040164000403580004054c000407400004093400040b2800040d1c00040f1000041104000412f8000414ec000416e0000418d400041ac800041cbc00041eb0000420a4000422980004248c000426800004287400042a6800042c5c00042e5000043044000432380004342c000436200004381400043a0800043bfc00043df000043fe4000441d8000443cc000445c0000447b4000449a800044b9c00044d9000044f84000451780004536c00045560000457540004594800045b3c00045d3000045f24000461180004630c00046500000466f4000468e800046adc00046cd000046ec4000470b8000472ac000474a0000476940004788800047a7c00047c7000047e64000480580004824c00048440000486340004882800048a1c00048c1000048e0400048ff8000491ec000493e0000495d4000497c8000499bc00049bb000049da400049f980004a18c0004a3800004a5740004a7680004a95c0004ab500004ad440004af380004b12c0004b3200004b5140004b7080004b8fc0004baf00004bce40004bed80004c0cc0004c2c00004c4b40004c6a80004c89c0004ca900004cc840004ce780004d06c0004d2600004d4540004d6480004d83c0004da300004dc240004de180004e00c0004e200 (Nat.shiftLeft 0x2f0000002f0000002f0000002f0000002f0000002f0000002f0000002f000000340000003a00000040000000470000004f00000057000000610000006c000000770000008500000093000000a3000000b5000000c9000000df000000f800000113000001310000015300000178000001a1000001cf000002010000023900000277000002bc000003080000035c000003b900000420000004910000050f0000059900000632000006da000007930000085f0000093f00000a3400000b4100000c6800000dab00000f0a0000108a0000122a000013ef000015d8000017e900001a2300001c8700001f16000021d1000024b9000027ce00002b0e00002e780000320c000035c5000039a200003d9e000041b4000045e100004a1f00004e68000052b60000570300005b4900005f82000345e4000347d8000349cc00034bc000034db400034fa80003519c0003539000035584000357780003596c00035b6000035d5400035f480003613c0003633000036524000367180003690c00036b0000036cf400036ee8000370dc000372d0000374c4000376b8000378ac00037aa000037c9400037e880003807c0003827000038464000386580003884c00038a4000038c3400038e280003901c0003921000039404000395f8000397ec000399e000039bd400039dc800039fbc0003a1b00003a3a40003a5980003a78c0003a9800003ab740003ad680003af5c0003b1500003b3440003b5380003b72c0003b9200003bb140003bd080003befc0003c0f00003c2e40003c4d80003c6cc0003c8c00003cab40003cca80003ce9c0003d0900003d2840003d4780003d66c0003d8600003da540003dc480003de3c0003e0300003e2240003e4180003e60c0003e800 4096)) (Nat.shiftLeft (Nat.add 0x2f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f (Nat.shiftLeft 0x2f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f0000002f 4096)) 9216))
theorem W660_ok : rearOK 4200 660 W660 = true := by decide +kernel
def W760 : Nat := (Nat.add (Nat.add 0x3e9f40003ebe80003eddc0003efd00003f1c40003f3b80003f5ac0003f7a00003f9940003fb880003fd7c0003ff7000040164000403580004054c000407400004093400040b2800040d1c00040f1000041104000412f8000414ec000416e0000418d400041ac800041cbc00041eb0000420a4000422980004248c000426800004287400042a6800042c5c00042e5000043044000432380004342c000436200004381400043a0800043bfc00043df000043fe4000441d8000443cc000445c0000447b4000449a800044b9c00044d9000044f84000451780004536c00045560000457540004594800045b3c00045d3000045f24000461180004630c00046500000466f4000468e800046adc00046cd000046ec4000470b8000472ac000474a0000476940004788800047a7c00047c7000047e64000480580004824c00048440000486340004882800048a1c00048c1000048e0400048ff8000491ec000493e0000495d4000497c8000499bc00049bb000049da400049f980004a18c0004a3800004a5740004a7680004a95c0004ab500004ad440004af380004b12c0004b3200004b5140004b7080004b8fc0004baf00004bce40004bed80004c0cc0004c2c00004c4b40004c6a80004c89c0004ca900004cc840004ce780004d06c0004d2600004d4540004d6480004d83c0004da300004dc240004de180004e00c0004e200 (Nat.shiftLeft 0x29000000290000002900000029000000290000002900000029000000290000002d00000032000000380000003e000000440000004c000000540000005e0000006800000073000000800000008e0000009e000000af000000c2000000d8000000ef0000010900000127000001470000016b00000192000001be000001ef0000022500000261000002a3000002ed0000033e00000398000003fb00000469000004e200000568000005fc0000069e0000075100000817000008ef000009dd00000ae200000c0000000d3900000e8e00001002000011970000134f0000152c0000172f0000195a00001bb000001e30000020dc000023b5000026ba000029eb00002d47000030cd000034790000384a00003c3c0000404a00004470000048a900004cee0000513b00005589000059d2000345e4000347d8000349cc00034bc000034db400034fa80003519c0003539000035584000357780003596c00035b6000035d5400035f480003613c0003633000036524000367180003690c00036b0000036cf400036ee8000370dc000372d0000374c4000376b8000378ac00037aa000037c9400037e880003807c0003827000038464000386580003884c00038a4000038c3400038e280003901c0003921000039404000395f8000397ec000399e000039bd400039dc800039fbc0003a1b00003a3a40003a5980003a78c0003a9800003ab740003ad680003af5c0003b1500003b3440003b5380003b72c0003b9200003bb140003bd080003befc0003c0f00003c2e40003c4d80003c6cc0003c8c00003cab40003cca80003ce9c0003d0900003d2840003d4780003d66c0003d8600003da540003dc480003de3c0003e0300003e2240003e4180003e60c0003e800 4096)) (Nat.shiftLeft (Nat.add 0x2900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029 (Nat.shiftLeft 0x290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029000000290000002900000029 4096)) 9216))
theorem W760_ok : rearOK 4200 760 W760 = true := by decide +kernel
def W1100 : Nat := (Nat.add (Nat.add 0x3e9f40003ebe80003eddc0003efd00003f1c40003f3b80003f5ac0003f7a00003f9940003fb880003fd7c0003ff7000040164000403580004054c000407400004093400040b2800040d1c00040f1000041104000412f8000414ec000416e0000418d400041ac800041cbc00041eb0000420a4000422980004248c000426800004287400042a6800042c5c00042e5000043044000432380004342c000436200004381400043a0800043bfc00043df000043fe4000441d8000443cc000445c0000447b4000449a800044b9c00044d9000044f84000451780004536c00045560000457540004594800045b3c00045d3000045f24000461180004630c00046500000466f4000468e800046adc00046cd000046ec4000470b8000472ac000474a0000476940004788800047a7c00047c7000047e64000480580004824c00048440000486340004882800048a1c00048c1000048e0400048ff8000491ec000493e0000495d4000497c8000499bc00049bb000049da400049f980004a18c0004a3800004a5740004a7680004a95c0004ab500004ad440004af380004b12c0004b3200004b5140004b7080004b8fc0004baf00004bce40004bed80004c0cc0004c2c00004c4b40004c6a80004c89c0004ca900004cc840004ce780004d06c0004d2600004d4540004d6480004d83c0004da300004dc240004de180004e00c0004e200 (Nat.shiftLeft 0x9000000090000000900000009000000090000000900000009000000090000000a0000000b0000000d0000000e000000100000001200000015000000170000001a0000001e00000022000000260000002b00000031000000370000003e00000046000000500000005a00000066000000740000008300000094000000a8000000be000000d7000000f400000114000001390000016200000190000001c5000002010000024400000291000002e700000348000003b500000431000004bc000005590000060a000006d1000007b0000008aa000009c200000afc00000c5b00000de200000f960000117900001391000015e10000186e00001b3a00001e4a000021a1000025410000292b00002d60000031e0000036a800003bb5000041030000468b00004c440000522700005827000345e4000347d8000349cc00034bc000034db400034fa80003519c0003539000035584000357780003596c00035b6000035d5400035f480003613c0003633000036524000367180003690c00036b0000036cf400036ee8000370dc000372d0000374c4000376b8000378ac00037aa000037c9400037e880003807c0003827000038464000386580003884c00038a4000038c3400038e280003901c0003921000039404000395f8000397ec000399e000039bd400039dc800039fbc0003a1b00003a3a40003a5980003a78c0003a9800003ab740003ad680003af5c0003b1500003b3440003b5380003b72c0003b9200003bb140003bd080003befc0003c0f00003c2e40003c4d80003c6cc0003c8c00003cab40003cca80003ce9c0003d0900003d2840003d4780003d66c0003d8600003da540003dc480003de3c0003e0300003e2240003e4180003e60c0003e800 4096)) (Nat.shiftLeft (Nat.add 0x900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009 (Nat.shiftLeft 0x90000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009000000090000000900000009 4096)) 9216))
theorem W1100_ok : rearOK 5000 1100 W1100 = true := by decide +kernel
end BW.Width
end

/- Source module: V14NewSlopeLink -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Fast20
set_option maxHeartbeats 40000000
set_option maxRecDepth 48000
set_option Elab.async false
def chart20 : List Int := [4055, 4082, 4110, 4138, 4167, 4197, 4226, 4257, 4288, 4320, 4352, 4385, 4419, 4453, 4488, 4524, 4560, 4598, 4636, 4675, 4715, 4756, 4798, 4841, 4886, 4931, 4977, 5025, 5074, 5124, 5176, 5229, 5283, 5339, 5397, 5456, 5517, 5580, 5645, 5711, 5780, 5851, 5926, 6005, 6090, 6181, 6277, 6381, 6492, 6611, 6739, 6873, 7013, 7158, 7310, 7468, 7633, 7807, 7990, 8184, 8389, 8606, 8837, 9083, 9347, 9629, 9932, 10259, 10610, 10989, 11400, 11843, 12302, 12774, 13258, 13754, 14262, 14781, 15310, 15849, 16398, 16956, 17521, 18093, 18672, 19255, 19844, 20435, 21028, 21623, 22218, 22811, 23403, 23991, 24575, 25159, 25747, 26339, 26933, 27531, 28132, 28735, 29340, 29947, 30556, 31166, 31777, 32390, 33003, 33617, 34232, 34847, 35463, 36078, 36694, 37309, 37924, 38540, 39154, 39768, 40382, 40995, 41608, 42220, 42831, 43441, 44051, 44659, 45267]
theorem lead_code : Sharp.chk 129 (fun i => chart20[i.toNat]?.getD 0)
    (fun i => dig H i.toNat) = true := by decide +kernel

theorem lead_exact (i : ℤ) : lead chart20 i = fh i := by
  unfold lead fh
  split
  next hi => simpa only [Int.toNat_natCast] using
    (Sharp.check _ lead_code (n:=(i+1).toNat) (by omega))
  rfl

def pack (c : Incoming.Tune) : Tune := ⟨c.eta,c.k,c.u⟩

theorem bound_exact (c : Incoming.Tune) (g i j e k u l : ℤ)
    (hi : -280 ≤ i) (hu : i ≤ 280) (hj : 0 ≤ j) (hj' : j ≤ 16) :
    Incoming.bound c g i j e k u l = bound (pack c) g i j e k u l := by
  have hx : (i-j).natAbs < 297 := by omega
  have hy : i.natAbs < 297 := by omega
  simp only [Incoming.bound,bound,Sharp.down_eq _ hx,Sharp.down_eq _ hy,
    Sharp.up_eq _ hx,Sharp.up_eq _ hy]
  rfl

theorem area_exact (c : Incoming.Tune) (j n : ℕ) (hj : j ≤ 16) (hn : n < 560) :
    Incoming.area chart20 ⟨5000,1100,20,25⟩ c j n =
      area ⟨5000,1100,20,25⟩ (pack c) j n := by
  have ha : -280 ≤ (n:ℤ)-280 := by omega
  have hb : (n:ℤ)-280 ≤ 280 := by omega
  have hc : -280 ≤ (n:ℤ)-280+1 := by omega
  have hd : (n:ℤ)-280+1 ≤ 280 := by omega
  have hp : 0 ≤ (j:ℤ) := by omega
  have hq : (j:ℤ) ≤ 16 := by omega
  simp only [Incoming.area,area,Incoming.knotCost,knotCost,lead_exact,Sharp.rear_eq,
    Int.ofNat_eq_natCast,bound_exact _ _ _ _ _ _ _ _ ha hb hp hq,
    bound_exact _ _ _ _ _ _ _ _ hc hd hp hq]
  rfl

theorem bridge {c : Incoming.Tune} {j : ℕ} {y v : ℤ} (hj : j ≤ 16)
    (ht : tile (area ⟨5000,1100,20,25⟩ (pack c) j) 0 560 = y)
    (hh : decide (-700 ≤ c.eta ∧ c.eta ≤ 700 ∧ 0 ≤ c.k ∧ 0 ≤ c.u ∧
      (v + 1 - 10000)*800*total ≤ 100000*y + 64*min (20*c.eta) (25*c.eta)*total) = true) :
    valid chart20 ⟨5000,1100,20,25⟩ c j v = true := by
  have hk : tile (Incoming.area chart20 ⟨5000,1100,20,25⟩ c j) 0 560 = y := by
    refine Eq.trans ?_ ht
    unfold tile
    congr 1
    apply List.map_congr_left
    intro n hn
    rw [zero_add,area_exact _ _ _ hj (List.mem_range.mp hn)]
  exact end_tile (y:=y) hk hh

end Wits.Gaussian.Local.Low.Incoming.Fast20
end

/- Source module: V14NewSlopeOuterLink_T -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false

def matched (A : List Int) (h : Nat) :=
  Sharp.chk 129 (fun i => A[i.toNat]?.getD 0) (fun i => dig h i.toNat) = true

variable {A : List Int} {h : Nat}
def panel115 : List Int := [3091, 3108, 3126, 3144, 3163, 3182, 3201, 3220, 3240, 3260, 3281, 3302, 3323, 3344, 3366, 3389, 3412, 3436, 3460, 3484, 3509, 3535, 3561, 3588, 3615, 3644, 3672, 3702, 3732, 3763, 3795, 3828, 3862, 3896, 3932, 3969, 4006, 4045, 4085, 4126, 4169, 4212, 4258, 4304, 4353, 4403, 4455, 4511, 4572, 4638, 4710, 4789, 4874, 4967, 5068, 5177, 5291, 5410, 5536, 5668, 5806, 5952, 6105, 6266, 6435, 6612, 6802, 7005, 7221, 7454, 7703, 7972, 8263, 8578, 8920, 9291, 9695, 10133, 10606, 11099, 11607, 12131, 12669, 13222, 13789, 14368, 14959, 15561, 16173, 16794, 17421, 18055, 18694, 19336, 19979, 20623, 21266, 21906, 22543, 23173, 23802, 24436, 25075, 25717, 26363, 27011, 27662, 28316, 28972, 29629, 30287, 30947, 31607, 32268, 32928, 33589, 34250, 34910, 35570, 36229, 36887, 37545, 38201, 38856, 39510, 40162, 40814, 41463, 42112]
def panel125 : List Int := [2954, 2969, 2985, 3001, 3017, 3034, 3051, 3068, 3085, 3103, 3120, 3138, 3157, 3175, 3194, 3213, 3233, 3253, 3273, 3294, 3315, 3336, 3358, 3380, 3403, 3426, 3450, 3474, 3498, 3524, 3549, 3575, 3602, 3630, 3658, 3687, 3717, 3747, 3778, 3810, 3843, 3877, 3912, 3947, 3984, 4022, 4061, 4101, 4143, 4185, 4230, 4275, 4323, 4372, 4426, 4484, 4549, 4619, 4696, 4779, 4867, 4960, 5056, 5158, 5265, 5378, 5496, 5620, 5751, 5889, 6033, 6187, 6351, 6526, 6714, 6915, 7131, 7364, 7616, 7889, 8184, 8505, 8853, 9231, 9642, 10087, 10569, 11085, 11619, 12169, 12735, 13316, 13911, 14520, 15141, 15774, 16416, 17068, 17726, 18391, 19059, 19731, 20404, 21076, 21747, 22422, 23103, 23790, 24481, 25177, 25877, 26580, 27286, 27994, 28704, 29415, 30126, 30839, 31551, 32263, 32974, 33684, 34393, 35101, 35808, 36512, 37215, 37916, 38615]
def panel135 : List Int := [2832, 2846, 2860, 2875, 2889, 2905, 2920, 2935, 2950, 2966, 2982, 2998, 3014, 3031, 3047, 3064, 3082, 3099, 3117, 3135, 3153, 3172, 3190, 3210, 3229, 3249, 3269, 3289, 3310, 3332, 3353, 3375, 3398, 3421, 3444, 3468, 3492, 3517, 3542, 3568, 3595, 3622, 3650, 3679, 3708, 3738, 3769, 3800, 3833, 3866, 3900, 3936, 3972, 4009, 4048, 4088, 4128, 4171, 4215, 4263, 4315, 4372, 4435, 4501, 4571, 4644, 4721, 4801, 4885, 4974, 5067, 5164, 5267, 5375, 5488, 5608, 5734, 5869, 6014, 6167, 6332, 6509, 6700, 6905, 7126, 7366, 7625, 7906, 8211, 8543, 8903, 9294, 9718, 10179, 10676, 11213, 11774, 12353, 12949, 13561, 14189, 14830, 15485, 16151, 16828, 17513, 18206, 18905, 19608, 20317, 21035, 21762, 22496, 23238, 23985, 24738, 25494, 26255, 27018, 27784, 28551, 29318, 30086, 30854, 31621, 32387, 33151, 33913, 34673]
def panel146 : List Int := [2709, 2722, 2735, 2749, 2762, 2775, 2789, 2803, 2817, 2831, 2846, 2860, 2875, 2890, 2905, 2920, 2935, 2951, 2966, 2982, 2998, 3014, 3031, 3048, 3065, 3082, 3100, 3117, 3135, 3153, 3172, 3191, 3210, 3229, 3249, 3269, 3289, 3310, 3331, 3353, 3375, 3397, 3420, 3443, 3467, 3491, 3515, 3541, 3567, 3593, 3620, 3647, 3676, 3705, 3734, 3765, 3796, 3828, 3861, 3896, 3930, 3967, 4004, 4043, 4085, 4132, 4181, 4233, 4287, 4344, 4403, 4464, 4529, 4596, 4667, 4741, 4818, 4900, 4985, 5075, 5169, 5269, 5375, 5487, 5608, 5736, 5873, 6020, 6178, 6348, 6531, 6729, 6943, 7174, 7425, 7697, 7992, 8313, 8662, 9042, 9454, 9902, 10387, 10911, 11474, 12072, 12689, 13326, 13980, 14650, 15336, 16035, 16748, 17472, 18211, 18964, 19730, 20508, 21297, 22095, 22902, 23717, 24537, 25362, 26191, 27024, 27858, 28693, 29528]
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end

/- Source module: BWCover115 -/
@[expose] public section

section
namespace Wits.Gaussian.Local.Low.Rise.Out
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
def grid115_0 := Small.grid115_0.map attempt
theorem check115_0 : grid115_0.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_0
def grid115_1 := Small.grid115_1.map attempt
theorem check115_1 : grid115_1.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_1
def grid115_2 := Small.grid115_2.map attempt
theorem check115_2 : grid115_2.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_2
def grid115_3 := Small.grid115_3.map attempt
theorem check115_3 : grid115_3.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_3
def grid115_4 := Small.grid115_4.map attempt
theorem check115_4 : grid115_4.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_4
def grid115_5 := Small.grid115_5.map attempt
theorem check115_5 : grid115_5.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_5
def grid115_6 := Small.grid115_6.map attempt
theorem check115_6 : grid115_6.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_6
def grid115_7 := Small.grid115_7.map attempt
theorem check115_7 : grid115_7.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_7
def grid115_8 := Small.grid115_8.map attempt
theorem check115_8 : grid115_8.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_8
def grid115_9 := Small.grid115_9.map attempt
theorem check115_9 : grid115_9.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_9
def grid115_10 := Small.grid115_10.map attempt
theorem check115_10 : grid115_10.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_10
def nodes115 := grid115_0 ++ grid115_1 ++ grid115_2 ++ grid115_3 ++ grid115_4 ++ grid115_5 ++ grid115_6 ++ grid115_7 ++ grid115_8 ++ grid115_9 ++ grid115_10

theorem ready115 : Ready ⟨124000,48000,43500,33400⟩ nodes115 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes115,List.all_append,check115_0,check115_1,check115_2,check115_3,check115_4,check115_5,check115_6,check115_7,check115_8,check115_9,check115_10,Bool.and_self]

theorem physical115 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes115 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=0.0)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready115
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise.Out
namespace Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section
theorem knot115_0 : valid panel115 ⟨4200,760,15,25⟩ ⟨-395,301,696⟩ 0 6323 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_1 : valid panel115 ⟨4200,760,15,25⟩ ⟨-354,301,696⟩ 1 6214 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_2 : valid panel115 ⟨4200,760,15,25⟩ ⟨-316,301,696⟩ 2 6108 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_3 : valid panel115 ⟨4200,760,15,25⟩ ⟨-279,301,696⟩ 3 5998 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_4 : valid panel115 ⟨4200,760,15,25⟩ ⟨-244,301,696⟩ 4 5885 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_5 : valid panel115 ⟨4200,760,15,25⟩ ⟨-211,301,696⟩ 5 5770 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_6 : valid panel115 ⟨4200,760,15,25⟩ ⟨-180,301,696⟩ 6 5655 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_7 : valid panel115 ⟨4200,760,15,25⟩ ⟨-152,301,696⟩ 7 5545 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem path115 : Route panel115 ⟨4200,760,15,25⟩ 50850 7 ⟨-152,301,696⟩ 5545 83128 := by
  have h0 := start_run (q:=50850) knot115_0 (by decide +kernel)
  have h1 := move_run h0 knot115_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot115_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot115_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot115_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot115_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot115_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot115_7 (by decide +kernel) (by decide +kernel)
  exact h7

theorem slope115 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (1.5:ℝ) 2.5)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  have ha := use_heights _ (Rise.Out.physical115 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.Out.nodes115.map Rise.Attempt.c = panel115 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,760,15,25⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,760,15,25⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,760,15,25⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.50850:ℝ) = hurdle 50850 by norm_num [hurdle]]
  exact finish_run path115 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end
end

/- Source module: BWCover125 -/
@[expose] public section

section
namespace Wits.Gaussian.Local.Low.Rise.Out
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
def grid125_0 := Small.grid125_0.map attempt
theorem check125_0 : grid125_0.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_0
def grid125_1 := Small.grid125_1.map attempt
theorem check125_1 : grid125_1.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_1
def grid125_2 := Small.grid125_2.map attempt
theorem check125_2 : grid125_2.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_2
def grid125_3 := Small.grid125_3.map attempt
theorem check125_3 : grid125_3.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_3
def grid125_4 := Small.grid125_4.map attempt
theorem check125_4 : grid125_4.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_4
def grid125_5 := Small.grid125_5.map attempt
theorem check125_5 : grid125_5.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_5
def grid125_6 := Small.grid125_6.map attempt
theorem check125_6 : grid125_6.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_6
def grid125_7 := Small.grid125_7.map attempt
theorem check125_7 : grid125_7.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_7
def grid125_8 := Small.grid125_8.map attempt
theorem check125_8 : grid125_8.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_8
def grid125_9 := Small.grid125_9.map attempt
theorem check125_9 : grid125_9.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_9
def grid125_10 := Small.grid125_10.map attempt
theorem check125_10 : grid125_10.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_10
def nodes125 := grid125_0 ++ grid125_1 ++ grid125_2 ++ grid125_3 ++ grid125_4 ++ grid125_5 ++ grid125_6 ++ grid125_7 ++ grid125_8 ++ grid125_9 ++ grid125_10

theorem ready125 : Ready ⟨124000,50800,50000,41400⟩ nodes125 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes125,List.all_append,check125_0,check125_1,check125_2,check125_3,check125_4,check125_5,check125_6,check125_7,check125_8,check125_9,check125_10,Bool.and_self]

theorem physical125 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 2.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes125 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=1.0)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready125
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise.Out
namespace Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section
theorem knot125_0 : valid panel125 ⟨4200,760,25,35⟩ ⟨-224,276,541⟩ 0 6437 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_1 : valid panel125 ⟨4200,760,25,35⟩ ⟨-190,276,541⟩ 1 6381 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_2 : valid panel125 ⟨4200,760,25,35⟩ ⟨-158,276,541⟩ 2 6323 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_3 : valid panel125 ⟨4200,760,25,35⟩ ⟨-128,276,541⟩ 3 6265 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_4 : valid panel125 ⟨4200,760,25,35⟩ ⟨-100,276,541⟩ 4 6203 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_5 : valid panel125 ⟨4200,760,25,35⟩ ⟨-73,276,541⟩ 5 6140 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_6 : valid panel125 ⟨4200,760,25,35⟩ ⟨-48,276,541⟩ 6 6072 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_7 : valid panel125 ⟨4200,760,25,35⟩ ⟨-25,276,541⟩ 7 6005 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_8 : valid panel125 ⟨4200,760,25,35⟩ ⟨-4,276,541⟩ 8 5934 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_9 : valid panel125 ⟨4200,760,25,35⟩ ⟨0,317,541⟩ 9 5846 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_10 : valid panel125 ⟨4200,760,25,35⟩ ⟨19,317,541⟩ 10 5754 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem path125 : Route panel125 ⟨4200,760,25,35⟩ 50850 10 ⟨19,317,541⟩ 5754 122529 := by
  have h0 := start_run (q:=50850) knot125_0 (by decide +kernel)
  have h1 := move_run h0 knot125_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot125_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot125_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot125_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot125_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot125_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot125_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot125_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot125_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot125_10 (by decide +kernel) (by decide +kernel)
  exact h10

theorem slope125 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (2.5:ℝ) 3.5)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  have ha := use_heights _ (Rise.Out.physical125 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.Out.nodes125.map Rise.Attempt.c = panel125 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,760,25,35⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,760,25,35⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,760,25,35⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.50850:ℝ) = hurdle 50850 by norm_num [hurdle]]
  exact finish_run path125 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end
end

/- Source module: BWCover135 -/
@[expose] public section

section
namespace Wits.Gaussian.Local.Low.Rise.Out
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
def grid135_0 := Small.grid135_0.map attempt
theorem check135_0 : grid135_0.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_0
def grid135_1 := Small.grid135_1.map attempt
theorem check135_1 : grid135_1.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_1
def grid135_2 := Small.grid135_2.map attempt
theorem check135_2 : grid135_2.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_2
def grid135_3 := Small.grid135_3.map attempt
theorem check135_3 : grid135_3.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_3
def grid135_4 := Small.grid135_4.map attempt
theorem check135_4 : grid135_4.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_4
def grid135_5 := Small.grid135_5.map attempt
theorem check135_5 : grid135_5.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_5
def grid135_6 := Small.grid135_6.map attempt
theorem check135_6 : grid135_6.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_6
def grid135_7 := Small.grid135_7.map attempt
theorem check135_7 : grid135_7.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_7
def grid135_8 := Small.grid135_8.map attempt
theorem check135_8 : grid135_8.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_8
def grid135_9 := Small.grid135_9.map attempt
theorem check135_9 : grid135_9.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_9
def grid135_10 := Small.grid135_10.map attempt
theorem check135_10 : grid135_10.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_10
def nodes135 := grid135_0 ++ grid135_1 ++ grid135_2 ++ grid135_3 ++ grid135_4 ++ grid135_5 ++ grid135_6 ++ grid135_7 ++ grid135_8 ++ grid135_9 ++ grid135_10

theorem ready135 : Ready ⟨124000,53600,56500,49400⟩ nodes135 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes135,List.all_append,check135_0,check135_1,check135_2,check135_3,check135_4,check135_5,check135_6,check135_7,check135_8,check135_9,check135_10,Bool.and_self]

theorem physical135 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 3.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes135 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=2.0)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready135
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise.Out
namespace Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section
theorem knot135_0 : valid panel135 ⟨4200,760,35,46⟩ ⟨-251,753,279⟩ 0 6392 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_1 : valid panel135 ⟨4200,760,35,46⟩ ⟨-216,753,279⟩ 1 6392 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_2 : valid panel135 ⟨4200,760,35,46⟩ ⟨-183,753,279⟩ 2 6388 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_3 : valid panel135 ⟨4200,760,35,46⟩ ⟨-104,728,240⟩ 3 6414 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_4 : valid panel135 ⟨4200,760,35,46⟩ ⟨-77,728,240⟩ 4 6406 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_5 : valid panel135 ⟨4200,760,35,46⟩ ⟨-51,728,240⟩ 5 6394 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_6 : valid panel135 ⟨4200,760,35,46⟩ ⟨-27,728,240⟩ 6 6377 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_7 : valid panel135 ⟨4200,760,35,46⟩ ⟨-5,728,240⟩ 7 6355 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_8 : valid panel135 ⟨4200,760,35,46⟩ ⟨16,728,240⟩ 8 6312 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_9 : valid panel135 ⟨4200,760,35,46⟩ ⟨35,728,240⟩ 9 6262 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_10 : valid panel135 ⟨4200,760,35,46⟩ ⟨52,728,240⟩ 10 6209 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_11 : valid panel135 ⟨4200,760,35,46⟩ ⟨68,728,240⟩ 11 6151 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_12 : valid panel135 ⟨4200,760,35,46⟩ ⟨83,728,240⟩ 12 6089 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem path135 : Route panel135 ⟨4200,760,35,46⟩ 50850 12 ⟨83,728,240⟩ 6089 151801 := by
  have h0 := start_run (q:=50850) knot135_0 (by decide +kernel)
  have h1 := move_run h0 knot135_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot135_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot135_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot135_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot135_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot135_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot135_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot135_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot135_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot135_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 knot135_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 knot135_12 (by decide +kernel) (by decide +kernel)
  exact h12

theorem slope135 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (3.5:ℝ) 4.6)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  have ha := use_heights _ (Rise.Out.physical135 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.Out.nodes135.map Rise.Attempt.c = panel135 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,760,35,46⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,760,35,46⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,760,35,46⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.50850:ℝ) = hurdle 50850 by norm_num [hurdle]]
  exact finish_run path135 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end
end

/- Source module: BWCover146 -/
@[expose] public section

section
namespace Wits.Gaussian.Local.Low.Rise.Out
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
def grid146_0 := Small.grid146_0.map attempt
theorem check146_0 : grid146_0.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_0
def grid146_1 := Small.grid146_1.map attempt
theorem check146_1 : grid146_1.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_1
def grid146_2 := Small.grid146_2.map attempt
theorem check146_2 : grid146_2.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_2
def grid146_3 := Small.grid146_3.map attempt
theorem check146_3 : grid146_3.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_3
def grid146_4 := Small.grid146_4.map attempt
theorem check146_4 : grid146_4.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_4
def grid146_5 := Small.grid146_5.map attempt
theorem check146_5 : grid146_5.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_5
def grid146_6 := Small.grid146_6.map attempt
theorem check146_6 : grid146_6.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_6
def grid146_7 := Small.grid146_7.map attempt
theorem check146_7 : grid146_7.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_7
def grid146_8 := Small.grid146_8.map attempt
theorem check146_8 : grid146_8.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_8
def grid146_9 := Small.grid146_9.map attempt
theorem check146_9 : grid146_9.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_9
def grid146_10 := Small.grid146_10.map attempt
theorem check146_10 : grid146_10.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_10
def nodes146 := grid146_0 ++ grid146_1 ++ grid146_2 ++ grid146_3 ++ grid146_4 ++ grid146_5 ++ grid146_6 ++ grid146_7 ++ grid146_8 ++ grid146_9 ++ grid146_10

theorem ready146 : Ready ⟨124000,56680,63650,58200⟩ nodes146 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes146,List.all_append,check146_0,check146_1,check146_2,check146_3,check146_4,check146_5,check146_6,check146_7,check146_8,check146_9,check146_10,Bool.and_self]

theorem physical146 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 4.6 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes146 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=3.1)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready146
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise.Out
namespace Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section
theorem knot146_0 : valid panel146 ⟨4200,760,46,61⟩ ⟨-135,300,438⟩ 0 6610 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_1 : valid panel146 ⟨4200,760,46,61⟩ ⟨-105,300,438⟩ 1 6659 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_2 : valid panel146 ⟨4200,760,46,61⟩ ⟨-76,300,438⟩ 2 6700 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_3 : valid panel146 ⟨4200,760,46,61⟩ ⟨-50,300,438⟩ 3 6735 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_4 : valid panel146 ⟨4200,760,46,61⟩ ⟨0,268,429⟩ 4 6801 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_5 : valid panel146 ⟨4200,760,46,61⟩ ⟨22,268,429⟩ 5 6809 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_6 : valid panel146 ⟨4200,760,46,61⟩ ⟨43,268,429⟩ 6 6800 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_7 : valid panel146 ⟨4200,760,46,61⟩ ⟨62,268,429⟩ 7 6788 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_8 : valid panel146 ⟨4200,760,46,61⟩ ⟨79,268,429⟩ 8 6772 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_9 : valid panel146 ⟨4200,760,46,61⟩ ⟨132,223,403⟩ 9 6789 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_10 : valid panel146 ⟨4200,760,46,61⟩ ⟨144,223,403⟩ 10 6768 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_11 : valid panel146 ⟨4200,760,46,61⟩ ⟨177,174,399⟩ 11 6758 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_12 : valid panel146 ⟨4200,760,46,61⟩ ⟨187,174,399⟩ 12 6721 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_13 : valid panel146 ⟨4200,760,46,61⟩ ⟨195,174,399⟩ 13 6683 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_14 : valid panel146 ⟨4200,760,46,61⟩ ⟨202,174,399⟩ 14 6638 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_15 : valid panel146 ⟨4200,760,46,61⟩ ⟨252,181,309⟩ 15 6642 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem path146 : Route panel146 ⟨4200,760,46,61⟩ 50850 15 ⟨252,181,309⟩ 6642 202094 := by
  have h0 := start_run (q:=50850) knot146_0 (by decide +kernel)
  have h1 := move_run h0 knot146_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot146_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot146_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot146_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot146_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot146_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot146_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot146_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot146_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot146_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 knot146_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 knot146_12 (by decide +kernel) (by decide +kernel)
  have h13 := move_run h12 knot146_13 (by decide +kernel) (by decide +kernel)
  have h14 := move_run h13 knot146_14 (by decide +kernel) (by decide +kernel)
  have h15 := move_run h14 knot146_15 (by decide +kernel) (by decide +kernel)
  exact h15

theorem slope146 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (4.6:ℝ) 6.1)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  have ha := use_heights _ (Rise.Out.physical146 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.Out.nodes146.map Rise.Attempt.c = panel146 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,760,46,61⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,760,46,61⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,760,46,61⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.50850:ℝ) = hurdle 50850 by norm_num [hurdle]]
  exact finish_run path146 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end
end

/- Source module: V14CP93RowTwo -/
@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Parameters Trace Fast20.Outer
variable {p : Parameters} {T : ℝ → ℝ} {r : ℝ}

theorem stop_row2 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (1.5:ℝ) 6.1)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  obtain ⟨hl,hu⟩ := hd
  by_cases h0 : T r-r ≤ 2.5
  · exact slope115 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  by_cases h1 : T r-r ≤ 3.5
  · exact slope125 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  by_cases h2 : T r-r ≤ 4.6
  · exact slope135 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  exact slope146 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj

theorem continuation_row2 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) :
    r ∈ Icc (12.4:ℝ) 72 → T r-r ∈ Icc (1.5:ℝ) 6.1 →
      R (p.fit T) (T r) ≤ 0.24 → 4.2 ≤ T r-leftSignal T r →
      Joins T (R (p.fit T)) r 0.074 0.080 0.396 := by
  intro hr hd hv hj
  exact rising_join ht hk (by linarith only [hd.1]) (by linarith only [hv])
    trace_rows.2.1 (stop_row2 ht hp hk hr hd hv hj)

end Wits.Gaussian.Local.Low.Incoming
end
end
end
