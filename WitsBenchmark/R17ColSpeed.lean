module
import WitsBenchmark.V14Names
public import WitsBenchmark.R17ColQ
public meta import WitsBenchmark.R17ColFuse
@[expose] public section

/-! Reassociate the two concatenations into balanced trees. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
set_option maxHeartbeats 6000000
set_option autoImplicit false
set_option maxRecDepth 30000
set_option Elab.async false
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
private def cxPair (u a b : ℕ) : ℕ := Nat.add a (Nat.shiftLeft b u)
private theorem cxAssoc (u v a b c : ℕ) :
    cxPair (u+v) (cxPair u a b) c = cxPair u a (cxPair v b c) := by
  simp only [cxPair, Nat.add_eq, shl_eq, pow_add]
  ring
private theorem cxBal (f : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ u v a b c, f (u+v) (f u a b) c = f u a (f v b c))
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ) :
    (f 2016 (f 864 (f 288 a0 (f 288 a1 a2)) (f 576 (f 288 a3 a4) (f 288 a5 a6))) (f 864 (f 288 a7 (f 288 a8 a9)) (f 576 (f 288 a10 a11) (f 288 a12 a13)))) = (f 288 a0 (f 288 a1 (f 288 a2 (f 288 a3 (f 288 a4 (f 288 a5 (f 288 a6 (f 288 a7 (f 288 a8 (f 288 a9 (f 288 a10 (f 288 a11 (f 288 a12 a13))))))))))))) := by
  have h2 (a b c : ℕ) : f 576 (f 288 a b) c = f 288 a (f 288 b c) := h 288 288 a b c
  have h3 (a b c : ℕ) : f 864 (f 288 a b) c = f 288 a (f 576 b c) := h 288 576 a b c
  have h4 (a b c : ℕ) : f 1152 (f 288 a b) c = f 288 a (f 864 b c) := h 288 864 a b c
  have h5 (a b c : ℕ) : f 1440 (f 288 a b) c = f 288 a (f 1152 b c) := h 288 1152 a b c
  have h6 (a b c : ℕ) : f 1728 (f 288 a b) c = f 288 a (f 1440 b c) := h 288 1440 a b c
  have h7 (a b c : ℕ) : f 2016 (f 288 a b) c = f 288 a (f 1728 b c) := h 288 1728 a b c
  simp only [h2,h3,h4,h5,h6,h7]
def bal14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ) : ℕ :=
  (Nat.add (Nat.add (Nat.add a0 (Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft a2 288)) 288)) (Nat.shiftLeft (Nat.add (Nat.add a3 (Nat.shiftLeft a4 288)) (Nat.shiftLeft (Nat.add a5 (Nat.shiftLeft a6 288)) 576)) 864)) (Nat.shiftLeft (Nat.add (Nat.add a7 (Nat.shiftLeft (Nat.add a8 (Nat.shiftLeft a9 288)) 288)) (Nat.shiftLeft (Nat.add (Nat.add a10 (Nat.shiftLeft a11 288)) (Nat.shiftLeft (Nat.add a12 (Nat.shiftLeft a13 288)) 576)) 864)) 2016))
theorem bal14_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ) :
    bal14 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = (Nat.add a0 (Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft (Nat.add a2 (Nat.shiftLeft (Nat.add a3 (Nat.shiftLeft (Nat.add a4 (Nat.shiftLeft (Nat.add a5 (Nat.shiftLeft (Nat.add a6 (Nat.shiftLeft (Nat.add a7 (Nat.shiftLeft (Nat.add a8 (Nat.shiftLeft (Nat.add a9 (Nat.shiftLeft (Nat.add a10 (Nat.shiftLeft (Nat.add a11 (Nat.shiftLeft (Nat.add a12 (Nat.shiftLeft a13 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) := by
  exact cxBal cxPair cxAssoc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
def balQ18 (Pp Pn p l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 mid mc0 mc1 mc2 mc3 md0 md1 md2 md3 x1 y1 v1 j1 x0 y0 v0 j0 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  q19 (bal14 (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc3 l1p3)) (Nat.mul mc3 l1n3)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul Pp 1180591620717411303449)) (Nat.mul Pn 1180591620717411303449)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc0 l1p0)) (Nat.mul mc0 l1n0)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc1 l1p1)) (Nat.mul mc1 l1n1)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc2 l1p2)) (Nat.mul mc2 l1n2)) 1393796574908163946345982392040522594136121 (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md0 g0p0)) (Nat.mul md0 g0n0)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md1 g0p1)) (Nat.mul md1 g0n1)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md2 g0p2)) (Nat.mul md2 g0n2)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md3 g0p3)) (Nat.mul md3 g0n3)) (Nat.add (Nat.mul x1 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.add (Nat.mul y1 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.add (Nat.mul v1 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.add (Nat.mul j1 1180591620717411303449) 1393796574908163946345982392040522594136121)) (bal14 (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc3 l0p3)) (Nat.mul mc3 l0n3)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul Pp 1180591620717411303449)) (Nat.mul Pn 1180591620717411303449)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc0 l0p0)) (Nat.mul mc0 l0n0)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc1 l0p1)) (Nat.mul mc1 l0n1)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc2 l0p2)) (Nat.mul mc2 l0n2)) 1393796574908163946345982392040522594136121 (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md0 g1p0)) (Nat.mul md0 g1n0)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md1 g1p1)) (Nat.mul md1 g1n1)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md2 g1p2)) (Nat.mul md2 g1n2)) (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md3 g1p3)) (Nat.mul md3 g1n3)) (Nat.add (Nat.mul x0 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.add (Nat.mul y0 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.add (Nat.mul v0 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.add (Nat.mul j0 1180591620717411303449) 1393796574908163946345982392040522594136121)) (Nat.add (Nat.mul mid (Nat.add (Nat.mul 65536 (Nat.add WL0 WL1)) (Nat.add WR0 WR1))) (Nat.mul 1180591620717411303449 (Nat.add p (Nat.add (Nat.add (Nat.add x1 y1) (Nat.add v1 j1)) (Nat.add (Nat.add x0 y0) (Nat.add v0 j0)))))) k
theorem balQ18_eq : balQ18 = q18 := by unfold balQ18 q18; simp only [bal14_eq]
def balQ17 (Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 VL0 VL1 VR0 VR1 DL0 DL1 DR0 DR1 mid e1 e0 th1 th0 mu1 mu0 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ18 Pp Pn p l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 mid (Nat.mul mid 8192000000) (Nat.mul mid 163840000) (Nat.mul mid 3276800) (Nat.mul mid 65536) (Nat.mul mid 1000000000) (Nat.mul mid 1000000) (Nat.mul mid 1000) (Nat.mul mid 1) (Nat.succ (Nat.div (Nat.add (Nat.mul e1 p) (Nat.mul (Nat.add 16777216 e1) d)) 50000000)) (Nat.succ (Nat.div (Nat.add (Nat.mul th1 VL1) (Nat.mul mu1 DL1)) 33554432)) (Nat.succ (Nat.div (Nat.add (Nat.mul th1 VR0) (Nat.mul mu1 DR0)) 33554432)) (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.add 16777216 e1) m) 50000000)) (Nat.succ (Nat.div (Nat.mul 102 (Nat.mul mu1 (Nat.add (Nat.add VL1 DL1) (Nat.add VR0 DR0)))) 335544320000))) (Nat.succ (Nat.div (Nat.add (Nat.mul e0 p) (Nat.mul (Nat.add 16777216 e0) d)) 50000000)) (Nat.succ (Nat.div (Nat.add (Nat.mul th0 VL0) (Nat.mul mu0 DL0)) 33554432)) (Nat.succ (Nat.div (Nat.add (Nat.mul th0 VR1) (Nat.mul mu0 DR1)) 33554432)) (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.add 16777216 e0) m) 50000000)) (Nat.succ (Nat.div (Nat.mul 102 (Nat.mul mu0 (Nat.add (Nat.add VL0 DL0) (Nat.add VR1 DR1)))) 335544320000))) k
theorem balQ17_eq : balQ17 = q17 := by unfold balQ17 q17; rw [balQ18_eq]
def balQ16 (Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 w2 q2 o2 a0 b0 kap EE FF ML MR mid e1 e0 th1 th0 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ17 Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 (Nat.succ (Nat.div (Nat.mul WL0 16777216) 15000000000000000000)) (Nat.succ (Nat.div (Nat.mul WL1 16777216) 15000000000000000000)) (Nat.succ (Nat.div (Nat.mul WR0 16777216) 48000000000000000000000000)) (Nat.succ (Nat.div (Nat.mul WR1 16777216) 48000000000000000000000000)) (Nat.add (Nat.succ (Nat.div (Nat.mul ML 16777216) 15000000000000000000)) (Nat.add (Nat.succ (Nat.div EE 50000000)) kap)) (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.add ML (Nat.mul w2 d)) 16777216) 15000000000000000000)) (Nat.add (Nat.succ (Nat.div (Nat.add EE (Nat.mul a0 m)) 50000000)) kap)) (Nat.add (Nat.succ (Nat.div (Nat.mul MR 16777216) 48000000000000000000000000)) (Nat.add (Nat.succ (Nat.div FF 50000000)) kap)) (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.add MR (Nat.add (Nat.mul o2 d) (Nat.mul q2 p))) 16777216) 48000000000000000000000000)) (Nat.add (Nat.succ (Nat.div (Nat.add FF (Nat.mul b0 m)) 50000000)) kap)) mid e1 e0 th1 th0 (Nat.add mid th1) (Nat.add mid th0) k
theorem balQ16_eq : balQ16 = q16 := by unfold balQ16 q16; rw [balQ17_eq]
def balQ15 (CA CB z A2 A3 A4 A5 Pp Pn p d l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 q2 q3 q4 o2 b1 b2 z1 z2 s1 s2 EE ML lo rho e1 e0 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ16 Pp Pn p d (Nat.add p d) l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 (Nat.add (Nat.add (Nat.mul 60000000 (Nat.add (Nat.sub l0p0 l0n0) (Nat.sub l0n0 l0p0))) (Nat.mul 200000 (Nat.add (Nat.sub l0p1 l0n1) (Nat.sub l0n1 l0p1)))) (Nat.add (Nat.mul 500 (Nat.add (Nat.sub l0p2 l0n2) (Nat.sub l0n2 l0p2))) (Nat.add (Nat.sub l0p3 l0n3) (Nat.sub l0n3 l0p3)))) (Nat.add (Nat.add (Nat.mul 60000000 (Nat.add (Nat.sub l1p0 l1n0) (Nat.sub l1n0 l1p0))) (Nat.mul 200000 (Nat.add (Nat.sub l1p1 l1n1) (Nat.sub l1n1 l1p1)))) (Nat.add (Nat.mul 500 (Nat.add (Nat.sub l1p2 l1n2) (Nat.sub l1n2 l1p2))) (Nat.add (Nat.sub l1p3 l1n3) (Nat.sub l1n3 l1p3)))) (Nat.add (Nat.add (Nat.mul 480000000000 (Nat.add (Nat.sub g0p0 g0n0) (Nat.sub g0n0 g0p0))) (Nat.mul 80000000 (Nat.add (Nat.sub g0p1 g0n1) (Nat.sub g0n1 g0p1)))) (Nat.add (Nat.mul 10000 (Nat.add (Nat.sub g0p2 g0n2) (Nat.sub g0n2 g0p2))) (Nat.add (Nat.sub g0p3 g0n3) (Nat.sub g0n3 g0p3)))) (Nat.add (Nat.add (Nat.mul 480000000000 (Nat.add (Nat.sub g1p0 g1n0) (Nat.sub g1n0 g1p0))) (Nat.mul 80000000 (Nat.add (Nat.sub g1p1 g1n1) (Nat.sub g1n1 g1p1)))) (Nat.add (Nat.mul 10000 (Nat.add (Nat.sub g1p2 g1n2) (Nat.sub g1n2 g1p2))) (Nat.add (Nat.sub g1p3 g1n3) (Nat.sub g1n3 g1p3)))) (Nat.add (Nat.add (Nat.mul 60000000 A2) (Nat.mul 200000 A3)) (Nat.add (Nat.mul 500 A4) A5)) q2 o2 (Nat.land CA 72057594037927935) (Nat.land CB 72057594037927935) (Nat.succ (Nat.div (Nat.mul 55 (Nat.add (Nat.mul z1 s2) (Nat.mul z2 s1))) 167772160000)) EE (Nat.add (Nat.mul 20000 (Nat.mul b1 A2)) (Nat.mul 1000000 (Nat.mul b2 z))) ML (Nat.add (Nat.mul q3 (Nat.mul 20 A2)) (Nat.mul q4 z)) (Nat.add lo 16870002) e1 e0 (Nat.add rho (Nat.succ (Nat.div (Nat.mul e1 33740004) 16777216))) (Nat.add rho (Nat.succ (Nat.div (Nat.mul e0 33740004) 16777216))) k
theorem balQ15_eq : balQ15 = q15 := by unfold balQ15 q15; rw [balQ16_eq]
def balQ14 (R CA CB z s t u h3p h3n h4p h4n h5p h5n k3p k3n k4p k4n k5p k5n B2 A3 A4 A5 Pp Pn ep en dx l0p0 l0n0 g0p0 g0n0 l0p1 l0n1 g0p1 g0n1 l0p2 l0n2 g0p2 g0n2 l0p3 l0n3 g0p3 g0n3 w3 w4 q2 q3 q4 o2 o3 o4 a1 a2 b1 b2 lo : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ15 CA CB z (Nat.add (Nat.sub t 2500) (Nat.sub 2500 t)) A3 A4 A5 Pp Pn (Nat.add (Nat.sub Pp Pn) (Nat.sub Pn Pp)) (Nat.add (Nat.mul R (Nat.add (Nat.sub ep en) (Nat.sub en ep))) (Nat.mul z (Nat.mul R R))) l0p0 l0n0 (Nat.add l0p0 (Nat.add (Nat.mul Pp 2500) (Nat.mul Pn t))) (Nat.add l0n0 (Nat.add (Nat.mul Pp t) (Nat.mul Pn 2500))) g0p0 g0n0 (Nat.add g0p0 (Nat.add (Nat.mul Pp 1000000) (Nat.mul Pn u))) (Nat.add g0n0 (Nat.add (Nat.mul Pp u) (Nat.mul Pn 1000000))) l0p1 l0n1 (Nat.add l0p1 (Nat.add (Nat.mul Pp h3n) (Nat.mul Pn h3p))) (Nat.add l0n1 (Nat.add (Nat.mul Pp h3p) (Nat.mul Pn h3n))) g0p1 g0n1 (Nat.add g0p1 (Nat.add (Nat.mul Pp k3n) (Nat.mul Pn k3p))) (Nat.add g0n1 (Nat.add (Nat.mul Pp k3p) (Nat.mul Pn k3n))) l0p2 l0n2 (Nat.add l0p2 (Nat.add (Nat.mul Pp h4n) (Nat.mul Pn h4p))) (Nat.add l0n2 (Nat.add (Nat.mul Pp h4p) (Nat.mul Pn h4n))) g0p2 g0n2 (Nat.add g0p2 (Nat.add (Nat.mul Pp k4n) (Nat.mul Pn k4p))) (Nat.add g0n2 (Nat.add (Nat.mul Pp k4p) (Nat.mul Pn k4n))) l0p3 l0n3 (Nat.add l0p3 (Nat.add (Nat.mul Pp h5n) (Nat.mul Pn h5p))) (Nat.add l0n3 (Nat.add (Nat.mul Pp h5p) (Nat.mul Pn h5n))) g0p3 g0n3 (Nat.add g0p3 (Nat.add (Nat.mul Pp k5n) (Nat.mul Pn k5p))) (Nat.add g0n3 (Nat.add (Nat.mul Pp k5p) (Nat.mul Pn k5n))) q2 q3 q4 o2 b1 b2 (Nat.add (Nat.succ (Nat.div (Nat.mul w3 16777216) 15000000000000)) a1) (Nat.add (Nat.succ (Nat.div (Nat.mul w4 16777216) 750000000000000)) a2) (Nat.add (Nat.succ (Nat.div (Nat.mul o3 16777216) 960000000000000000000)) b1) (Nat.add (Nat.succ (Nat.div (Nat.mul o4 16777216) 960000000000000000000000)) b2) (Nat.add (Nat.mul 50 (Nat.mul a1 (Nat.add B2 dx))) (Nat.mul 50000 (Nat.mul a2 (Nat.add s R)))) (Nat.add (Nat.mul w3 dx) (Nat.mul w4 (Nat.mul 20 R))) lo (Nat.sub 16870002 lo) (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add 2000000 dx) dx) 16777216) 4000000000000)) (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add 1000000 dx) dx) 16777216) 1000000000000)) k
theorem balQ14_eq : balQ14 = q14 := by unfold balQ14 q14; rw [balQ15_eq]
def balQ13 (R G zp zn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 A3 B3 A4 B4 A5 B5 A6 B6 A7 B7 wp wn sp2 sn2 t2 r7 q2 q3 q4 a3 b3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ14 R CA CB (Nat.add zp zn) s t u h3p h3n h4p h4n h5p h5n k3p k3n k4p k4n k5p k5n B2 A3 A4 A5 (Nat.mul G wp) (Nat.mul G (Nat.add wn 50000)) (Nat.add wp (Nat.mul zp G)) (Nat.add wn (Nat.add (Nat.mul zn G) 50000)) (Nat.mul R (Nat.add (Nat.mul 2 s) R)) (Nat.add (Nat.add (Nat.mul h3p u) (Nat.mul h3n 1000000)) (Nat.add (Nat.mul sp2 h4p) (Nat.mul sn2 h4n))) (Nat.add (Nat.add (Nat.mul h3n u) (Nat.mul h3p 1000000)) (Nat.add (Nat.mul sp2 h4n) (Nat.mul sn2 h4p))) (Nat.add (Nat.add (Nat.mul t2 k3p) (Nat.mul 50000 k3n)) (Nat.add (Nat.mul zp k4p) (Nat.mul zn k4n))) (Nat.add (Nat.add (Nat.mul t2 k3n) (Nat.mul 50000 k3p)) (Nat.add (Nat.mul zp k4n) (Nat.mul zn k4p))) (Nat.add (Nat.add (Nat.mul h4p u) (Nat.mul h4n 1000000)) (Nat.add (Nat.mul sp2 h5p) (Nat.mul sn2 h5n))) (Nat.add (Nat.add (Nat.mul h4n u) (Nat.mul h4p 1000000)) (Nat.add (Nat.mul sp2 h5n) (Nat.mul sn2 h5p))) (Nat.add (Nat.add (Nat.mul t2 k4p) (Nat.mul 50000 k4n)) (Nat.add (Nat.mul zp k5p) (Nat.mul zn k5n))) (Nat.add (Nat.add (Nat.mul t2 k4n) (Nat.mul 50000 k4p)) (Nat.add (Nat.mul zp k5n) (Nat.mul zn k5p))) (Nat.add (Nat.add (Nat.mul h5p u) (Nat.mul h5n 1000000)) (Nat.add (Nat.mul sp2 h6p) (Nat.mul sn2 h6n))) (Nat.add (Nat.add (Nat.mul h5n u) (Nat.mul h5p 1000000)) (Nat.add (Nat.mul sp2 h6n) (Nat.mul sn2 h6p))) (Nat.add (Nat.add (Nat.mul t2 k5p) (Nat.mul 50000 k5n)) (Nat.add (Nat.mul zp k6p) (Nat.mul zn k6n))) (Nat.add (Nat.add (Nat.mul t2 k5n) (Nat.mul 50000 k5p)) (Nat.add (Nat.mul zp k6n) (Nat.mul zn k6p))) (Nat.add (Nat.add (Nat.mul h6p u) (Nat.mul h6n 1000000)) (Nat.add (Nat.mul sp2 h7p) (Nat.mul sn2 h7n))) (Nat.add (Nat.add (Nat.mul h6n u) (Nat.mul h6p 1000000)) (Nat.add (Nat.mul sp2 h7n) (Nat.mul sn2 h7p))) (Nat.add (Nat.add (Nat.mul t2 k6p) (Nat.mul 50000 k6n)) (Nat.add (Nat.mul zp k7p) (Nat.mul zn k7n))) (Nat.add (Nat.add (Nat.mul t2 k6n) (Nat.mul 50000 k6p)) (Nat.add (Nat.mul zp k7n) (Nat.mul zn k7p))) (Nat.add (Nat.add (Nat.mul 60000000 A3) (Nat.mul 200000 A4)) (Nat.add (Nat.mul 500 A5) A6)) (Nat.add (Nat.add (Nat.mul 60000000 A4) (Nat.mul 200000 A5)) (Nat.add (Nat.mul 500 A6) A7)) q2 q3 q4 (Nat.add (Nat.add (Nat.add (Nat.mul 480000000000 B2) (Nat.mul 80000000 B3)) (Nat.add (Nat.mul 10000 B4) B5)) q2) (Nat.add (Nat.add (Nat.add (Nat.mul 480000000000 B3) (Nat.mul 80000000 B4)) (Nat.add (Nat.mul 10000 B5) B6)) q3) (Nat.add (Nat.add (Nat.add (Nat.mul 480000000000 B4) (Nat.mul 80000000 B5)) (Nat.add (Nat.mul 10000 B6) B7)) q4) (Nat.land (Nat.shiftRight CA 56) 72057594037927935) (Nat.land (Nat.shiftRight CA 112) 72057594037927935) (Nat.land (Nat.shiftRight CB 56) 72057594037927935) (Nat.land (Nat.shiftRight CB 112) 72057594037927935) (Nat.div 281474976710656 (Nat.add a3 (Nat.sub b3 a3))) k
theorem balQ13_eq : balQ13 = q13 := by unfold balQ13 q13; rw [balQ14_eq]
def balQ12 (R G zp zn sp sn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 B3 B4 B5 B6 r3 r4 r5 r6 r7 q2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ13 R G zp zn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 (Nat.add (Nat.sub h3p h3n) (Nat.sub h3n h3p)) B3 (Nat.add (Nat.sub h4p h4n) (Nat.sub h4n h4p)) B4 (Nat.add (Nat.sub h5p h5n) (Nat.sub h5n h5p)) B5 (Nat.add (Nat.sub h6p h6n) (Nat.sub h6n h6p)) B6 (Nat.add (Nat.sub h7p h7n) (Nat.sub h7n h7p)) (Nat.add (Nat.sub k7p k7n) (Nat.sub k7n k7p)) (Nat.add (Nat.mul zp sp) (Nat.mul zn sn)) (Nat.add (Nat.mul zp sn) (Nat.mul zn sp)) (Nat.mul 20 sp) (Nat.mul 20 sn) (Nat.mul 20 t) r7 q2 (Nat.add (Nat.add (Nat.mul 480000000000 r3) (Nat.mul 80000000 r4)) (Nat.add (Nat.mul 10000 r5) r6)) (Nat.add (Nat.add (Nat.mul 480000000000 r4) (Nat.mul 80000000 r5)) (Nat.add (Nat.mul 10000 r6) r7)) (Nat.land (Nat.shiftRight CA 168) 72057594037927935) (Nat.land (Nat.shiftRight CB 168) 72057594037927935) k
theorem balQ12_eq : balQ12 = q12 := by unfold balQ12 q12; rw [balQ13_eq]
def balQ11 (R G zp zn sp sn CA CB s t u tt he5p he5n he7p he7n k3p k3n k4p k4n k5p k5n k6p k6n ke7p ke7n B2 B3 B4 B5 B6 r3 r4 r5 r6 c6 q2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ12 R G zp zn sp sn CA CB s t u (Nat.add (Nat.mul zp t) (Nat.mul zn 7500)) (Nat.add (Nat.mul zp 7500) (Nat.mul zn t)) (Nat.add tt 18750000) (Nat.mul 15000 t) (Nat.add (Nat.mul zp he5p) (Nat.mul zn he5n)) (Nat.add (Nat.mul zp he5n) (Nat.mul zn he5p)) (Nat.mul t (Nat.add tt 281250000)) (Nat.mul 37500 (Nat.add tt 6250000)) (Nat.add (Nat.mul zp he7p) (Nat.mul zn he7n)) (Nat.add (Nat.mul zp he7n) (Nat.mul zn he7p)) k3p k3n k4p k4n k5p k5n k6p k6n (Nat.add (Nat.mul sp ke7p) (Nat.mul sn ke7n)) (Nat.add (Nat.mul sp ke7n) (Nat.mul sn ke7p)) B2 B3 B4 B5 B6 r3 r4 r5 r6 (Nat.mul (Nat.mul R 7) c6) q2 k
theorem balQ11_eq : balQ11 = q11 := by unfold balQ11 q11; rw [balQ12_eq]
def balQ10 (R G zp zn sp sn CA CB s t u tt uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 B6 r3 r4 r5 r6 q2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ11 R G zp zn sp sn CA CB s t u tt (Nat.add tt 93750000) (Nat.mul 25000 t) (Nat.mul t (Nat.add tt 656250000)) (Nat.mul 52500 (Nat.add tt 31250000)) k3p k3n k4p k4n k5p k5n k6p k6n (Nat.mul u (Nat.add uu 105000000000000)) (Nat.mul 21000000 (Nat.add uu 5000000000000)) B2 B3 B4 B5 B6 r3 r4 r5 r6 (Nat.add B6 r6) q2 k
theorem balQ10_eq : balQ10 = q10 := by unfold balQ10 q10; rw [balQ11_eq]
def balQ9 (R G zp zn sp sn CA CB s t u uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 r3 r4 r5 c5 q2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ10 R G zp zn sp sn CA CB s t u (Nat.mul t t) uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 (Nat.add (Nat.sub k6p k6n) (Nat.sub k6n k6p)) r3 r4 r5 (Nat.mul (Nat.mul R 6) c5) q2 k
theorem balQ9_eq : balQ9 = q9 := by unfold balQ9 q9; rw [balQ10_eq]
def balQ8 (R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 B5 r2 r3 r4 r5 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ9 R G zp zn sp sn CA CB s (Nat.add (Nat.mul zp zp) (Nat.mul zn zn)) u uu k3p k3n k4p k4n k5p k5n (Nat.mul u (Nat.add uu 45000000000000)) (Nat.mul 15000000 (Nat.add uu 1000000000000)) B2 B3 B4 B5 r3 r4 r5 (Nat.add B5 r5) (Nat.add (Nat.add (Nat.mul 480000000000 r2) (Nat.mul 80000000 r3)) (Nat.add (Nat.mul 10000 r4) r5)) k
theorem balQ8_eq : balQ8 = q8 := by unfold balQ8 q8; rw [balQ9_eq]
def balQ7 (R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 r2 r3 r4 c4 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ8 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 (Nat.add (Nat.sub k5p k5n) (Nat.sub k5n k5p)) r2 r3 r4 (Nat.mul (Nat.mul R 5) c4) k
theorem balQ7_eq : balQ7 = q7 := by unfold balQ7 q7; rw [balQ8_eq]
def balQ6 (R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n ke5p ke5n B2 B3 B4 r2 r3 r4 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ7 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n (Nat.add (Nat.mul sp ke5p) (Nat.mul sn ke5n)) (Nat.add (Nat.mul sp ke5n) (Nat.mul sn ke5p)) B2 B3 B4 r2 r3 r4 (Nat.add B4 r4) k
theorem balQ6_eq : balQ6 = q6 := by unfold balQ6 q6; rw [balQ7_eq]
def balQ5 (R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n B2 B3 r2 r3 c3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ6 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n (Nat.add uu 15000000000000) (Nat.mul 10000000 u) B2 B3 (Nat.add (Nat.sub k4p k4n) (Nat.sub k4n k4p)) r2 r3 (Nat.mul (Nat.mul R 4) c3) k
theorem balQ5_eq : balQ5 = q5 := by unfold balQ5 q5; rw [balQ6_eq]
def balQ4 (R G zp zn sp sn CA CB s u uu k3p k3n B2 B3 r2 r3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ5 R G zp zn sp sn CA CB s u uu k3p k3n (Nat.add uu 3000000000000) (Nat.mul 6000000 u) B2 B3 r2 r3 (Nat.add B3 r3) k
theorem balQ4_eq : balQ4 = q4 := by unfold balQ4 q4; rw [balQ5_eq]
def balQ3 (R G zp zn sp sn CA CB s u k3p k3n B2 r2 c2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ4 R G zp zn sp sn CA CB s u (Nat.mul u u) k3p k3n B2 (Nat.add (Nat.sub k3p k3n) (Nat.sub k3n k3p)) r2 (Nat.mul (Nat.mul R 3) c2) k
theorem balQ3_eq : balQ3 = q3 := by unfold balQ3 q3; rw [balQ4_eq]
def balQ2 (R G zp zn sp sn CA CB s u B2 r2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ3 R G zp zn sp sn CA CB s u (Nat.add (Nat.mul sp u) (Nat.mul sn 3000000)) (Nat.add (Nat.mul sp 3000000) (Nat.mul sn u)) B2 r2 (Nat.add B2 r2) k
theorem balQ2_eq : balQ2 = q2 := by unfold balQ2 q2; rw [balQ3_eq]
def balQ1 (R G zp zn sp sn CA CB s u : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ2 R G zp zn sp sn CA CB s u (Nat.add (Nat.sub u 1000000) (Nat.sub 1000000 u)) (Nat.mul (Nat.mul R 2) (Nat.add s R)) k
theorem balQ1_eq : balQ1 = q1 := by unfold balQ1 q1; rw [balQ2_eq]
def balQ0 (R G zp zn sp sn CA CB : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ1 R G zp zn sp sn CA CB (Nat.add sp sn) (Nat.add (Nat.mul sp sp) (Nat.mul sn sn)) k
theorem balQ0_eq : balQ0 = q0 := by unfold balQ0 q0; rw [balQ1_eq]
def tabW2 (R G zp zn sp sn : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  balQ0 R G zp zn sp sn (capE (Nat.add zp zn)) (capE (Nat.succ (Nat.div (Nat.add (Nat.add sp sn) R) 20)))
    (k (gau (Nat.mul 20 (Nat.add zp zn))) (gau (Nat.add sp sn)))
def tabW1 (R G zp zn : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  tabW2 R G zp zn (Nat.sub (Nat.add G (Nat.mul 20 zn)) (Nat.mul 20 zp)) (Nat.sub (Nat.mul 20 zp) (Nat.add G (Nat.mul 20 zn))) k
theorem tabW1_eq : tabW1 = w1 := by
  unfold tabW1 w1 tabW2 w2
  rw [balQ0_eq]

join_stages tabJ tabW1 [tabW1,tabW2,balQ0,balQ1,balQ2,balQ3,balQ4,balQ5,balQ6,balQ7,balQ8,balQ9,balQ10,balQ11,balQ12,balQ13,balQ14,balQ15,balQ16,balQ17,balQ18,q19]
theorem tabJ_eq : tabJ = w1J := by
  rw [w1J_eq, ← tabW1_eq]
  rfl
/- An ordinate needs at most one component of each signed difference.
Specialise the kernel expression at the zero components.  Every shortened
expression below has its own equality proof; no sign assumption is needed. -/
set_option pp.maxSteps 90
open Lean Meta Elab Command
meta def cxLiteral (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.rawNatLit? else e.rawNatLit?
meta def cxAtom (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .app (.app (.const n _) a) b := e | return none
  if n == ``Nat.mul then
    if cxLiteral a == some 0 then return some (a, ← mkAppM ``Nat.zero_mul #[b])
    if cxLiteral b == some 0 then return some (b, ← mkAppM ``Nat.mul_zero #[a])
    if cxLiteral a == some 1 then return some (b, ← mkAppM ``Nat.one_mul #[b])
    if cxLiteral b == some 1 then return some (a, ← mkAppM ``Nat.mul_one #[a])
  if n == ``Nat.add then
    if cxLiteral a == some 0 then return some (b, ← mkAppM ``Nat.zero_add #[b])
    if cxLiteral b == some 0 then return some (a, ← mkAppM ``Nat.add_zero #[a])
  if n == ``Nat.sub then
    if cxLiteral a == some 0 then return some (a, ← mkAppM ``Nat.zero_sub #[b])
    if cxLiteral b == some 0 then return some (a, ← mkAppM ``Nat.sub_zero #[a])
  return none
meta abbrev CXMap := Std.HashMap Expr (Expr × Option Expr)
meta partial def cxPrune (e : Expr) : StateT CXMap MetaM (Expr × Option Expr) := do
  if let some v := (← get)[e]? then return v
  let .app f x := e | return (e, none)
  let (g, pf) ← cxPrune f
  let (y, px) ← cxPrune x
  let p ← match pf, px with
    | none, none => pure none
    | some h, none => pure (some (← mkAppM ``congrFun #[h, x]))
    | none, some j => pure (some (← mkAppM ``congrArg #[f, j]))
    | some h, some j => pure (some (← mkAppM ``congr #[h, j]))
  let u := mkApp g y
  let r ← match ← cxAtom u with
    | none => pure (u, p)
    | some (v,h) => match p with
      | some k => pure (v, some (← mkEqTrans k h))
      | none => pure (v, some h)
  modify (·.insert e r)
  return r
elab "cx_specialise " f:ident c:ident h:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverload c
  let some i := env.find? c | throwError "missing original"
  let n := (← getCurrNamespace) ++ f.getId
  let hn := (← getCurrNamespace) ++ h.getId
  let (v, pr) ← liftTermElabM <| lambdaTelescope i.value! fun xs b => do
    let ((v, some pr), _) ← (cxPrune b).run {} | throwError "no change"
    return (← mkLambdaFVars xs v, ← mkLambdaFVars xs pr)
  let v := ShareCommon.shareCommon' v
  let pr := ShareCommon.shareCommon' pr
  liftCoreM <| addDecl (forceExpose := true) (.defnDecl {name := n, levelParams := [], type := i.type, value := v, hints := .abbrev, safety := .safe})
  let ty ← liftTermElabM <| forallTelescope i.type fun xs _ => do
    mkForallFVars xs (← mkEq (mkAppN (mkConst c) xs) (mkAppN (mkConst n) xs))
  liftCoreM <| addDecl (.thmDecl {name := hn, levelParams := [], type := ty, value := pr})
  logInfo m!"{n}: {← liftIO (i.value!.numObjs)} to {← liftIO (v.numObjs)} proof {← liftIO (pr.numObjs)}"
def cxMPre (R G a b : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool := tabW2 R G 0 a b 0 k
join_stages cxMLong cxMPre [cxMPre,tabW2,balQ0,balQ1,balQ2,balQ3,balQ4,balQ5,balQ6,balQ7,balQ8,balQ9,balQ10,balQ11,balQ12,balQ13,balQ14,balQ15,balQ16,balQ17,balQ18,q19]
cx_specialise cxM cxMLong cxMPr
theorem cxM_eq (R G a b : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    cxM R G a b k = tabW2 R G 0 a b 0 k := by
  exact (cxMPr R G a b k).symm
def cxPPre (R G a b : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool := tabW2 R G a 0 b 0 k
join_stages cxPLong cxPPre [cxPPre,tabW2,balQ0,balQ1,balQ2,balQ3,balQ4,balQ5,balQ6,balQ7,balQ8,balQ9,balQ10,balQ11,balQ12,balQ13,balQ14,balQ15,balQ16,balQ17,balQ18,q19]
cx_specialise cxP cxPLong cxPPr
theorem cxP_eq (R G a b : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    cxP R G a b k = tabW2 R G a 0 b 0 k := by
  exact (cxPPr R G a b k).symm
def cxQPre (R G a b : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool := tabW2 R G a 0 0 b k
join_stages cxQLong cxQPre [cxQPre,tabW2,balQ0,balQ1,balQ2,balQ3,balQ4,balQ5,balQ6,balQ7,balQ8,balQ9,balQ10,balQ11,balQ12,balQ13,balQ14,balQ15,balQ16,balQ17,balQ18,q19]
cx_specialise cxQ cxQLong cxQPr
theorem cxQ_eq (R G a b : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    cxQ R G a b k = tabW2 R G a 0 0 b k := by
  exact (cxQPr R G a b k).symm
def cxChoose (R G zp zn sp sn : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  cond (Nat.beq zp 0) (cond (Nat.beq sn 0) (cxM R G zn sp k) (tabW2 R G zp zn sp sn k))
    (cond (Nat.beq zn 0) (cond (Nat.beq sn 0) (cxP R G zp sp k)
      (cond (Nat.beq sp 0) (cxQ R G zp sn k) (tabW2 R G zp zn sp sn k))) (tabW2 R G zp zn sp sn k))
private theorem cxChoose_aux (f : ℕ → ℕ → ℕ → ℕ → Bool) (zp zn sp sn : ℕ) :
    cond (Nat.beq zp 0) (cond (Nat.beq sn 0) (f 0 zn sp 0) (f zp zn sp sn))
      (cond (Nat.beq zn 0) (cond (Nat.beq sn 0) (f zp 0 sp 0)
       (cond (Nat.beq sp 0) (f zp 0 0 sn) (f zp zn sp sn))) (f zp zn sp sn)) =
        f zp zn sp sn := by
  cases ep : Nat.beq zp 0
  · cases en : Nat.beq zn 0
    · rfl
    · cases es : Nat.beq sn 0
      · cases et : Nat.beq sp 0
        · rfl
        · rw [Nat.eq_of_beq_eq_true en, Nat.eq_of_beq_eq_true et]
          rfl
      · rw [Nat.eq_of_beq_eq_true en, Nat.eq_of_beq_eq_true es]
        rfl
  · cases es : Nat.beq sn 0
    · rfl
    · rw [Nat.eq_of_beq_eq_true ep, Nat.eq_of_beq_eq_true es]
      rfl
theorem cxChoose_eq : cxChoose = tabW2 := by
  funext R G zp zn sp sn k
  unfold cxChoose
  rw [cxM_eq, cxP_eq, cxQ_eq]
  exact cxChoose_aux (fun a b c d => tabW2 R G a b c d k) zp zn sp sn
def cxJ (R G zp zn : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  cxChoose R G zp zn (Nat.sub (Nat.add G (Nat.mul 20 zn)) (Nat.mul 20 zp)) (Nat.sub (Nat.mul 20 zp) (Nat.add G (Nat.mul 20 zn))) k
theorem cxJ_eq : cxJ = w1J := by
  trans tabW1
  · unfold cxJ tabW1
    rw [cxChoose_eq]
  · exact tabW1_eq.trans w1J_eq.symm
def tabOJ (R G Tp Tn a n : ℕ) : Pk → (Pk → Bool) → Bool :=
  Nat.rec (motive := fun _ => Pk → (Pk → Bool) → Bool) (fun l k => k l)
    (fun i ih l k => cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add a i)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add a i))) Tp) fun p q ok K₁ K₀ =>
      Bool.rec (motive := fun _ => Bool) false (ih (Pk.one p q K₁ K₀ l) k)
        (Nat.ble ok 1393796574908163946345982392040522594123776)) n
def tabPJ (R G Tp Tn n : ℕ) : Pk → (Pk → Bool) → Bool :=
  Nat.rec (motive := fun _ => Pk → (Pk → Bool) → Bool) (fun l k => k l)
    (fun i ih l k => cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 7)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 7))) Tp) fun p0 q0 ok K0 D0 =>
      Bool.rec (motive := fun _ => Bool) false (cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 6)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 6))) Tp) fun p1 q1 ok K1 D1 =>
      Bool.rec (motive := fun _ => Bool) false (cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 5)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 5))) Tp) fun p2 q2 ok K2 D2 =>
      Bool.rec (motive := fun _ => Bool) false (cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 4)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 4))) Tp) fun p3 q3 ok K3 D3 =>
      Bool.rec (motive := fun _ => Bool) false (cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 3)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 3))) Tp) fun p4 q4 ok K4 D4 =>
      Bool.rec (motive := fun _ => Bool) false (cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 2)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 2))) Tp) fun p5 q5 ok K5 D5 =>
      Bool.rec (motive := fun _ => Bool) false (cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 1)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 1))) Tp) fun p6 q6 ok K6 D6 =>
      Bool.rec (motive := fun _ => Bool) false (cxJ R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 0)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 0))) Tp) fun p7 q7 ok K7 D7 =>
      Bool.rec (motive := fun _ => Bool) false (ih (Pk.many p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 l) k)
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776)) n
theorem tabOJ_eq : tabOJ = rowOJ := by unfold tabOJ rowOJ; rw [cxJ_eq]
theorem tabPJ_eq : tabPJ = rowPJ := by unfold tabPJ rowPJ; rw [cxJ_eq]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
open Rc
private theorem cxBle {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
/- Check a signed claim directly on natural numerators, at both endpoints.
   No sign or ordering condition on either endpoint is required. -/
private theorem cxZle (x y : ℤ) : zle x y = true ↔ x ≤ y := by
  refine ⟨zle_ok, fun h => ?_⟩
  cases x with
  | ofNat m => cases y with
    | ofNat n => exact Nat.ble_eq_true_of_le (Int.ofNat_le.mp h)
    | negSucc n => change (m : ℤ) ≤ Int.negSucc n at h; omega
  | negSucc m => cases y with
    | ofNat n => rfl
    | negSucc n => exact Nat.ble_eq_true_of_le (by omega : n ≤ m)
def cxClaim (V j : ℕ) := Nat.land (Nat.shiftRight V (Nat.mul 48 j)) 281474976710655
def cxLo (u d x p n : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul x d) (Nat.mul u n)) (Nat.add (Nat.mul 140737488355328 d) (Nat.mul u p))
def cxHi (u d x p n : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul 140737488355328 d) (Nat.mul u p)) (Nat.add (Nat.mul x d) (Nat.mul u n))
theorem cxLo_eq (u d x p n : ℕ) : cxLo u d x p n =
    zle (zm (zd x 140737488355328) (Int.ofNat d)) (zm (Int.ofNat u) (zd p n)) := by
  apply Bool.eq_iff_iff.mpr
  rw [cxLo, cxBle, cxZle, zm_eq, zm_eq, zd_sub, zd_sub]
  simp only [Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_coe, sub_mul, mul_sub]
  rw [← Int.ofNat_le]
  push_cast
  omega
theorem cxHi_eq (u d x p n : ℕ) : cxHi u d x p n =
    zle (zm (Int.ofNat u) (zd p n)) (zm (zd x 140737488355328) (Int.ofNat d)) := by
  apply Bool.eq_iff_iff.mpr
  rw [cxHi, cxBle, cxZle, zm_eq, zm_eq, zd_sub, zd_sub]
  simp only [Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_coe, sub_mul, mul_sub]
  rw [← Int.ofNat_le]
  push_cast
  omega
def cxUnder (u v d V j p n : ℕ) : Bool :=
  cond (cxLo u d (cxClaim V j) p n) (cxLo v d (cxClaim V j) p n) false
def cxAbove (u v d V j p n : ℕ) : Bool :=
  cond (cxHi u d (cxClaim V j) p n) (cxHi v d (cxClaim V j) p n) false
theorem cxUnder_eq (u v d V j p n : ℕ) :
    cxUnder u v d V j p n = under u v d (claim V j) (zd p n) := by
  unfold cxUnder under
  simp only [seqZ_eq, cxLo_eq, cxClaim, claim]
theorem cxAbove_eq (u v d V j p n : ℕ) :
    cxAbove u v d V j p n = above u v d (claim V j) (zd p n) := by
  unfold cxAbove above
  simp only [seqZ_eq, cxHi_eq, cxClaim, claim]

def cxconvK (l : Pk) : (Pq → Bool) → Bool :=
  Pk.rec (motive := fun _ => (Pq → Bool) → Bool) (fun k => k .nil)
    (fun p q K D _ ih k => ih fun l => ((fun (s : ℕ) (r : ℕ) (K : ℕ) => k (.one p s r K l)) (Nat.mul p q) (Nat.shiftLeft q 256) (Nat.add (Nat.shiftLeft K 4032) D)))
    (fun p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 _ ih k => ih fun l => ((fun (s0 : ℕ) (r0 : ℕ) (K0 : ℕ) (s1 : ℕ) (r1 : ℕ) (K1 : ℕ) (s2 : ℕ) (r2 : ℕ) (K2 : ℕ) (s3 : ℕ) (r3 : ℕ) (K3 : ℕ) (s4 : ℕ) (r4 : ℕ) (K4 : ℕ) (s5 : ℕ) (r5 : ℕ) (K5 : ℕ) (s6 : ℕ) (r6 : ℕ) (K6 : ℕ) (s7 : ℕ) (r7 : ℕ) (K7 : ℕ) => k (.many p0 s0 r0 K0 p1 s1 r1 K1 p2 s2 r2 K2 p3 s3 r3 K3 p4 s4 r4 K4 p5 s5 r5 K5 p6 s6 r6 K6 p7 s7 r7 K7 l)) (Nat.mul p0 q0) (Nat.shiftLeft q0 256) (Nat.add (Nat.shiftLeft K0 4032) D0) (Nat.mul p1 q1) (Nat.shiftLeft q1 256) (Nat.add (Nat.shiftLeft K1 4032) D1) (Nat.mul p2 q2) (Nat.shiftLeft q2 256) (Nat.add (Nat.shiftLeft K2 4032) D2) (Nat.mul p3 q3) (Nat.shiftLeft q3 256) (Nat.add (Nat.shiftLeft K3 4032) D3) (Nat.mul p4 q4) (Nat.shiftLeft q4 256) (Nat.add (Nat.shiftLeft K4 4032) D4) (Nat.mul p5 q5) (Nat.shiftLeft q5 256) (Nat.add (Nat.shiftLeft K5 4032) D5) (Nat.mul p6 q6) (Nat.shiftLeft q6 256) (Nat.add (Nat.shiftLeft K6 4032) D6) (Nat.mul p7 q7) (Nat.shiftLeft q7 256) (Nat.add (Nat.shiftLeft K7 4032) D7))) l
theorem cxconvK_eq : cxconvK = convK := by
  unfold cxconvK convK
  simp only [seqN_eq, seqZ_eq]
private theorem cxAbs (p n : ℕ) : zn (zd p n) = Nat.add (Nat.sub p n) (Nat.sub n p) := by
  rw [zn_eq, zd_sub, Nat.add_eq, Nat.sub_eq, Nat.sub_eq]
  omega
private theorem cxNeg (n : ℕ) : Int.negOfNat n = -(n:ℤ) := by cases n <;> rfl
private theorem cxMin (p n : ℕ) :
    zmin (zm (Int.ofNat 10) (zd p n)) = -(10 * (↑(n-p) : ℤ)) := by
  rw [zmin_eq, zm_eq, zd_sub, Int.ofNat_eq_coe]
  norm_num
  omega
private theorem cxMax (p n : ℕ) :
    zmax (zm (Int.ofNat 10) (zd p n)) = 10 * (↑(p-n) : ℤ) := by
  rw [zmax_eq, zm_eq, zd_sub, Int.ofNat_eq_coe]
  norm_num
  omega
def cxSide (u v d c E W V j p0 n0 p1 n1 p2 n2 p3 n3 : ℕ) : Bool :=
  ((fun w => cond
    (cxUnder u v d V j (Nat.mul (Nat.mul 480 p0) T70)
        (Nat.add (Nat.mul (Nat.add (Nat.mul 480 n0) (Nat.mul 10 (Nat.sub n2 p2))) T70) w))
    (cxAbove u v d V (Nat.succ j)
        (Nat.add (Nat.mul (Nat.add (Nat.mul 480 p0) (Nat.mul 10 (Nat.sub p2 n2))) T70) w)
        (Nat.mul (Nat.mul 480 n0) T70)) false)
    (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 80 (Nat.add (Nat.sub p1 n1) (Nat.sub n1 p1)))
        (Nat.add (Nat.sub p3 n3) (Nat.sub n3 p3))) W) T70) (Nat.mul c E)))
theorem cxSide_eq (u v d c E W V j p0 n0 p1 n1 p2 n2 p3 n3 : ℕ) :
    cxSide u v d c E W V j p0 n0 p1 n1 p2 n2 p3 n3 =
    sideQ u v d c E W V j (zd p0 n0) (zd p1 n1) (zd p2 n2) (zd p3 n3) := by
  have hl (w : ℕ) : zd (Nat.mul (Nat.mul 480 p0) T70)
        (Nat.add (Nat.mul (Nat.add (Nat.mul 480 n0) (Nat.mul 10 (Nat.sub n2 p2))) T70) w) =
      zsub (zm (za (zm (Int.ofNat 480) (zd p0 n0)) (zmin (zm (Int.ofNat 10) (zd p2 n2)))) (Int.ofNat T70)) w := by
    rw [cxMin]
    simp only [zd_sub, zsub, za_eq, zm_eq, cxNeg, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    push_cast
    ring
  have hh (w : ℕ) : zd (Nat.add (Nat.mul (Nat.add (Nat.mul 480 p0) (Nat.mul 10 (Nat.sub p2 n2))) T70) w)
        (Nat.mul (Nat.mul 480 n0) T70) =
      za (zm (za (zm (Int.ofNat 480) (zd p0 n0)) (zmax (zm (Int.ofNat 10) (zd p2 n2)))) (Int.ofNat T70)) (Int.ofNat w) := by
    rw [cxMax]
    simp only [zd_sub, za_eq, zm_eq, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    push_cast
    ring
  unfold cxSide sideQ
  simp only [seqN_eq, cxAbs, cxUnder_eq, cxAbove_eq, hl, hh]

def cxFin (u₁ u₂ V g T p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p6 n6 p7 n7 p8 n8 p9 n9 x₁₀ x₁₁ x₁₂ x₁₃ : ℕ) : Bool :=
  seqN (Nat.add (Nat.mul 16777216 (Nat.add (Nat.mul 3 g) RHQ)) (Nat.mul 50000000 (Nat.add x₁₀ (Nat.add g T)))) fun e =>
  cond (cxUnder u₁ u₂ 1834798892792057209327510094086184134055641229471095277122919208290581091295824094650792928192204719207219200000000 V 0 (Nat.mul 16777216 p1) (Nat.add (Nat.mul 16777216 n1) e))
    (cond (cxAbove u₁ u₂ 1834798892792057209327510094086184134055641229471095277122919208290581091295824094650792928192204719207219200000000 V 1 (Nat.add (Nat.mul 16777216 p1) e) (Nat.mul 16777216 n1))
      (cond (cxAbove u₁ u₂ 36695977855841144186550201881723682681112824589421905542458384165811621825916481893015858563844094384144384 V 6 (Nat.add x₁₃ (Nat.add g T)) 0)
        (cond (cxSide u₁ u₂ 72147228142812156762292620915619298045682302168770620048916579940718913439497876720220619205202597086778590494720000000000000000000 1966080000000000000000000 (Nat.add x₁₁ (Nat.add (Nat.mul 100 g) T))
            (Nat.add (Nat.mul 163300 g) (Nat.mul 571 RHQ)) V 2 p2 n2 p3 n3 p4 n4 p0 n0)
          (cxSide u₁ u₂ 3522813874160749841908819380645473537386831160584502932076004879917915695287982261729522422129033060877860864000000000000000000000000 96000000000000000000000000 (Nat.add x₁₂ (Nat.add (Nat.mul 100 g) T))
            (Nat.add (Nat.mul 7973000 g) (Nat.mul 571 RHQ)) V 4 p6 n6 p7 n7 p8 n8 p9 n9)
          false) false) false) false
theorem cxFin_eq (u₁ u₂ V g T p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p6 n6 p7 n7 p8 n8 p9 n9 x₁₀ x₁₁ x₁₂ x₁₃ : ℕ) :
    cxFin u₁ u₂ V g T p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p6 n6 p7 n7 p8 n8 p9 n9 x₁₀ x₁₁ x₁₂ x₁₃ =
    finQ u₁ u₂ V g T (zd p0 n0) (zd p1 n1) (zd p2 n2) (zd p3 n3) (zd p4 n4) (zd p6 n6) (zd p7 n7) (zd p8 n8) (zd p9 n9) x₁₀ x₁₁ x₁₂ x₁₃ := by
  have hl (e : ℕ) : zd (Nat.mul 16777216 p1) (Nat.add (Nat.mul 16777216 n1) e) =
      zsub (zm (Int.ofNat 16777216) (zd p1 n1)) e := by
    simp only [zd_sub, zsub, za_eq, zm_eq, cxNeg, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  have hh (e : ℕ) : zd (Nat.add (Nat.mul 16777216 p1) e) (Nat.mul 16777216 n1) =
      za (zm (Int.ofNat 16777216) (zd p1 n1)) (Int.ofNat e) := by
    simp only [zd_sub, za_eq, zm_eq, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  have hz (x : ℕ) : zd x 0 = Int.ofNat x := by rw [zd_sub]; simp
  unfold cxFin finQ
  simp only [seqN_eq, cxUnder_eq, cxAbove_eq, cxSide_eq, hl, hh, hz]

def cxtrgQ (n₀ V X Y dl VK NK V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13 N0 N1 N2 N3 N4 N5 N6 N7 N8 N9 N10 N11 N12 N13 i : ℕ) : Bool :=
  ((fun (N : ℕ) => ((fun (e : ℕ) (u₁ : ℕ) (u₂ : ℕ) (f5 : ℕ) (g : ℕ) => ((fun (p0 n0 : ℕ) (p1 n1 : ℕ) (p2 n2 : ℕ) (p3 n3 : ℕ) (p4 n4 : ℕ) (p6 n6 : ℕ) (p7 n7 : ℕ) (p8 n8 : ℕ) (p9 n9 : ℕ) (x10 : ℕ) (x11 : ℕ) (x12 : ℕ) (x13 : ℕ) => cxFin u₁ u₂ (Nat.land (Nat.shiftRight V (Nat.mul 336 i)) M336) g (Nat.add RHQ (Nat.mul (tailA X Y e) 4722366482869645213696)) p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p6 n6 p7 n7 p8 n8 p9 n9 x10 x11 x12 x13) (Nat.add (fd V0 (Nat.succ i)) N5) (Nat.add f5 N0) (Nat.add (fd V1 (Nat.succ i)) N5) (Nat.add f5 N1) (Nat.add (fd V2 (Nat.succ i)) N5) (Nat.add f5 N2) (Nat.add (fd V3 (Nat.succ i)) N5) (Nat.add f5 N3) (Nat.add (fd V4 (Nat.succ i)) N5) (Nat.add f5 N4) (Nat.add (fd V6 (Nat.succ i)) N5) (Nat.add f5 N6) (Nat.add (fd V7 (Nat.succ i)) N5) (Nat.add f5 N7) (Nat.add (fd V8 (Nat.succ i)) N5) (Nat.add f5 N8) (Nat.add (fd V9 (Nat.succ i)) N5) (Nat.add f5 N9) (Nat.sub (Nat.add (fd V10 (Nat.succ i)) N5) (Nat.add f5 N10)) (Nat.sub (Nat.add (fd V11 (Nat.succ i)) N5) (Nat.add f5 N11)) (Nat.sub (Nat.add (fd V12 (Nat.succ i)) N5) (Nat.add f5 N12)) (Nat.sub (Nat.add (fd V13 (Nat.succ i)) N5) (Nat.add f5 N13)))) (Nat.land N M160) (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 160) M64)) (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 224) M64)) (fd V5 (Nat.succ i)) (Nat.succ (Nat.shiftRight (Nat.sub (fd VK (Nat.succ i)) NK) dl)))) (nodE (Nat.add n₀ i)))
theorem cxtrgQ_eq : cxtrgQ = trgQ := by
  unfold cxtrgQ trgQ
  simp only [seqN_eq, seqZ_eq, cxFin_eq]
def cxnodesQ (n₀ V X Y dl k : ℕ) (z : Zl) : Bool :=
  ((fun (V0 : ℕ) (V1 : ℕ) (V2 : ℕ) (V3 : ℕ) (V4 : ℕ) (V5 : ℕ) (V6 : ℕ) (V7 : ℕ) (V8 : ℕ) (V9 : ℕ) (V10 : ℕ) (V11 : ℕ) (V12 : ℕ) (V13 : ℕ) (VK : ℕ) => ((fun (N0 : ℕ) (N1 : ℕ) (N2 : ℕ) (N3 : ℕ) (N4 : ℕ) (N5 : ℕ) (N6 : ℕ) (N7 : ℕ) (N8 : ℕ) (N9 : ℕ) (N10 : ℕ) (N11 : ℕ) (N12 : ℕ) (N13 : ℕ) (NK : ℕ) => every k fun i => cxtrgQ n₀ V X Y dl VK NK V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12 V13 N0 N1 N2 N3 N4 N5 N6 N7 N8 N9 N10 N11 N12 N13 i) (fd V0 0) (fd V1 0) (fd V2 0) (fd V3 0) (fd V4 0) (fd V5 0) (fd V6 0) (fd V7 0) (fd V8 0) (fd V9 0) (fd V10 0) (fd V11 0) (fd V12 0) (fd V13 0) (fd VK 0))) (comb 4032 0 z) (comb 4320 288 z) (comb 4608 576 z) (comb 4896 864 z) (comb 5184 1152 z) (comb 5472 1440 z) (comb 5760 1728 z) (comb 6048 2016 z) (comb 6336 2304 z) (comb 6624 2592 z) (comb 6912 2880 z) (comb 7200 3168 z) (comb 7488 3456 z) (comb 7776 3744 z) (combK z))
theorem cxnodesQ_eq : cxnodesQ = nodesQ := by
  unfold cxnodesQ nodesQ
  simp only [seqN_eq, seqZ_eq, cxtrgQ_eq]
def testTabQ (D : Dz) (K dl : ℕ) (R G : ℕ) (lo : ℤ) (a b n₀ V k : ℕ) : Bool :=
  cond (cond (rangeA R G lo (Nat.add (Nat.mul 8 a) b) n₀ k) (cond (Nat.ble k K) (cond (Nat.ble (Nat.add n₀ 20) 179) (cond (Nat.ble 12 dl) (Nat.ble dl 60) false) false) false) false)
    (seqN (cX R G lo (Nat.add (Nat.mul 8 a) b)) fun X => seqN (cY R G lo) fun Y =>
     tabOJ R G (Int.toNat (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b)))) (Int.toNat (Int.neg (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b))))) (Nat.mul 8 a) b Pk.nil
      fun l => tabPJ R G (Int.toNat (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b)))) (Int.toNat (Int.neg (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b))))) a l
        fun l => cxconvK l fun l => seqN (Nat.land (nodE (Nat.add n₀ 20)) M160) fun E => mkZ E l D (cxnodesQ n₀ V X Y dl k)) false
theorem testTabQ_eq : testTabQ = pieceQ := by unfold testTabQ pieceQ; rw [tabOJ_eq,tabPJ_eq,cxconvK_eq,cxnodesQ_eq]
def testTabA (R G : ℕ) (lo : ℤ) (a b n₀ V k : ℕ) : Bool :=
  cond (rangeA R G lo (Nat.add (Nat.mul 8 a) b) n₀ k)
    (seqN (cX R G lo (Nat.add (Nat.mul 8 a) b)) fun X => seqN (cY R G lo) fun Y =>
     tabOJ R G (Int.toNat (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b)))) (Int.toNat (Int.neg (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b))))) (Nat.mul 8 a) b Pk.nil
      fun l => tabPJ R G (Int.toNat (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b)))) (Int.toNat (Int.neg (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b))))) a l
        fun l => nodesA l n₀ V X Y k) false
theorem testTabA_eq : testTabA = pieceA := by unfold testTabA pieceA; rw [tabOJ_eq,tabPJ_eq]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rq
