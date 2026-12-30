/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.EB_M
public import Wits.Packets

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Wits.I94
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import WitsBenchmark.PracRuleTruncate
public import Wits.Benchmark
public import Wits.Compactness

/- Source module: EN -/
@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 20000
/-! Endpoint matrix, part 4: the program evaluated at one node of the grid. All numbers are in units 2^-40. -/
namespace Wits.Gaussian.V14.Red.EP
/-- polynomial with natural coefficients, lowest first -/
def hr (L : List Nat) (m : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.mul m ih)) L
def packL (X : Nat) (L : List Nat) : Nat := hr L X
/-- constants of one cell in one orientation; polynomial coefficients in units 2^-130 -/
structure CD where
  neg : Bool
  sg : Nat
  pp : List Nat
  pn : List Nat
  ap : List Nat
  an : List Nat
  bp : List Nat
  bn : List Nat
  lp : List Nat
  ln : List Nat
  rp : List Nat
  rn : List Nat
  elp : Nat
  eln : Nat
  erp : Nat
  ern : Nat
def poly (p n : List Nat) (m : Nat) : B3 := ⟨Nat.shiftRight (hr p m) 90,Nat.shiftRight (hr n m) 90,3⟩
def dN : Nat := 151182848820
def d2N : Nat := 20787641713
def etN (sg m : Nat) : Nat :=
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul sg 102) (Nat.add (Nat.mul 16 m) 275)) 200000)
    (Nat.div (Nat.mul (Nat.pow m 7) 21426371106959261696) 6700000000000000000000000000000)) 6597074
def epN (et : Nat) : Nat := Nat.add (Nat.add 5178699769 et) (Nat.div et 200)
/-- v*e/(1-ep), rounded up -/
def rel (v e ep : Nat) : Nat := Nat.add (Nat.div (Nat.mul v e) (Nat.sub S ep)) 1
def mag (b : B3) : Nat := Nat.add (Nat.add b.p b.n) b.r
/-- the values of one cell at one node -/
structure CV where
  q : B3
  A : B3
  B : B3
  gl : B3
  gr : B3
  l : Nat
  r : Nat
  et : Nat
  ep : Nat
def cellK4 (d : CD) (q A B gl : B3) (l et ep m : Nat) (k : CV → Nat) : Nat :=
  fz (poly d.rp d.rn m) fun r => fz (div3 r q) fun h => fz (wid h (rel (mag h) (Nat.add et ep) ep)) fun gr => bnd (Nat.add r.p 3) fun rk => k ⟨q,A,B,gl,gr,l,rk,et,ep⟩
def cellK3 (d : CD) (q A B : B3) (et ep m : Nat) (k : CV → Nat) : Nat :=
  fz (poly d.lp d.ln m) fun l => fz (div3 l q) fun g => fz (wid g (rel (mag g) (Nat.add et ep) ep)) fun gl => bnd (Nat.add l.p 3) fun lk => cellK4 d q A B gl lk et ep m k
def cellK2 (d : CD) (q A : B3) (et ep m : Nat) (k : CV → Nat) : Nat :=
  fz (div3 (poly d.bp d.bn m) q) fun b => fz (wid b (Nat.add (Nat.add (Nat.div (Nat.mul 11 d.sg) 40) 1) (rel d2N ep ep))) fun B => cellK3 d q A B et ep m k
def cellK1 (d : CD) (q : B3) (et ep m : Nat) (k : CV → Nat) : Nat :=
  fz (div3 (poly d.ap d.an m) q) fun a => fz (wid a (Nat.add d.sg (rel (Nat.add dN (mag a)) ep ep))) fun A => cellK2 d q A et ep m k
def cellK (d : CD) (m : Nat) (k : CV → Nat) : Nat :=
  bnd (etN d.sg m) fun et => bnd (epN et) fun ep => fz (poly d.pp d.pn m) fun q => cellK1 d q et ep m k
def sgB (neg : Bool) (v : Nat) : B3 := Bool.rec (motive := fun _ => B3) ⟨v,0,1⟩ ⟨0,v,1⟩ neg
/-- bulk derivative over the share -/
def jB (nu x : B3) (v : CV) (k : B3 → B3 → Nat) : Nat :=
  fz (add3 one3 (mul3 nu x)) fun t => fz (add3 t (add3 (mul3 v.A (add3 x (neg3 nu))) (neg3 v.B))) fun j => k t j
/-- both test radii for the bulk rows -/
def kfN (t nu : B3) (xq : Nat) : Nat :=
  Nat.add (Nat.add (mag t) (Nat.add (shr (Nat.mul nu.r xq)) 1)) (Nat.add (shr (Nat.mul dN (Nat.add (Nat.add xq (Nat.add nu.p nu.n)) dN))) 1)
def beN (nu : B3) (sg xq : Nat) : Nat :=
  Nat.add (shr (Nat.mul (Nat.add nu.r sg) (Nat.add xq dN))) (Nat.add (shr (Nat.mul (Nat.add (Nat.add nu.p nu.n) dN) sg)) 2)
def kbN (kap kf : Nat) : Nat := Nat.add (shr (Nat.mul kap kf)) 1
def rkN (kap kf be et : Nat) : Nat := Nat.add (shr (Nat.mul kap (Nat.add (Nat.add (shr (Nat.mul et (Nat.add kf be))) 1) be))) 1
def KL : List Nat := [1361129467683753853853498429727072845824, 1497242414452129239238848272699780131, 823483327948671081581366549984880, 301943886914512729913167734995, 83034568901491000726121128, 18267605158328020159747, 3349060945693470363]
/-- six centres and radii -/
structure FV where
  a0 : B3
  a1 : B3
  a2 : B3
  a3 : B3
  a4 : B3
  a5 : B3
def cen (F : FV) : List Nat := [F.a0.p,F.a0.n,F.a1.p,F.a1.n,F.a2.p,F.a2.n,F.a3.p,F.a3.n,F.a4.p,F.a4.n,F.a5.p,F.a5.n]
def rad (F : FV) : List Nat := [F.a0.r,F.a1.r,F.a2.r,F.a3.r,F.a4.r,F.a5.r]
def mags (F : FV) : List Nat := [mag F.a0,mag F.a1,mag F.a2,mag F.a3,mag F.a4,mag F.a5]
def X : Nat := 1766847064778384329583297500742918515827483896875618958121606201292619776
def Y : Nat := 94971145180789141405469863695884969990692470634685116742800956330585166286696033875105787408321105016172948848387979899381078776548058719274153038481919330076987462588432197778346974895637755344856609332899271782077461008182119361693275785914457910967149403472811089067095457018656127063791202559391107981952290497413671516189054715030212151457729925746607341068107450556036691253445520158175442766273106804460580598760425795931407058821363012979657287013264796313022267140908229491284859997425339970007394059640858536497878915778164024704513828250590897948604589281308443672576
def geo (a : Nat) : Nat := Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a 1)))))))))))))
/-- one row of six radii -/
def rowN (kb rk ke R M : Nat) : Nat := Nat.add (Nat.add (Nat.mul kb R) (Nat.mul rk M)) (Nat.mul (Nat.mul 64 ke) (packL X [1,1,1,1,1,1]))
/-- everything that one cell contributes as a test cell: 24 groups of 8 digits, then 18 radii and 6 slope digits; the third number bounds all sizes -/
def test4 (v : CV) (F V : FV) (m ph kap kf be : Nat) (dl dr sl sr : B3) (R M el er : Nat) (k : Nat → Nat → Nat → Nat) : Nat :=
  k (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul ph (geo (Nat.mul m X))))
    (Nat.add (Nat.mul ph (rowN (kbN kap kf) (rkN kap kf be v.et) kap R M))
     (Nat.add (Nat.mul (Nat.pow X 6) (Nat.mul ph (rowN (kbN v.l (Nat.add dl.p dl.n)) (rkN v.l (Nat.add dl.p dl.n) dl.r v.et) v.l R M)))
     (Nat.add (Nat.mul (Nat.pow X 12) (Nat.mul ph (rowN (kbN v.r (Nat.add dr.p dr.n)) (rkN v.r (Nat.add dr.p dr.n) dr.r v.et) v.r R M)))
      (Nat.mul (Nat.pow X 18) (packL X [Nat.mul el sl.p,Nat.mul el sl.n,Nat.mul el (Nat.add (Nat.add (shr (Nat.mul v.et (mag sl))) 1) sl.r),
        Nat.mul er sr.p,Nat.mul er sr.n,Nat.mul er (Nat.add (Nat.add (shr (Nat.mul v.et (mag sr))) 1) sr.r)])))))
    (Nat.add (packL 1 (cen V)) (Nat.add (Nat.add (mag sl) (mag sr)) (Nat.add (Nat.add kap (Nat.add kf be)) (Nat.add (Nat.add (mag dl) (mag dr)) (Nat.add v.l v.r)))))
def test3 (v : CV) (F V : FV) (m ph kap kf be : Nat) (dl dr sl sr : B3) (k : Nat → Nat → Nat → Nat) : Nat :=
  bnd (packL X (rad F)) fun R => bnd (packL X (mags F)) fun M => bnd (Nat.mul ph v.l) fun el => bnd (Nat.mul ph v.r) fun er =>
  test4 v F V m ph kap kf be dl dr sl sr R M el er k
def slB (dl x e : B3) : B3 := mul3 dl (add3 one3 (frac (mul3 dl (add3 x (neg3 e))) 1 2))
def test2 (d : CD) (v : CV) (nu x t : B3) (F V : FV) (m xq ph : Nat) (k : Nat → Nat → Nat → Nat) : Nat :=
  bnd (Nat.add (Nat.shiftRight (hr KL m) 90) 4) fun kap => bnd (kfN t nu xq) fun kf => bnd (beN nu d.sg xq) fun be =>
  fz (add3 nu ⟨d.elp,d.eln,Nat.add d.sg 1⟩) fun dl => fz (add3 nu ⟨d.erp,d.ern,Nat.add d.sg 1⟩) fun dr =>
  fz (slB dl x ⟨d.elp,d.eln,Nat.add d.sg 1⟩) fun sl => fz (slB dr x ⟨d.erp,d.ern,Nat.add d.sg 1⟩) fun sr => test3 v F V m ph kap kf be dl dr sl sr k
def test1 (nu : B3) (F : FV) (v0 v1 v2 : B3) (k : FV → Nat) : Nat :=
  fz (mul3 nu F.a3) fun v3 => fz (mul3 nu F.a4) fun v4 => fz (mul3 nu F.a5) fun v5 => k ⟨v0,v1,v2,v3,v4,v5⟩
def testV (nu : B3) (F : FV) (k : FV → Nat) : Nat :=
  fz (mul3 nu F.a0) fun v0 => fz (mul3 nu F.a1) fun v1 => fz (mul3 nu F.a2) fun v2 => test1 nu F v0 v1 v2 k
def testK (d : CD) (v : CV) (nu x t : B3) (m xq ph : Nat) (F : FV) (k : Nat → Nat → Nat → Nat) : Nat :=
  testV nu F fun V => test2 d v nu x t F V m xq ph k
/-- table of exp(-(m/125)^2/2), 101 bits per entry -/
def phT (T m : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 101 m)) 2535301200456458802993406410751
/-- constants of a block -/
structure WD where
  l : CD
  r : CD
  MR : Nat
  G : B3
  eF : Nat
  FM : List Nat
def excess (L M : List Nat) : Nat := List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun a _ ih M => Nat.add (Nat.sub a (List.headD M 0)) (ih (List.tailD M []))) L M
def okq (q : B3) : Nat := Nat.add q.n (Nat.sub 4 q.p)
/-- the three functionals of a cell -/
def fun3 (d : CD) (s nu j : B3) (v : CV) (k : B3 → B3 → B3 → Nat) : Nat :=
  fz (mul3 s j) fun a0 => fz (add3 nu ⟨d.elp,d.eln,d.sg⟩) fun el => fz (add3 nu ⟨d.erp,d.ern,d.sg⟩) fun er =>
  fz (mul3 s (mul3 v.gl el)) fun a1 => fz (mul3 s (mul3 v.gr er)) fun a2 => k a0 a1 a2
/-- all conditions on one node: sizes, denominators, suprema -/
def szB (z : Nat) (F : FV) : Nat := Nat.shiftRight (Nat.add z (Nat.add (packL 1 (cen F)) (packL 1 (mags F)))) 52
def okc (v : CV) : Nat := Nat.add (okq v.q) (Nat.sub (Nat.add v.ep 1) S)
def nd6 (w : WD) (vl vr : CV) (u : B3) (F : FV) (phl b1 r1 z1 b2 r2 z2 : Nat) : Nat :=
  Nat.add b1 (Nat.add (Nat.mul (Nat.pow Y 24) b2) (Nat.mul (Nat.pow Y 48) (Nat.add r1 (Nat.add (Nat.mul (Nat.pow X 24) r2) (Nat.mul (Nat.pow X 48)
    (Nat.add (Nat.add (szB (Nat.add z1 z2) F) (Nat.add u.n (Nat.sub (Nat.add u.r 1) (Nat.add S u.p))))
      (Nat.add (excess (mags F) w.FM) (Nat.add (Nat.add (okc vl) (okc vr)) (Nat.sub 1 phl)))))))))
def nd5 (w : WD) (vl vr : CV) (u nl nr xl xr tl tr : B3) (m mr phl phr ql qr : Nat) (F : FV) : Nat :=
  testK w.l vl nl xl tl m ql phl F fun b1 r1 z1 => testK w.r vr nr xr tr mr qr phr F fun b2 r2 z2 => nd6 w vl vr u F phl b1 r1 z1 b2 r2 z2
def nd4 (w : WD) (vl vr : CV) (u sl sr nl nr xl xr : B3) (m mr phl phr ql qr : Nat) : Nat :=
  jB nl xl vl fun tl jl => jB nr xr vr fun tr jr =>
  fun3 w.l sl nl jl vl fun a0 a1 a2 => fun3 w.r sr nr jr vr fun a3 a4 a5 => nd5 w vl vr u nl nr xl xr tl tr m mr phl phr ql qr ⟨a0,a1,a2,a3,a4,a5⟩
def nd3 (w : WD) (vl vr : CV) (u sl sr : B3) (m mr phl phr : Nat) : Nat :=
  fz (wid (neg3 (add3 (mul3 sl vl.A) (mul3 sr (add3 w.G vr.A)))) (Nat.add (Nat.mul 128 w.eF) 1)) fun nl => fz (add3 nl w.G) fun nr =>
  bnd (Nat.div (Nat.mul m S) 125) fun ql => bnd (Nat.div (Nat.mul mr S) 125) fun qr =>
  nd4 w vl vr u sl sr nl nr (sgB w.l.neg ql) (sgB w.r.neg qr) m mr phl phr (Nat.add ql 1) (Nat.add qr 1)
def nd2 (w : WD) (vl vr : CV) (m mr phl phr : Nat) : Nat :=
  bnd (Nat.div (Nat.mul phr w.MR) phl) fun lm => fz (div3 (mul3 ⟨lm,0,Nat.add (Nat.shiftRight lm 16) 3⟩ vr.q) vl.q) fun u0 =>
  fz (wid u0 (rel (mag u0) (Nat.add vl.ep vr.ep) vl.ep)) fun u =>
  fz (div3 one3 ⟨Nat.add S u.p,0,u.r⟩) fun s0 => fz (wid s0 w.eF) fun sl => fz (wid (add3 one3 (neg3 s0)) w.eF) fun sr => nd3 w vl vr u sl sr m mr phl phr
/-- the packed contribution of one node -/
def nd (T : Nat) (w : WD) (m mr : Nat) : Nat :=
  bnd (phT T m) fun phl => bnd (phT T mr) fun phr => cellK w.l m fun vl => cellK w.r mr fun vr => nd2 w vl vr m mr phl phr
def z3 : B3 := ⟨0,0,0⟩
def ne6 (w : WD) (vl : CV) (F : FV) (phl b1 r1 z1 : Nat) : Nat :=
  Nat.add b1 (Nat.mul (Nat.pow Y 48) (Nat.add r1 (Nat.mul (Nat.pow X 48) (Nat.add (szB z1 F) (Nat.add (excess (mags F) w.FM) (Nat.add (okc vl) (Nat.sub 1 phl)))))))
def ne4 (w : WD) (vl : CV) (sl nl xl : B3) (m phl ql : Nat) : Nat :=
  jB nl xl vl fun tl jl => fun3 w.l sl nl jl vl fun a0 a1 a2 => testK w.l vl nl xl tl m ql phl ⟨a0,a1,a2,z3,z3,z3⟩ fun b1 r1 z1 => ne6 w vl ⟨a0,a1,a2,z3,z3,z3⟩ phl b1 r1 z1
def ne2 (w : WD) (vl : CV) (m phl : Nat) : Nat :=
  fz (wid one3 w.eF) fun sl => fz (wid (neg3 (mul3 sl vl.A)) (Nat.add (Nat.mul 128 w.eF) 1)) fun nl =>
  bnd (Nat.div (Nat.mul m S) 125) fun ql => ne4 w vl sl nl (sgB w.l.neg ql) m phl (Nat.add ql 1)
/-- the packed contribution of one node beyond the outermost cell -/
def nd1 (T : Nat) (w : WD) (m : Nat) : Nat := bnd (phT T m) fun phl => cellK w.l m fun vl => ne2 w vl m phl
/-- sum over the nodes i < n of a block -/
def runN (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
end Wits.Gaussian.V14.Red.EP
end

/- Source module: V14BridgeTailAllocation -/
@[expose] public section

/- The observation allocation inequality in Appendix E, before discretization.
   No price, grid or asymmetry assumptions. Lower bounds may discard
   observations, and lambda can strictly exceed group mass / share. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Allocation
open Packet
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {p H h T : ℝ → ℝ} {C L K α : ℝ} {O A : Set ℝ}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def lost (p H h : ℝ → ℝ) (y : ℝ) := p y*(h y-H y)^2
def charge (p H : ℝ → ℝ) (L v y : ℝ) :=
  φ v y*p y/(p y+L*φ v y)*(v-H y)^2
def price (O : Set ℝ) (p H : ℝ → ℝ) (L K x v : ℝ) :=
  K*(v-x)^2 + ∫ y in O, charge p H L v y

structure Model (p H h : ℝ → ℝ) : Prop where
  pos : ∀ y, 0 < p y
  integrable : Integrable (lost p H h)
  hm : Measurable h
  hi : ∀ v, Integrable (fun z => (v-h (v+z))^2) noise

theorem charge_lower (hp : ∀ y, 0 < p y) (hL : 0 < L) (v y : ℝ) :
    0 ≤ charge p H L v y := by
  exact mul_nonneg (div_nonneg (mul_nonneg (phi_pos v y).le (hp _).le)
    (add_nonneg (hp _).le (mul_nonneg hL.le (phi_pos v y).le))) (sq_nonneg _)

theorem quadratic (hp : ∀ y, 0 < p y) (hL : 0 < L) (v y : ℝ) :
    charge p H L v y ≤ (v-h y)^2*φ v y + L⁻¹*lost p H h y := by
  have ha := Packet.square (p y) (L*φ v y) (H y) v (h y) (hp y)
    (mul_pos hL (phi_pos v y)).le
  have hz := mul_nonneg (add_pos (hp y) (mul_pos hL (phi_pos v y))).le
    (sq_nonneg (h y-mean (p y) (L*φ v y) (H y) v))
  have hb : harm (p y) (L*φ v y)*(v-H y)^2 ≤ p y*(h y-H y)^2+L*φ v y*(v-h y)^2 :=
    le_trans (le_add_of_nonneg_right hz) ha.symm.le
  have he : harm (p y) (L*φ v y)*(v-H y)^2 = L*charge p H L v y := by
    unfold harm charge
    ring
  rw [he] at hb
  apply le_of_mul_le_mul_left _ hL
  rw [mul_add,←mul_assoc L L⁻¹,mul_inv_cancel₀ hL.ne',one_mul,lost]
  linarith only [hb]

theorem integrate {f g r : ℝ → ℝ} {d : ℝ} (hf : Integrable f) (hg : Integrable g)
    (hn : ∀ y, 0 ≤ f y) (hr : ∀ y, 0 ≤ r y) (hb : ∀ y, r y ≤ f y + d*g y) (O : Set ℝ) :
    (∫ y in O, r y) ≤ (∫ y, f y) + d*(∫ y in O, g y) := by
  have hu : (∫ y in O, r y) ≤ (∫ y in O, f y + d*g y) :=
    integral_mono_of_nonneg (.of_forall hr) ((hf.add (hg.const_mul d)).integrableOn)
      (.of_forall hb)
  have hc : IntegrableOn (fun y => d*g y) O := (hg.const_mul d).integrableOn
  rw [integral_add hf.integrableOn hc,integral_const_mul] at hu
  exact hu.trans (add_le_add (setIntegral_le_integral hf (.of_forall hn)) le_rfl)

theorem price_le (m : Model p H h) (hL : 0 < L) (v x K : ℝ) (O : Set ℝ) :
    price O p H L K x v ≤ row K (R h) x v + L⁻¹*(∫ y in O, lost p H h y) := by
  have hi := translated_int v m.hm (m.hi v)
  have hg := integrate (r:=charge p H L v) (d:=L⁻¹) hi m.integrable
    (fun y => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
    (charge_lower (H:=H) m.pos hL v) (quadratic (H:=H) (h:=h) m.pos hL v) O
  rw [←translated v m.hm] at hg
  unfold price row
  rw [add_assoc]
  exact add_le_add le_rfl hg

def sideCost (μ : Measure ℝ) (K : ℝ) (T h : ℝ → ℝ) (A : Set ℝ) :=
  ∫ x in A, row K (R h) x (T x) ∂μ
def debit (p H h : ℝ → ℝ) (O : Set ℝ) := ∫ y in O, lost p H h y

theorem debit_nn (m : Model p H h) (O : Set ℝ) : 0 ≤ debit p H h O :=
  integral_nonneg (fun y => mul_nonneg (m.pos y).le (sq_nonneg _))

theorem group (m : Model p H h) (ha : Admissible μ T h)
    (hL : 0 < L) (hm : μ.real A ≤ α*L)
    {f : ℝ → ℝ} (hi : IntegrableOn f A μ)
    (hl : ∀ᵐ x ∂μ.restrict A, f x ≤ price O p H L K x (T x)) :
    (∫ x in A, f x ∂μ) ≤ sideCost μ K T h A + α*debit p H h O := by
  let b := debit p H h O
  let g := fun x => row K (R h) x (T x)
  have hg : IntegrableOn g A μ := (row_int ha K).integrableOn
  have hu : (∫ x in A, f x ∂μ) ≤ ∫ x in A, g x + L⁻¹*b ∂μ := by
    apply integral_mono_ae hi (hg.add (integrable_const _))
    filter_upwards [hl] with x hx
    exact hx.trans (price_le m hL _ _ _ _)
  rw [integral_add hg (integrable_const _),setIntegral_const,smul_eq_mul,←mul_assoc] at hu
  have hx : μ.real A*L⁻¹ ≤ α := by rw [←div_eq_mul_inv, div_le_iff₀ hL]; exact hm
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (debit_nn m O)))

end Wits.Gaussian.V14.Allocation
end
end

/- Source module: V14BridgeTailRays -/
@[expose] public section

/- Combining the two groups on each of the two sides.
   The full receiver never occurs in a group's input inequalities.
   This includes the empty-group case without division by its mass. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Allocation
variable {p H h T : ℝ → ℝ} {K α b : ℝ} {O D A B : Set ℝ}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

structure Group (μ : Measure ℝ) (K : ℝ) (T p H : ℝ → ℝ) (O : Set ℝ) (α : ℝ) where
  A : Set ℝ
  L : ℝ
  f : ℝ → ℝ
  meas : MeasurableSet A
  pos : 0 < L
  mass : μ.real A ≤ α*L
  int : IntegrableOn f A μ
  rows : ∀ᵐ x ∂μ.restrict A, f x ≤ price O p H L K x (T x)

def Group.sum (g : Group μ K T p H O α) := ∫ x in g.A, g.f x ∂μ

structure Ray (μ : Measure ℝ) (K : ℝ) (T p H : ℝ → ℝ) (O : Set ℝ) where
  low : Group μ K T p H O 0.0004
  high : Group μ K T p H O 0.9996
  split : Disjoint low.A high.A

def Ray.states (r : Ray μ K T p H O) := r.low.A ∪ r.high.A
def Ray.sum (r : Ray μ K T p H O) := r.low.sum+r.high.sum

omit [IsProbabilityMeasure μ] in
theorem side_union (ha : Admissible μ T h) (hm : MeasurableSet B) (hs : Disjoint A B) :
    sideCost μ K T h A + sideCost μ K T h B = sideCost μ K T h (A ∪ B) :=
  (setIntegral_union hs hm (row_int ha K).integrableOn (row_int ha K).integrableOn).symm

theorem Ray.bound (r : Ray μ K T p H O) (m : Model p H h) (ha : Admissible μ T h) :
    r.sum ≤ sideCost μ K T h r.states + debit p H h O := by
  have hb (α : ℝ) (g : Group μ K T p H O α) :
      g.sum ≤ sideCost μ K T h g.A + α*debit p H h O :=
    group m ha g.pos g.mass g.int g.rows
  unfold Ray.sum Ray.states
  rw [← side_union ha r.high.meas r.split]
  linarith only [hb _ r.low,hb _ r.high]

theorem both (r : Ray μ K T p H O) (s : Ray μ K T p H Oᶜ)
    (ho : MeasurableSet O) (hd : Disjoint r.states s.states)
    (hs : r.states ∪ s.states ⊆ Dᶜ)
    (hk : 0 ≤ K) (m : Model p H h) (ha : Admissible μ T h) :
    r.sum+s.sum ≤ (∫ y, lost p H h y) + sideCost μ K T h Dᶜ := by
  have h₁ := r.bound m ha
  have h₂ := s.bound m ha
  have h₃ : debit p H h O + debit p H h Oᶜ = ∫ y, lost p H h y :=
    integral_add_compl ho m.integrable
  have h₄ : sideCost μ K T h r.states + sideCost μ K T h s.states ≤
      sideCost μ K T h Dᶜ := by
    rw [side_union ha (show MeasurableSet s.states from s.low.meas.union s.high.meas) hd]
    apply setIntegral_mono_set (row_int ha K).integrableOn _ (.of_forall fun _ hx => hs hx)
    filter_upwards with x
    exact add_nonneg (mul_nonneg hk (sq_nonneg _)) (R_nn _ _)
  linarith only [h₁,h₂,h₃,h₄]

end Wits.Gaussian.V14.Allocation
end
end

/- Source module: V14BridgeTailFloor -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.TailPair
open Reference
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem density_floor {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 71.75) :
    1e-46 ≤ gaussianPDFReal 0 (⟨classical.σ^2,sq_nonneg _⟩ : ℝ≥0) x := by
  have hu : Real.exp 1 ≤ 2.719 := by linarith only [Real.exp_one_lt_d9]
  have hp : Real.sqrt (2*Real.pi*25) ≤ 15 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  have hn : Real.exp (x^2/50) ≤ 2.719^103 := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hu 103)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    nlinarith only [sq_le_sq' (by linarith : -71.75 ≤ x) hr]
  have he : Real.sqrt (2*Real.pi*25) * Real.exp (x^2/50) ≤ 15*(2.719^103) :=
    mul_le_mul hp hn (Real.exp_pos _).le (by norm_num)
  change _ ≤ (Real.sqrt (2*Real.pi*(5:ℝ)^2))⁻¹ * Real.exp (-(x-0)^2/(2*5^2))
  rw [sub_zero,neg_div,Real.exp_neg,←mul_inv]
  norm_num only [show (5:ℝ)^2=25 by norm_num,show (2:ℝ)*25=50 by norm_num]
  rw [← one_div,le_div_iff₀ (by positivity)]
  linarith only [he]

set_option backward.isDefEq.respectTransparency false in
theorem price_floor {g : ℝ → ℝ} (hi : Integrable g classical.source)
    (hn : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 ≤ a) (hb : a+0.24 ≤ 71.75)
    (h : ∀ x ∈ Icc a (a+0.24), 1.8e-8 ≤ g x) :
    4.32e-55 ≤ ∫ x, g x ∂classical.source := by
  let A := Icc a (a+0.24)
  have hm : MeasurableSet A := measurableSet_Icc
  have hf : Integrable (A.indicator (fun _ => (1.8e-54:ℝ))) volume := by
    rw [integrable_indicator_iff hm]
    exact integrableOn_const (ne_of_lt ((by unfold A;rw [Real.volume_Icc];finiteness)))
  have hu : (∫ x, A.indicator (fun _ => (1.8e-54:ℝ)) x) = 4.32e-55 := by
    rw [integral_indicator hm,setIntegral_const,Measure.real,Real.volume_Icc,
        add_sub_cancel_left,ENNReal.toReal_ofReal (by norm_num)]
    norm_num [smul_eq_mul]
  have hd := ((integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun x => ENNReal.ofReal_lt_top)).mp
       (show Integrable g (volume.withDensity (gaussianPDF 0 (⟨classical.σ^2,sq_nonneg _⟩ : ℝ≥0))) by
        rwa [←gaussianReal_of_var_ne_zero _ classical.Vpos]))
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] at hd
  rw [←hu,Parameters.source,integral_gaussianReal_eq_integral_smul classical.Vpos]
  simp only [smul_eq_mul]
  apply integral_mono hf hd
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact le_trans (by norm_num : (1.8e-54:ℝ) ≤ 1e-46 * 1.8e-8)
      (mul_le_mul (density_floor (ha.trans hx.1) (hx.2.trans hb)) (h x hx)
        (by norm_num) (gaussianPDFReal_nonneg ..))
  rw [indicator_of_notMem hx]
  exact mul_nonneg (gaussianPDFReal_nonneg ..) (hn x)

end Wits.Gaussian.V14.TailPair
end
end

/- Source module: V14BridgeExplicitGap -/
@[expose] public section

/- An unconditional quantitative strengthening of the left half of Eq. (6.4).
   Only the boundedness and the flat right tail of I94 are used here.
   No numerical trace, localization or external floating-point comparison. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.TailPair
open Reference
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500

theorem bounded_posterior (p : Parameters) (y : ℝ) : |recv p y| ≤ 76 := by
  let ν := p.source.map I94
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  have h : ∀ᵐ v ∂ν, |v| ≤ 76 :=
    (ae_map_iff reference_meas.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
      (.of_forall reference_bound)
  change |post ν y| ≤ 76
  rw [post,abs_div,abs_of_pos (Zpos ν y),div_le_iff₀ (Zpos ν y),Z,← integral_const_mul,M]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae (Mint ν y).abs ((Zint ν y).const_mul _)
  filter_upwards [h] with v hv
  rw [abs_mul,abs_of_pos (Wpos y v)]
  exact mul_le_mul_of_nonneg_right hv (Wpos _ _).le

theorem specific_risk :
    R (recv classical) (tail+1e-6) + R (recv classical) (tail-1e-6) ≤
    2*R (recv classical) tail + (23104+2)*(1e-6)^2 := by
  haveI : IsProbabilityMeasure (classical.source.map I94) :=
    (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  refine risk_pair (post_mono _) (post_cont _) (B:=76) (by norm_num) ?_ (by norm_num) ?_
  · intro y
    have hb := abs_le.mp (bounded_posterior classical y)
    have ht : 0 < tail ∧ tail ≤ 76 := by norm_num [tail]
    have hs : |tail-recv classical y| ≤ 152 := by
      rw [abs_le];constructor <;> linarith only [hb.1,hb.2,ht.1,ht.2]
    have hh := sq_le_sq.mpr (hs.trans (le_abs_self _))
    norm_num at hh
    exact hh
  · intro y
    exact (bounded_posterior classical y).trans (le_add_of_nonneg_left (by positivity))

def regret (T : ℝ → ℝ) (x : ℝ) :=
  row (classical.k^2) (R (recv classical)) x (I94 x) -
    row (classical.k^2) (R (recv classical)) x (T x)

theorem one_interval {T : ℝ → ℝ}
    (hm : ∀ x, Opt (classical.k^2) (R (recv classical)) x (T x)) :
    (∀ x ∈ Icc (70.51:ℝ) (70.51+0.24), 1.8e-8 ≤ regret T x) ∨
    (∀ y ∈ Icc (71.5:ℝ) (71.5+0.24), 1.8e-8 ≤ regret T y) := by
  by_cases ha : ∀ x ∈ Icc (70.51:ℝ) (70.51+0.24), 1.8e-8 ≤ regret T x
  · exact Or.inl ha
  push_neg at ha
  obtain ⟨x,hx,hg⟩ := ha
  right
  intro y hy
  have h₁ := hm x (tail-1e-6)
  have h₂ := hm y (tail+1e-6)
  unfold regret at hg ⊢
  rw [reference_tail x (by linarith only [hx.1])] at hg
  rw [reference_tail y (by linarith only [hy.1])]
  unfold row at hg h₁ h₂ ⊢
  rw [show classical.k = 1/5 by rfl] at hg h₁ h₂ ⊢
  linarith only [h₁,h₂,hg,hx.2,hy.1,specific_risk]

theorem eq_6_4_left_explicit :
    4.32e-55 ≤ benchmark - classical.optimum := by
  obtain ⟨T,ht,ha,hg⟩ := excess_formula classical.Kpos classical.source_moment.1
    (reference_feasible classical)
  have hm : ∀ x, Opt (classical.k^2) (R (recv classical)) x (T x) := fun x => (ht x).1
  have hi : Integrable (regret T) classical.source :=
    (row_int (reference_feasible classical) _).sub (row_int ha _)
  have hn : ∀ x, 0 ≤ regret T x := fun x => sub_nonneg.mpr (hm x (I94 x))
  change (∫ x, regret T x ∂classical.source) ≤ benchmark-classical.optimum at hg
  apply le_trans _ hg
  rcases one_interval hm with h|h
  · exact price_floor hi hn (a:=70.51) (by norm_num) (by norm_num) h
  · exact price_floor hi hn (a:=71.5) (by norm_num) (by norm_num) h

end Wits.Gaussian.V14.TailPair
end
end

/- Source module: V14BridgeTwoPass -/
@[expose] public section

/- Two passes suffice for the printed cost tolerance and the radius used
   in the action argument, if the stronger central quadratic is available.
   All premises are displayed. No phase or exterior computation is presumed
   proved by this module. -/
noncomputable section
namespace Wits.Gaussian.V14.TwoPass
open Fine Reference
set_option maxHeartbeats 2500000

theorem center_norm : dx^2 + dy^2 ≤ (3.225e-13)^2 := by
  norm_num [dx,dy,det,a',b,η,ζ]

variable {I j D J t V W A B : ℝ}

theorem ellipsoid (hc : j+sharp t V W ≤ D) (hr : I-j < 4.32112013e-23)
    (he : A ≤ J-D) :
    I-J + 1.045e-7*(t-2e-21/(2*1.045e-7))^2 +
      0.024*((V-dx)^2+(W-dy)^2) < 4.32139833e-23-A := by
  linarith only [exact_square t V W,exact_debit,fine_psd (V-dx) (W-dy),hc,hr,he]

theorem radius (hi : J ≤ I) (hc : j+sharp t V W ≤ D) (hr : I-j < 4.32112013e-23)
    (he : A ≤ J-D) (hb : 3.225e-13 ≤ B)
    (hn : 4.32139833e-23-A ≤ 0.024*(B-3.225e-13)^2) : size V W ≤ B := by
  have ht : (V-dx)^2 + (W-dy)^2 ≤ (B-3.225e-13)^2 := by
    linarith only [ellipsoid hc hr he,hi,hn,sq_nonneg (t-2e-21/(2*1.045e-7))]
  simpa only [add_sub_cancel] using
    triangle _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 3.225e-13) (sub_nonneg.mpr hb) center_norm ht

theorem close (hi : J ≤ I) (hc : j+sharp t V W ≤ D) (hr : I-j < 4.32112013e-23)
    (h₀ : D ≤ J) (h₁ : size V W ≤ 4.276e-11 → 2*2.1503250588e-23 ≤ J-D)
    (h₂ : size V W ≤ 3.263e-12 → 2*2.1557988283e-23 ≤ J-D) :
    I-J < 9.8006734e-26 ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  have ha := h₁ (radius hi hc hr (sub_nonneg.mpr h₀) (by norm_num) (by norm_num))
  have he := h₂ (radius hi hc hr ha (by norm_num) (by norm_num))
  have hj : I-J+1.045e-7*(t-2e-21/(2*1.045e-7))^2 < 9.8006734e-26 := by
    linarith only [ellipsoid hc hr he,sq_nonneg (V-dx),sq_nonneg (W-dy)]
  refine ⟨?_,?_,radius hi hc hr he (by norm_num) (by norm_num)⟩
  · linarith only [hj,sq_nonneg (t-2e-21/(2*1.045e-7))]
  · rw [abs_lt]
    constructor <;> by_contra! hf
    · linarith only [hi,hj,hf,sq_nonneg (t+9.685e-10)]
    · linarith only [hi,hj,hf,sq_nonneg (t-9.685e-10)]

theorem use_original_radii (hi : J ≤ I) (hc : j+sharp t V W ≤ D)
    (hr : I-j < 4.32112013e-23) (h₀ : D ≤ J)
    (h₁ : Step V W J D 0 21503250588)
    (h₂ : Step V W J D 2.1503250588 21557988283) :
    I-J < 9.8006734e-26 ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  have hb : 4.276e-11 ≤ rad 0 := by
    unfold rad
    rw [add_comm,← sub_le_iff_le_add]
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hb' : 3.263e-12 ≤ rad 2.1503250588 := by
    unfold rad
    rw [add_comm,← sub_le_iff_le_add]
    apply Real.le_sqrt_of_sq_le
    norm_num
  refine close hi hc hr h₀ (fun hv => ?_) (fun hv => ?_)
  · have hh := h₁ (hv.trans hb)
    norm_num at hh ⊢
    exact hh
  · have hh := h₂ (hv.trans hb')
    norm_num at hh ⊢
    exact hh

theorem classical_value (hi : ReferenceInterval benchmark)
    (hr : benchmark-j < 4.32112013e-23) (hc : j+sharp t V W ≤ D)
    (h₀ : D ≤ classical.optimum)
    (h₁ : Step V W classical.optimum D 0 21503250588)
    (h₂ : Step V W classical.optimum D 2.1503250588 21557988283) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    FineInterval classical.optimum ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  obtain ⟨hu,ht,hv⟩ := use_original_radii (sub_pos.mp eq_6_4_left).le hc hr h₀ h₁ h₂
  exact ⟨TailPair.eq_6_4_left_explicit,hu,fine_cost hi eq_6_4_left (by linarith only [hu]),ht,hv⟩

end Wits.Gaussian.V14.TwoPass
end
end

/- Source module: V14BridgePhysicalRays -/
@[expose] public section

/- The mass in the observation density is the unnormalized mass on D.
   In particular, it is not the prior conditioned on the exterior. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Allocation
open Parameters
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200
variable {p : Parameters} {T : ℝ → ℝ} {D : Set ℝ}

def innerObs (p : Parameters) (D : Set ℝ) (T : ℝ → ℝ) (y : ℝ) :=
  p.source.real D * density ((cond p.source D).map T) y
def innerFit (p : Parameters) (D : Set ℝ) (T : ℝ → ℝ) :=
  post ((cond p.source D).map T)
def inside (p : Parameters) (D : Set ℝ) (T : ℝ → ℝ) :=
  p.source.real D * J (cond p.source D) (p.k^2) T (innerFit p D T)

theorem compatible (ha : Admissible p.source T (p.fit T)) (hd : p.source D ≠ 0) :
    Model (innerObs p D T) (innerFit p D T) (p.fit T) ∧
    Admissible (cond p.source D) T (p.fit T) := by
  haveI := cond_isProbabilityMeasure hd
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ha.sig.aemeasurable).mpr inferInstance
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=cond p.source D) ha.sig.aemeasurable).mpr inferInstance
  obtain ⟨h₂,hν,_⟩ := signal_moment p.source_moment.1 ha
  have hc : Admissible (cond p.source D) T (p.fit T) :=
    Packet.moment_policy (Packet.cond_integrable hd p.source_moment.1) ha.sig
      (Packet.cond_integrable hd h₂) (post_cont _) (Real.sqrt_nonneg _) (post_growth hν)
  refine ⟨⟨fun y => mul_pos (ENNReal.toReal_pos hd (measure_ne_top _ _)) (density_pos _ y),
    ?_,ha.recv,fun v => R_integrable (post_cont _) (Real.sqrt_nonneg _) (post_growth hν) v⟩,hc⟩
  have hp := (proj_integrable hc.recv (law_risk hc).1).const_mul (p.source.real D)
  apply hp.congr
  filter_upwards with y
  unfold lost innerObs innerFit
  ring

theorem account (ha : Admissible p.source T (p.fit T)) (hd : p.source D ≠ 0)
    (hm : MeasurableSet D) :
    p.cost T (p.fit T)-inside p D T =
    (∫ y, lost (innerObs p D T) (innerFit p D T) (p.fit T) y) +
      sideCost p.source (p.k^2) T (p.fit T) Dᶜ := by
  haveI := cond_isProbabilityMeasure hd
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=cond p.source D) ha.sig.aemeasurable).mpr inferInstance
  have hc := (compatible ha hd).2
  have h₀ (F : ℝ → ℝ) : (∫ x in D, F x ∂p.source) = p.source.real D*∫ x, F x ∂cond p.source D := by
    have hn := (ENNReal.toReal_pos hd (measure_ne_top _ _)).ne'
    rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
      smul_eq_mul,Measure.real,←mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have h₁ : (∫ y, lost (innerObs p D T) (innerFit p D T) (p.fit T) y) =
      p.source.real D*∫ y, (p.fit T y-post ((cond p.source D).map T) y)^2 *
        density ((cond p.source D).map T) y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold lost innerObs innerFit
    ring
  rw [Parameters.cost,J_row ha,←integral_add_compl hm (row_int ha _),h₀,←J_row hc,
    projection_formula (Packet.cond_integrable hd p.source_moment.1) hc,h₁,inside,
    sideCost,innerFit]
  ring

theorem discard (ha : Admissible p.source T (p.fit T)) (hd : p.source D ≠ 0)
    (hm : MeasurableSet D) : inside p D T ≤ p.cost T (p.fit T) := by
  rw [← sub_nonneg,account ha hd hm]
  exact add_nonneg (integral_nonneg fun y =>
    mul_nonneg ((compatible ha hd).1.pos y).le (sq_nonneg _))
    (integral_nonneg fun x => add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn _ _))

def twoSides (p : Parameters) (D : Set ℝ) (T : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ (r : Ray p.source (p.k^2) T (innerObs p D T) (innerFit p D T) (Ioi 0))
    (s : Ray p.source (p.k^2) T (innerObs p D T) (innerFit p D T) (Ioi 0)ᶜ),
    Disjoint r.states s.states ∧ r.states ∪ s.states ⊆ Dᶜ ∧ c ≤ r.sum ∧ c ≤ s.sum

theorem physical (ha : Admissible p.source T (p.fit T)) (hd : p.source D ≠ 0)
    (hm : MeasurableSet D) {c : ℝ} (hc : twoSides p D T c) :
    2*c ≤ p.cost T (p.fit T)-inside p D T := by
  obtain ⟨r,s,h₁,h₂,h₃,h₄⟩ := hc
  rw [account ha hd hm,two_mul]
  exact (add_le_add h₃ h₄).trans (both r s measurableSet_Ioi h₁ h₂ p.Kpos.le (compatible ha hd).1 ha)

end Wits.Gaussian.V14.Allocation
end
end

/- Source module: V14BridgeTwoPhysical -/
@[expose] public section

/- Joining the central variation estimate and the actual tail integrals.
   Everything here is on the original Gaussian law. No symmetry restriction.
   The two group-price certificates and the central estimate are explicit
   inputs. The third exterior pass is not needed for the printed theorem. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.TwoPass
open Reference Fine Allocation
set_option maxHeartbeats 2300000
set_option maxRecDepth 4500

def D : Set ℝ := Icc (-49.4) 49.4
theorem mass_D : classical.source D ≠ 0 := by
  intro h
  have e := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
  simp [D,Real.volume_Icc] at e
  norm_num at e

theorem classical_two_sides {T : ℝ → ℝ} {j t V W : ℝ}
    (ha : Admissible classical.source T (classical.fit T))
    (ho : classical.cost T (classical.fit T) = classical.optimum)
    (hi : ReferenceInterval benchmark) (hr : benchmark-j < 4.32112013e-23)
    (hc : j+sharp t V W ≤ inside classical D T)
    (hp : size V W ≤ 4.276e-11 → twoSides classical D T 2.1503250588e-23)
    (hq : size V W ≤ 3.263e-12 → twoSides classical D T 2.1557988283e-23) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    FineInterval classical.optimum ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  have h₀ := (discard ha mass_D measurableSet_Icc).trans_eq ho
  have he (b : ℝ) (h : twoSides classical D T b) :
      2*b ≤ classical.optimum-inside classical D T := by
    rw [←ho]
    exact physical ha mass_D measurableSet_Icc h
  obtain ⟨hu,ht,hv⟩ := close (sub_pos.mp eq_6_4_left).le hc hr h₀
    (fun h => he _ (hp h)) (fun h => he _ (hq h))
  exact ⟨TailPair.eq_6_4_left_explicit,hu,fine_cost hi eq_6_4_left (by linarith only [hu]),ht,hv⟩

end Wits.Gaussian.V14.TwoPass
end
end
