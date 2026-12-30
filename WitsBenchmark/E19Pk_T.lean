/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.W19FastX
public import WitsBenchmark.W19Good





/- Source module: W19FastV_T -/
@[expose] public section

/-! Fast forms of the row evaluation: the same algorithm as `rowEval`, with the integer and natural
operations written as recursors and kernel primitives. Each fast form equals the plain one. -/
namespace W19
namespace FR
set_option autoImplicit false

theorem oneN : ONE = 72057594037927936 := rfl
noncomputable def zero : Q := ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,0⟩
theorem zero_eq : zero = zeroQ := rfl
theorem unit_eq : one = unitQ := rfl

noncomputable def zpow (x : ℤ) (n : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) (Int.ofNat 1) (fun _ acc => mul acc x) n
theorem zpow_eq (x : ℤ) (n : ℕ) : zpow x n = x^n := by
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih =>
    show mul (zpow x n) x = _
    rw [mul_eq,ih,pow_succ]

noncomputable def coefP (r0 : ℤ) (l : ℕ) : ℤ :=
  div (mul (zpow r0 l) 72057594037927936) (Int.ofNat (Nat.mul (Nat.factorial l) (Nat.pow 2 (Nat.mul 10 l))))
theorem coefP_eq (r0 : ℤ) (l : ℕ) : coefP r0 l = W19.coefP r0 l := by
  simp only [coefP,W19.coefP,div_eq,mul_eq,zpow_eq,oneN,nmul,npow]
  rfl

noncomputable def dotP (r0 : ℤ) (l : ℕ) (m : List Q) : Q :=
  List.rec (motive := fun _ => ℕ → Q) (fun _ => zero)
    (fun P _ ih l => qadd (pad (times (coefP r0 l) P) (mag P)) (ih (Nat.succ l))) m l
theorem dotP_eq (r0 : ℤ) (l : ℕ) (m : List Q) : dotP r0 l m = W19.dotP r0 l m := by
  induction m generalizing l with
  | nil => rfl
  | cons P m ih =>
    show qadd (pad (times (coefP r0 l) P) (mag P)) (dotP r0 (l+1) m) = _
    rw [ih,qadd_eq,pad_eq,times_eq,coefP_eq,mag_eq]
    rfl

noncomputable def expU (a : ℕ) : ℕ :=
  bif Nat.ble a 4611686018427387904 then (expI (Int.ofNat a)).hi
  else Nat.pow 2 (Nat.add (Nat.mul 2 (Nat.succ (Nat.div a 72057594037927936))) 60)
theorem expU_eq (a : ℕ) : expU a = W19.expU a := by
  simp only [expU,W19.expU,expI_eq,oneN,nadd,nmul,npow,nsucc,ndiv]
  rfl
noncomputable def tailN (n y E : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.pow y n) E) (Nat.mul (Nat.factorial n) (Nat.pow 2 (Nat.mul 56 n))))
theorem tailN_eq (n y E : ℕ) : tailN n y E = W19.tailN n y E := rfl

section S
variable (S : Shape)
noncomputable def moments (MS : ℕ) (C : Cell) (R : Q) : Q × Q × Q :=
  let r0 := shr (add R.a 140737488355328) 48
  let e := quarter S ⟨sub R.a (mul r0 281474976710656),R.b,R.c,R.w,R.z,R.r⟩
  let s0 := down S 56 (dotP r0 0 (C.mu.take (MS+1)))
  let s1 := down S 56 (dotP r0 0 ((C.mu.drop 1).take (MS+1)))
  let s2 := down S 56 (dotP r0 0 ((C.mu.drop 2).take (MS+1)))
  let s3 := down S 56 (dotP r0 0 ((C.mu.drop 3).take (MS+1)))
  let s4 := down S 56 (dotP r0 0 ((C.mu.drop 4).take (MS+1)))
  let rb := Nat.succ (Nat.div (Nat.mul (abs r0) C.b) 256)
  let q := Nat.succ (Nat.div (Nat.mul (Nat.mul 4 (mag e)) C.b) 72057594037927936)
  let E := Nat.succ (Nat.div (Nat.mul (expU rb) (expU q)) 18446744073709551616)
  let t := Nat.succ (Nat.div (Nat.mul (Nat.add (Nat.mul 2 (tailN (MS+1) rb E)) (tailN 3 q E)) C.w0)
    72057594037927936)
  let t1 := Nat.succ (Nat.div (Nat.mul t C.b) 72057594037927936)
  let t2 := Nat.succ (Nat.div (Nat.mul t1 C.b) 72057594037927936)
  let f := fun x y z => qadd x (qmul S e (qadd y (half S (qmul S e z))))
  (pad (f s0 s1 s2) t,pad (scale S 1 2 (f s1 s2 s3)) t1,pad (scale S 1 4 (f s2 s3 s4)) t2)
theorem moments_eq (MS : ℕ) (C : Cell) (R : Q) : moments S MS C R = W19.moments S MS C R := by
  simp only [moments,W19.moments,shr_eq,add_eq,sub_eq,mul_eq,quarter_eq,dotP_eq,down_eq,abs_eq,mag_eq,
    expU_eq,tailN_eq,qadd_eq,qmul_eq,half_eq,pad_eq,scale_eq,oneN,nadd,nmul,ndiv,nsucc]
  rfl

noncomputable def centred (Y U : Q) : Q := tidy S (qsub Y U)
theorem centred_eq (Y U : Q) : centred S Y U = W19.centred S Y U := by
  rw [centred,qsub_eq,tidy_eq]; rfl
noncomputable def tiltT (Rw tau p0 : Q) : Q :=
  tidy S (straight (qadd (qadd (sq S Rw) tau) (scale S (div 5192296858534827628530496329220096 p0.a) 56
    (straight (vary p0)))))
theorem tiltT_eq (Rw tau p0 : Q) : tiltT S Rw tau p0 = W19.tiltT S Rw tau p0 := by
  simp only [tiltT,W19.tiltT,tidy_eq,straight_eq,qadd_eq,sq_eq,scale_eq,div_eq,vary_eq,oneN]
  rfl
noncomputable def gauss (R tau T : Q) : Q := gexp S (qsub (qadd (sq S R) tau) T)
theorem gauss_eq (R tau T : Q) : gauss S R tau T = W19.gauss S R tau T := by
  simp only [gauss,W19.gauss,gexp_eq,qsub_eq,qadd_eq,sq_eq]
end S

noncomputable def gapN (Y U : Q) (b : ℕ) : ℕ := Nat.sub (abs (sub Y.a U.a)) (Nat.add (Nat.add (dev Y) (dev U)) b)
theorem gapN_eq (Y U : Q) (b : ℕ) : gapN Y U b = W19.gapN Y U b := by
  simp only [gapN,W19.gapN,abs_eq,sub_eq,dev_eq,nadd,nsub]

section P
variable (P : Panel)
noncomputable def speeds (d : List (ℕ × Q)) (jump : List (ℕ × Q)) (i : ℕ) : List Q :=
  (List.range P.U).map fun c =>
    let o := jump.foldl (fun (A : Q) (e : ℕ × Q) => bif Nat.beq e.1 c then qadd A (times 1152921504606846976 e.2) else A) zero
    let o := d.foldl (fun (A : Q) (e : ℕ × Q) =>
      pad (qadd A (times (((P.diff.getD i []).getD e.1 []).getD c 0) e.2)) (mag e.2)) o
    pad (down P.S 60 o) 16
theorem speeds_eq (d : List (ℕ × Q)) (jump : List (ℕ × Q)) (i : ℕ) : speeds P d jump i = W19.speeds P d jump i := by
  simp only [speeds,W19.speeds,qadd_eq,times_eq,pad_eq,mag_eq,down_eq,zero_eq]
  rfl

noncomputable def series (S : Shape) (R p0 p1 : Q) : ℕ → ℕ → Q → Q → Q → List Q
  | 0,_,_,_,_ => []
  | n+1,m,w2,w1,w =>
    tidy S (qsub (qadd (qmul S w p0) (qmul S w1 p1)) (scale S 1 4 w2)) ::
      series S R p0 p1 n (m+1) w1 w (near S (div 4611686018427387904 (Int.ofNat (Nat.succ m))) 62 (qmul S w R))
theorem series_eq (S : Shape) (R p0 p1 : Q) (n m : ℕ) (w2 w1 w : Q) :
    series S R p0 p1 n m w2 w1 w = W19.series S R p0 p1 n m w2 w1 w := by
  induction n generalizing m w2 w1 w with
  | zero => rfl
  | succ n ih =>
    rw [series,W19.series,Q.force_eq,Q.force_eq,ih]
    simp only [tidy_eq,qsub_eq,qadd_eq,qmul_eq,scale_eq,near_eq,div_eq,iofn,nsucc]
    push_cast
    rfl

noncomputable def siteTail (MT b : ℕ) (R p0 p1 G : Q) : ℕ :=
  let rb := Nat.succ (Nat.div (Nat.mul (mag R) b) 72057594037927936)
  let E := Nat.succ (Nat.div (expU rb) 16)
  let t := Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (tailN (MT+1) rb E) (mag p0)) 72057594037927936)
    (Nat.div (Nat.mul (tailN MT rb E) (Nat.succ (Nat.div (Nat.mul (mag p1) b) 72057594037927936))) 72057594037927936))
    (Nat.div (Nat.mul (tailN (MT-1) rb E) (Nat.succ (Nat.div (Nat.mul b b) 72057594037927936))) 72057594037927936)) 3
  Nat.succ (Nat.div (Nat.mul t (mag G)) 72057594037927936)
theorem siteTail_eq (MT b : ℕ) (R p0 p1 G : Q) : siteTail MT b R p0 p1 G = W19.siteTail MT b R p0 p1 G := by
  simp only [siteTail,W19.siteTail,mag_eq,expU_eq,tailN_eq,oneN,nadd,nmul,ndiv,nsucc]

noncomputable def srcAt (T Y : Q) (i : ℕ) : Src :=
  let C := cellAt P i
  let R := centred P.S Y C.U
  let m := moments P.S P.MS C R
  ⟨i,R,gauss P.S R C.tau T,m.1,m.2.1,m.2.2⟩
theorem srcAt_eq (T Y : Q) (i : ℕ) : srcAt P T Y i = W19.srcAt P T Y i := by
  simp only [srcAt,W19.srcAt,centred_eq,moments_eq,gauss_eq]
noncomputable def numQ (win : ℕ) (s : Src) : Q :=
  qmul P.S s.G (bif Nat.beq s.i win then qneg s.p1 else
    qsub (qmul P.S (qsub (cellAt P win).U (cellAt P s.i).U) s.p0) s.p1)
theorem numQ_eq (win : ℕ) (s : Src) : numQ P win s = W19.numQ P win s := by
  simp only [numQ,W19.numQ,qmul_eq,qneg_eq,qsub_eq]
noncomputable def denQ (s : Src) : Q := qmul P.S s.G s.p0
theorem denQ_eq (s : Src) : denQ P s = W19.denQ P s := qmul_eq _ _ _
noncomputable def offQ (win : ℕ) (hw u : Q) : Q := tidy P.S (qadd hw (qsub u (cellAt P win).U))
theorem offQ_eq (win : ℕ) (hw u : Q) : offQ P win hw u = W19.offQ P win hw u := by
  simp only [offQ,W19.offQ,tidy_eq,qadd_eq,qsub_eq]
noncomputable def colQ (win : ℕ) (hw V : Q) (s : Src) : Q :=
  qmul P.S (qmul P.S s.G (qadd (qadd s.p0 (qmul P.S (offQ P win hw (cellAt P s.i).U)
    (qsub (qmul P.S s.R s.p0) s.p1))) (qsub (qmul P.S s.R s.p1) s.p2))) V
theorem colQ_eq (win : ℕ) (hw V : Q) (s : Src) : colQ P win hw V s = W19.colQ P win hw V s := by
  simp only [colQ,W19.colQ,qmul_eq,qadd_eq,qsub_eq,offQ_eq]
noncomputable def jumpQ (win : ℕ) (T Y hw V : Q) (f : ℕ) (e : Bool) : Q :=
  near P.S (bif e then neg fifthQ else fifthQ) 62
    (qmul P.S (qmul P.S (gauss P.S (centred P.S Y (knotAt P f e).u) (knotAt P f e).L T)
      (offQ P win hw (knotAt P f e).u)) V)
theorem jumpQ_eq (win : ℕ) (T Y hw V : Q) (f : ℕ) (e : Bool) :
    jumpQ P win T Y hw V f e = W19.jumpQ P win T Y hw V f e := by
  simp only [jumpQ,W19.jumpQ,near_eq,neg_eq,qmul_eq,gauss_eq,centred_eq,offQ_eq]
noncomputable def siteQ (win : ℕ) (Y hw : Q) (i : ℕ) : List Q × ℕ :=
  let C := cellAt P i
  let R := centred P.S Y C.U
  let e := offQ P win hw C.U
  let G := near P.S unitN 62 (gexp P.S (sq P.S R))
  let p0 := qadd (qmul P.S e R) one
  let p1 := qsub R e
  (series P.S (quarter P.S R) p0 (quarter P.S p1) (P.MT+1) 0 zero zero G,siteTail P.MT C.bz R p0 p1 G)
theorem siteQ_eq (win : ℕ) (Y hw : Q) (i : ℕ) : siteQ P win Y hw i = W19.siteQ P win Y hw i := by
  simp only [siteQ,W19.siteQ,series_eq,siteTail_eq,centred_eq,offQ_eq,near_eq,gexp_eq,sq_eq,qadd_eq,
    qmul_eq,qsub_eq,quarter_eq,unit_eq,zero_eq]
noncomputable def priceQ (win : ℕ) (Y hw : Q) (f : ℕ) (e : Bool) : Q :=
  qmul P.S (near P.S unitN 62 (gexp P.S (sq P.S (centred P.S Y (knotAt P f e).u)))) (offQ P win hw (knotAt P f e).u)
theorem priceQ_eq (win : ℕ) (Y hw : Q) (f : ℕ) (e : Bool) : priceQ P win Y hw f e = W19.priceQ P win Y hw f e := by
  simp only [priceQ,W19.priceQ,qmul_eq,near_eq,gexp_eq,sq_eq,centred_eq,offQ_eq]
noncomputable def gradQ (win : ℕ) (Y J hw : Q) (f : ℕ) (e : Bool) (q : Q) : Q :=
  qmul P.S (qmul P.S q (qadd (half P.S (qmul P.S (offQ P win hw (knotAt P f e).u) (centred P.S Y (knotAt P f e).u)))
    one)) J
theorem gradQ_eq (win : ℕ) (Y J hw : Q) (f : ℕ) (e : Bool) (q : Q) :
    gradQ P win Y J hw f e q = W19.gradQ P win Y J hw f e q := by
  simp only [gradQ,W19.gradQ,qmul_eq,qadd_eq,half_eq,offQ_eq,centred_eq,unit_eq]

noncomputable def farOK (g : Seg) (Y J T hw V : Q) (s : ℕ) : Bool :=
  let v := Nat.mul (Nat.succ (Nat.div (mag V) 72057594037927936)) 4
  let t₁ := mul (sub (add (Int.ofNat (lnTwo (Nat.mul 50000 v))) (mul 2 (Int.ofNat (dev T)))) (mul 2 T.a)) 72057594037927936
  let t₂ := Nat.mul (lnTwo (Nat.mul 50000 s)) 72057594037927936
  Nat.ble (mag Y) 4323455642275676160 && Nat.ble (mag J) 144115188075855872 && Nat.ble (mag hw) 1441151880758558720 &&
    ((List.range P.cells.length).all fun i =>
      (g.near.contains i || le (add t₁ (mul (mul 2 (cellAt P i).lx) 72057594037927936))
        (Int.ofNat (Nat.mul (gapN Y (cellAt P i).U (cellAt P i).b) (gapN Y (cellAt P i).U (cellAt P i).b)))) &&
      (g.site.contains i || Nat.ble t₂ (Nat.mul (gapN Y (cellAt P i).U (cellAt P i).bz) (gapN Y (cellAt P i).U (cellAt P i).bz)))) &&
    ((List.range P.U).all fun c => [false,true].all fun e =>
      (g.src.contains (c,e) || le (add t₁ (mul (mul 2 (knotAt P (cutAt P c) e).lx) 72057594037927936))
        (Int.ofNat (Nat.mul (gapN Y (knotAt P (cutAt P c) e).u 0) (gapN Y (knotAt P (cutAt P c) e).u 0)))) &&
        (g.obs.contains (cutAt P c,e) || Nat.ble t₂ (Nat.mul (gapN Y (knotAt P (cutAt P c) e).u 0) (gapN Y (knotAt P (cutAt P c) e).u 0))))
theorem farOK_eq (g : Seg) (Y J T hw V : Q) (s : ℕ) : farOK P g Y J T hw V s = W19.farOK P g Y J T hw V s := by
  simp only [farOK,W19.farOK,mag_eq,dev_eq,le_eq,add_eq,mul_eq,sub_eq,gapN_eq,iofn,oneN,nmul,ndiv,nsucc]
  push_cast
  rfl

noncomputable def rowTail (g : Seg) (Y J T hw V : Q) (src : List Src) : RowOut :=
  let d : List (ℕ × Q) := src.map fun s => (s.i,colQ P g.win hw V s)
  let jump : List (ℕ × Q) := g.src.map fun s => (s.1,jumpQ P g.win T Y hw V (cutAt P s.1) s.2)
  let both := g.site.map fun i => siteQ P g.win Y hw i
  let s := Nat.add (Nat.div (Nat.add (Nat.mul (d.foldl (fun n e => Nat.add n (mag e.2)) 0) 4)
    (jump.foldl (fun n e => Nat.add n (mag e.2)) 0)) 72057594037927936) 2
  ⟨both.map Prod.fst,g.site.map fun i => speeds P d jump i,both.map Prod.snd,
    g.obs.map fun s =>
      let q := priceQ P g.win Y hw s.1 s.2
      (q,speeds P d jump (endAt s.1 s.2),gradQ P g.win Y J hw s.1 s.2 q),
    farOK P g Y J T hw V s⟩
theorem rowTail_eq (g : Seg) (Y J T hw V : Q) (src : List Src) :
    rowTail P g Y J T hw V src = W19.rowTail P g Y J T hw V src := by
  simp only [rowTail,W19.rowTail,colQ_eq,jumpQ_eq,siteQ_eq,speeds_eq,priceQ_eq,gradQ_eq,farOK_eq,mag_eq,
    oneN,nadd,nmul,ndiv]

noncomputable def rowCore (g : Seg) (Y J T : Q) (src : List Src) : RowOut :=
  let num := src.foldl (fun (A : Q) (s : Src) => qadd A (numQ P g.win s)) ⟨0,0,0,0,0,16⟩
  let den := tidy P.S (src.foldl (fun (A : Q) (s : Src) => qadd A (denQ P s)) ⟨0,0,0,0,0,16⟩)
  let iv := inv P.S den
  let o := rowTail P g Y J T (qmul P.S num iv) (qmul P.S J iv) src
  bif invOK P.S den then o else ⟨o.site,o.speed,o.rem,o.ends,false⟩
theorem rowCore_eq (g : Seg) (Y J T : Q) (src : List Src) : rowCore P g Y J T src = W19.rowCore P g Y J T src := by
  simp only [rowCore,W19.rowCore,qadd_eq,numQ_eq,denQ_eq,tidy_eq,inv_eq,qmul_eq,rowTail_eq,invOK_eq,Q.force_eq,
    rowTailF_eq]
  split <;> rename_i h <;> (try rw [h]) <;> rfl

noncomputable def shiftRow (j : ℤ) : Q × Q :=
  let x := div (mul j 72057594037927936) (Int.ofNat P.H)
  let r := P.steps.foldl (fun (A : Q × Q) (s : ℤ × Q) =>
    let g := sig (sub (mul 2 x) s.1)
    let m := mag s.2
    let d := shr (mul (mul 2 g.1) (sub 72057594037927936 g.1)) 56
    (pad (qadd A.1 (times g.1 s.2)) (Nat.mul g.2 m),pad (qadd A.2 (times d s.2)) (Nat.mul (Nat.add (Nat.mul 2 g.2) 2) m)))
    (times 72057594037927936 P.base,⟨Int.ofNat 5192296858534827628530496329220096,Int.ofNat 0,Int.ofNat 0,0,0,0⟩)
  (qadd (down P.S 56 r.1) ⟨x,Int.ofNat 0,Int.ofNat 0,0,0,1⟩,down P.S 56 r.2)
theorem shiftRow_eq (j : ℤ) : shiftRow P j = W19.shiftRow P j := by
  simp only [shiftRow,W19.shiftRow,div_eq,mul_eq,sig_eq,sub_eq,mag_eq,shr_eq,pad_eq,qadd_eq,times_eq,down_eq,
    iofn,oneN,nmul,nadd]
  rfl

noncomputable def rowEval (g : Seg) (j : ℤ) : RowOut :=
  let Y := (shiftRow P j).1
  let W := cellAt P g.win
  let Rw := centred P.S Y W.U
  let pw := moments P.S P.MS W Rw
  let T := tiltT P.S Rw W.tau pw.1
  rowCore P g Y (shiftRow P j).2 T (g.near.map fun i =>
    bif Nat.beq i g.win then ⟨i,Rw,gauss P.S Rw W.tau T,pw.1,pw.2.1,pw.2.2⟩ else srcAt P T Y i)
theorem rowEval_eq (g : Seg) (j : ℤ) : rowEval P g j = W19.rowEval P g j := by
  rw [W19.rowEval_eq]
  simp only [rowEval,shiftRow_eq,centred_eq,moments_eq,tiltT_eq,gauss_eq,srcAt_eq,rowCore_eq]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  cases hb : Nat.beq i g.win
  · rfl
  · have he : i = g.win := Nat.eq_of_beq_eq_true hb
    subst he
    rfl
end P
end FR
end W19

namespace W19
end W19
end

/- Source module: E19AccV_T -/
@[expose] public section

/-! The packed row with the fast arithmetic of `W19FastV`, and with moment sums whose partial sums keep
a nonzero lowest limb. The kernel hashes a literal by its lowest 64 bits, so literals that are
multiples of `2^64` (digits of an unused first slot) all collide in its cache. -/
namespace W19
set_option autoImplicit false

noncomputable def Q.fc {α : Type} (q : Q) (k : Q → α) : α :=
  Q.rec (motive := fun _ => α) (fun a b c w z r => sZ a fun a => sZ b fun b => sZ c fun c => sN w fun w =>
    sN z fun z => sN r fun r => k ⟨a,b,c,w,z,r⟩) q
theorem Q.fc_eq {α : Type} (q : Q) (k : Q → α) : q.fc k = k q := by
  obtain ⟨a,b,c,w,z,r⟩ := q
  show (sZ a fun a => sZ b fun b => sZ c fun c => sN w fun w => sN z fun z => sN r fun r => k ⟨a,b,c,w,z,r⟩) = _
  simp only [sZ_eq,sN_eq]

/-! ### Coefficients `r^l/l!` -/
noncomputable def divN (x : ℤ) (d : ℕ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div n d)) (fun n => Int.negSucc (Nat.div n d)) x
theorem divN_eq (x : ℤ) {d : ℕ} (hd : 0 < d) : divN x d = x/(d:ℤ) := by
  cases d with
  | zero => exact absurd hd (lt_irrefl _)
  | succ d => cases x <;> rfl
noncomputable def coefK {α : Type} (r0 : ℤ) (n : ℕ) : ℕ → ℤ → ℕ → (List ℤ → α) → α :=
  Nat.rec (motive := fun _ => ℕ → ℤ → ℕ → (List ℤ → α) → α) (fun _ _ _ k => k [])
    (fun _ ih l p d k => sZ (divN (mulZ p (Int.ofNat 72057594037927936)) d) fun c => sZ (mulZ p r0) fun p =>
      sN (Nat.mul (Nat.mul d 1024) (Nat.succ l)) fun d => ih (Nat.succ l) p d fun t => k (c::t)) n
theorem coefK_eq {α : Type} (r0 : ℤ) (n l : ℕ) (k : List ℤ → α) :
    coefK r0 n l (r0^l) (l.factorial*2^(10*l)) k = k ((List.range' l n).map (coefP r0)) := by
  induction n generalizing l k with
  | zero => rfl
  | succ n ih =>
    show (sZ (divN (mulZ (r0^l) (Int.ofNat 72057594037927936)) (l.factorial*2^(10*l))) fun c => sZ (mulZ (r0^l) r0) fun p =>
      sN (l.factorial*2^(10*l)*1024*(l+1)) fun d => coefK r0 n (l+1) p d fun t => k (c::t)) = _
    have h : l.factorial*2^(10*l)*1024*(l+1) = (l+1).factorial*2^(10*(l+1)) := by
      rw [Nat.factorial_succ,show 10*(l+1) = 10*l+10 by ring,pow_add]
      ring
    rw [sZ_eq,sZ_eq,sN_eq,mulZ_eq,mulZ_eq,←pow_succ,h,ih,List.range'_succ,List.map_cons,
      divN_eq _ (Nat.mul_pos (Nat.factorial_pos _) (by positivity))]
    rfl

/-! ### Moment sums -/
noncomputable def dotZ (f : Q → ℤ) (ks : List ℤ) (m : List Q) : ℤ :=
  List.rec (motive := fun _ => List Q → ℤ) (fun _ => Int.ofNat 0)
    (fun k _ ih m => List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun q t _ => addZ (ih t) (mulZ k (f q))) m) ks m
noncomputable def dotN (f : ℤ → Q → ℕ) (ks : List ℤ) (m : List Q) : ℕ :=
  List.rec (motive := fun _ => List Q → ℕ) (fun _ => 0)
    (fun k _ ih m => List.rec (motive := fun _ => ℕ) 0 (fun q t _ => Nat.add (ih t) (f k q)) m) ks m
theorem dotZ_cons (f : Q → ℤ) (k : ℤ) (ks : List ℤ) (q : Q) (m : List Q) :
    dotZ f (k::ks) (q::m) = dotZ f ks m+k*f q := by
  show addZ (dotZ f ks m) (mulZ k (f q)) = _
  rw [addZ_eq,mulZ_eq]
theorem dotN_cons (f : ℤ → Q → ℕ) (k : ℤ) (ks : List ℤ) (q : Q) (m : List Q) :
    dotN f (k::ks) (q::m) = dotN f ks m+f k q := rfl
theorem dotZ_nil (f : Q → ℤ) (ks : List ℤ) : dotZ f ks [] = 0 := by cases ks <;> rfl
theorem dotN_nil (f : ℤ → Q → ℕ) (ks : List ℤ) : dotN f ks [] = 0 := by cases ks <;> rfl
theorem dotZ_mix (f g : Q → ℤ) (ks : List ℤ) (m : List Q) :
    dotZ (fun q => addZ (f q) (g q)) ks m = dotZ f ks m+dotZ g ks m := by
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih =>
    cases m with
    | nil => rfl
    | cons q m =>
      rw [dotZ_cons,dotZ_cons,dotZ_cons,ih,addZ_eq]
      ring
noncomputable def dotK (ks : List ℤ) (m : List Q) : Q :=
  sZ (dotZ Q.a ks m) fun a =>
  ⟨a,FR.sub (dotZ (fun q => addZ q.b q.a) ks m) a,FR.sub (dotZ (fun q => addZ q.c q.a) ks m) a,
    dotN (fun k q => Nat.mul (absN k) q.w) ks m,dotN (fun k q => Nat.mul (absN k) q.z) ks m,
    dotN (fun k q => Nat.add (Nat.mul (absN k) q.r) q.magL) ks m⟩
theorem dotK_eq (r0 : ℤ) (l n : ℕ) (m : List Q) (h : m.length ≤ n) :
    dotK ((List.range' l n).map (coefP r0)) m = dotP r0 l m := by
  unfold dotK
  rw [sZ_eq,FR.sub_eq,FR.sub_eq,dotZ_mix,dotZ_mix,add_sub_cancel_right,add_sub_cancel_right]
  induction m generalizing l n with
  | nil => simp only [dotZ_nil,dotN_nil]; rfl
  | cons q m ih =>
    cases n with
    | zero => exact absurd h (by simp)
    | succ n =>
      rw [List.range'_succ,List.map_cons,dotP,←ih (l+1) n (Nat.le_of_succ_le_succ h)]
      simp only [dotZ_cons,dotN_cons,Q.add,Q.pad,Q.times,absN_eq,Q.magL_eq,Nat.mul_eq,Nat.add_eq,Q.mk.injEq]
      refine ⟨add_comm _ _,add_comm _ _,add_comm _ _,add_comm _ _,add_comm _ _,add_comm _ _⟩

noncomputable def momV (S : Shape) (MS : ℕ) (C : Cell) (R : Q) : Q × Q × Q :=
  sZ (FR.shr (FR.add R.a 140737488355328) 48) fun r0 =>
  (FR.quarter S ⟨FR.sub R.a (FR.mul r0 281474976710656),R.b,R.c,R.w,R.z,R.r⟩).fc fun e =>
  coefK r0 (MS+1) 0 1 1 fun ks =>
  (downL S 56 (dotK ks (C.mu.take (MS+1)))).fc fun s0 =>
  (downL S 56 (dotK ks ((C.mu.drop 1).take (MS+1)))).fc fun s1 =>
  (downL S 56 (dotK ks ((C.mu.drop 2).take (MS+1)))).fc fun s2 =>
  (downL S 56 (dotK ks ((C.mu.drop 3).take (MS+1)))).fc fun s3 =>
  (downL S 56 (dotK ks ((C.mu.drop 4).take (MS+1)))).fc fun s4 =>
  sN (Nat.succ (Nat.div (Nat.mul (absN r0) C.b) 256)) fun rb =>
  sN (Nat.succ (Nat.div (Nat.mul (Nat.mul 4 e.magL) C.b) 72057594037927936)) fun q =>
  sN (Nat.succ (Nat.div (Nat.mul (FR.expU rb) (FR.expU q)) 18446744073709551616)) fun E =>
  sN (Nat.succ (Nat.div (Nat.mul (Nat.add (Nat.mul 2 (FR.tailN (MS+1) rb E)) (FR.tailN 3 q E)) C.w0)
    72057594037927936)) fun t =>
  sN (Nat.succ (Nat.div (Nat.mul t C.b) 72057594037927936)) fun t1 =>
  sN (Nat.succ (Nat.div (Nat.mul t1 C.b) 72057594037927936)) fun t2 =>
  let f := fun x y z => FR.qadd x (FR.qmul S e (FR.qadd y (FR.half S (FR.qmul S e z))))
  (FR.pad (f s0 s1 s2) t,FR.pad (FR.scale S 1 2 (f s1 s2 s3)) t1,FR.pad (FR.scale S 1 4 (f s2 s3 s4)) t2)
theorem momV_eq (S : Shape) (MS : ℕ) (C : Cell) (R : Q) : momV S MS C R = moments S MS C R := by
  rw [←FR.moments_eq]
  have h : ∀ {α : Type} (r0 : ℤ) (k : List ℤ → α), coefK r0 (MS+1) 0 1 1 k =
      k ((List.range' 0 (MS+1)).map (coefP r0)) := fun r0 k => (by simpa using coefK_eq r0 (MS+1) 0 k)
  have ht : ∀ l : List Q, (l.take (MS+1)).length ≤ MS+1 := fun l => List.length_take_le _ _
  unfold momV FR.moments
  simp only [sZ_eq,Q.fc_eq,h,dotK_eq _ _ _ _ (ht _),sN_eq,downL_eq,FR.dotP_eq,FR.down_eq,absN_eq,FR.abs_eq,
    Q.magL_eq,FR.mag_eq]

/-! ### The row -/
section row
variable (P : Panel)
noncomputable def srcV (T Y : Q) (i : ℕ) : Src :=
  let C := cellAt P i
  (FR.centred P.S Y C.U).fc fun R =>
  let m := momV P.S P.MS C R
  (FR.gauss P.S R C.tau T).fc fun G => m.1.fc fun p0 => m.2.1.fc fun p1 => m.2.2.fc fun p2 => ⟨i,R,G,p0,p1,p2⟩
theorem srcV_eq (T Y : Q) (i : ℕ) : srcV P T Y i = srcAt P T Y i := by
  unfold srcV srcAt
  simp only [Q.fc_eq,FR.centred_eq,FR.gauss_eq,momV_eq]
noncomputable def seriesV (S : Shape) (R p0 p1 : Q) : ℕ → ℕ → Q → Q → Q → List Q
  | 0,_,_,_,_ => []
  | n+1,m,w2,w1,w =>
    (FR.tidy S (FR.qsub (FR.qadd (FR.qmul S w p0) (FR.qmul S w1 p1)) (FR.scale S 1 4 w2))).fc fun L =>
    (FR.near S (FR.div 4611686018427387904 (Int.ofNat (Nat.succ m))) 62 (FR.qmul S w R)).fc fun w' =>
      L :: seriesV S R p0 p1 n (m+1) w1 w w'
theorem seriesV_eq (S : Shape) (R p0 p1 : Q) (n m : ℕ) (w2 w1 w : Q) :
    seriesV S R p0 p1 n m w2 w1 w = series S R p0 p1 n m w2 w1 w := by
  rw [←FR.series_eq]
  induction n generalizing m w2 w1 w with
  | zero => rfl
  | succ n ih => rw [seriesV,Q.fc_eq,Q.fc_eq,ih,FR.series]
noncomputable def siteV' (win : ℕ) (Y hw : Q) (i : ℕ) : List Q × ℕ :=
  let C := cellAt P i
  (FR.centred P.S Y C.U).fc fun R => (FR.offQ P win hw C.U).fc fun e =>
  (FR.near P.S unitN 62 (FR.gexp P.S (FR.sq P.S R))).fc fun G =>
  (FR.qadd (FR.qmul P.S e R) unitQ).fc fun p0 => (FR.qsub R e).fc fun p1 =>
  (FR.quarter P.S R).fc fun R4 => (FR.quarter P.S p1).fc fun p4 =>
  (seriesV P.S R4 p0 p4 (P.MT+1) 0 zeroQ zeroQ G,FR.siteTail P.MT C.bz R p0 p1 G)
theorem siteV'_eq (win : ℕ) (Y hw : Q) (i : ℕ) : siteV' P win Y hw i = siteQ P win Y hw i := by
  unfold siteV' siteQ
  simp only [Q.fc_eq,seriesV_eq,FR.siteTail_eq,FR.centred_eq,FR.offQ_eq,FR.near_eq,FR.gexp_eq,FR.sq_eq,
    FR.qadd_eq,FR.qmul_eq,FR.qsub_eq,FR.quarter_eq]

end row

end W19
end

/- Source module: E19RunLit_T -/
@[expose] public section

/-! Compact stored totals. One natural number holds several packs, one after the other. A pack is stored as a
shift `s`, the constant term, the norms, the remainder, and the digits of the used slots with few bits each;
it stands for `2^s` times the pack with these digits. `segRun` evaluates a segment with `segmentV`, rounds
every pack down to its own multiple of `2^s` and compares; the stored total is then sound (`segRun_sound`).
The decoding itself needs no proof, since the decoded value is compared with the computed one. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false

/-- Layout of a shape: width of a stored pack, position of its digits, their mask, the steps that move the
digits to the slots, and the two offsets of the digits; `cut` is the first bit of the quadratic part. -/
structure Lay where
  wide : ℕ
  dig : ℕ
  mask : ℕ
  steps : List (ℕ × ℕ)
  cut : ℕ
  low : ℕ
  offb : ℕ
  offc : ℕ

/-- Move the digits: every step moves the digits under its mask. -/
noncomputable def spread {α : Type} (l : List (ℕ × ℕ)) (x : ℕ) (k : ℕ → α) : α :=
  List.rec (motive := fun _ => ℕ → α) (fun x => k x)
    (fun p _ ih x => sN (Nat.add x (Nat.mul p.2 (Nat.land x p.1))) ih) l x
/-- The stored pack without its factor, and the exponent of the factor. -/
noncomputable def mant {α : Type} (C : Lay) (n : ℕ) (k : ℕ → Q → α) : α :=
  spread C.steps (Nat.land (Nat.shiftRight n C.dig) C.mask) fun u =>
  sN (Nat.land (Nat.shiftRight n 80) 255) fun s =>
  k s ⟨subZ (Nat.land n 1208925819614629174706175) 604462909807314587353088,subZ (Nat.land u C.low) C.offb,
    subZ (Nat.shiftRight u C.cut) C.offc,Nat.land (Nat.shiftRight n 88) 1099511627775,
    Nat.land (Nat.shiftRight n 128) 1099511627775,Nat.land (Nat.shiftRight n 168) 18446744073709551615⟩
/-- The stored pack. -/
noncomputable def entry (C : Lay) (n : ℕ) : Q :=
  mant C n fun s q => sN (Nat.pow 2 s) fun t =>
    ⟨mulZ (Int.ofNat t) q.a,mulZ (Int.ofNat t) q.b,mulZ (Int.ofNat t) q.c,Nat.mul t q.w,Nat.mul t q.z,Nat.mul t q.r⟩
/-- `k` stored packs. -/
noncomputable def entries (C : Lay) (k n : ℕ) : List Q :=
  Nat.rec (motive := fun _ => ℕ → List Q) (fun _ => []) (fun _ ih n => entry C n :: ih (Nat.shiftRight n C.wide)) k n

/-! ### Rounding -/
/-- `Y` is `X`, rounded down to a multiple of a power of two. -/
def Rnd (S : Shape) (X Y : Q) : Prop := ∃ s ≤ S.F.k, Y = (S.down s X).times (2^s)
theorem mem_rescale {S : Shape} {M : Marks S.L} {e : ℕ} (e' : ℕ) {x : ℝ} {A : Q} (h : Mem S M e x A) :
    Mem S M e' (x*2^e/2^e') A := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  rwa [div_mul_cancel₀ _ (by positivity : (2:ℝ)^e' ≠ 0)]
theorem Rnd.mem {S : Shape} {M : Marks S.L} (hS : S.Fits) {x : ℝ} {X Y : Q} (h : Rnd S X Y)
    (hX : Mem S M 56 x X) : Mem S M 56 x Y := by
  obtain ⟨s,hs,rfl⟩ := h
  have h₁ : Mem S M (0+s) (x*2^56/2^(0+s)) X := mem_rescale _ hX
  have h₂ := mem_rescale 56 ((Mem.down hS hs h₁).times (2^s))
  have e : (((2^s:ℤ):ℝ)*(x*2^56/2^(0+s)))*2^0/2^56 = x := by
    push_cast
    rw [zero_add]
    field_simp
  rwa [e] at h₂

noncomputable def beqZ (x y : ℤ) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) y)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) y) x
theorem beqZ_ok {x y : ℤ} (h : beqZ x y = true) : x = y := by
  cases x <;> cases y
  · exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
/-- `X`, rounded down, is the stored pack. -/
noncomputable def chk (S : Shape) (C : Lay) (X : Q) (n : ℕ) : Bool :=
  X.fc fun X => mant C n fun s q => and (Nat.ble s 60) ((downL S s X).fc fun Y =>
    and (beqZ Y.a q.a) (and (beqZ Y.b q.b) (and (beqZ Y.c q.c)
      (and (Nat.beq Y.w q.w) (and (Nat.beq Y.z q.z) (Nat.beq Y.r q.r))))))
theorem spread_eq {α : Type} (l : List (ℕ × ℕ)) (x : ℕ) (k : ℕ → α) :
    spread l x k = k (spread l x fun y => y) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    show sN _ (fun y => spread l y k) = k (sN _ fun y => spread l y fun y => y)
    rw [sN_eq,sN_eq,ih]
theorem mant_eq {α : Type} (C : Lay) (n : ℕ) (k : ℕ → Q → α) :
    mant C n k = k (mant C n fun s _ => s) (mant C n fun _ q => q) := by
  unfold mant
  rw [spread_eq,spread_eq _ _ fun u => sN _ fun s => s,spread_eq _ _ fun u => sN _ fun s => (_:Q)]
  simp only [sN_eq]
theorem chk_ok {S : Shape} (hk : 60 ≤ S.F.k) {C : Lay} {X : Q} {n : ℕ} (h : chk S C X n = true) :
    Rnd S X (entry C n) := by
  unfold chk at h
  unfold entry
  rw [Q.fc_eq,mant_eq] at h
  rw [mant_eq]
  revert h
  generalize (mant C n fun s _ => s) = s
  generalize (mant C n fun _ q => q) = q
  intro h
  rw [Q.fc_eq,downL_eq,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨s,(Nat.le_of_ble_eq_true h₀).trans hk,?_⟩
  have e : ((Int.ofNat (Nat.pow 2 s)):ℤ) = 2^s := by
    show ((2^s:ℕ):ℤ) = 2^s
    push_cast
    rfl
  have e' : ((2:ℤ)^s).natAbs = Nat.pow 2 s := by rw [Int.natAbs_pow]; rfl
  rw [sN_eq,mulZ_eq,mulZ_eq,mulZ_eq,e]
  unfold Q.times
  rw [e',beqZ_ok h₁,beqZ_ok h₂,beqZ_ok h₃,Nat.eq_of_beq_eq_true h₄,Nat.eq_of_beq_eq_true h₅,Nat.eq_of_beq_eq_true h₆]
  rfl

/-! ### Lists -/
noncomputable def chkL (S : Shape) (C : Lay) (l : List Q) (k n : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun k _ => Nat.beq k 0)
    (fun X _ ih k n => Nat.rec (motive := fun _ => Bool) false
      (fun k _ => and (chk S C X n) (sN (Nat.shiftRight n C.wide) fun n => ih k n)) k) l k n
theorem chkL_ok {S : Shape} (hk : 60 ≤ S.F.k) {C : Lay} : ∀ {l : List Q} {k n : ℕ}, chkL S C l k n = true →
    List.Forall₂ (Rnd S) l (entries C k n)
  | [],k,n,h => by
    have h' : k = 0 := Nat.eq_of_beq_eq_true h
    subst h'
    exact .nil
  | X::l,0,n,h => Bool.noConfusion h
  | X::l,k+1,n,h => by
    have h' : (chk S C X n && sN (Nat.shiftRight n C.wide) fun n => chkL S C l k n) = true := h
    rw [Bool.and_eq_true,sN_eq] at h'
    exact .cons (chk_ok hk h'.1) (chkL_ok hk h'.2)
noncomputable def allZ {α β : Type} (F : α → β → Bool) (l : List α) (m : List β) : Bool :=
  List.rec (motive := fun _ => List β → Bool) (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b m _ => and (F a b) (ih m)) m) l m
theorem allZ_ok {α β : Type} {F : α → β → Bool} {R : α → β → Prop} (hF : ∀ a b, F a b = true → R a b) :
    ∀ {l : List α} {m : List β}, allZ F l m = true → List.Forall₂ R l m
  | [],[],_ => .nil
  | [],_::_,h => Bool.noConfusion h
  | _::_,[],h => Bool.noConfusion h
  | a::l,b::m,h => by
    have h' : (F a b && allZ F l m) = true := h
    rw [Bool.and_eq_true] at h'
    exact .cons (hF _ _ h'.1) (allZ_ok hF h'.2)

/-! ### A stored total -/
/-- `site`: for every observed cell and every column the coefficients; `ends`: for every observed end the
prices of the columns and the slope. -/
structure Lit where
  site : List (List ℕ)
  rem : List (List ℕ)
  ends : List ℕ
/-- The total that the literal stands for. -/
noncomputable def Lit.total (C : Lay) (P : Panel) (l : Lit) : Total :=
  ⟨l.site.map fun T => T.map fun n => entries C (P.MT+1) n,l.rem,
    l.ends.map fun n => (entries C P.U n,entry C (n >>> (C.wide*P.U))),true⟩
noncomputable def chkT (C : Lay) (P : Panel) (T : Total) (l : Lit) : Bool :=
  Total.rec (motive := fun _ => Bool) (fun site rem ends ok => and ok
    (and (allZ (fun t s => allZ (fun q n => chkL P.S C q (Nat.succ P.MT) n) t s) site l.site)
    (and (allZ (fun t s => allZ Nat.beq t s) rem l.rem)
      (allZ (fun (e : List Q × Q) n => and (chkL P.S C e.1 P.U n) (sN (Nat.shiftRight n (Nat.mul C.wide P.U)) fun n =>
        chk P.S C e.2 n)) ends l.ends)))) T

theorem fam_map {α β : Type} {n : ℕ} {l : List α} {l' : List β} {R : ℕ → α → Prop} {R' : ℕ → β → Prop}
    {r : α → β → Prop} (h : Fam n l R) (hl : List.Forall₂ r l l') (hr : ∀ i a b, r a b → R i a → R' i b) :
    Fam n l' R' := by
  refine ⟨hl.length_eq ▸ h.1,fun i hi => ?_⟩
  have hi' : i < l.length := hl.length_eq ▸ hi
  exact hr i _ _ (hl.get hi' hi) (h.2 i hi')
theorem forall₂_eq {α : Type} : ∀ {l m : List α}, List.Forall₂ (· = ·) l m → l = m
  | [],[],_ => rfl
  | _::_,_::_,.cons h h' => by rw [h,forall₂_eq h']


end W19.Cube
end

/- Source module: E19Pk_T -/
@[expose] public section

/-! Compact stored totals, second form. A stored pack keeps only its linear part, with few bits per digit; what
is dropped (the low digits and the whole quadratic part) is paid in its remainder, and the kernel checks that
the remainder is large enough. A pack that is small against the sum over all segments keeps no digits at all.

Bits of a stored pack, low bits first. If the first byte `s` is below 128: `s` (8), `a+2^23` (24), `w` (16),
`r` (24), then the digits of the linear slots, biased; it stands for `2^s*(a,b,0,w,0,r)`. Otherwise the pack
has 16 bits, the first byte is `128+t` and the second is `r`; it stands for a remainder `2^t*r` alone.
As in `E19RunLit`, the decoding needs no proof, since the digits are compared with computed ones. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false

/-! ### The rounding lemma -/
/-- `X` with its linear digits cut to multiples of `t = 2^s`; the quadratic part goes to the remainder. -/
theorem _root_.W19.Mem.keep {S : Shape} {M : Marks S.L} (hS : S.Fits) {e s t w r : ℕ} {x : ℝ} {a b : ℤ} {X : Q}
    (hX : Mem S M e x X) (ht : t = 2^s) (h₀ : s ≤ S.F.k) (h₁ : X.w < S.lim) (h₂ : t*S.L < S.lim)
    (ha : Int.shiftRight X.a s = a) (hb : S.F.cut s X.b = b) (hw : S.F.size b ≤ w)
    (hr : S.F.size (X.b-b*t)+X.z+X.r+t ≤ t*r) : Mem S M e x ⟨a*t,b*t,0,t*w,0,t*r⟩ := by
  obtain ⟨f,g,k₀,k₁,k₂,k₃,k₄,k₅⟩ := hX.ex
  obtain ⟨c₁,c₂⟩ := cut_rep hS k₁ k₃ h₁ h₀
  rw [hb] at c₁ c₂
  have hp : (0:ℤ) < 2^s := by positivity
  have htz : (t:ℤ) = 2^s := by rw [ht]; push_cast; rfl
  -- the digits that are dropped
  have hd : X.b-b*t = enc (S.F.k+1) S.L (fun i => f i%2^s) := by
    rw [k₁,c₁,htz,mul_comm,←enc_smul,enc_sub]
    exact enc_congr fun i _ => by have := Int.mul_ediv_add_emod (f i) (2^s); linarith
  have hn : norm1 S.L (fun i => f i%2^s) ≤ ((t*S.L:ℕ):ℤ) := by
    unfold norm1
    refine (sum_le_sum (g:=fun _ => (t:ℤ)) fun i _ => ?_).trans (by simp [mul_comm])
    rw [abs_of_nonneg (Int.emod_nonneg _ hp.ne'),htz]
    exact (Int.emod_lt_of_pos _ hp).le
  have hz := size_rep hS hd hn h₂
  refine ⟨fun i => (t:ℤ)*(f i/2^s),fun _ => 0,?_,?_,(enc_zero _ _).symm,?_,by simp [norm1],?_⟩
  · intro i hi
    refine k₀ i fun hf => hi ?_
    simp [hf]
  · show b*t = _
    rw [enc_smul,←c₁,mul_comm]
  · rw [norm1_smul,abs_of_nonneg (Int.natCast_nonneg t)]
    push_cast
    exact mul_le_mul_of_nonneg_left (c₂.trans (by exact_mod_cast hw)) (Int.natCast_nonneg t)
  · have hs : a = X.a/2^s := by
      rw [←ha]
      have := Int.shiftRight_eq_div_pow X.a s
      push_cast at this
      exact this
    have e₁ : |(X.a:ℝ)-((a*t:ℤ):ℝ)| ≤ t := by
      have h₃ : X.a-a*t = X.a%2^s := by
        rw [hs,htz]
        have := Int.mul_ediv_add_emod X.a (2^s)
        linarith
      rw [←Int.cast_sub,h₃,abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ hp.ne')]
      have h₄ := (Int.emod_lt_of_pos X.a hp).le
      rw [←htz] at h₄
      have h₅ : ((X.a%2^s:ℤ):ℝ) ≤ ((t:ℤ):ℝ) := by rw [←htz]; exact_mod_cast h₄
      simpa using h₅
    have e₂ : pair S.L M.μ f-pair S.L M.μ (fun i => (t:ℤ)*(f i/2^s)) = pair S.L M.μ (fun i => f i%2^s) := by
      unfold pair
      rw [←sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h₃ : f i = (t:ℤ)*(f i/2^s)+f i%2^s := by rw [htz]; exact (Int.mul_ediv_add_emod _ _).symm
      have h₄ : (f i:ℝ) = (((t:ℤ)*(f i/2^s):ℤ):ℝ)+((f i%2^s:ℤ):ℝ) := by exact_mod_cast h₃
      rw [h₄]
      push_cast
      ring
    have e₃ : |pair S.L M.μ (fun i => f i%2^s)| ≤ ((S.F.size (X.b-b*t):ℕ):ℝ) :=
      (pair_le M.μ_le).trans (by exact_mod_cast hz)
    have e₄ : |pair S.L M.ν g| ≤ (X.z:ℝ) := (pair_le M.ν_le).trans (by exact_mod_cast k₄)
    have e₅ : ((S.F.size (X.b-b*t):ℕ):ℝ)+X.z+X.r+t ≤ ((t*r:ℕ):ℝ) := by exact_mod_cast hr
    have e₆ : pair S.L M.ν (fun _ => 0) = 0 := by simp [pair]
    show |x*2^e-(((a*t:ℤ):ℝ)+pair S.L M.μ (fun i => (t:ℤ)*(f i/2^s))+pair S.L M.ν (fun _ => 0))| ≤ ((t*r:ℕ):ℝ)
    rw [e₆]
    have e₇ : x*2^e-(((a*t:ℤ):ℝ)+pair S.L M.μ (fun i => (t:ℤ)*(f i/2^s))+0) =
        (x*2^e-(X.a+pair S.L M.μ f+pair S.L M.ν g))+((X.a:ℝ)-((a*t:ℤ):ℝ))+
        pair S.L M.μ (fun i => f i%2^s)+pair S.L M.ν g := by
      rw [←e₂]
      ring
    rw [e₇]
    have d₁ := abs_add_three (x*2^e-(X.a+pair S.L M.μ f+pair S.L M.ν g)) ((X.a:ℝ)-((a*t:ℤ):ℝ))
      (pair S.L M.μ (fun i => f i%2^s))
    have d₂ := abs_add_le (x*2^e-(X.a+pair S.L M.μ f+pair S.L M.ν g)+((X.a:ℝ)-((a*t:ℤ):ℝ))+
      pair S.L M.μ (fun i => f i%2^s)) (pair S.L M.ν g)
    linarith

/-! ### Stored packs -/
/-- Layout: bits of a pack with digits, mask of its digits, the steps that move them to the slots, their offset. -/
structure LayP where
  wide : ℕ
  mask : ℕ
  steps : List (ℕ × ℕ)
  offb : ℕ
/-- The fields of the lowest stored pack. -/
noncomputable def pk {α : Type} (C : LayP) (n : ℕ) (keep : ℕ → ℤ → ℤ → ℕ → ℕ → α) (drop : ℕ → ℕ → α) : α :=
  sN (Nat.land n 255) fun s =>
  Bool.rec (motive := fun _ => α) (drop (Nat.sub s 128) (Nat.land (Nat.shiftRight n 8) 255))
    (spread C.steps (Nat.land (Nat.shiftRight n 72) C.mask) fun u =>
      keep s (subZ (Nat.land (Nat.shiftRight n 8) 16777215) 8388608) (subZ u C.offb)
        (Nat.land (Nat.shiftRight n 32) 65535) (Nat.land (Nat.shiftRight n 48) 16777215)) (Nat.blt s 128)
/-- The lowest stored pack. -/
noncomputable def packAt (C : LayP) (n : ℕ) : Q :=
  pk C n (fun s a b w r => sN (Nat.pow 2 s) fun t =>
      ⟨mulZ a (Int.ofNat t),mulZ b (Int.ofNat t),Int.ofNat 0,Nat.mul t w,0,Nat.mul t r⟩)
    fun t r => ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.mul (Nat.pow 2 t) r⟩
/-- What follows the lowest stored pack. -/
noncomputable def restAt (C : LayP) (n : ℕ) : ℕ :=
  Nat.shiftRight n (Bool.rec (motive := fun _ => ℕ) 16 C.wide (Nat.blt (Nat.land n 255) 128))
/-- `k` stored packs. -/
noncomputable def packs (C : LayP) (k n : ℕ) : List Q :=
  Nat.rec (motive := fun _ => ℕ → List Q) (fun _ => []) (fun _ ih n => packAt C n :: ih (restAt C n)) k n
noncomputable def skip (C : LayP) (k n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n) (fun _ ih n => sN (restAt C n) ih) k n

/-- `X` lies in the lowest stored pack. -/
noncomputable def fits (S : Shape) (C : LayP) (X : Q) (n : ℕ) : Bool :=
  X.fc fun X => pk C n (fun s a b w r => sN (Nat.pow 2 s) fun t =>
      and (Nat.ble s S.F.k) (and (Nat.blt X.w S.lim) (and (Nat.blt (Nat.mul t S.L) S.lim)
        (and (beqZ (shrL s X.a) a) (and (beqZ (cutQ S.F s X.b) b) (and (Nat.ble (sizeL S.F b) w)
          (Nat.ble (Nat.add (Nat.add (Nat.add (sizeL S.F (FR.sub X.b (mulZ b (Int.ofNat t)))) X.z) X.r) t)
            (Nat.mul t r))))))))
    fun t r => Nat.ble X.magL (Nat.mul (Nat.pow 2 t) r)
theorem pk_cases (C : LayP) (n : ℕ) :
    (∃ s a b w r, ∀ {α : Type} (k : ℕ → ℤ → ℤ → ℕ → ℕ → α) (d : ℕ → ℕ → α), pk C n k d = k s a b w r) ∨
    ∃ t r, ∀ {α : Type} (k : ℕ → ℤ → ℤ → ℕ → ℕ → α) (d : ℕ → ℕ → α), pk C n k d = d t r := by
  cases h : Nat.blt (Nat.land n 255) 128
  · refine Or.inr ⟨Nat.sub (Nat.land n 255) 128,Nat.land (Nat.shiftRight n 8) 255,fun k d => ?_⟩
    unfold pk
    rw [sN_eq,h]
  · refine Or.inl ⟨Nat.land n 255,subZ (Nat.land (Nat.shiftRight n 8) 16777215) 8388608,
      subZ (spread C.steps (Nat.land (Nat.shiftRight n 72) C.mask) fun u => u) C.offb,
      Nat.land (Nat.shiftRight n 32) 65535,Nat.land (Nat.shiftRight n 48) 16777215,fun k d => ?_⟩
    unfold pk
    rw [sN_eq,h]
    exact spread_eq _ _ _
theorem fits_ok {S : Shape} {M : Marks S.L} (hS : S.Fits) {C : LayP} {X : Q} {n : ℕ} (h : fits S C X n = true)
    {e : ℕ} {x : ℝ} (hX : Mem S M e x X) : Mem S M e x (packAt C n) := by
  unfold fits at h
  unfold packAt
  rw [Q.fc_eq] at h
  rcases pk_cases C n with ⟨s,a,b,w,r,hk⟩ | ⟨t,r,hk⟩
  · rw [hk] at h ⊢
    simp only [sN_eq,mulZ_eq] at h ⊢
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      shrL_eq,cutQ_eq,sizeL_eq,sizeL_eq,FR.sub_eq] at h
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
    exact hX.keep hS (t:=Nat.pow 2 s) rfl (Nat.le_of_ble_eq_true h₀) (Nat.blt_eq.mp h₁) (Nat.blt_eq.mp h₂)
      (beqZ_ok h₃) (beqZ_ok h₄) (Nat.le_of_ble_eq_true h₅) (Nat.le_of_ble_eq_true h₆)
  · rw [hk] at h ⊢
    rw [Q.magL_eq] at h
    exact Mem.bound S M e (hX.mag.trans (by exact_mod_cast Nat.le_of_ble_eq_true h))

/-! ### Lists and totals, as in `E19RunLit` -/
/-- `Y` encloses everything that `X` encloses. -/
def Wider (S : Shape) (X Y : Q) : Prop := ∀ (M : Marks S.L) (x : ℝ), Mem S M 56 x X → Mem S M 56 x Y
noncomputable def fitsL (S : Shape) (C : LayP) (l : List Q) (k n : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun k _ => Nat.beq k 0)
    (fun X _ ih k n => Nat.rec (motive := fun _ => Bool) false
      (fun k _ => and (fits S C X n) (sN (restAt C n) fun n => ih k n)) k) l k n
theorem fitsL_ok {S : Shape} (hS : S.Fits) {C : LayP} : ∀ {l : List Q} {k n : ℕ}, fitsL S C l k n = true →
    List.Forall₂ (Wider S) l (packs C k n)
  | [],k,n,h => by
    have h' : k = 0 := Nat.eq_of_beq_eq_true h
    subst h'
    exact .nil
  | X::l,0,n,h => Bool.noConfusion h
  | X::l,k+1,n,h => by
    have h' : (fits S C X n && sN (restAt C n) fun n => fitsL S C l k n) = true := h
    rw [Bool.and_eq_true,sN_eq] at h'
    exact .cons (fun _ _ => fits_ok hS h'.1) (fitsL_ok hS h'.2)

/-- The total that a compact literal stands for. -/
noncomputable def _root_.W19.Cube.Lit.tot (C : LayP) (P : Panel) (l : Lit) : Total :=
  ⟨l.site.map fun T => T.map fun n => packs C (P.MT+1) n,l.rem,
    l.ends.map fun n => (packs C P.U n,packAt C (skip C P.U n)),true⟩
noncomputable def fitsT (C : LayP) (P : Panel) (T : Total) (l : Lit) : Bool :=
  Total.rec (motive := fun _ => Bool) (fun site rem ends ok => and ok
    (and (allZ (fun t s => allZ (fun q n => fitsL P.S C q (Nat.succ P.MT) n) t s) site l.site)
    (and (allZ (fun t s => allZ Nat.beq t s) rem l.rem)
      (allZ (fun (e : List Q × Q) n => and (fitsL P.S C e.1 P.U n) (fits P.S C e.2 (skip C P.U n))) ends l.ends)))) T
end W19.Cube
end
