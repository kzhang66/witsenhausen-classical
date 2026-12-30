/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.FW3
public import WitsBenchmark.V14GeoBareBands
public import WitsBenchmark.V14GeoBareSmall


public import WitsBenchmark.WarmReplayGeoExit

public import WitsBenchmark.WarmReplayGeoSeed
public import WitsBenchmark.V14GeoBareAudit
public import WitsBenchmark.V14GeoBarePart0242



/- Source module: BEnt -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
/-! Fast form of `entryTest` (V14GeoBareEntry). -/
namespace Wits.Gaussian.V14.Geo.Bare.Fast
open Wits.Gaussian.V14.P1B94.Isolated.Fast
noncomputable section
def bandF (n : Nat) : Nat := (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec band42 band41 (Nat.ble n 167)) (Bool.rec band40 band39 (Nat.ble n 159)) (Nat.ble n 163)) (Bool.rec (Bool.rec band38 band37 (Nat.ble n 151)) band36 (Nat.ble n 147)) (Nat.ble n 155)) (Bool.rec (Bool.rec (Bool.rec band35 band34 (Nat.ble n 139)) band33 (Nat.ble n 135)) (Bool.rec (Bool.rec bandPlus131 bandPlus130 (Nat.ble n 130)) bandPlus129 (Nat.ble n 129)) (Nat.ble n 131)) (Nat.ble n 143)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec band32 bandPlus127 (Nat.ble n 127)) (Bool.rec bandPlus126 bandPlus125 (Nat.ble n 125)) (Nat.ble n 126)) (Bool.rec (Bool.rec band31 bandPlus123 (Nat.ble n 123)) bandPlus122 (Nat.ble n 122)) (Nat.ble n 124)) (Bool.rec (Bool.rec (Bool.rec bandPlus121 band30 (Nat.ble n 120)) band29 (Nat.ble n 119)) (Bool.rec (Bool.rec band28 band27 (Nat.ble n 111)) band26 (Nat.ble n 107)) (Nat.ble n 115)) (Nat.ble n 121)) (Nat.ble n 128)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec band25 band24 (Nat.ble n 99)) (Bool.rec band23 band22 (Nat.ble n 91)) (Nat.ble n 95)) (Bool.rec (Bool.rec band21 band20 (Nat.ble n 83)) band19 (Nat.ble n 79)) (Nat.ble n 87)) (Bool.rec (Bool.rec (Bool.rec band18 band17 (Nat.ble n 71)) band16 (Nat.ble n 67)) (Bool.rec (Bool.rec band15 band14 (Nat.ble n 59)) band13 (Nat.ble n 55)) (Nat.ble n 63)) (Nat.ble n 75)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec band12 band11 (Nat.ble n 47)) (Bool.rec band10 band9 (Nat.ble n 39)) (Nat.ble n 43)) (Bool.rec (Bool.rec band8 band7 (Nat.ble n 31)) band6 (Nat.ble n 27)) (Nat.ble n 35)) (Bool.rec (Bool.rec (Bool.rec band5 band4 (Nat.ble n 19)) band3 (Nat.ble n 15)) (Bool.rec (Bool.rec band2 band1 (Nat.ble n 7)) band0 (Nat.ble n 3)) (Nat.ble n 11)) (Nat.ble n 23)) (Nat.ble n 51)) (Nat.ble n 103))
def maxF (a b : Nat) : Nat := Nat.add a (Nat.sub b a)
def sheetU (d : Nat) : Nat :=
  Nat.land (Nat.shiftRight (pickF (Nat.div d 1000)) (Nat.mul 100 (Nat.mod d 1000))) 1125899906842623
def permF (L Y A P C : Nat) : Bool :=
  both (Nat.ble 1 C) (both (Nat.ble (Nat.add A P) (Nat.div (Nat.mul L P) 1000)) (Nat.ble (Nat.mul 400000 (Nat.add A P)) (Nat.mul (Nat.mul Y L) P)))
def cellR (U A P D : Nat) (p : Bool) : Nat :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul (Bool.rec (Nat.mul (Nat.add U 1242) (Nat.add U 1242)) (Nat.mul U U) p) A) D) (Nat.mul 4000000 (Nat.add A P)))
def cellS (L U Y Q A C D : Nat) : Nat := cellR U A (Nat.mul Q D) D (permF L Y A (Nat.mul Q C) C)
def cellT (L U Y Q A : Nat) : Nat := cellS L U Y Q A
  (sheetF (maxF (Nat.sub (Nat.mul 20 Y) L) (Nat.sub U (Nat.mul 20 (Nat.succ Y)))))
  (sheetU (maxF (Nat.sub (Nat.mul 20 Y) U) (Nat.sub L (Nat.mul 20 (Nat.succ Y)))))
def innerF (L U Q W n : Nat) : Nat :=
  Nat.rec 0 (fun i v => Nat.add v (cellT L U (Nat.add 150 (Nat.add i 60)) Q (wordF W (Nat.add i 60)))) n
def widthF (a b : Nat) : Nat := Nat.sub (Nat.add (quantF a) 10) (quantF b)
def s40F (i j k : Nat) : Nat := Nat.add (Nat.mul 4 (Nat.succ i)) (minF (Nat.mul 4 k) (Nat.succ j))
def feesF (i j n : Nat) : Nat := Nat.rec 0 (fun k v => Nat.add v (Nat.mul (widthF (s40F i j k) (s40F i j (Nat.succ k))) (bandF (minF (Nat.mul 4 (Nat.succ k)) (Nat.succ j))))) n
def packF (i j : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul 150000000000000000 oldBand) (Nat.mul (widthF (Nat.sub (Nat.mul 4 (Nat.succ i)) 164) (Nat.mul 4 (Nat.succ i))) band0)) (feesF i j 42)
def lowF' (L U n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add U 1242) (Nat.add U 1242))
  (sheetU (maxF (Nat.sub (Nat.mul 20 (Nat.add 150 (Nat.add (Nat.mul 5 i) 4))) U) (Nat.sub L (Nat.mul 20 (Nat.succ (Nat.add 150 (Nat.add (Nat.mul 5 i) 4)))))))) 4000000))) n
def highF' (U Q A : Nat) : Nat := Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add U 1242) (Nat.add U 1242)) A) (Nat.mul 4000000 Q))
def farF (U Q W n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v (highF' U Q (wordF W (Nat.add 410 (Nat.mul 10 i))))) n
def chargeF (L U Q W : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 5 (lowF' L U 12)) (innerF L U Q W 350)) (Nat.mul 10 (farF U Q W 30))) (Nat.mul 540 (highF' U Q (wordF W 710))))
    (Nat.mul 80000 (Nat.add (bellUpper (Nat.mul 50 (Nat.sub L 3000))) (bellUpper (Nat.mul 50 (Nat.sub 28000 U)))))
def billsF (i j I J s : Nat) : Nat := chargeF (signalN i j) (signalN I J) (quantF (Nat.add (Nat.mul 4 (Nat.succ I)) (Nat.succ s))) (packF I s)
def entryG (i j I J s c : Nat) : Bool :=
  Nat.beq (Nat.add (boxStage i j I J) (billsF i j I J s)) c
def entryF (k : Nat) : Bool :=
  entryG (entryA k) (entryQ k) (entryHighA k) (entryHighQ k) (stretch (entryHighQ k)) (entryCost k)
end
theorem band_tab : ∀ n : Fin 172, bandF n.val = extraBook n.val := by decide +kernel
theorem maxF_eq (a b : Nat) : maxF a b = max a b := by show a+(b-a) = _; omega
theorem sheetU_eq (d : Nat) : sheetU d = sheetUp d := by
  refine (land_mask _ 50).trans ?_
  rw [pick_eq]
  rfl
theorem perm_eq (L Y Q A C : Nat) : permF L Y A (Nat.mul Q C) C = permit L Y Q A C := by
  unfold permF permit
  simp only [both_eq,ble_dec,Bool.decide_and]
  rfl
theorem cell_eq (L U Y Q A : Nat) : cellT L U Y Q A = boxBill L U Y Q A := by
  unfold cellT cellS
  rw [maxF_eq,maxF_eq,sheet_eq,sheetU_eq,perm_eq]
  unfold cellR boxBill
  show _ = natUp ((if permit L Y Q A (sheetLo (highNoise L U Y)) then U else U+1242)*(if permit L Y Q A (sheetLo (highNoise L U Y)) then U else U+1242)*A*sheetUp (lowNoise L U Y)) (4000000*(A+Q*sheetUp (lowNoise L U Y)))
  rw [show max (Nat.sub (Nat.mul 20 Y) L) (Nat.sub U (Nat.mul 20 (Nat.succ Y))) = highNoise L U Y from rfl,
    show max (Nat.sub (Nat.mul 20 Y) U) (Nat.sub L (Nat.mul 20 (Nat.succ Y))) = lowNoise L U Y from rfl]
  cases permit L Y Q A (sheetLo (highNoise L U Y)) <;> rfl
theorem inner_eq (L U Q W n : Nat) : innerF L U Q W n = serial (fun n => boxBill L U (sight (n+60)) Q (wordAt W (n+60))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    show innerF L U Q W n + cellT L U (sight (n+60)) Q (wordF W (n+60)) = _
    rw [cell_eq,word_eq']
theorem width_eq (a b : Nat) : widthF a b = width40 a b := by unfold widthF; rw [quant_eq,quant_eq]; rfl
theorem s40_eq (i j k : Nat) : s40F i j k = s40 i j k := by unfold s40F; rw [min_eq]; rfl
theorem fees_eq {i j : Nat} (n : Nat) (hn : n ≤ 42) : feesF i j n = serial (fun k => width40 (s40 i j k) (s40 i j (k+1))*extraBook (q40 j (k+1))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih (by omega)]
    show feesF i j n + widthF (s40F i j n) (s40F i j (n+1)) * bandF (minF (4*(n+1)) (j+1)) = _
    rw [width_eq,s40_eq,s40_eq,min_eq,band_tab ⟨min (4*(n+1)) (j+1),by omega⟩]
    rfl
theorem pack_eq {i j : Nat} : packF i j = packedFee oldBand extraBook i j := by
  unfold packF packedFee
  rw [fees_eq 42 (Nat.le_refl _),width_eq]
  rfl
theorem low_eq' (L U n : Nat) : lowF' L U n = serial (fun n => lowSlice L U (5*n+4)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    refine congrArg (Nat.add (lowF' L U n)) ?_
    show Nat.succ (Nat.div (Nat.mul _ (sheetU (maxF _ _))) _) = _
    rw [maxF_eq,sheetU_eq]
    rfl
theorem far_eq (U Q W n : Nat) : farF U Q W n = serial (fun n => highSlice U Q (wordAt W (410+10*n))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    refine congrArg (Nat.add (farF U Q W n)) ?_
    show highF' U Q (wordF W (410+10*n)) = _
    rw [word_eq']
    rfl
theorem charge_eq (L U Q W : Nat) : chargeF L U Q W = chargeSlice L U Q W := by
  unfold chargeF chargeSlice innerSlice
  rw [low_eq',inner_eq,far_eq,word_eq']
  rfl
theorem entry_ok {k : Nat} (h : entryF k = true) : entryTest k = true := by
  unfold entryF entryG at h
  rw [beq_iff] at h
  unfold billsF at h
  rw [charge_eq,quant_eq,pack_eq] at h
  exact decide_eq_true h
theorem entries_of {g : Nat → Nat} {n : Nat} (h : allF (fun i => entryF (g i)) n = true) :
    inspectAll (fun x => entryTest (g x)) n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := (both_eq _ _).symm.trans h
    rw [Bool.and_eq_true] at k
    unfold inspectAll
    rw [Bool.and_eq_true]
    exact ⟨entry_ok k.1,ih k.2⟩
end Wits.Gaussian.V14.Geo.Bare.Fast
end

/- Source module: V14GeoBareEntry0431_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify431 : inspectAll (fun n => entryTest (431+n)) 3 = true := Fast.entries_of (g := fun n => 431+n) (by decide +kernel)

theorem throughEntry434 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 434, entryTest i = true := add_checks (p:=entryTest) seed verify431

theorem verify434 : inspectAll (fun n => entryTest (434+n)) 3 = true := Fast.entries_of (g := fun n => 434+n) (by decide +kernel)

theorem throughEntry437 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 437, entryTest i = true := add_checks (p:=entryTest) (throughEntry434 seed) verify434

theorem verify437 : inspectAll (fun n => entryTest (437+n)) 3 = true := Fast.entries_of (g := fun n => 437+n) (by decide +kernel)

theorem throughEntry440 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 440, entryTest i = true := add_checks (p:=entryTest) (throughEntry437 seed) verify437

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0440_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify440 : inspectAll (fun n => entryTest (440+n)) 3 = true := Fast.entries_of (g := fun n => 440+n) (by decide +kernel)

theorem throughEntry443 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 443, entryTest i = true := add_checks (p:=entryTest) (throughEntry440 seed) verify440

theorem verify443 : inspectAll (fun n => entryTest (443+n)) 3 = true := Fast.entries_of (g := fun n => 443+n) (by decide +kernel)

theorem throughEntry446 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 446, entryTest i = true := add_checks (p:=entryTest) (throughEntry443 seed) verify443

theorem verify446 : inspectAll (fun n => entryTest (446+n)) 3 = true := Fast.entries_of (g := fun n => 446+n) (by decide +kernel)

theorem throughEntry449 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 449, entryTest i = true := add_checks (p:=entryTest) (throughEntry446 seed) verify446

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0449_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify449 : inspectAll (fun n => entryTest (449+n)) 3 = true := Fast.entries_of (g := fun n => 449+n) (by decide +kernel)

theorem throughEntry452 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 452, entryTest i = true := add_checks (p:=entryTest) (throughEntry449 seed) verify449

theorem verify452 : inspectAll (fun n => entryTest (452+n)) 3 = true := Fast.entries_of (g := fun n => 452+n) (by decide +kernel)

theorem throughEntry455 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 455, entryTest i = true := add_checks (p:=entryTest) (throughEntry452 seed) verify452

theorem verify455 : inspectAll (fun n => entryTest (455+n)) 3 = true := Fast.entries_of (g := fun n => 455+n) (by decide +kernel)

theorem throughEntry458 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 458, entryTest i = true := add_checks (p:=entryTest) (throughEntry455 seed) verify455

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0458_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify458 : inspectAll (fun n => entryTest (458+n)) 3 = true := Fast.entries_of (g := fun n => 458+n) (by decide +kernel)

theorem throughEntry461 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 461, entryTest i = true := add_checks (p:=entryTest) (throughEntry458 seed) verify458

theorem verify461 : inspectAll (fun n => entryTest (461+n)) 3 = true := Fast.entries_of (g := fun n => 461+n) (by decide +kernel)

theorem throughEntry464 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 464, entryTest i = true := add_checks (p:=entryTest) (throughEntry461 seed) verify461

theorem verify464 : inspectAll (fun n => entryTest (464+n)) 3 = true := Fast.entries_of (g := fun n => 464+n) (by decide +kernel)

theorem throughEntry467 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 467, entryTest i = true := add_checks (p:=entryTest) (throughEntry464 seed) verify464

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0467_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify467 : inspectAll (fun n => entryTest (467+n)) 3 = true := Fast.entries_of (g := fun n => 467+n) (by decide +kernel)

theorem throughEntry470 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 470, entryTest i = true := add_checks (p:=entryTest) (throughEntry467 seed) verify467

theorem verify470 : inspectAll (fun n => entryTest (470+n)) 3 = true := Fast.entries_of (g := fun n => 470+n) (by decide +kernel)

theorem throughEntry473 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 473, entryTest i = true := add_checks (p:=entryTest) (throughEntry470 seed) verify470

theorem verify473 : inspectAll (fun n => entryTest (473+n)) 3 = true := Fast.entries_of (g := fun n => 473+n) (by decide +kernel)

theorem throughEntry476 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 476, entryTest i = true := add_checks (p:=entryTest) (throughEntry473 seed) verify473

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0476_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify476 : inspectAll (fun n => entryTest (476+n)) 3 = true := Fast.entries_of (g := fun n => 476+n) (by decide +kernel)

theorem throughEntry479 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 479, entryTest i = true := add_checks (p:=entryTest) (throughEntry476 seed) verify476

theorem verify479 : inspectAll (fun n => entryTest (479+n)) 3 = true := Fast.entries_of (g := fun n => 479+n) (by decide +kernel)

theorem throughEntry482 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 482, entryTest i = true := add_checks (p:=entryTest) (throughEntry479 seed) verify479

theorem verify482 : inspectAll (fun n => entryTest (482+n)) 3 = true := Fast.entries_of (g := fun n => 482+n) (by decide +kernel)

theorem throughEntry485 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 485, entryTest i = true := add_checks (p:=entryTest) (throughEntry482 seed) verify482

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0485_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify485 : inspectAll (fun n => entryTest (485+n)) 3 = true := Fast.entries_of (g := fun n => 485+n) (by decide +kernel)

theorem throughEntry488 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 488, entryTest i = true := add_checks (p:=entryTest) (throughEntry485 seed) verify485

theorem verify488 : inspectAll (fun n => entryTest (488+n)) 3 = true := Fast.entries_of (g := fun n => 488+n) (by decide +kernel)

theorem throughEntry491 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 491, entryTest i = true := add_checks (p:=entryTest) (throughEntry488 seed) verify488

theorem verify491 : inspectAll (fun n => entryTest (491+n)) 3 = true := Fast.entries_of (g := fun n => 491+n) (by decide +kernel)

theorem throughEntry494 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 494, entryTest i = true := add_checks (p:=entryTest) (throughEntry491 seed) verify491

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0494_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify494 : inspectAll (fun n => entryTest (494+n)) 3 = true := Fast.entries_of (g := fun n => 494+n) (by decide +kernel)

theorem throughEntry497 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 497, entryTest i = true := add_checks (p:=entryTest) (throughEntry494 seed) verify494

theorem verify497 : inspectAll (fun n => entryTest (497+n)) 3 = true := Fast.entries_of (g := fun n => 497+n) (by decide +kernel)

theorem throughEntry500 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 500, entryTest i = true := add_checks (p:=entryTest) (throughEntry497 seed) verify497

theorem verify500 : inspectAll (fun n => entryTest (500+n)) 3 = true := Fast.entries_of (g := fun n => 500+n) (by decide +kernel)

theorem throughEntry503 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 503, entryTest i = true := add_checks (p:=entryTest) (throughEntry500 seed) verify500

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0503_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify503 : inspectAll (fun n => entryTest (503+n)) 3 = true := Fast.entries_of (g := fun n => 503+n) (by decide +kernel)

theorem throughEntry506 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 506, entryTest i = true := add_checks (p:=entryTest) (throughEntry503 seed) verify503

theorem verify506 : inspectAll (fun n => entryTest (506+n)) 3 = true := Fast.entries_of (g := fun n => 506+n) (by decide +kernel)

theorem throughEntry509 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 509, entryTest i = true := add_checks (p:=entryTest) (throughEntry506 seed) verify506

theorem verify509 : inspectAll (fun n => entryTest (509+n)) 3 = true := Fast.entries_of (g := fun n => 509+n) (by decide +kernel)

theorem throughEntry512 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 512, entryTest i = true := add_checks (p:=entryTest) (throughEntry509 seed) verify509

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0512_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify512 : inspectAll (fun n => entryTest (512+n)) 3 = true := Fast.entries_of (g := fun n => 512+n) (by decide +kernel)

theorem throughEntry515 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 515, entryTest i = true := add_checks (p:=entryTest) (throughEntry512 seed) verify512

theorem verify515 : inspectAll (fun n => entryTest (515+n)) 3 = true := Fast.entries_of (g := fun n => 515+n) (by decide +kernel)

theorem throughEntry518 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 518, entryTest i = true := add_checks (p:=entryTest) (throughEntry515 seed) verify515

theorem verify518 : inspectAll (fun n => entryTest (518+n)) 3 = true := Fast.entries_of (g := fun n => 518+n) (by decide +kernel)

theorem throughEntry521 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 521, entryTest i = true := add_checks (p:=entryTest) (throughEntry518 seed) verify518

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0521_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify521 : inspectAll (fun n => entryTest (521+n)) 3 = true := Fast.entries_of (g := fun n => 521+n) (by decide +kernel)

theorem throughEntry524 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 524, entryTest i = true := add_checks (p:=entryTest) (throughEntry521 seed) verify521

theorem verify524 : inspectAll (fun n => entryTest (524+n)) 3 = true := Fast.entries_of (g := fun n => 524+n) (by decide +kernel)

theorem throughEntry527 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 527, entryTest i = true := add_checks (p:=entryTest) (throughEntry524 seed) verify524

theorem verify527 : inspectAll (fun n => entryTest (527+n)) 3 = true := Fast.entries_of (g := fun n => 527+n) (by decide +kernel)

theorem throughEntry530 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 530, entryTest i = true := add_checks (p:=entryTest) (throughEntry527 seed) verify527

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0530_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify530 : inspectAll (fun n => entryTest (530+n)) 3 = true := Fast.entries_of (g := fun n => 530+n) (by decide +kernel)

theorem throughEntry533 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 533, entryTest i = true := add_checks (p:=entryTest) (throughEntry530 seed) verify530

theorem verify533 : inspectAll (fun n => entryTest (533+n)) 3 = true := Fast.entries_of (g := fun n => 533+n) (by decide +kernel)

theorem throughEntry536 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 536, entryTest i = true := add_checks (p:=entryTest) (throughEntry533 seed) verify533

theorem verify536 : inspectAll (fun n => entryTest (536+n)) 3 = true := Fast.entries_of (g := fun n => 536+n) (by decide +kernel)

theorem throughEntry539 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 539, entryTest i = true := add_checks (p:=entryTest) (throughEntry536 seed) verify536

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0539_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify539 : inspectAll (fun n => entryTest (539+n)) 3 = true := Fast.entries_of (g := fun n => 539+n) (by decide +kernel)

theorem throughEntry542 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 542, entryTest i = true := add_checks (p:=entryTest) (throughEntry539 seed) verify539

theorem verify542 : inspectAll (fun n => entryTest (542+n)) 3 = true := Fast.entries_of (g := fun n => 542+n) (by decide +kernel)

theorem throughEntry545 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 545, entryTest i = true := add_checks (p:=entryTest) (throughEntry542 seed) verify542

theorem verify545 : inspectAll (fun n => entryTest (545+n)) 3 = true := Fast.entries_of (g := fun n => 545+n) (by decide +kernel)

theorem throughEntry548 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 548, entryTest i = true := add_checks (p:=entryTest) (throughEntry545 seed) verify545

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0548_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify548 : inspectAll (fun n => entryTest (548+n)) 3 = true := Fast.entries_of (g := fun n => 548+n) (by decide +kernel)

theorem throughEntry551 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 551, entryTest i = true := add_checks (p:=entryTest) (throughEntry548 seed) verify548

theorem verify551 : inspectAll (fun n => entryTest (551+n)) 3 = true := Fast.entries_of (g := fun n => 551+n) (by decide +kernel)

theorem throughEntry554 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 554, entryTest i = true := add_checks (p:=entryTest) (throughEntry551 seed) verify551

theorem verify554 : inspectAll (fun n => entryTest (554+n)) 3 = true := Fast.entries_of (g := fun n => 554+n) (by decide +kernel)

theorem throughEntry557 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 557, entryTest i = true := add_checks (p:=entryTest) (throughEntry554 seed) verify554

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0557_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify557 : inspectAll (fun n => entryTest (557+n)) 3 = true := Fast.entries_of (g := fun n => 557+n) (by decide +kernel)

theorem throughEntry560 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 560, entryTest i = true := add_checks (p:=entryTest) (throughEntry557 seed) verify557

theorem verify560 : inspectAll (fun n => entryTest (560+n)) 3 = true := Fast.entries_of (g := fun n => 560+n) (by decide +kernel)

theorem throughEntry563 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 563, entryTest i = true := add_checks (p:=entryTest) (throughEntry560 seed) verify560

theorem verify563 : inspectAll (fun n => entryTest (563+n)) 3 = true := Fast.entries_of (g := fun n => 563+n) (by decide +kernel)

theorem throughEntry566 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 566, entryTest i = true := add_checks (p:=entryTest) (throughEntry563 seed) verify563

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0566_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify566 : inspectAll (fun n => entryTest (566+n)) 3 = true := Fast.entries_of (g := fun n => 566+n) (by decide +kernel)

theorem throughEntry569 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 569, entryTest i = true := add_checks (p:=entryTest) (throughEntry566 seed) verify566

theorem verify569 : inspectAll (fun n => entryTest (569+n)) 3 = true := Fast.entries_of (g := fun n => 569+n) (by decide +kernel)

theorem throughEntry572 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 572, entryTest i = true := add_checks (p:=entryTest) (throughEntry569 seed) verify569

theorem verify572 : inspectAll (fun n => entryTest (572+n)) 3 = true := Fast.entries_of (g := fun n => 572+n) (by decide +kernel)

theorem throughEntry575 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 575, entryTest i = true := add_checks (p:=entryTest) (throughEntry572 seed) verify572

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0575_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify575 : inspectAll (fun n => entryTest (575+n)) 3 = true := Fast.entries_of (g := fun n => 575+n) (by decide +kernel)

theorem throughEntry578 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 578, entryTest i = true := add_checks (p:=entryTest) (throughEntry575 seed) verify575

theorem verify578 : inspectAll (fun n => entryTest (578+n)) 3 = true := Fast.entries_of (g := fun n => 578+n) (by decide +kernel)

theorem throughEntry581 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 581, entryTest i = true := add_checks (p:=entryTest) (throughEntry578 seed) verify578

theorem verify581 : inspectAll (fun n => entryTest (581+n)) 3 = true := Fast.entries_of (g := fun n => 581+n) (by decide +kernel)

theorem throughEntry584 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 584, entryTest i = true := add_checks (p:=entryTest) (throughEntry581 seed) verify581

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0584_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify584 : inspectAll (fun n => entryTest (584+n)) 3 = true := Fast.entries_of (g := fun n => 584+n) (by decide +kernel)

theorem throughEntry587 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 587, entryTest i = true := add_checks (p:=entryTest) (throughEntry584 seed) verify584

theorem verify587 : inspectAll (fun n => entryTest (587+n)) 3 = true := Fast.entries_of (g := fun n => 587+n) (by decide +kernel)

theorem throughEntry590 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 590, entryTest i = true := add_checks (p:=entryTest) (throughEntry587 seed) verify587

theorem verify590 : inspectAll (fun n => entryTest (590+n)) 3 = true := Fast.entries_of (g := fun n => 590+n) (by decide +kernel)

theorem throughEntry593 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 593, entryTest i = true := add_checks (p:=entryTest) (throughEntry590 seed) verify590

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0593_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify593 : inspectAll (fun n => entryTest (593+n)) 3 = true := Fast.entries_of (g := fun n => 593+n) (by decide +kernel)

theorem throughEntry596 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 596, entryTest i = true := add_checks (p:=entryTest) (throughEntry593 seed) verify593

theorem verify596 : inspectAll (fun n => entryTest (596+n)) 3 = true := Fast.entries_of (g := fun n => 596+n) (by decide +kernel)

theorem throughEntry599 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 599, entryTest i = true := add_checks (p:=entryTest) (throughEntry596 seed) verify596

theorem verify599 : inspectAll (fun n => entryTest (599+n)) 3 = true := Fast.entries_of (g := fun n => 599+n) (by decide +kernel)

theorem throughEntry602 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 602, entryTest i = true := add_checks (p:=entryTest) (throughEntry599 seed) verify599

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0602_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify602 : inspectAll (fun n => entryTest (602+n)) 3 = true := Fast.entries_of (g := fun n => 602+n) (by decide +kernel)

theorem throughEntry605 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 605, entryTest i = true := add_checks (p:=entryTest) (throughEntry602 seed) verify602

theorem verify605 : inspectAll (fun n => entryTest (605+n)) 3 = true := Fast.entries_of (g := fun n => 605+n) (by decide +kernel)

theorem throughEntry608 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 608, entryTest i = true := add_checks (p:=entryTest) (throughEntry605 seed) verify605

theorem verify608 : inspectAll (fun n => entryTest (608+n)) 3 = true := Fast.entries_of (g := fun n => 608+n) (by decide +kernel)

theorem throughEntry611 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 611, entryTest i = true := add_checks (p:=entryTest) (throughEntry608 seed) verify608

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0611_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify611 : inspectAll (fun n => entryTest (611+n)) 3 = true := Fast.entries_of (g := fun n => 611+n) (by decide +kernel)

theorem throughEntry614 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 614, entryTest i = true := add_checks (p:=entryTest) (throughEntry611 seed) verify611

theorem verify614 : inspectAll (fun n => entryTest (614+n)) 3 = true := Fast.entries_of (g := fun n => 614+n) (by decide +kernel)

theorem throughEntry617 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 617, entryTest i = true := add_checks (p:=entryTest) (throughEntry614 seed) verify614

theorem verify617 : inspectAll (fun n => entryTest (617+n)) 3 = true := Fast.entries_of (g := fun n => 617+n) (by decide +kernel)

theorem throughEntry620 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 620, entryTest i = true := add_checks (p:=entryTest) (throughEntry617 seed) verify617

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0620_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify620 : inspectAll (fun n => entryTest (620+n)) 3 = true := Fast.entries_of (g := fun n => 620+n) (by decide +kernel)

theorem throughEntry623 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 623, entryTest i = true := add_checks (p:=entryTest) (throughEntry620 seed) verify620

theorem verify623 : inspectAll (fun n => entryTest (623+n)) 3 = true := Fast.entries_of (g := fun n => 623+n) (by decide +kernel)

theorem throughEntry626 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 626, entryTest i = true := add_checks (p:=entryTest) (throughEntry623 seed) verify623

theorem verify626 : inspectAll (fun n => entryTest (626+n)) 3 = true := Fast.entries_of (g := fun n => 626+n) (by decide +kernel)

theorem throughEntry629 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 629, entryTest i = true := add_checks (p:=entryTest) (throughEntry626 seed) verify626

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0629_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify629 : inspectAll (fun n => entryTest (629+n)) 3 = true := Fast.entries_of (g := fun n => 629+n) (by decide +kernel)

theorem throughEntry632 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 632, entryTest i = true := add_checks (p:=entryTest) (throughEntry629 seed) verify629

theorem verify632 : inspectAll (fun n => entryTest (632+n)) 3 = true := Fast.entries_of (g := fun n => 632+n) (by decide +kernel)

theorem throughEntry635 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 635, entryTest i = true := add_checks (p:=entryTest) (throughEntry632 seed) verify632

theorem verify635 : inspectAll (fun n => entryTest (635+n)) 3 = true := Fast.entries_of (g := fun n => 635+n) (by decide +kernel)

theorem throughEntry638 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 638, entryTest i = true := add_checks (p:=entryTest) (throughEntry635 seed) verify635

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0638_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify638 : inspectAll (fun n => entryTest (638+n)) 3 = true := Fast.entries_of (g := fun n => 638+n) (by decide +kernel)

theorem throughEntry641 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 641, entryTest i = true := add_checks (p:=entryTest) (throughEntry638 seed) verify638

theorem verify641 : inspectAll (fun n => entryTest (641+n)) 3 = true := Fast.entries_of (g := fun n => 641+n) (by decide +kernel)

theorem throughEntry644 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 644, entryTest i = true := add_checks (p:=entryTest) (throughEntry641 seed) verify641

theorem verify644 : inspectAll (fun n => entryTest (644+n)) 3 = true := Fast.entries_of (g := fun n => 644+n) (by decide +kernel)

theorem throughEntry647 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 647, entryTest i = true := add_checks (p:=entryTest) (throughEntry644 seed) verify644

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0647_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify647 : inspectAll (fun n => entryTest (647+n)) 3 = true := Fast.entries_of (g := fun n => 647+n) (by decide +kernel)

theorem throughEntry650 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 650, entryTest i = true := add_checks (p:=entryTest) (throughEntry647 seed) verify647

theorem verify650 : inspectAll (fun n => entryTest (650+n)) 3 = true := Fast.entries_of (g := fun n => 650+n) (by decide +kernel)

theorem throughEntry653 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 653, entryTest i = true := add_checks (p:=entryTest) (throughEntry650 seed) verify650

theorem verify653 : inspectAll (fun n => entryTest (653+n)) 3 = true := Fast.entries_of (g := fun n => 653+n) (by decide +kernel)

theorem throughEntry656 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 656, entryTest i = true := add_checks (p:=entryTest) (throughEntry653 seed) verify653

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0656_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify656 : inspectAll (fun n => entryTest (656+n)) 3 = true := Fast.entries_of (g := fun n => 656+n) (by decide +kernel)

theorem throughEntry659 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 659, entryTest i = true := add_checks (p:=entryTest) (throughEntry656 seed) verify656

theorem verify659 : inspectAll (fun n => entryTest (659+n)) 3 = true := Fast.entries_of (g := fun n => 659+n) (by decide +kernel)

theorem throughEntry662 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 662, entryTest i = true := add_checks (p:=entryTest) (throughEntry659 seed) verify659

theorem verify662 : inspectAll (fun n => entryTest (662+n)) 3 = true := Fast.entries_of (g := fun n => 662+n) (by decide +kernel)

theorem throughEntry665 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 665, entryTest i = true := add_checks (p:=entryTest) (throughEntry662 seed) verify662

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0665_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify665 : inspectAll (fun n => entryTest (665+n)) 3 = true := Fast.entries_of (g := fun n => 665+n) (by decide +kernel)

theorem throughEntry668 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 668, entryTest i = true := add_checks (p:=entryTest) (throughEntry665 seed) verify665

theorem verify668 : inspectAll (fun n => entryTest (668+n)) 3 = true := Fast.entries_of (g := fun n => 668+n) (by decide +kernel)

theorem throughEntry671 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 671, entryTest i = true := add_checks (p:=entryTest) (throughEntry668 seed) verify668

theorem verify671 : inspectAll (fun n => entryTest (671+n)) 3 = true := Fast.entries_of (g := fun n => 671+n) (by decide +kernel)

theorem throughEntry674 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 674, entryTest i = true := add_checks (p:=entryTest) (throughEntry671 seed) verify671

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0674_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify674 : inspectAll (fun n => entryTest (674+n)) 3 = true := Fast.entries_of (g := fun n => 674+n) (by decide +kernel)

theorem throughEntry677 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 677, entryTest i = true := add_checks (p:=entryTest) (throughEntry674 seed) verify674

theorem verify677 : inspectAll (fun n => entryTest (677+n)) 3 = true := Fast.entries_of (g := fun n => 677+n) (by decide +kernel)

theorem throughEntry680 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 680, entryTest i = true := add_checks (p:=entryTest) (throughEntry677 seed) verify677

theorem verify680 : inspectAll (fun n => entryTest (680+n)) 3 = true := Fast.entries_of (g := fun n => 680+n) (by decide +kernel)

theorem throughEntry683 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 683, entryTest i = true := add_checks (p:=entryTest) (throughEntry680 seed) verify680

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0683_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify683 : inspectAll (fun n => entryTest (683+n)) 3 = true := Fast.entries_of (g := fun n => 683+n) (by decide +kernel)

theorem throughEntry686 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 686, entryTest i = true := add_checks (p:=entryTest) (throughEntry683 seed) verify683

theorem verify686 : inspectAll (fun n => entryTest (686+n)) 3 = true := Fast.entries_of (g := fun n => 686+n) (by decide +kernel)

theorem throughEntry689 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 689, entryTest i = true := add_checks (p:=entryTest) (throughEntry686 seed) verify686

theorem verify689 : inspectAll (fun n => entryTest (689+n)) 3 = true := Fast.entries_of (g := fun n => 689+n) (by decide +kernel)

theorem throughEntry692 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 692, entryTest i = true := add_checks (p:=entryTest) (throughEntry689 seed) verify689

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0692_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify692 : inspectAll (fun n => entryTest (692+n)) 3 = true := Fast.entries_of (g := fun n => 692+n) (by decide +kernel)

theorem throughEntry695 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 695, entryTest i = true := add_checks (p:=entryTest) (throughEntry692 seed) verify692

theorem verify695 : inspectAll (fun n => entryTest (695+n)) 3 = true := Fast.entries_of (g := fun n => 695+n) (by decide +kernel)

theorem throughEntry698 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 698, entryTest i = true := add_checks (p:=entryTest) (throughEntry695 seed) verify695

theorem verify698 : inspectAll (fun n => entryTest (698+n)) 3 = true := Fast.entries_of (g := fun n => 698+n) (by decide +kernel)

theorem throughEntry701 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 701, entryTest i = true := add_checks (p:=entryTest) (throughEntry698 seed) verify698

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0701_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify701 : inspectAll (fun n => entryTest (701+n)) 3 = true := Fast.entries_of (g := fun n => 701+n) (by decide +kernel)

theorem throughEntry704 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 704, entryTest i = true := add_checks (p:=entryTest) (throughEntry701 seed) verify701

theorem verify704 : inspectAll (fun n => entryTest (704+n)) 3 = true := Fast.entries_of (g := fun n => 704+n) (by decide +kernel)

theorem throughEntry707 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 707, entryTest i = true := add_checks (p:=entryTest) (throughEntry704 seed) verify704

theorem verify707 : inspectAll (fun n => entryTest (707+n)) 3 = true := Fast.entries_of (g := fun n => 707+n) (by decide +kernel)

theorem throughEntry710 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 710, entryTest i = true := add_checks (p:=entryTest) (throughEntry707 seed) verify707

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0710_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify710 : inspectAll (fun n => entryTest (710+n)) 3 = true := Fast.entries_of (g := fun n => 710+n) (by decide +kernel)

theorem throughEntry713 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 713, entryTest i = true := add_checks (p:=entryTest) (throughEntry710 seed) verify710

theorem verify713 : inspectAll (fun n => entryTest (713+n)) 3 = true := Fast.entries_of (g := fun n => 713+n) (by decide +kernel)

theorem throughEntry716 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 716, entryTest i = true := add_checks (p:=entryTest) (throughEntry713 seed) verify713

theorem verify716 : inspectAll (fun n => entryTest (716+n)) 3 = true := Fast.entries_of (g := fun n => 716+n) (by decide +kernel)

theorem throughEntry719 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 719, entryTest i = true := add_checks (p:=entryTest) (throughEntry716 seed) verify716

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0719_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify719 : inspectAll (fun n => entryTest (719+n)) 3 = true := Fast.entries_of (g := fun n => 719+n) (by decide +kernel)

theorem throughEntry722 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 722, entryTest i = true := add_checks (p:=entryTest) (throughEntry719 seed) verify719

theorem verify722 : inspectAll (fun n => entryTest (722+n)) 3 = true := Fast.entries_of (g := fun n => 722+n) (by decide +kernel)

theorem throughEntry725 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 725, entryTest i = true := add_checks (p:=entryTest) (throughEntry722 seed) verify722

theorem verify725 : inspectAll (fun n => entryTest (725+n)) 3 = true := Fast.entries_of (g := fun n => 725+n) (by decide +kernel)

theorem throughEntry728 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 728, entryTest i = true := add_checks (p:=entryTest) (throughEntry725 seed) verify725

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0728_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify728 : inspectAll (fun n => entryTest (728+n)) 3 = true := Fast.entries_of (g := fun n => 728+n) (by decide +kernel)

theorem throughEntry731 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 731, entryTest i = true := add_checks (p:=entryTest) (throughEntry728 seed) verify728

theorem verify731 : inspectAll (fun n => entryTest (731+n)) 3 = true := Fast.entries_of (g := fun n => 731+n) (by decide +kernel)

theorem throughEntry734 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 734, entryTest i = true := add_checks (p:=entryTest) (throughEntry731 seed) verify731

theorem verify734 : inspectAll (fun n => entryTest (734+n)) 3 = true := Fast.entries_of (g := fun n => 734+n) (by decide +kernel)

theorem throughEntry737 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 737, entryTest i = true := add_checks (p:=entryTest) (throughEntry734 seed) verify734

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0737_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify737 : inspectAll (fun n => entryTest (737+n)) 3 = true := Fast.entries_of (g := fun n => 737+n) (by decide +kernel)

theorem throughEntry740 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 740, entryTest i = true := add_checks (p:=entryTest) (throughEntry737 seed) verify737

theorem verify740 : inspectAll (fun n => entryTest (740+n)) 3 = true := Fast.entries_of (g := fun n => 740+n) (by decide +kernel)

theorem throughEntry743 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 743, entryTest i = true := add_checks (p:=entryTest) (throughEntry740 seed) verify740

theorem verify743 : inspectAll (fun n => entryTest (743+n)) 3 = true := Fast.entries_of (g := fun n => 743+n) (by decide +kernel)

theorem throughEntry746 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 746, entryTest i = true := add_checks (p:=entryTest) (throughEntry743 seed) verify743

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0746_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify746 : inspectAll (fun n => entryTest (746+n)) 3 = true := Fast.entries_of (g := fun n => 746+n) (by decide +kernel)

theorem throughEntry749 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 749, entryTest i = true := add_checks (p:=entryTest) (throughEntry746 seed) verify746

theorem verify749 : inspectAll (fun n => entryTest (749+n)) 3 = true := Fast.entries_of (g := fun n => 749+n) (by decide +kernel)

theorem throughEntry752 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 752, entryTest i = true := add_checks (p:=entryTest) (throughEntry749 seed) verify749

theorem verify752 : inspectAll (fun n => entryTest (752+n)) 3 = true := Fast.entries_of (g := fun n => 752+n) (by decide +kernel)

theorem throughEntry755 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 755, entryTest i = true := add_checks (p:=entryTest) (throughEntry752 seed) verify752

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0755_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify755 : inspectAll (fun n => entryTest (755+n)) 3 = true := Fast.entries_of (g := fun n => 755+n) (by decide +kernel)

theorem throughEntry758 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 758, entryTest i = true := add_checks (p:=entryTest) (throughEntry755 seed) verify755

theorem verify758 : inspectAll (fun n => entryTest (758+n)) 3 = true := Fast.entries_of (g := fun n => 758+n) (by decide +kernel)

theorem throughEntry761 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 761, entryTest i = true := add_checks (p:=entryTest) (throughEntry758 seed) verify758

theorem verify761 : inspectAll (fun n => entryTest (761+n)) 3 = true := Fast.entries_of (g := fun n => 761+n) (by decide +kernel)

theorem throughEntry764 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 764, entryTest i = true := add_checks (p:=entryTest) (throughEntry761 seed) verify761

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0764_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify764 : inspectAll (fun n => entryTest (764+n)) 3 = true := Fast.entries_of (g := fun n => 764+n) (by decide +kernel)

theorem throughEntry767 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 767, entryTest i = true := add_checks (p:=entryTest) (throughEntry764 seed) verify764

theorem verify767 : inspectAll (fun n => entryTest (767+n)) 3 = true := Fast.entries_of (g := fun n => 767+n) (by decide +kernel)

theorem throughEntry770 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 770, entryTest i = true := add_checks (p:=entryTest) (throughEntry767 seed) verify767

theorem verify770 : inspectAll (fun n => entryTest (770+n)) 3 = true := Fast.entries_of (g := fun n => 770+n) (by decide +kernel)

theorem throughEntry773 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 773, entryTest i = true := add_checks (p:=entryTest) (throughEntry770 seed) verify770

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0773_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify773 : inspectAll (fun n => entryTest (773+n)) 3 = true := Fast.entries_of (g := fun n => 773+n) (by decide +kernel)

theorem throughEntry776 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 776, entryTest i = true := add_checks (p:=entryTest) (throughEntry773 seed) verify773

theorem verify776 : inspectAll (fun n => entryTest (776+n)) 3 = true := Fast.entries_of (g := fun n => 776+n) (by decide +kernel)

theorem throughEntry779 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 779, entryTest i = true := add_checks (p:=entryTest) (throughEntry776 seed) verify776

theorem verify779 : inspectAll (fun n => entryTest (779+n)) 3 = true := Fast.entries_of (g := fun n => 779+n) (by decide +kernel)

theorem throughEntry782 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 782, entryTest i = true := add_checks (p:=entryTest) (throughEntry779 seed) verify779

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0782_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify782 : inspectAll (fun n => entryTest (782+n)) 3 = true := Fast.entries_of (g := fun n => 782+n) (by decide +kernel)

theorem throughEntry785 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 785, entryTest i = true := add_checks (p:=entryTest) (throughEntry782 seed) verify782

theorem verify785 : inspectAll (fun n => entryTest (785+n)) 3 = true := Fast.entries_of (g := fun n => 785+n) (by decide +kernel)

theorem throughEntry788 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 788, entryTest i = true := add_checks (p:=entryTest) (throughEntry785 seed) verify785

theorem verify788 : inspectAll (fun n => entryTest (788+n)) 3 = true := Fast.entries_of (g := fun n => 788+n) (by decide +kernel)

theorem throughEntry791 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 791, entryTest i = true := add_checks (p:=entryTest) (throughEntry788 seed) verify788

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0791_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify791 : inspectAll (fun n => entryTest (791+n)) 3 = true := Fast.entries_of (g := fun n => 791+n) (by decide +kernel)

theorem throughEntry794 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 794, entryTest i = true := add_checks (p:=entryTest) (throughEntry791 seed) verify791

theorem verify794 : inspectAll (fun n => entryTest (794+n)) 3 = true := Fast.entries_of (g := fun n => 794+n) (by decide +kernel)

theorem throughEntry797 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 797, entryTest i = true := add_checks (p:=entryTest) (throughEntry794 seed) verify794

theorem verify797 : inspectAll (fun n => entryTest (797+n)) 3 = true := Fast.entries_of (g := fun n => 797+n) (by decide +kernel)

theorem throughEntry800 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 800, entryTest i = true := add_checks (p:=entryTest) (throughEntry797 seed) verify797

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0800_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify800 : inspectAll (fun n => entryTest (800+n)) 3 = true := Fast.entries_of (g := fun n => 800+n) (by decide +kernel)

theorem throughEntry803 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 803, entryTest i = true := add_checks (p:=entryTest) (throughEntry800 seed) verify800

theorem verify803 : inspectAll (fun n => entryTest (803+n)) 3 = true := Fast.entries_of (g := fun n => 803+n) (by decide +kernel)

theorem throughEntry806 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 806, entryTest i = true := add_checks (p:=entryTest) (throughEntry803 seed) verify803

theorem verify806 : inspectAll (fun n => entryTest (806+n)) 3 = true := Fast.entries_of (g := fun n => 806+n) (by decide +kernel)

theorem throughEntry809 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 809, entryTest i = true := add_checks (p:=entryTest) (throughEntry806 seed) verify806

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0809_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify809 : inspectAll (fun n => entryTest (809+n)) 3 = true := Fast.entries_of (g := fun n => 809+n) (by decide +kernel)

theorem throughEntry812 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 812, entryTest i = true := add_checks (p:=entryTest) (throughEntry809 seed) verify809

theorem verify812 : inspectAll (fun n => entryTest (812+n)) 3 = true := Fast.entries_of (g := fun n => 812+n) (by decide +kernel)

theorem throughEntry815 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 815, entryTest i = true := add_checks (p:=entryTest) (throughEntry812 seed) verify812

theorem verify815 : inspectAll (fun n => entryTest (815+n)) 3 = true := Fast.entries_of (g := fun n => 815+n) (by decide +kernel)

theorem throughEntry818 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 818, entryTest i = true := add_checks (p:=entryTest) (throughEntry815 seed) verify815

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0818_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify818 : inspectAll (fun n => entryTest (818+n)) 3 = true := Fast.entries_of (g := fun n => 818+n) (by decide +kernel)

theorem throughEntry821 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 821, entryTest i = true := add_checks (p:=entryTest) (throughEntry818 seed) verify818

theorem verify821 : inspectAll (fun n => entryTest (821+n)) 3 = true := Fast.entries_of (g := fun n => 821+n) (by decide +kernel)

theorem throughEntry824 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 824, entryTest i = true := add_checks (p:=entryTest) (throughEntry821 seed) verify821

theorem verify824 : inspectAll (fun n => entryTest (824+n)) 3 = true := Fast.entries_of (g := fun n => 824+n) (by decide +kernel)

theorem throughEntry827 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 827, entryTest i = true := add_checks (p:=entryTest) (throughEntry824 seed) verify824

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0827_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify827 : inspectAll (fun n => entryTest (827+n)) 3 = true := Fast.entries_of (g := fun n => 827+n) (by decide +kernel)

theorem throughEntry830 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 830, entryTest i = true := add_checks (p:=entryTest) (throughEntry827 seed) verify827

theorem verify830 : inspectAll (fun n => entryTest (830+n)) 3 = true := Fast.entries_of (g := fun n => 830+n) (by decide +kernel)

theorem throughEntry833 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 833, entryTest i = true := add_checks (p:=entryTest) (throughEntry830 seed) verify830

theorem verify833 : inspectAll (fun n => entryTest (833+n)) 3 = true := Fast.entries_of (g := fun n => 833+n) (by decide +kernel)

theorem throughEntry836 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 836, entryTest i = true := add_checks (p:=entryTest) (throughEntry833 seed) verify833

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0836_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify836 : inspectAll (fun n => entryTest (836+n)) 3 = true := Fast.entries_of (g := fun n => 836+n) (by decide +kernel)

theorem throughEntry839 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 839, entryTest i = true := add_checks (p:=entryTest) (throughEntry836 seed) verify836

theorem verify839 : inspectAll (fun n => entryTest (839+n)) 3 = true := Fast.entries_of (g := fun n => 839+n) (by decide +kernel)

theorem throughEntry842 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 842, entryTest i = true := add_checks (p:=entryTest) (throughEntry839 seed) verify839

theorem verify842 : inspectAll (fun n => entryTest (842+n)) 3 = true := Fast.entries_of (g := fun n => 842+n) (by decide +kernel)

theorem throughEntry845 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 845, entryTest i = true := add_checks (p:=entryTest) (throughEntry842 seed) verify842

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0845_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify845 : inspectAll (fun n => entryTest (845+n)) 3 = true := Fast.entries_of (g := fun n => 845+n) (by decide +kernel)

theorem throughEntry848 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 848, entryTest i = true := add_checks (p:=entryTest) (throughEntry845 seed) verify845

theorem verify848 : inspectAll (fun n => entryTest (848+n)) 3 = true := Fast.entries_of (g := fun n => 848+n) (by decide +kernel)

theorem throughEntry851 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 851, entryTest i = true := add_checks (p:=entryTest) (throughEntry848 seed) verify848

theorem verify851 : inspectAll (fun n => entryTest (851+n)) 3 = true := Fast.entries_of (g := fun n => 851+n) (by decide +kernel)

theorem throughEntry854 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 854, entryTest i = true := add_checks (p:=entryTest) (throughEntry851 seed) verify851

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0854_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify854 : inspectAll (fun n => entryTest (854+n)) 3 = true := Fast.entries_of (g := fun n => 854+n) (by decide +kernel)

theorem throughEntry857 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 857, entryTest i = true := add_checks (p:=entryTest) (throughEntry854 seed) verify854

theorem verify857 : inspectAll (fun n => entryTest (857+n)) 3 = true := Fast.entries_of (g := fun n => 857+n) (by decide +kernel)

theorem throughEntry860 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 860, entryTest i = true := add_checks (p:=entryTest) (throughEntry857 seed) verify857

theorem verify860 : inspectAll (fun n => entryTest (860+n)) 3 = true := Fast.entries_of (g := fun n => 860+n) (by decide +kernel)

theorem throughEntry863 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 863, entryTest i = true := add_checks (p:=entryTest) (throughEntry860 seed) verify860

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0863_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify863 : inspectAll (fun n => entryTest (863+n)) 3 = true := Fast.entries_of (g := fun n => 863+n) (by decide +kernel)

theorem throughEntry866 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 866, entryTest i = true := add_checks (p:=entryTest) (throughEntry863 seed) verify863

theorem verify866 : inspectAll (fun n => entryTest (866+n)) 3 = true := Fast.entries_of (g := fun n => 866+n) (by decide +kernel)

theorem throughEntry869 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 869, entryTest i = true := add_checks (p:=entryTest) (throughEntry866 seed) verify866

theorem verify869 : inspectAll (fun n => entryTest (869+n)) 3 = true := Fast.entries_of (g := fun n => 869+n) (by decide +kernel)

theorem throughEntry872 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 872, entryTest i = true := add_checks (p:=entryTest) (throughEntry869 seed) verify869

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0872_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify872 : inspectAll (fun n => entryTest (872+n)) 3 = true := Fast.entries_of (g := fun n => 872+n) (by decide +kernel)

theorem throughEntry875 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 875, entryTest i = true := add_checks (p:=entryTest) (throughEntry872 seed) verify872

theorem verify875 : inspectAll (fun n => entryTest (875+n)) 3 = true := Fast.entries_of (g := fun n => 875+n) (by decide +kernel)

theorem throughEntry878 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 878, entryTest i = true := add_checks (p:=entryTest) (throughEntry875 seed) verify875

theorem verify878 : inspectAll (fun n => entryTest (878+n)) 3 = true := Fast.entries_of (g := fun n => 878+n) (by decide +kernel)

theorem throughEntry881 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 881, entryTest i = true := add_checks (p:=entryTest) (throughEntry878 seed) verify878

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0881_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify881 : inspectAll (fun n => entryTest (881+n)) 3 = true := Fast.entries_of (g := fun n => 881+n) (by decide +kernel)

theorem throughEntry884 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 884, entryTest i = true := add_checks (p:=entryTest) (throughEntry881 seed) verify881

theorem verify884 : inspectAll (fun n => entryTest (884+n)) 3 = true := Fast.entries_of (g := fun n => 884+n) (by decide +kernel)

theorem throughEntry887 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 887, entryTest i = true := add_checks (p:=entryTest) (throughEntry884 seed) verify884

theorem verify887 : inspectAll (fun n => entryTest (887+n)) 3 = true := Fast.entries_of (g := fun n => 887+n) (by decide +kernel)

theorem throughEntry890 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 890, entryTest i = true := add_checks (p:=entryTest) (throughEntry887 seed) verify887

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0890_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify890 : inspectAll (fun n => entryTest (890+n)) 3 = true := Fast.entries_of (g := fun n => 890+n) (by decide +kernel)

theorem throughEntry893 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 893, entryTest i = true := add_checks (p:=entryTest) (throughEntry890 seed) verify890

theorem verify893 : inspectAll (fun n => entryTest (893+n)) 3 = true := Fast.entries_of (g := fun n => 893+n) (by decide +kernel)

theorem throughEntry896 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 896, entryTest i = true := add_checks (p:=entryTest) (throughEntry893 seed) verify893

theorem verify896 : inspectAll (fun n => entryTest (896+n)) 3 = true := Fast.entries_of (g := fun n => 896+n) (by decide +kernel)

theorem throughEntry899 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 899, entryTest i = true := add_checks (p:=entryTest) (throughEntry896 seed) verify896

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0899_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify899 : inspectAll (fun n => entryTest (899+n)) 3 = true := Fast.entries_of (g := fun n => 899+n) (by decide +kernel)

theorem throughEntry902 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 902, entryTest i = true := add_checks (p:=entryTest) (throughEntry899 seed) verify899

theorem verify902 : inspectAll (fun n => entryTest (902+n)) 3 = true := Fast.entries_of (g := fun n => 902+n) (by decide +kernel)

theorem throughEntry905 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 905, entryTest i = true := add_checks (p:=entryTest) (throughEntry902 seed) verify902

theorem verify905 : inspectAll (fun n => entryTest (905+n)) 3 = true := Fast.entries_of (g := fun n => 905+n) (by decide +kernel)

theorem throughEntry908 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 908, entryTest i = true := add_checks (p:=entryTest) (throughEntry905 seed) verify905

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0908_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify908 : inspectAll (fun n => entryTest (908+n)) 3 = true := Fast.entries_of (g := fun n => 908+n) (by decide +kernel)

theorem throughEntry911 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 911, entryTest i = true := add_checks (p:=entryTest) (throughEntry908 seed) verify908

theorem verify911 : inspectAll (fun n => entryTest (911+n)) 3 = true := Fast.entries_of (g := fun n => 911+n) (by decide +kernel)

theorem throughEntry914 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 914, entryTest i = true := add_checks (p:=entryTest) (throughEntry911 seed) verify911

theorem verify914 : inspectAll (fun n => entryTest (914+n)) 3 = true := Fast.entries_of (g := fun n => 914+n) (by decide +kernel)

theorem throughEntry917 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 917, entryTest i = true := add_checks (p:=entryTest) (throughEntry914 seed) verify914

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0917_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify917 : inspectAll (fun n => entryTest (917+n)) 3 = true := Fast.entries_of (g := fun n => 917+n) (by decide +kernel)

theorem throughEntry920 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 920, entryTest i = true := add_checks (p:=entryTest) (throughEntry917 seed) verify917

theorem verify920 : inspectAll (fun n => entryTest (920+n)) 3 = true := Fast.entries_of (g := fun n => 920+n) (by decide +kernel)

theorem throughEntry923 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 923, entryTest i = true := add_checks (p:=entryTest) (throughEntry920 seed) verify920

theorem verify923 : inspectAll (fun n => entryTest (923+n)) 3 = true := Fast.entries_of (g := fun n => 923+n) (by decide +kernel)

theorem throughEntry926 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 926, entryTest i = true := add_checks (p:=entryTest) (throughEntry923 seed) verify923

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0926_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify926 : inspectAll (fun n => entryTest (926+n)) 3 = true := Fast.entries_of (g := fun n => 926+n) (by decide +kernel)

theorem throughEntry929 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 929, entryTest i = true := add_checks (p:=entryTest) (throughEntry926 seed) verify926

theorem verify929 : inspectAll (fun n => entryTest (929+n)) 3 = true := Fast.entries_of (g := fun n => 929+n) (by decide +kernel)

theorem throughEntry932 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 932, entryTest i = true := add_checks (p:=entryTest) (throughEntry929 seed) verify929

theorem verify932 : inspectAll (fun n => entryTest (932+n)) 3 = true := Fast.entries_of (g := fun n => 932+n) (by decide +kernel)

theorem throughEntry935 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 935, entryTest i = true := add_checks (p:=entryTest) (throughEntry932 seed) verify932

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0935_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify935 : inspectAll (fun n => entryTest (935+n)) 3 = true := Fast.entries_of (g := fun n => 935+n) (by decide +kernel)

theorem throughEntry938 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 938, entryTest i = true := add_checks (p:=entryTest) (throughEntry935 seed) verify935

theorem verify938 : inspectAll (fun n => entryTest (938+n)) 3 = true := Fast.entries_of (g := fun n => 938+n) (by decide +kernel)

theorem throughEntry941 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 941, entryTest i = true := add_checks (p:=entryTest) (throughEntry938 seed) verify938

theorem verify941 : inspectAll (fun n => entryTest (941+n)) 3 = true := Fast.entries_of (g := fun n => 941+n) (by decide +kernel)

theorem throughEntry944 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 944, entryTest i = true := add_checks (p:=entryTest) (throughEntry941 seed) verify941

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0944_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify944 : inspectAll (fun n => entryTest (944+n)) 3 = true := Fast.entries_of (g := fun n => 944+n) (by decide +kernel)

theorem throughEntry947 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 947, entryTest i = true := add_checks (p:=entryTest) (throughEntry944 seed) verify944

theorem verify947 : inspectAll (fun n => entryTest (947+n)) 3 = true := Fast.entries_of (g := fun n => 947+n) (by decide +kernel)

theorem throughEntry950 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 950, entryTest i = true := add_checks (p:=entryTest) (throughEntry947 seed) verify947

theorem verify950 : inspectAll (fun n => entryTest (950+n)) 3 = true := Fast.entries_of (g := fun n => 950+n) (by decide +kernel)

theorem throughEntry953 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 953, entryTest i = true := add_checks (p:=entryTest) (throughEntry950 seed) verify950

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0953_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify953 : inspectAll (fun n => entryTest (953+n)) 3 = true := Fast.entries_of (g := fun n => 953+n) (by decide +kernel)

theorem throughEntry956 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 956, entryTest i = true := add_checks (p:=entryTest) (throughEntry953 seed) verify953

theorem verify956 : inspectAll (fun n => entryTest (956+n)) 3 = true := Fast.entries_of (g := fun n => 956+n) (by decide +kernel)

theorem throughEntry959 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 959, entryTest i = true := add_checks (p:=entryTest) (throughEntry956 seed) verify956

theorem verify959 : inspectAll (fun n => entryTest (959+n)) 3 = true := Fast.entries_of (g := fun n => 959+n) (by decide +kernel)

theorem throughEntry962 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 962, entryTest i = true := add_checks (p:=entryTest) (throughEntry959 seed) verify959

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0962_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify962 : inspectAll (fun n => entryTest (962+n)) 3 = true := Fast.entries_of (g := fun n => 962+n) (by decide +kernel)

theorem throughEntry965 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 965, entryTest i = true := add_checks (p:=entryTest) (throughEntry962 seed) verify962

theorem verify965 : inspectAll (fun n => entryTest (965+n)) 3 = true := Fast.entries_of (g := fun n => 965+n) (by decide +kernel)

theorem throughEntry968 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 968, entryTest i = true := add_checks (p:=entryTest) (throughEntry965 seed) verify965

theorem verify968 : inspectAll (fun n => entryTest (968+n)) 3 = true := Fast.entries_of (g := fun n => 968+n) (by decide +kernel)

theorem throughEntry971 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 971, entryTest i = true := add_checks (p:=entryTest) (throughEntry968 seed) verify968

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0971_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify971 : inspectAll (fun n => entryTest (971+n)) 3 = true := Fast.entries_of (g := fun n => 971+n) (by decide +kernel)

theorem throughEntry974 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 974, entryTest i = true := add_checks (p:=entryTest) (throughEntry971 seed) verify971

theorem verify974 : inspectAll (fun n => entryTest (974+n)) 3 = true := Fast.entries_of (g := fun n => 974+n) (by decide +kernel)

theorem throughEntry977 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 977, entryTest i = true := add_checks (p:=entryTest) (throughEntry974 seed) verify974

theorem verify977 : inspectAll (fun n => entryTest (977+n)) 3 = true := Fast.entries_of (g := fun n => 977+n) (by decide +kernel)

theorem throughEntry980 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 980, entryTest i = true := add_checks (p:=entryTest) (throughEntry977 seed) verify977

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0980_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify980 : inspectAll (fun n => entryTest (980+n)) 3 = true := Fast.entries_of (g := fun n => 980+n) (by decide +kernel)

theorem throughEntry983 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 983, entryTest i = true := add_checks (p:=entryTest) (throughEntry980 seed) verify980

theorem verify983 : inspectAll (fun n => entryTest (983+n)) 3 = true := Fast.entries_of (g := fun n => 983+n) (by decide +kernel)

theorem throughEntry986 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 986, entryTest i = true := add_checks (p:=entryTest) (throughEntry983 seed) verify983

theorem verify986 : inspectAll (fun n => entryTest (986+n)) 3 = true := Fast.entries_of (g := fun n => 986+n) (by decide +kernel)

theorem throughEntry989 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 989, entryTest i = true := add_checks (p:=entryTest) (throughEntry986 seed) verify986

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0989_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify989 : inspectAll (fun n => entryTest (989+n)) 3 = true := Fast.entries_of (g := fun n => 989+n) (by decide +kernel)

theorem throughEntry992 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 992, entryTest i = true := add_checks (p:=entryTest) (throughEntry989 seed) verify989

theorem verify992 : inspectAll (fun n => entryTest (992+n)) 3 = true := Fast.entries_of (g := fun n => 992+n) (by decide +kernel)

theorem throughEntry995 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 995, entryTest i = true := add_checks (p:=entryTest) (throughEntry992 seed) verify992

theorem verify995 : inspectAll (fun n => entryTest (995+n)) 3 = true := Fast.entries_of (g := fun n => 995+n) (by decide +kernel)

theorem throughEntry998 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 998, entryTest i = true := add_checks (p:=entryTest) (throughEntry995 seed) verify995

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0998_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify998 : inspectAll (fun n => entryTest (998+n)) 3 = true := Fast.entries_of (g := fun n => 998+n) (by decide +kernel)

theorem throughEntry1001 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1001, entryTest i = true := add_checks (p:=entryTest) (throughEntry998 seed) verify998

theorem verify1001 : inspectAll (fun n => entryTest (1001+n)) 3 = true := Fast.entries_of (g := fun n => 1001+n) (by decide +kernel)

theorem throughEntry1004 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1004, entryTest i = true := add_checks (p:=entryTest) (throughEntry1001 seed) verify1001

theorem verify1004 : inspectAll (fun n => entryTest (1004+n)) 3 = true := Fast.entries_of (g := fun n => 1004+n) (by decide +kernel)

theorem throughEntry1007 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1007, entryTest i = true := add_checks (p:=entryTest) (throughEntry1004 seed) verify1004

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1007_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1007 : inspectAll (fun n => entryTest (1007+n)) 3 = true := Fast.entries_of (g := fun n => 1007+n) (by decide +kernel)

theorem throughEntry1010 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1010, entryTest i = true := add_checks (p:=entryTest) (throughEntry1007 seed) verify1007

theorem verify1010 : inspectAll (fun n => entryTest (1010+n)) 3 = true := Fast.entries_of (g := fun n => 1010+n) (by decide +kernel)

theorem throughEntry1013 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1013, entryTest i = true := add_checks (p:=entryTest) (throughEntry1010 seed) verify1010

theorem verify1013 : inspectAll (fun n => entryTest (1013+n)) 3 = true := Fast.entries_of (g := fun n => 1013+n) (by decide +kernel)

theorem throughEntry1016 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1016, entryTest i = true := add_checks (p:=entryTest) (throughEntry1013 seed) verify1013

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1016_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1016 : inspectAll (fun n => entryTest (1016+n)) 3 = true := Fast.entries_of (g := fun n => 1016+n) (by decide +kernel)

theorem throughEntry1019 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1019, entryTest i = true := add_checks (p:=entryTest) (throughEntry1016 seed) verify1016

theorem verify1019 : inspectAll (fun n => entryTest (1019+n)) 3 = true := Fast.entries_of (g := fun n => 1019+n) (by decide +kernel)

theorem throughEntry1022 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1022, entryTest i = true := add_checks (p:=entryTest) (throughEntry1019 seed) verify1019

theorem verify1022 : inspectAll (fun n => entryTest (1022+n)) 3 = true := Fast.entries_of (g := fun n => 1022+n) (by decide +kernel)

theorem throughEntry1025 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1025, entryTest i = true := add_checks (p:=entryTest) (throughEntry1022 seed) verify1022

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1025_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1025 : inspectAll (fun n => entryTest (1025+n)) 3 = true := Fast.entries_of (g := fun n => 1025+n) (by decide +kernel)

theorem throughEntry1028 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1028, entryTest i = true := add_checks (p:=entryTest) (throughEntry1025 seed) verify1025

theorem verify1028 : inspectAll (fun n => entryTest (1028+n)) 3 = true := Fast.entries_of (g := fun n => 1028+n) (by decide +kernel)

theorem throughEntry1031 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1031, entryTest i = true := add_checks (p:=entryTest) (throughEntry1028 seed) verify1028

theorem verify1031 : inspectAll (fun n => entryTest (1031+n)) 3 = true := Fast.entries_of (g := fun n => 1031+n) (by decide +kernel)

theorem throughEntry1034 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1034, entryTest i = true := add_checks (p:=entryTest) (throughEntry1031 seed) verify1031

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1034_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1034 : inspectAll (fun n => entryTest (1034+n)) 3 = true := Fast.entries_of (g := fun n => 1034+n) (by decide +kernel)

theorem throughEntry1037 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1037, entryTest i = true := add_checks (p:=entryTest) (throughEntry1034 seed) verify1034

theorem verify1037 : inspectAll (fun n => entryTest (1037+n)) 3 = true := Fast.entries_of (g := fun n => 1037+n) (by decide +kernel)

theorem throughEntry1040 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1040, entryTest i = true := add_checks (p:=entryTest) (throughEntry1037 seed) verify1037

theorem verify1040 : inspectAll (fun n => entryTest (1040+n)) 3 = true := Fast.entries_of (g := fun n => 1040+n) (by decide +kernel)

theorem throughEntry1043 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1043, entryTest i = true := add_checks (p:=entryTest) (throughEntry1040 seed) verify1040

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1043_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1043 : inspectAll (fun n => entryTest (1043+n)) 3 = true := Fast.entries_of (g := fun n => 1043+n) (by decide +kernel)

theorem throughEntry1046 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1046, entryTest i = true := add_checks (p:=entryTest) (throughEntry1043 seed) verify1043

theorem verify1046 : inspectAll (fun n => entryTest (1046+n)) 3 = true := Fast.entries_of (g := fun n => 1046+n) (by decide +kernel)

theorem throughEntry1049 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1049, entryTest i = true := add_checks (p:=entryTest) (throughEntry1046 seed) verify1046

theorem verify1049 : inspectAll (fun n => entryTest (1049+n)) 3 = true := Fast.entries_of (g := fun n => 1049+n) (by decide +kernel)

theorem throughEntry1052 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1052, entryTest i = true := add_checks (p:=entryTest) (throughEntry1049 seed) verify1049

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareLocks3460 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3460 : inspectAll (fun n => ticketOK (lockAt (3460+n))) 240 = true := by decide +kernel

theorem lockProof3700 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 3700, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3460 seed) verify3460

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareLocks3700 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3700 : inspectAll (fun n => ticketOK (lockAt (3700+n))) 240 = true := by decide +kernel

theorem lockProof3940 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 3940, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3700 seed) verify3700

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareLocks3940 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3940 : inspectAll (fun n => ticketOK (lockAt (3940+n))) 240 = true := by decide +kernel

theorem lockProof4180 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 4180, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3940 seed) verify3940

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareLocks4180 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify4180 : inspectAll (fun n => ticketOK (lockAt (4180+n))) 61 = true := by decide +kernel

theorem lockProof4241 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 4241, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof4180 seed) verify4180

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1052_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1052 : inspectAll (fun n => entryTest (1052+n)) 3 = true := Fast.entries_of (g := fun n => 1052+n) (by decide +kernel)

theorem throughEntry1055 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1055, entryTest i = true := add_checks (p:=entryTest) (throughEntry1052 seed) verify1052

theorem verify1055 : inspectAll (fun n => entryTest (1055+n)) 3 = true := Fast.entries_of (g := fun n => 1055+n) (by decide +kernel)

theorem throughEntry1058 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1058, entryTest i = true := add_checks (p:=entryTest) (throughEntry1055 seed) verify1055

theorem verify1058 : inspectAll (fun n => entryTest (1058+n)) 3 = true := Fast.entries_of (g := fun n => 1058+n) (by decide +kernel)

theorem throughEntry1061 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1061, entryTest i = true := add_checks (p:=entryTest) (throughEntry1058 seed) verify1058

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1061_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1061 : inspectAll (fun n => entryTest (1061+n)) 3 = true := Fast.entries_of (g := fun n => 1061+n) (by decide +kernel)

theorem throughEntry1064 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1064, entryTest i = true := add_checks (p:=entryTest) (throughEntry1061 seed) verify1061

theorem verify1064 : inspectAll (fun n => entryTest (1064+n)) 3 = true := Fast.entries_of (g := fun n => 1064+n) (by decide +kernel)

theorem throughEntry1067 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1067, entryTest i = true := add_checks (p:=entryTest) (throughEntry1064 seed) verify1064

theorem verify1067 : inspectAll (fun n => entryTest (1067+n)) 3 = true := Fast.entries_of (g := fun n => 1067+n) (by decide +kernel)

theorem throughEntry1070 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1070, entryTest i = true := add_checks (p:=entryTest) (throughEntry1067 seed) verify1067

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1070_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1070 : inspectAll (fun n => entryTest (1070+n)) 3 = true := Fast.entries_of (g := fun n => 1070+n) (by decide +kernel)

theorem throughEntry1073 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1073, entryTest i = true := add_checks (p:=entryTest) (throughEntry1070 seed) verify1070

theorem verify1073 : inspectAll (fun n => entryTest (1073+n)) 3 = true := Fast.entries_of (g := fun n => 1073+n) (by decide +kernel)

theorem throughEntry1076 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1076, entryTest i = true := add_checks (p:=entryTest) (throughEntry1073 seed) verify1073

theorem verify1076 : inspectAll (fun n => entryTest (1076+n)) 3 = true := Fast.entries_of (g := fun n => 1076+n) (by decide +kernel)

theorem throughEntry1079 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1079, entryTest i = true := add_checks (p:=entryTest) (throughEntry1076 seed) verify1076

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1079_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1079 : inspectAll (fun n => entryTest (1079+n)) 3 = true := Fast.entries_of (g := fun n => 1079+n) (by decide +kernel)

theorem throughEntry1082 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1082, entryTest i = true := add_checks (p:=entryTest) (throughEntry1079 seed) verify1079

theorem verify1082 : inspectAll (fun n => entryTest (1082+n)) 3 = true := Fast.entries_of (g := fun n => 1082+n) (by decide +kernel)

theorem throughEntry1085 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1085, entryTest i = true := add_checks (p:=entryTest) (throughEntry1082 seed) verify1082

theorem verify1085 : inspectAll (fun n => entryTest (1085+n)) 1 = true := Fast.entries_of (g := fun n => 1085+n) (by decide +kernel)

theorem throughEntry1086 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1086, entryTest i = true := add_checks (p:=entryTest) (throughEntry1085 seed) verify1085

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoAdoptEntries -/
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

theorem adopt_accum : Bare.accum = TableBound.accum := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [Bare.accum,TableBound.accum,ih]

theorem adopt_fact : Bare.fact = Nat.factorial := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [Bare.fact,Nat.factorial_succ,ih]

theorem adopt_digit : Bare.digit = TableBound.digit := by
  funext d x i
  simp only [Bare.digit,TableBound.digit,Bare.root,TableBound.root,Bare.den,
    TableBound.den,adopt_fact]
  all_goals rfl

theorem adopt_box : Bare.boxStage = boxStage := by
  funext i j I J
  simp only [Bare.boxStage,boxStage,Bare.feeR,feeR,Bare.feeL,feeL,
    Bare.up2000,up2000,Bare.low2000,low2000,Bare.rightQ,TableBound.rightQ,
    Bare.leftQ,TableBound.leftQ,Bare.hi,TableBound.hi,Bare.lo,TableBound.lo,
    Bare.top,TableBound.top,Bare.bottom,TableBound.bottom,Bare.even,TableBound.even,
    Bare.odd,TableBound.odd,adopt_digit,adopt_accum]
  all_goals rfl

theorem adopt_packed : Bare.packedFee = packedFee := by
  funext old H i j
  rw [Bare.packedFee,packedFee,adopt_serial]
  rfl

theorem adopt_charge : Bare.chargeSlice = chargeSlice := by
  funext L U Q W
  simp only [Bare.chargeSlice,chargeSlice,Bare.innerSlice,innerSlice,adopt_serial]
  all_goals rfl

theorem adopt_whole : Bare.wholeSlice = wholeSlice := by
  funext i j I J
  simp only [Bare.wholeSlice,wholeSlice,adopt_box,Bare.billSlice,billSlice,
    adopt_charge,adopt_packed]
  all_goals rfl

theorem adopt_entry (i : ℕ) : Bare.entryTest i = entryTest i := by
  simp only [Bare.entryTest,entryTest,adopt_whole]
  all_goals rfl

theorem adopt_earlier : ∀ i < 431, Bare.entryTest i = true := by
  intro i hi
  rw [adopt_entry]
  exact throughEntry431 i hi

end Wits.Gaussian.V14.Geo
end
end

/- Source module: WarmReplayGeoAudit -/
@[expose] public section

-- V14GeoAdoptAudit be4ea1d2e66a1f731e3a5c02c0f0f412c1b4b2882d8c6b4593f71120b9d1ced5
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

theorem ledger_audit : Audited (liftLedger Bare.tabLedger) := by
  constructor
  · intro n
    change ticketOK (lockAt (n%4241)) = true
    rw [← adopt_ticket]
    exact Bare.lockProof4241 adopt_locks _ (Nat.mod_lt n (by decide))
  · intro i
    exact (adopt_row _).symm.trans (Bare.supplyProof adopt_seed i)
  · refine ⟨Bare.denseAt,?_,?_⟩
    · intro i hi
      exact (Bare.matchAll i hi).trans (adopt_density i)
    · intro i
      exact (adopt_bill _ _).symm.trans (Bare.tollProof i)
  intro i hi
  exact (adopt_entry i).symm.trans (Bare.throughEntry1086 adopt_earlier i hi)

theorem adopt_good {t : Bare.Tile} {w : ℕ} (hp : p.σ=5)
    (h : Bare.fitTree Bare.tabLedger n t w = true) : Settled p (liftTile t) :=
  fit_tree_sound hp tails_verified sheet_verified ledger_audit ((adopt_tree _ _ _ _).symm.trans h)

end Wits.Gaussian.V14.Geo

end
end
end

/- Source module: V14GeoBarePart0280 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt280 : Tile := ⟨40,140,185,44,113,167,199,54⟩
theorem checkRegion280 : fitTree tabLedger 11 regionAt280 0xebb138fe17d35d5e1ad782fa6800000000001100000000000000000000000051c980c1788f6680000000000000000000000028000000000008dd76651ec8f0ababc242d61e150000000000022ebc328f647835d6024171920ebac04bad522550000000000024000000000008400000000001a3930ca3d9504571a8485aca08a0000000000045c9a651ec9f82b8d8242d63f0500000000000220000000000090000000000021800000000009275207143abe9a0000000000001d2e6c0a4aac280000000000120000000000042000000000000000000000000a385038a1d1ecd6ff8462943d9a000000000004400000000000000000000000140000000000066ea509680c7855d2e18c9ba1d6ba741912515ed00000000000240000000000085d4a2c507120eba94662024d2d7530cc404573a00000000000500000000000113a5c319371d7500000000000000000000000051d3c0c892995eb9c01912535e50000000000026e9e38c6955675d303b491aace80000000000117381c634aae1ae6e1da48d5c3400000000000880000000000230000000000088000000000018800000000004080000000000b470a84b406a08ae000c64dd40f5c000c8929ce6800000000001200000000000420000000000001c2a3310121d280000000000120000000000000e01064495487400000000000000000000000146af03224a79da000000000004c000000000019000000000004100000000000c8000000000024c0000000000b900000000001e175d8267968beaec4036eecdd740000000000093ac0112cb45f575801857c6eba0000000000048000000000010bb1429baa35fd74585375458aa000000000004dd6001d579afeba1003aaf2c55000000000002600000000000840000000000213af0133cb3bc576281b776928aec5036eed17f400000000000a00000000000227580225963afaeb1044b2ce0b400000000000a3ac40c2be3bed74281857c7e6a000000000004dd620615f15d6ba140c2be2fa500000000000260000000000090000000000021000000000006176285375440eae8c0a6ea86114000000000009bb1829baa133d746053754807a000000000004c0000000000123ac403aaf207574280755e308a000000000004dd6201d57899eba1403aaf403d0000000000026000000000009000000000002080000000000820000000000228e4c202ef17555c6c08965aea6b8d80c2be45d500000000000240000000000085c9a14dd51f96b8d803aaf3f2d00000000000220000000000089c9a405de10bab8d8112cb4bdd71b81857c4afad97030af9419400000000000980000000000220000000000062e4d0a6ea8ef35c6e01d57981eb65c03aaf257d0000000000026000000000008400000000001900000000000740000000000186ea506c7dd17d5d4a124f6a856b9d0249ed4edd00000000000260000000000089d3a07c8c19cab9c00f91815850000000000026e9d01842542d5d3a030848afa800000000001473800c212853ae70018424625400000000000a000000000002300000000000840000000000185d4a004f21afeb9d4009e42c550000000000026e9d00a3e0ebd5d3a0e8c3a85eba60050f650bd00000000000220000000000091ce00147c0a86b9c01d18744dd73800a1ec89ba0000000000044000000000012000000000003300000000000c20000000000209d4a0d8fb8ebeba981b1f7493d73a8363ee94ca000000000004c0000000000123a98249ed3bed73a8493da7e6a000000000004dd4c124f695d6b9d8249ed2fa5000000000002600000000000900000000000213a785299c575574c05122caeaa0000000000045ce0294ce2ad2b9b42891655a50000000000022000000000008dd3c294ce249eba6028916493d0000000000022e7114a6712995cdc1448b2532800000000001100000000000460000000000111d3c1a8c99df6ba60129073bed0000000000022e700d464cfcd5cda094839f9a80000000000110000000000046e9e0d464caeb5d300948395d6800000000001173886a3265f4ae6e04a41cbe94000000000008800000000002300000000000880000000000208000000000080ba9858246207574f0403c640ea0000000000045cea004f20c2280000000000137530b048c267ae9e08078c4cf4000000000008b9d858246403d73b0403c6807a0000000000044000000000011800000000004474f03a30e40eae980143d881d4000000000008b9c01d187184573800a1ec308a0000000000044000000000011ba781d187133d74c00a1ec267a0000000000045ce20e8c3a01eb9c4818ff43bd738a671ea65ca0000000000048000000000010800000000003300000000000a80000000000244000000000081000000000027470a8363eeba9ae150927b5175400000000000938000f91845cd6af01f230adda000000000004dc00030848ac2b5780610945cd00000000000260000000000088000000000020b854009e44edd6b78013c82b0a000000000004dc000147c214eb8001d187189570000a1ec312a00000000000440000000000123578028f815850000000000026000000000010400000000003138581b1f750656b78363eed15a000000000004dc2c124f692beb5bc249ed506500000000000260000000000089c0207c8c1af2b8045299c570d6f905122cae1a000000000004400000000001235780f918521d6af81f23071da0000000000050000000000011b8043519355a56f902520eab4a0000000000045c021a8c9a532b7c8129074a6500000000000220000000000091abc030849af2b57c35193570d6a882520eae1a0000000000044000000000012000000000003300000000000e40000000000305c2c004f21f9ab858009e42fa50000000000028d6f00279095f4000000000009b8041d1873f3570080a1ec7e6a0000000000045c020e8c397d2b804050f62fa500000000000220000000000091abc0e8c3aad2b578050f655a50000000000022d5f07461d2995abe0287b253280000000000110000000000048000000000010c00000000004080000000000b2000000000036800000000009cc0000000002f88000000000842 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0281 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt281 : Tile := ⟨40,140,200,44,76,151,214,54⟩
theorem checkRegion281 : fitTree tabLedger 10 regionAt281 0x3dd01b1f712357a98363ee4f3a000000000004deea124f68df2bd4c249ed14b500000000000260000000000089ede07c8c091a80000f91820f50000a5338314a0000a24586294000000000008800000000002400000000000660000184248f140001a8c99b5e80001290736bd00000000000220000000000091e9c030848e96800035193166d00002520e2cda0000000000044000000000012000000000003300000000000c40000000000284000004f214d6bdd4009e4142d0000000000028f530027908c95ea62c1230bca8000201e3179500000000000220000000000090000000000019bdbc028f829ad00003a30e285a0000143d850b400000000000880000000000247a70051f0464a00007461c5e55e920287b0bca8000000000011000000000004800000000000cc00000000003080000000000b20001c84b8357a00029e7d86af4000000000008bd50e425c19457a794f3ec328a0000000000044000000000011bdd81b1f70f1d7aa1c84b822faf4f29e7d845f400000000000880000000000230000000000068f7522894c7c95eea210f60f9280000000000117aa1144a6401af4f1087b0803400000000000880000000000237bb1144a66a5af761087b0d4b4000000000008bd508a25311257a78843d8224a00000000000440000000000118000000000044000000000010400014a6706af5ed21448b0d5e80000000000117a78a5338328af4a0a2458651400000000000880000000000230000a53381e3af6a0a24583c74000000000008bd3c5299c117d7a505122c22fa000000000004400000000001180000000000447b786a3263e4af6904a41c7c94000000000008bd3c35193200d7a52da220295af4a04a418615400000000000900000000000210000000000066f700d464cd4b5ed4094839a9680000000000117a786a326224af4a04a41c4494000000000008800000000002300000000000880000000000248000000000088bdd4582462ea57ba8403c65d4a0000000000045ea82c1230caabd3c201e319550000000000022000000000008deec2c1230f96bdd8201e31f2d0000000000022f541609183895e9e100f18712800000000001100000000000460000000000111ede0e8c39752bdbc818ff3c157b7a671ea593a0000000000048000000000010bd3c1d18719557a51031fe50eaf4a4ce3d45e7400000000000900000000000210000000000066f7007461c7cb5ee00287b0f9680000000000117a783a30e1c4af4a2063fc8415e9499c7a91328000000000012000000000004200000000000cc00000000002a00000000000b100000000002640000000000cd1e420d8fb9436bba41b1f72e7d0000000000026f210927b49e75dd2124f6943680000000000130000000000044f1903e4610ad4000294ce09ee80002891613dd00000000000220000000000091dc807c8c2a2ebb940f91820ed0000000000028000000000008de3203084907a80003519318a578902520e314a00000000000440000000000123b900610942b500006a32627baee004a41c4f74000000000008800000000002400000000000660000000000188000000000058bc84009e41d2d7908b048c2cdaf1908078c59b400000000000880000000000247748013c841eaeea002790629400000000000a000000000002378c8051f03a5af1907461c59b5e240287b0b3680000000000110000000000048ee400a3e083d5dca0e8c38c52bb80050f618a50000000000022000000000009000000000001980000000000610000000000164f213909706f35e3253cfb0de680000000000117911c84b8260af1a29e7d84c1400000000000880000000000247750363ee461aeea06c7dc5f9400000000000a00000000000237909144a6328af191087b06514000000000008bc888a253117d78d0843d822fa00000000000440000000000123ba88a2531bcd7728843d8379a0000000000045dd4451298982bb94421ec130500000000000220000000000090000000000021800000000008278c8a5338379af120a24586f34000000000008bc685299c130578985122c260a00000000000440000000000123b945299c230d77005122c461a0000000000045dca294ce0bf2bb802891617e500000000000220000000000090000000000021bc643519319457892da2207a3af1304a4189eb4000000000009000000000002178d06a32622faf1304a41c45f4000000000008800000000002477286a326379aee004a41c6f34000000000008bb9435193130577082520e260a0000000000044000000000012000000000004300000000001240000000000445e422c1231006bc64201e3200d0000000000022f221609184495e34100f1889280000000000110000000000048eea1609186515dca100f18ca280000000000117750b048c22faee608078c45f400000000000880000000000240000000000086f1907461c8035e2640c7f8a56bc4d338f5185500000000000240000000000085e340e8c38892bc4c818ff1dcd789a671ea476a0000000000048000000000010800000000003477283a30e328aee02063fcf475dc099c7a93d680000000000120000000000042ee607461c45f5dc240c7f9c22bb85338f524c50000000000024000000000008400000000001a00000000000630000000000182000000000050800000000019a00000000004d3 = true := by decide +kernel

def regionAt282 : Tile := ⟨77,140,200,44,113,151,214,54⟩
theorem checkRegion282 : fitTree tabLedger 9 regionAt282 0x3e18133cb12357ae8267964f3a000000000004df0c06ddd8df2bd880dbbb1d2d7b101b7762cda000000000005000000000001180000000000327bf022596246af58044b2c9e74000000000009bdf80c2be1be57ac01857c296a000000000004c00000000001100000000000417c3053754535af870170f050b5efe079d48a1680000000000110000000000048f620a6ea88c95ec402e1e0bcabd740f3a9179500000000000220000000000090000000000019bdf803aaf29ad7bf870660285af79054ab850b400000000000880000000000247ac00755e464af580e0cc05e55eb00a9570bca8000000000011000000000004800000000000cc00000000003080000000000c27c38e08ca357af7f11ef286af4000000000008bd74133cb19450000000000026f8704cf2c3c75ebc099e588be80000000000130000000000048f871491407c95efe0f5dd0f9280000000000117b10a48a0401af5d07aee8803400000000000880000000000237c38a48a06a5af7f07aee8d4b4000000000008bd8c5245011257af03d774224a000000000004400000000001180000000000440000000000104f7f2c8d286af5ef237d648d5e80000000000117ac164694328af581beb24651400000000000880000000000237bf9646941e3af791beb243c74000000000008bd64b234a117d7ac8df59222fa000000000004400000000001180000000000447bf8d467e3e4af790c2af47c94000000000008bd606a33f200d7ac06157a401a0000000000044000000000011bdfc6a33f352d7bc86157a6a5a0000000000045eb23519f8892bd6430abd11250000000000022000000000008c00000000002200000000000820000000000202f870170f0ba95efe079d4975280000000000117b100b87832aaf5d03cea4655400000000000880000000000237c380b8783e5af7f03cea47cb4000000000008bd8c05c3c0e257af01e7521c4a000000000004400000000001180000000000447bf8706605d4af79054ab8ba94000000000008bd643833019557ac82a55c32aa0000000000044000000000011bdfc383301f2d7bd02a55c3e5a0000000000045eb21c1980712bd64152ae0e250000000000022000000000008c000000000022000000000008100000000002040000000000b51e64099e58ce6bce40dbbb279d77e01b77650da000000000004c0000000000113ca0112cb286d7778225965cfa000000000004de520615f13cebbbc0c2be286d00000000000260000000000088000000000020bce429baa1d2d79d00b8782cdaf3303cea459b4000000000008800000000002477e0537544f3a000000000004de5201d578e96bca438330166d79482a55c2cda00000000000440000000000123bbc03aaf20f577800755e314a000000000005000000000001180000000000510000000000124f3304cf2c6f35e66099e58982800000000001477a8267963a4a000000000004de74292280ca2bccc1ebba19450000000000022f3a14914045f5e680f5dd08be80000000000110000000000048efd036eec6f35dfa06ddd8982800000000001400000000000460000000000189e52089658de6bca8112cb13050000000000028ef0044b2c8c35de0089658bf280000000000140000000000046f291a8cfc6515e521855e8ca280000000000117950d467e22faf2a0c2af445f4000000000008800000000002477801857c379aef0030af84c1400000000000a000000000002300000000000c40000000000285e7402e1e1006bccc0f3a9200d0000000000022f3a0170f04495e68079d4889280000000000110000000000048efd0170f06515dea079d48ca2800000000001177e80b87822faef503cea445f400000000000880000000000240000000000086f290e0cc08035e520a95710068000000000011795070660224af2a054ab844940000000000088000000000024778070660328aef0054ab86514000000000008bbc038330117d77802a55c22fa000000000004400000000001200000000000430000000000102000000000040800000000011a0000000000333 = true := by decide +kernel

def regionAt283 : Tile := ⟨40,140,200,44,113,151,214,54⟩
theorem checkMerge283 : combined regionAt283 regionAt281 regionAt282 1 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0290 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt290 : Tile := ⟨40,112,215,44,113,139,243,65⟩
theorem checkRegion290 : fitTree tabLedger 15 regionAt290 0x81c013856617a00000ce64c2f400000000000880000000000230000000000068000000000000000000000000900000000000000000000000000000012c8cc2f400003d51985e8000000000011000000000004600000000000d0000000000000000000000001200000000000a2000000000028c00000000005a00000000000000000000000024000000000000000000000000000000000000008238543b21cba000000000005000000000000000000000000120000000000000000000000000000000cbd185e8000010e530bd0000000000022000000000008c00000000001a0000000000000000000000002400000000001440000000000418000000000094000000000000000000000000480000000000588000000000000000000000002400000000000000000000000003fe02843340dd00000000000000000000000049fe6019cc8da6800000000001100000000000670190270ac4ef602a019cc89de80000000000117fc0508664ffaff83cb0a8e5f40000000000093fcc033990b9d000000000002200000000000cc00000000002a000000000000000000000000240000000000001fe6025918da6bfb807aa31b4d0000000000022000000000008c0000259189de800007aa313bd0000000000022ff3012c8c2e7400003d5185ce80000000000110000000000046000000000011000000000000000000000000120000000000102000000000049000000000000000000000000007d60138562a6afa700ce6454d400000000000880000000000240000000000066000000000000000000000000900000000000000000000000000fa7012c8c54d5f4403d518a9a8000000000011000000000004800000000000cc000000000000000000000001200000000000a2fd50a10cc979400000000000000000000000127e70dd7404bca000000000000000000000000900000000000217eb050866417afd63cb0a843b40000000000093f3c033990bed000000000002200000000000d1f5814219971abeb0f2c2a3d7d7ca1e58547f8a000000000004c0000000000113e9c6eba02e357d3b1573034fa0000000000048000000000010beb428433091d7d69e585454da0000000000049f50375d0048ebea18ab982a6d0000000000024000000000008400000000002200000000000930000000000000fd605d0849ff400000000000000000000000127eb04f7244ffa0000000000000000000000009000000000002100000000000880000000000001f5a0ba10905e80000000000007ca2c382e6b3a000000000004c0000000000113eb427b9220bd7d69e171221da0000000000048000000000010800000000005400000000000c600000000002c9f9c025918a9ebf2007aa3153d0000000000022fcf012c8c2fb5f9003d5185f680000000000110000000000048fa71d6ca4b8d5f4ec51910d3e80000000000127d10ea5525c6afa2402a8869f400000000000900000000000217d400964634dafa301ea8c69b4000000000008800000000002400000000000c60000000000001f9e0558a05cebf20092980b9d000000000002200000000000900000000000003ea041b1c20bd7d401562621da0000000000049f462554f105ebe8d6129710ed0000000000024000000000008400000000002200000000000530000000000104000000000048400000000016a000000000037300000000000000000000000048000000000000000000000000000001d47a369a0000387606d3400000000000880000000000238048543b2277a00003a8f42e74000070ec05ce8000000000011000000000004600000000000d0000000000000000000000001200000000000000000065e86d35fca008728da6800000000001100000000000460000065e84ef40000087289de80000000000110000032f4173a0000043942e74000000000008800000000002300000000000880000000000000000000000009000000000008100000000001e8000000000000000000000000000000ea3d153500001c3b02a6a000000000004400000000001200000000000330000000000000000000000004800000000000000000000000000000032f42a6af9800439454d400000000000880000000000240000000000066000000000000000000000000900000000000517e401d47a2a7afc303876054f4000000000008bf200ea3d0bed00001c3b017da00000000000440000000000123e880ea3d185d7ce81c3b030ba0000000000045f460751e8d36be780e1d81a6d0000000000022000000000009000000000002180000000000007e401145e173afc302e72c2e7400000000000880000000000240000000000000fa30228bc2fb5f3c05ce585f68000000000011000000000004800000000000cc0000000000313ef00197a153d0000601dc4bca000000000000000000000000900000000000210000032f417dafbc0043942fb400000000000880000000000247cc8032f430baf990c03b8b8d5f323d8720d3e80000000000120000000000042f990065e869b400018077048ebe647b0e42a6d0000000000024000000000008400000000001a00000000000630000000000000fbc0085bc2e75f780006a85ce800000000001100000000000480000000000001f32010b785f6be641a0dd20bd7cc9341a821da00000000000480000000000108000000000034000000000008600000000001c800000000009080000000002040000000000546000000000000000000000000900000000003b1000000000000000000000000480000000004398000000000a04 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0291 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt291 : Tile := ⟨40,140,215,44,76,151,229,54⟩
theorem checkRegion291 : fitTree tabLedger 10 regionAt291 0x6c7dc6994000124f68b0e8000249ed181d0000000000026000000000008800007c8c1ab2bf900f9182bed00000000000260000184245874000030849482bf900610915350000000000028000000000008c00000000001900000000000510000013c8550afe90027907bb400000000000980000000000008020051f0408a000000000005000000000000000001d187309d00000a1ec613a0000000000044000000000012000000000003300000000000a200000000001c80000d8fb8da2bfa81b1f719a5000000000002700806c7dc36f400000000000a4020249ed333d0001144a630ba0001087b0617400000000000880000000000230000493da14dafea0927b469b4000000000009800000000002400000000000a400014a6706d140001448b0da280000000000110000a5338334a0000a24586694000000000008800000000002380281f230227a00014a67032b40001448b06568000000000011000000000004600000000000d00001a8c9999e800012907333d00000000000220000d464c6174000094838c2e8000000000011000000000004700501842429b40001a8c98d368000129071a6d0000000000022000000000008c00000000001a000000000007200000000001c30080027906a540002c1230a9e8000201e3153d0000000000022000000000008e012004f210a68000582460bed0000403c617da0000000000044000000000011800000000003400003a30e352a0000143d86a5400000000000880001d187153d00000a1ec2a7a000000000004400000000001180001d187214d00000a1ec429a00000000000440000e8c385f68000050f60bed0000000000022000000000008c000000000022000000000008100000000001c400000000009100000d8fb8ad2be741b1f7139d0000000000026fc20927b4afb5f3a124f68ad280000000000130000000000044fbb03e460569400007c8c216abe600f918159d0000000000028000000000008c0000308499ee8000351931b2d00002520e365a00000000000440000000000120000061092c9500006a326324a00004a41c64940000000000088000000000024000000000006600000000001880000000000488000009e429057e10013c82a6a0000000000050000004f219ee8000582461b2d0000403c6365a000000000004400000000001200000000000330000051f0520a00007461c54d40000287b0a9a80000000000110000000000048f9800a3e0cf740000e8c38d968000050f61b2d0000000000022000000000009000000000001980000000000610000000000164000390970665400053cfb0cca80000000000117e18363ee1e5a00000000000500007212e0fc68000a79f61f8d00000000000220003909708ef400053cfb11de80000000000110000000000048000000000010c000451298cd28000421ec19a5000000000002200022894c32b4000210f6065680000000000110000000000048f9d22894c6655f3a210f60cca80000000000117cf1144a61e5a0001087b03cb4000000000008800000000002400000000000860000000000208000294ce0ccabedc289161995000000000002200014a6703cb40001448b07968000000000011000000000004800014a6707e35f261448b0fc680000000000110000a5338477af940a24588ef4000000000008800000000002400000000000860000d464c6695f6e094838cd2800000000001100006a326195a00004a41c32b400000000000880000000000247cc06a326332a0005b444078b5f28094831bd6800000000001200000000000420000d464c3cb5f2809483879680000000000110000000000048000000000014c00000000004900000000001117e18b048c30ba00008078c61740000000000088000582461a6d0000403c634da00000000000440000000000123e745824619a57ce8403c6334a0000000000045f3c2c1230656be78201e30cad0000000000022000000000009000000000002180001d187185d7de00a1ec30ba00000000000440000e8c38d36bef0050f61a6d00000000000220000000000091f320e8c38cd2be64818ff3c357cca671ea636a0000000000048000000000010be641d1870cad7cc80a1ec195a000000000004400000000001200000000000530000000000122000000000044800000000018a0000000000493 = true := by decide +kernel

def regionAt292 : Tile := ⟨77,140,215,44,113,151,229,54⟩
theorem checkRegion292 : fitTree tabLedger 9 regionAt292 0x101304cf2cd595fee099e595f6800000000001380c01b7762c3a000036eeca414000292280a9a80001ebba153500000000000220000000000090000000000019800000000004280682259634ca000030af85875fe40615f0c0e8000000000013000000000004400000000000c4000000000000000005c3c204500001e752408a000000000004400000000001200000000000007fb80b878613a00003cea4c2740000000000088000000000024000000000006700d00eabcaa14000000000000000038330309d00002a55c613a0000000000044000000000012000000000003300000000000820000000000288000382328da2800047bca1b450000000000022ff71c11946695fe423de50cd28000000000011000000000004701404cf2c44f5ff0382328656800047bca0cad0000000000022000000000008c00000000001a406452450333d00003d774667a0000000000045fee292280c2ebfcc1ebba185d0000000000022000000000008e03229228053680001ebba0a6d0000000000022ff814914069b5fe60f5dd0d368000000000011000000000004600000000001100000000000414038112cb1b45000164694334a0001beb2466940000000000088000000000023807022596227aff3044b2c32b400000000000980000000000240000d467e667a0000c2af4ccf400000000000880006a33f185d00006157a30ba0000000000044000000000011c03c0c2be0a6d0000d467e34da0000c2af469b40000000000088000000000023000000000006800000000001c8000000000060c06405c3c1a9500001e752352a0000000000045ff002e1e0a9ebfcc0f3a9153d0000000000022000000000008e03202e1e10a680000f3a9214d0000000000022ff80170f02fb5fe6079d485f68000000000011000000000004600000000001100001c1980d4a8000152ae1a950000000000022ff30e0cc054f40000a9570a9e800000000001100000000000460000e0cc085340000a95710a6800000000001100007066017da000054ab82fb400000000000880000000000230000000000088000000000020400000000008100000000002b47ea8267962b4afab04cf2c4e74000000000009bf540dbbb33dd7ea8a48a0365a00007aee86cb400000000000880000000000247d581b776592afac1491406495f4e0f5dd0c928000000000011000000000004800000000000cc0000000000313f38112cb15a57d3022596273a000000000004c0000615f19eebf380c2be1b2d0000000000028000030af8b255f4e0615f0c92800000000001400000000000460000000000108000000000030bf5429baa29057ea80b8782a6afce03cea454d400000000000880000000000247d585375467bafac0170f06cb5f4e079d48d968000000000011000000000004800000000000cc00001d579482800038330153500002a55c2a6a00000000000440000000000123e9c03aaf33dd7d3870660365a000054ab86cb40000000000088000000000024000000000006600000000001840000000000613f547046519957e708f794332a0000000000045fac382328796bf3c47bca0f2d00000000000220000000000091f58382328fc6be9c47bca1f8d0000000000022fac1c11948ef5f5023de511de80000000000110000000000048000000000010dfaa292280cd2bf381ebba19a50000000000022fd614914032b5f9e0f5dd065680000000000110000000000048fac1491406655f4e0f5dd0cca80000000000117d60a48a01e5afa807aee83cb4000000000008800000000002400000000000860000000000209f9c591a50cca80006fac9199500000000000220002c8d283cb400037d64879680000000000110000000000048fa72c8d287e35f4437d648fc680000000000117d4164694477afa31beb248ef400000000000880000000000240000000000086fce1a8cfc6695f8e1855e8cd280000000000117e78d467e195a0000c2af432b400000000000880000000000247d38d467e332afa20c2af46654000000000008bea06a33f0f2d7d186157a1e5a0000000000044000000000012000000000004300000000001040000000000405faa2ae23171abf55fdc3b1a7d0000000000024fce03cea46174000000000008bf5805c3c1a6d7e781e75234da00000000000440000000000123eb055c463c357d63fb876636a0000000000049f4e079d48cd280000000000117d680b878195afa803cea432b4000000000008800000000002400000000000a6fce0e0cc06175f900a9570c2e80000000000117e787066034dafc8054ab869b400000000000880000000000247d3870660334afa2054ab86694000000000008bea0383300cad7d182a55c195a000000000004400000000001200000000000430000000000102000000000048800000000019200000000004c3 = true := by decide +kernel

def regionAt293 : Tile := ⟨40,140,215,44,113,151,229,54⟩
theorem checkMerge293 : combined regionAt293 regionAt291 regionAt292 1 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0309 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt309 : Tile := ⟨40,112,244,22,113,139,273,43⟩
theorem checkRegion309 : fitTree tabLedger 16 regionAt309 0x270ad5534000019ccaaa68000000000011000000000004600000000000d000000000000000000000000120000ae54a641a0000000000000000000000009000000000002100000000000e80000000000000000000000000000009c2b141d000006732283a0000000000044000000000012000009c2b2a1d000006732543a000000000004400014219902ac1f8f2c2a337d000000000002507c00ce64c7d4000000000008800000000003400000000000a600000000000000000000000090000000000000000009646283a00001ea8c507400000000000880000000000240000ae54a543a000012c8cc7d400003d5198fa8000000000011000000000004800000000000cc000000000000000000000001200000000000e20000000000410000000000089800000000000000000000000240000000000000000150ec99068000000000000000000000002400013239cc83400000000000000000000000120000000000042000000000011000000000000000002a1d9257583c8543b2089a000000000004c00000000000000000000000120000991ce4aea00013239ca87400000cbd18fa8000010e531f500000000000220000000000090000000000019800000000000000000000000240000000000144000000000042000000000009300000000000000000000000048000000000078800000000000000000000000240000000000a8c00000000000000000000000000000000000028000000000000000000000000000000000000000000000000028000000000008c00000000000000000000000120000000000000000000000000000000000000000000000000140000000000046000000000000000000000000900000000000410000000000000000000000005000000000004980000000000000000000000024000000000000000000000000000000000000140000543b2222a000000000000000000000000900000000000000000000000000000000000000000000000000a0000000000023000000000000000000000000480000000000208000000000000000000000002800000000001cc00000000000000000000000120000000000142000000000000000000000000900000000000000000000000000000000000005211a04e158abe800003399157d0000000000022000000000000000000000000a0000000000033000000000000000000000000000000000000000000000000014000000000004600000000000c800000000000000000000000000000000000028000012c8c55f400003d518abe80000000000110000000000000000000000005000000000001980000000000000000000000000000000000000000000000000a00000000000230000000000064000000000020400000000000000000000000148450508661d5b08a3cb0a83d5400000000000942240339915750000000000022000000000000000000000000a41fc284331fe583ba289162dea00021b0c85bd400000000000880000000000230000de90825fa0001370a44bf4000000000008c1dc6f4841fe583b09b8523fca0000000000044000000000011800000000004283e8dd7403d7b07d62ae6035f40000000000090000000000021000000000000000000000000500000000000518000000000000000000000000000000000000500003de3e8c9a80003fc20193500000000000230771ef1f44bf60ec1fe10097e80000000000110000000000046000000000000000000000000941f427b920ead0000000000000000000000004800000000001080000000000000000000000028000000000020c000000000051000004b23157500000f5462aea000000000004400000000000000000000000140000eb6523d7a000628c8835f400000000000941ec07aa30ea50000000000022000000000000000000000000a00000000000430000000000000000000000000000000000000a000041b1c0ead0000000000000000000000004a0f60494c0aba800000000001100000000000000000000000050000000000021800000000006200000000001a2000000000000000000000000a00000000002630000000000000000000000000000000000000a00000000000000000000000000000000000005000000000001180000000000420000000000000000000000000000000000000a00002a1d9157d0000000000000000000000005000000000001180000000000000000000000000000000000000000000000000a00000000000230000000000064000000000000000000000000000000000000140000991ce2afa000000000000000000000000a0000000000023000000000000000000000000000000000000000000000000014000000000004600000000000c80000000000388000000000000000000000002800003a8f455d4000070ec0aba8000000000011000000000000000000000000500000751e875280000e1d80ea50000000000022000000000000000000000000a00000000000330000000000000000000000000000000000000a000008a2f15750000173962aea000000000004400000000000000000000000140000000000066000000000014800000cbd0aba8000010e515750000000000022000000000000000000000000a00000197a0ea50000021ca1d4a000000000004400000000000000000000000140000000000066000000000000000000000000000000000000140000042de2aea00000035455d40000000000088000000000000000000000002800000000000cc00000000002900000000000b1000000000000000000000000500000000000b980000000000000000000000000000000000005000000000000000000000000000000000000028000000000008c00000000002100000000002a10000000000000000000000004800000000033180000000007d4 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0310 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt310 : Tile := ⟨40,140,244,22,113,167,258,32⟩
theorem checkRegion310 : fitTree tabLedger 13 regionAt310 0x627d091aa000000000000000000000000a4230313e815e50000000000000000000000005000000000001180001f3d83735000000000000000000000000500008163b0b1a8000bf3d716350000000000022000000000000000000000000a000000000003300000000000a4000120b8d235400000000000000000000000140000905c62bca000000000000000000000000a00000000000230000975aa6e6a000000000000000000000000a00004bad516350000000000000000000000005000000000001180000000000420000000000102000000000000000000000000a0001cbc8512750003257ce24ea000000000004400000000000000000000000140000000000000000000000004c0008163b0af28000bf3d715e50000000000022000000000000000000000000a41f502c76127500017e7ae24ea000000000004400000000000000000000000140000000000066000000000018800024171893a800000000000000000000000280000000000000000000000009c2184bad515e500000000000000000000000050000b6dab093a80011a2d412750000000000022000000000000000000000000a000000000003300000000000a40000000000204000000000000000000000001400000000002660000000000948000000000000000058a0e0d650000b141c2bca000000000000000000000000a00000000000230000cc404602a00019880858d40000000000000000000000014000000000004600000000000c800018c9b86b280003193715e5000000000000000000000000500000000000118000191253735000000000000000000000000500000c8928b1a80000000000000000000000028000000000008c0000000000210000000000071000000000000000000000000500002c507093a80000000000000000000000028000000000000000000000000980006620215e50000000000000000000000005000033101093a80000000000000000000000028000000000008c000000000021000031937127500000000000000000000000050000000000000000000000001300003224a2bca000000000000000000000000a0000e31a512750000ed24624ea000000000004400000000000000000000000140000000000066000000000014800000000004080000000000000000000000028000000000040c0000000000f100000000001f10000267962dfa000000000000000000000000a00007046518dd00008f79431ba000000000004400000000000000000000000140000000000067090036eec42b400000000000000000000000140000a48a01d4a00007aee83a940000000000088000000000000000000000002800000000000cc0000000000290000112cb16fd00000000000000000000000050000089658c6e80000000000000000000000028000000000008c0000615f08568000000000000000000000002908b030af83a94000000000000000000000001400000000000460000000000108000000000040800005c3c4b9d00001e752973a0000000000044000000000000000000000001400000b8782aea00003cea455d40000000000088000000000000000000000002800000000000cc00001d57a5ce800000000000000000000000280000e0cc055d40000a9570aba80000000000110000000000000000000000005000000000001980000000000510000000000164000000000000000000000000a422470465163500008f7942c6a0000000000044000000000000000000000001483ea2b8da191b07d525190ca3400000000000941f447bca15e50000000000022000000000000000000000000a00000000000430001158b42c8a0004bd13c741400000000000900001ebba18dd0000000000022000000000000000000000000a41f48ac5a300583fa5e89e16fb0774bd13c5bb4000000000009800000000002200017d786600a0006f2ee45f7400000000000900000000000210000000000000000000000005000000000003180000000000a20001646942c6a0001beb2458d4000000000008800000000000000000000000280002c8d28579400037d648af280000000000110000000000000000000000005000000000001980006a33f18dd00006157a31ba000000000004400000000000000000000000140000d467e2c6a0000c2af458d40000000000088000000000000000000000002800000000000cc00000000003100000000000c10000ab88c3d7b08a7f70ec35f400000000000942240f3a90ea50000000000022000000000000000000000000a41fc55c460d5583b8ab88c16fa000000000004e0fefee1d8b7ac1dcf34900d5500010e8741aaa000000000004400000000001180000000000320000f87622c8b07d6f0ea074140000000000090000000000021000000000000000000000000500000000000418000383300ea500002a55c1d4a0000000000044000000000000000000000001483d87066031ba000054ab863740000000000088000000000000000000000002800000000000cc00000000003080000000001220000000000000000000000005000000000018180001b1f714fd0000363ee31ba000000000000000000000000a00000000000238478493da1e9a0000927b43a940000000000000000000000014000000000004600000000000c800007c8c0b7e8000000000000000000000002800003e46063740000000000000000000000014000000000004600001842442b4000000000000000000000001400000c2121d4a000000000000000000000000a000000000002300000000000840000000000204000004f225ce8000000000000000000000002800000279055d40000000000000000000000014000000000004600000a3e12e7400000000000000000000000140000051f02aea000000000000000000000000a00000000000230000000000082000000000020800000000000000000000000140000363ee2c6a000000000000000000000000a0000e425c15e500014f3ec2bca0000000000044000000000000000000000001400000000000660000927b4637400000000000000000000000140001144a62c6a0001087b058d40000000000088000000000000000000000002800000000000cc00000000002942080f918163500000000000000000000000050000294ce0af280002891615e50000000000022000000000000000000000000a000000000003300006a32631ba00004a41c6374000000000008800000000000000000000000280000d464c58d4000094838b1a800000000001100000000000000000000000050000000000019800000000006200000000001630830027903a9400000000000000000000000140000b048c31ba00008078c63740000000000088000000000000000000000002800000000000cc0000e8c387528000050f60ea50000000000022000000000000000000000000a00001d18718dd00000a1ec31ba000000000004400000000000000000000000140000000000066000000000018400000000005900000000000000000000000028000000000084c0000000001c08000000000862 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0322 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt322 : Tile := ⟨40,140,303,0,113,167,317,10⟩
theorem checkRegion322 : fitTree tabLedger 18 regionAt322 0x66c0970f500031692e7ffa0002ff020fff4000000000008800000000002400031692e61aa0002ff020c3540000000000088000d949a3ef50001b29346ffa0006f5270ffd4000a5a4c9ffa8000000000011000000000004800000000000cc00000000000000000000000120002628207dea0004c5040dff4000ff2361ffa80018c40f3ff50000000000022000000000009000000000001980000000000000000000000024000000000014400000000005200000000000c30000000000000000000000004800045980387a80011637f3ffd0001c55fc7ffa000000000004400000000001200008b30030d50002d070a736a000000000000000000000000900014ab0639b500000000000000000000000048000000000010800000000004400000000000a6000000000000000000000000900000000000910001b29349cba0006f52719954000dea4e2aae80000000000000000000000028000000000008c000a5a4cb32a80014b499555d00000000000000000000000050000000000011800000000003100000000000c800000000000000000000000090001314104e5d0003fc8d8ad6a00063103d5ad4000000000008800000000002400000000000000000000000048000000000020800000000000000000000000000000000000048000000000000000000000000000000000000240000000000084000000000021800000000000000000000000000000000000048000000000000000000000000000000000000240000000000084000000000000000000000001300000000000a800000000000000000000000090001683854e5d00042e79cad6a00085ae115ad4000000000008800000000002400000000000000000000000048000a5583272e80021634456b5000398608ad6a000000000004400000000001200000000000000000000000024000000000010400000000000000000000000000000000000024000000000000000000000000000000000000120000000000042000000000010c00000000000000000000000000000000000024000000000000000000000000000000000000120000000000042000000000000000000000000980000000000540000000000000000000000004800000000009080000000002840001b2934a7ca00000000000000000000000090000bfc08301d0000000000022000000000000000000000000000000000000120000000000000000000000000000000000000900000000000210000000000088000000000000000000000000000000000000120000000000000000000000000000000000000900000000000210000000000000000000000005000000000002980000000000000000000000024000458dfcc0740007157f180e80000000000110000000000000000000000000000000000000900000000000000000000000000000000000004800000000001080000000000440000000000000000000000000000000000000900000000000000000000000000000000000004800000000001080000000000000000000000028000000000014c00000000000000000000000120000000000182000000000000000000000000000000000000120000000000000000000000000000000000000900000000000210000000000088000000000074c000000000000000000000001200013c44ce1ea00040ca30fff40006c5121ffe8000000000011000000000004800040ca30c3540006c512186a8000000000011000294524736a0000000000000000000000009000116a2a3ef500022d454718a000000000004c000000000000000000000001200000000000620000000000150000000000039800000000000000000000000240002ca705c3d400066cac387a80000000000110001653827ffa0004c2581e034000598cbb76e8000a715e6edd00000000000220000000000090000000000000000000000001200000000000820000000000150000594e0986a8000cd95830d500000000000220003d0718fbd40007a0e31bfe80018b9fb3ff500029338a7fea0000000000044000000000012000000000003300000000000000000000000048000984b0363a8000b31973b9d00014e2bc773a000000000004400000000001200013096037fd00016632e7dda000000000000000000000000a0000a715e3eed00000000000000000000000050000000000010800000000004400000000000a60000000000000000000000009000000000009100000000001c8000000000040c00000000000000000000000120000000000302000528a493974000a5166ab5a800215a9156b500000000000220000000000090000000000000000000000001200022d4549cba0008549895ad4000c9d14b32a800193a2951dd0000000000026000000000008400000000001a00000000000000000000000024000000000014400000000000000000000000000000000000024000000000000000000000000000000000000120000000000042000000000010c0000000000000000000000000000000000002400000000000000000000000000000000000012000000000004200000000000000000000000098000000000054000000000000000000000000480007a0e3272e80018b9fb66550003173f6a3ba000000000004c000a4ce2b32a8001499c5555d00000000000000000000000050000000000011800000000003100000000000a800000000000000000000000090000b31974e5d00014e2bcec8a00029c5790e14000000000009800000000002100016632e9cca000000000000000000000000a0000b31b2555d00032632aaaba00000000000440000000000000000000000014000000000006600029c579399400000000000000000000000140003192fcaaba0000000000000000ff4ae2b5e80000000000120000000000042000000000000000000000000a000000000004300000000000c200000000002d0000000000000000000000001200000000001e2000000000000000000000000000000000000120000000000000000000000000000000000000900000000000210000000000086000000000000000000000000000000000000120000000000000000000000000000000000000900000000000210000000000000000000000004c00000000002a00000000000000000000000024000000000080400000000019a00010328c301d0001b1448603a000000000004400000000000000000000000000000000000024000000000000000000000000000000000000120000000000042000000000011000000000000000000000000000000000000024000000000000000000000000000000000000120000000000042000000000000000000000000a0000000000053000000000000000000000000480007a0e329f2800000000000000000000000240004c25812eb4000598cbae728000a715e5ce50000000000022000000000008c000000000000000000000001200000000000820000000000000000000000000000000000001200000000000000000000000000000000000009000000000002100000000000880000000000000000000000000000000000001200000000000000000000000000000000000009000000000002100000000000000000000000050000000000029800000000000000000000000240000000000404000000000000000000000000000000000000240000000000000000000000000000000000001200000000000420000000000110000000000101800000000000000000000000240000000001dc40000000000000000000000012 = true := by decide +kernel

def regionAt323 : Tile := ⟨40,140,318,0,113,151,331,10⟩
theorem checkRegion323 : fitTree tabLedger 10 regionAt323 0x133cb76550000267970c0a000000000000000000000000980000000000240000000000000000000000004800008965bb2a8000112cb86050000000000000000000000004c00000000001200000000000000000000000024000000000010400000000000000000000000120000000000126000000000029000000000000000000000000000000363eeecaa00006c7de181400000000000000000000000130000000000048000000000000000000000000900000000000000000000000000000000000004c000294ce43028000289168605000000000002200000000000000000000000098000000000034000000000000000000000000480000000000308000000000000000000000002400000000002cc00000000006200000000000d1 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0311 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt311 : Tile := ⟨40,140,259,22,113,167,273,32⟩
theorem checkRegion311 : fitTree tabLedger 10 regionAt311 0x19b0257bf4000711fbad4a800000000001200006b5e03cba00000000000440000000000000000000000000000000000002400000000000000000000000000000000000012000000000004200000000001100000000000000000e23f733750001c47eec87a000000000000000000000000a0000000000023000000000006400000000000000009817797fe80000000000120000000000042000000000000000000000000a00000000000730000627d0a78a00007cf612e540000000000090000482e353c50000975aa972a0000000000048000000000010800000000000000000000000280000c4fa039b4000189f42e6280000000000000000000000028000000000008c0000f9ec272a8000000000000000000000002800007cf61551400000000000000000000000140000000000046000000000010800024171883680004bad51aa50000975aa1cda000000000004c000000000011000000000003100000000000000000000000050000000000059800000000010200007143a3cba00008c528797400000000000880000000000000000000000000000000000004800000000000000000000000000000000000024000000000008400000000002200000000000000002634385ffa00000000000480000000000000000d81492ffd00000000000240000000000084000000000000000000000001400000000000a600009680d163400018c9ba9e28000191254b950000000000024000000000008400000000000000000000000140000b141c20da00019880841f4000000000009000031937106d00003224a20fa000000000004800000000001080000000000000000000000028000000000014c00000000004900000000001410000267968b2a000036eed09340000000000090000112cb459500001857c849a0000000000048000000000010800029baa3a8500000755e750a00000000000440000000000110000000000000000000000002800004cf2d123400000000000000000000000140000267969caa000000000000000000000000a000000000002300001b7766b8a000000000000000000000000a00000dbbb448d000000000000000000000000500000000000118000000000042000022596221a000044b2d395400000000000000000000000140000000000046000030af912540000615f224680000000000000000000000028000000000008c0000000000190000000000061000053754c57a000000000000000000000000a000029baa35c500000000000000000000000050000000000011800003aaf3edd00000755e6b8a000000000000000000000000a0000000000023000000000006200000000001c8000000000000000000000001400000000002c60000287b8d9f400007c8c22ca800006109424d00000000000240000000000084000004f21d428000028f83a850000000000022000000000008800000000000000000000000140000363ee6fea0000927b4be1400000000000900000f918110d00001f230354a000000000004c00003084a24ac24406109110d000000000002600000000000880000000000208000009e419c50000051f07dba00000a3e0d7140000000000000000000000014000000000004600000000000c40000000000210000000000000000000000002800000000002cc00000000008880000000002e2 = true := by decide +kernel

def regionAt312 : Tile := ⟨40,140,244,22,113,167,273,32⟩
theorem checkMerge312 : combined regionAt312 regionAt310 regionAt311 3 = true := by decide +kernel

def regionAt313 : Tile := ⟨40,140,244,33,113,167,273,43⟩
theorem checkRegion313 : fitTree tabLedger 12 regionAt313 0x182f148e500009c7f0dd8a0000d6bc1bb14000000000008800000000002400009c7f0e18a0000d6bc1c31400000000000880004e3f8457500006b5e08aea0000000000044000000000012000000000004300002b5ae7bea000328f65a0740001216b340e80000000000110000000000048000328f65a9140001216b352280000000000110001947b21d2a000090b583a540000000000088000000000024000000000008600000000001c8000034a5a472800038a1d6ec5000046294dd8a0000000000044000000000012000038a1d70c5000046294e18a00000000000440001c50ea2ba80002314a45750000000000022000000000009000000000002180000b1273df500004b406d03a0000fc499a074000000000008800000000002400004b406d48a0000fc499a914000000000008800025a030e9500007e24c1d2a0000000000044000000000012000000000004300000000000e4000000000038400094960173280000000000000000000000024000202ef18ad40002e15fb15a80000000000110000000000000000000000004800000000001a000080bbc66450000b857ecc8a00000000000440000000000000000000000012000026796c54a000036eed737400000000000900005c2bf3cbd00000000000220000a6ea962f400001d57ac5e8000000000011000000000004400000000001500000000000418000e790b2e6500000000000000000000000048000050f7315a80003410a62b50000000000022000000000000000000000000900000000000340000143dccc8a0000d04299914000000000008800000000000000000000000240000287b8f2f40001a0851e5e80000000000110000013c8b17a00000a3e162f40000000000088000000000022000000000008800000000001cc000000000060800000000019200009c7f0c18a0000d6bc18314000000000008800066c095ead0001c47eeaa5a00000000000480001ad781daa80000000000110000000000068000138fe0b2b40001ad78165680000000000110000000000001087388fdc103400000000000900000000000000002605de081a0000000000048000000000010800000000004400000000000c6000328f653f940001216b27f280000000000110000627d08f9a00007cf60d2940000000000090000482e347cd0000975aa694a000000000004800000000001080000000000440000627d0b4ca00007cf6146940000000000090000242d630a500000000000220000c4fa08334000189f427dac1f0313e8144d0000000000028000000000008e1100f9ec066a80001f3d8410d0002058ec843a0002fcf5d087400000000000880000000000240000000000066000000000010800024171959ec2104bad50f3d0000000000024000000000008400000000004a00000000000c300000000002440000e28758314000118a53062800000000001100007143a76aa00008c528ed54000000000008800000000002400007143a595a00008c528b2b4000000000008800038a1d07a50000000000000000360524103400000000000900000000000210000000000068000000000014c00012d01a7f280003f1264fe5000000000002200009680c1a7611c1f893034e8000000000011000000000004800009680cc2940001f893185280000000000110000b141c567a0001988083cf40000000000090000319372b3d00003224a1e7a0000000000048000000000010800000000004400000000000c60000000000288000000000098800080bbc39a50000b857e734a00000000000440000000000000000000000012000026796202a000036eed6a7612006ddd832680000000000140000000000044000044b2c40540000615f25c6800000000001200000000000420000a6ea94f3400014dd525d2800005c3c141d00001e752283a0000000000044000000000011800000000003400000755e7fda000000000004400000000002900000000000a40000267968afa000036eecdcb40000000000090000112cb457d00001857c6e5a0000000000048000000000010800029baa215d00000755e42ba00000000000440000000000110000133cb25650000e08ca62ea00011ef28c5d40000000000088000000000024000026796495a0001c1194771400023de50ee28000000000011000000000004800000000000cc00006ddd9f6a8000524502cdd00003d77459ba000000000004400000000001241f80dbbb256583f0a48a062ea00007aee8c5d40000000000088000000000024000000000006600000000001880000896588b2c1e8112cb0cd50000000000026000030af83d140000615f12b280006a33f317500006157a62ea000000000004400000000001200000000000330000000000084000000000018400014dd5150e800005c3c31f500001e75263ea0000000000044000000000012000005c3c3ed500001e7527daa00000000000440002ae231d368001fdc3b1d0d000000000002400003cea4b374000000000008800000000003400000000000a708500eabc113400001d579f6a8000383302cdd00002a55c59ba00000000000440000000000120000000000033000000000008200000000003080000000000f200000000002430000143dc734a0000d0428e694000000000008800000000000000000000000240000287b81af400007c8c080a8000061094b8d00000000000240000000000084000004f21ff68000028f83fed0000000000022000000000008800000000002a00000a1ee03cd840068214079a0000000000044000004f210ae8000028f8215d000000000002200000000000880000d8fb84de8000249ed11b5000000000002508103e46026f40000308487a2c1e0061091165000000000002600000000000880000000000188000009e4044d0000013c81e8a000000000004c0000147c02268000028f83ed500003a30e59ba0000143d8b37400000000000880000000000240000000000066000000000010400000000003100000000000b400000000001e600000000005c40000000002410000000000783 = true := by decide +kernel

def regionAt314 : Tile := ⟨40,140,244,22,113,167,273,43⟩
theorem checkMerge314 : combined regionAt314 regionAt312 regionAt313 4 = true := by decide +kernel

def regionAt315 : Tile := ⟨40,112,244,22,113,167,273,43⟩
theorem checkMerge315 : combined regionAt315 regionAt309 regionAt314 2 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0294 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt294 : Tile := ⟨40,152,215,44,113,167,229,54⟩
theorem checkRegion294 : fitTree tabLedger 10 regionAt294 0x66c094f1d0001c47ee740a000000000004a01a1ad780d2280000000000118098cd812646a000000000000000000000000a404ce23f722e580a1c47ee2a4a000000000005000000000001100008b30032350000000000000000000000005201a981779172c039302ef15250000000000028000000000008800000000002080000000000840000cd812659afd4388fdc643400000000000900008b30032cd0002605de321a000000000004800000000001080000000000007ea9c47ee674a000000000000000000000000a3eb0e23f72ae50000000000000000000000005000000000001180000000000420000000000000fce4c0bbcce9400000000000000000000000147d3a605de55ca000000000000000000000000a00000000000230000000000084000000000014400000000005200000000000e38098627d05a3b01307cf6062b40000000000090000482e32d1d0000975aa315a0000000000048000000000010c050313e817a57fb8627d03f1a000000000004e028189f416febfe0313e823bd000000000002600000000000920280f9ec0d2ebfdd02c76199500017e7ae332a0000000000044000000000011c0501f3d810c57fc03e7b01e5a000000000004c00000000001200000000000520000905c62f4aff2120b8c7e34000000000009c038482e314c5000000000002900e12eb546975fe425d6a8cca80000000000130000975aa218aff312eb543cb40000000000098000000000024000000000008400000000001c40000000000823f50313e82d057ea03e7b0273afab07cf60c19400000000000980000000000227e68905c65a0afcd12eb5465f400000000000900000000000217ea8627d0384afd50c4fa0447400000000000a3eb0313e833a57d60627d060aa0000000000050000000000011bf5502c761f8d7e717e7ae3f1a0000000000045fac8163b11debf3cbf3d723bd00000000000220000000000091f588163b0e12be9cbf3d71c250000000000022fac07cf60447400000000000a000000000003300000000000e4fce120b8c7095f9e24171888e80000000000147d38905c6674afa7120b8cc15400000000000a00000000000230002db6ac3f1a000468b507e34000000000008bf3c4bad523bd0000000000028fa712eb547095f4e25d6a888e800000000001400000000000460000000000148000000000048800000000014400000000003260000000000b480001c50e8d2280006715a4f1d0001b0292740a0000000000048000000000010c0209e2262c5d00026343845ca0004c6870549400000000000a00000000000227ff0ce2b4646a000000000000000000000000a0000d814936ad7f29b0292384a000000000004dffc6c0a48a928000000000014000000000006400000000001440000000000423f0438a1d1b0d0000ce2b4659a000360524643400000000000900000000000210000000000000fc24c68706f7400098d0e157280000000000000000000000028000000000008c00000000001900000000000007dd9b0292674a000000000000000000000000a3e60d81492ae500000000000000000000000050000000000011800000000004200000000000a20000000000250000000000061800058a0e2d1d0000cc404315a000000000004800018c9b968ec00c1912518ad000000000002400000000000860102c5071892800058a0e14c500000000000280001988086975fd4331010cca80000000000138040cc4045f8a000000000005000000000001900003193717a500026d3603f1a00036a4d47e34000000000008800000000002300006326e5bfafe50c64dc8ef4000000000009800000000002480203224a34ba00038c69466540003b4918cca800000000001100000000000460000644944314000718d287968000769230f2d0000000000022000000000008c00000000001a0000000000062000000000016200000000004100002c5071682bf0466202197d00000000000240000c64dcc19400018c9b92c6800000000001300003224a273af98064494c19400000000000980000000000220000000000082fc21628387095f862c507088e80000000000147ce8b141c674af9e162838c15400000000000a00000000000237e10cc4043f1afc31988088ef400000000000a3e74662021c257cf0cc404223a0000000000050000000000011800000000004200026d360384a00036a4d470940000000000088001369b0111d0001b526a223a00000000000440000000000120001369b033a50001b526a674a00000000000440009b4d8182a8000da9353055000000000002200000000000900000000000218000e31a51f8d0000ed2463f1a0000000000044000718d291de80007692323bd00000000000220000000000090000718d28e128000769231c25000000000002200038c69444740003b491888e80000000000110000000000048000000000010c00000000004100000000001010000000000308000000000078c0000000001910000000000491 = true := by decide +kernel

def regionAt295 : Tile := ⟨40,140,215,44,113,167,229,54⟩
theorem checkMerge295 : combined regionAt295 regionAt293 regionAt294 2 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0267 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt267 : Tile := ⟨40,132,185,44,76,139,199,54⟩
theorem checkRegion267 : fitTree tabLedger 11 regionAt267 0x3a942a1d926357528543b22a3a0000000000051cf8150eca54eb9f02a1d917ed0000000000028000000000008c0000000000003a9408a2f16c574f0173962d8a000000000004400000000001239f15c1cc385d73e01145e832ae7502e72d065400000000000880000000000240000000000066000000000018800000cbd131aba5c010e526350000000000022e9e0065e85475d30008728a8e80000000000110000000000048e700065e92a75ce000872a54e80000000000117380032f42fdae700043945fb4000000000008800000000002400000000000860000000000001d3c010b78b62ba60000d516c500000000000220000000000091ce0010b79c2eb9c0000d5385d0000000000022e700085bd0655ce00d06e9faeb9c09a0d439fd0000000000024000000000008400000000001a000000000005300000000001040000000000405d4c0751e9782ba780e1d82f050000000000022e7c03a8f48015cea070ec100280000000000110000000000046ea603a8f4e155d3c070ec1c2a800000000001173e81d47a36eae760387606dd400000000000880000000000230000000000088ea60228bcb455d3c05ce5968a800000000001173e01145e309ae7502e72c6134000000000008800000000002375301145e225ae9e02e72c44b4000000000008b9f408a2f128d73b017396251a000000000004400000000001180000000000440000000000104e9e0065e8bc15d30180771d7eba607b0e421fd00000000000240000000000085ce000cbd1002b9c0300ee2aed7380f61c837aa0000000000048000000000010800000000003374f0032f470aae980c03b8ddd5d303d872112e80000000000120000000000042e710065e86dd5ce21807713cab9c47b0e4128500000000000240000000000084000000000019800000000006474f0af2ea89eae9e2bc5b8ced40000000000093a601a0dd499d74c0341ba385a0000000000051d304d06a1e06ba60af92042cd74c0a01a2859a0000000000044000000000012000000000003200000000000a2e7015e5d513b5ce0578b71bbe80000000000127388341ba4ddae58068374e7d4000000000009b9c49a0d410b572c1341a84dda000000000004c000000000011000000000004100000000000c6e9e0085bc44b5d300d06e8a5eba609a0d4194d74c9341a8402a000000000005000000000001100000000000317388042de251ae71068374b7b5cb00d06e9bb680000000000137389341a82f0ae58268350b7b400000000000980000000000220000000000082000000000014c00000000004a000000000016200000000004420000000000c91c4c150ec962ab60c2a1d94edd0000000000026e265707312a75c4c045178bf6b8580b9cb17ed00000000000220000000000091b06ae0e6162a80000000000130000000000084e0013239c5435c0200cbd226eb804010e544dd00000000000220000000000091abc26473a14eb5780197a18956af0021ca312a000000000004400000000001200000000000337000042de953ae000003552a74000000000008b8040216f17ed7008001aa2fda00000000000440000000000123578b68d6150d6af0042de89bad5e00035513740000000000088000000000024000000000006600000000001c8000000000068b89c0ea3d184570b01c3b0308a0000000000045c4e0751ea01eb8580e1d8403d00000000000220000000000091b06150ec9f9ab6102a1d92fa50000000000028000000000008dc4e045179002b8580b9cb20050000000000022e270228bc6dd5c2c05ce58dba80000000000110000000000048d830228bc6115ade05ce58c2280000000000116c201145e807ad7002e72d00f4000000000008800000000002400000000000860000000000209c0200cbd0c22b804300ee495d7008f61c8721a0000000000048000000000010b8040197a403d7008601dc877ae011ec390cb9400000000000900000000000210000000000068d5f0065e8fcd5abe008729f9a80000000000116af8032f45f4ad5f004394be9400000000000880000000000240000000000086e010085bc8015c020d06e9576b8049a0d439f56dd9341a887ca000000000004c00000000001100000000000317008042de36eae010683749e55c044d06a1bb6b6f09a0d443dd0000000000026000000000008800000000001880000000000446af8042de308ad5f0683752575abe4d06a1c8680000000000120000000000042d5f0085bd00f5abe0d06ea1deb57c9a0d432e50000000000024000000000008400000000001a000000000006300000000001c400000000006040000000001320000000000393 = true := by decide +kernel

def regionAt268 : Tile := ⟨40,124,185,44,76,139,199,54⟩
theorem checkMerge268 : combined regionAt268 regionAt266 regionAt267 2 = true := by decide +kernel

def regionAt269 : Tile := ⟨77,124,185,44,113,139,199,54⟩
theorem checkRegion269 : fitTree tabLedger 10 regionAt269 0xec51aee685dd5d1635dcd137280000000000130000000000000ec52dce2c5b1400000000000a3a2cb738b27a5000000000002600000000000c9d602b9528bbaba10572a526e500000000000260000000000001d600558a0b62bac00929816c500000000000220000000000091d083594c9c2eba140ab14419573e012530832a0000000000044000000000012000000000003300000000000c40000000000205d8c35dcd1782ba306bb9a20050000000000026ec61aee68e155d1835dcd0dba80000000000130000000000048ec6071060b455d7a0bdc5168a800000000001174616e716309a000000000004dd8c0e20c0896baf417b8a112d0000000000022e8c2dce2c4a34000000000009800000000003400000000000c4eb1012c8cbc15d6203d5197828000000000011742809646400ae7c01ea8c8014000000000008800000000002375880964670aaeb101ea8ce154000000000008ba1404b231b7573e80f54636ea000000000004400000000001180000000000447588156285a2aeb1024a60b454000000000008ba140ab14184d73e012530309a0000000000044000000000011bac40ab14112d758812530225a0000000000045d0c0558a0946b9f409298128d0000000000022000000000008c000000000022000000000008200000000002020000000000691c9a35dcd24a6b934b738b26e56d516e71658aa000000000004c00000000001138d8572a52c556cb8ae54a9dba000000000004dc6c3594c9372b65c6b2992c5500000000000260000000000088000000000020b9386bb9a55d56d50d7734607a000000000004dc9c5b9c595dab6a8b738b55d500000000000260000000000089c6e2b9528c22b8dc572a5403d0000000000028d9715ca94c0f4000000000009b8dc0ab142005713812530400a0000000000045c6e3594c8dba80000000000146cb8d6532308ad981aca6500f400000000000a000000000002300000000000a4000000000020400000000006200000000001330000000000000ec6583020de75d7a64dbf9bce80000000000117462c18103bbae8c326dfc777400000000000880000000000237632c18105f5aebd326dfcbeb4000000000008ba3160c080ebd7461936fe1d7a000000000004400000000001180000000000440000000000000ec62e6fd87e75d7a365b80fce80000000000117469737ec6f4ae8d1b2dc0de94000000000008800000000002300000000000880000000000149d62135859bcebac42129325ad00000000000000000000000048000000000010ba1426b0b1ddd73e13551c3bba0000000000044000000000011bac426b0b2fad75893551c5f5a0000000000045d0c13585875eb9f49aa8e0ebd0000000000022000000000008c000000000022000000000000075eb4c5f83f3aeb1128a283b5400000000000000000000000120000000000042e86698bf0de95cfa2514519e6b9f528a82219d00000000000240000000000084000000000019800000000006400000000000e400000000004040000000000ea39347838027a56d50f07004dca000000000004c00000000000000000000000120000000000000e3609ac2d0655c4c4d54720ca80000000000110000000000048d97316a3c9b94000000000009800000000000000000000000240000000000145c9c3c1c00c26b93878380128d0000000000028daa1e0e00aed4000000000009b938b9bf61ddd7270d96e03bba0000000000045c9cbd9b8875e80000000000146d52f66e2309adab5ecdc44a3400000000000a000000000002300000000000a4e3709ac2c6135c4e4d5470c26800000000001171b84d616251ae2726aa384a3400000000000880000000000246cb98b51e400ad98316a3c6dd400000000000a000000000002371bb4c5f83bbae270f6a0c7774000000000008b8dda62fc0ebd71387b5061d7a0000000000044000000000012365da62fc184d6c207b506309a0000000000045b30d317e0946b6103da83128d00000000000220000000000090000000000021800000000008200000000001c200000000005900000000000f180000000003c2 = true := by decide +kernel

def regionAt270 : Tile := ⟨40,124,185,44,113,139,199,54⟩
theorem checkMerge270 : combined regionAt270 regionAt268 regionAt269 1 = true := by decide +kernel

def regionAt271 : Tile := ⟨40,112,185,44,113,139,199,54⟩
theorem checkMerge271 : combined regionAt271 regionAt265 regionAt270 2 = true := by decide +kernel

def regionAt272 : Tile := ⟨40,112,200,44,113,123,214,54⟩
theorem checkRegion272 : fitTree tabLedger 1 regionAt272 0x0 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0274 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt274 : Tile := ⟨77,124,200,44,113,139,214,54⟩
theorem checkRegion274 : fitTree tabLedger 11 regionAt274 0x7c3813856302af7f00ce64605400000000000880000000000247b10d7734387af620270ac78d5eba019cc8f1a8000000000011000000000004800000000000cc00000000000000000000000120000000000000f7f012c8c6055ef203d518c0a80000000000110000000000048f5815ca9470f5eb0025918f1abd6007aa31e35000000000002200000000000900000000000198000000000000000000000002400000000001c5f0e142199442be1cf2c2a13ed0000000000024f7f1bae80a215efec55cc09f680000000000120000000000042f620a10cc56b5ec4796150c0680000000000127af0dd7402b5af5e62ae60603400000000000900000000000210000000000086f870270ac86b5f00019cc90d680000000000117b1813856194af5e00ce64329400000000000880000000000230000000000088f8705d084b29400000000000000000000000127c384f724594a000000000000000000000000900000000000217b102e8422b7a00000000000000000000000093d7827b9215bd0000000000000000000000004800000000001080000000000437c382e842629af8758705c7f140000000000093e1c27b92314d7c39e17123f8a0000000000048000000000010bd8c174210ae57b1ac382e188a0000000000049ebc13dc90572bd78f0b890c450000000000024000000000008400000000002180000000000840000000000204f7f012c8c59f5ef203d518b3e80000000000117ac8eb6522b5af59628c8860340000000000093d64752a915ad7aca01544301a000000000004800000000001080000000000437c0009646435af7a01ea8c86b4000000000008bd6404b230ca57ac80f546194a000000000004400000000001180000000000447bf883638594a00000000000000000000000093de44aa9e2ca500000000000000000000000048000000000010bd6441b1c15bd00000000000000000000000049eb22554f0ade800000000000000000000000240000000000084000000000021be000ab140be57bd01253017ca0000000000045eb220d8e0572bd640ab130c450000000000024f5912aa782b95eb2b094b862280000000000120000000000042000000000010c00000000003200000000000e200000000003020000000000d11e7235dcd1192bce809c2b17957998067322f2a00000000000440000000000123bf06bb9a1d2d77e0138562cdaef500ce6459b4000000000008800000000002400000000000660000000000001e740e20c0f1abccc17b8a1e35000000000002200000000000900000000000003bf01c418179577a82f7142f2a0000000000044000000000012000000000003300000000000c4f2915ca948c95e52025918bcabca407aa3179500000000000220000000000091dde2b9528e96bbc004b23166d77800f5462cda000000000004400000000001200000000000330000000000000f2902ac5078d5e520494c0f1a800000000001100000000000480000000000001de00558a0bcabbc00929817950000000000022000000000009000000000001980000000000620000000000182f3a0270ac6555e66019cc8caa800000000001179d8138561c4af3400ce643894000000000008800000000002477e813856401aef500ce648034000000000008bbf409c2b112577a806732224a0000000000044000000000012000000000004379d02e8422b5af3a58705c60340000000000093ccc27b9215ad7999e1712301a0000000000048000000000010bcec1c4180ca579a02f714194a00000000000440000000000123bf41c418195577a82f71432aa0000000000045dfa0e20c0712bbd417b8a0e250000000000022000000000009000000000002180000000000a279480964632aaf291d4aa4a1d5e52805510bce80000000000120000000000042f2a012c8c3895e5403d51871280000000000110000000000048ef0012c8c8035de003d5190068000000000011778009646224aef001ea8c449400000000000880000000000240000000000086f29106c7056b5e52055898c06800000000001279489553c2b5af2a584a5c64b5e12b094b8b028000000000013000000000004400000000000c5e540558a0652bca84aa9e1d357952c252e1bea0000000000048000000000010800000000003477801562832aaef012aa78a1d5de0b094b8bce80000000000120000000000042ef002ac503895de00494c071280000000000110000000000048000000000014c00000000006900000000001610000000000508000000000100c000000000000000000000000000000000000000000000000001e94166080d3a800000000001300000000000000000000000049ebc11dc28f5280000000000000000000000024000000000008400000000002980000000000640000000000000000000000004800000000000000000000000007ac85c6203d4a00000000000000000000000093d64212931ea500000000000000000000000048000000000010800000000004300000000000a80000000000000000000000009000000000007100000000001e800000000000000000000000003cec2cc100ae579d88d80e188a0000000000049e6811dc28572bcd036b7e0c45000000000002400000000000840000000000223bf42cc1015ad00000000000000000000000049dea11dc28ad6800000000000000000000000240000000000085dfab06040652bbd4c9b7f0ca500000000000220000000000090000000000031800000000000000000000000240000000000001e54171880572bca8c930a0c450000000000024f2a084a4c2b95e54195468622800000000001200000000000420000000000111de0171880ad680000000000000000000000024ef0084a4c56b400000000000000000000000120000000000042ef10b8c4074d5de26498506fa80000000000127788425263a6aef10caa3437d400000000000900000000000210000000000088000000000020c000000000000000000000001200000000001c200000000006900000000000d980000000002b2 = true := by decide +kernel

def regionAt275 : Tile := ⟨40,124,200,44,113,139,214,54⟩
theorem checkMerge275 : combined regionAt275 regionAt273 regionAt274 1 = true := by decide +kernel

def regionAt276 : Tile := ⟨40,112,200,44,113,139,214,54⟩
theorem checkMerge276 : combined regionAt276 regionAt272 regionAt275 2 = true := by decide +kernel

def regionAt277 : Tile := ⟨40,112,185,44,113,139,214,54⟩
theorem checkMerge277 : combined regionAt277 regionAt271 regionAt276 3 = true := by decide +kernel

def regionAt278 : Tile := ⟨40,112,185,55,113,139,214,65⟩
theorem checkRegion278 : fitTree tabLedger 11 regionAt278 0x1df635dcd191e8000000000013000000000000000000000000480000000000003bbc572a5323d00000000000260000000000000000000000009000000000003100000000000c800000000001cc0000000000000000000000012000000000000000000000000000000000000003ba42a1d9323d0000000000026000000000000000000000000900000000000000000000000000ee413239c9bd400000000000a00000000000230000000000000000000000004800000000002080000000000740000000000106000000000000000000000000900000000000a1000000000000000000000000480000000000003b106bb9a231500000000000000000000000049d5e2b952918a80000000000000000000000024000000000008400000000002200000000000007260d773469cae4c2dce2d0f1400000000000938d4572a534e50000000000000d961aca643854000000000009800000000002200000000000620000000000150000000000031800000000000000000000000240000000000001d48150ec918a800000000000000000000000240000000000001d3a264739c8eb9bc4c8e734fd0000000000026000000000009000000000000000000000000120000000000082000000000019000000000000038942a1d934e50000000000000d82570730385400000000000980000000000227000991ce1c2ad5d13239cef5400000000000980000000000006ae96d1ac1c2a000000000004c000000000011000000000004100000000000e8000000000020c00000000000000000000000120000000000202000000000000000000000000900000000001d3 = true := by decide +kernel

def regionAt279 : Tile := ⟨40,112,185,44,113,139,214,65⟩
theorem checkMerge279 : combined regionAt279 regionAt277 regionAt278 4 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0284 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt284 : Tile := ⟨40,152,200,44,113,167,214,54⟩
theorem checkRegion284 : fitTree tabLedger 10 regionAt284 0x3e184e3f838257bf06b5e0704a0000000000044000000000000000000000001479909c7f050baf280d6bc0a1740000000000088000000000000000000000002800000000000cdf0c189f40de2be181f3d8322d0000000000024f7e120b8c6f15efc25d6a991680000000000120000000000042f860c4fa07db5f0e189f40b86bd78313e817e500000000000260000000000091f0e0f9ec0d8abd741f3d81bcd0000000000026f8707cf60c435ebc0f9ec0982800000000001300000000000480000000000109efc241718fb6bdfc482e3170d7ac8905c62fca000000000004c0000000000123dfc4bad51b157ac0975aa379a000000000004defe25d6a9886bd644bad5130500000000000260000000000090000000000021000000000007100000000001c8f320c4fa14935e640f9ec1d7680000000000127940905c6a49af2812eb54ebb400000000000900000000000217998627d0530aef50c4fa0d374000000000009bccc1f3d81d2577a83e7b0530a000000000004c0000000000113ca4482e329857780905c669ba000000000004de5225d6a9186bca44bad517e50000000000028ef012eb54a614000000000009800000000003200000000000a2000000000025000000000006980000000001f27ba07143a704a00019c568c635edc6c0a4a14a80000000000120000000000042000000000000000000000000a3c8038a1d285d0000000000000f113605250074000000000009000000000002100000000000000000000000050000000000021bdd058a0e1bc57ba0cc404645a0000000000049edc18c9b8de2bdb819125384d7a703224a50da000000000004c00000000001100000000000317ba8b141c3edaf751628385c35ea82c5070bf280000000000130000000000048f751988086c55ea6331010de680000000000137ba8cc404621af541988084c1400000000000980000000000240000000000084f6f0c64dc5db40009b4d811868000da935230d0000000000022000000000008c0009b4d80b868000da935170d00000000000220004da6c05f95e946d49a8bf2800000000001100000000000460000000000110000718d28d8a8000769231b15000000000002200038c6946f35e943b4918de68000000000011000000000004600038c694c435ed43b491988680000000000117a79c634a260af4a1da48c4c1400000000000880000000000230000000000088000000000020800000000007880000000001647900b141ca49af20198808ebb40000000000093c4831937383576f86326e6bea000000000004de320c892973ebb9019125383500000000000260000000000088000000000020bc8458a0e1b0500000000000000000000000051dd42c5071a6e80000000000137908cc404461af221988085f9400000000000a3ba8662021b057750cc4043fea0000000000050000000000011800000000004278906326e360a000000000000000000000000a3b8031937375500000000000000000000000050000000000011bc64e31a5230d7890ed246461a0000000000045e34718d28bf2bc4c7692317e500000000000220000000000091dca718d28d82bb80769231b050000000000022ee538c6947fd5dc03b4918ffa80000000000110000000000048000000000010c00000000004100000000000c10000000000268000000000064c0000000001a100000000003c1 = true := by decide +kernel

def regionAt285 : Tile := ⟨40,140,200,44,113,167,214,54⟩
theorem checkMerge285 : combined regionAt285 regionAt283 regionAt284 2 = true := by decide +kernel

def regionAt286 : Tile := ⟨40,140,185,44,113,167,214,54⟩
theorem checkMerge286 : combined regionAt286 regionAt280 regionAt285 3 = true := by decide +kernel

def regionAt287 : Tile := ⟨40,140,185,55,113,167,214,65⟩
theorem checkRegion287 : fitTree tabLedger 10 regionAt287 0x3e10182f1402500009c7f041ba0000d6bc0837400000000000880000000000247980305e2802af31138fe0a8b40001ad7815168000000000011000000000004800000000000cc000651eca93a8000242d652750000000000022f85328f644cd5efa1216b099a80000000000110000000000048000328f64eef40001216b1dde80000000000117989947b28bdaf27090b5917b40000000000088000000000024000000000008600000000002080001c50ea01280002314a402500000000000220000e28748374000118a5106e800000000001100000000000480000e28750054000118a5200a800000000001100007143a545af1008c528a8b40000000000088000000000024000000000008600009680d49d40001f893293a800000000001100004b406266a0000c64dd42940000c892a0c28000000000012000000000004200000000000d000012d019dde80003f1263bbd0000000000022f1f09680d17b400018c9b9f9280001912517050000000000024000000000008400000000001a000000000005300000000001440000000000484000405de0b5e80005c2bf16bd000000000002200000000000000000000000093e14133cb2c657c281b776660a0000000000048000089659632bdf40c2be330500000000000240000000000085f0a14dd509d2bdf403aaf13a5000000000002200000000000880000000000323ce080bbc108d0000b857e211a000000000004400000000000000000000000127988267964f0af38036eed18740000000000093c9c112cb278579401857c8c3a0000000000048000000000010bce429baa323d77d85375465da000000000004de5001d578e0e8000000000011000000000006400000000001d000000000005180000a1ee16bd0000682142d7a000000000004400000000000000000000000120000363ee58ca0000927b4cc1400000000000900000f9182c657b700c212660a0000000000048000000000010bdd0009e413a50000000000000f6e00a3e08bb400000000000a0000000000021000000000006400000000001d0000050f70846bc5c3410a108d0000000000022000000000000000000000000900001b1f727857900493da8c3a0000000000049e3007c8c13c2bc600610932ed77200c21292ea000000000004c00000000001100000000000317900013c8383af1800a3e0c8f5dc80147c19768000000000013000000000004200000000000c800000000004200000000000b300000000002a20000000000a09d740c178a8febae84e3f818f500006b5e031ea0000000000044000000000012392c182f140057258305e21f4a0000000000050000000000011bae815ad713d575d9947b2311aeaf090b586234000000000008800000000002472582b5ae71cae4c328f64b675c6a1216b16ce8000000000011000000000004800000000000cc000000000031000038a1d51fd000046294a3fa00000000000440001c50e8c7aba582314a18f5000000000002200000000000900001c50ea00280002314a400500000000000220000e28743e95bfe118a507d280000000000110000000000048000000000010c00012d0189ea80003f12613d50000000000022ea409680c6235d381f8930c468000000000011000000000004800009680ce395bfc1f8931c72800000000001170a04b4065b3adff0fc498b674000000000008800000000002400000000000860000000000208000000000080bb0c80bbc277d7570b857e4efa0000000000045d8614dd51a7a800003aaf34f500000000000220000000000089d88405de0d16babc5c2bf1a2d0000000000022ec40a6ea91cd5d5e01d57a39a800000000001100000000000440000000000111c96405de20aab8d05c2bf41550000000000022e4b0a6ea8bbd5c6801d57977a80000000000110000000000044e4c202ef0f855c6a2e15f9f0a8000000000011726053754a0fae3500eabd41f400000000000880000000000220000000000088000000000020c000050f713beba703410a277d0000000000022000002790d3d40000147c1a7a80000000000110000000000044ea40287b868b5d3807c8c238aba70061092dc500000000000240000000000085d48004f2239aba70028f84a7d74e8051f02bfa0000000000050000000000010800000000003200000000000c8e130287b90555bfe1a08520aa80000000000110000013c85deadff00a3e0bbd4000000000008800000000002270a0143dc7c2adff03e4612f95bfe030849af680000000000120000000000042e1400279141f5c000147c1deab574028f850750000000000026000000000008400000000001900000000000640000000000146000000000050400000000012100000000003f3 = true := by decide +kernel

def regionAt288 : Tile := ⟨40,140,185,44,113,167,214,65⟩
theorem checkMerge288 : combined regionAt288 regionAt286 regionAt287 4 = true := by decide +kernel

def regionAt289 : Tile := ⟨40,112,185,44,113,167,214,65⟩
theorem checkMerge289 : combined regionAt289 regionAt279 regionAt288 2 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0296 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt296 : Tile := ⟨40,140,230,44,113,167,243,54⟩
theorem checkRegion296 : fitTree tabLedger 11 regionAt296 0x4e3f8347500006b5e068ea000000000004609e271fc0dc2800035af01b850000000000022000000000008c00033604a3528000e23f73c45000000000002400022cc011a94000981779e228000000000012000000000004305019b0245ff60a0711fb90ca8000e23f7220d00000000000280000000000088000459800bfe8001302ef11f50000000000024000000000008400000000002980000000000940000627d0b89a00007cf614d340000000000090000242d61ad500000000000220000c4fa10c140000f9ec109a80000000000120000905c6860a00012eb5484d4000000000009000000000002100000000000860000c4fa0bf740000f9ec0a6e80000000000120000905c65fba00012eb54537400000000000900000000000218280627d03d0b0500c4fa0c95400000000000a00001f3d8315581983e7b0317a000000000004e0a00f9ec07c28000000000014000000000006504a120b8c93b609425d6a989a80004bad50f85000000000002800000000000880000000000188000000000083000000000018800000000004c80001c50e9a3a80002314a347500000000000220000e28746e14000338ad2ef28000d814954b500000000000240000000000084000000000019800038a1d18b50000ce2b48d4a000360524f114000000000009000000000002100013c44c2ffa0004c687047d400000000000940f46715a17fd0001b0292432a000360524883400000000000a00000000000220000000000062000000000014c000000000042000025a031ad500006326eb89a0000644954d3400000000000900000000000210000b141c860a00019880884d4000000000009000031937430500003224a426a000000000004800000000001080000000000430000b141c5fba00019880853740000000000090000319372fdd00003224a29ba0000000000048000000000010800058a0e24ed0000cc4042b9a000000000004a07a18c9b8f4280003193732550000000000028000064494c5540000c8928c5e800000000001300003224a1f0a0000000000050000000000019000000000005100000000000e600000000002d000000000009100000000001f10000267968dca000036eecc7140000000000090000112cb46e500001857c638a00000000000480000000000108000000000000000000000002504f04cf2c7cf400006ddd9cc6c0dc0dbbb27f500000000000260000000000088000089658f9ec1280c2be2f3d00000000000240000000000084000000000000000000000001200000000000c706e04cf2c6eb60e406ddd966280000dbbb0e5500000000000280000000000088000089658dd680000c2be27550000000000024000000000008400000000000041cc29baa1055000000000002800000eabc7ad400000000000880000000000320000267962a9a0001c11946a1400023de50d428000000000011000000000004600004cf2c76b6066099e5905a80000000000130000000000049050036eecc59400029228134a80001ebba26950000000000022000000000008e0a206ddd9a468000524500a7d00003d77414fa0000000000044000000000011800000000003400000000000c4000044b2c553605e089658d428000000000013825822596427a00000000000500000615f18b2c0bc0c2be2695000000000002704b030af8341400000000000a000000000003200000000000c30500a6ea853b607002e1e1e4680000f3a93c8d0000000000022000000000008e0a214dd50e7e800005c3c0ba500001e752174a0000000000044000000000011800000000003400000755e29da0000e0cc0f2340000a9571e468000000000011000000000004600000eabc73f606001d5785d280000000000130000000000048000000000014400000000005900000000001c3000000000048800006c7dd1b94000124f698e2800000000001200001f2308dca000018424c7140000000000090000000000021000000000000000000000000480000d8fb8f9e8000249ed2f3d000000000002400003e4607cf4000030849cc680000610927f50000000000026000000000008800000000001880000000000000000000000024000000000018c0000d8fb8dd68000249ed2755000000000002400003e4606eb40000308493aa800000000001200000000000420000027907ad40000147c0f5a8000000000011000000000004504206c7dc80d6084124f696aa8000249ed0d050000000000028000000000008800007c8c0aa6c0980f9181a85000000000002703e03e46084f400000000000a000006109316500006a3264d2a00004a41c9a54000000000008800000000002300000c212691a00001842429f4000000000009800000000002400000000000a40000000000206086004f20ba28000009e40dfd000000000002800000a3e053b40000e8c39e468000050f63c8d0000000000022000000000008c0000147c0e7ec09c028f80ba5000000000002600000000000900000000000288000000000072000000000024600000000006100000000001188000000000522 = true := by decide +kernel

def regionAt297 : Tile := ⟨40,140,215,44,113,167,243,54⟩
theorem checkMerge297 : combined regionAt297 regionAt295 regionAt296 3 = true := by decide +kernel

def regionAt298 : Tile := ⟨40,140,215,55,113,167,243,65⟩
theorem checkRegion298 : fitTree tabLedger 9 regionAt298 0x60bc4c674000271fc33aa800035af067550000000000022000138fe17f940001ad782ff28000000000011000000000004600000000001100000ad6ba596800015ad725c50000000000026000328f6581540001216b302a80000000000110001947b2938a000090b592714000000000008800000000002300000000000880000000000188000034a5af2280000694b4c3d00000000000260000e28759d54000118a533aa800000000001100007143abfca00008c5297f940000000000088000000000023000000000008800002c49d2cb40000589392e2800000000001300004b406c0aa0000fc4998154000000000008800025a0349c500007e24c938a0000000000044000000000011800000000004400000000000c40000000000304000000000000000080bbc4e350000b857e9c6a00000000000440000000000000000000000012827901778536a000170afca6d40000000000088000000000000000000000002400000000000cc00000000003200000000000000000143dc9c6a0000d042938d4000000000008800000000000000000000000240000287b8a6d40001a08514da800000000001100000000000000000000000048000000000019800000000006400000000000e200000000003880000c1789b0680004e3f8547500006b5e0a8ea00000000000440000000000120000182f10f6500009c7f06eca0000d6bc0dd9400000000000880000000000240000000000067012056b5c4614000651ec8b8e8000242d6171d00000000000220000000000090000651ecaed28000242d65da50000000000022fd3328f6481f5f981216b103e80000000000110000000000048000000000010c00000000003900000694b360d00007143aa8ea00008c52951d4000000000008800000000002400007143a1eca00008c5283d94000000000008800038a1d37650000462946eca0000000000044000000000012000000000004300004b406230a0000fc4984614000000000008800025a03171d00007e24c2e3a0000000000044000000000012000025a035da500007e24cbb4a000000000004400012d01903e800031937599500003224a9b1a0000000000048000000000010800000000003400000000000a600000000002480000000000808000000000000000026796a27a000036eed0c5400000000000940305c2bf1bed0000000000022000000000000000000000000900000000000440001017787f0a000170afcfe140000000000088000000000000000000000002400004cf2c6475fa806ddd93828000000000012000022596323a000030af89c1400000000000900000000000210000000000000000000000004800000000002a000000000008300000000000000000287b86fb400007c8c289e800006109431500000000000240000000000084000000000000000000000001200000000000880000287b8fe140001a0851fc28000000000011000000000000000000000000480000d8fb8c8e8000249ed2705000000000002400003e46064740000308493828000000000012000000000004200000000000000000000000090000000000054000000000010600000000003440000000000d10000000000373 = true := by decide +kernel

def regionAt299 : Tile := ⟨40,140,215,44,113,167,243,65⟩
theorem checkMerge299 : combined regionAt299 regionAt297 regionAt298 4 = true := by decide +kernel

def regionAt300 : Tile := ⟨40,112,215,44,113,167,243,65⟩
theorem checkMerge300 : combined regionAt300 regionAt290 regionAt299 2 = true := by decide +kernel

def regionAt301 : Tile := ⟨40,112,185,44,113,167,243,65⟩
theorem checkMerge301 : combined regionAt301 regionAt289 regionAt300 3 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0254 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt254 : Tile := ⟨40,112,171,44,113,139,184,54⟩
theorem checkRegion254 : fitTree tabLedger 13 regionAt254 0x3411a6b8c64bd6760ae54a94aacec1aca6556b400000000000900000000000215f334d7187e2abbc43ca68fc54000000000008800000000002368234d718a48aced15ca953ad59da3594cac92b3b46b2995d5d00000000000280000000000088000000000018af99a6b8c64ad5de21e534c95a000000000004400000000001180000000000646820f0700548ad045ecdc53bf400000000000933b0c5a8f2a450000000000000c7043aa109b5400000000000980000000000220000000000062be60dcdc9b4d577862d47a762af450ea845b3500000000000240000000000084000000000019b414783805765682af66e2b6ead055ecdc5a3d400000000000a000000000002267698b51e574aced316a3cf8b400000000000a33b50ea8443d563821d508327a000000000004d9da8754224beb1c50ea8432dd0000000000026000000000009000000000002100000000000615f306e6e4d5fabbd316a3d9b157a48754218828000000000012000000000004200000000000cc000000000062000000000014266c0543b294aacd8570731651589cae0e6318280000000000130000000000044cae13239ca8f5878264739c0e800000000001365716d1ac8e4acae0085bd75d595c0006aaeba80000000000110000000000048c3c2da35935558785b46b0f82800000000001400000000000460000000000148000000000038aea4331cd3f155c98991ce52eab932da3591c156425b46b2ac68000000000013000000000004400000000000c4000000000021b3642a1d945dd66c8543b2776a00000000000519b2ae0e626b2b1395c1cc57350000000000026cd95707311c7589eae0e62a2680000000000130000000000048000000000010995c264738ac6b0f04c8e72dad0000000000026caf0065e95cb595e00872ab96800000000001161e8032f4c2aac2f004395855400000000000880000000000230000000000088cae0085bd359595c0006aa6b2800000000001161e0042deae6ac2f0003555cd400000000000880000000000236578042de8e3acaf0003551c74000000000008b0f40216f544d6178001aaa89a0000000000044000000000011800000000004400000000001040000000000385754150ecb16eaea95c1cc45bd0000000000024b9413239c7b5572826473ab7eac884c8e764a5000000000002600000000000917285b46b2496ac84b68d65b150000000000026b942da358e4156445b46b291a800000000001300000000000480000000000108000000000038800000000009300000000003a8cd8242708f8f589c484e1284680000000000130000000000000c4e3a46e89b5400000000000980000000000226570bc18e497acae010595303595c41c63260680000000000110000000000048c3c17831cb395878020b2aadeb0b8838c655bd0000000000022000000000009000000000001980000000000000000000000000c3c066558f43585c4185c1e868000000000011000000000004800000000000cc00000000002100000000000a15d49213849d8aba93a46e97e15686748dd326a80000000000130000000000044b9317831c52156422f0639cea80000000000130000000000000b940665597df57084185c2fbe8000000000011000000000004800000000000016640ccab318aac84830b86315000000000002200000000000900000000000198000000000062000000000010200000000002cd9b2484e11676b138909c2402d0000000000026cd92427089e3589e484e11e8280000000000130000000000048cd913e8690f5598a24cdca1ea80000000000116271d2374327a000000000004d9b427d0d24beb318499b9497d0000000000022c4f3a46e8cb74000000000009800000000003400000000000c4cae010594b3b595c41c631676800000000001161e8082ca805ac2f20e31900b400000000000880000000000236578082ca4f1acaf20e3189e34000000000008b0f4041653d0561790718c7a0a000000000004400000000001180000000000446628332ac87aacae034300f45595c0c45b92ca80000000000120000000000042c3d06655864f585e0686024b6b0bc188b739e500000000000240000000000084000000000019b31819956497d65781a1807eaacaf0622dcc174000000000009000000000002161e8332ac65bac2f0343012a1585e0c45b9fa68000000000012000000000004200000000000cc00000000003200000000000c20000000000282baa2427095115754484e12a1e80000000000145d51d2374a4dab433a46e96cb4000000000009aea8e91ba2585000000000002800000000000c9728020b2b186ae10838c6630d0000000000022b2117831ceb34000000000009ae5004165617d5c290718cc2fa00000000000456442f06396da80000000000130000000000068b9406655949b57084185c293680000000000115990332acb65ab2120c2e16cb400000000000880000000000235ca8332aca4cab8520c2e14994000000000008accc19956592d591106170b25a0000000000044000000000011800000000004400000000001040000000000384000000000099800000000031400000000009440000000001d4400000000000000000000000006828d56c69e2a000000000005000000000000000000000000120000000000000ced33e9e0a9558e267d3c20c68000000000013000000000004800000000000000000000000090000000000041000000000000000000000000497ce355b1b592af9c9035754650000000000024bd233e9e100d57a467d3c2ae680000000000140000000000000bd247e9a8641400000000000a000000000002200000000000820000000000000000000000009000000000007300000000001e8000000000000000000000000033685420c2a5566308136054aa000000000004589e2a10620c6b13c409b0418d0000000000022000000000008c00000000002200000000000000000000000024000000000000198c138a2952ab2bc3a0b0129500000000000000000000000048000000000010b0f427145418d617874160609ac3d3e429cf0157f07c853a4168000000000013000000000004400000000000c400000000002180000000000740000000000000000000000004800000000004880000000000000000000000024baa2d46c47dd56865a8d89f9e80000000000135d516a36259eab442d46c5183400000000000980000000000240000000000000bab560698c655688ac0d30a8a8000000000013000000000004800000000000c9728138a28fbaae501b8a81f750000000000022b3209c514fcf56420dc541f9e80000000000110000000000046b9509c514b3d572a0dc54167a800000000001159984e28a8c1ab2206e2a1183400000000000880000000000230000000000088000000000000172a1b09998caae54628a0404500000000000000000000000048000000000010accc36133151559104112e2a2a0000000000044000000000011800000000005400000000000c40000000000384000000000000000000000001200000000002c600000000009900000000001388000000000372 = true := by decide +kernel

def regionAt255 : Tile := ⟨40,112,156,44,113,139,184,54⟩
theorem checkMerge255 : combined regionAt255 regionAt253 regionAt254 3 = true := by decide +kernel

def regionAt256 : Tile := ⟨40,112,156,55,113,139,184,65⟩
theorem checkRegion256 : fitTree tabLedger 11 regionAt256 0x340da6b8c4ebd675a1e5349d7a00000000000457c8d35c613b6aeed0f29a276d0000000000022000000000008da06d35c61c7eb3ad0f29a38fd0000000000022be569ae313a557768794d274a80000000000110000000000046000000000011000000000000000000000000005f286e6e4643abd00e6a14c8740000000000088000000000023000000000006800000000001099ae198e6a75eb2b04c8e7591500000000000000000000000048000000000010aea0331cd276d5c90861ae4eda0000000000044000000000011b35c2a1d91bbd66bab839894da000000000004995a264738dde800000000000065696d1ac9ddac3c2da3594214000000000009800000000002400000000000640000000000105750198e6a74aae484c8e74a4d5c916d1ac55ba00000000000480000000000108000000000033000000000012800000000000000000000000002ea0909c2591d000000000000000000000000480000000000002e4c5e0c71c1500000000000280000000000000000000000009000000000003100000000000a6000000000019000000000003900000000001510000000000000000000000004959c22d4da522ab3c45a9b1a2500000000000289d9116a6d33f4000000000009800000000000056786e6e4922aab90e6a152454000000000008800000000002400000000000009da23ca18b11400000000000a000000000002300000000000a4aa70cc73529155042186ba522800000000001155386639a344aa8210c35c689400000000000880000000000244d206639aaafa99010c35d55f4000000000008a694331cd47fd4c88861ae8ffa000000000004400000000001200000000000430000000000000aa70a46ed24555042f063a13e80000000000000000000000024000000000008400000000001a00000000000004d2852376588a99117831d63d40000000000000000000000012000000000004200000000000d00000000000218000000000082000000000020200000000000000000000000090000000000193 = true := by decide +kernel

def regionAt257 : Tile := ⟨40,112,156,44,113,139,184,65⟩
theorem checkMerge257 : combined regionAt257 regionAt255 regionAt256 4 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0258 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt258 : Tile := ⟨40,140,156,44,113,167,184,65⟩
theorem checkRegion258 : fitTree tabLedger 12 regionAt258 0xd01060bc533d5a040c1789b46800000000001468102b5ae61fabcf056b5c1b14000000000009b40c15ad753fd5e802b5aec8fa000000000004c000000000012000000000004266100d296630aba701a52d0e74000000000009b30c38a1d668d656046294cd1a0000000000045750034a595ca8000000000013000000000006800009680cc3f59581f893187e800000000001100004b4060d8ab910fc4981b14000000000008800000000002366184b406a7facac0fc4994ff4000000000008aea025a03647d5c907e24cc8fa0000000000044000000000011800000000004400000000001040000000000345a04949601e72b40db22b0101d0000000000024be44a4b017cf57c8d9158344a80000000000120000000000046d03202ef063f59d62e15f8c7e8000000000011681853754899aceb00eabd133400000000000880000000000225f2a52580947abe56c8ac16bf4000000000009000000000002300000000000c8cc30287b8f3959581a0851e7280000000000110000013c8203acac00a3e0407400000000000880000000000225d40143dcbe7ab920d04297cf4000000000008aea0009e468955c90051f0d12a000000000004400000000001100000000000436618143dc31facac0d042863f4000000000008b30c009e444cd6560051f0899a00000000000440000000000112ea00a1ee4a3d5c9068214947a0000000000045750004f22d7eae48028f85afd0000000000022000000000008800000000002180000000000840000000000202000000000068959a0c178ae7aab3415ad71ab50000000000024a9401a52c9035346034a59a5e800000000001354a01624e79aaa9502c49ca5b400000000000a26900b12744ad4d201624e91fa0000000000050000000000011800000000004200000000000c2ace0e4ac584d559e1c958ae8a80000000000144ec872562b9fa000000000004d528050f7354aaa043410a6a950000000000022a9542e3e4b6540000000000092a540a1ee6485541068214c90a000000000004552a004f23556aa08028f86aad000000000002200000000000880000000000222690e790b073d4d22171f284da0000000000049348050f7366aa6403410a6cd500000000000229a542e3e4a134000000000009000000000003400000000000a6000000000030400000000007900000000001730000000000000d03056b5d04f57a00ad6bb096800000000001368202b5ae42da000000000000000000000000980000000000240000000000084000000000000198812d01a09eb2b43f126413d0000000000022ba909680d84b57261f893309680000000000110000000000046cc409680c85b400000000000032b8191253aad00000000000240000000000084000000000000000000000001300000000000880000000000208000000000048b41080bbc5d3d6760b857eba7a0000000000045a0814dd53176b3b003aaf62ed000000000002200000000000897ca949601ba6af99b22b04e8d0000000000024000000000008da08405de3356b3b05c2bf66ad0000000000022d040a6ea8eb159d801d579d6280000000000110000000000044be64a4b0150157ccd91582c7e800000000001200000000000460000000000191988050f72e9eb2b40f918541d65680c212775a0000000000048000000000010b310009e462ed6568051f09a6ac3c00a3e150b400000000000980000000000210000000000064ba90287b8dd357261a0851ba680000000000115d48013c89d1ab9300a3e13a3400000000000880000000000220000000000086cc406c7ddab1598a124f6ad86800000000001265701f230a09acae03e460ead400000000000a32b8061092f9565700c2129a4ac3d0184256c1400000000000980000000000240000000000064000000000014598a004f21d62b2b8028f8492561e0051f0a45a000000000004d95c0147c13bab0f4028f83f1d0000000000026000000000009000000000002080000000000525d48143dca80ab9303e4616bb5726030849e6e80000000000120000000000042ba900279163f57280147c282aae50028f8427500000000000280000000000084000000000019000000000006300000000002480000000000704000000000141000000000000056782b5af044a9c7056b5e223400000000000980000000000220000000000000a9502c49cb9b400000000000000000000000144d281624eb1aa000000000000000000000000a00000000000230000000000084000000000014559e1c958b552ab40392b16f2500000000000289da0e4ac5c534000000000009aa580a1ee6695541868214cd2a000000000004552c004f23686aa0c028f86d0d0000000000022000000000008952c050f72f92aa0c3410a5f250000000000022a9600279192355060147c324680000000000110000000000044000000000011134a050f7389ea6443410a713d00000000000229a542e3e4c3d400000000000926980a1ee71354c9068214e26a000000000004534c004f23a22a648028f8744500000000000220000000000088000000000022000000000007300000000001e200000000004880000000000d18000000000504 = true := by decide +kernel

def regionAt259 : Tile := ⟨40,112,156,44,113,167,184,65⟩
theorem checkMerge259 : combined regionAt259 regionAt257 regionAt258 2 = true := by decide +kernel

def regionAt260 : Tile := ⟨40,112,126,44,113,167,184,65⟩
theorem checkMerge260 : combined regionAt260 regionAt252 regionAt259 3 = true := by decide +kernel

def regionAt261 : Tile := ⟨40,112,126,66,113,167,184,86⟩
theorem checkRegion261 : fitTree tabLedger 11 regionAt261 0x33fc182f144b568002b5ae482abce056b5dead4000000000009800000000002266000d296897aba501a52cc374000000000009b3040b12724150000000000000ba602c49ce6f400000000000a00000000000230000000000064000000000014400000000000000000000000126800305e23ecad00056b5cd315a020ad6b87ae80000000000140000000000044cc101a52d2f1574c034a5a2ce800000000001366100d296753aba701a52cf334000000000009800000000002466081624e6d2aba602c49cc3b4000000000009b3080b127023d5d381624e397a000000000004c0000000000120000000000042000000000010200000000000017c61c958995a8000000000013681252580688a00000000000000000000000092f90392b102dd000000000002600000000000d000000000000000000a1ee1b6500006821436ca0000000000044000000000000000000000001200000000000660000287b8d1159561a0851a22800000000001100000000000000000000000048000050f70102ae443410a020500000000000220000000000000000000000009000000000003300000000000c8000000000028400000000007900000000001a45658305e2826aacc056b5e08b538a0ad6bc22280000000000130000000000044a9201a52ce335344034a58b5280000000000130000000000000a9302c49cd73400000000000a00000000000004d104b406f52a98e0fc499ea5400000000000880000000000240000000000066000000000014800000000003880000000000000000000000024acc060bc4ea5559a0ad6bbd56a71815ad7843d00000000000260000000000089526034a5800ea6880694b329d4d180d296700a0000000000050000000000011aa4c0b12732ad54a01624e61ca000000000005134612d01bc3ea63c3f126787d00000000000229a302c49c879400000000000a000000000003300000000000a4000000000020559a1c958902ea760392b145a50000000000026a9339e42c0034000000000000000000000001254a0143dcd53aa810d0429aa74000000000008aa510b8f938d5000000000002400000000000d1346050f738a2a63c3410a714500000000000220000000000000000000000009268c0a1ee6a854c7868214d50a000000000004534685c7c9c0a80000000000120000000000068000000000018c00000000005880000000000d2000000000030800000000008cc00000000000000000000000124600305e2f96a8c0056b5d3394000000000009227c0694b6ca53e580d296e7fa000000000004d140058938b569f2c0b1271ec500000000000260000000000088000000000020800000000000000000000000248c1060bc5c4351820ad6ba3fa800000000001245000d2962a0a7cc01a52dcfd4f98034a5b432800000000001400000000000468a002c49d23d514205893a73680000000000143e601624e976a7cc02c49d099400000000000a0000000000023000000000008400000000001c519e1c958bb369fe0392b17f6d00000000000268a139e42c12f400000000000000000000000124509cf216654a8a142e3e56b3400000000000900000000000243e60143dcf9aa7bd0d0429f354000000000008800000000000000000000000247cc39e42c2994f9a85c7cad6280000000000120000000000048000000000014c00000000004880000000000b2000000000028871f060bc61094e3e0ad6bbb32800000000001237c00d296feaa65201a52e08340000000000099be40b1276eed32901624ec23a000000000004c000000000011000000000004100000000000000000000000048e3e0c178bfa69c8015ad74cdd00000000000246f901a52dc414ca6034a5af86800000000001337c81624e3cca65302c49da174ca8058939f7e8000000000014000000000004600000000000c80000000000289c84392b1888533c0725630c2a000000000004cdf273c85a252800000000000000000000000246fa39e42d28b4df485c7cb77e800000000001200000000000486530287b9fd94c881a0853fb2800000000001100000000000000000000000048ca8050f73e5e99143410a7cbd000000000002265442e3e54054000000000009000000000003400000000000c600000000002840000000000610000000000134000000000034600000000000000000000000090000000000363 = true := by decide +kernel

def regionAt262 : Tile := ⟨40,112,126,44,113,167,184,86⟩
theorem checkMerge262 : combined regionAt262 regionAt260 regionAt261 4 = true := by decide +kernel

def regionAt263 : Tile := ⟨40,60,126,44,113,167,184,86⟩
theorem checkMerge263 : combined regionAt263 regionAt251 regionAt262 2 = true := by decide +kernel

def regionAt264 : Tile := ⟨40,60,185,44,113,111,243,86⟩
theorem checkRegion264 : fitTree tabLedger 1 regionAt264 0x0 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0302 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt302 : Tile := ⟨40,112,185,66,113,167,243,86⟩
theorem checkRegion302 : fitTree tabLedger 11 regionAt302 0x305e2a57a000056b5cec5400000000000900000694b52bd00001624e762a00000000000480000000000108000000000000000000000002400000000001500000c178b6a28000000000000000000000002400001a52db5140000000000000000000000012000000000004200000000000000000000000090000182f120e500002b5ae87fa000056b5c6274000000000009800000000002200000d296af4a00001a52d05b400000000000980000b12743fd7e001624e313a000000000004c00000000001100000000000410000000000000000000000004800000000004200000000000d3000000000000000000000000480000c178a48e8000000000000000000000002400001a52d24740000000000000000000000012000000000004200000000000000000000000090000182f12f9d0000305e2399a000000000004df060ad6b996abcbc15ad70eb500000000000260000000000088000034a597cebc780694b1ccd000000000002600002c49d5dd5ee605893947a800000000001400001624e7c4a00009680d85b40001f89330b68000000000011000000000004800000000000cc000000000029000000000007100000000000000000000000000000405de24aa80005c2bf49550000000000022000000000000000000000000900000000000340000000000086000000000000000000000000000000a1ee495500006821492aa000000000004400000000000000000000000120000000000068000000000010c00000000002880000000000a200000000002a8000060bc40015d700ad6b942a800000000001200000d2969d0ae1101a52d341400000000000980000b1273abd70881624e6baa000000000004c000000000011000000000004100000000000000000000000049d720c1788e62b928182f15ae50000000000026eb9056b5cd135c940ad6b9a6680000000000130000000000044ea301a52c7314000034a5800ab84c0694b2e750000000000028000000000008c000058938ff6800025a0356f500007e24cadea000000000004400000000001238480b127338d00004b4068b6a0000fc49916d4000000000008800000000002400000000000660000000000188000000000048800000000000000010177875ba000170afceb740000000000088000000000000000000000002400000000000d0000000000000392c80bbc21f50000b857e43ea000000000004400000000000000000000000120000000000068000000000010c00000000000000000a1ee3add00006821475ba0000000000044000000000000000000000001200000000000680000000000000000050f710fa80003410a21f50000000000022000000000000000000000000900000000000340000000000086000000000020400000000008100000000001d40000000000486000000000000000000000000900000000003f3 = true := by decide +kernel

def regionAt303 : Tile := ⟨40,112,185,44,113,167,243,86⟩
theorem checkMerge303 : combined regionAt303 regionAt301 regionAt302 4 = true := by decide +kernel

def regionAt304 : Tile := ⟨40,60,185,44,113,167,243,86⟩
theorem checkMerge304 : combined regionAt304 regionAt264 regionAt303 2 = true := by decide +kernel

def regionAt305 : Tile := ⟨40,60,126,44,113,167,243,86⟩
theorem checkMerge305 : combined regionAt305 regionAt263 regionAt304 3 = true := by decide +kernel

def regionAt306 : Tile := ⟨40,60,126,0,113,167,243,86⟩
theorem checkMerge306 : combined regionAt306 regionAt250 regionAt305 4 = true := by decide +kernel

def regionAt307 : Tile := ⟨40,60,244,0,113,111,302,43⟩
theorem checkRegion307 : fitTree tabLedger 7 regionAt307 0x480000000000118000000000034000000000000000000000000480000000000298000000000064 = true := by decide +kernel

def regionAt308 : Tile := ⟨40,112,244,0,113,167,302,21⟩
theorem checkRegion308 : fitTree tabLedger 16 regionAt308 0x66c093ee500000000000000000000000048000459801f7280000000000000000000000024000000000008400033604b9da80018b4976a6500017f810d4ca0000000000044000000000012000066c0962c500031692e475a0002ff0208eb400000000000880000000000240000000000066000000000000000000000000900008b3004cd5000116600c58a000458dfc8eb40007157f11d68000000000011000000000004800000000000cc000000000000000000000001200000000000a2000000000030c000c5a4ba12a8000bfc08425500000000000220000000000000000000000000000000000001200017f810893a0000000000044000000000019800000000000000000000000000000000000048000000000000000000000000000000000000240000000000084000000000000000000000001300000000000a8000000000000000000000000900008b300425500022c6fe893a00038abf9127400000000000880000000000230000000000000000000000000000000000000900000000000000000000000000000000000004800000000001080000000000000000000000026000000000015000000000000000000000000120000000000122000000000000000000000000000000000000120000000000000000000000000000000000000900000000000210000000000000000000000004c000000000000000000000001400000000000000000000000048000000000000000000000000000000000000240000000000000000000000000000000000001200000000000420000000000000000000000009800000000000000000000000280000000000000000000000009000000000007100000000001c60000000000890000000000000000000000001200013c44c7dca000000000000000000000000900006715a3ee50000000000000000000000004800000000001080009e2264cd500013c44cc58a00040ca308eb40006c51211d68000000000011000000000004800000000000cc00000000000000000000000120000ce2b4e76a0002ca705a99400066cac35328000000000011000000000004800019c5698b14000594e091d68000cd95823ad000000000002200000000000900000000000198000000000000000000000002400000000001c400000000006180009e2264255000206518893a0003628911274000000000008800000000002300000000000000000000000000000000000009000000000000000000000000000000000000048000000000010800000000000000000000000260000000000150000000000000000000000001200016538284aa00033656109540000000000088000b29c1449d0000000000000000000000000000000000000900000000000210000000000066000000000000000000000000000000000000120000000000000000000000000000000000000900000000000210000000000000000000000004c00000000002a0000000000000000000000002400000000002c40008194617c68000d8a242f8d00000000000220000000000000000000000009800000000000000000000000280000000000000000000000009000000000000000000000000000000000000048000000000000000000000000000000000000240000000000084000000000000000000000001300000000000000000000000050000000000000000000000001200000000000e2000000000030c000000000102000000000000000000000000240000000000c4400000000000000000000000120000cd812772a000000000000000000000000a00000000000000000000000026000000000000000000000000900008b3003b9500000000000000000000000050000000000000000000000001300000000000000000000000048000000000020800000000000000000000000000000000000048000000000000000000000000000000000000240000000000084000000000022000000000000000000000000000000000000048000000000000000000000000000000000000240000000000084000000000000000000000001400000000000a6000000000000000000000000900009e2263b9500000000000000000000000050000000000000000000000001300000000000000000000000048000338ad1dca80000000000000000000000028000000000000000000000000980000000000000000000000024000000000010400000000000000000000000000000000000024000000000000000000000000000000000000120000000000042000000000011000000000000000000000000000000000000024000000000000000000000000000000000000120000000000042000000000000000000000000a00000000000530000000000000000000000004800000000009080000000000000000000000024000000000094c000000000000000000000000000000000000240000000000000000000000000000000000001200000000000420000000000000000000000009800000000000000000000000280000000000000000000000009000000000000000000000000000000000000048000000000000000000000000000000000000240000000000084000000000000000000000001300000000000000000000000050000000000000000000000001200000000000e20000000000000000000000009000000000000000000000000000000000000048000000000000000000000000000000000000240000000000084000000000000000000000001200000000000a6000000000051000000000000000000000000120000000000000000000000000000000000000900000000000000000000000000000000000004800000000001080000000000000000000000024000000000000000000000000000000000000120000000000046000000000000000000000000000000000000120000000000000000000000000000000000000900000000000230000000000088000000000000000000000000900000000000c3 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0316 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt316 : Tile := ⟨40,112,274,22,113,167,302,43⟩
theorem checkRegion316 : fitTree tabLedger 13 regionAt316 0x60bc5c3940000ad6bb9e2800000000001200000d296e1ca00002c49dcf140000000000090000000000021000000000000000000000000480000c178b1568000182f11a1d0000000000026000056b5d84540000ad6bb3268000ca3d97a650000485acf4ca00000000000440000000000120000000000033000000000008400001a52d8ab4000034a5b40680000694b164d0000000000028000000000008c00005893b08a80000b127664d00004b406f4ca0000fc499e99400000000000880000000000240000000000066000000000010800000000003880000000000000000000000000000202ef1e0140002e15fbc0280000000000110000000000000000000000004800000000001a000000000004300000000000000000000000000000050f73c0280003410a78050000000000022000000000000000000000000900000000000340000000000086000000000014400000000005100000000001730000305e26d0a000138fe1cef40001ad7839de800000000001100009c7f0999a0000d6bc1333400000000000880000000000230000000000088000056b5cea340000000000000000000000014000000000004400001a52cda140001c50eb9de80002314a73bd00000000000220000e28753334000118a52666800000000001100000000000460000000000110000058939d4680000000000000000000000028000000000008800000000003880000000000000000000000000000000000005000000000000000000000000000000000000028000000000008400000000002100004e3f8762d00006b5e0ec5a000000000004400033604a4768000000000000000000000002400022cc0123b4000000000000000000000001200000000000420000000000110000271fc28ea800035af051d5000000000002200019b025b1b400000000000000000000000140000000000000000000000004c00000000000000000000000120001166003ada00000000000000000000000098000000000000000000000002400000000000c400000000003a00000000000930001947b2ec6a000090b59d8d400000000000880000000000000000000000028000328f651fb40001216b23f6800000000001100000000000000000000000050000000000019800000000006200007143aec5a00008c529d8b400000000000880009e22648ed00000000000000000000000048000338ad2476800000000000000000000000240000000000084000000000022000038a1d51d5000046294a3aa00000000000440004f1130eb680000000000000000000000026000000000000000000000000900006715a1d6d0000000000000000000000004c000000000000000000000001200000000000620000000000190000000000041800025a03763500007e24cec6a0000000000044000000000000000000000001400004b4068fda0000fc4991fb40000000000088000000000000000000000002800000000000cc0000000000310000000000141000101778ec7a000170afdd8f400000000000880000000000000000000000024000000000000000000000000a000080bbc3dfd0000b857e7bfa000000000004400000000000000000000000120000000000000000000000005000000000002180000a1ee763d000068214ec7a0000000000044000000000000000000000001200000000000000000000000050000050f71efe80003410a3dfd0000000000022000000000000000000000000900000000000000000000000028000000000010c0000000000408000000000102000000000072600000000012d00000000000000000000000012 = true := by decide +kernel

def regionAt317 : Tile := ⟨40,112,244,22,113,167,302,43⟩
theorem checkMerge317 : combined regionAt317 regionAt315 regionAt316 3 = true := by decide +kernel

def regionAt318 : Tile := ⟨40,112,244,0,113,167,302,43⟩
theorem checkMerge318 : combined regionAt318 regionAt308 regionAt317 4 = true := by decide +kernel

def regionAt319 : Tile := ⟨40,60,244,0,113,167,302,43⟩
theorem checkMerge319 : combined regionAt319 regionAt307 regionAt318 2 = true := by decide +kernel

def regionAt320 : Tile := ⟨40,60,303,0,113,111,360,43⟩
theorem checkRegion320 : fitTree tabLedger 1 regionAt320 0x0 = true := by decide +kernel

def regionAt321 : Tile := ⟨40,112,303,0,113,139,331,21⟩
theorem checkRegion321 : fitTree tabLedger 1 regionAt321 0x0 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0324 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt324 : Tile := ⟨40,152,318,0,76,167,331,10⟩
theorem checkRegion324 : fitTree tabLedger 16 regionAt324 0xe2875e9f4000338ad3d3a8000d814981fd000000000002400000000000840004f1131f0680009e2263cc500000000000260004c6871a0d400000000000900006715a3e0d0000ce2b4d4ea0002ca7050e3400066cac21c68000000000011000000000004800000000000cc0006c0a4b9ee800000000000000000000000260000000000088000000000030800000000009300013c44cfe6a00027889a21340008194641f68000d8a2483ed0000000000022000000000008c00000000001a000131a1c8855000263438d08a000000000005000000000001100006715a81f5000165382fe5a000336561fcb40000000000088000000000023000165383109a00033656221340000000000088000b29c183ed0002612c0d90a0007fc55e07b40000000000090000000000021000000000006600000000001500006c0a4c2f68001941b985d50002dc28f0baa00000000000440000000000118000d81497845000328372f07a0005b851de0f400000000000880000000000230000000000068000000000018800000000007080010328c7c850001b1448f90a0000000000044000a5149322a8000000000000000000000002400045a8a9915400000000000000000000000120000000000042000000000010c00081946353e800116a2a7c7d0001b1446d8fa000000000004800000000001080014a292682d00029459af02a000856a45e0540000000000088000000000024000294524b54a000000000000000000000000a0000000000023000000000000000000000000480008b51534168002152627815000327452f02a00000000000440000000000120002152625aa5000327452b54a0000000000044000000000000000000000001400000000000660000000000000000000000009000000000007100000000001a6000000000041000098d0e341e80000000000000000000000026000866a05e0d40010c90d3c1a80000000000110000000000000000000000004c00000000001a0000000000052000165382f90a0004c2581cf54000ff8abbe46800000000001200000000000420003d0719f1b40007a0e328f280018b9fb665d00029338accba0000000000044000000000012000000000003300000000000000000000000048000984b03e3a8000b3197782500014e2bcf04a000000000004400000000001200013096051e500016632eccba00029c579c3f4000c64bf2f8280014b95d5f0500000000000220000000000090000000000018800000000004400000000000a60000000000000000000000009000000000009100000000001c60003d071a0794000c5cfdbf928001499c57f2500000000000220000000000090000594e0363e800000000001200016632f03ca00029c57a07940000000000088000b31977f2500014e2bd0b7a00029c579cf34000c64bf3d3680014b95d7a6d00000000000220000000000090000000000019800000000004100000000000a80007fc55d91740010c4c8b7728002181546ee50000000000022000000000009000000000001900000000000a10001e838cd05a00062e7ede054000a4ce2bc0e80000000000000000000000028000000000008400000000001a00018b9fb5aa500029338ab54a00000000000440000000000000000000000014000000000006600000000000000000000000090000b3197682d0003192fcd05a00052e575a0b40000000000088000000000021000166364f03a00064c655e074000000000008800000000000000000000000280006325f9e0740000000000000001fe95c782d000000000002400000000000840000000000000000000000014000000000008200000000001d0000598d92d528001931955aa500000000000220000000000000000c64beae76800000000001200000000000000007fa57173b400000000000900000000000210000000000082000000000000000000000000a00000000000730000000000000000000000004800000000009080000000001a300000000005080006506e5a0f4000b70a3b41e80000000000110000000000000000000000004c000ca0deb6468001941b885c50000000000024000734545fd14000e68c6bf9e80021e94f7f3d000000000002200000000000900010f0a342e680021e1856c9500043c286d92a0000000000044000000000012000000000003200000000000c20000000000000000000000009800000000009400000000001840000000001144000000000301800000000074400004b406ec9a0000fc499d934000000000008800058a0e7a850000cc404c8ca000000000004800018c9bbe4a800000000000000000000000260000644959194000000000009000000000003100000000000a600016283a17d400033101443a800000000001200006326ef51a0000c64de21b40009b4d8442e8000da935885d0000000000022000000000008c00000000001a00001912585fd00003224b13da00038c69627940003b491c4f28000000000011000000000004600000000000d000000000002100000000000810000b141d040a0000000000000000000000009800058a7585dd00042f4190bba000000000004400000000000000000000000130000000000068000198809a15400000000000000000000000130000cc404f93a0000000000000000000000009800000000002400000000000840004da6c208140006d49ac10280000000000110000000000000000000000004c0009b4d842ee80021d93e83f50001b526907fa00000000000480000000000108000000000000000000000002600000000001100000c892b42a8000000000000000000000002600038c695f2740003b491be4e80000000000110000000000000000000000004c00000000001a00000000000520000000000182000000000054c0000000000fa0000000000262 = true := by decide +kernel

def regionAt325 : Tile := ⟨77,152,318,0,113,167,331,10⟩
theorem checkRegion325 : fitTree tabLedger 13 regionAt325 0x138fe1e9f40001ad783d3e80000000000110000cd8127c1a00019b024f3140000000000098000e23f76835000000000002400022cc011bf400098177b41a80000000000120000000000042000000000014c00033604bf9a800066c09884d00031692f07da0002ff0220fb400000000000880000000000230000000000068000388fde2154000711fbbc2280021c491783d0004377ecf07a00000000000440000000000118000000000034000000000008400022cc01fcd400045980442680011637f83ed0001c55fd07da000000000004400000000001180000000000340002605dee7da000000000004800000000002880018b4977c8500017f810f90a00000000000440006ca4d322a800000000000000000000000240004c5041915400000000000000000000000120000000000042000000000010c0006ca4d3e3e80018b4966c7d00000000000240004c5041f1f40005fe03b63e80000000000120000000000042000365269a0b4000dea4e3c0a80014b499781500000000000220000000000090000dea4e2d5280014b4995aa50000000000022000000000000000000000000a00000000000330000000000000000000000004800098a0834168001fe46c781500031881ef02a00000000000440000000000120001fe46c5aa500031881eb54a0000000000044000000000000000000000001400000000000660000000000000000000000009000000000007100000000001c60000000000490000711fbb41e80000000000000000000000026000871245e0d40010ddfb3c1a80000000000110000000000000000000000004c00000000001a000000000005200022c6fef90a00038abf9f214000000000008800168385645500000000000000000000000048000a5583322a80000000000000000000000024000000000008400000000002180011637f6a7d00029560cf8fa00038abf5b1f400000000000900000000000210002d070ad05a00085cf39e0540010b5c23c0a800000000001100000000000480005a0e156a9400000000000000000000000140000000000046000000000000000000000000900014ab06682d00042c688f02a000730c11e054000000000008800000000002400029560cb54a000000000000000000000000a00000000000230000000000000000000000004800000000003080000000000c300000000001e80004c0bbda0f400000000000000000000000130004366e0f06a00086abb5e0d40000000000088000000000000000000000002600000000000d000000000002900000000001a100000000006e60000000001110000651ecbb268000242d6764d00000000000220000c4fa1ea140000f9ec323280000000000120000905c6f50a00012eb559194000000000009000000000002100000000000860000c4fa217d40000f9ec443a80000000000120000905c70bea00012eb5621d400000000000900000000000210000627d1040a00000000000000000000000098001cbc8585dd0003257cf0bba00000000000440000000000000000000000013000000000006800007cf61a15400000000000000000000000130002058ecf93a0002fcf5df2740000000000088000000000000000000000002600000000000d00000000000290000482e382050000000000000000000000004c000241b142ee80021a2e185dd0000000000022000000000000000000000000980000000000340000975aad0aa000000000000000000000000980004bad57c9d0000000000000000000000004c0000000000120000000000042000000000012200000000004cc0000000000ba00000000001d2 = true := by decide +kernel

def regionAt326 : Tile := ⟨40,152,318,0,113,167,331,10⟩
theorem checkMerge326 : combined regionAt326 regionAt324 regionAt325 1 = true := by decide +kernel

def regionAt327 : Tile := ⟨40,140,318,0,113,167,331,10⟩
theorem checkMerge327 : combined regionAt327 regionAt323 regionAt326 2 = true := by decide +kernel

def regionAt328 : Tile := ⟨40,140,303,0,113,167,331,10⟩
theorem checkMerge328 : combined regionAt328 regionAt322 regionAt327 3 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBarePart0329 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 26000000
set_option maxRecDepth 6500


def regionAt329 : Tile := ⟨40,140,303,11,113,167,331,21⟩
theorem checkRegion329 : fitTree tabLedger 13 regionAt329 0x60bc5a0940000c178b33280004e3f856c500006b5e0ad8a000000000004400000000001180000000000340000000000000000056b5d6ab4000651ecb9f28000242d673e50000000000022000000000008c00000000001a000000000004200000d296d04a0000e28759994000118a53332800000000001100007143aad8a00008c5295b1400000000000880000000000230000000000088000000000000000005893ad56800025a0373e500007e24ce7ca000000000004400000000001180000000000340000000000084000000000024400000000000000000000000120000305e27c0a00019b024a1140000000000000000000000012000116600508a000000000000000000000000900000000000210000000000088000138fe140140001ad78280280000000000110000cd812d4da00062d25d55540005fe042aaa8000000000011000000000004800019b02498940006ca4d1512800000000000000000000000240002ff0210df400000000000880000000000340000000000086000000000000000000000000900008b30029650001166004c4a000458dfd0df40007157f21be8000000000011000000000004800000000000cc000000000000000000000001200000000000a20000000000350000000000079800000000000000000000000240000e2874f814000118a51f02800000000001100013c44c508a000000000000000000000000900006715a284500000000000000000000000048000000000010800000000004400007143aa00a00008c529401400000000000880009e226296500013c44c4c4a00040ca310df40006c51221be8000000000011000000000004800000000000cc00000000000000000000000120000ce2b4d4da0002ca705555400066cac2aaa8000000000011000000000004800019c5689894000594e0a1be8001309602a2500000000000000000000000048000000000010800000000003400000000000860000000000000000000000009000000000008100000000001a800000000003cc000000000000000000000001200000000002c2000000000000000000000000900000000002c3 = true := by decide +kernel

def regionAt330 : Tile := ⟨40,140,303,0,113,167,331,21⟩
theorem checkMerge330 : combined regionAt330 regionAt328 regionAt329 4 = true := by decide +kernel

def regionAt331 : Tile := ⟨40,112,303,0,113,167,331,21⟩
theorem checkMerge331 : combined regionAt331 regionAt321 regionAt330 2 = true := by decide +kernel

def regionAt332 : Tile := ⟨40,112,332,0,113,167,360,21⟩
theorem checkRegion332 : fitTree tabLedger 11 regionAt332 0x2215b04d9a00001a52c9b3400000000000000000000000120000000000042000000000000000000000000900000000000430002215b0f09a00001a52de1340000000000000000000000012000000000004200000000000000000000000090000182f184150000305e2d09a000138fe217940001ad7842f28000000000011000000000004800000000000cc00000000000000000000000000001947b3081a000090b5a1034000000000008800000000002400000000000660000000000108000034a5c306800038a1d840d000046295081a0000000000044000000000012000038a1d684d000046294d09a00000000000440001c50ec2f280006715a84050001b029310ca0000000000048000000000010800000000003400000000000a60000000000000000000000000000025a03840d00007e24d081a0000000000044000000000012000000000003300000000000840000000000304000000000000000000000001200000000002a600000000006500000000000000000000000012 = true := by decide +kernel

def regionAt333 : Tile := ⟨40,112,303,0,113,167,360,21⟩
theorem checkMerge333 : combined regionAt333 regionAt331 regionAt332 3 = true := by decide +kernel

def regionAt334 : Tile := ⟨40,112,303,22,113,167,360,43⟩
theorem checkRegion334 : fitTree tabLedger 8 regionAt334 0x110ad870ed000305250e1da000000000004400000000000000000000000120000000000066000442b616314000c14942c628000000000011000000000000000000000000480000c1788e5a800015ad7425d000000000002400001a52c72d400005893a12e80000000000120000000000042000000000000000000000000900000000000530000000000108000000000000000000000000900000000000d3 = true := by decide +kernel

def regionAt335 : Tile := ⟨40,112,303,0,113,167,360,43⟩
theorem checkMerge335 : combined regionAt335 regionAt333 regionAt334 4 = true := by decide +kernel

def regionAt336 : Tile := ⟨40,60,303,0,113,167,360,43⟩
theorem checkMerge336 : combined regionAt336 regionAt320 regionAt335 2 = true := by decide +kernel

def regionAt337 : Tile := ⟨40,60,244,0,113,167,360,43⟩
theorem checkMerge337 : combined regionAt337 regionAt319 regionAt336 3 = true := by decide +kernel

def regionAt338 : Tile := ⟨40,60,244,44,113,167,360,86⟩
theorem checkRegion338 : fitTree tabLedger 15 regionAt338 0x60bc5b874000000000000000000000001200000d296dc3a000000000000000000000000900000000000210000000000000000000000004800000000002a00000000000630000000000000000000000004800000000004180000000000000000305e2e75a000000000000000000000000900000694b73ad0000000000000000000000004800000000001080000000000000000000000024000000000014c0008856c29ee80018292853dd000000000002200000000000000000000000090000182f14e4d00002b5aea7aa0000000000048000034a5a72680000b12753d500000000000240000000000084000000000000000000000001200000000000a6000000000021000000000000000000000000120000305e27b9a000056b5d2df400000000000900000694b3dcd000000000000000002c49d47340000000000098000000000022000000000006200000000000000000000000090000182f140f50000305e2cf5a000060bc4aff400000000000a000000000002300002b5ae824a000056b5d7af4000651ecb4fa8000242d669f500000000000220000000000090000000000019800000000004200000d29681ea00001a52d9eb40001c50e95fe80002314a2bfd00000000000220000000000090000000000019800000000000000001624e6b5a000000000005000005893af5e800025a0369f500007e24cd3ea0000000000044000000000012000000000003300000000000a4000000000024400000000000000000000000120000000000226000060bc448b40000c178955280004e3f86e8d00006b5e0dd1a0000000000044000000000012000000000003300002b5ae2eba000328f65b1740001216b362e80000000000110001947b2dd9a000090b59bb34000000000008800000000002400000000000860000000000148000034a58916800038a1d2aa5000046294554a00000000000440001c50eb74680002314a6e8d0000000000022000000000009000000000002180000b127175d00004b406d8ba0000fc499b174000000000008800025a036ecd00007e24cdd9a0000000000044000000000012000000000004300000000000a400000000002840000000000000000000000000000101778d8ca000170afdb1940000000000088000000000000000000000002400000000000d0000000000021800000000000000000000000000000287b9b1940001a085363280000000000110000000000000000000000004800000000001a000000000004300000000000a20000000000288000271fc32e6800035af065cd0000000000022000138fe17ad40001ad782f5a80000000000110000000000048000138fe138340001ad782706800000000001100009c7f04bba0000d6bc0977400000000000880000000000240000000000086000328f6584140001216b308280000000000110001947b2b12a000090b59625400000000000880000000000240001947b25d9a000090b58bb340000000000088000313e85c7500003e7b0ad4a00000000000480001216b095680000000000110000000000068000000000014c000000000049000038a1d65cd000046294cb9a00000000000440001c50eaf5a80002314a5eb5000000000002200000000000900001c50ea70680002314a4e0d00000000000220000e28749774000118a512ee80000000000110000000000048000000000010c00012d01b08280003f1266105000000000002200009680d62540001f8932c4a8000000000011000000000004800009680cbb340001f8931766800000000001100004b406255a0000fc4984ab400000000000880000000000240000000000086000000000020800000000008080000000000000001017789ffa000170afd3ff40000000000088000000000000000000000002400000000000d0000099e5b07e80000000000000000000000024000170afcb5d40000000000088000000000000000000000002400004cf2d46f400006ddda5ba80000000000120000b857e1dfa000000000004400000000000000000000000120000000000088000000000020c00000000000000000a1ee4ffd0000682149ffa0000000000044000000000000000000000001200000000000680000287b8b5d400007c8c307e80000000000000000000000024000000000008400000000000000000000000120000143dc1dfa00003e46146f400003084a5ba8000000000012000000000004200000000000000000000000090000000000044000000000010600000000003040000000000c100000000003930000000000ac8000000000000000000000000900000000006e30000000000fa800000000000000000000000090000000000873 = true := by decide +kernel

def regionAt339 : Tile := ⟨40,60,244,0,113,167,360,86⟩
theorem checkMerge339 : combined regionAt339 regionAt337 regionAt338 4 = true := by decide +kernel

def regionAt340 : Tile := ⟨40,60,126,0,113,167,360,86⟩
theorem checkMerge340 : combined regionAt340 regionAt306 regionAt339 3 = true := by decide +kernel

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: WarmReplayGeoTables -/
@[expose] public section

-- V14GeoAdoptFinal 56598a16b4d84dcaa455fea307736ac2b6266cfdf6609cc5901bf8a50388c46a
section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500
variable {p : Parameters}

theorem goodRegion0 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt0) :=
  adopt_good hp Bare.checkRegion0

theorem goodRegion1 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt1) :=
  adopt_good hp Bare.checkRegion1

theorem goodRegion2 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt2) :=
  join_tree 2 (adopt_combined Bare.checkMerge2) (goodRegion0 hp) (goodRegion1 hp)

theorem goodRegion3 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt3) :=
  adopt_good hp Bare.checkRegion3

theorem goodRegion4 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt4) :=
  adopt_good hp Bare.checkRegion4

theorem goodRegion5 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt5) :=
  join_tree 4 (adopt_combined Bare.checkMerge5) (goodRegion3 hp) (goodRegion4 hp)

theorem goodRegion6 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt6) :=
  adopt_good hp Bare.checkRegion6

theorem goodRegion7 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt7) :=
  adopt_good hp Bare.checkRegion7

theorem goodRegion8 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt8) :=
  adopt_good hp Bare.checkRegion8

theorem goodRegion9 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt9) :=
  adopt_good hp Bare.checkRegion9

theorem goodRegion10 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt10) :=
  adopt_good hp Bare.checkRegion10

theorem goodRegion11 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt11) :=
  join_tree 2 (adopt_combined Bare.checkMerge11) (goodRegion9 hp) (goodRegion10 hp)

theorem goodRegion12 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt12) :=
  join_tree 3 (adopt_combined Bare.checkMerge12) (goodRegion8 hp) (goodRegion11 hp)

theorem goodRegion13 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt13) :=
  adopt_good hp Bare.checkRegion13

theorem goodRegion14 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt14) :=
  adopt_good hp Bare.checkRegion14

theorem goodRegion15 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt15) :=
  join_tree 3 (adopt_combined Bare.checkMerge15) (goodRegion13 hp) (goodRegion14 hp)

theorem goodRegion16 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt16) :=
  join_tree 4 (adopt_combined Bare.checkMerge16) (goodRegion12 hp) (goodRegion15 hp)

theorem goodRegion17 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt17) :=
  adopt_good hp Bare.checkRegion17

theorem goodRegion18 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt18) :=
  join_tree 1 (adopt_combined Bare.checkMerge18) (goodRegion16 hp) (goodRegion17 hp)

theorem goodRegion19 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt19) :=
  adopt_good hp Bare.checkRegion19

theorem goodRegion20 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt20) :=
  adopt_good hp Bare.checkRegion20

theorem goodRegion21 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt21) :=
  adopt_good hp Bare.checkRegion21

theorem goodRegion22 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt22) :=
  join_tree 3 (adopt_combined Bare.checkMerge22) (goodRegion20 hp) (goodRegion21 hp)

theorem goodRegion23 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt23) :=
  join_tree 4 (adopt_combined Bare.checkMerge23) (goodRegion19 hp) (goodRegion22 hp)

theorem goodRegion24 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt24) :=
  adopt_good hp Bare.checkRegion24

theorem goodRegion25 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt25) :=
  join_tree 2 (adopt_combined Bare.checkMerge25) (goodRegion23 hp) (goodRegion24 hp)

theorem goodRegion26 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt26) :=
  adopt_good hp Bare.checkRegion26

theorem goodRegion27 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt27) :=
  join_tree 1 (adopt_combined Bare.checkMerge27) (goodRegion25 hp) (goodRegion26 hp)

theorem goodRegion28 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt28) :=
  join_tree 2 (adopt_combined Bare.checkMerge28) (goodRegion18 hp) (goodRegion27 hp)

theorem goodRegion29 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt29) :=
  join_tree 3 (adopt_combined Bare.checkMerge29) (goodRegion7 hp) (goodRegion28 hp)

theorem goodRegion30 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt30) :=
  join_tree 4 (adopt_combined Bare.checkMerge30) (goodRegion6 hp) (goodRegion29 hp)

theorem goodRegion31 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt31) :=
  join_tree 2 (adopt_combined Bare.checkMerge31) (goodRegion5 hp) (goodRegion30 hp)

theorem goodRegion32 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt32) :=
  join_tree 3 (adopt_combined Bare.checkMerge32) (goodRegion2 hp) (goodRegion31 hp)

theorem goodRegion33 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt33) :=
  adopt_good hp Bare.checkRegion33

theorem goodRegion34 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt34) :=
  adopt_good hp Bare.checkRegion34

theorem goodRegion35 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt35) :=
  adopt_good hp Bare.checkRegion35

theorem goodRegion36 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt36) :=
  adopt_good hp Bare.checkRegion36

theorem goodRegion37 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt37) :=
  adopt_good hp Bare.checkRegion37

theorem goodRegion38 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt38) :=
  adopt_good hp Bare.checkRegion38

theorem goodRegion39 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt39) :=
  join_tree 3 (adopt_combined Bare.checkMerge39) (goodRegion37 hp) (goodRegion38 hp)

theorem goodRegion40 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt40) :=
  adopt_good hp Bare.checkRegion40

theorem goodRegion41 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt41) :=
  join_tree 4 (adopt_combined Bare.checkMerge41) (goodRegion39 hp) (goodRegion40 hp)

theorem goodRegion42 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt42) :=
  adopt_good hp Bare.checkRegion42

theorem goodRegion43 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt43) :=
  join_tree 2 (adopt_combined Bare.checkMerge43) (goodRegion41 hp) (goodRegion42 hp)

theorem goodRegion44 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt44) :=
  adopt_good hp Bare.checkRegion44

theorem goodRegion45 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt45) :=
  join_tree 1 (adopt_combined Bare.checkMerge45) (goodRegion43 hp) (goodRegion44 hp)

theorem goodRegion46 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt46) :=
  join_tree 2 (adopt_combined Bare.checkMerge46) (goodRegion36 hp) (goodRegion45 hp)

theorem goodRegion47 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt47) :=
  join_tree 3 (adopt_combined Bare.checkMerge47) (goodRegion35 hp) (goodRegion46 hp)

theorem goodRegion48 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt48) :=
  adopt_good hp Bare.checkRegion48

theorem goodRegion49 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt49) :=
  join_tree 4 (adopt_combined Bare.checkMerge49) (goodRegion47 hp) (goodRegion48 hp)

theorem goodRegion50 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt50) :=
  join_tree 2 (adopt_combined Bare.checkMerge50) (goodRegion34 hp) (goodRegion49 hp)

theorem goodRegion51 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt51) :=
  join_tree 3 (adopt_combined Bare.checkMerge51) (goodRegion33 hp) (goodRegion50 hp)

theorem goodRegion52 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt52) :=
  join_tree 4 (adopt_combined Bare.checkMerge52) (goodRegion32 hp) (goodRegion51 hp)

theorem goodRegion53 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt53) :=
  adopt_good hp Bare.checkRegion53

theorem goodRegion54 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt54) :=
  adopt_good hp Bare.checkRegion54

theorem goodRegion55 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt55) :=
  adopt_good hp Bare.checkRegion55

theorem goodRegion56 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt56) :=
  adopt_good hp Bare.checkRegion56

theorem goodRegion57 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt57) :=
  adopt_good hp Bare.checkRegion57

theorem goodRegion58 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt58) :=
  join_tree 3 (adopt_combined Bare.checkMerge58) (goodRegion56 hp) (goodRegion57 hp)

theorem goodRegion59 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt59) :=
  join_tree 4 (adopt_combined Bare.checkMerge59) (goodRegion55 hp) (goodRegion58 hp)

theorem goodRegion60 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt60) :=
  adopt_good hp Bare.checkRegion60

theorem goodRegion61 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt61) :=
  join_tree 2 (adopt_combined Bare.checkMerge61) (goodRegion59 hp) (goodRegion60 hp)

theorem goodRegion62 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt62) :=
  join_tree 3 (adopt_combined Bare.checkMerge62) (goodRegion54 hp) (goodRegion61 hp)

theorem goodRegion63 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt63) :=
  join_tree 4 (adopt_combined Bare.checkMerge63) (goodRegion53 hp) (goodRegion62 hp)

theorem goodRegion64 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt64) :=
  join_tree 2 (adopt_combined Bare.checkMerge64) (goodRegion52 hp) (goodRegion63 hp)

theorem goodRegion65 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt65) :=
  adopt_good hp Bare.checkRegion65

theorem goodRegion66 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt66) :=
  adopt_good hp Bare.checkRegion66

theorem goodRegion67 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt67) :=
  adopt_good hp Bare.checkRegion67

theorem goodRegion68 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt68) :=
  join_tree 3 (adopt_combined Bare.checkMerge68) (goodRegion66 hp) (goodRegion67 hp)

theorem goodRegion69 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt69) :=
  adopt_good hp Bare.checkRegion69

theorem goodRegion70 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt70) :=
  join_tree 4 (adopt_combined Bare.checkMerge70) (goodRegion68 hp) (goodRegion69 hp)

theorem goodRegion71 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt71) :=
  join_tree 2 (adopt_combined Bare.checkMerge71) (goodRegion65 hp) (goodRegion70 hp)

theorem goodRegion72 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt72) :=
  adopt_good hp Bare.checkRegion72

theorem goodRegion73 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt73) :=
  join_tree 3 (adopt_combined Bare.checkMerge73) (goodRegion71 hp) (goodRegion72 hp)

theorem goodRegion74 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt74) :=
  adopt_good hp Bare.checkRegion74

theorem goodRegion75 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt75) :=
  join_tree 4 (adopt_combined Bare.checkMerge75) (goodRegion73 hp) (goodRegion74 hp)

theorem goodRegion76 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt76) :=
  adopt_good hp Bare.checkRegion76

theorem goodRegion77 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt77) :=
  adopt_good hp Bare.checkRegion77

theorem goodRegion78 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt78) :=
  adopt_good hp Bare.checkRegion78

theorem goodRegion79 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt79) :=
  join_tree 3 (adopt_combined Bare.checkMerge79) (goodRegion77 hp) (goodRegion78 hp)

theorem goodRegion80 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt80) :=
  adopt_good hp Bare.checkRegion80

theorem goodRegion81 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt81) :=
  join_tree 1 (adopt_combined Bare.checkMerge81) (goodRegion79 hp) (goodRegion80 hp)

theorem goodRegion82 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt82) :=
  adopt_good hp Bare.checkRegion82

theorem goodRegion83 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt83) :=
  join_tree 2 (adopt_combined Bare.checkMerge83) (goodRegion81 hp) (goodRegion82 hp)

theorem goodRegion84 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt84) :=
  adopt_good hp Bare.checkRegion84

theorem goodRegion85 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt85) :=
  adopt_good hp Bare.checkRegion85

theorem goodRegion86 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt86) :=
  adopt_good hp Bare.checkRegion86

theorem goodRegion87 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt87) :=
  adopt_good hp Bare.checkRegion87

theorem goodRegion88 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt88) :=
  join_tree 1 (adopt_combined Bare.checkMerge88) (goodRegion86 hp) (goodRegion87 hp)

theorem goodRegion89 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt89) :=
  join_tree 2 (adopt_combined Bare.checkMerge89) (goodRegion85 hp) (goodRegion88 hp)

theorem goodRegion90 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt90) :=
  join_tree 4 (adopt_combined Bare.checkMerge90) (goodRegion84 hp) (goodRegion89 hp)

theorem goodRegion91 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt91) :=
  adopt_good hp Bare.checkRegion91

theorem goodRegion92 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt92) :=
  join_tree 3 (adopt_combined Bare.checkMerge92) (goodRegion90 hp) (goodRegion91 hp)

theorem goodRegion93 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt93) :=
  adopt_good hp Bare.checkRegion93

theorem goodRegion94 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt94) :=
  adopt_good hp Bare.checkRegion94

theorem goodRegion95 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt95) :=
  join_tree 3 (adopt_combined Bare.checkMerge95) (goodRegion93 hp) (goodRegion94 hp)

theorem goodRegion96 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt96) :=
  join_tree 1 (adopt_combined Bare.checkMerge96) (goodRegion92 hp) (goodRegion95 hp)

theorem goodRegion97 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt97) :=
  adopt_good hp Bare.checkRegion97

theorem goodRegion98 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt98) :=
  adopt_good hp Bare.checkRegion98

theorem goodRegion99 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt99) :=
  join_tree 3 (adopt_combined Bare.checkMerge99) (goodRegion97 hp) (goodRegion98 hp)

theorem goodRegion100 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt100) :=
  adopt_good hp Bare.checkRegion100

theorem goodRegion101 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt101) :=
  join_tree 2 (adopt_combined Bare.checkMerge101) (goodRegion99 hp) (goodRegion100 hp)

theorem goodRegion102 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt102) :=
  adopt_good hp Bare.checkRegion102

theorem goodRegion103 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt103) :=
  adopt_good hp Bare.checkRegion103

theorem goodRegion104 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt104) :=
  join_tree 2 (adopt_combined Bare.checkMerge104) (goodRegion102 hp) (goodRegion103 hp)

theorem goodRegion105 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt105) :=
  join_tree 1 (adopt_combined Bare.checkMerge105) (goodRegion101 hp) (goodRegion104 hp)

theorem goodRegion106 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt106) :=
  join_tree 2 (adopt_combined Bare.checkMerge106) (goodRegion96 hp) (goodRegion105 hp)

theorem goodRegion107 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt107) :=
  join_tree 3 (adopt_combined Bare.checkMerge107) (goodRegion83 hp) (goodRegion106 hp)

theorem goodRegion108 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt108) :=
  adopt_good hp Bare.checkRegion108

theorem goodRegion109 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt109) :=
  adopt_good hp Bare.checkRegion109

theorem goodRegion110 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt110) :=
  join_tree 3 (adopt_combined Bare.checkMerge110) (goodRegion108 hp) (goodRegion109 hp)

theorem goodRegion111 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt111) :=
  adopt_good hp Bare.checkRegion111

theorem goodRegion112 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt112) :=
  join_tree 1 (adopt_combined Bare.checkMerge112) (goodRegion110 hp) (goodRegion111 hp)

theorem goodRegion113 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt113) :=
  adopt_good hp Bare.checkRegion113

theorem goodRegion114 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt114) :=
  adopt_good hp Bare.checkRegion114

theorem goodRegion115 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt115) :=
  join_tree 1 (adopt_combined Bare.checkMerge115) (goodRegion113 hp) (goodRegion114 hp)

theorem goodRegion116 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt116) :=
  join_tree 2 (adopt_combined Bare.checkMerge116) (goodRegion112 hp) (goodRegion115 hp)

theorem goodRegion117 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt117) :=
  adopt_good hp Bare.checkRegion117

theorem goodRegion118 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt118) :=
  adopt_good hp Bare.checkRegion118

theorem goodRegion119 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt119) :=
  adopt_good hp Bare.checkRegion119

theorem goodRegion120 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt120) :=
  join_tree 1 (adopt_combined Bare.checkMerge120) (goodRegion118 hp) (goodRegion119 hp)

theorem goodRegion121 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt121) :=
  join_tree 2 (adopt_combined Bare.checkMerge121) (goodRegion117 hp) (goodRegion120 hp)

theorem goodRegion122 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt122) :=
  adopt_good hp Bare.checkRegion122

theorem goodRegion123 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt123) :=
  join_tree 4 (adopt_combined Bare.checkMerge123) (goodRegion121 hp) (goodRegion122 hp)

theorem goodRegion124 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt124) :=
  adopt_good hp Bare.checkRegion124

theorem goodRegion125 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt125) :=
  join_tree 3 (adopt_combined Bare.checkMerge125) (goodRegion123 hp) (goodRegion124 hp)

theorem goodRegion126 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt126) :=
  adopt_good hp Bare.checkRegion126

theorem goodRegion127 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt127) :=
  adopt_good hp Bare.checkRegion127

theorem goodRegion128 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt128) :=
  join_tree 3 (adopt_combined Bare.checkMerge128) (goodRegion126 hp) (goodRegion127 hp)

theorem goodRegion129 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt129) :=
  join_tree 1 (adopt_combined Bare.checkMerge129) (goodRegion125 hp) (goodRegion128 hp)

theorem goodRegion130 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt130) :=
  adopt_good hp Bare.checkRegion130

theorem goodRegion131 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt131) :=
  adopt_good hp Bare.checkRegion131

theorem goodRegion132 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt132) :=
  join_tree 3 (adopt_combined Bare.checkMerge132) (goodRegion130 hp) (goodRegion131 hp)

theorem goodRegion133 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt133) :=
  adopt_good hp Bare.checkRegion133

theorem goodRegion134 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt134) :=
  join_tree 2 (adopt_combined Bare.checkMerge134) (goodRegion132 hp) (goodRegion133 hp)

theorem goodRegion135 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt135) :=
  adopt_good hp Bare.checkRegion135

theorem goodRegion136 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt136) :=
  adopt_good hp Bare.checkRegion136

theorem goodRegion137 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt137) :=
  adopt_good hp Bare.checkRegion137

theorem goodRegion138 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt138) :=
  join_tree 4 (adopt_combined Bare.checkMerge138) (goodRegion136 hp) (goodRegion137 hp)

theorem goodRegion139 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt139) :=
  join_tree 3 (adopt_combined Bare.checkMerge139) (goodRegion135 hp) (goodRegion138 hp)

theorem goodRegion140 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt140) :=
  adopt_good hp Bare.checkRegion140

theorem goodRegion141 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt141) :=
  join_tree 2 (adopt_combined Bare.checkMerge141) (goodRegion139 hp) (goodRegion140 hp)

theorem goodRegion142 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt142) :=
  join_tree 1 (adopt_combined Bare.checkMerge142) (goodRegion134 hp) (goodRegion141 hp)

theorem goodRegion143 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt143) :=
  join_tree 2 (adopt_combined Bare.checkMerge143) (goodRegion129 hp) (goodRegion142 hp)

theorem goodRegion144 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt144) :=
  join_tree 3 (adopt_combined Bare.checkMerge144) (goodRegion116 hp) (goodRegion143 hp)

theorem goodRegion145 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt145) :=
  join_tree 4 (adopt_combined Bare.checkMerge145) (goodRegion107 hp) (goodRegion144 hp)

theorem goodRegion146 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt146) :=
  adopt_good hp Bare.checkRegion146

theorem goodRegion147 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt147) :=
  adopt_good hp Bare.checkRegion147

theorem goodRegion148 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt148) :=
  adopt_good hp Bare.checkRegion148

theorem goodRegion149 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt149) :=
  adopt_good hp Bare.checkRegion149

theorem goodRegion150 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt150) :=
  join_tree 2 (adopt_combined Bare.checkMerge150) (goodRegion148 hp) (goodRegion149 hp)

theorem goodRegion151 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt151) :=
  join_tree 3 (adopt_combined Bare.checkMerge151) (goodRegion147 hp) (goodRegion150 hp)

theorem goodRegion152 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt152) :=
  join_tree 4 (adopt_combined Bare.checkMerge152) (goodRegion146 hp) (goodRegion151 hp)

theorem goodRegion153 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt153) :=
  join_tree 2 (adopt_combined Bare.checkMerge153) (goodRegion145 hp) (goodRegion152 hp)

theorem goodRegion154 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt154) :=
  adopt_good hp Bare.checkRegion154

theorem goodRegion155 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt155) :=
  adopt_good hp Bare.checkRegion155

theorem goodRegion156 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt156) :=
  join_tree 1 (adopt_combined Bare.checkMerge156) (goodRegion154 hp) (goodRegion155 hp)

theorem goodRegion157 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt157) :=
  adopt_good hp Bare.checkRegion157

theorem goodRegion158 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt158) :=
  adopt_good hp Bare.checkRegion158

theorem goodRegion159 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt159) :=
  join_tree 3 (adopt_combined Bare.checkMerge159) (goodRegion157 hp) (goodRegion158 hp)

theorem goodRegion160 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt160) :=
  adopt_good hp Bare.checkRegion160

theorem goodRegion161 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt161) :=
  join_tree 2 (adopt_combined Bare.checkMerge161) (goodRegion159 hp) (goodRegion160 hp)

theorem goodRegion162 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt162) :=
  adopt_good hp Bare.checkRegion162

theorem goodRegion163 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt163) :=
  adopt_good hp Bare.checkRegion163

theorem goodRegion164 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt164) :=
  adopt_good hp Bare.checkRegion164

theorem goodRegion165 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt165) :=
  adopt_good hp Bare.checkRegion165

theorem goodRegion166 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt166) :=
  join_tree 2 (adopt_combined Bare.checkMerge166) (goodRegion164 hp) (goodRegion165 hp)

theorem goodRegion167 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt167) :=
  join_tree 1 (adopt_combined Bare.checkMerge167) (goodRegion163 hp) (goodRegion166 hp)

theorem goodRegion168 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt168) :=
  join_tree 4 (adopt_combined Bare.checkMerge168) (goodRegion162 hp) (goodRegion167 hp)

theorem goodRegion169 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt169) :=
  adopt_good hp Bare.checkRegion169

theorem goodRegion170 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt170) :=
  adopt_good hp Bare.checkRegion170

theorem goodRegion171 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt171) :=
  adopt_good hp Bare.checkRegion171

theorem goodRegion172 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt172) :=
  adopt_good hp Bare.checkRegion172

theorem goodRegion173 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt173) :=
  join_tree 2 (adopt_combined Bare.checkMerge173) (goodRegion171 hp) (goodRegion172 hp)

theorem goodRegion174 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt174) :=
  join_tree 1 (adopt_combined Bare.checkMerge174) (goodRegion170 hp) (goodRegion173 hp)

theorem goodRegion175 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt175) :=
  join_tree 4 (adopt_combined Bare.checkMerge175) (goodRegion169 hp) (goodRegion174 hp)

theorem goodRegion176 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt176) :=
  join_tree 3 (adopt_combined Bare.checkMerge176) (goodRegion168 hp) (goodRegion175 hp)

theorem goodRegion177 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt177) :=
  adopt_good hp Bare.checkRegion177

theorem goodRegion178 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt178) :=
  adopt_good hp Bare.checkRegion178

theorem goodRegion179 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt179) :=
  join_tree 3 (adopt_combined Bare.checkMerge179) (goodRegion177 hp) (goodRegion178 hp)

theorem goodRegion180 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt180) :=
  join_tree 2 (adopt_combined Bare.checkMerge180) (goodRegion176 hp) (goodRegion179 hp)

theorem goodRegion181 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt181) :=
  join_tree 1 (adopt_combined Bare.checkMerge181) (goodRegion161 hp) (goodRegion180 hp)

theorem goodRegion182 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt182) :=
  join_tree 2 (adopt_combined Bare.checkMerge182) (goodRegion156 hp) (goodRegion181 hp)

theorem goodRegion183 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt183) :=
  adopt_good hp Bare.checkRegion183

theorem goodRegion184 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt184) :=
  adopt_good hp Bare.checkRegion184

theorem goodRegion185 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt185) :=
  adopt_good hp Bare.checkRegion185

theorem goodRegion186 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt186) :=
  adopt_good hp Bare.checkRegion186

theorem goodRegion187 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt187) :=
  adopt_good hp Bare.checkRegion187

theorem goodRegion188 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt188) :=
  adopt_good hp Bare.checkRegion188

theorem goodRegion189 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt189) :=
  join_tree 3 (adopt_combined Bare.checkMerge189) (goodRegion187 hp) (goodRegion188 hp)

theorem goodRegion190 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt190) :=
  join_tree 4 (adopt_combined Bare.checkMerge190) (goodRegion186 hp) (goodRegion189 hp)

theorem goodRegion191 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt191) :=
  join_tree 2 (adopt_combined Bare.checkMerge191) (goodRegion185 hp) (goodRegion190 hp)

theorem goodRegion192 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt192) :=
  join_tree 1 (adopt_combined Bare.checkMerge192) (goodRegion184 hp) (goodRegion191 hp)

theorem goodRegion193 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt193) :=
  join_tree 2 (adopt_combined Bare.checkMerge193) (goodRegion183 hp) (goodRegion192 hp)

theorem goodRegion194 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt194) :=
  join_tree 3 (adopt_combined Bare.checkMerge194) (goodRegion182 hp) (goodRegion193 hp)

theorem goodRegion195 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt195) :=
  adopt_good hp Bare.checkRegion195

theorem goodRegion196 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt196) :=
  adopt_good hp Bare.checkRegion196

theorem goodRegion197 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt197) :=
  adopt_good hp Bare.checkRegion197

theorem goodRegion198 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt198) :=
  join_tree 3 (adopt_combined Bare.checkMerge198) (goodRegion196 hp) (goodRegion197 hp)

theorem goodRegion199 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt199) :=
  adopt_good hp Bare.checkRegion199

theorem goodRegion200 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt200) :=
  join_tree 2 (adopt_combined Bare.checkMerge200) (goodRegion198 hp) (goodRegion199 hp)

theorem goodRegion201 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt201) :=
  adopt_good hp Bare.checkRegion201

theorem goodRegion202 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt202) :=
  adopt_good hp Bare.checkRegion202

theorem goodRegion203 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt203) :=
  adopt_good hp Bare.checkRegion203

theorem goodRegion204 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt204) :=
  join_tree 2 (adopt_combined Bare.checkMerge204) (goodRegion202 hp) (goodRegion203 hp)

theorem goodRegion205 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt205) :=
  join_tree 1 (adopt_combined Bare.checkMerge205) (goodRegion201 hp) (goodRegion204 hp)

theorem goodRegion206 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt206) :=
  adopt_good hp Bare.checkRegion206

theorem goodRegion207 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt207) :=
  join_tree 4 (adopt_combined Bare.checkMerge207) (goodRegion205 hp) (goodRegion206 hp)

theorem goodRegion208 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt208) :=
  adopt_good hp Bare.checkRegion208

theorem goodRegion209 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt209) :=
  join_tree 3 (adopt_combined Bare.checkMerge209) (goodRegion207 hp) (goodRegion208 hp)

theorem goodRegion210 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt210) :=
  adopt_good hp Bare.checkRegion210

theorem goodRegion211 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt211) :=
  adopt_good hp Bare.checkRegion211

theorem goodRegion212 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt212) :=
  join_tree 3 (adopt_combined Bare.checkMerge212) (goodRegion210 hp) (goodRegion211 hp)

theorem goodRegion213 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt213) :=
  join_tree 2 (adopt_combined Bare.checkMerge213) (goodRegion209 hp) (goodRegion212 hp)

theorem goodRegion214 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt214) :=
  join_tree 1 (adopt_combined Bare.checkMerge214) (goodRegion200 hp) (goodRegion213 hp)

theorem goodRegion215 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt215) :=
  join_tree 2 (adopt_combined Bare.checkMerge215) (goodRegion195 hp) (goodRegion214 hp)

theorem goodRegion216 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt216) :=
  adopt_good hp Bare.checkRegion216

theorem goodRegion217 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt217) :=
  adopt_good hp Bare.checkRegion217

theorem goodRegion218 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt218) :=
  adopt_good hp Bare.checkRegion218

theorem goodRegion219 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt219) :=
  adopt_good hp Bare.checkRegion219

theorem goodRegion220 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt220) :=
  join_tree 2 (adopt_combined Bare.checkMerge220) (goodRegion218 hp) (goodRegion219 hp)

theorem goodRegion221 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt221) :=
  join_tree 1 (adopt_combined Bare.checkMerge221) (goodRegion217 hp) (goodRegion220 hp)

theorem goodRegion222 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt222) :=
  join_tree 2 (adopt_combined Bare.checkMerge222) (goodRegion216 hp) (goodRegion221 hp)

theorem goodRegion223 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt223) :=
  join_tree 3 (adopt_combined Bare.checkMerge223) (goodRegion215 hp) (goodRegion222 hp)

theorem goodRegion224 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt224) :=
  join_tree 4 (adopt_combined Bare.checkMerge224) (goodRegion194 hp) (goodRegion223 hp)

theorem goodRegion225 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt225) :=
  adopt_good hp Bare.checkRegion225

theorem goodRegion226 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt226) :=
  adopt_good hp Bare.checkRegion226

theorem goodRegion227 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt227) :=
  join_tree 1 (adopt_combined Bare.checkMerge227) (goodRegion225 hp) (goodRegion226 hp)

theorem goodRegion228 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt228) :=
  adopt_good hp Bare.checkRegion228

theorem goodRegion229 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt229) :=
  join_tree 2 (adopt_combined Bare.checkMerge229) (goodRegion227 hp) (goodRegion228 hp)

theorem goodRegion230 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt230) :=
  adopt_good hp Bare.checkRegion230

theorem goodRegion231 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt231) :=
  adopt_good hp Bare.checkRegion231

theorem goodRegion232 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt232) :=
  join_tree 1 (adopt_combined Bare.checkMerge232) (goodRegion230 hp) (goodRegion231 hp)

theorem goodRegion233 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt233) :=
  adopt_good hp Bare.checkRegion233

theorem goodRegion234 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt234) :=
  join_tree 2 (adopt_combined Bare.checkMerge234) (goodRegion232 hp) (goodRegion233 hp)

theorem goodRegion235 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt235) :=
  join_tree 3 (adopt_combined Bare.checkMerge235) (goodRegion229 hp) (goodRegion234 hp)

theorem goodRegion236 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt236) :=
  adopt_good hp Bare.checkRegion236

theorem goodRegion237 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt237) :=
  adopt_good hp Bare.checkRegion237

theorem goodRegion238 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt238) :=
  join_tree 1 (adopt_combined Bare.checkMerge238) (goodRegion236 hp) (goodRegion237 hp)

theorem goodRegion239 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt239) :=
  adopt_good hp Bare.checkRegion239

theorem goodRegion240 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt240) :=
  join_tree 2 (adopt_combined Bare.checkMerge240) (goodRegion238 hp) (goodRegion239 hp)

theorem goodRegion241 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt241) :=
  adopt_good hp Bare.checkRegion241

theorem goodRegion242 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt242) :=
  adopt_good hp Bare.checkRegion242

theorem goodRegion243 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt243) :=
  join_tree 2 (adopt_combined Bare.checkMerge243) (goodRegion241 hp) (goodRegion242 hp)

theorem goodRegion244 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt244) :=
  join_tree 3 (adopt_combined Bare.checkMerge244) (goodRegion240 hp) (goodRegion243 hp)

theorem goodRegion245 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt245) :=
  join_tree 4 (adopt_combined Bare.checkMerge245) (goodRegion235 hp) (goodRegion244 hp)

theorem goodRegion246 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt246) :=
  join_tree 2 (adopt_combined Bare.checkMerge246) (goodRegion224 hp) (goodRegion245 hp)

theorem goodRegion247 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt247) :=
  join_tree 3 (adopt_combined Bare.checkMerge247) (goodRegion153 hp) (goodRegion246 hp)

theorem goodRegion248 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt248) :=
  join_tree 4 (adopt_combined Bare.checkMerge248) (goodRegion76 hp) (goodRegion247 hp)

theorem goodRegion249 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt249) :=
  join_tree 2 (adopt_combined Bare.checkMerge249) (goodRegion75 hp) (goodRegion248 hp)

theorem goodRegion250 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt250) :=
  join_tree 3 (adopt_combined Bare.checkMerge250) (goodRegion64 hp) (goodRegion249 hp)

theorem goodRegion251 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt251) :=
  adopt_good hp Bare.checkRegion251

theorem goodRegion252 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt252) :=
  adopt_good hp Bare.checkRegion252

theorem goodRegion253 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt253) :=
  adopt_good hp Bare.checkRegion253

theorem goodRegion254 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt254) :=
  adopt_good hp Bare.checkRegion254

theorem goodRegion255 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt255) :=
  join_tree 3 (adopt_combined Bare.checkMerge255) (goodRegion253 hp) (goodRegion254 hp)

theorem goodRegion256 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt256) :=
  adopt_good hp Bare.checkRegion256

theorem goodRegion257 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt257) :=
  join_tree 4 (adopt_combined Bare.checkMerge257) (goodRegion255 hp) (goodRegion256 hp)

theorem goodRegion258 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt258) :=
  adopt_good hp Bare.checkRegion258

theorem goodRegion259 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt259) :=
  join_tree 2 (adopt_combined Bare.checkMerge259) (goodRegion257 hp) (goodRegion258 hp)

theorem goodRegion260 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt260) :=
  join_tree 3 (adopt_combined Bare.checkMerge260) (goodRegion252 hp) (goodRegion259 hp)

theorem goodRegion261 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt261) :=
  adopt_good hp Bare.checkRegion261

theorem goodRegion262 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt262) :=
  join_tree 4 (adopt_combined Bare.checkMerge262) (goodRegion260 hp) (goodRegion261 hp)

theorem goodRegion263 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt263) :=
  join_tree 2 (adopt_combined Bare.checkMerge263) (goodRegion251 hp) (goodRegion262 hp)

theorem goodRegion264 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt264) :=
  adopt_good hp Bare.checkRegion264

theorem goodRegion265 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt265) :=
  adopt_good hp Bare.checkRegion265

theorem goodRegion266 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt266) :=
  adopt_good hp Bare.checkRegion266

theorem goodRegion267 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt267) :=
  adopt_good hp Bare.checkRegion267

theorem goodRegion268 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt268) :=
  join_tree 2 (adopt_combined Bare.checkMerge268) (goodRegion266 hp) (goodRegion267 hp)

theorem goodRegion269 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt269) :=
  adopt_good hp Bare.checkRegion269

theorem goodRegion270 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt270) :=
  join_tree 1 (adopt_combined Bare.checkMerge270) (goodRegion268 hp) (goodRegion269 hp)

theorem goodRegion271 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt271) :=
  join_tree 2 (adopt_combined Bare.checkMerge271) (goodRegion265 hp) (goodRegion270 hp)

theorem goodRegion272 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt272) :=
  adopt_good hp Bare.checkRegion272

theorem goodRegion273 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt273) :=
  adopt_good hp Bare.checkRegion273

theorem goodRegion274 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt274) :=
  adopt_good hp Bare.checkRegion274

theorem goodRegion275 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt275) :=
  join_tree 1 (adopt_combined Bare.checkMerge275) (goodRegion273 hp) (goodRegion274 hp)

theorem goodRegion276 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt276) :=
  join_tree 2 (adopt_combined Bare.checkMerge276) (goodRegion272 hp) (goodRegion275 hp)

theorem goodRegion277 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt277) :=
  join_tree 3 (adopt_combined Bare.checkMerge277) (goodRegion271 hp) (goodRegion276 hp)

theorem goodRegion278 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt278) :=
  adopt_good hp Bare.checkRegion278

theorem goodRegion279 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt279) :=
  join_tree 4 (adopt_combined Bare.checkMerge279) (goodRegion277 hp) (goodRegion278 hp)

theorem goodRegion280 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt280) :=
  adopt_good hp Bare.checkRegion280

theorem goodRegion281 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt281) :=
  adopt_good hp Bare.checkRegion281

theorem goodRegion282 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt282) :=
  adopt_good hp Bare.checkRegion282

theorem goodRegion283 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt283) :=
  join_tree 1 (adopt_combined Bare.checkMerge283) (goodRegion281 hp) (goodRegion282 hp)

theorem goodRegion284 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt284) :=
  adopt_good hp Bare.checkRegion284

theorem goodRegion285 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt285) :=
  join_tree 2 (adopt_combined Bare.checkMerge285) (goodRegion283 hp) (goodRegion284 hp)

theorem goodRegion286 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt286) :=
  join_tree 3 (adopt_combined Bare.checkMerge286) (goodRegion280 hp) (goodRegion285 hp)

theorem goodRegion287 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt287) :=
  adopt_good hp Bare.checkRegion287

theorem goodRegion288 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt288) :=
  join_tree 4 (adopt_combined Bare.checkMerge288) (goodRegion286 hp) (goodRegion287 hp)

theorem goodRegion289 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt289) :=
  join_tree 2 (adopt_combined Bare.checkMerge289) (goodRegion279 hp) (goodRegion288 hp)

theorem goodRegion290 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt290) :=
  adopt_good hp Bare.checkRegion290

theorem goodRegion291 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt291) :=
  adopt_good hp Bare.checkRegion291

theorem goodRegion292 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt292) :=
  adopt_good hp Bare.checkRegion292

theorem goodRegion293 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt293) :=
  join_tree 1 (adopt_combined Bare.checkMerge293) (goodRegion291 hp) (goodRegion292 hp)

theorem goodRegion294 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt294) :=
  adopt_good hp Bare.checkRegion294

theorem goodRegion295 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt295) :=
  join_tree 2 (adopt_combined Bare.checkMerge295) (goodRegion293 hp) (goodRegion294 hp)

theorem goodRegion296 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt296) :=
  adopt_good hp Bare.checkRegion296

theorem goodRegion297 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt297) :=
  join_tree 3 (adopt_combined Bare.checkMerge297) (goodRegion295 hp) (goodRegion296 hp)

theorem goodRegion298 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt298) :=
  adopt_good hp Bare.checkRegion298

theorem goodRegion299 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt299) :=
  join_tree 4 (adopt_combined Bare.checkMerge299) (goodRegion297 hp) (goodRegion298 hp)

theorem goodRegion300 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt300) :=
  join_tree 2 (adopt_combined Bare.checkMerge300) (goodRegion290 hp) (goodRegion299 hp)

theorem goodRegion301 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt301) :=
  join_tree 3 (adopt_combined Bare.checkMerge301) (goodRegion289 hp) (goodRegion300 hp)

theorem goodRegion302 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt302) :=
  adopt_good hp Bare.checkRegion302

theorem goodRegion303 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt303) :=
  join_tree 4 (adopt_combined Bare.checkMerge303) (goodRegion301 hp) (goodRegion302 hp)

theorem goodRegion304 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt304) :=
  join_tree 2 (adopt_combined Bare.checkMerge304) (goodRegion264 hp) (goodRegion303 hp)

theorem goodRegion305 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt305) :=
  join_tree 3 (adopt_combined Bare.checkMerge305) (goodRegion263 hp) (goodRegion304 hp)

theorem goodRegion306 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt306) :=
  join_tree 4 (adopt_combined Bare.checkMerge306) (goodRegion250 hp) (goodRegion305 hp)

theorem goodRegion307 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt307) :=
  adopt_good hp Bare.checkRegion307

theorem goodRegion308 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt308) :=
  adopt_good hp Bare.checkRegion308

theorem goodRegion309 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt309) :=
  adopt_good hp Bare.checkRegion309

theorem goodRegion310 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt310) :=
  adopt_good hp Bare.checkRegion310

theorem goodRegion311 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt311) :=
  adopt_good hp Bare.checkRegion311

theorem goodRegion312 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt312) :=
  join_tree 3 (adopt_combined Bare.checkMerge312) (goodRegion310 hp) (goodRegion311 hp)

theorem goodRegion313 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt313) :=
  adopt_good hp Bare.checkRegion313

theorem goodRegion314 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt314) :=
  join_tree 4 (adopt_combined Bare.checkMerge314) (goodRegion312 hp) (goodRegion313 hp)

theorem goodRegion315 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt315) :=
  join_tree 2 (adopt_combined Bare.checkMerge315) (goodRegion309 hp) (goodRegion314 hp)

theorem goodRegion316 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt316) :=
  adopt_good hp Bare.checkRegion316

theorem goodRegion317 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt317) :=
  join_tree 3 (adopt_combined Bare.checkMerge317) (goodRegion315 hp) (goodRegion316 hp)

theorem goodRegion318 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt318) :=
  join_tree 4 (adopt_combined Bare.checkMerge318) (goodRegion308 hp) (goodRegion317 hp)

theorem goodRegion319 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt319) :=
  join_tree 2 (adopt_combined Bare.checkMerge319) (goodRegion307 hp) (goodRegion318 hp)

theorem goodRegion320 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt320) :=
  adopt_good hp Bare.checkRegion320

theorem goodRegion321 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt321) :=
  adopt_good hp Bare.checkRegion321

theorem goodRegion322 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt322) :=
  adopt_good hp Bare.checkRegion322

theorem goodRegion323 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt323) :=
  adopt_good hp Bare.checkRegion323

theorem goodRegion324 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt324) :=
  adopt_good hp Bare.checkRegion324

theorem goodRegion325 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt325) :=
  adopt_good hp Bare.checkRegion325

theorem goodRegion326 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt326) :=
  join_tree 1 (adopt_combined Bare.checkMerge326) (goodRegion324 hp) (goodRegion325 hp)

theorem goodRegion327 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt327) :=
  join_tree 2 (adopt_combined Bare.checkMerge327) (goodRegion323 hp) (goodRegion326 hp)

theorem goodRegion328 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt328) :=
  join_tree 3 (adopt_combined Bare.checkMerge328) (goodRegion322 hp) (goodRegion327 hp)

theorem goodRegion329 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt329) :=
  adopt_good hp Bare.checkRegion329

theorem goodRegion330 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt330) :=
  join_tree 4 (adopt_combined Bare.checkMerge330) (goodRegion328 hp) (goodRegion329 hp)

theorem goodRegion331 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt331) :=
  join_tree 2 (adopt_combined Bare.checkMerge331) (goodRegion321 hp) (goodRegion330 hp)

theorem goodRegion332 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt332) :=
  adopt_good hp Bare.checkRegion332

theorem goodRegion333 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt333) :=
  join_tree 3 (adopt_combined Bare.checkMerge333) (goodRegion331 hp) (goodRegion332 hp)

theorem goodRegion334 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt334) :=
  adopt_good hp Bare.checkRegion334

theorem goodRegion335 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt335) :=
  join_tree 4 (adopt_combined Bare.checkMerge335) (goodRegion333 hp) (goodRegion334 hp)

theorem goodRegion336 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt336) :=
  join_tree 2 (adopt_combined Bare.checkMerge336) (goodRegion320 hp) (goodRegion335 hp)

theorem goodRegion337 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt337) :=
  join_tree 3 (adopt_combined Bare.checkMerge337) (goodRegion319 hp) (goodRegion336 hp)

theorem goodRegion338 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt338) :=
  adopt_good hp Bare.checkRegion338

theorem goodRegion339 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt339) :=
  join_tree 4 (adopt_combined Bare.checkMerge339) (goodRegion337 hp) (goodRegion338 hp)

theorem goodRegion340 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt340) :=
  join_tree 3 (adopt_combined Bare.checkMerge340) (goodRegion306 hp) (goodRegion339 hp)

theorem exits_checked (hp : p.σ=5) : Settled p topTile := goodRegion340 hp

theorem tables_checked (hp : p.σ=5) : RealTables p pageLine :=
  tables_of_settled hp (exits_checked hp)

end Wits.Gaussian.V14.Geo

end

-- V14GeoChecked 9dc747c24e74a5a47514bd6e60144a0b7c10de9736f5356d5fb8e04447805e8a
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Location Marked
variable {T : ℝ → ℝ}

theorem numerical_checked (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5) :
    Numerical p T :=
  numerical_from_tables ht hk hp (tables_checked hp)

theorem branches_certified (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.Envelope.Collar.Checks) :
    Count (R (p.fit T)) ∧ Side (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Side (fun x => R (p.fit T) (-x)) U :=
  branches_from_tables ht hk hp hh (tables_checked hp)

theorem regular_certified (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.Envelope.Collar.Checks) :
    PacketEstimate.MainAndOuter (R (p.fit T)) T ∧
      ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
        PacketEstimate.MainAndOuter (R (p.fit U)) U :=
  PacketEstimate.E12_from_tables ht hk hp hh (tables_checked hp)

end Wits.Gaussian.V14.Geo

end
end
end
