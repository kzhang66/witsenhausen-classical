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

