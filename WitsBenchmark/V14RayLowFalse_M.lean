/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14RayFastStripProof



public import WitsBenchmark.V14RayQuick

public import WitsBenchmark.V14RayFastReady

/- Source module: V14RayFastLowBlocks -/
@[expose] public section

/-! **Sums of the low test in blocks of twenty-five.** -/
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
set_option autoImplicit false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
def lblk (v T B : Nat) : Nat := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 0) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 0) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 0) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 0) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 0) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 48) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 128) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 128) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 48) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 128) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 96) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 256) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 256) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 96) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 256) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 144) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 384) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 384) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 144) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 384) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 192) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 512) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 512) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 192) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 512) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 240) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 640) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 640) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 240) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 640) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 288) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 768) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 768) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 288) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 768) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 336) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 896) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 896) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 336) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 896) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 384) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 1024) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 1024) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 384) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 1024) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 432) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 1152) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 1152) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 432) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 1152) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 480) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 1280) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 1280) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 480) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 1280) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 528) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 1408) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 1408) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 528) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 1408) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 576) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 1536) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 1536) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 576) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 1536) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 624) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 1664) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 1664) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 624) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 1664) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 672) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 1792) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 1792) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 672) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 1792) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 720) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 1920) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 1920) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 720) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 1920) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 768) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 2048) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 2048) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 768) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 2048) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 816) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 2176) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 2176) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 816) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 2176) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 864) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 2304) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 2304) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 864) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 2304) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 912) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 2432) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 2432) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 912) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 2432) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 960) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 2560) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 2560) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 960) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 2560) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 1008) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 2688) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 2688) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 1008) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 2688) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 1056) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 2816) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 2816) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 1056) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 2816) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 1104) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 2944) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 2944) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 1104) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 2944) 340282366920938463463374607431768211455) 8589934591)) 2)))
    (Nat.mul (Nat.div (Nat.mul (Nat.land (Nat.shiftRight T 1152) 281474976710655) (Nat.shiftRight (Nat.land (Nat.shiftRight B 3072) 340282366920938463463374607431768211455) 33)) (Nat.add (Nat.shiftRight (Nat.land (Nat.shiftRight B 3072) 340282366920938463463374607431768211455) 33) (Nat.div (Nat.add (Nat.mul 63541143410104 (Nat.land (Nat.shiftRight T 1152) 281474976710655)) 9999999999) 10000000000))) (Nat.pow (Nat.sub v (Nat.land (Nat.land (Nat.shiftRight B 3072) 340282366920938463463374607431768211455) 8589934591)) 2)))
def litem (v T B o j : Nat) : Nat := lowRaw (normalAt T (Nat.add o j)) (packedP (lowAt B j)) (packedM (lowAt B j)) v
theorem lblk_eq (v T B : Nat) : lblk v T B = fold (litem v T B 0) 25 := by
  unfold litem
  simp only [show ∀ j, Nat.add 0 j = j from Nat.zero_add]
  rfl
def M₃ : Nat := 17218479456385750618067377696052635483579924745448689921733236816400740691241745619397484537236046173286370919031961587788584927290816661024991609882728717344659503471655990880884679896520055123906467064419056526231345685268240569209892573766037966584735183775739433978714578587782701380797240772477647874555986712746271362892227516205318914435913511141036261375
def M₄ : Nat := 1976906478982563993654226439837963340315390682625773828918265710158340601093951126756295848974613063099294244703164628428967968057547050608904859234600159014229329102195101574081057061661948106884800321129818693914608845281661462333814326544389741164009367602548103882724187831587394954463183137735657307019637359169290834318700453890617892714561362370427388384101316010134426924662084888461376218489653794242999053891151382465888482003300085676110173467997003494159830094271947506024974271953414706038068210170338961663202839203641120865263292248718692924915189291455200665479606951612257868495299167071771306894428954788679149900427954823300393640007649397742106635573828425752730305375232721339803871889299281134208211131341001135605446809477409979279627213188610112867929569789492640465736633925065052540962862027736312499143902692033755536952046162410311395501619568814547777271031259247973250866583116853615908352881305587297178183145388745781297002238181375
theorem M₃_eq : M₃ = 2^1200-1 := by decide +kernel
theorem M₄_eq : M₄ = 2^3200-1 := by decide +kernel
theorem normal_cut (x a c : Nat) (h : c < 25) : normalAt (Nat.land (Nat.shiftRight x (Nat.mul a 48)) M₃) c = normalAt x (a+c) := by
  unfold normalAt
  rw [M₃_eq,show (281474976710655:Nat) = 2^48-1 by decide +kernel]
  rw [show Nat.mul c 48 = c*48 from rfl,show Nat.mul a 48 = a*48 from rfl,show Nat.mul (a+c) 48 = (a+c)*48 from rfl,
    cut_bits x _ 0 _ _ _ (by omega),Nat.add_mul]
theorem low_cut (x a c : Nat) (h : c < 25) : lowAt (Nat.land (Nat.shiftRight x (Nat.mul a 128)) M₄) c = lowAt x (a+c) := by
  unfold lowAt
  rw [M₄_eq,show (340282366920938463463374607431768211455:Nat) = 2^128-1 by decide +kernel]
  rw [show Nat.mul c 128 = c*128 from rfl,show Nat.mul a 128 = a*128 from rfl,show Nat.mul (a+c) 128 = (a+c)*128 from rfl,
    cut_bits x _ 0 _ _ _ (by omega),Nat.add_mul]

def side (i : Bool) (b : Nat) : Nat := if i then pRight b else pLeft b
def lb (P s : Nat) : Nat := Nat.land (Nat.shiftRight P (Nat.mul (Nat.mul s 25) 128)) M₄
def lcut (P : Nat) (c : Nat) : List Nat → (List Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => List Nat → (List Nat → Bool) → Bool) (fun l k => k l) (fun b ih l k => frc (lb P b) fun x => ih (x::l) k) c
theorem lcut_eq (P : Nat) : ∀ (c : Nat) (l : List Nat) (k : List Nat → Bool), lcut P c l k = k ((List.range c).map (lb P) ++ l)
  | 0,_,_ => rfl
  | c+1,l,k => by
    show frc (lb P c) (fun x => lcut P c (x::l) k) = _
    rw [frc_eq,lcut_eq P c,List.range_succ,List.map_append,List.append_assoc]
    rfl
def lcuts (i : Bool) (c : Nat) : List (List Nat) → (List (List Nat) → Bool) → Bool :=
  Nat.rec (motive := fun _ => List (List Nat) → (List (List Nat) → Bool) → Bool) (fun l k => k l)
    (fun b ih l k => frc (side i b) fun P => lcut P 10 [] fun x => ih (x::l) k) c
theorem lcuts_eq (i : Bool) : ∀ (c : Nat) (l : List (List Nat)) (k : List (List Nat) → Bool),
    lcuts i c l k = k ((List.range c).map (fun b => (List.range 10).map (lb (side i b))) ++ l)
  | 0,_,_ => rfl
  | c+1,l,k => by
    show frc (side i c) (fun P => lcut P 10 [] fun x => lcuts i c (x::l) k) = _
    rw [frc_eq,lcut_eq,lcuts_eq i c,show List.range (c+1) = List.range c ++ [c] from List.range_succ,List.map_append,List.append_assoc,List.append_nil]
    rfl
noncomputable def lrun (F : Nat → Nat → Nat) (T : Nat) (L : List Nat) : (o s : Nat) → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (o s : Nat) → (Nat → Bool) → Bool) (fun _ s k => k s)
    (fun B _ ih o s k => frc (Nat.land (Nat.shiftRight T (Nat.mul o 48)) M₃) fun X => frc (Nat.add s (F X B)) fun s => frc (Nat.add o 25) fun o => ih o s k) L
theorem lrun_cons (F : Nat → Nat → Nat) (T B : Nat) (L : List Nat) (o s : Nat) (k : Nat → Bool) : lrun F T (B::L) o s k =
    lrun F T L (Nat.add o 25) (Nat.add s (F (Nat.land (Nat.shiftRight T (Nat.mul o 48)) M₃) B)) k := by
  show frc (Nat.land (Nat.shiftRight T (Nat.mul o 48)) M₃) (fun X => frc (Nat.add s (F X B)) fun s => frc (Nat.add o 25) fun o => lrun F T L o s k) = _
  rw [frc_eq,frc_eq,frc_eq]
theorem lrun_eq (F : Nat → Nat → Nat) (T : Nat) (C : Nat → Nat) (g : Nat → Nat) (o₀ s₀ : Nat) (k : Nat → Bool)
    (H : ∀ b, F (Nat.land (Nat.shiftRight T (Nat.mul (o₀+25*b) 48)) M₃) (C b) = fold (fun r => g (25*b+r)) 25) (c b s : Nat) (h : s = s₀+fold g (25*b)) :
    lrun F T ((List.range' b c).map C) (o₀+25*b) s k = k (s₀+fold g (25*(b+c))) := by
  induction c generalizing b s with
  | zero => rw [h]; rfl
  | succ c ih =>
    rw [List.range'_succ,List.map_cons,lrun_cons,H]
    have e : Nat.add (o₀+25*b) 25 = o₀+25*(b+1) := by show o₀+25*b+25 = _; omega
    rw [e,ih (b+1) _ ?_,show b+1+c = b+(c+1) by omega]
    rw [show 25*(b+1) = 25*b+25 by omega,fold_add,←Nat.add_assoc,←h]
    rfl
theorem litem_cut (v T P o b r : Nat) (hr : r < 25) :
    litem v (Nat.land (Nat.shiftRight T (Nat.mul (o+25*b) 48)) M₃) (lb P b) 0 r = litem v T P o (25*b+r) := by
  have h₁ : normalAt (Nat.land (Nat.shiftRight T (Nat.mul (o+25*b) 48)) M₃) (Nat.add 0 r) = normalAt T (Nat.add o (25*b+r)) := by
    rw [show Nat.add 0 r = r from Nat.zero_add r,normal_cut _ _ _ hr,Nat.add_assoc]
    rfl
  have h₂ : lowAt (lb P b) r = lowAt P (25*b+r) := by
    unfold lb
    rw [low_cut _ _ _ hr,show Nat.mul b 25 = 25*b from Nat.mul_comm b 25]
  unfold litem
  rw [h₁,h₂]
theorem lblk_cut (v T P o b : Nat) :
    lblk v (Nat.land (Nat.shiftRight T (Nat.mul (o+25*b) 48)) M₃) (lb P b) = fold (fun r => litem v T P o (25*b+r)) 25 := by
  rw [lblk_eq]
  exact fold_congr' _ fun r hr => litem_cut v T P o b r hr
noncomputable def lall (p o v : Nat) (L : List (List Nat)) : (b s : Nat) → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (b s : Nat) → (Nat → Bool) → Bool) (fun _ s k => k s)
    (fun B _ ih b s k => frc (parity p b) fun T => lrun (lblk v) T B o s fun s => frc (Nat.succ b) fun b => ih b s k) L
theorem lall_cons (p o v : Nat) (B : List Nat) (L : List (List Nat)) (b s : Nat) (k : Nat → Bool) : lall p o v (B::L) b s k =
    lrun (lblk v) (parity p b) B o s fun s => lall p o v L (Nat.succ b) s k := by
  show frc (parity p b) (fun T => lrun (lblk v) T B o s fun s => frc (Nat.succ b) fun b => lall p o v L b s k) = _
  rw [frc_eq]
def parts (i : Bool) (b : Nat) : List Nat := (List.range 10).map (lb (side i b))
theorem parts_run (i : Bool) (p b o v s : Nat) (k : Nat → Bool) : lrun (lblk v) (parity p b) (parts i b) o s k = k (s+tally (parity p b) (side i b) o v) := by
  have := lrun_eq (lblk v) (parity p b) (lb (side i b)) (litem v (parity p b) (side i b) o) o s k (lblk_cut v _ _ o) 10 0 s rfl
  rw [←List.range_eq_range'] at this
  exact this
theorem lall_eq (i : Bool) (p o v : Nat) (k : Nat → Bool) (c b s : Nat) (h : s = fold (fun b => tally (parity p b) (side i b) o v) b) :
    lall p o v ((List.range' b c).map (parts i)) b s k = k (fold (fun b => tally (parity p b) (side i b) o v) (b+c)) := by
  induction c generalizing b s with
  | zero => rw [h]; rfl
  | succ c ih =>
    rw [List.range'_succ,List.map_cons,lall_cons,parts_run,show b+(c+1) = b+1+c by omega]
    exact ih (b+1) _ (by rw [h]; rfl)
def pays (i : Bool) (n X : Nat) : Bool :=
  let k := peak (left i) (44490+n) 40
  decide ((left i k+3725)*lowDen ≤ 4*dist (44490+n) (49400+25*k)^2*lowDen + 99992*X)
theorem cost_pays (i : Bool) (n : Nat) : cost i n = pays i n (total i n) := rfl
theorem total_side (i : Bool) (n : Nat) : total i n = fold (fun b => tally (parity ((480-n)%2) b) (side i b) ((480-n)/2) (100000*(44490+n))) 30 := rfl
noncomputable def due1 (i : Bool) (L : List (List Nat)) (n : Nat) : Bool := frc (Nat.sub 480 n) fun d => frc (Nat.mod d 2) fun p => frc (Nat.div d 2) fun o =>
    frc (Nat.mul 100000 (Nat.add 44490 n)) fun v => lall p o v L 0 0 fun X => pays i n X
theorem due1_eq (i : Bool) (n : Nat) : due1 i ((List.range 30).map (parts i)) n = cost i n := by
  unfold due1
  rw [frc_eq,frc_eq,frc_eq,frc_eq,List.range_eq_range',lall_eq i _ _ _ _ 30 0 0 rfl,cost_pays,total_side,Nat.zero_add]
  rfl
noncomputable def dgo (i : Bool) (L : List (List Nat)) (c : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih n => cond (due1 i L n) (frc (Nat.succ n) ih) false) c
theorem dgo_ok {i : Bool} {L : List (List Nat)} (hL : ∀ n, due1 i L n = cost i n) : ∀ {c a : Nat}, dgo i L c a = true → Span (cost i) a (a+c)
  | 0,a,_ => by intro k h₁ h₂; omega
  | c+1,a,h => by
    have h₀ : cond (due1 i L a) (frc (Nat.succ a) (dgo i L c)) false = true := h
    obtain ⟨h₁,h₂⟩ := of_cond h₀
    rw [frc_eq] at h₂
    intro k h₃ h₄
    rcases Nat.eq_or_lt_of_le h₃ with q|q
    · rw [←q,←hL]; exact h₁
    · exact dgo_ok hL h₂ k q (by omega)
noncomputable def dues (i : Bool) (a c : Nat) : Bool := lcuts i 30 [] fun L => dgo i L c a
theorem dues_ok {i : Bool} {a c : Nat} (h : dues i a c = true) : Span (cost i) a (a+c) := by
  unfold dues at h
  rw [lcuts_eq,List.append_nil] at h
  exact dgo_ok (due1_eq i) h
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/- Source module: V14NewInnerLow00_M -/
@[expose] public section

/-! ### V14NewInnerLow00 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due100_run : dues true 311 16 = true := by decide +kernel
theorem due100 : Span (lowCheck true) 311 327 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due100_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow01 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due101_run : dues true 327 16 = true := by decide +kernel
theorem due101 : Span (lowCheck true) 327 343 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due101_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow02 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due102_run : dues true 343 16 = true := by decide +kernel
theorem due102 : Span (lowCheck true) 343 359 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due102_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow03 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due103_run : dues true 359 16 = true := by decide +kernel
theorem due103 : Span (lowCheck true) 359 375 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due103_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow04 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due104_run : dues true 375 16 = true := by decide +kernel
theorem due104 : Span (lowCheck true) 375 391 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due104_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow05 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due105_run : dues true 391 16 = true := by decide +kernel
theorem due105 : Span (lowCheck true) 391 407 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due105_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow06 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due106_run : dues true 407 16 = true := by decide +kernel
theorem due106 : Span (lowCheck true) 407 423 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due106_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow07 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due107_run : dues true 423 16 = true := by decide +kernel
theorem due107 : Span (lowCheck true) 423 439 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due107_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow08 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due108_run : dues true 439 16 = true := by decide +kernel
theorem due108 : Span (lowCheck true) 439 455 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due108_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow09 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due109_run : dues true 455 16 = true := by decide +kernel
theorem due109 : Span (lowCheck true) 455 471 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due109_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerLow10 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due110_run : dues true 471 9 = true := by decide +kernel
theorem due110 : Span (lowCheck true) 471 480 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due110_run)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue000 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due000_run : dues false 311 16 = true := by decide +kernel
theorem due000 : Span (lowCheck false) 311 327 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due000_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue001 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due001_run : dues false 327 16 = true := by decide +kernel
theorem due001 : Span (lowCheck false) 327 343 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due001_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue002 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due002_run : dues false 343 16 = true := by decide +kernel
theorem due002 : Span (lowCheck false) 343 359 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due002_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end
end

/- Source module: V14RayNatural -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def lowDen : ℕ := 10^21*500*100000
def highDen : ℕ := 10^21*100*100000^2

def charge (p : Row) (v k debit denom credit : ℕ) :=
  decide ((p k+debit)*denom ≤ 4*dist v (49400+25*k)^2*denom + credit)

def lowTest (i : Bool) (n : ℕ) :=
  charge (L i) (44490+n) (peak (L i) (44490+n) 40) 3725 lowDen (99992 * lowInt i n)
def highTest (i : Bool) (m n : ℕ) :=
  charge (H i m) (49500+n) (peak (H i m) (49500+n) 200) 6825 highDen
    (99987 * 99930 * highInt i m n)

def Checks := ∀ i,
  (∀ n, 81 ≤ n → n < 5011 → lowTest i n = true) ∧
  (∀ m ≤ 9, ∀ n < 5844, highTest i m n = true)

theorem demand (p : Row) (v k : ℕ) :
    request p v k = ((p k:ℝ)+625-4*(dist v (49400+25*k):ℝ)^2)/10^8 := by
  have hs := dist_sq v (49400+25*k)
  unfold request reading knot
  rw [show classical.k=(1:ℝ)/5 from rfl]
  push_cast at hs
  linarith only [hs]

theorem real_charge {p : Row} {v k debit denom credit : ℕ}
    (h : charge p v k debit denom credit = true) (hd : 0 < (denom:ℝ)) :
    request p v k + ((debit:ℝ)-625)/10^8 ≤ (credit:ℝ) / ((denom:ℝ)*10^8) := by
  unfold charge at h
  have he := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true h)
  push_cast at he
  rw [demand,le_div_iff₀ (by positivity)]
  linarith only [he]

theorem bill_from_checks (h : Checks) (i : Bool) : Bills i := by
  constructor
  · intro n ha hb
    have hc := (h i).1 n ha hb
    unfold lowTest at hc
    have he := real_charge hc (by norm_num [lowDen])
    refine le_trans ?_ (cost_low i n)
    unfold lowDen at he
    push_cast at he
    linarith only [he]
  intro m hm n hn
  have hc := (h i).2 m hm n hn
  unfold highTest at hc
  have he := real_charge hc (by norm_num [highDen])
  refine le_trans ?_ (cost_high i m n)
  unfold highDen at he
  push_cast at he
  linarith only [he]

theorem finite_from_checks (h : Checks) : FiniteTests :=
  finite_of_knots fun i => knots_of_bills (bill_from_checks h i)

theorem exterior_from_checks (h : Checks) : FloorTests :=
  guarantee (finite_from_checks h)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayLowFast -/
@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Reference Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
def largeQuick (n : ℕ) := (Rule.C+2) * Rule.S / squareFull (Rule.S+stepSize n) + 1
def nearQuick (k : ℕ) :=
  if k ≤ 470000 then 8037588000000 * smallQuick (dist k 358980) else 0
def lowerQuick (i : Bool) (k : ℕ) :=
  coefA i * min (smallQuick (dist k (lowerLoc i))) (smallQuick (dist (k-20) (upperLoc i)))
def upperQuick (i : Bool) (k : ℕ) := coefB i * coefM i * largeQuick (dist k (lowerLoc i))
def densityQuick (i : Bool) (k : ℕ) :=
  10^13 * (1000 * nearQuick k + lowerQuick i k) / (1000 * Rule.S)
def meanQuick (i : Bool) (k : ℕ) :=
  if k < 445900 then
    let p := 10^13 * nearQuick k
    meanH i * 10000 - ((meanH i-359600)*10000*p / (p + upperQuick i k))
  else if k ≤ 470000 then meanH i * 10000 else meanG i * 10000
def lowQuick (i : Bool) (n k : ℕ) :=
  harmCode (normalQuick (dist (380010+20*k) (444900+10*n)))
    (densityQuick i (380020+20*k)) 63541143410104 *
    (10000*(444900+10*n)-meanQuick i (380020+20*k))^2
def batch (i : Bool) (n b : ℕ) := fold (fun k => lowQuick i n (b*250+k)) 250
def chunk128 (z b : ℕ) := (z >>> (128*b)) % 340282366920938463463374607431768211456

theorem largeQuick_eq (n : ℕ) : largeQuick n = large n := by
  rw [largeQuick,squareFull_eq,large,up]

theorem lowQuick_eq (i : Bool) (n k : ℕ) : lowQuick i n k = lowPart i n k := by
  simp only [lowQuick,lowPart,entry,normalQuick,normalCode,densityQuick,rawLow,
    meanQuick,meanCode,lowerQuick,lowerA,upperQuick,upperM,nearQuick,nearBase,
    largeQuick_eq,smallQuick_eq]

theorem batch_fold (i : Bool) (n b : ℕ) : fold (lowPart i n) (b*250) = fold (batch i n) b := by
  induction b with
  | zero => simp [fold]
  | succ b ih =>
    rw [fold_eq,fold_eq,Nat.succ_mul,sum_range_add,sum_range_succ (batch i n)]
    rw [fold_eq,fold_eq] at ih
    rw [ih,batch,fold_eq]
    simp only [lowQuick_eq]

theorem by_batches {i : Bool} {n z : ℕ} (h : ∀ b < 30, batch i n b = chunk128 z b) :
    lowInt i n = fold (chunk128 z) 30 := by
  change fold (lowPart i n) (30*250) = _
  rw [batch_fold,fold_eq,fold_eq]
  exact sum_congr rfl fun b hb => h b (mem_range.mp hb)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayFastDue003_M -/
@[expose] public section

/-! ### V14RayFastDue003 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due003_run : dues false 359 16 = true := by decide +kernel
theorem due003 : Span (lowCheck false) 359 375 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due003_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue004 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due004_run : dues false 375 16 = true := by decide +kernel
theorem due004 : Span (lowCheck false) 375 391 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due004_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue005 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due005_run : dues false 391 16 = true := by decide +kernel
theorem due005 : Span (lowCheck false) 391 407 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due005_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue006 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due006_run : dues false 407 16 = true := by decide +kernel
theorem due006 : Span (lowCheck false) 407 423 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due006_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue007 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due007_run : dues false 423 16 = true := by decide +kernel
theorem due007 : Span (lowCheck false) 423 439 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due007_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue008 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due008_run : dues false 439 16 = true := by decide +kernel
theorem due008 : Span (lowCheck false) 439 455 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due008_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14RayFastDue009 -/
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem due009_run : dues false 455 16 = true := by decide +kernel
theorem due009 : Span (lowCheck false) 455 471 :=
  due_of_cost covered _ (by decide) (by decide) (dues_ok due009_run)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end
end

/- Source module: V14RayLowFalse_M -/
@[expose] public section

/-! ### The two tight low tests, from the checked spans of the packed low test -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
namespace Fast.LowTwo
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option Elab.async false
variable {n k b : ℕ}

private theorem left_eq (i : Bool) : left i = L i := by cases i <;> rfl

private theorem peak_eq (p : ℕ → ℕ) (v r : ℕ) : peak p v r = Compact.peak p v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [peak,Compact.peak,ih]
    rfl

private theorem bell (h : Ready) {d : ℕ} (hd : d < 8200) :
    cachedLo d = smallQuick (10*d) ∧ cachedHi d = largeQuick (10*d) ∧
      cachedNormal d = normalQuick (10*d) := by
  have he := h.1 d (by omega) hd
  simp only [bellOK,Bool.and_eq_true,beq_iff_eq] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

private theorem observed (h : Ready) (i : Bool) (hb : b < 30) (hk : k < 250) :
    packedP (cachedLow i b k) = Integer.densityQuick i (380020+20*(b*250+k)) ∧
    packedM (cachedLow i b k) = Integer.meanQuick i (380020+20*(b*250+k)) := by
  have he := (h.2 i).2 (b*250+k) (by omega) (by omega)
  simp only [lowOK,Bool.and_eq_true,beq_iff_eq] at he
  rw [show (b*250+k)/250 = b by omega,show (b*250+k)%250 = k by omega] at he
  exact he

private theorem per_low (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480)
    (hb : b < 30) (hk : k < 250) :
    lowItem i n b k = lowQuick i n (b*250+k) := by
  let d := dist (38001+2*(b*250+k)) (44490+n)
  have ht := (bell h (show d < 8200 by unfold d dist;omega)).2.2
  have hd : 10*d = Integer.dist (380010+20*(b*250+k)) (444900+10*n) := by
    unfold d dist Integer.dist
    omega
  rw [hd] at ht
  unfold d at ht
  have ho := observed h i hb hk
  simp only [lowItem,lowQuick,ht,ho.1,ho.2,show 100000*(44490+n) =
    10000*(444900+10*n) by omega]
  rfl

private theorem nat_sum (f : ℕ → ℕ) (r : ℕ) : fold f r = ∑ j ∈ range r, f j := fold_eq f r

private theorem low_sum_eq (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480) :
    lowSum i n = lowInt i n := by
  unfold lowSum lowInt
  change _ = Compact.fold (lowPart i n) (30*250)
  rw [batch_fold,nat_sum,fold_eq]
  apply sum_congr rfl
  intro b hb
  rw [batch,nat_sum,fold_eq]
  exact sum_congr rfl (fun k hk => per_low h i ha hc (mem_range.mp hb) (mem_range.mp hk))

private theorem low_eq (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480) :
    lowCheck i n = lowTest i n := by
  simp only [lowCheck,lowTest,left_eq,peak_eq,low_sum_eq h i ha hc]
  rfl

end Fast.LowTwo

theorem low_tight_false : lowTest false 376 = true :=
  (Fast.LowTwo.low_eq Fast.ready false (by decide) (by decide)).symm.trans (Fast.due004 376 (by decide) (by decide))

theorem low_tight_true : lowTest true 384 = true :=
  (Fast.LowTwo.low_eq Fast.ready true (by decide) (by decide)).symm.trans (Fast.due104 384 (by decide) (by decide))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
