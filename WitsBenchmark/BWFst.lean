/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.P94Cover
public import WitsBenchmark.BWVerify
public import WitsBenchmark.BWInl



/- Source module: BWCov -/
@[expose] public section

/-! Fast form of `settled` of P94Cover (families P94Covered147 ... ): middle sum in raw operations, tail costs and stage price from BWDebitB. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Cov
open Wits.Gaussian.V14.P1B94.Debit Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
open BW BW.Debit
noncomputable section
def Sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
theorem Sm_eq (f : Nat → Nat) (n : Nat) : sumN f n = Sm f n := by
  induction n with
  | zero => rfl
  | succ n ih => show _ = Nat.add (Sm f n) (f n); rw [← ih]; rfl
def tm (r s a b W i : Nat) : Nat := inl%
  let y := 3500+5*i; let p := r*look y+s*look (y-a); let z := 1000000*look (b-(y+5)); (W*p*z)/(p+z)+1
theorem tm_eq (r s a b i : Nat) : tm r s a b (Nat.mul (Nat.add b 177) (Nat.add b 177)) i = swiftTerm r s a b i := by
  unfold tm swiftTerm; (try dsimp only)
def endD (r s a b : Nat) : F := force (raw% b-3500) fun x₁ => force (raw% 4700-a) fun x₂ => force (raw% b-1500) fun x₃ => force (raw% 14000-(b+1)) fun x₄ => force (raw% b+177) fun c =>
  g c*g c*(capC x₁ + frac r 1000000*capC 4700 + frac s 1000000*capC x₂) + debC x₃ + debC x₄
theorem endD_eq (r s a b : Nat) : endD r s a b = Wits.Gaussian.V14.P1B94.Debit.endsCost r s a b := by
  unfold endD Wits.Gaussian.V14.P1B94.Debit.endsCost
  rw [fe,fe,fe,fe,fe,capC_eq,capC_eq,capC_eq,debC_eq,debC_eq]; rfl
def test (i j r₀ s₀ a₀ b₀ u : Nat) : Bool := force r₀ fun r => force s₀ fun s => force a₀ fun a => force b₀ fun b =>
  both (both (both (Nat.ble i 80) (Nat.ble j 200)) (both (Nat.ble a 1100) (both (Nat.ble 7100 b) (Nat.ble b 8204))))
    (force (Nat.mul (Nat.add b 177) (Nat.add b 177)) fun W => force (Sm (tm r s a b W) 240) fun T => force (stage (raw% i+40) j) fun S =>
      F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin S u top bot) (frac T (200000000*denom) + endD r s a b))
theorem test_ok {i j r s a b u : Nat} (h : test i j r s a b u = true) : settled i j r s a b u := by
  unfold test at h
  rw [fe,fe,fe,fe] at h
  have H := both_iff.mp h
  have H₁ := both_iff.mp H.1
  have H₂ := both_iff.mp H₁.1
  have H₃ := both_iff.mp H₁.2
  have H₄ := both_iff.mp H₃.2
  have hi := ble_iff.mp H₂.1
  have hj := ble_iff.mp H₂.2
  have h' := H.2
  rw [fe,fe,fe,funext (tm_eq r s a b),← Sm_eq,← total240_eq,endD_eq] at h'
  have e₅ : stage (Nat.add i 40) j = stagePrice (i+40) j := stage_eq _ _ (Nat.add_le_add_right hi 40) hj
  have e₆ : swiftMidCost r s a b = frac (total240 (swiftTerm r s a b)) (200000000*denom) := by
    unfold swiftMidCost; rw [if_pos ⟨ble_iff.mp H₃.1,ble_iff.mp H₄.1,ble_iff.mp H₄.2⟩]; rfl
  rw [e₅,← e₆] at h'
  unfold settled
  change F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin (stagePrice (i+40) j) u top bot) (shortFull r s a b) = true at h'
  revert h'
  generalize shortFull r s a b = K
  obtain ⟨top,bot,hb⟩ := K
  intro h'
  replace h' : force top (fun top => force bot fun bot => fin (stagePrice (i+40) j) u top bot) = true := h'
  rw [fe,fe] at h'
  unfold fin at h'
  rw [ble_iff,tB_eq] at h'
  exact h'
end
end BW.Cov
end

/- Source module: BWFst -/
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Fst
open Wits.Gaussian.V14.P1B94.Debit Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
open BW BW.Debit BW.Cov
noncomputable section
/-! ### vectors in pieces of 20 digits -/
def pc (V j : Nat) : Nat := Nat.land (Nat.shiftRight V (Nat.mul 3200 j)) (nat_lit 1976906478982563993654226439837963340315390682625773828918265710158340601093951126756295848974613063099294244703164628428967968057547050608904859234600159014229329102195101574081057061661948106884800321129818693914608845281661462333814326544389741164009367602548103882724187831587394954463183137735657307019637359169290834318700453890617892714561362370427388384101316010134426924662084888461376218489653794242999053891151382465888482003300085676110173467997003494159830094271947506024974271953414706038068210170338961663202839203641120865263292248718692924915189291455200665479606951612257868495299167071771306894428954788679149900427954823300393640007649397742106635573828425752730305375232721339803871889299281134208211131341001135605446809477409979279627213188610112867929569789492640465736633925065052540962862027736312499143902692033755536952046162410311395501619568814547777271031259247973250866583116853615908352881305587297178183145388745781297002238181375)
def p20 (b w1 w2 c V W : Nat) : Nat := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (nat_lit 20) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 0)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 0)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 160)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 160)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 320)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 320)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 480)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 480)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 640)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 640)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 800)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 800)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 960)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 960)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1120)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1120)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1280)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1280)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1440)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1440)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1600)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1600)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1760)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1760)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1920)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1920)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2080)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2080)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2240)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2240)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2400)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2400)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2560)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2560)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2720)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2720)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2880)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2880)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => (fun S => Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c S) (Nat.mul b Z)) w1 w2) P) Z) S) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 3040)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 3040)) (nat_lit 1461501637330902918203684832716283019655932542975))))
def c20 (w V W : Nat) : Nat := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (nat_lit 20) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 0)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 0)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 160)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 160)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 320)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 320)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 480)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 480)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 640)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 640)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 800)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 800)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 960)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 960)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1120)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1120)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1280)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1280)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1440)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1440)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1600)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1600)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1760)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1760)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 1920)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 1920)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2080)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2080)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2240)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2240)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2400)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2400)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2560)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2560)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2720)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2720)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 2880)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 2880)) (nat_lit 1461501637330902918203684832716283019655932542975)))) ((fun P Z => Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)) (Nat.land (Nat.shiftRight V (nat_lit 3040)) (nat_lit 1461501637330902918203684832716283019655932542975)) (Nat.land (Nat.shiftRight W (nat_lit 3040)) (nat_lit 1461501637330902918203684832716283019655932542975))))
def partF (V W b w1 w2 c q n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (force (Nat.add q k) fun j => p20 b w1 w2 c (pc V j) (pc W j))) n
def partC (V W w q n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (force (Nat.add q k) fun j => c20 w (pc V j) (pc W j))) n
theorem pc_dg (V j i : Nat) (h : i < 20) : dg (pc V j) i = dg V (20*j+i) := by
  show (((V >>> (3200*j)) &&& 1976906478982563993654226439837963340315390682625773828918265710158340601093951126756295848974613063099294244703164628428967968057547050608904859234600159014229329102195101574081057061661948106884800321129818693914608845281661462333814326544389741164009367602548103882724187831587394954463183137735657307019637359169290834318700453890617892714561362370427388384101316010134426924662084888461376218489653794242999053891151382465888482003300085676110173467997003494159830094271947506024974271953414706038068210170338961663202839203641120865263292248718692924915189291455200665479606951612257868495299167071771306894428954788679149900427954823300393640007649397742106635573828425752730305375232721339803871889299281134208211131341001135605446809477409979279627213188610112867929569789492640465736633925065052540962862027736312499143902692033755536952046162410311395501619568814547777271031259247973250866583116853615908352881305587297178183145388745781297002238181375) >>> (160*i)) &&& 1461501637330902918203684832716283019655932542975 = (V >>> (160*(20*j+i))) &&& 1461501637330902918203684832716283019655932542975
  rw [show 1976906478982563993654226439837963340315390682625773828918265710158340601093951126756295848974613063099294244703164628428967968057547050608904859234600159014229329102195101574081057061661948106884800321129818693914608845281661462333814326544389741164009367602548103882724187831587394954463183137735657307019637359169290834318700453890617892714561362370427388384101316010134426924662084888461376218489653794242999053891151382465888482003300085676110173467997003494159830094271947506024974271953414706038068210170338961663202839203641120865263292248718692924915189291455200665479606951612257868495299167071771306894428954788679149900427954823300393640007649397742106635573828425752730305375232721339803871889299281134208211131341001135605446809477409979279627213188610112867929569789492640465736633925065052540962862027736312499143902692033755536952046162410311395501619568814547777271031259247973250866583116853615908352881305587297178183145388745781297002238181375 = 2^3200-1 by decide +kernel,show 1461501637330902918203684832716283019655932542975 = 2^160-1 by decide +kernel]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 160
  · rw [decide_eq_true hk,decide_eq_true (show 160*i+k < 3200 by omega),Bool.and_true,Bool.and_true,Bool.and_true]; congr 1; omega
  · rw [decide_eq_false hk,Bool.and_false,Bool.and_false]
def y1 (b w1 w2 c P Z : Nat) : Nat := Nat.div (Nat.mul (Nat.mul (pick (Nat.ble (Nat.mul c (Nat.add P Z)) (Nat.mul b Z)) w1 w2) P) Z) (Nat.add P Z)
def y2 (w P Z : Nat) : Nat := Nat.div (Nat.mul (Nat.mul w P) Z) (Nat.add P Z)
theorem p20_eq (b w1 w2 c V W : Nat) : p20 b w1 w2 c V W = 20+y1 b w1 w2 c (dg V 0) (dg W 0)+y1 b w1 w2 c (dg V 1) (dg W 1)+y1 b w1 w2 c (dg V 2) (dg W 2)+y1 b w1 w2 c (dg V 3) (dg W 3)+y1 b w1 w2 c (dg V 4) (dg W 4)+y1 b w1 w2 c (dg V 5) (dg W 5)+y1 b w1 w2 c (dg V 6) (dg W 6)+y1 b w1 w2 c (dg V 7) (dg W 7)+y1 b w1 w2 c (dg V 8) (dg W 8)+y1 b w1 w2 c (dg V 9) (dg W 9)+y1 b w1 w2 c (dg V 10) (dg W 10)+y1 b w1 w2 c (dg V 11) (dg W 11)+y1 b w1 w2 c (dg V 12) (dg W 12)+y1 b w1 w2 c (dg V 13) (dg W 13)+y1 b w1 w2 c (dg V 14) (dg W 14)+y1 b w1 w2 c (dg V 15) (dg W 15)+y1 b w1 w2 c (dg V 16) (dg W 16)+y1 b w1 w2 c (dg V 17) (dg W 17)+y1 b w1 w2 c (dg V 18) (dg W 18)+y1 b w1 w2 c (dg V 19) (dg W 19) := rfl
theorem c20_eq (w V W : Nat) : c20 w V W = 20+y2 w (dg V 0) (dg W 0)+y2 w (dg V 1) (dg W 1)+y2 w (dg V 2) (dg W 2)+y2 w (dg V 3) (dg W 3)+y2 w (dg V 4) (dg W 4)+y2 w (dg V 5) (dg W 5)+y2 w (dg V 6) (dg W 6)+y2 w (dg V 7) (dg W 7)+y2 w (dg V 8) (dg W 8)+y2 w (dg V 9) (dg W 9)+y2 w (dg V 10) (dg W 10)+y2 w (dg V 11) (dg W 11)+y2 w (dg V 12) (dg W 12)+y2 w (dg V 13) (dg W 13)+y2 w (dg V 14) (dg W 14)+y2 w (dg V 15) (dg W 15)+y2 w (dg V 16) (dg W 16)+y2 w (dg V 17) (dg W 17)+y2 w (dg V 18) (dg W 18)+y2 w (dg V 19) (dg W 19) := rfl
theorem sum20 (f : Nat → Nat) (a : Nat) : sum f a 20 = 0+force (a+0) f+force (a+1) f+force (a+2) f+force (a+3) f+force (a+4) f+force (a+5) f+force (a+6) f+force (a+7) f+force (a+8) f+force (a+9) f+force (a+10) f+force (a+11) f+force (a+12) f+force (a+13) f+force (a+14) f+force (a+15) f+force (a+16) f+force (a+17) f+force (a+18) f+force (a+19) f := rfl
theorem partF_eq (V W b w1 w2 c q n : Nat) : partF V W b w1 w2 c q n = part V W b w1 w2 c (20*q) (20*n) := by
  unfold part
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,sum_split,← ih]
    show partF V W b w1 w2 c q n + force (q+n) (fun j => p20 b w1 w2 c (pc V j) (pc W j)) = _
    rw [fe]; congr 1
    rw [p20_eq,sum20]
    have e : ∀ i < 20, force (20*q+20*n+i) (fun i => force (dg V i) fun P => force (dg W i) fun Z => price b w1 w2 c P Z) = y1 b w1 w2 c (dg (pc V (q+n)) i) (dg (pc W (q+n)) i)+1 := fun i hi => by
      rw [fe,fe,fe,pc_dg _ _ _ hi,pc_dg _ _ _ hi,Nat.mul_add]; unfold price; rw [fe]; rfl
    rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide),e 5 (by decide),e 6 (by decide),e 7 (by decide),e 8 (by decide),e 9 (by decide),e 10 (by decide),e 11 (by decide),e 12 (by decide),e 13 (by decide),e 14 (by decide),e 15 (by decide),e 16 (by decide),e 17 (by decide),e 18 (by decide),e 19 (by decide)]
    generalize y1 b w1 w2 c = g
    omega
def tc (V W w i : Nat) : Nat := y2 w (dg V i) (dg W i)+1
theorem partC_eq (V W w q n : Nat) : partC V W w q n = sum (tc V W w) (20*q) (20*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,sum_split,← ih]
    show partC V W w q n + force (q+n) (fun j => c20 w (pc V j) (pc W j)) = _
    rw [fe]; congr 1
    rw [c20_eq,sum20]
    have e : ∀ i < 20, force (20*q+20*n+i) (tc V W w) = y2 w (dg (pc V (q+n)) i) (dg (pc W (q+n)) i)+1 := fun i hi => by
      rw [fe,pc_dg _ _ _ hi,pc_dg _ _ _ hi,Nat.mul_add]; rfl
    rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide),e 5 (by decide),e 6 (by decide),e 7 (by decide),e 8 (by decide),e 9 (by decide),e 10 (by decide),e 11 (by decide),e 12 (by decide),e 13 (by decide),e 14 (by decide),e 15 (by decide),e 16 (by decide),e 17 (by decide),e 18 (by decide),e 19 (by decide)]
    generalize y2 w = g
    omega
/-! ### Wide.settled -/
def total2 (r s a b : Nat) : Nat := force (vecP r s a) fun V => force (vecZ b) fun W => force (raw% (b+1)*(b+1)) fun w1 => force (raw% (b+177)*(b+177)) fun w2 =>
  raw% partF V W b w1 w2 685 0 4+partF V W b w1 w2 605 4 5+partF V W b w1 w2 530 9 14
theorem total2_eq (r s a b : Nat) : total2 r s a b = total r s a b := by
  unfold total2 total
  simp only [fe,partF_eq]
def testW (i j u : Nat) : Bool :=
  force (mixW i j) fun M => force (raw% rR i j-M) fun r => force (raw% M-1000000) fun s => force (raw% (42*(j+1)+39)/40) fun a => force (raw% 5660+9*(j+1)+5*(i+1)/2) fun b =>
    both (both (both (Nat.ble i 80) (Nat.ble j 200)) (Nat.ble 6504 b)) (both (rangeOK r s a b)
      (force (total2 r s a b) fun T => force (stage (raw% i+40) j) fun S =>
        F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin S u top bot) (frac T (200000000*denom) + endC r s a b)))
theorem testW_eq (i j u : Nat) : testW i j u = BW.Debit.test i j u := by
  unfold testW BW.Debit.test
  rw [funext fun r => funext fun s => funext fun a => funext fun b => total2_eq r s a b]
theorem settled_of {i j u : Nat} (h : testW i j u = true) :
    Wide.settled i j (Weighted.first i j) (Weighted.second i j) (dCode j) (RangePrice.mark i j) u := BW.Debit.settled_of (by rw [← testW_eq]; exact h)
/-! ### the two tables of ordinates agree -/
theorem word_eq : wordDb = (Wide.packed >>> (116*1300)) &&& (2^(116*2300)-1) := by decide +kernel
theorem look_eq {n : Nat} (hl : 2400 ≤ n) (hu : n < 4700) : look n = Wide.lookup n := by
  have e : ∀ P m : Nat, Nat.mod (Nat.shiftRight P m) 83076749736557242056487941267521536 = (P >>> m) &&& (2^116-1) := fun P m => by
    rw [land_mask]; rfl
  unfold look Wide.lookup
  rw [e,e,word_eq]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 116
  · rw [decide_eq_true hk,decide_eq_true (show Nat.mul 116 (Nat.sub n 2400)+k < 116*2300 by
      show 116*(n-2400)+k < _; omega),Bool.and_true,Bool.and_true,Bool.and_true]
    congr 1
    show 116*1300+(116*(n-2400)+k) = 116*(n-1100)+k
    omega
  · rw [decide_eq_false hk,Bool.and_false,Bool.and_false]
def dbF (n : Nat) : Nat := Nat.mul 399 (force (Nat.mul n n) hE)
theorem dbF_eq (n : Nat) : dbF n = db n := by unfold dbF; rw [fe,hE_eq]; rfl
theorem low_all : force Wide.packed (fun P => all (fun n => Nat.beq (dbF n) (lk P n)) 1100 1300) = true := by decide +kernel
theorem low_eq {n : Nat} (hl : 1100 ≤ n) (hu : n < 2400) : db n = Wide.lookup n := by
  have h := low_all
  rw [fe] at h
  have := (all_iff _ _ _).mp h (n-1100) (by omega)
  rw [show 1100+(n-1100) = n by omega] at this
  rw [← dbF_eq,← lk_eq]; exact Nat.eq_of_beq_eq_true this
theorem sum_shift (f g : Nat → Nat) (a n : Nat) (h : ∀ k < n, g (a+k) = f k) : sum g a n = sumN f n := by
  have := sumN_split f 0 n
  rw [Nat.zero_add] at this
  rw [this,show sumN f 0 = 0 from rfl,Nat.zero_add]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ,sum_succ,h n (Nat.lt_succ_self n),Nat.zero_add,ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    have := sumN_split f 0 n
    rwa [Nat.zero_add] at this
/-! ### settled of P94Cover -/
def rangeC (r s a b : Nat) : Bool := both (both (Nat.ble r (raw% 2^40)) (Nat.ble s (raw% 2^40))) (both (Nat.ble a 1100) (both (Nat.ble 7100 b) (Nat.ble b 8204)))
def totalC (r s a b : Nat) : Nat := force (vecP r s a) fun V => force (vecZ b) fun W => force (raw% (b+177)*(b+177)) fun w => partC V W w 4 12
theorem totalC_eq {r s a b : Nat} (h : rangeC r s a b = true) : totalC r s a b = Sm (tm r s a b (Nat.mul (Nat.add b 177) (Nat.add b 177))) 240 := by
  unfold rangeC at h
  rw [both_iff,both_iff,both_iff,both_iff,ble_iff,ble_iff,ble_iff,ble_iff,ble_iff] at h
  obtain ⟨⟨hr,hs⟩,ha,hl,hu⟩ := h
  unfold totalC
  rw [fe,fe,fe,partC_eq,funext (tm_eq r s a b),← Sm_eq]
  refine sum_shift _ _ _ _ fun k hk => ?_
  unfold tc
  rw [dg_P hr hs (by omega) (by omega),dg_Z (by omega) (by omega) (by omega)]
  unfold swiftTerm
  (try dsimp only)
  have h₁ : look (Nat.add 3500 (Nat.mul 5 k)) = Wide.lookup (3100+5*(20*4+k)) := by
    have e : Nat.add 3500 (Nat.mul 5 k) = 3100+5*(20*4+k) := by show 3500+5*k = _; omega
    rw [e]; exact look_eq (by omega) (by omega)
  have h₂ : look (Nat.sub (Nat.add 3500 (Nat.mul 5 k)) a) = Wide.lookup (3100+5*(20*4+k)-a) := by
    have e : Nat.sub (Nat.add 3500 (Nat.mul 5 k)) a = 3100+5*(20*4+k)-a := by show 3500+5*k-a = _; omega
    rw [e]; exact look_eq (by omega) (by omega)
  have h₃ : look (Nat.sub b (Nat.add (Nat.add 3500 (Nat.mul 5 k)) 5)) = Wide.lookup (b-(3100+5*(20*4+k)+5)) := by
    have e : Nat.sub b (Nat.add (Nat.add 3500 (Nat.mul 5 k)) 5) = b-(3100+5*(20*4+k)+5) := by show b-(3500+5*k+5) = _; omega
    rw [e]; exact look_eq (by omega) (by omega)
  rw [h₁,h₂,h₃]; rfl
def testC (i j r₀ s₀ a₀ b₀ u : Nat) : Bool := force r₀ fun r => force s₀ fun s => force a₀ fun a => force b₀ fun b =>
  both (both (both (Nat.ble i 80) (Nat.ble j 200)) (rangeC r s a b))
    (force (totalC r s a b) fun T => force (stage (raw% i+40) j) fun S =>
      F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin S u top bot) (frac T (200000000*denom) + endD r s a b))
theorem testC_ok {i j r s a b u : Nat} (h : testC i j r s a b u = true) : Wits.Gaussian.V14.P1B94.Debit.settled i j r s a b u := by
  apply BW.Cov.test_ok
  unfold testC at h
  rw [fe,fe,fe,fe] at h
  have H := both_iff.mp h
  have H₁ := both_iff.mp H.1
  have h₂ := H.2
  rw [fe,totalC_eq H₁.2] at h₂
  have R := H₁.2
  unfold rangeC at R
  unfold BW.Cov.test
  rw [fe,fe,fe,fe,fe,fe]
  exact both_iff.mpr ⟨both_iff.mpr ⟨H₁.1,(both_iff.mp R).2⟩,h₂⟩
/-! ### Drop.settled -/
def rangeD (r s a b : Nat) : Bool := both (both (Nat.ble r (raw% 2^40)) (Nat.ble s (raw% 2^40))) (both (Nat.ble a 1100) (both (Nat.ble 6504 b) (Nat.ble b 8204)))
theorem readFast_eq {x : Nat} (hl : 1100 ≤ x) (hu : x < 4700) : Drop.readFast x = Wide.lookup x := by
  unfold Drop.readFast
  by_cases h : x < 2400
  · rw [if_pos h]; exact low_eq hl h
  · rw [if_neg h,if_pos hu]; exact look_eq (by omega) hu
def totalD (r s a b : Nat) : Nat := force (vecP r s a) fun V => force (vecZ b) fun W => force (raw% (b+1)*(b+1)) fun w1 => force (raw% (b+177)*(b+177)) fun w2 => partF V W b w1 w2 700 4 12
theorem totalD_eq {r s a b : Nat} (h : rangeD r s a b = true) : totalD r s a b = total240 (Drop.term r s a b) := by
  unfold rangeD at h
  rw [both_iff,both_iff,both_iff,both_iff,ble_iff,ble_iff,ble_iff,ble_iff,ble_iff] at h
  obtain ⟨⟨hr,hs⟩,ha,hl,hu⟩ := h
  rw [total240_eq]
  unfold totalD
  rw [fe,fe,fe,fe,partF_eq]
  unfold part
  refine sum_shift _ _ _ _ fun k hk => ?_
  rw [fe,fe,dg_P hr hs (by omega) (by omega),dg_Z (by omega) (by omega) (by omega)]
  unfold Drop.term
  (try dsimp only)
  have h₁ : Drop.readFast (Nat.add 3500 (Nat.mul 5 k)) = Wide.lookup (3100+5*(20*4+k)) := by
    have e : Nat.add 3500 (Nat.mul 5 k) = 3100+5*(20*4+k) := by show 3500+5*k = _; omega
    rw [e]; exact readFast_eq (by omega) (by omega)
  have h₂ : Drop.readFast (Nat.sub (Nat.add 3500 (Nat.mul 5 k)) a) = Wide.lookup (3100+5*(20*4+k)-a) := by
    have e : Nat.sub (Nat.add 3500 (Nat.mul 5 k)) a = 3100+5*(20*4+k)-a := by show 3500+5*k-a = _; omega
    rw [e]; exact readFast_eq (by omega) (by omega)
  have h₃ : Drop.readFast (Nat.sub b (Nat.add (Nat.add 3500 (Nat.mul 5 k)) 5)) = Wide.lookup (b-(3100+5*(20*4+k)+5)) := by
    have e : Nat.sub b (Nat.add (Nat.add 3500 (Nat.mul 5 k)) 5) = b-(3100+5*(20*4+k)+5) := by show b-(3500+5*k+5) = _; omega
    rw [e]; exact readFast_eq (by omega) (by omega)
  rw [h₁,h₂,h₃]
  show price b ((b+1)*(b+1)) ((b+177)*(b+177)) 700 _ _ = Drop.price b (r*_+s*_) (1000000*_)
  generalize r*Wide.lookup (3100+5*(20*4+k))+s*Wide.lookup (3100+5*(20*4+k)-a) = P
  generalize 1000000*Wide.lookup (b-(3100+5*(20*4+k)+5)) = Z
  unfold price Drop.price
  rw [fe,pick_ble]
  show (if 700*(P+Z) ≤ b*Z then (b+1)*(b+1) else (b+177)*(b+177))*P*Z/(P+Z)+1 = _
  by_cases h : 700*(P+Z) ≤ b*Z
  · simp only [h,if_true]
  · simp only [h,if_false]
def testD (i j u : Nat) : Bool :=
  force (mixW i j) fun M => force (raw% rR i j-M) fun r => force (raw% M-1000000) fun s => force (raw% (42*(j+1)+39)/40) fun a => force (raw% 5660+9*(j+1)+5*(i+1)/2) fun b =>
    both (both (both (Nat.ble i 80) (Nat.ble j 200)) (rangeD r s a b))
      (force (totalD r s a b) fun T => force (stage (raw% i+40) j) fun S =>
        F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin S u top bot) (frac T (200000000*denom) + endD r s a b))
theorem testD_ok {i j u : Nat} (h : testD i j u = true) :
    Drop.settled i j (Weighted.first i j) (Weighted.second i j) (dCode j) (RangePrice.mark i j) u := by
  unfold testD at h
  rw [fe,fe,fe,fe,fe] at h
  have e₁ : Nat.sub (rR i j) (mixW i j) = Weighted.first i j := by rw [rR_eq,mixW_eq]; rfl
  have e₂ : Nat.sub (mixW i j) 1000000 = Weighted.second i j := by rw [mixW_eq]; rfl
  have e₃ : Nat.div (Nat.add (Nat.mul 42 (Nat.add j 1)) 39) 40 = dCode j := rfl
  have e₄ : Nat.add (Nat.add 5660 (Nat.mul 9 (Nat.add j 1))) (Nat.div (Nat.mul 5 (Nat.add i 1)) 2) = RangePrice.mark i j := rfl
  rw [e₁,e₂,e₃,e₄] at h
  have H := both_iff.mp h
  have H₁ := both_iff.mp H.1
  have H₂ := both_iff.mp H₁.1
  have hi := ble_iff.mp H₂.1
  have hj := ble_iff.mp H₂.2
  have h' := H.2
  rw [fe,fe,totalD_eq H₁.2,endD_eq] at h'
  have e₅ : stage (Nat.add i 40) j = stagePrice (i+40) j := stage_eq _ _ (Nat.add_le_add_right hi 40) hj
  rw [e₅] at h'
  unfold Drop.settled
  change F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin (stagePrice (i+40) j) u top bot) (Drop.full (Weighted.first i j) (Weighted.second i j) (dCode j) (RangePrice.mark i j)) = true at h'
  revert h'
  generalize Drop.full (Weighted.first i j) (Weighted.second i j) (dCode j) (RangePrice.mark i j) = K
  obtain ⟨top,bot,hb⟩ := K
  intro h'
  replace h' : force top (fun top => force bot fun bot => fin (stagePrice (i+40) j) u top bot) = true := h'
  rw [fe,fe] at h'
  unfold fin at h'
  rw [ble_iff,tB_eq] at h'
  exact h'
/-! ### Peak.settled -/
def ck (c : Nat) : Nat := Nat.land (Nat.shiftRight Wide.packed (Nat.mul 7424 c)) (nat_lit 702567101168536800922438590478865377668017001719915936579448912372598510715744763501882384612611566959117382494034312459455139914468038639460450383968644187276540204267413191969851320248492054104829090392640235960372015528898953417931025961211318901284945592338652387148889380139477673159673166984480858462104241873595434916008973279232690529636443623781982429995789170528351897122958739299052588215875549040296539813258471962309855251445352165360083482705227628564019875799210353202107711165274645247422723960748358673075052124925743656271067433352584177595131955952228868008409462423993636901021191146005210485725746249697492833141029213005140068829544325079486203500595980681399888021767822418563636109620918528346475469919357732436856244774953025784520910440245715254877697294968137714784970423847899034933148707338363052237617887197809531083256573604655618285407846288242153322994102834454883804418346444387462456790915102195175112593267832744876992469909478389663089430284854465913193931668535566593259529740689983148992706222437314956585372122129300992709406835892917374132958196105937002075215338312971490288354904725455748883750521542061490602682986125493092600841256535661692898466404805288388366665776276054099173372626748739933959132329871224658351267277850226392896225632861028885048664859392189984074814039827506368730257825656963203130339656565366099380135540718477596064143922571054209027700332797453309531061808314919329526622785778002738118608964351032592464408805847153207590853628353829683860223642868588852146970087883145237207403702297871836567968045497844960690660791494499997942130835795684443402861731108217771212163176237553923239702728600972947986460321978156507413727675962636506415822081344795767176509895667069969784352272563970900203401353241744099434703372080560349033093647680927506283666689457225189459896651540255824273932131306103174535680085257809209287122497227607986097049809908690596914837170777097789610579137508463360958989558526445443233014342065768862001587066902201545763318304941507767877856847648343871533710666108369002436748447879531979060305657642555847652329531745882539086858722020041727380861290865588040797570576462622422904384833884254746498287728246533422882094709638340559241215)
def lkc (n : Nat) : Nat := force (Nat.sub n 1100) fun m => force (Nat.div m 64) fun c => Nat.land (Nat.shiftRight (ck c) (Nat.mul 116 (Nat.mod m 64))) (nat_lit 83076749736557242056487941267521535)
theorem lkc_eq (n : Nat) : lkc n = Wide.lookup n := by
  unfold lkc; rw [fe,fe]
  have e : ∀ P m : Nat, Nat.mod (Nat.shiftRight P m) 83076749736557242056487941267521536 = (P >>> m) &&& (2^116-1) := fun P m => by
    rw [land_mask]; rfl
  unfold Wide.lookup
  rw [e]
  show (((Wide.packed >>> (7424*((n-1100)/64))) &&& 702567101168536800922438590478865377668017001719915936579448912372598510715744763501882384612611566959117382494034312459455139914468038639460450383968644187276540204267413191969851320248492054104829090392640235960372015528898953417931025961211318901284945592338652387148889380139477673159673166984480858462104241873595434916008973279232690529636443623781982429995789170528351897122958739299052588215875549040296539813258471962309855251445352165360083482705227628564019875799210353202107711165274645247422723960748358673075052124925743656271067433352584177595131955952228868008409462423993636901021191146005210485725746249697492833141029213005140068829544325079486203500595980681399888021767822418563636109620918528346475469919357732436856244774953025784520910440245715254877697294968137714784970423847899034933148707338363052237617887197809531083256573604655618285407846288242153322994102834454883804418346444387462456790915102195175112593267832744876992469909478389663089430284854465913193931668535566593259529740689983148992706222437314956585372122129300992709406835892917374132958196105937002075215338312971490288354904725455748883750521542061490602682986125493092600841256535661692898466404805288388366665776276054099173372626748739933959132329871224658351267277850226392896225632861028885048664859392189984074814039827506368730257825656963203130339656565366099380135540718477596064143922571054209027700332797453309531061808314919329526622785778002738118608964351032592464408805847153207590853628353829683860223642868588852146970087883145237207403702297871836567968045497844960690660791494499997942130835795684443402861731108217771212163176237553923239702728600972947986460321978156507413727675962636506415822081344795767176509895667069969784352272563970900203401353241744099434703372080560349033093647680927506283666689457225189459896651540255824273932131306103174535680085257809209287122497227607986097049809908690596914837170777097789610579137508463360958989558526445443233014342065768862001587066902201545763318304941507767877856847648343871533710666108369002436748447879531979060305657642555847652329531745882539086858722020041727380861290865588040797570576462622422904384833884254746498287728246533422882094709638340559241215) >>> (116*((n-1100)%64))) &&& 83076749736557242056487941267521535 = (Wide.packed >>> (116*(n-1100))) &&& (2^116-1)
  rw [show 702567101168536800922438590478865377668017001719915936579448912372598510715744763501882384612611566959117382494034312459455139914468038639460450383968644187276540204267413191969851320248492054104829090392640235960372015528898953417931025961211318901284945592338652387148889380139477673159673166984480858462104241873595434916008973279232690529636443623781982429995789170528351897122958739299052588215875549040296539813258471962309855251445352165360083482705227628564019875799210353202107711165274645247422723960748358673075052124925743656271067433352584177595131955952228868008409462423993636901021191146005210485725746249697492833141029213005140068829544325079486203500595980681399888021767822418563636109620918528346475469919357732436856244774953025784520910440245715254877697294968137714784970423847899034933148707338363052237617887197809531083256573604655618285407846288242153322994102834454883804418346444387462456790915102195175112593267832744876992469909478389663089430284854465913193931668535566593259529740689983148992706222437314956585372122129300992709406835892917374132958196105937002075215338312971490288354904725455748883750521542061490602682986125493092600841256535661692898466404805288388366665776276054099173372626748739933959132329871224658351267277850226392896225632861028885048664859392189984074814039827506368730257825656963203130339656565366099380135540718477596064143922571054209027700332797453309531061808314919329526622785778002738118608964351032592464408805847153207590853628353829683860223642868588852146970087883145237207403702297871836567968045497844960690660791494499997942130835795684443402861731108217771212163176237553923239702728600972947986460321978156507413727675962636506415822081344795767176509895667069969784352272563970900203401353241744099434703372080560349033093647680927506283666689457225189459896651540255824273932131306103174535680085257809209287122497227607986097049809908690596914837170777097789610579137508463360958989558526445443233014342065768862001587066902201545763318304941507767877856847648343871533710666108369002436748447879531979060305657642555847652329531745882539086858722020041727380861290865588040797570576462622422904384833884254746498287728246533422882094709638340559241215 = 2^7424-1 by decide +kernel,show 83076749736557242056487941267521535 = 2^116-1 by decide +kernel]
  generalize n-1100 = m
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  have hm : m%64 < 64 := Nat.mod_lt _ (by decide)
  by_cases hk : k < 116
  · rw [decide_eq_true hk,decide_eq_true (show 116*(m%64)+k < 7424 by omega),Bool.and_true,Bool.and_true,Bool.and_true]; congr 1; omega
  · rw [decide_eq_false hk,Bool.and_false,Bool.and_false]
def fk (n : Nat) : Nat := pick (Nat.ble 1100 n) (pick (Nat.ble 5400 n) (dbF n) (lkc n)) (dbF n)
theorem fk_eq (n : Nat) : fk n = Peak.fast n := by
  unfold fk Peak.fast; rw [pick_ble,pick_ble,dbF_eq,lkc_eq]
  by_cases h : n < 1100
  · rw [if_neg (by omega),if_pos h]
  · rw [if_pos (by omega),if_neg h]
    by_cases h' : n < 5400
    · rw [if_neg (by omega),if_pos h']
    · rw [if_pos (by omega),if_neg h']
def pa (u : Bool) (j n : Nat) : Nat := force (raw% 2*qq j n) fun q => Bool.rec (motive := fun _ => Nat) (pick (Nat.ble q (raw% j+1)) q (raw% j+1)) (raw% q-(j+1)) u
theorem pa_eq (u : Bool) (j n : Nat) : pa u j n = Peak.part u j n := by
  unfold pa; rw [fe,pick_ble]
  show Bool.rec (motive := fun _ => Nat) (if 2*qq j n ≤ j+1 then 2*qq j n else j+1) (2*qq j n-(j+1)) u = _
  rw [qq_eq]; unfold Peak.part
  cases u
  · show (if 2*q40 j n ≤ j+1 then 2*q40 j n else j+1) = min (2*q40 j n) (j+1); split <;> omega
  · rfl
def wP (u : Bool) (i j : Nat) : Nat := force (raw% 4*(i+41)) fun a => sum (fun n => raw% (pa u j (Nat.succ n)-pa u j n)*qU (a+qq j n)) 0 42
theorem wP_eq (u : Bool) (i j : Nat) : wP u i j = Peak.weightSum u i j := by
  unfold wP; rw [fe]
  unfold Peak.weightSum
  refine serial_eq _ _ _ fun k _ => ?_
  show (pa u j (k+1)-pa u j k)*qU (4*(i+41)+qq j k) = _
  rw [pa_eq,pa_eq,qq_eq,qU_eq]; rfl
def mP (u : Bool) (i j : Nat) : Nat := force (den1 i j) fun D => raw% (wP u i j*1000000)/(D*(j+1))+1
theorem mP_eq (u : Bool) (i j : Nat) : mP u i j = Peak.mixed u i j := by
  unfold mP; rw [fe]
  show (wP u i j*1000000)/(qL (4*(i+41)+(j+1))*(j+1))+1 = _
  rw [wP_eq,qL_eq]; rfl
def cutP (y : Nat) : Nat := pick (Nat.ble 4000 y) 530 (pick (Nat.ble 3500 y) 605 (pick (Nat.ble 3100 y) 685 815))
theorem cutP_eq (y : Nat) : cutP y = Peak.cutN y := by
  unfold cutP Peak.cutN Wide.cutN; rw [pick_ble,pick_ble,pick_ble]
  by_cases h₁ : 4000 ≤ y
  · rw [if_pos h₁,if_pos (by omega),if_pos h₁]
  · by_cases h₂ : 3500 ≤ y
    · rw [if_neg h₁,if_pos h₂,if_pos (by omega),if_neg h₁,if_pos h₂]
    · by_cases h₃ : 3100 ≤ y
      · rw [if_neg h₁,if_neg h₂,if_pos h₃,if_pos h₃,if_neg h₁,if_neg h₂]
      · rw [if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₃]
def tP (r s t a h b e w1 w2 i : Nat) : Nat := force (raw% 2600+5*i) fun y => force (raw% b-(y+5)) fun x =>
  force (raw% r*fk y+s*fk (y-h)+t*fk (y-a)) fun P => force (raw% 500000*(fk x+fk (x+e))) fun Z => price b w1 w2 (cutP y) P Z
theorem tP_eq (r s t a b e i : Nat) : tP r s t a (Peak.half a) b e ((b+1)*(b+1)) ((b+177)*(b+177)) i = Peak.term r s t a b e i := by
  unfold tP; rw [fe,fe,fe,fe]
  simp only [fk_eq,cutP_eq]
  show price b _ _ (Peak.cutN (2600+5*i)) (r*Peak.fast (2600+5*i)+s*Peak.fast (2600+5*i-Peak.half a)+t*Peak.fast (2600+5*i-a))
    (500000*(Peak.fast (b-(2600+5*i+5))+Peak.fast (b-(2600+5*i+5)+e))) = Peak.price (2600+5*i) b (r*Peak.fast (2600+5*i)+s*Peak.fast (2600+5*i-Peak.half a)+t*Peak.fast (2600+5*i-a))
    (500000*(Peak.fast (b-(2600+5*i+5))+Peak.fast (b-(2600+5*i+5)+e)))
  generalize r*Peak.fast (2600+5*i)+s*Peak.fast (2600+5*i-Peak.half a)+t*Peak.fast (2600+5*i-a) = P
  generalize 500000*(Peak.fast (b-(2600+5*i+5))+Peak.fast (b-(2600+5*i+5)+e)) = Z
  unfold price Peak.price
  generalize Peak.cutN (2600+5*i) = c
  rw [fe,pick_ble]
  show (if c*(P+Z) ≤ b*Z then (b+1)*(b+1) else (b+177)*(b+177))*P*Z/(P+Z)+1 = (if c*(P+Z) ≤ b*Z then b+1 else b+177)*(if c*(P+Z) ≤ b*Z then b+1 else b+177)*P*Z/(P+Z)+1
  by_cases h : c*(P+Z) ≤ b*Z
  · simp only [h,if_true]
  · simp only [h,if_false]
theorem total640_eq (f : Nat → Nat) : Peak.total640 f = sumN f 640 := by rfl
def endP (r s a b : Nat) : F := force (raw% b-2600) fun x₁ => force (raw% 5800-a) fun x₂ => force (raw% b-1500) fun x₃ => force (raw% 14000-(b+1)) fun x₄ => force (raw% b+177) fun c =>
  g c*g c*(capC x₁ + frac r 1000000*capC 5800 + frac s 1000000*capC x₂) + debC x₃ + debC x₄
theorem endP_eq (r s a b : Nat) : endP r s a b = Peak.endsCost r s a b := by
  unfold endP Peak.endsCost
  rw [fe,fe,fe,fe,fe,capC_eq,capC_eq,capC_eq,debC_eq,debC_eq]; rfl
def testP (i j u : Nat) : Bool :=
  force (rR i j) fun R => force (mP false i j) fun A => force (mP true i j) fun B => force (mixW i j) fun M =>
  force (raw% (42*(j+1)+39)/40) fun a => force (raw% 5660+9*(j+1)+5*(i+1)/2) fun b =>
    both (both (Nat.ble i 80) (Nat.ble j 200))
      (force (Sm (force (raw% R-A) fun r => force (raw% A-B) fun s => force (raw% B-1000000) fun t => force (raw% (a+1)/2) fun h => force (Nat.mod (Nat.add i 1) 2) fun e =>
          force (raw% (b+1)*(b+1)) fun w1 => force (raw% (b+177)*(b+177)) fun w2 => tP r s t a h b e w1 w2) 640) fun T => force (stage (raw% i+40) j) fun S =>
        F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin S u top bot) (frac T (200000000*denom) + endP (raw% R-M) (raw% M-1000000) a b))
theorem testP_ok {i j u : Nat} (h : testP i j u = true) : Peak.settled i j u := by
  unfold testP at h
  simp only [fe] at h
  have e₁ : Nat.sub (rR i j) (mixW i j) = Weighted.first i j := by rw [rR_eq,mixW_eq]; rfl
  have e₂ : Nat.sub (mixW i j) 1000000 = Weighted.second i j := by rw [mixW_eq]; rfl
  have e₃ : Nat.div (Nat.add (Nat.mul 42 (Nat.add j 1)) 39) 40 = dCode j := rfl
  have e₄ : Nat.add (Nat.add 5660 (Nat.mul 9 (Nat.add j 1))) (Nat.div (Nat.mul 5 (Nat.add i 1)) 2) = RangePrice.mark i j := rfl
  have e₆ : Nat.sub (rR i j) (mP false i j) = Peak.left i j := by rw [rR_eq,mP_eq]; rfl
  have e₇ : Nat.sub (mP false i j) (mP true i j) = Peak.center i j := by rw [mP_eq,mP_eq]; rfl
  have e₈ : Nat.sub (mP true i j) 1000000 = Peak.right i j := by rw [mP_eq]; rfl
  rw [e₁,e₂,e₃,e₄,e₆,e₇,e₈] at h
  have H := both_iff.mp h
  have H₂ := both_iff.mp H.1
  have hi := ble_iff.mp H₂.1
  have hj := ble_iff.mp H₂.2
  have h' := H.2
  have e₅ : stage (Nat.add i 40) j = stagePrice (i+40) j := stage_eq _ _ (Nat.add_le_add_right hi 40) hj
  have e₉ : Sm (tP (Peak.left i j) (Peak.center i j) (Peak.right i j) (dCode j) (Nat.div (Nat.add (dCode j) 1) 2) (RangePrice.mark i j) (Nat.mod (Nat.add i 1) 2)
      (Nat.mul (Nat.add (RangePrice.mark i j) 1) (Nat.add (RangePrice.mark i j) 1)) (Nat.mul (Nat.add (RangePrice.mark i j) 177) (Nat.add (RangePrice.mark i j) 177))) 640 =
      Peak.total640 (Peak.term (Peak.left i j) (Peak.center i j) (Peak.right i j) (dCode j) (RangePrice.mark i j) (Peak.shift i)) := by
    rw [total640_eq,Sm_eq]
    refine congrArg (fun f => Sm f 640) (funext fun k => ?_)
    exact tP_eq _ _ _ _ _ _ _
  rw [e₅,e₉,endP_eq] at h'
  unfold Peak.settled
  change F.rec (motive := fun _ => Bool) (fun top bot _ => fin (stagePrice (i+40) j) u top bot) (Peak.full (Peak.left i j) (Peak.center i j) (Peak.right i j) (dCode j) (RangePrice.mark i j) (Peak.shift i) (Weighted.first i j) (Weighted.second i j)) = true at h'
  (try dsimp only)
  revert h'
  generalize Peak.full (Peak.left i j) (Peak.center i j) (Peak.right i j) (dCode j) (RangePrice.mark i j) (Peak.shift i) (Weighted.first i j) (Weighted.second i j) = K
  obtain ⟨top,bot,hb⟩ := K
  intro h'
  replace h' : fin (stagePrice (i+40) j) u top bot = true := h'
  unfold fin at h'
  rw [ble_iff,tB_eq] at h'
  exact h'
end
end BW.Fst
end
