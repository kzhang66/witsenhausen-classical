/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows34Broad
public import WitsBenchmark.V14NewRapidRows34Thirty
public import WitsBenchmark.V14NewRapidRows34Small
public import WitsBenchmark.V14NewRapidRows34HarmBand
public import WitsBenchmark.V14NewRapidRows34Base
@[expose] public section

/-! The fast tests for the prices of the rows. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace RW.G34
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial Wits.Gaussian.V14.Geo.OuterTrial.Gain
open BW BW.Debit BW.Verify
instance d_harm (q : Gain.Quote) (k r d a u h C : ℕ) : Decidable (Rows34Harm.HarmStrict q k r d a u h C) := by
  unfold Rows34Harm.HarmStrict; infer_instance
def harm (q : Gain.Quote) (K r R d D a : ℕ) : Bool :=
  one (fun u h C => decide (35 ≤ q.m ∧ 0 < r ∧ 400 ≤ d ∧ D+a ≤ 4400 ∧ q.k ≤ 61 ∧ (1400 ≤ a ∨ 1300 ≤ a ∧ q.k ≤ 49 ∨ 1200 ≤ a ∧ q.k ≤ 39) ∧ 250000*(q.k+1)+25 ≤ 4160000 + a*(2*(d-400)+a) ∧ Rows34Harm.HarmStrict q K R D a u h C)) r R (raw% 250*((d-400+a-50)/250))
theorem harm_ok {q : Gain.Quote} {K r R d D a : ℕ} (h : harm q K r R d D a = true) : Rows34Harm.HarmBand q K r R d D a := by
  have h := one_ok (G := fun u h C => 35 ≤ q.m ∧ 0 < r ∧ 400 ≤ d ∧ D+a ≤ 4400 ∧ q.k ≤ 61 ∧ (1400 ≤ a ∨ 1300 ≤ a ∧ q.k ≤ 49 ∨ 1200 ≤ a ∧ q.k ≤ 39) ∧ 250000*(q.k+1)+25 ≤ 4160000 + a*(2*(d-400)+a) ∧ Rows34Harm.HarmStrict q K R D a u h C) h
  have e0 : Rows60Rapid.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : Rows60Rapid.rightCost r (d-400) a = thou (Calc.charge r (r+250*(((d-400)+a-50)/250)))+1 := rfl
  unfold Rows34Harm.HarmBand
  rw [e0,e1,e2]
  exact h
instance d_small (q : Gain.Quote) (k r d u h C E : ℕ) : Decidable (Rows34Small.Strict q k r d u h C E) := by
  unfold Rows34Small.Strict; infer_instance
def small (q : Gain.Quote) (K r R D : ℕ) : Bool :=
  two (fun u h C E => decide (35 ≤ q.m ∧ 0 < r ∧ Rows34Small.Strict q K R (25*D) u h C E)) r R 2290 0
theorem small_ok {q : Gain.Quote} {K r R D : ℕ} (h : small q K r R D = true) : Rows34Small.Region q K r R D := by
  have h := two_ok (G := fun u h C E => 35 ≤ q.m ∧ 0 < r ∧ Rows34Small.Strict q K R (25*D) u h C E) h
  have e0 : Rows60Rapid.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : Rows34Small.lastCost r = thou (Calc.charge r (r+2290))+1 := rfl
  have e3 : Rows34Small.firstCost r = thou (Calc.charge r (r+0))+1 := rfl
  unfold Rows34Small.Region
  rw [e0,e1,e2,e3]
  exact h
instance d_thirty (q : Gain.Quote) (k r d u h C E : ℕ) : Decidable (Rows34Thirty.Strict q k r d u h C E) := by
  unfold Rows34Thirty.Strict; infer_instance
def thirty (q : Gain.Quote) (K r R D : ℕ) : Bool :=
  two (fun u h C E => decide (35 ≤ q.m ∧ 0 < r ∧ Rows34Thirty.Strict q K R (25*D) u h C E)) r R 2950 0
theorem thirty_ok {q : Gain.Quote} {K r R D : ℕ} (h : thirty q K r R D = true) : Rows34Thirty.Region q K r R D := by
  have h := two_ok (G := fun u h C E => 35 ≤ q.m ∧ 0 < r ∧ Rows34Thirty.Strict q K R (25*D) u h C E) h
  have e0 : Rows60Rapid.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : Rows34Thirty.lastCost r = thou (Calc.charge r (r+2950))+1 := rfl
  have e3 : Rows34Thirty.firstCost r = thou (Calc.charge r (r+0))+1 := rfl
  unfold Rows34Thirty.Region
  rw [e0,e1,e2,e3]
  exact h
instance d_broad (q : Gain.Quote) (k r d u h C E : ℕ) : Decidable (Rows34Broad.Strict q k r d u h C E) := by
  unfold Rows34Broad.Strict; infer_instance
def broad (q : Gain.Quote) (K r R D : ℕ) : Bool :=
  two (fun u h C E => decide (35 ≤ q.m ∧ 0 < r ∧ Rows34Broad.Strict q K R (25*D) u h C E)) r R 2450 0
theorem broad_ok {q : Gain.Quote} {K r R D : ℕ} (h : broad q K r R D = true) : Rows34Broad.Region q K r R D := by
  have h := two_ok (G := fun u h C E => 35 ≤ q.m ∧ 0 < r ∧ Rows34Broad.Strict q K R (25*D) u h C E) h
  have e0 : Rows60Rapid.leftRate r = thou (Calc.hiH r)+1-r := rfl
  have e1 : Rows60Rapid.rightRate R = thou (Calc.loH (R+275)) := rfl
  have e2 : Rows34Broad.lastCost r = thou (Calc.charge r (r+2450))+1 := rfl
  have e3 : Rows34Broad.firstCost r = thou (Calc.charge r (r+0))+1 := rfl
  unfold Rows34Broad.Region
  rw [e0,e1,e2,e3]
  exact h
/-- the three widths of `Paid` -/
def paid (c₅ n₅ c₇ n₇ c₁₀ n₁₀ : Nat) (t : Rows34.Rates) (l U h K : ℕ) : Bool :=
  force (raw% t.e₅+t.n₅) fun a => force (raw% t.e₇+t.n₇) fun b => force (raw% t.e₁₀+t.n₁₀) fun c =>
  both (both (Nat.ble 1 a) (both (Nat.ble 1 b) (Nat.ble 1 c))) (both (bud c₅ n₅ a l U 5 h K) (both (bud c₇ n₇ b l U 7 h K) (bud c₁₀ n₁₀ c l U 10 h K)))
theorem paid_ok (c₅ n₅ c₇ n₇ c₁₀ n₁₀ : Nat) {t : Rows34.Rates} {l U h K : ℕ} (H : paid c₅ n₅ c₇ n₇ c₁₀ n₁₀ t l U h K = true) : Rows34.Paid t l U h K := by
  unfold paid at H
  rw [fe,fe,fe] at H
  simp only [both_iff,ble_iff] at H
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := H
  exact ⟨a,b,c,bud_ok _ _ d,bud_ok _ _ e,bud_ok _ _ f⟩
end RW.G34
end
