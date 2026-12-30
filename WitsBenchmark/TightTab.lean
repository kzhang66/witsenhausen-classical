/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RayFast
public import WitsBenchmark.V14CP94Depot003
@[expose] public section

/-! Fast tests for the row tables (`Rows` in several namespaces). A mark is `(L, n, k)`: the threshold `L`, the part `n` of the
exponent and the number `k` of a certified lower bound of the score. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Tab
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify BW.Ray
noncomputable section
/-- word `k` of a table, `f*2^24 + z*2^9 + l` -/
def wd (T k : Nat) : Nat := raw% (T >>> (80*k)) &&& 1208925819614629174706175
def wl (W : Nat) : Nat := raw% W &&& 511
def wz (W : Nat) : Nat := raw% (W >>> 9) &&& 32767
def wf (W : Nat) : Nat := raw% W >>> 24
/-- a table of lower bounds of `S z l` -/
def Good (S : ℕ → ℕ → ℕ) (T N : ℕ) : Prop := ∀ k, k < N → wf (wd T k) ≤ S (wz (wd T k)) (wl (wd T k))
/-- test of the table: `B` holds the summation ranges -/
def tabT (g : Nat → Nat → Nat → Nat → Nat) (T B N : Nat) : Bool := BW.all (fun k => force (wd T k) fun W => force (wl W) fun l => force (raw% (B >>> (20*k)) &&& 1048575) fun r =>
  force (raw% r &&& 1023) fun t => force (raw% r >>> 10) fun n => both (Low.ok l t n) (force (wz W) fun z => Nat.ble (wf W) (g z l t n))) 0 N
theorem tab_ok {S : ℕ → ℕ → ℕ} {g : Nat → Nat → Nat → Nat → Nat} {T B N : Nat} (hg : ∀ z l t n, Low.ok l t n = true → g z l t n ≤ S z l) (h : tabT g T B N = true) : Good S T N := by
  intro k hk
  have h := (all_iff _ _ _).mp h k hk
  rw [Nat.zero_add,fe,fe,fe,fe,fe,both_iff,fe,ble_iff] at h
  exact h.2.trans (hg _ _ _ _ h.1)
/-! marks -/
abbrev M := Nat × Nat × Nat
def lift (A B q n : Nat) : Bool := force (raw% A*A) fun a => force (raw% a+8000*q) fun c => force (raw% B*B) fun b => both (Nat.ble c b)
  (Nat.ble (raw% Nat.pow 1105 n*((a+40000)*80000)) (raw% Nat.pow 1000 n*(A*B*(80000+(b-c)))))
theorem lift_ok {A B q n : ℕ} (h : lift A B q n = true) : Lift.Valid A B q n := by
  unfold lift at h; rw [fe,fe,fe,both_iff,ble_iff,ble_iff] at h
  unfold Lift.Valid; rw [Nat.pow_two,Nat.pow_two]
  refine ⟨h.1,le_trans (le_of_eq ?_) (h.2.trans (le_of_eq ?_))⟩
  · show _ = 1105^n*((A*A+40000)*80000); rw [Nat.mul_assoc]
  · show 1000^n*(A*B*(80000+(B*B-(A*A+8000*q)))) = _; simp only [Nat.mul_assoc]
/-- read the marks; `V L z n` is the validity test; continue with the list of `(L,f)` -/
def cv (V : Nat → Nat → Nat → Bool) (T N l : Nat) (k : List (Nat × Nat) → Bool) : List M → List (Nat × Nat) → Bool :=
  List.rec (motive := fun _ => List (Nat × Nat) → Bool) k (fun m _ ih acc => both (Nat.ble (Nat.succ m.2.2) N) (force (wd T m.2.2) fun W => force (wz W) fun z =>
    both (Nat.beq (wl W) l) (both (V m.1 z m.2.1) (force (wf W) fun f => ih ((m.1,f)::acc)))))
theorem cv_ok {S : ℕ → ℕ → ℕ} {T N l : ℕ} (hT : Good S T N) {V : Nat → Nat → Nat → Bool} {k : List (Nat × Nat) → Bool} (ms : List M) :
    ∀ Q : List (ℕ×ℕ×ℕ×ℕ), (∀ t ∈ Q, V t.1 t.2.1 t.2.2.1 = true ∧ t.2.2.2 ≤ S t.2.1 l) → cv V T N l k ms (Q.map fun t => (t.1,t.2.2.2)) = true →
    ∃ Q : List (ℕ×ℕ×ℕ×ℕ), (∀ t ∈ Q, V t.1 t.2.1 t.2.2.1 = true ∧ t.2.2.2 ≤ S t.2.1 l) ∧ k (Q.map fun t => (t.1,t.2.2.2)) = true := by
  induction ms with
  | nil => intro Q hQ h; exact ⟨Q,hQ,h⟩
  | cons m ms ih =>
    intro Q hQ h
    obtain ⟨L,n,i⟩ := m
    have h : both (Nat.ble (Nat.succ i) N) (force (wd T i) fun W => force (wz W) fun z =>
      both (Nat.beq (wl W) l) (both (V L z n) (force (wf W) fun f => cv V T N l k ms ((L,f)::Q.map fun t => (t.1,t.2.2.2))))) = true := h
    rw [both_iff,fe,fe,both_iff,both_iff,fe,ble_iff] at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    have h₂ := Nat.eq_of_beq_eq_true h₂
    refine ih ((L,wz (wd T i),n,wf (wd T i))::Q) ?_ h₄
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨h₃,?_⟩
      have := hT i h₁
      rw [h₂] at this; exact this
    · exact hQ t ht
def hit (j D S : Nat) (fs : List (Nat × Nat)) : Bool := List.rec (motive := fun _ => Bool) false (fun (p : Nat × Nat) _ ih => pick (Nat.ble p.1 j) (pick (Nat.ble D (Nat.mul S p.2)) true ih) ih) fs
theorem hit_ok {j a S c : ℕ} (hc : 0 < c) {Q : List (ℕ×ℕ×ℕ×ℕ)} (h : hit j (a*c) S (Q.map fun t => (t.1,t.2.2.2)) = true) :
    ∃ t ∈ Q, t.1 ≤ j ∧ a ≤ S*t.2.2.2/c := by
  induction Q with
  | nil => exact absurd (show false = true from h) (by decide)
  | cons t Q ih =>
    have h : pick (Nat.ble t.1 j) (pick (Nat.ble (a*c) (S*t.2.2.2)) true (hit j (a*c) S (Q.map fun t => (t.1,t.2.2.2)))) (hit j (a*c) S (Q.map fun t => (t.1,t.2.2.2))) = true := h
    rw [pick_ble,pick_ble] at h
    have hr : hit j (a*c) S (Q.map fun t => (t.1,t.2.2.2)) = true → ∃ t' ∈ t::Q, t'.1 ≤ j ∧ a ≤ S*t'.2.2.2/c := fun h => by
      obtain ⟨t',a,b⟩ := ih h; exact ⟨t',List.mem_cons_of_mem _ a,b⟩
    split at h
    · rename_i h₁
      split at h
      · rename_i h₂
        exact ⟨t,List.mem_cons_self,h₁,(Nat.le_div_iff_mul_le hc).mpr h₂⟩
      · exact hr h
    · exact hr h
/-- a table of rows `lo, lo+1, ..., hi` -/
def go (R : Nat → List M → Bool) (hi : Nat) (L : List (List M)) : Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun i => Nat.ble (Nat.succ hi) i)
  (fun ms _ ih i => both (R i ms) (force (Nat.succ i) ih)) L
theorem go_ok {R : Nat → List M → Bool} {P : ℕ → Prop} (hR : ∀ i ms, R i ms = true → P i) {hi : ℕ} (L : List (List M)) : ∀ lo, go R hi L lo = true → ∀ i, lo ≤ i → i ≤ hi → P i := by
  induction L with
  | nil => intro lo h i h₁ h₂; have := ble_iff.mp h; omega
  | cons ms L ih =>
    intro lo h i h₁ h₂
    have h : both (R lo ms) (force (Nat.succ lo) (go R hi L)) = true := h
    rw [both_iff,fe] at h
    rcases Nat.eq_or_lt_of_le h₁ with e | e
    · exact e ▸ hR lo ms h.1
    · exact ih _ h.2 i e h₂
def c4 : Nat := 400000000000000000
theorem c4_eq : c4 = 400*unit := by decide +kernel
def c6 : Nat := 40000000000000000000
theorem c6_eq : c6 = 40000*unit := by decide +kernel
/-! the certificates with `10^32` -/
/-- `a/b` times the ratio of the tails is below one -/
def crt (a b i l : Nat) : Bool := Nat.ble (Nat.succ (raw% (a*(cM l*cH i))*force (jp i l) hE)) (raw% b*(25*10^32*(10^32*10^32)))
open Wits.Gaussian.V14.Geo.OuterTrial.Calc in
theorem crt_ok {a b i l : ℕ} (hb : 0 < b) (h : crt a b i l = true) : below (frac a b*hiM l*hiH i*fall i l) (Calc.k 25) := by
  have h : a*(cM l*cH i)*force (jp i l) hE < b*(25*10^32*(10^32*10^32)) := ble_iff.mp h
  rw [fe,hE_eq,show jp i l = jump i l from rfl] at h
  refine below_of ?_
  unfold fall
  rw [vl_mul,vl_mul,vl_mul,vl_frac' _ hb,vl_frac' _ Qp,Qv,vl_k]
  have hD := D_pos
  have hb' : (0:ℚ) < b := Nat.cast_pos.mpr hb
  have h₁ := mul_le_mul (uM l) (uH i) (vl_nonneg _) (div_nonneg (Nat.cast_nonneg _) D_pos.le)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (a:ℚ)/b*((Saving.Hard.Price.Acc.hiE (jump i l):ℕ)/D) by positivity)
  have h₃ := (Nat.cast_lt (α := ℚ)).mpr h
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h₂) ?_
  · ring
  · rw [show (a:ℚ)/b*((Saving.Hard.Price.Acc.hiE (jump i l):ℕ)/D)*((cM l:ℚ)/D*((cH i:ℚ)/D)) =
      ((a*(cM l*cH i)*Saving.Hard.Price.Acc.hiE (jump i l):ℕ):ℚ)/(b*(D*D*D)) by push_cast; field_simp,div_lt_iff₀ (by positivity)]
    refine h₃.trans_le (le_of_eq ?_)
    unfold D; push_cast; ring
/-! common parts of the row tests -/
def lv (O w L z n : Nat) : Bool := both (Nat.ble 1 z) (both (Nat.ble n z) (force (raw% O-w) fun A => force (raw% O+L) fun B => force (raw% z-n) fun q => lift A B q n))
theorem lv_ok {O w L z n : ℕ} (h : lv O w L z n = true) : 0 < z-n+n ∧ Lift.Valid (O-w) (O+L) (z-n) n ∧ z-n+n = z := by
  unfold lv at h; rw [both_iff,both_iff,fe,fe,fe,ble_iff,ble_iff] at h
  exact ⟨by omega,lift_ok h.2.2,by omega⟩
/-- marks with `n = 0` and the certificate for `1.105^z` -/
def lvP (w L z : Nat) (_n : Nat) : Bool := both (Nat.ble 1 z) (crt (Nat.pow 1105 z) (Nat.pow 1000 z) (raw% 25*(400-w)) (raw% 25*(400+L)))
def lvD (w L z : Nat) (_n : Nat) : Bool := both (Nat.ble 1 z) (crt (raw% 1000+z) 1000 (raw% 25*(400-w)) (raw% 25*(400+L)))
open Wits.Gaussian.V14.Geo.OuterTrial.Calc in
theorem lvP_ok {w L z n : ℕ} (h : lvP w L z n = true) : 0 < z ∧ below (frac (1105^z) (1000^z)*hiM (25*(400+L))*hiH (25*(400-w))*fall (25*(400-w)) (25*(400+L))) (Calc.k 25) := by
  unfold lvP at h; rw [both_iff,ble_iff] at h
  exact ⟨h.1,crt_ok (a := 1105^z) (b := 1000^z) (by positivity) h.2⟩
open Wits.Gaussian.V14.Geo.OuterTrial.Calc in
theorem lvD_ok {w L z n : ℕ} (h : lvD w L z n = true) : 0 < z ∧ below (frac (1000+z) 1000*hiM (25*(400+L))*hiH (25*(400-w))*fall (25*(400-w)) (25*(400+L))) (Calc.k 25) := by
  unfold lvD at h; rw [both_iff,ble_iff] at h
  exact ⟨h.1,crt_ok (a := 1000+z) (b := 1000) (by norm_num) h.2⟩
def lvO (O w L z : Nat) (_n : Nat) : Bool := both (Nat.ble 1 z) (crt (raw% 1000+z) 1000 (raw% 25*(O-w)) (raw% 25*(O+L)))
open Wits.Gaussian.V14.Geo.OuterTrial.Calc in
theorem lvO_ok {O w L z n : ℕ} (h : lvO O w L z n = true) : 0 < z ∧ below (frac (1000+z) 1000*hiM (25*(O+L))*hiH (25*(O-w))*fall (25*(O-w)) (25*(O+L))) (Calc.k 25) := by
  unfold lvO at h; rw [both_iff,ble_iff] at h
  exact ⟨h.1,crt_ok (a := 1000+z) (b := 1000) (by norm_num) h.2⟩
/-- the demand `a` at `j` -/
def ht (i j a : Nat) (fs : List (Nat × Nat)) : Bool := force (raw% 5*i-(j+1)) fun s => force (raw% a*c4) fun D => force (raw% s*s) fun S => hit j D S fs
theorem ht_ok {i j a : ℕ} {Q : List (ℕ×ℕ×ℕ×ℕ)} (h : ht i j a (Q.map fun t => (t.1,t.2.2.2)) = true) : ∃ t ∈ Q, t.1 ≤ j ∧ a ≤ (5*i-(j+1))^2*t.2.2.2/(400*unit) := by
  unfold ht at h; rw [fe,fe,fe,Nat.mul_eq,c4_eq] at h
  rw [Nat.pow_two]
  exact hit_ok (Nat.pos_of_ne_zero (by rw [← c4_eq]; decide +kernel)) h
def ht' (i j a : Nat) (fs : List (Nat × Nat)) : Bool := force (raw% 50*i-9*(j+1)) fun s => force (raw% a*c6) fun D => force (raw% s*s) fun S => hit j D S fs
theorem ht_ok' {i j a : ℕ} {Q : List (ℕ×ℕ×ℕ×ℕ)} (h : ht' i j a (Q.map fun t => (t.1,t.2.2.2)) = true) : ∃ t ∈ Q, t.1 ≤ j ∧ a ≤ (50*i-9*(j+1))^2*t.2.2.2/(40000*unit) := by
  unfold ht' at h; rw [fe,fe,fe,Nat.mul_eq,c6_eq] at h
  rw [Nat.pow_two]
  exact hit_ok (Nat.pos_of_ne_zero (by rw [← c6_eq]; decide +kernel)) h
/-- either `p` fails or `q` -/
def imp (p q : Bool) : Bool := pick p q true
theorem imp_iff {p q : Bool} : imp p q = true ↔ (p = true → q = true) := by cases p <;> cases q <;> decide
def orb (p q : Bool) : Bool := pick p true q
theorem orb_iff {p q : Bool} : orb p q = true ↔ (p = true ∨ q = true) := by cases p <;> cases q <;> decide
theorem pick_if {α : Type} (p : Bool) (a b : α) : pick p a b = if p = true then a else b := by cases p <;> rfl
def mx (a b : Nat) : Nat := force b fun b => pick (Nat.ble a b) b a
theorem mx_eq (a b : ℕ) : mx a b = max a b := by unfold mx; rw [fe,pick_ble,Nat.max_def]
def mn (a b : Nat) : Nat := force a fun a => pick (Nat.ble a b) a b
theorem mn_eq (a b : ℕ) : mn a b = min a b := by unfold mn; rw [fe,pick_ble,Nat.min_def]
end
end BW.Tab

section
/-! Lower bounds of `Aligned.score z l`, used by the row tables. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Tab
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
noncomputable section
def aT : Nat := 0x56cbb647f930072fd00057a6037c75e006efc0005a2d6ac2ad90062fb0005af906656340062fa0005bbdd5d88830060f9000596ebf54519005ef9000602192045b0006ef80005c777d8b50c005ef8000566e839699b005af8000609a9a98ae70060f70005ac559829bb005af700051fb5d1ed410056f700067747803253006ef60005e23174222b005af60005298b768e3f0056f600067e9dded049005ef50005a2737de4f60056f500068fb260a32f005ef40005b0a694db910056f40006a06772e9890062f3000608d3eefdd10056f30005b8e96b96970054f30007cb87912021006ef20006a5a1d29fea005cf2000610461ddfbf0056f20007dc65fed873006cf10006a6147d1b060056f10005b861a1c6ba0054f10007f23f7397a6006af000069e7bd4e5eb0054f00008030ae446fe0062ef0006a65c5a41680054ef000810adcfffa2005cee0006a713b316e40054ee0008296c827206005eed0007d37d9eaa420056ed0006a5031e509f0054ed00083b4711b556006eec0008260e6185820056ec0007c9aacdf9480054ec0006a52759889c0052ec00085289625770006ceb00081b8d8a4eb50054eb0007bef395a8ce0052eb0008621d655d430062ea000810374b773c0052ea0000590ae155d80044ea00087be44c19a8006ee90008646e5258870052e900005a76603c370034e90008861de930760052e80000b5338f1ed50034e800091a09a5d9420054e700089b9a217eea0052e70001138bc0d3740034e700092d31359f680052e60008b07f24b3d80050e6000116c9c2d52d002ee6000941c1a25a460050e5000176da7b3a20002ee5000afacbeb6ff80056e400095576dcc23d0052e400095410fb2cb6004ee4000179301d96810028e4000b186e35ac8e0056e300096bf1344b1f0050e300094251adac62004ce30001dab45ba76f0028e3000b39d5db2b4e0056e2000a545d0d278a0052e2000978f700939b004ce200092f636f0c87004ae2000240fc486b5a0028e2000b5917069f510054e1000afaf63d8f450050e10009787c2b0398004ae1000245fe373e1f0028e1000b7f55e494fb0056e0000b69b84cca920050e0000a7fe97367a5004ee00009776b58614d0048e00002aeac1855410028e0000b94d1067c5d0054df000b36c4c45016004edf000a516b4c96eb004adf000960bd0dbd0c0046df0003172060907f0026df000bb548d5ac8a004ede000aad5b64ca83004ade000a39cdfff15a0048de0009489ac35c150044de00031f57e4de040026de000bd91718f7f0004edd000ac09f3fa986004add00097a1e8bfd360044dd00092eee7955f90042dd00038c6fcb65bc0026dd000bf88836e3d7004cdc000ac00e24e9d80048dc00098ab1ea3e590042dc0003965ccabc500026dc000c1aab20c8ed004cdb000abf4aea8fbe0046db0009e9adc933860042db00040440d761350026db000c3cd7d2dc4a004ada000abf5f83c2540044da000a4be92ed64a0042da000411a6180b6a0026da000c6a1fa1d3490056d9000c5e104092310048d9000ab18cb0f06d0042d9000482a749233d0026d9000c84fc4e4c610048d8000ba9ade970e30044d8000a90616c8bab0040d80004fe336b64ed0034d800048d33967d9b0026d8000ca84aa346130046d7000ae0bebff3db0042d7000a6d4aad2766003ed7000506be97fdc90026d7000cd8958ea3b80052d6000c918f7843290044d6000ad305cc8751003ed60005884fd41fde0034d6000512149ff2c80026d6000d0050be3642004cd5000c6bbda037200042d5000aac096ec8db003cd500059495b26fea0034d5000521a13c9a480026d5000d2367e72d7e004ad4000c439d4dfb720040d4000b134ef87211003cd4000613a1af0b280034d400052bc8d58ddf0024d4000d444a7751bd0044d3000c195413f6c8003ed3000ae811c5222f003ad30006247b9c880b002ed300053bbaf120710024d3000d75a19a08b2004ad2000c8d49de3044003ed2000b3a7c2ec7eb003ad20006a7c13898200034d20005904859b8db0024d2000d9d684bdfef0050d1000d053cd18168003ed1000bbd112d5049003ad10006bb955737dc002ed10005ca12b529c20024d1000dc68e7897a40048d0000cd400532e27003cd0000b3af6c102f70038d0000a559f3cb4960034d0000623d29312c30024d0000dee41a9dca80044cf000ca0399355d3003acf000b3b09bb767b0036cf0007cde9d18823002ecf00065e57af47650024cf000e1ef77462ca0048ce000d1730fb5ac7003ace000b3a9df249a70036ce0007e4ed602c7e002ece00066e63b155ff0024ce000e4814580f9d004ecd000d92489a872f003acd000c2f34084c330036cd000871fad0faa4002ecd0006c4dd7947dc0024cd000e661166d79f0040cc000d5616e2979b0038cc000b47118f7bf40032cc00088a48e2e0fb002ecc00070c3b27c77c0024cc000ea20bdf4d2b0040cb000d16e48501f20036cb000b75585e85050032cb00091f373dd3cc002ecb00073d5cb5a1170024cb000ecdaa0ee0260040ca000d900114c4a50036ca000b942d3bec5f0032ca0008b1a5beb92f0028ca00077334433be10024ca000ef53a9f7434003ac9000e0d62d1f5090036c9000b21e5c3235f002ec90007dd2b66da690024c9000f2f155e35490040c8000e8e144511ae0036c8000b87f2cf26dd002ec80009650727a8780028c800077318d87c5e0022c8000f52f945ce5b003ac7000e42253952130034c7000bf1c8f4ae0b002ec700097b8ef3d3730028c70007b1d5acf2ee0022c7000f8cc090e5770040c6000ec3762a50b30034c6000b9cd4b63ebc002cc6000a1ed244b3c40028c600081b0a8c9d710022c6000fc716a44ed80052c5000f4971dee06c0034c5000c283ed426dd002ec5000b43598035df002ac5000a6d901414a30028c500085cea9c657a0022c5000ff61edde942003cc4000ef14dab19830032c4000ba865f66932002ac4000ae3845625520028c4000872552317a10022c4001029af5ee2dd0040c3000f77afb6014e0032c3000c26c465f801002cc3000b4592e2af9d0028c30008e03fb0379f0022c300106a250daace0054c2001000ff5fc5320032c2000e32a4401783002ec2000ba9961016550028c2000926f3966b5c0022c200108f71b890720032c1000c117de19c450028c10009983ecee0e40022c10010cf649a34a70040c0001025f5f772980030c0000c2619d231600028c00009e3fb70bf510022c00011057d0c94db0038bf000fb7ffca08d6002ebf000ca95c2cb2860028bf000a037bf083d10022bf001144c9bb97fe003ebe0010405412af2a002ebe000ccd61707a100028be000a77f9763b160022be00117ade21c4570036bd000fc7687c365e002cbd000c831e68db7d0026bd000a03e67907990020bd0011bfd45a5ced0054bc00115dfa969578002ebc000f45d83afebb002abc000d4792d0f1160026bc000a5587da8f090020bc0011e84f574da30030bb000fc9af11a62c002abb000d622a3f1d110026bb000ace50ab4bfa0020bb00123041aab3d80032ba00104f11e135d2002aba000f3b4985ac7f0028ba000e2df857fb480026ba000b292682067d0020ba00127233419d530054b90011fe4a3233fe002cb9000fbd35785cda0028b9000e8ff3d397100026b9000b4a44a8952c0020b90012a83d870be5002eb800104034d49a270028b8000f14772817560026b8000bcf5c4386700020b80012f4d6a5ca560032b70010c9470041820028b7000fa041c47a1b0026b7000c29212ab0e70020b70013434f4fcaab0052b600128d189b8511002ab6001020610b1bf10026b6000ca38d22912a0020b6001374bdf62afa002cb50010a6a38eb3440026b5000d0f67f950cb0020b50013c410939889002eb400112d0781bd7e0026b4000d3963ba77fc0020b4001412ead01ecd0032b30011ba528030810026b3000ddea4fbc7850020b3001459bf02b78b0036b20012473b6cd8370026b2000e30cd41bb030020b20014a30afbe982003ab10012db8e5ec8290026b1000ea8ad7f4abd0020b10014f192b3af08003cb000136eddf7cfaf0026b0000f34b7ecd1e20020b000154032216a22003eaf00140a8988b22f0026af000fb70d5418710020af0015a61e823cff0052ae0014a475a284520026ae00102014ba06a60020ae0015e5a3722e060052ad00154768be21890026ad00107fabfaf1600020ad00164e6aeca9f90054ac0015e7b946bb9e0026ac0010fa380d818a0020ac00167e642474000026ab00119c61e49e690020ab0016e691f6b27b0028aa00123cfc4ce1ef0020aa0017433cb683080028a90012c813d996d80020a900179cb69b3f30002aa800134e72dcaf6b0020a80017fdb04df054002ca70013df69259c3e0020a700185b3e08e7a8002ca600146a6c56d39f0020a60018c67d843e50002ea5001500f1e859b70020a500192675f1577d0030a4001590153385d40020a400198de6cfc6920034a300162c558c967a0020a30019fb2ff446050034a20016bf940dc1c50020a2001a65cb92f18d0036a1001761237ec80a0020a1001adbd6a6b0bd003aa00017f7d1aa55e20020a0001b502ae15f57003a9f00189ec64d698100209f001bbfc67cd27c003c9e001927f6720d9d00209e001c34efaf104e003c9d0019e486e6e18b00209d001cbc0db09438004e9c001a80eba8e2e700209c001d38082f47fc004e9b001b1c59a9954e00209b001dc6ad1d90c200509a001bd00a3320fd00209a001e41f26e7e26005099001c84ba87a516002099001ec310731dcc005098001d2445b56775002098001f4f71a353dd005297001ddce4519cc7002097001fef8bbef52e005296001e7cf85be38c0020960020904c08733a005295001f3895ed38700020950021322d1f6ea8005294001fd7d9d56ae50020940021a9e48bfda5005293002092b042b73a002093002262550e20aa005492002133da5c36e9002092002303e7c4cc970054910021f3a23c68560020910023a6644bf2f300549000228d8430356e00209000247a35f02f7000548f00234ee42beb5e00208f002520464be8ca00548e0023e2d2ff789100208e0025c684346e9c00548d0024a56e92d13700208d0026a15c9c6a4c00548c0025358204f95f00208c00274ae1449d1100548b0025f472da54cc00208b00280bd54d06c9002e8a0028e88dd4c7b5002e890029c691537651002e88002aa4feaf04b2002e87002b8483964917002e86002c85488f1246002e85002d6a7c17d3f7002e84002e72b3cdff84002e83002f7e4aeefe7c002e8200308c5263780a002e8100319da2832175002e800032b14618b3aa002e7f0033dbd27ea3b8002e7e00352bcd07ecf1002e7d00364d35ccb5b8002e7c00379b3be40fad002e7b0038fdeadefe6f002e7a003a612c22dad4002e79003be97bd8c6b4002e78003d4a53d04006002e77003eea01b1fb71002e76004077bb84f63a002e750042423701d4de002e740044142dae890e002e730045b47037e35e002e720047a1afd9343f002e710049aad79193f9002e70004c18225e97c1002e6f0047ba283f3480002e6e00498a6185f0cb002e6d004c4e7143bcd3004c6c00477c22c6202e002e6c0049615105f87e004c6b00464fb764b177002e6b004cbb75e1ae1400466a0043dc71146e30002e6a
def aB : Nat := 0x120dd13cdb2b8c6228d0248cd298c911cd6270c930cc51fcce668502d4ca118d5328c2230d2254c765450204cb264ca174d22c4c3290c8128cd1d8ce228ce12cce62c501c4d4134cc62050190cb25cc4218c21f8ca1acc7604501b8d00e8c85f8505f8501c0ce0ecc85f0505f050130c95e450014f80d0c75dc5001d05298b8038fe250ba230c0050fd280b9260ba05cff2d4b4078fc2c0ad1ecbf5a85008cfd24cb5208bd5a0500b0f8210b621cb72c8b4594500d8f4234b458c50314af0d0f31c4b85805026cb2580500fced1d4b8304ab5785057850158e6344a8358a956c5056c50144e8284ae274b02c0b156450190e02eca8298ae55850178de26cab2c8ae550501d0d72bca932caa544501b0d613cbc53c5053c50224cc2a0ab53050530500f8d91e8cf358a3234b2528502a4c3144b951c5051c50104d5230c818cb551450514500f8d81f8ca19cb6508505085010cd3270c5240a95005050050154d1220c9178b44f45030ca8114d2270c0124b44ec504ec50164cb27cbf178b24e05028cac4e0504e0501b0b34d8502f4a91a8c24d85015cb14cc50250ad190c326cbb114b04c4504c4501b0c02b8b71ccac4b8504b850198c02d8b51b8ac4b0502a8a81b8bd29cb51a0af4a450250aa2acaf278b725ca249c5049c502ecb0180ac49050490502d4ac29cb3200a6488504885025caf28cb3164ab47c5047c502f8a747c500cca747450238aa474502cca82e0ad188ab468504685046850260b0140ae46050228a94605029cad0b8a245450454504545028cab44c5044c502d4a8128a944050270a52b8a8188a84385028ca225caa12ca842c50244a5280a8194a442450268a5294a90a49c41850418504185028ca62289b4105026ca0410501c49e4045040450404504045009c983fc503fc502b49b260a622c983f0502c497290a0190a23e8503e850280a009c953dc503dc502989e238953d4502a09a1c89d3c8502549e1649e3c0502889a1289f3b4502689a1009d3ac502689a0ec9f3a05027c960dc9d3985028c9108c8b38c5026c950888f3845025495084863785024c962888825c931e890364501d88f35c50190923505016093348501589333c50138913345011c91328500f88e320500f48e314500e48c30c500cc88300500c88a2f8500bc8923c7b0bc842e450080752d850080722287907c6d2c450078732bc500786f2b0500746a2a8500746829c5007466294500746428850074611fc710705e274500705c26c500705a1f06c0705925850070571e06b0705524450070542385007052230500f0760f0740f0720f0700f06e0f06d0f06b0f06a0f0690f0680f0670f0660f0660f4600f45f0f45f0f4600f85b0f85c0f85d0fc590fc5b1005810456104591085711052118500fc54104500a0500f850098500f0500a8500e450
theorem a_good : Good Aligned.score aT 409 := tab_ok (g := Low.alg) (B := aB) (fun _ _ _ _ h => Low.alg_le h) (by decide +kernel)
end
end BW.Tab
end

section
/-! Lower bounds of the sum with the odds `z/1000`, used by the row tables. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Tab
noncomputable section
def dT : Nat := 0x90b1bc2194ec13ad8000920dd428ef2be44d70009b756ce9f4ebb5cd6000a4b45289022c43ad50009ccc9f8b6668652d5000a62690732c5843cd4000b082cb717edc43ad3000a8276503af6822cd300090772ff2b215fd8d3000ba5f9ab5791c13ad2000ae334154ad58028d200091cee0299b35e52d2000bc954b97e85c43ad1000b3cb3abfc0a7e2ad10009b0946426c75cd2d1000c6a03295366be44d0000b52a922a4bd7c34d0000a5698a625226166d00009cca25e34755b58d0000c9760408c33c43acf000c39926b3c99822ccf000a8d4869e4745e52cf000a4a119493de59e6cf000d446ab0a48bca62ce000cafeb511ce0843cce000b23020135166166ce000a8b4ecb76f25878ce000d610873bb35843ccd000ba4eaea111562f8cd000b7336afe4795fd8cd000ae1dc8533e25710cd000a5951c2e5684f74cd000d8f74ac0a4dc13acc000d70772763d87a48cc000bc0ac26de8f5e52cc000b2b5e66b81c55aecc000ab405b5d9fc4f34cc000dada733a4458652cb000c824126932562f8cb000c1e1bf3e7b55e52cb000b63cc75f1905452cb000affd7ce637b4de0cb000dd28cb5b06e8a9aca000cd49d794a146166ca000c1d781d00ed5710ca000bce0182fc4252fcca000b31b0803b774b66ca000deeef53ce68a0bec9000d88de6c18d76492c9000cf164ca99685fd8c9000c219ed8a71451aac9000bd12e44ef394de0c9000b197e193026459cc9000e28981045f1843cc8000d919ead053e5e52c8000c6081939c164f74c8000b66f17049484480c8000ae7a5d694253f3ec8000ec5691d1f1b94f6c7000deee848cb0a5cd2c7000cc9ab1b5ed14f18c7000c051ceda21d46bac7000b13e06b5f193d40c7000eeaec9f5e289082c6000df2c7ae64465710c6000ce2039707474b66c6000b765c6b80da3d40c6000ee6d35e567568a4c5000e11921600ae52fcc5000d78f103b95c4c9cc5000cc436ef6bfd459cc5000bc79f9a0c383c48c5000ee61a510a5759e6c4000dccf2cf748d4b66c4000c2c896314443c48c4000ee83f4ac5bd6570c3000e2ea458f79c4a34c3000c642c43fbfa3b52c3000ee723ec11ce5710c2000e8b50f62afb4906c2000cf14f43efcb3b52c2000ee86e2ffc3651aac1000ea7acd4a89a459cc1000d42a8b515483a62c1000ee727dceb6346bac0000e5ec91275613f3ec0000d7b8fcddcef3a62c0000f000fa21fa647debf000eb96170b1393e3ebf000e0be56003bf3974bf000f2691ef307c3f3ebe000e3e3519092b37a4be000dc905355a2b3508be000f682b13ff646e30bd000ed655c09d62388abd000e33881ce6083430bd000f755722cb4f414cbc000eaa7f8776983430bc000fbb9bac8dee6c8ebb000f238edb84b63430bb000fda001143377500ba000fab908988313430ba000ff10dc02a313430b900102090194b5b3430b800104d9807ae4c3430b700107aca6f3ce83430b60010ab840f08273430b50010dba3aa83d73430b40010fd11d4bdda3430b30010a5cec88fde3430b20010d3cbbeaab43430b10010fea40f71d43430b00010d8870106613430af0010ff7e07b5e53430ae
def dB : Nat := 0x188c8178c8194c0194c026cb8318b0194c0298b02b0b01acb82bcb025cb8190b82d0a8320b01acb826cb0350a829cb018cb82b4a835ca8360a8190b8294a836ca8324a8300a037ca037ca0364a834ca817cb835ca034ca8344a833ca8228a8368a0304a82e8a8344a81e4b0340a0360a035ca0338a8184b0350a02a8a835ca0354a0334a81c8b03709834ca0348a0350a0198b036498344a033ca0324a8190b035c98328a0318a8228a834c98334a0324a0330a02a4a0318a0314a01d8a8338982d4a0218a832c9833498218a83249830ca0280a03209829ca0228a03149830c982aca02fc982cca013cb02e4a030098208a02f09812cb02e098114b02e49829498250a0220a01fca01e0a01c8a01b0a0184a8178a0168a8150a8148a0
theorem d_good : Good Low.dsum dT 114 := tab_ok (g := Low.dns) (B := dB) (fun _ _ _ _ h => Low.dns_le h) (by decide +kernel)
end
end BW.Tab
end
