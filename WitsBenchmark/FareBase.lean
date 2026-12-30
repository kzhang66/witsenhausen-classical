/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP94Depot030
@[expose] public section

/-! Fast tests for the strips of a fare: packed tables, and sweeps that read a list once while the index grows. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
open Saving Saving.Hard.Price.Acc BW
def cT : Nat := 0x1c6b286edd35bc71a5cc0f7a7b81c66ca498de790718cb9b5e87ca1c5e9fad77f6f07164795e767ad1c52aaca3d8af0712d15cf8092c1c42eed33c63e470e69ddcbd5101c2f6ffeb2859070912463459fd1c1833849d94d4702cc0448814e1bfd3f9d5536786fb98c6028f8c1bde9b7fe0ce686f37a78cd0ac21bbc4f600911cc6ea7348fea5751b96646c25f0286e085a14551a51b6ce4caa96a186d5b42a00a3af1b3fdb9767fdf86ca01c88bb1661b0f54e09f64bc6bd719e769e231adb5da3bc6ac86b00708b008ef1aa403c9e0c1e06a1c59e9e96371a69562429ba6c692b1312ad2b31a2b6467b8e370682cdc9b9b17019ea3f297fa0c86721fa917eaee19a5f7d9ced808660ab4656876e195ea0bfabe40464e754d98e26a19144cf3ec0ee863b829ed4792318c7105c17e258627d84c82da011876ffa517abac6137b9a460e251824303daaa1705fe71fb7fda4a17ceb850aa255c5e8c111dc37741776aebf1aabf45d26eabcf677c171c2b1a0be0785bb80c3080cb916bf459c49a8d45a3fd7ad5af4f16601723dfb9d858beb1e841dca15feb92b71783c573501fac198a159b45c367eeb055a331479c28a1535d78af7ac185409ab5e938aa14ce89a90068845268dddf9eb58146577c4c858cc50c1385d912e013fabdfe9523244f132c403d11e138e78e82470104d5f2ca6179771320c57d061b444ba5ae456822012b1c11ada10e849e7274d0a2b21241897973ead048240f44ca5d711d03ca2e66828465cdeed6758f115df8eb78e110449210203eb2210eadce988dcec42c41daeaed221077076d59f7f440f383413674010029778d649043f20bd365a8b50f8dac37417cf83d4c48815b7170f1864f4e0e0683b76a288c241e0ea2e1169a939439a04904cf5ae0e2d40118e265c37c9b9ddd2fdd0db7a162a8dcb835f3730a791230d42248637dc18341df26e111080ccce8ef7a83e83249b5b6db1c20c580e0037324830773a3c635120be3b30054b6582ea6fcddf447c0b6ff7157aaf702cd979e129c900afcf93abb17442b0f2cd0aca670a8ad8384732542948905b209de0a19b29b321ed027861e324d22709a9a6ad4336dc25c84eea89d55093ad26cda767c240f99da7767f08cd5384e910b0225c74fb0d89e08614745005a3c20af54c80670907f6ca99792a241f08ac20b06d2078dfa03b5c97c1d68ec292de880726f19280855c1bd0842c2c01306c1ccda88edbc1a3fe17d17e70065ea6ef01c3d018b76f5adaed105fd9a5a619228173796d325287059ec11747deec15c0bea64e4ad0542348988df3814534b2bd43f804e80d7761883c12ef9e377ee8c04906402d5cfb8119616ff302d3043b4fa33ae280104712016758c03e8e71eef0b740f02e8ec7ea2a0399408540f9b40dc9f286a97a6034c71288807a00c9c8296ba07a03028d986f17740b7ae9cdb416202bba99c738c780a6575b1336d10277d82e99da30095c7086ab5b302372b765914180860213f8505801f9b4c3beda500770cb6621cab01bf848accf00c068eaf0bc6d0a0188aa5f11b97405ba08b77693d015534ef7ccec004f31155bd0f00125320270c2600439fe2972d1700f8ae72132760038f00bd7b19100cfb628dbd4f002f246d780c0200aa541e6452a80263fa6bb58c30088925478483001e441919725b006a79d467b98001733e79bcb9d005012ac9bc73c01110f64b001a003963ee6e98f800bdce9ad420b002673ac470544007992655c881001746f7f878e800446d0855bd8000be1e1678d0c001e6cbdc1a160004477573a8ec00079bb1c881d000079bd25f9f40000000000000
def sT : Nat := 0x1b3e204b50939c6bd5877f1f0621aaca90b80ea1c698fe0f4930101a1b51e2d2809c674ae1a7d93ad198a2e3f1f9dec6506d7375ea5318f9518077fce462c40f00044e01868cef3f10b506082d60869d2d17d8b9ce7b3d505e4378ec4eeb117492527bdd7545c0643c8118df16ba23f4fa8f0459cb82244e31d162bc903fa615857937ee1a7994159e26f604f978555e8424bb96d1511503ae401b8532cdb424a2591485570bf3b3ec50feccab9426813fa4d6741fbc44ed49fdaf70421370450abd79444cae9b40ca6c112e74f6f75ad484a8d043085402125f7dc4ed95f448701ece2ec8111d8e0ec81fb0446582dfc211ec11538974e4a5d44445734921ba510cf8795adba6042382eded4dba104ceb2b04611840309f70909740fcbc3b15feb103e2f022a941110f4c20416293803c3392a1a76850ece0f8bcefa803a3e8ac328b6f0e519fd5996e30385022c58a6880dd6def4160f9436689119470fe0d5dda4944d8ec34880a5a4ec2a0ce69ec03c836c32aec141f1e080c7138c9b541b430dce6994d0cc0bfdb458b43c102f12a92c39faf0b8c1cdf58b2a82d5035bcc88f20b1c7d4bcba0f82b95b6f743ab20aaee00552b45429e35566c4ddf0a434ee9875e102839376a5a04a09d9d349b2c0402697812abfc46097275e84f29ec24fe5490b39c9090d3ef6afcd8c236dd13be029d08aa3612cf52bc21e6147a6606e0849624545d94c20673941038f807eac9ff66f9601ef15823dd9fd078e73198841ac1d84874feb3d8073462d170aa281c20da8505ee806dc9dc8f166181ac66310a053c06872804a875fc19752fc924720063404eaed4e00182d4d09fae6d05e33742e7dad816eec4b03c18f0594c133d2237415b99e180c47c0548a44464ba3c148dde1aa32e004fee15a6e259c136b870cffbf004b778ba955bb8125298bf4857a04726a084761d01143107cd78d3042fb445d01428103ce90cf597c03ef55d49e10040f401ab43e24e03b14c75b1ad440e4c9b36b23460375954a36ea300d625dda75707033c2cd44a20080c81536b3645c03050ef7e74bd80ba96a3e3fd1b02d036fc03ab680ada8e3734906029d9f8bd163040a14a8cd7085c026d42b82cd5400957a1121171a023f19f9334b3408a35bb6a370302131e3002802407f7bb14703ed01e947a8a098d807549f346f2f701c18e1c0c03ec06b9e5d7d3aad019be8b272b5fc06276a8137f7201784e059029a4059d067e61cf70156b423318128051a90f29e2d50137108fdf1d74049fdee1b180201195849aaf3c0042cc33b5963700fd7fcb22e1f003c10ee75cc0900e37b0e663748035c90d22720400cb3d905d9e8c02ff15f9ebccf00b4ba54148cb402a8697c4d40c009fe3e6334ed4025854a485385008cac6098c8dc020e9efa099f7007b056e12ee9401cb0e4faa6d1006ae04e34f7a8018d66d324611005c2dd94a482001556b1d247b1004ede8464fe5c0122dc41b7de10042e2658710c000f579e123bca00382937e4ddf400cd023920cad002ea260400bac00a932367598200263cf159898c0089c586eb1c4001ee7b07987b4006e76ab96a7b0018911a0c2a340056ff0b7452d0013276651bd70004317064cf11000e988e212a4c00327607e2783000ad24fbb63b00024d29b5dbb10007c233ae82f40019e27ef843200055591c7442800115ab7dd063000379960f8f78000aefa63aa5a00021b45d8b9700006551981d7d00012784d020b000033e64ca90c00008b1a1ccd2400015e735a735000032b584b1b0000067dd470e100000af498305000000cfc2e5c600000067e27ddc0000000000000
def qT : Nat := 0x3148300193dac009811c0032ad3c00fcf95004c8324016894c0067544001d35f80082c16802448af009eef1402b578600bbad18032785300d8e194039e54900f656d00415dda01148020048ff7d01336f7c050d3ed0152e208058c8400172fee8060e2d5018de274067b09801a9293006ceb3401c4b9b8073cab801e0989807abbb701fcb488083a1c50220b64808cb1d9024561b4095ec74026ab86809e6909028cee7c0a8064002afa2580b0cfd102ce68e40b7df1702e9536c0c08df3031b5d400cd2d82034e1a3c0da041a038205000e7135503b15aac0f2fdf503e142300fc271c0411d06010a6a940441b368113b07d0471541c1250f6304b768dc136ae1504fe9ba0148a8df0546f548158f9f30580bfe816758d905cb736c17a3054060636c0189bce00637d8cc199d96006974fc01b1e5ef06f82d601ca506c075aa3fc1e30e5507be84081f988c8080d8694213101508746b2422a1cc508d2ecc02379ff5092cd1b8250b9ba09846e882719b040a08d418292f2480a8f28c82b4bfa50b1733dc2d7032b0b91d6f02f5e1480c1db05c31154a60c78233433465100d07edc8350e19a0d5ee11036df6e90e11666c39ae04e0ec617503c8598c0f7d2ff83f6623d103670e8424f9e510f1eca844ea18e1182b5a4479a579122a6e2c49c720612d37db04d0a625137cbd484fa72d1145771a453133cc153146e4567542a15e900485954f7016c13c0c5cb36731797d3e45f93d80184f737862e20a319213aa065a894f19d241c068e87b81aa1f4f06c21ce01b4e61d46ed44951c1c103071f62541ce1fad87487aae1d858d54779d03a1e4f29507a263071ef1ccac7d46a661fbc270880262132044e9b08365dd5212ace98865f53121c4970487ba7d32253ab5c8ab77e32307baf08da24c923b899309093f25248e644893b27f525476394965aca225db8aac97ff81826b184409b6df0d277528289e52a0e282b059ca0f0b2c28d30c24a325d0f2960e0bca3b3fc2294d63c4a654ceb2a09d130a9b6f542ac2ef90abd82fb2b9bd878af0905d2c68d928b13b8ce2cf684fcb319c802d680c78b825f0c2d735948b8ce3172ed5bf24bddebd42e6a5c18bcb0cef2fc99144c1b0f0b310e8504bf5614e308e8d00c435702319d9b9cc8b482532bbe3d8cd2779231decb50c9c94e432e69dd0cdcf4c334001a20d22dae93515c02cd67c411335f8dc8ce36d8f343fd384d12732e34fc9ef4d453a6c35bd2f68d994922359c1b98d91589f36ee4648de5b049383ecd24daf127c37551034dfb424938842da0e469d9f39afdc78e9116143ad7e2b0e1d46a439025c20e649bfa3a217498eabd8b13b3c3304ef1f7783c525bd4f36e9563d63b2e8f7a9f3b3e6ffbccfbd09fb3f76f9acffe1a5b3b1e5dfceecc31e3c10ca0cf23d9563d0c79bcf61ffec3e01efa4f9e90853ef0ef80fd97c1a3fd93d59012b3b640ba9d8504a287e4194d4dd07fcbb941ebfaa9093911642aea70d0c346f543699bd50f10810441ca26111cc6e244c78521146762a456a0fad16e08f646040eed19372ae3fbbbf6100446e2406d6285025363940e7cfb50390d9e412e0dd905d5dea41ba6e61060638941bd9c0d07dcce7422e5019098bb3b429505a50b1257e42f199c90c70346429321410ad42b142d467950bc4d28430b6f0d0c8c50a4338216d0d2a521435a6b4d0dfb41c43c1bfd9100873143c34dfd0feabf1442f7ded1186cff44914da512f91b144e89b5914411e3453547ad155e60e457735d5165075445ae4ba91716f8145da71b917b191445fb9371181ff4146119f151861df9461c85e118771eb461c3c1d185f88d4610b929181b01945f9f78517a979645d7f4e5170aed845aab239163f682457233ad1547009452e80b51421db444dfa41916473174564a51914d296e4501d08d1330a084563fd9914a652144ec4a8512b08b2446920c5138b5c2449aa8f5113e52c44ac6aed116f7a4440860fd1115f0843ec39690e3fedb43aa58b90d201ef433fcafd0c5625042a97601095bd5d41af4b0127e1682499cae3924f8f6e48dd0cc921e47f748127b991ea4937483953751f268eb47573a551bcf8e946a75289195ee8346051d4116bdfdb4556e40913ed3b3449cc39910ed1a5
def cS (j : Nat) : Nat := raw% (cT >>> (54*j)) &&& 18014398509481983
def sS (j : Nat) : Nat := raw% (sT >>> (54*j)) &&& 18014398509481983
def qS (j : Nat) : Nat := raw% (qT >>> (30*(j-194))) &&& 1073741823
theorem wave_all : BW.all (fun j => BW.both (Nat.beq (cS j) (cosLo j)) (Nat.beq (sS j) (sinLo j))) 0 194 = true := by decide +kernel
theorem q_all : BW.all (fun j => Nat.beq (qS j) (Quarter.saved j)) 194 606 = true := by decide +kernel
theorem all_get {f : Nat → Bool} {a n j : Nat} (h : BW.all f a n = true) (h1 : a ≤ j) (h2 : j < a+n) : f j = true := by
  have := (all_iff f a n).mp h (j-a) (by omega)
  rwa [show a+(j-a) = j by omega] at this
theorem cS_eq {j : Nat} (h : j < 194) : cS j = cosLo j := Nat.eq_of_beq_eq_true (both_iff.mp (all_get wave_all (Nat.zero_le _) (by omega))).1
theorem sS_eq {j : Nat} (h : j < 194) : sS j = sinLo j := Nat.eq_of_beq_eq_true (both_iff.mp (all_get wave_all (Nat.zero_le _) (by omega))).2
theorem qS_eq {j : Nat} (h : 194 ≤ j) (h' : j < 800) : qS j = Quarter.saved j := Nat.eq_of_beq_eq_true (all_get (f := fun j => Nat.beq (qS j) (Quarter.saved j)) q_all h (by omega))

theorem pay_zero (xs : Strip) (c : Nat) : pay xs 0 c = true := by
  induction xs generalizing c with
  | nil => rfl
  | cons e ys ih => obtain ⟨t,w⟩ := e; simp [pay,ih]
def nearF (L A j : Nat) : Nat := raw% (A*cS j+2*L*sS j+4000000000000*j*j)/10^9
def bidF (L V D g j : Nat) : Nat := raw% cS (pick (Nat.ble 97 (j-g)) 97 (j-g))*V/10^15+4000*j*(5*L+j)-D
def valF (xs : Strip) (i : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun e _ ih => Nat.add (Nat.mul e.2 (Nat.sub i e.1)) ih) xs
theorem valF_eq (xs : Strip) (i : Nat) : valF xs i = value xs i := by
  induction xs with
  | nil => rfl
  | cons e ys ih => obtain ⟨t,w⟩ := e; exact congrArg (w*(i-t)+·) ih
def tailF (L K : Nat) (xs : Strip) : Bool := force (raw% 10000000*K) fun B => force (raw% L+320) fun M =>
  BW.all (fun i => force (raw% 2*i) fun d => force (raw% (L-d)+(d-L)) fun x => force (raw% M-d) fun y =>
    Nat.ble (raw% B+25000*(x*x)) (Nat.add (valF xs i) (raw% 25000*(y*y)))) 0 321
theorem tail_ok {b : Plan} {xs : Strip} (h : tailF b.L b.K xs = true) : Tail b xs := by
  intro ⟨i,hi⟩
  have h₁ : 10000000*b.K+25000*(((b.L-2*i)+(2*i-b.L))*((b.L-2*i)+(2*i-b.L))) ≤ valF xs i+25000*((b.L+320-2*i)*(b.L+320-2*i)) :=
    by
      unfold tailF at h; rw [Debit.fe,Debit.fe] at h
      have h := all_get h (Nat.zero_le i) (by omega)
      rw [Debit.fe,Debit.fe,Debit.fe] at h
      exact ble_iff.mp h
  rw [valF_eq] at h₁
  have h₂ : ((b.L:ℤ)-2*i)^2 = (((b.L-2*i)+(2*i-b.L) : ℕ):ℤ)^2 := by
    rcases le_total (2*i) b.L with g|g
    · rw [show (b.L-2*i)+(2*i-b.L) = b.L-2*i by omega,Nat.cast_sub g]; push_cast; ring
    · rw [show (b.L-2*i)+(2*i-b.L) = 2*i-b.L by omega,Nat.cast_sub g]; push_cast; ring
  show (10000000:ℤ)*b.K+25000*((b.L:ℤ)-2*i)^2 ≤ value xs i+25000*((b.L+320-2*i : ℕ):ℤ)^2
  rw [h₂,pow_two,pow_two]
  exact_mod_cast h₁
theorem pick_no {α : Type} (a b : α) : BW.pick false a b = b := rfl
theorem beq_no {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h
def sumW (P : Strip) : Nat := List.rec (motive := fun _ => Nat) 0 (fun e _ ih => e.2+ih) P
def sumC (P : Strip) : Nat := List.rec (motive := fun _ => Nat) 0 (fun e _ ih => e.2*e.1+ih) P
theorem sumW_cons (e : Nat × Nat) (P : Strip) : sumW (e::P) = e.2+sumW P := rfl
theorem sumC_cons (e : Nat × Nat) (P : Strip) : sumC (e::P) = e.2*e.1+sumC P := rfl
theorem sumW_app (P : Strip) (e : Nat × Nat) : sumW (P++[e]) = sumW P+e.2 := by
  induction P with
  | nil => show e.2+0 = 0+e.2; omega
  | cons a P ih => rw [List.cons_append,sumW_cons,sumW_cons,ih]; omega
theorem sumC_app (P : Strip) (e : Nat × Nat) : sumC (P++[e]) = sumC P+e.2*e.1 := by
  induction P with
  | nil => show e.2*e.1+0 = 0+e.2*e.1; omega
  | cons a P ih => rw [List.cons_append,sumC_cons,sumC_cons,ih]; omega
theorem pay_pre (P R : Strip) (t w n c : Nat) (h₁ : sumW P ≤ n) (h₂ : n ≤ sumW P+w) (h₃ : sumC P+(n-sumW P)*t ≤ c) : pay (P++(t,w)::R) n c = true := by
  induction P generalizing n c with
  | nil =>
    have h₂ : n ≤ w := by have : n ≤ 0+w := h₂; omega
    have h₃ : n*t ≤ c := by have : 0+(n-0)*t ≤ c := h₃; rwa [Nat.zero_add,Nat.sub_zero] at this
    simp [pay,min_eq_left h₂,h₃,pay_zero]
  | cons a P ih =>
    obtain ⟨t',w'⟩ := a
    rw [sumW_cons] at h₁ h₂ h₃; rw [sumC_cons] at h₃
    dsimp only at h₁ h₂ h₃
    have hr : pay (P++(t,w)::R) (n-w') (c-w'*t') = true := by
      refine ih _ _ (by omega) (by omega) ?_
      rw [show n-w'-sumW P = n-(w'+sumW P) by omega]; omega
    have hw : w'*t' ≤ c := by omega
    simp [pay,min_eq_right (show w' ≤ n by omega),hw,hr]
/-- sweep for `pay` -/
def sw (F : Nat → Nat) (fuel : Nat) : Nat → Strip → Nat → Nat → Bool := Nat.rec (motive := fun _ => Nat → Strip → Nat → Nat → Bool) (fun _ _ _ _ => false)
  (fun _ ih j xs W C => BW.pick (Nat.beq j 800) true (List.rec (motive := fun _ => Bool) false (fun (e : Nat × Nat) R _ =>
    force (Nat.add W e.2) fun W' => force (raw% (j+1)*40000) fun n => BW.pick (Nat.ble n W')
      (BW.both (Nat.ble (Nat.add (Nat.mul n e.1) C) (Nat.add (F j) (Nat.mul W e.1))) (force (Nat.succ j) fun j => ih j xs W C))
      (force (Nat.add C (Nat.mul e.2 e.1)) fun C' => ih j R W' C')) xs)) fuel
theorem sw_ok (F : Nat → Nat) (xs₀ : Strip) (fuel : Nat) : ∀ j xs P, xs₀ = P++xs → sumW P ≤ (j+1)*40000 → sw F fuel j xs (sumW P) (sumC P) = true →
    ∀ k, j ≤ k → k < 800 → pay xs₀ ((k+1)*40000) (F k) = true := by
  induction fuel with
  | zero => intro j xs P _ _ h; exact absurd h (by simp [sw])
  | succ fuel ih =>
    intro j xs P he hw h k hk hk'
    cases xs with
    | nil =>
      have h : BW.pick (Nat.beq j 800) true false = true := h
      by_cases hj : j = 800
      · omega
      · rw [beq_no hj] at h; exact absurd (show false = true from h) (by decide)
    | cons e R =>
      have h : BW.pick (Nat.beq j 800) true (force (sumW P+e.2) fun W' => force ((j+1)*40000) fun n => BW.pick (Nat.ble n W')
        (BW.both (Nat.ble (n*e.1+sumC P) (F j+sumW P*e.1)) (force (Nat.succ j) fun j => sw F fuel j (e::R) (sumW P) (sumC P)))
        (force (sumC P+e.2*e.1) fun C' => sw F fuel j R W' C')) = true := h
      have hj : j ≠ 800 := by omega
      rw [beq_no hj] at h
      have h : (force (sumW P+e.2) fun W' => force ((j+1)*40000) fun n => BW.pick (Nat.ble n W')
        (BW.both (Nat.ble (n*e.1+sumC P) (F j+sumW P*e.1)) (force (Nat.succ j) fun j => sw F fuel j (e::R) (sumW P) (sumC P)))
        (force (sumC P+e.2*e.1) fun C' => sw F fuel j R W' C')) = true := h
      rw [Debit.fe,Debit.fe,Debit.fe,Debit.fe,pick_ble] at h
      split at h
      · rename_i hn
        rw [both_iff,ble_iff] at h
        rcases Nat.eq_or_lt_of_le hk with e₁ | e₁
        · subst e₁
          rw [he]
          refine pay_pre P R e.1 e.2 _ _ hw hn ?_
          have h₁ := h.1
          obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hw
          rw [hm,Nat.add_mul] at h₁
          rw [hm,Nat.add_sub_cancel_left]; omega
        · exact ih (j+1) (e::R) P he (hw.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) h.2 k e₁ hk'
      · rename_i hn
        rw [← sumW_app,← sumC_app] at h
        exact ih j R (P++[e]) (by rw [he]; simp) (by rw [sumW_app]; omega) h k hk hk'
/-! values -/
def hd (xs : Strip) (i : Nat) (f : Nat → Nat → Strip → Bool) (z : Bool) : Bool := List.rec (motive := fun _ => Bool) z (fun (e : Nat × Nat) R _ => BW.pick (Nat.ble e.1 i) (f e.1 e.2 R) z) xs
theorem value_cons (t w : Nat) (P : Strip) (i : Nat) : value ((t,w)::P) i = w*(i-t)+value P i := rfl
theorem value_app (P R : Strip) (i : Nat) : value (P++R) i = value P i+value R i := by
  induction P with
  | nil => show _ = 0+_; rw [Nat.zero_add]; rfl
  | cons a P ih => obtain ⟨t,w⟩ := a; rw [List.cons_append,value_cons,value_cons,ih]; omega
theorem value_step (P : Strip) (i : Nat) (h : ∀ e ∈ P, e.1 ≤ i) : value P (i+1) = value P i+sumW P := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    obtain ⟨t,w⟩ := a
    have h₁ : t ≤ i := h (t,w) List.mem_cons_self
    rw [value_cons,value_cons,ih (fun e he => h e (List.mem_cons_of_mem _ he)),sumW_cons,show i+1-t = (i-t)+1 by omega,Nat.mul_add]
    dsimp only; omega
/-- state of a sweep -/
structure At (xs₀ : Strip) (i : Nat) (xs : Strip) (s v : Nat) : Prop where
  ex : ∃ P : Strip, xs₀ = P++xs ∧ (∀ e ∈ P, e.1 ≤ i) ∧ s = sumW P ∧ v = value P i
theorem At.start (xs : Strip) : At xs 0 xs 0 0 := ⟨[],rfl,fun _ h => absurd h List.not_mem_nil,rfl,rfl⟩
theorem At.low {xs₀ xs : Strip} {i s v : Nat} (h : At xs₀ i xs s v) : v ≤ value xs₀ i := by
  obtain ⟨P,rfl,-,-,rfl⟩ := h.ex; rw [value_app]; exact Nat.le_add_right _ _
theorem At.next {xs₀ xs : Strip} {i s v : Nat} (h : At xs₀ i xs s v) : At xs₀ (i+1) xs s (v+s) := by
  obtain ⟨P,h₁,h₂,rfl,rfl⟩ := h.ex
  exact ⟨P,h₁,fun e he => (h₂ e he).trans (Nat.le_succ i),rfl,(value_step P i h₂).symm⟩
theorem At.drop {xs₀ R : Strip} {i s v t w : Nat} (h : At xs₀ i ((t,w)::R) s v) (ht : t ≤ i) : At xs₀ i R (s+w) (v+w*(i-t)) := by
  obtain ⟨P,h₁,h₂,rfl,rfl⟩ := h.ex
  refine ⟨P++[(t,w)],by rw [h₁]; simp,?_,(sumW_app P (t,w)).symm,?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h₂ e he
    · rw [List.mem_singleton.mp he]; exact ht
  · rw [value_app,value_cons]; rfl
def srt (xs : Strip) : Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun (e : Nat × Nat) _ ih lo => BW.both (Nat.ble lo e.1) (ih e.1)) xs
theorem srt_zero {xs : Strip} : ∀ {lo i : Nat}, srt xs lo = true → i ≤ lo → value xs i = 0 := by
  induction xs with
  | nil => intro _ _ _ _; rfl
  | cons e R ih =>
    obtain ⟨t,w⟩ := e
    intro lo i h hi
    have h : BW.both (Nat.ble lo t) (srt R t) = true := h
    rw [both_iff,ble_iff] at h
    rw [value_cons,ih h.2 (by omega),show i-t = 0 by omega]; rfl
theorem srt_tail {t w lo : Nat} {R : Strip} (h : srt ((t,w)::R) lo = true) : srt R t = true := by
  have h : BW.both (Nat.ble lo t) (srt R t) = true := h
  exact (both_iff.mp h).2
theorem hd_iff {xs : Strip} {i : Nat} {f : Nat → Nat → Strip → Bool} {z : Bool} (h : hd xs i f z = true) :
    (∃ t w R, xs = (t,w)::R ∧ t ≤ i ∧ f t w R = true) ∨ (z = true ∧ ∀ t w R, xs = (t,w)::R → i < t) := by
  cases xs with
  | nil => exact Or.inr ⟨h,fun _ _ _ h => by cases h⟩
  | cons e R =>
    obtain ⟨t,w⟩ := e
    have h : BW.pick (Nat.ble t i) (f t w R) z = true := h
    rw [pick_ble] at h
    split at h
    · rename_i ht; exact Or.inl ⟨t,w,R,rfl,ht,h⟩
    · rename_i ht; refine Or.inr ⟨h,fun t' w' R' e => ?_⟩
      cases e; omega
def dsc (L fuel : Nat) : Nat → Strip → Nat → Nat → Strip → Nat → Nat → Bool := Nat.rec (motive := fun _ => Nat → Strip → Nat → Nat → Strip → Nat → Nat → Bool) (fun _ _ _ _ _ _ _ => false)
  (fun _ ih i xs s v ys s' v' => BW.pick (Nat.beq i 321) true
    (hd xs i (fun t w R => force (raw% s+w) fun s => force (raw% v+w*(i-t)) fun v => ih i R s v ys s' v')
    (hd ys i (fun t w R => force (raw% s'+w) fun s' => force (raw% v'+w*(i-t)) fun v' => ih i xs s v R s' v')
    (BW.both (BW.pick (Nat.ble v v') true (BW.both (Nat.ble (raw% 2*i) L) (Nat.ble (raw% 8700*i*i) v')))
      (force (raw% v+s) fun v => force (raw% v'+s') fun v' => force (Nat.succ i) fun i => ih i xs s v ys s' v'))))) fuel
theorem dsc_ok (L : Nat) (xs₀ ys₀ : Strip) (fuel : Nat) : ∀ i xs s v ys s' v', At xs₀ i xs s v → At ys₀ i ys s' v' → (∃ lo, srt xs lo = true) → dsc L fuel i xs s v ys s' v' = true →
    ∀ k, i ≤ k → k < 321 → value xs₀ k ≤ value ys₀ k ∨ 2*k ≤ L ∧ 8700*k*k ≤ value ys₀ k := by
  induction fuel with
  | zero => intro i xs s v ys s' v' _ _ _ h; exact absurd (show false = true from h) (by decide)
  | succ fuel ih =>
    intro i xs s v ys s' v' hx hy hs h k hk hk'
    have h : BW.pick (Nat.beq i 321) true
      (hd xs i (fun t w R => force (s+w) fun s => force (v+w*(i-t)) fun v => dsc L fuel i R s v ys s' v')
      (hd ys i (fun t w R => force (s'+w) fun s' => force (v'+w*(i-t)) fun v' => dsc L fuel i xs s v R s' v')
      (BW.both (BW.pick (Nat.ble v v') true (BW.both (Nat.ble (2*i) L) (Nat.ble (8700*i*i) v')))
        (force (v+s) fun v => force (v'+s') fun v' => force (Nat.succ i) fun i => dsc L fuel i xs s v ys s' v')))) = true := h
    rw [beq_no (show i ≠ 321 by omega),pick_no] at h
    rcases hd_iff h with ⟨t,w,R,rfl,ht,h⟩ | ⟨h,hn⟩
    · rw [Debit.fe,Debit.fe] at h
      obtain ⟨lo,hs⟩ := hs
      exact ih _ _ _ _ _ _ _ (hx.drop ht) hy ⟨t,srt_tail hs⟩ h k hk hk'
    rcases hd_iff h with ⟨t,w,R,rfl,ht,h⟩ | ⟨h,-⟩
    · rw [Debit.fe,Debit.fe] at h
      exact ih _ _ _ _ _ _ _ hx (hy.drop ht) hs h k hk hk'
    rw [both_iff,Debit.fe,Debit.fe,Debit.fe] at h
    rcases Nat.eq_or_lt_of_le hk with e | e
    · subst e
      have hv : value xs₀ i = v := by
        obtain ⟨P,rfl,-,-,rfl⟩ := hx.ex
        obtain ⟨lo,hs⟩ := hs
        rw [value_app]
        cases xs with
        | nil => rfl
        | cons e R =>
          obtain ⟨t,w⟩ := e
          have := hn t w R rfl
          rw [value_cons,srt_zero (srt_tail hs) this.le,show i-t = 0 by omega]; rfl
      have h₁ := h.1
      rw [pick_ble] at h₁
      split at h₁
      · rename_i hh; left; rw [hv]; exact hh.trans hy.low
      · rw [both_iff,ble_iff,ble_iff] at h₁
        exact Or.inr ⟨h₁.1,h₁.2.trans hy.low⟩
    · exact ih _ _ _ _ _ _ _ hx.next hy.next hs h.2 k e hk'
def discF (L : Nat) (xs ys : Strip) : Bool := BW.both (srt xs 0) (dsc L 600 0 xs 0 0 ys 0 0)
theorem disc_ok {L : Nat} {xs ys : Strip} (h : discF L xs ys = true) (i : Fin 321) : value xs i.val ≤ value ys i.val ∨ 2*i.val ≤ L ∧ 8700*i.val*i.val ≤ value ys i.val := by
  have h := both_iff.mp h
  exact dsc_ok L xs ys 600 0 xs 0 0 ys 0 0 (At.start xs) (At.start ys) ⟨0,h.1⟩ h.2 i.val (Nat.zero_le _) i.isLt
/-- sweep for `Tail` -/
def tls (L B M fuel : Nat) : Nat → Strip → Nat → Nat → Bool := Nat.rec (motive := fun _ => Nat → Strip → Nat → Nat → Bool) (fun _ _ _ _ => false)
  (fun _ ih i xs s v => BW.pick (Nat.beq i 321) true
    (hd xs i (fun t w R => force (raw% s+w) fun s => force (raw% v+w*(i-t)) fun v => ih i R s v)
    (BW.both (force (raw% 2*i) fun d => force (raw% (L-d)+(d-L)) fun x => force (raw% M-d) fun y => Nat.ble (raw% B+25000*(x*x)) (raw% v+25000*(y*y)))
      (force (raw% v+s) fun v => force (Nat.succ i) fun i => ih i xs s v)))) fuel
theorem tls_ok (L B M : Nat) (xs₀ : Strip) (fuel : Nat) : ∀ i xs s v, At xs₀ i xs s v → tls L B M fuel i xs s v = true →
    ∀ k, i ≤ k → k < 321 → B+25000*(((L-2*k)+(2*k-L))*((L-2*k)+(2*k-L))) ≤ value xs₀ k+25000*((M-2*k)*(M-2*k)) := by
  induction fuel with
  | zero => intro i xs s v _ h; exact absurd (show false = true from h) (by decide)
  | succ fuel ih =>
    intro i xs s v hx h k hk hk'
    have h : BW.pick (Nat.beq i 321) true
      (hd xs i (fun t w R => force (s+w) fun s => force (v+w*(i-t)) fun v => tls L B M fuel i R s v)
      (BW.both (force (2*i) fun d => force ((L-d)+(d-L)) fun x => force (M-d) fun y => Nat.ble (B+25000*(x*x)) (v+25000*(y*y)))
        (force (v+s) fun v => force (Nat.succ i) fun i => tls L B M fuel i xs s v))) = true := h
    rw [beq_no (show i ≠ 321 by omega),pick_no] at h
    rcases hd_iff h with ⟨t,w,R,rfl,ht,h⟩ | ⟨h,-⟩
    · rw [Debit.fe,Debit.fe] at h
      exact ih _ _ _ _ (hx.drop ht) h k hk hk'
    rw [both_iff,Debit.fe,Debit.fe,Debit.fe,Debit.fe,Debit.fe,ble_iff] at h
    rcases Nat.eq_or_lt_of_le hk with e | e
    · subst e; exact h.1.trans (Nat.add_le_add_right hx.low _)
    · exact ih _ _ _ _ hx.next h.2 k e hk'
def tailG (L K : Nat) (xs : Strip) : Bool := force (raw% 10000000*K) fun B => force (raw% L+320) fun M => tls L B M 600 0 xs 0 0
theorem last_ok {b : Plan} {xs : Strip} (h : tailG b.L b.K xs = true) : Tail b xs := by
  refine tail_ok (b := b) ?_
  unfold tailF; rw [Debit.fe,Debit.fe]
  refine (all_iff _ _ _).mpr ?_
  intro i hi
  unfold tailG at h; rw [Debit.fe,Debit.fe] at h
  have h := tls_ok b.L (10000000*b.K) (b.L+320) xs 600 0 xs 0 0 (At.start xs) h i (Nat.zero_le _) hi
  rw [Nat.zero_add,Debit.fe,Debit.fe,Debit.fe,ble_iff,valF_eq]
  exact h
def bilF (L A B j : Nat) : Nat := BW.pick (Nat.ble (Nat.succ j) 194) (nearF L A j) (raw% 4000*j*(5*L+j)+qS j-B)
theorem bilF_eq (b : Plan) {j : Nat} (hj : j < 800) : bilF b.L (10*(35-b.K)) (10000000*b.K+1) j = bill b j := by
  unfold bilF; rw [pick_ble]
  split
  · rename_i hs
    have hs : j < 194 := hs
    unfold bill nearF near; rw [if_pos hs,cS_eq hs,sS_eq hs]; rfl
  · rename_i hs
    have hs : ¬ j < 194 := hs
    unfold bill beyond; rw [if_neg hs,← qS_eq (by omega) hj]; rfl
def tarF (L K : Nat) (xs : Strip) : Bool := force (raw% 10*(35-K)) fun A => force (raw% 10000000*K+1) fun B => sw (bilF L A B) 1000 0 xs 0 0
theorem tariff_ok {b : Plan} {xs : Strip} (h : tarF b.L b.K xs = true) : Tariff b xs := by
  intro ⟨j,hj⟩
  unfold tarF at h; rw [Debit.fe,Debit.fe] at h
  exact bilF_eq b hj ▸ sw_ok _ xs 1000 0 xs [] rfl (Nat.zero_le _) h j (Nat.zero_le _) hj
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
end

section
/-! Upper bounds of the table `tab` with directed rounding at the scale `10^32`, and the test of a region. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Ray
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid (rightRate)
open BW BW.Debit BW.Verify
noncomputable section
/-- `cc` with `H = cH r` shared -/
def cch (H r w : Nat) : Nat := raw% ((((cm w*cM w)/10^32+1-25*10^29*w)*H)*force (jp r w) hE)/(25*10^32*10^32)+1
/-- the entry `price i j` -/
def prc (H i j : Nat) : Nat := raw% ((((cH j-10^29*j)*cM j)/10^32+1)*H*force (jp i j) hE)/(25*10^32*10^32)+1
theorem prc_ge (i j : Nat) : vl (Gain.Fare.price i j) ≤ ((prc (cH i) i j:ℕ):ℚ)/D := by
  have e : prc (cH i) i j = (((cH j-10^29*j)*cM j)/10^32+1)*cH i*Wits.Gaussian.V14.Saving.Hard.Price.Acc.hiE (jump i j)/(25*10^32*10^32)+1 := by
    unfold prc; rw [fe,hE_eq]; rfl
  rw [e]
  have hD := D_pos
  have h₁ : vl (hiH j-g j) ≤ ((cH j-10^29*j:ℕ):ℚ)/D := vl_sub (uH j) (by rw [vl_g]; unfold D; push_cast; apply le_of_eq; ring)
  have h₂ : vl ((hiH j-g j)*hiM j) ≤ (((cH j-10^29*j)*cM j/10^32+1:ℕ):ℚ)/D := by
    refine up _ (by norm_num) ((mul_le_mul_of_nonneg_right (uml h₁ (uM j)) hD.le).trans (le_of_eq ?_))
    unfold D; push_cast; field_simp
  have h₃ := uml h₂ (uH i)
  refine up _ (by norm_num) ?_
  unfold Gain.Fare.price fall
  rw [vl_mul,vl_mul,vl_mul _ (hiH i),vl_frac' _ (by norm_num : 0 < 25),vl_frac' _ Qp,Qv]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ((Wits.Gaussian.V14.Saving.Hard.Price.Acc.hiE (jump i j):ℕ):ℚ)/D*((1:ℕ)/(25:ℕ))*D by positivity)
  rw [vl_mul] at h₄
  refine le_trans (le_of_eq ?_) (h₄.trans (le_of_eq ?_))
  · ring
  · unfold D; push_cast; field_simp; ring
/-- rounding `cost` -/
def cst (c : Nat) : Nat := raw% (c*10^11)/10^32+1
theorem cst_ge {v : F} {c : Nat} (h : vl v ≤ (c:ℚ)/D) : Gain.Fare.cost v ≤ cst c := by
  show v.top*10^11/v.bot+1 ≤ c*10^11/10^32+1
  refine Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
  have hb : 0 < v.bot := v.pos
  have hb' : (0:ℚ) < v.bot := Nat.cast_pos.mpr hb
  unfold vl D at h
  rw [div_le_div_iff₀ hb' (by norm_num)] at h
  have h₁ : v.top*10^32 ≤ c*v.bot := by exact_mod_cast h
  refine Nat.le_of_mul_le_mul_right (c := v.bot) ?_ hb
  have h₂ := Nat.div_mul_le_self (v.top*10^11) v.bot
  generalize v.top*10^11/v.bot = z at *
  calc z*10^32*v.bot = z*v.bot*10^32 := by ring
    _ ≤ v.top*10^11*10^32 := Nat.mul_le_mul_right _ h₂
    _ = v.top*10^32*10^11 := by ring
    _ ≤ c*v.bot*10^11 := Nat.mul_le_mul_right _ h₁
    _ = _ := by ring
def totU (H i : Nat) (xs : List (Nat × Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun (e : Nat × Nat) _ ih => Nat.add (Nat.mul (Nat.mul e.2 20) (cst (force (Nat.add i (Nat.mul 50 e.1)) (prc H i)))) ih) xs
def tabU (i : Nat) (xs : List (Nat × Nat)) : Nat := force (cH i) fun H => raw% totU H i xs+700000000*cst (force (raw% i+12000) (cch H i))
theorem tab_le (i : Nat) (xs : Gain.Fare.Strip) : Gain.Fare.tab i xs ≤ tabU i xs := by
  unfold tabU; rw [fe,fe]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (cst_ge (ucc _ _)))
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e ys ih =>
    obtain ⟨t,w⟩ := e
    show w*20*Gain.Fare.cost (Gain.Fare.price i (i+50*t))+Gain.Fare.total i ys ≤ w*20*cst (force (i+50*t) (prc (cH i) i))+totU (cH i) i ys
    rw [fe]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (cst_ge (prc_ge _ _))) ih
def rrt (r : Nat) : Nat := raw% (1000*force (raw% r+275) cL)/10^32
theorem rrt_le (r : Nat) : rrt r ≤ rightRate r := by
  have h := dL (r+275)
  show 1000*force (r+275) cL/10^32 ≤ 1000*(loH (r+275)).top/(loH (r+275)).bot
  rw [fe]
  generalize cL (r+275) = c at *
  generalize loH (r+275) = x at *
  have hb : 0 < x.bot := x.pos
  unfold vl D at h
  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hb)] at h
  have h₁ : c*x.bot ≤ x.top*10^32 := by exact_mod_cast h
  refine (Nat.le_div_iff_mul_le hb).mpr ?_
  refine Nat.le_of_mul_le_mul_right (c := 10^32) ?_ (by positivity)
  have h₂ := Nat.div_mul_le_self (1000*c) (10^32)
  calc 1000*c/10^32*x.bot*10^32 = 1000*c/10^32*10^32*x.bot := by ring
    _ ≤ 1000*c*x.bot := Nat.mul_le_mul_right _ h₂
    _ = 1000*(c*x.bot) := by ring
    _ ≤ 1000*(x.top*10^32) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring
def reg (m j l p K r R D : Nat) (xs : List (Nat × Nat)) : Bool := both (Nat.ble 35 m) (both (Nat.ble 1 r) (force (tabU r xs) fun C => force (rrt R) fun h => force Saving.Hard.Price.scale fun s =>
  Nat.ble (Nat.succ (raw% 10^18*K*l+10^20*p+s*(10^12*(200*j*(25*D+R+300)+2500*(j*j))+C))) (raw% 10^18*K*s+s*(10^12*(200*j*h)))))
theorem region {q : Gain.Quote} {K r R D : ℕ} {xs : Gain.Fare.Strip} (h : reg q.m q.j q.l q.p K r R D xs = true) :
    35 ≤ q.m ∧ 0 < r ∧ 10^18*K*q.l+10^20*q.p+Saving.Hard.Price.scale*(10^12*(200*q.j*(25*D+R+300)+2500*q.j^2)+Gain.Fare.tab r xs) <
      10^18*K*Saving.Hard.Price.scale+Saving.Hard.Price.scale*(10^12*(200*q.j*rightRate R)) := by
  unfold reg at h
  rw [both_iff,both_iff,fe,fe,fe,ble_iff,ble_iff,ble_iff] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨h₁,h₂,?_⟩
  have h₃ : 10^18*K*q.l+10^20*q.p+Saving.Hard.Price.scale*(10^12*(200*q.j*(25*D+R+300)+2500*(q.j*q.j))+tabU r xs) <
      10^18*K*Saving.Hard.Price.scale+Saving.Hard.Price.scale*(10^12*(200*q.j*rrt R)) := h₃
  rw [Nat.pow_two]
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h₃ ?_)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (tab_le _ _) _)) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rrt_le _)))) _
end
end BW.Ray
end
