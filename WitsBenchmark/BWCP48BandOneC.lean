/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWWide48








/- Source module: BWBand48 -/
@[expose] public section

/-! Fast form of `EndBand.rows`: the same integers with raw operations. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Band48
open Wits.Gaussian.V14 EndBand
open BW BW.Debit BW.Wide48
noncomputable section
def s1 : Nat := raw% 100*10^23
def h8 : Nat := 100000000
def tb : Nat := 20000000000
def tn : Nat := 10000000000
theorem h8_eq : (h8 = H ∧ tb = 200*H) ∧ tn = 10^10 := by decide +kernel
def m72 : Nat := raw% 2^72-1
theorem mask0 (d m j : Nat) (hm : m = 2^72-1) : Nat.land (Nat.shiftRight d (Nat.mul 72 j)) m = (d >>> (72*j)) % 2^72 := by
  subst hm; exact Nat.and_two_pow_sub_one_eq_mod (d >>> (72*j)) 72
theorem m72_eq : m72 = 2^72-1 := by decide +kernel
theorem mask (j : Nat) : Nat.land (Nat.shiftRight digits (Nat.mul 72 j)) m72 = load j := (mask0 digits m72 j m72_eq).trans (by unfold load; rfl)
/-- `e = ((x-89236-1202)*100+119000)*H`, `e'` the same with 126, `q = 1600+L*b`, `LH = 400*L*H`, `C = 25*L*L*H*H` -/
def est (p e c : Nat) : Nat := raw% p*e/(2000*(s1+p*c))
theorem est_eq (d p c : Nat) : est p (((d-1202)*c+119000)*H) c = estimate d p c := by
  unfold est estimate
  have e : s1 = 100*S := by decide +kernel
  rw [e]; simp only [Nat.mul_eq,Nat.add_eq,dv]; rw [Nat.mul_assoc p]
def lp (e e' L LH C m : Nat) (n : Nat) : Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ s => s)
  (fun i ih v s => inl% let j := 859-i; let p := 13290000*v; let a := mn (est p e 100) (est p e' 126); let b := 1159-j;
    force (pick (Nat.ble tb (b*a)) (s+((1600+L*b)*a*a+C-LH*a)*((digits >>> (72*j)) &&& m72)) s) (ih (v*m/ss))) n
def nx (L LH C a b s l : Nat) : Nat := pick (Nat.ble tb (raw% b*a)) (raw% s+((1600+L*b)*a*a+C-LH*a)*l) s
theorem lp_succ (e e' L LH C m n j v s : Nat) (hj : 859-n = j) : lp e e' L LH C m (n+1) v s =
    lp e e' L LH C m n (v*m/ss) (nx L LH C (mn (est (13290000*v) e 100) (est (13290000*v) e' 126)) (1159-j) s (load j)) := by
  have h : lp e e' L LH C m (n+1) v s = (inl% let j := 859-n; let p := 13290000*v; let a := mn (est p e 100) (est p e' 126); let b := 1159-j;
    force (pick (Nat.ble tb (b*a)) (s+((1600+L*b)*a*a+C-LH*a)*((digits >>> (72*j)) &&& m72)) s) (lp e e' L LH C m n (v*m/ss))) := Eq.refl _
  rw [h,fe]
  simp only [Nat.sub_eq]
  rw [hj,mask]
  unfold nx
  simp only [Nat.mul_eq,Nat.sub_eq,Nat.add_eq,dv,Nat.succ_eq_add_one]
theorem lp_eq (x L m n : Nat) : ∀ j v s, j+n = 860 → lp (((x-89236-1202)*100+119000)*H) (((x-89236-1202)*126+119000)*H) L (400*L*H) (25*L*L*H*H) m n v s = s+run x L m n j v := by
  induction n with
  | zero => intro j v s _; rfl
  | succ n ih =>
    intro j v s hj
    rw [lp_succ _ _ _ _ _ _ _ j _ _ (by omega),ih (j+1) _ _ (by omega),mn_eq,est_eq (x-89236) _ 100,est_eq (x-89236) _ 126,ss_eq]
    unfold nx
    rw [pick_ble]
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
    have hg : min (estimate (x-89236) (13290000*v) 100) (estimate (x-89236) (13290000*v) 126) = gap x v := by unfold gap; exact Eq.refl _
    rw [hg,run]
    rw [←Nat.add_assoc]
    refine congrArg (fun z => z+run x L m n (j+1) (v*m/S)) ?_
    unfold tariff
    rw [h8_eq.1.2]
    have hB : 1159-j = B j := by unfold B; exact Eq.refl _
    rw [hB]
    generalize gap x v = a
    generalize load j = l
    generalize B j = b
    generalize H = H'
    by_cases h : 200*H' ≤ b*a
    · rw [if_pos h,if_pos h,show 400*L*H'*a = 400*L*a*H' by ring]
    · rw [if_neg h,if_neg h,Nat.zero_mul,Nat.add_zero]
def w1 : Nat := raw% 8000000*2^30
def w2 : Nat := raw% 400000*2^30
theorem ww : w1 = 8000000*2^30 ∧ w2 = 400000*2^30 := by decide +kernel
def bl (x h L c : Nat) : Nat → Bool := fun T => force (raw% x-98800) fun y => force (raw% x+h-89198) fun z => force (raw% x-89236-1202) fun d =>
  force (raw% (d*100+119000)*h8) fun e => force (raw% (d*126+119000)*h8) fun e' => force (nE w2 z) fun m => force (pE w1 (raw% z*(23180-z))) fun v =>
  Nat.ble (raw% (c+50000*L*y+11093750*L*L)*T) (raw% (100*y*y)*T+tn*lp e e' L (400*L*h8) (25*L*L*h8*h8) m 860 v 0)
theorem bl_ok {x h L c : Nat} (hc : bl x h L c (S*1600*H^2) = true) : bill x h L c = true := by
  unfold bl at hc
  rw [fe,fe,fe,fe,fe,fe,fe,ble_iff,ww.1,ww.2,nE_eq,pE_eq,h8_eq.1.1,h8_eq.2] at hc
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at hc
  have e := lp_eq x L (ratio (x+h-89198)) 860 0 (EndBand.start (x+h-89198)) 0 rfl
  rw [Nat.zero_add] at e
  unfold ratio EndBand.start at e
  rw [e] at hc
  unfold bill EndBand.code ratio EndBand.start
  exact decide_eq_true hc
def rw' (x h L c T k n : Nat) : Bool := all (fun k => force (raw% x+k*h) fun x => bl x h L c T) k n
theorem rows_all (x h L c n : Nat) : ∀ k, (∀ i < n, bill (x+(k+i)*h) h L c = true) → rows x h L c k n = true := by
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k hk
    rw [rows,Bool.and_eq_true]
    refine ⟨hk 0 (Nat.succ_pos n),ih (k+1) fun i hi => ?_⟩
    have := hk (i+1) (Nat.succ_lt_succ hi)
    rwa [show k+(i+1) = k+1+i by omega] at this
def T0 : Nat := raw% 10^23*1600*100000000^2
theorem T0_eq : T0 = S*1600*H^2 := by decide +kernel
theorem rows_of {x h L c k n : Nat} (hc : rw' x h L c T0 k n = true) : rows x h L c k n = true := by
  refine rows_all x h L c n k fun i hi => ?_
  have := (all_iff _ _ _).mp hc i hi
  rw [fe,T0_eq] at this
  exact bl_ok this
end
end BW.Band48
end

/- Source module: BWCP48BandOneA_M -/
@[expose] public section

/-! ### BWCP48BandOneA -/
section
-- V14NewBandPart1000 38dff2073bd9ce6fa05bc18ebbe4dd4941385eb3ac62c3e62b3f972963227969
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_0 : rows 107100 5 1 9409638302 0 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1004 48b8d43953d6b06a18a3d1258d6d8cd88c2429743ee9b75f9047f7c6d1406863
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_4 : rows 107100 5 1 9409638302 4 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1008 56a28c3e62cfef55024b1637b175365f58f66aa23b7304b6fa392e8ef6647a57
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_8 : rows 107100 5 1 9409638302 8 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1012 c7f4c6da8849cf79a23d4ea1ce273ca1a9242d1ff75740fd760340ea9f44407d
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_12 : rows 107100 5 1 9409638302 12 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1016 731c74a826a54ef1859846c2368dc2d41aeef8d82688a47d04ae27fcf6f68dfe
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_16 : rows 107100 5 1 9409638302 16 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1020 30975e77b031263327bba54585e34a547244cd74eb20eee8903353d5ccaf0c18
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_20 : rows 107100 5 1 9409638302 20 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1024 529e300b5ae234dc8df47da64feb92d75d5c79fc68ce617b3a3ac7532db2c2ad
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_24 : rows 107100 5 1 9409638302 24 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1028 2f58102d8df10d1ceaa214a2816b577f2ed8cacff80299673569d5878108ceac
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_28 : rows 107100 5 1 9409638302 28 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1032 f7980f5a95c8eb063b7fcdadcaa3de064a8343e0b8c2ebde8763f8422dc692ab
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_32 : rows 107100 5 1 9409638302 32 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1036 fa056cab5c6322b7769555c19712babe8ad9e8671ba1e90ee780988efb7c6c74
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_36 : rows 107100 5 1 9409638302 36 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1040 7829d6598ba2ba7806c97c86d916fc0e88160bd74b09b246a73ea5f1606c1192
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_40 : rows 107100 5 1 9409638302 40 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1044 c41d225609bdd8e5f0c5d519e1cb420f593a47f1ab22437ca9f3c1dfa0fc80d5
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_44 : rows 107100 5 1 9409638302 44 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1048 9c08c8d1e2ac9c7da913f932883aebe4270fd7d254a2366c760d3e1f72d3ffeb
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_48 : rows 107100 5 1 9409638302 48 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1052 b9ee4b08aac312baa9469c4406ad6765dac94adc52a38ded4414f77b5af967eb
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_52 : rows 107100 5 1 9409638302 52 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1056 ea36d761289c45075098a41071889fba8e79203a5165a2ef760bbcbefa4224ca
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_56 : rows 107100 5 1 9409638302 56 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1060 c71230137269fa1be152ee30e05fe895ad92edc7207686bce66cc809877a4b87
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_60 : rows 107100 5 1 9409638302 60 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1064 37cdcb3d838b0b13207c6aa3d0e2d4e131b2bf27c70a7b8977f97502f1116b70
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_64 : rows 107100 5 1 9409638302 64 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1068 82f1acb89f898d0d93749bacc7587089051cafd68d03d5f80e719c8d75de1f2e
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_68 : rows 107100 5 1 9409638302 68 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1072 065a89a3e095409bb3ff5740f3b97b241fc5c5ec530c7b3a440cbc4387bb3ec4
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_72 : rows 107100 5 1 9409638302 72 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1076 18fdc248dd0e4abe7124d7d8b29e161ddac6d798a7e308d6e3ec765aa1fc8956
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_76 : rows 107100 5 1 9409638302 76 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end
end

/-! ### BWCP48BandOneB -/
section
-- V14NewBandPart1080 2f1bee0a1e5df84f7c440c9bdbc476bff9d3b25936afb70c570f8304bebf67d7
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_80 : rows 107100 5 1 9409638302 80 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1084 4e3ddeb159e6dde140beec66c22a6fd75043417bba6064133cacdf4a62e61588
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_84 : rows 107100 5 1 9409638302 84 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1088 22b14f9eb2655dc0a516f64cdbf20cb8e8f76c8c491c5d1b182ae9eee3457d1f
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_88 : rows 107100 5 1 9409638302 88 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1092 a851aa00dfbdebecc14d77c6f6ee6fc3207533ae71fd6abc31ac9af8b700e9af
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_92 : rows 107100 5 1 9409638302 92 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1096 668abf87e861c1ea8dcd00ef5ee7779844e9b3ff46093c2f051c1181ffc6d8a2
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_96 : rows 107100 5 1 9409638302 96 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1100 81b869915bc7daec02641b8647e345cf2cee361b34a676d4df5e47ee33772ab2
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_100 : rows 107100 5 1 9409638302 100 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1104 5c28d95706835bd6c8af11edc1383c5ff595f343877a9f28a5ff76ed315ab164
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_104 : rows 107100 5 1 9409638302 104 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1108 7d4dd21fd3b52edec8fb6e7e1c1c08b8a9783bfd2805ce1b64fa8c24084dfcf0
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_108 : rows 107100 5 1 9409638302 108 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1112 dd3e11aff6900d44b9fcddc498fa7967a4cdafce6e931d1109b2d9ef09b7482b
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_112 : rows 107100 5 1 9409638302 112 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1116 6185b6a13530e7cb16850588824d0f4f042426ba81464605d6ee8f24a0955ab5
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_116 : rows 107100 5 1 9409638302 116 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1120 b44fd9c9380ae7f6eb02082e2f1d9d596b848ebd95956592b1196723f5441a1f
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_120 : rows 107100 5 1 9409638302 120 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1124 e8af26ebfe11978889bc89fa5d13b5dfa85c62b06b7be19ad897dd3ba384a0d7
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_124 : rows 107100 5 1 9409638302 124 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1128 56d5d251d2db7c7228ec37df71de90018013d915aff33c3fbbb571cd635f524e
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_128 : rows 107100 5 1 9409638302 128 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1132 08b11fe657d57a70ef45e293f1a94d20bdbe57c1f445c6c8ac6353a4852d37fe
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_132 : rows 107100 5 1 9409638302 132 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1136 47f09b088aebe7fdd13a9cf720a6ddcffb3d4056fddefd0d7d7b8aae14eaf98c
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_136 : rows 107100 5 1 9409638302 136 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1140 aef18d57e545c0431f2f07c7ec4778fc9bbf1f2463cdde448c0733e38c952fac
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_140 : rows 107100 5 1 9409638302 140 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1144 53742b06ab09a0534f1bd3c064938a517d350a59748bfc28b741849eaadf32e9
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_144 : rows 107100 5 1 9409638302 144 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1148 5d92ef37573e8ee35843433fc8ab6879945a7cec2ccc91098779f0ca9a9099db
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_148 : rows 107100 5 1 9409638302 148 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1152 c9dd8a060d9ef89c1cb9562b8b7bd2e715237a6263b101b1243b1ef375f7d4f2
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_152 : rows 107100 5 1 9409638302 152 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1156 9dcd4566efd08e8afe2871c1745b6786b62145a4b8b35b719655b4b4fd22ba29
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_156 : rows 107100 5 1 9409638302 156 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end
end
end

/- Source module: BWCP48BandZero -/
@[expose] public section

-- V14NewBandPart0036 79c757e2e22cf3c47f42534590bdf01e6fc72d4c3d5e2f4f5e3fe91041d39e75
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_36 : rows 106280 10 0 9408000000 36 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0040 cb1983329db0b95c169034d8c4a9b82847cfed12302254c2b10f46e6e85b4940
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_40 : rows 106280 10 0 9408000000 40 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0044 0b1bed2f0d299765959a5692c228a162a8e084496f528bcf9465caa5b8a7463b
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_44 : rows 106280 10 0 9408000000 44 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0048 845267501cc4b17273698dafb01516028231298f9fb2f39767db9138b9225103
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_48 : rows 106280 10 0 9408000000 48 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0052 9d83478aad9c0202e95e87fe63c947c2914f87cd98f0d5d1fa5957efb1ca8bd0
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_52 : rows 106280 10 0 9408000000 52 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0056 40883bed9ce0e322022d45e8a18d3272ec9b8af1695ab1795033c4beec39515b
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_56 : rows 106280 10 0 9408000000 56 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0060 3fc47a24a8813a9b4a6138d653252f7edfeb7140eee99f473d7d4886b741c350
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_60 : rows 106280 10 0 9408000000 60 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0064 6573ba3138830e4b8db5f7e82a0e8caf4bec1639c1e534ee0f1f832fcf95b0f4
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_64 : rows 106280 10 0 9408000000 64 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0068 4a9e868719c3be635901c62ecdbdbfa78cf698ea00f94016c793846e0d2ce59f
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_68 : rows 106280 10 0 9408000000 68 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0072 f80f677daa4d808ef3e956d2e3ad6fc82e3ccf93fcf972c3869b3713e56d146e
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_72 : rows 106280 10 0 9408000000 72 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0076 26692fb110e3d04bf94ffebceecf87dbc6fe9c42557082a1d83dc113a1a34d22
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_76 : rows 106280 10 0 9408000000 76 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart0080 6fd87b1d5ab4d6dfd1b877226fc6a7f6ceeaa07dadc6f91616d7a93e6342f848
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_80 : rows 106280 10 0 9408000000 80 2 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandGroup0 49bbbfc8b767c11286b9572bbcc3c5e19179f047e2de1cf848fd4be7a86aeba0
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem combine {x h L c n m r : Nat} (e : n+m = r) (u : rows x h L c 0 n = true)
    (v : rows x h L c n m = true) : rows x h L c 0 r = true := by
  subst r
  suffices ∀ k, rows x h L c k n = true → rows x h L c (k+n) m = true →
      rows x h L c k (n+m) = true from this 0 u (by simpa using v)
  clear u v
  induction n with
  | zero => simp
  | succ n ih =>
    intro k h₁ h₂
    rw [Nat.succ_add,rows,Bool.and_eq_true]
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h₁
    exact ⟨a,ih _ b (by rw [show k+1+n = k+n.succ by omega];exact h₂)⟩
theorem step0_4 : rows 106280 10 0 9408000000 0 4 = true :=
  proof0_0
theorem step0_8 : rows 106280 10 0 9408000000 0 8 = true :=
  @combine 106280 10 0 9408000000 4 4 8 rfl step0_4 proof0_4
theorem step0_12 : rows 106280 10 0 9408000000 0 12 = true :=
  @combine 106280 10 0 9408000000 8 4 12 rfl step0_8 proof0_8
theorem step0_16 : rows 106280 10 0 9408000000 0 16 = true :=
  @combine 106280 10 0 9408000000 12 4 16 rfl step0_12 proof0_12
theorem step0_20 : rows 106280 10 0 9408000000 0 20 = true :=
  @combine 106280 10 0 9408000000 16 4 20 rfl step0_16 proof0_16
theorem step0_24 : rows 106280 10 0 9408000000 0 24 = true :=
  @combine 106280 10 0 9408000000 20 4 24 rfl step0_20 proof0_20
theorem step0_28 : rows 106280 10 0 9408000000 0 28 = true :=
  @combine 106280 10 0 9408000000 24 4 28 rfl step0_24 proof0_24
theorem step0_32 : rows 106280 10 0 9408000000 0 32 = true :=
  @combine 106280 10 0 9408000000 28 4 32 rfl step0_28 proof0_28
theorem step0_36 : rows 106280 10 0 9408000000 0 36 = true :=
  @combine 106280 10 0 9408000000 32 4 36 rfl step0_32 proof0_32
theorem step0_40 : rows 106280 10 0 9408000000 0 40 = true :=
  @combine 106280 10 0 9408000000 36 4 40 rfl step0_36 proof0_36
theorem step0_44 : rows 106280 10 0 9408000000 0 44 = true :=
  @combine 106280 10 0 9408000000 40 4 44 rfl step0_40 proof0_40
theorem step0_48 : rows 106280 10 0 9408000000 0 48 = true :=
  @combine 106280 10 0 9408000000 44 4 48 rfl step0_44 proof0_44
theorem step0_52 : rows 106280 10 0 9408000000 0 52 = true :=
  @combine 106280 10 0 9408000000 48 4 52 rfl step0_48 proof0_48
theorem step0_56 : rows 106280 10 0 9408000000 0 56 = true :=
  @combine 106280 10 0 9408000000 52 4 56 rfl step0_52 proof0_52
theorem step0_60 : rows 106280 10 0 9408000000 0 60 = true :=
  @combine 106280 10 0 9408000000 56 4 60 rfl step0_56 proof0_56
theorem step0_64 : rows 106280 10 0 9408000000 0 64 = true :=
  @combine 106280 10 0 9408000000 60 4 64 rfl step0_60 proof0_60
theorem step0_68 : rows 106280 10 0 9408000000 0 68 = true :=
  @combine 106280 10 0 9408000000 64 4 68 rfl step0_64 proof0_64
theorem step0_72 : rows 106280 10 0 9408000000 0 72 = true :=
  @combine 106280 10 0 9408000000 68 4 72 rfl step0_68 proof0_68
theorem step0_76 : rows 106280 10 0 9408000000 0 76 = true :=
  @combine 106280 10 0 9408000000 72 4 76 rfl step0_72 proof0_72
theorem step0_80 : rows 106280 10 0 9408000000 0 80 = true :=
  @combine 106280 10 0 9408000000 76 4 80 rfl step0_76 proof0_76
theorem step0_82 : rows 106280 10 0 9408000000 0 82 = true :=
  @combine 106280 10 0 9408000000 80 2 82 rfl step0_80 proof0_80
end Wits.Gaussian.V14.EndBand

end
end

/- Source module: BWCP48BandOneC -/
@[expose] public section

-- V14NewBandPart1160 fb3b73c62e83184152e6b10f138df6656ef55f11d1d76ac0ecf4d7a7cd9d389c
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_160 : rows 107100 5 1 9409638302 160 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1164 3e1073aefb666b65044de35eb0e6ed017f8a9a822d1dd0f7565d6405be2b0445
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_164 : rows 107100 5 1 9409638302 164 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1168 b965f9abbbbaaedd317a0727a26f14d86614a39b085ca5352467e8794aa9d3d6
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_168 : rows 107100 5 1 9409638302 168 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1172 9557e54b65dccfb72b1ff0fa1f71f246922e43716c81ca3b37d6b0e3bcebac07
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_172 : rows 107100 5 1 9409638302 172 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1176 6a143f6b7f8ee14a1c50038fcec23db53f2a250324e025fa42162dc652390168
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_176 : rows 107100 5 1 9409638302 176 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1180 e342dfea9186a5aeb3b2b3cbe22891ad2dd60afcf219d05d6885d7024bd58b9e
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_180 : rows 107100 5 1 9409638302 180 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1184 afb2d62d7341ac412eeb21259444aac80ed5286c99a87e15aff00d048d40f7be
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_184 : rows 107100 5 1 9409638302 184 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1188 8ad9c5fb91dd3492af74b27fbcd25806631f13bbb4c15aa4d99dcd7457264cb1
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_188 : rows 107100 5 1 9409638302 188 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1192 5bdbd631098d6523cb18b7b94c0f2234bc3d6afbf777275396962f1abe880c8f
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_192 : rows 107100 5 1 9409638302 192 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1196 61b1aefee859ae3262ba78ec2c396c0b9f1e5bcb190514d304f6c3032ea86f66
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_196 : rows 107100 5 1 9409638302 196 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1200 7001224b373bb04ac758fd23a35a15c955cd1bd29615042f8bb17a706baff347
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_200 : rows 107100 5 1 9409638302 200 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1204 f6d55c136f75651c54ba6cfda6c23e63f4561fea616a427d7b86f4a967d18547
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_204 : rows 107100 5 1 9409638302 204 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1208 20ba24de52f40c06a8966b04b45009d9e5af371f93b82cc4b6fe231fac0ce41c
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_208 : rows 107100 5 1 9409638302 208 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1212 388b63445496461c38ce82846b7592b834ac4b5736105b5008699575859f25d6
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_212 : rows 107100 5 1 9409638302 212 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1216 baf5d3ef7ca0fefe889da4ed554b6bb2a8d8bc18098b9ae5c88c4a856cf353c5
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_216 : rows 107100 5 1 9409638302 216 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1220 206af6921128996a3e4c0efd90b528581ece6532264b86792d3d0898964bcc0a
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_220 : rows 107100 5 1 9409638302 220 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1224 7b4effb861e6abdc69d509214ca4509693cdf8e9bdc25f5c2dbd49b6d26e5967
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_224 : rows 107100 5 1 9409638302 224 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1228 fcd74ba45f28a97e242de97725bee8c2b77ceb4e7e0786f6ce45db603fa3b368
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_228 : rows 107100 5 1 9409638302 228 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1232 5ef98b796c3535e11086b4579940128f854fabd02fefc625633fc22860ffc1e3
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_232 : rows 107100 5 1 9409638302 232 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandPart1236 f78e3bf8bb439e2101a9fadcbaed8ea23a1d628d1528d057e829dcb7b4a44ce5
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof1_236 : rows 107100 5 1 9409638302 236 4 = true := BW.Band48.rows_of (by decide +kernel)
end Wits.Gaussian.V14.EndBand

end

-- V14NewBandGroup1 8be98263585f7cec294ac423a582f4aa8192302ca3538cd7ab21ce4624c38240
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem step1_4 : rows 107100 5 1 9409638302 0 4 = true :=
  proof1_0
theorem step1_8 : rows 107100 5 1 9409638302 0 8 = true :=
  @combine 107100 5 1 9409638302 4 4 8 rfl step1_4 proof1_4
theorem step1_12 : rows 107100 5 1 9409638302 0 12 = true :=
  @combine 107100 5 1 9409638302 8 4 12 rfl step1_8 proof1_8
theorem step1_16 : rows 107100 5 1 9409638302 0 16 = true :=
  @combine 107100 5 1 9409638302 12 4 16 rfl step1_12 proof1_12
theorem step1_20 : rows 107100 5 1 9409638302 0 20 = true :=
  @combine 107100 5 1 9409638302 16 4 20 rfl step1_16 proof1_16
theorem step1_24 : rows 107100 5 1 9409638302 0 24 = true :=
  @combine 107100 5 1 9409638302 20 4 24 rfl step1_20 proof1_20
theorem step1_28 : rows 107100 5 1 9409638302 0 28 = true :=
  @combine 107100 5 1 9409638302 24 4 28 rfl step1_24 proof1_24
theorem step1_32 : rows 107100 5 1 9409638302 0 32 = true :=
  @combine 107100 5 1 9409638302 28 4 32 rfl step1_28 proof1_28
theorem step1_36 : rows 107100 5 1 9409638302 0 36 = true :=
  @combine 107100 5 1 9409638302 32 4 36 rfl step1_32 proof1_32
theorem step1_40 : rows 107100 5 1 9409638302 0 40 = true :=
  @combine 107100 5 1 9409638302 36 4 40 rfl step1_36 proof1_36
theorem step1_44 : rows 107100 5 1 9409638302 0 44 = true :=
  @combine 107100 5 1 9409638302 40 4 44 rfl step1_40 proof1_40
theorem step1_48 : rows 107100 5 1 9409638302 0 48 = true :=
  @combine 107100 5 1 9409638302 44 4 48 rfl step1_44 proof1_44
theorem step1_52 : rows 107100 5 1 9409638302 0 52 = true :=
  @combine 107100 5 1 9409638302 48 4 52 rfl step1_48 proof1_48
theorem step1_56 : rows 107100 5 1 9409638302 0 56 = true :=
  @combine 107100 5 1 9409638302 52 4 56 rfl step1_52 proof1_52
theorem step1_60 : rows 107100 5 1 9409638302 0 60 = true :=
  @combine 107100 5 1 9409638302 56 4 60 rfl step1_56 proof1_56
theorem step1_64 : rows 107100 5 1 9409638302 0 64 = true :=
  @combine 107100 5 1 9409638302 60 4 64 rfl step1_60 proof1_60
theorem step1_68 : rows 107100 5 1 9409638302 0 68 = true :=
  @combine 107100 5 1 9409638302 64 4 68 rfl step1_64 proof1_64
theorem step1_72 : rows 107100 5 1 9409638302 0 72 = true :=
  @combine 107100 5 1 9409638302 68 4 72 rfl step1_68 proof1_68
theorem step1_76 : rows 107100 5 1 9409638302 0 76 = true :=
  @combine 107100 5 1 9409638302 72 4 76 rfl step1_72 proof1_72
theorem step1_80 : rows 107100 5 1 9409638302 0 80 = true :=
  @combine 107100 5 1 9409638302 76 4 80 rfl step1_76 proof1_76
theorem step1_84 : rows 107100 5 1 9409638302 0 84 = true :=
  @combine 107100 5 1 9409638302 80 4 84 rfl step1_80 proof1_80
theorem step1_88 : rows 107100 5 1 9409638302 0 88 = true :=
  @combine 107100 5 1 9409638302 84 4 88 rfl step1_84 proof1_84
theorem step1_92 : rows 107100 5 1 9409638302 0 92 = true :=
  @combine 107100 5 1 9409638302 88 4 92 rfl step1_88 proof1_88
theorem step1_96 : rows 107100 5 1 9409638302 0 96 = true :=
  @combine 107100 5 1 9409638302 92 4 96 rfl step1_92 proof1_92
theorem step1_100 : rows 107100 5 1 9409638302 0 100 = true :=
  @combine 107100 5 1 9409638302 96 4 100 rfl step1_96 proof1_96
theorem step1_104 : rows 107100 5 1 9409638302 0 104 = true :=
  @combine 107100 5 1 9409638302 100 4 104 rfl step1_100 proof1_100
theorem step1_108 : rows 107100 5 1 9409638302 0 108 = true :=
  @combine 107100 5 1 9409638302 104 4 108 rfl step1_104 proof1_104
theorem step1_112 : rows 107100 5 1 9409638302 0 112 = true :=
  @combine 107100 5 1 9409638302 108 4 112 rfl step1_108 proof1_108
theorem step1_116 : rows 107100 5 1 9409638302 0 116 = true :=
  @combine 107100 5 1 9409638302 112 4 116 rfl step1_112 proof1_112
theorem step1_120 : rows 107100 5 1 9409638302 0 120 = true :=
  @combine 107100 5 1 9409638302 116 4 120 rfl step1_116 proof1_116
theorem step1_124 : rows 107100 5 1 9409638302 0 124 = true :=
  @combine 107100 5 1 9409638302 120 4 124 rfl step1_120 proof1_120
theorem step1_128 : rows 107100 5 1 9409638302 0 128 = true :=
  @combine 107100 5 1 9409638302 124 4 128 rfl step1_124 proof1_124
theorem step1_132 : rows 107100 5 1 9409638302 0 132 = true :=
  @combine 107100 5 1 9409638302 128 4 132 rfl step1_128 proof1_128
theorem step1_136 : rows 107100 5 1 9409638302 0 136 = true :=
  @combine 107100 5 1 9409638302 132 4 136 rfl step1_132 proof1_132
theorem step1_140 : rows 107100 5 1 9409638302 0 140 = true :=
  @combine 107100 5 1 9409638302 136 4 140 rfl step1_136 proof1_136
theorem step1_144 : rows 107100 5 1 9409638302 0 144 = true :=
  @combine 107100 5 1 9409638302 140 4 144 rfl step1_140 proof1_140
theorem step1_148 : rows 107100 5 1 9409638302 0 148 = true :=
  @combine 107100 5 1 9409638302 144 4 148 rfl step1_144 proof1_144
theorem step1_152 : rows 107100 5 1 9409638302 0 152 = true :=
  @combine 107100 5 1 9409638302 148 4 152 rfl step1_148 proof1_148
theorem step1_156 : rows 107100 5 1 9409638302 0 156 = true :=
  @combine 107100 5 1 9409638302 152 4 156 rfl step1_152 proof1_152
theorem step1_160 : rows 107100 5 1 9409638302 0 160 = true :=
  @combine 107100 5 1 9409638302 156 4 160 rfl step1_156 proof1_156
theorem step1_164 : rows 107100 5 1 9409638302 0 164 = true :=
  @combine 107100 5 1 9409638302 160 4 164 rfl step1_160 proof1_160
theorem step1_168 : rows 107100 5 1 9409638302 0 168 = true :=
  @combine 107100 5 1 9409638302 164 4 168 rfl step1_164 proof1_164
theorem step1_172 : rows 107100 5 1 9409638302 0 172 = true :=
  @combine 107100 5 1 9409638302 168 4 172 rfl step1_168 proof1_168
theorem step1_176 : rows 107100 5 1 9409638302 0 176 = true :=
  @combine 107100 5 1 9409638302 172 4 176 rfl step1_172 proof1_172
theorem step1_180 : rows 107100 5 1 9409638302 0 180 = true :=
  @combine 107100 5 1 9409638302 176 4 180 rfl step1_176 proof1_176
theorem step1_184 : rows 107100 5 1 9409638302 0 184 = true :=
  @combine 107100 5 1 9409638302 180 4 184 rfl step1_180 proof1_180
theorem step1_188 : rows 107100 5 1 9409638302 0 188 = true :=
  @combine 107100 5 1 9409638302 184 4 188 rfl step1_184 proof1_184
theorem step1_192 : rows 107100 5 1 9409638302 0 192 = true :=
  @combine 107100 5 1 9409638302 188 4 192 rfl step1_188 proof1_188
theorem step1_196 : rows 107100 5 1 9409638302 0 196 = true :=
  @combine 107100 5 1 9409638302 192 4 196 rfl step1_192 proof1_192
theorem step1_200 : rows 107100 5 1 9409638302 0 200 = true :=
  @combine 107100 5 1 9409638302 196 4 200 rfl step1_196 proof1_196
theorem step1_204 : rows 107100 5 1 9409638302 0 204 = true :=
  @combine 107100 5 1 9409638302 200 4 204 rfl step1_200 proof1_200
theorem step1_208 : rows 107100 5 1 9409638302 0 208 = true :=
  @combine 107100 5 1 9409638302 204 4 208 rfl step1_204 proof1_204
theorem step1_212 : rows 107100 5 1 9409638302 0 212 = true :=
  @combine 107100 5 1 9409638302 208 4 212 rfl step1_208 proof1_208
theorem step1_216 : rows 107100 5 1 9409638302 0 216 = true :=
  @combine 107100 5 1 9409638302 212 4 216 rfl step1_212 proof1_212
theorem step1_220 : rows 107100 5 1 9409638302 0 220 = true :=
  @combine 107100 5 1 9409638302 216 4 220 rfl step1_216 proof1_216
theorem step1_224 : rows 107100 5 1 9409638302 0 224 = true :=
  @combine 107100 5 1 9409638302 220 4 224 rfl step1_220 proof1_220
theorem step1_228 : rows 107100 5 1 9409638302 0 228 = true :=
  @combine 107100 5 1 9409638302 224 4 228 rfl step1_224 proof1_224
theorem step1_232 : rows 107100 5 1 9409638302 0 232 = true :=
  @combine 107100 5 1 9409638302 228 4 232 rfl step1_228 proof1_228
theorem step1_236 : rows 107100 5 1 9409638302 0 236 = true :=
  @combine 107100 5 1 9409638302 232 4 236 rfl step1_232 proof1_232
theorem step1_240 : rows 107100 5 1 9409638302 0 240 = true :=
  @combine 107100 5 1 9409638302 236 4 240 rfl step1_236 proof1_236
end Wits.Gaussian.V14.EndBand

end
end
