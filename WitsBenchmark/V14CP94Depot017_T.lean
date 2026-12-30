/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP94Depot012_T






/- Source module: V14CP94Depot014_T -/
@[expose] public section

/- V14NewAtlasMint5126Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5126
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_187_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5126
end

/- V14NewAtlasMint5623Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5623
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_193_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5623
end

/- V14NewAtlasMint5626Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5626
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_199_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5626
end

/- V14NewAtlasMintA -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_200_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint5123 : Quote := ⟨51,23,14,2375018299490104832,123574894933511729,620,378,56,170285527927451418624⟩
theorem mint5123_ok : Good mint5123 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_200_use_entries (q:=mint5123) (h:=580) (by decide +kernel) Acc.Mint5123.trialOK_here Acc.Mint5123.pricing⟩


def mint5126 : Quote := ⟨51,26,16,2144433998568735488,157020086026341645,630,377,58,166081163262603788288⟩
theorem mint5126_ok : Good mint5126 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_200_use_entries (q:=mint5126) (h:=590) (by decide +kernel) Acc.Mint5126.trialOK_here Acc.Mint5126.pricing⟩


def mint5623 : Quote := ⟨56,23,13,2375018299490104832,101635579550206421,596,382,52,188194613234529796096⟩
theorem mint5623_ok : Good mint5623 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_200_use_entries (q:=mint5623) (h:=560) (by decide +kernel) Acc.Mint5623.trialOK_here Acc.Mint5623.pricing⟩


def mint5626 : Quote := ⟨56,26,15,2144433998568735488,126348306019882293,606,380,54,179016253641247195136⟩
theorem mint5626_ok : Good mint5626 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_200_use_entries (q:=mint5626) (h:=570) (by decide +kernel) Acc.Mint5626.trialOK_here Acc.Mint5626.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorAsh -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_201_partAsh0 : Clear 27000 33875 93 117 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_201_partAsh1 : Clear 33875 46125 93 117 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_201_partAsh2 : Clear 46125 46500 93 117 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_201_partAsh3 : Clear 27000 41750 93 117 24 26 1020 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_201_partAsh4 : Clear 41750 46500 93 117 24 26 1020 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionAsh : Clear 27000 46500 93 117 22 26 1020 :=
  (risk_split 23 (radius_split 33875 p94_201_partAsh0 (radius_split 46125 p94_201_partAsh1 p94_201_partAsh2)) (radius_split 41750 p94_201_partAsh3 p94_201_partAsh4))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint5326Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5326
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_207_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5326
end

/- V14NewAtlasMint6023Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6023
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_213_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6023
end

/- V14NewAtlasMint6026Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6026
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_219_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6026
end

/- V14NewAtlasMint6923Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6923
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_225_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6923
end
end

/- Source module: V14CP94Depot013_T -/
@[expose] public section

/- V14NewAtlasMint8623Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint8623
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_147_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint8623
end

/- V14NewAtlasMintC -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_148_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint5423 : Quote := ⟨54,23,12,2605602600411473920,92026514594780924,608,377,54,166081163262603788288⟩
theorem mint5423_ok : Good mint5423 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_148_use_entries (q:=mint5423) (h:=570) (by decide +kernel) Acc.Mint5423.trialOK_here Acc.Mint5423.pricing⟩


def mint7823 : Quote := ⟨78,23,8,2836186901332843520,44812514721933019,517,411,38,388571270791590117376⟩
theorem mint7823_ok : Good mint7823 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_148_use_entries (q:=mint7823) (h:=490) (by decide +kernel) Acc.Mint7823.trialOK_here Acc.Mint7823.pricing⟩


def mint8026 : Quote := ⟨80,26,11,2375018299490104832,49602786216580681,526,396,40,267060868461203783680⟩
theorem mint8026_ok : Good mint8026 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_148_use_entries (q:=mint8026) (h:=500) (by decide +kernel) Acc.Mint8026.trialOK_here Acc.Mint8026.pricing⟩


def mint8623 : Quote := ⟨86,23,6,3182063352714897408,25125352752775283,504,398,36,280753371986377179136⟩
theorem mint8623_ok : Good mint8623 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_148_use_entries (q:=mint8623) (h:=480) (by decide +kernel) Acc.Mint8623.trialOK_here Acc.Mint8623.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint9026Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9026
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_154_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9026
end

/- V14NewAtlasMint9423Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9423
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_160_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9423
end

/- V14NewAtlasMint9722Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9722
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_166_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9722
end

/- V14NewAtlasMint9926Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9926
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_172_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9926
end

/- V14NewAtlasMintD -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_173_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint9026 : Quote := ⟨90,26,9,2605602600411473920,37563415516381976,503,401,36,302619609971453984768⟩
theorem mint9026_ok : Good mint9026 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_173_use_entries (q:=mint9026) (h:=480) (by decide +kernel) Acc.Mint9026.trialOK_here Acc.Mint9026.pricing⟩


def mint9423 : Quote := ⟨94,23,7,2951479051793528320,21690086586804631,492,389,34,224186121002398384128⟩
theorem mint9423_ok : Good mint9423 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_173_use_entries (q:=mint9423) (h:=470) (by decide +kernel) Acc.Mint9423.trialOK_here Acc.Mint9423.pricing⟩


def mint9722 : Quote := ⟨97,22,5,3297355503175582208,27930572168559830,471,429,30,609401058913642872832⟩
theorem mint9722_ok : Good mint9722 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_173_use_entries (q:=mint9722) (h:=450) (by decide +kernel) Acc.Mint9722.trialOK_here Acc.Mint9722.pricing⟩


def mint9926 : Quote := ⟨99,26,7,2951479051793528320,20827480259448711,491,389,34,224186121002398384128⟩
theorem mint9926_ok : Good mint9926 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_173_use_entries (q:=mint9926) (h:=470) (by decide +kernel) Acc.Mint9926.trialOK_here Acc.Mint9926.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorElm -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_174_partElm0 : Clear 27000 29375 192 208 22 23 1020 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm1 : Clear 29375 34000 192 208 22 23 1020 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm2 : Clear 34000 43375 192 208 22 23 1020 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm3 : Clear 43375 46500 192 208 22 23 1020 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm4 : Clear 27000 36125 209 210 22 23 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm5 : Clear 36125 46500 209 210 22 23 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm6 : Clear 27000 31125 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm7 : Clear 31125 35500 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm8 : Clear 35500 39625 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm9 : Clear 39625 42750 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm10 : Clear 42750 44750 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm11 : Clear 44750 46000 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm12 : Clear 46000 46500 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm13 : Clear 27000 46375 201 210 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm14 : Clear 46375 46500 201 210 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionElm : Clear 27000 46500 192 210 22 26 1020 :=
  (risk_split 23 (offset_split 208 (radius_split 29375 p94_174_partElm0 (radius_split 34000 p94_174_partElm1 (radius_split 43375 p94_174_partElm2 p94_174_partElm3))) (radius_split 36125 p94_174_partElm4 p94_174_partElm5)) (offset_split 200 (radius_split 31125 p94_174_partElm6 (radius_split 35500 p94_174_partElm7 (radius_split 39625 p94_174_partElm8 (radius_split 42750 p94_174_partElm9 (radius_split 44750 p94_174_partElm10 (radius_split 46000 p94_174_partElm11 p94_174_partElm12)))))) (radius_split 46375 p94_174_partElm13 p94_174_partElm14)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorFir -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_175_partFir0 : Clear 30000 33625 211 216 22 22 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir1 : Clear 33625 39000 211 216 22 22 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir2 : Clear 39000 46500 211 216 22 22 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir3 : Clear 30000 31625 217 224 22 22 1020 :=
  cover mint9722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir4 : Clear 31625 34750 217 224 22 22 1020 :=
  cover mint9722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir5 : Clear 34750 41125 217 224 22 22 1020 :=
  cover mint9722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir6 : Clear 41125 46500 217 224 22 22 1020 :=
  cover mint9722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir7 : Clear 30000 36750 211 224 23 23 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir8 : Clear 36750 46500 211 224 23 23 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir9 : Clear 30000 34375 211 220 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir10 : Clear 34375 39500 211 220 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir11 : Clear 39500 44750 211 220 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir12 : Clear 44750 46500 211 220 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir13 : Clear 30000 46500 221 224 24 26 1020 :=
  cover mint9926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionFir : Clear 30000 46500 211 224 22 26 1020 :=
  (risk_split 22 (offset_split 216 (radius_split 33625 p94_175_partFir0 (radius_split 39000 p94_175_partFir1 p94_175_partFir2)) (radius_split 31625 p94_175_partFir3 (radius_split 34750 p94_175_partFir4 (radius_split 41125 p94_175_partFir5 p94_175_partFir6)))) (risk_split 23 (radius_split 36750 p94_175_partFir7 p94_175_partFir8) (offset_split 220 (radius_split 34375 p94_175_partFir9 (radius_split 39500 p94_175_partFir10 (radius_split 44750 p94_175_partFir11 p94_175_partFir12))) p94_175_partFir13)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint5123Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5123
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_181_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5123
end
end

/- Source module: V14CP94Depot015_T -/
@[expose] public section

/- V14NewAtlasMint6926Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6926
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_231_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6926
end

/- V14NewAtlasMintB -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_232_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint5326 : Quote := ⟨53,26,17,2029141848108050688,138316102296023400,628,367,58,129344140002308390912⟩
theorem mint5326_ok : Good mint5326 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint5326) (h:=590) (by decide +kernel) Acc.Mint5326.trialOK_here Acc.Mint5326.pricing⟩


def mint6023 : Quote := ⟨60,23,10,2720894750872158720,76717312800996182,574,394,48,254036156212971995136⟩
theorem mint6023_ok : Good mint6023 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint6023) (h:=540) (by decide +kernel) Acc.Mint6023.trialOK_here Acc.Mint6023.pricing⟩


def mint6026 : Quote := ⟨60,26,12,2490310449950789632,87952550974216437,594,376,52,161980604731240054784⟩
theorem mint6026_ok : Good mint6026 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint6026) (h:=560) (by decide +kernel) Acc.Mint6026.trialOK_here Acc.Mint6026.pricing⟩


def mint6923 : Quote := ⟨69,23,10,2605602600411473920,57373191395761381,549,388,44,218650945952879378432⟩
theorem mint6923_ok : Good mint6923 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint6923) (h:=520) (by decide +kernel) Acc.Mint6923.trialOK_here Acc.Mint6923.pricing⟩


def mint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
theorem mint6926_ok : Good mint6926 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint6926) (h:=530) (by decide +kernel) Acc.Mint6926.trialOK_here Acc.Mint6926.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorCliff -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_233_partCliff0 : Clear 27000 33500 118 120 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff1 : Clear 33500 41750 118 120 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff2 : Clear 41750 46500 118 120 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff3 : Clear 27000 45125 121 124 22 23 1020 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff4 : Clear 45125 46500 121 124 22 23 1020 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff5 : Clear 27000 42750 118 124 24 26 1020 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff6 : Clear 42750 46500 118 124 24 26 1020 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionCliff : Clear 27000 46500 118 124 22 26 1020 :=
  (risk_split 23 (offset_split 120 (radius_split 33500 p94_233_partCliff0 (radius_split 41750 p94_233_partCliff1 p94_233_partCliff2)) (radius_split 45125 p94_233_partCliff3 p94_233_partCliff4)) (radius_split 42750 p94_233_partCliff5 p94_233_partCliff6))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorBirch -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_234_partBirch0 : Clear 27000 36250 125 134 22 23 1020 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch1 : Clear 36250 46500 125 134 22 23 1020 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch2 : Clear 27000 32875 135 151 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch3 : Clear 32875 42375 135 151 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch4 : Clear 42375 46500 135 151 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch5 : Clear 27000 46500 125 133 24 26 1020 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch6 : Clear 27000 44625 134 151 24 26 1020 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch7 : Clear 44625 46500 134 151 24 26 1020 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionBirch : Clear 27000 46500 125 151 22 26 1020 :=
  (risk_split 23 (offset_split 134 (radius_split 36250 p94_234_partBirch0 p94_234_partBirch1) (radius_split 32875 p94_234_partBirch2 (radius_split 42375 p94_234_partBirch3 p94_234_partBirch4))) (offset_split 133 p94_234_partBirch5 (radius_split 44625 p94_234_partBirch6 p94_234_partBirch7)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorDune -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_235_partDune0 : Clear 27000 31375 152 153 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune1 : Clear 31375 37375 152 153 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune2 : Clear 37375 44250 152 153 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune3 : Clear 44250 46500 152 153 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune4 : Clear 27000 30750 154 173 22 23 1020 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune5 : Clear 30750 35750 154 173 22 23 1020 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune6 : Clear 35750 41250 154 173 22 23 1020 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune7 : Clear 41250 46500 154 173 22 23 1020 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune8 : Clear 27000 30750 174 191 22 23 1020 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune9 : Clear 30750 36750 174 191 22 23 1020 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune10 : Clear 36750 45375 174 191 22 23 1020 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune11 : Clear 45375 46500 174 191 22 23 1020 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune12 : Clear 27000 36875 152 156 24 26 1020 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune13 : Clear 36875 46500 152 156 24 26 1020 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune14 : Clear 27000 35375 157 179 24 26 1020 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune15 : Clear 35375 46500 157 179 24 26 1020 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune16 : Clear 27000 45125 180 191 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune17 : Clear 45125 46500 180 191 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionDune : Clear 27000 46500 152 191 22 26 1020 :=
  (risk_split 23 (offset_split 153 (radius_split 31375 p94_235_partDune0 (radius_split 37375 p94_235_partDune1 (radius_split 44250 p94_235_partDune2 p94_235_partDune3))) (offset_split 173 (radius_split 30750 p94_235_partDune4 (radius_split 35750 p94_235_partDune5 (radius_split 41250 p94_235_partDune6 p94_235_partDune7))) (radius_split 30750 p94_235_partDune8 (radius_split 36750 p94_235_partDune9 (radius_split 45375 p94_235_partDune10 p94_235_partDune11))))) (offset_split 156 (radius_split 36875 p94_235_partDune12 p94_235_partDune13) (offset_split 179 (radius_split 35375 p94_235_partDune14 p94_235_partDune15) (radius_split 45125 p94_235_partDune16 p94_235_partDune17))))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasPosition -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ}
variable {r a q u m L β ξ c y v : ℝ}


theorem late_position {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    j+93 ≤ i ∧ i < j+225 ∧ 93 ≤ j ∧ 1020 ≤ spanGap i j ∧
    27000 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 46500 := by
  have hb : Broad s m := Or.inl (by omega)
  have h₁ := wide_over_230 hp hr (broad_wide hb) hj hn
  have h₂ := positioned hp hr hb hj hk hn
  have hd : 93 ≤ stride s := by unfold stride;split_ifs <;> omega
  have hg : 1020 ≤ separation s := by unfold separation;split_ifs <;> omega
  have hL := Calc.Ray.length_limit hp hr hn
  have hu : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
  obtain ⟨ht,_,_,_,hj',_⟩ := hn.indices
  unfold Position at h₂
  unfold spanGap Gain.Rapid.radius
  omega

theorem strong_data (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hj : 93 ≤ j) (hg₀ : 1020 ≤ spanGap i j) (hl : j+93 ≤ i) (hl' : i < j+225)
    (hv : R (p.fit T) u < 0.27) :
    SecondData T (R (p.fit T)) (a+q) u := by
  have h₀ : 2.30 < q := by
    have hx : (93:ℝ) ≤ j := by exact_mod_cast hj
    have hy := hh.qCell.1
    unfold node at hy
    linarith only [hx,hy]
  have hg : 4.2 < u-leftSignal T (a+q) := by
    have he := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
    have ha' := (span_lower hh.signal.1 hh.offset.2).trans he
    have hu' : (855:ℝ) ≤ spanGap i j := by
      exact_mod_cast (show 855 ≤ spanGap i j by omega)
    linarith only [ha',hu']
  have hd : u-(a+q) ∈ Ico (1.9:ℝ) 5.85 := by
    have he : (j:ℝ)+93 ≤ i := by exact_mod_cast hl
    have hy : (i:ℝ) < j+225 := by exact_mod_cast hl'
    have hx := hh.dCell
    unfold floorD node at hx
    exact ⟨by linarith only [he,hx.1],by linarith only [hy,hx.2]⟩
  have hu := (Saving.trace_after_pass ht hk hc.chosen hd.1 hv).1
  have he : a+q ∈ Icc (12.4:ℝ) 46.75 :=
    ⟨by linarith only [hi.first,h₀],by linarith only [ha,ho.upper]⟩
  have hh' := Incoming.continuation_row3 ht hp hk (r:=a+q)
    ⟨he.1,by linarith only [he.2]⟩
    (by rw [hu]; exact ⟨hd.1,by linarith only [hd.2]⟩)
    (by rw [hu];exact hv.le) (by rw [hu];exact hg.le)
  have hT := (Remote.canonical_policy ht).opt
  rw [hk] at hT
  obtain ⟨b,hb,hb',h₁,hs,_,_,hm⟩ := Saving.after_join (actual ht) hT hh' hu
    (by linarith only [hd.1]) hd.2
  exact ⟨hu,hv,hd,he,fun x hz => hs x ⟨hz.1,by linarith only [hb',hz.2]⟩,hm,b,hb,hb',h₁⟩


theorem actual_late (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 25 ≤ a)
    (hv : R (p.fit T) u < 0.27) :
    ∃ s i j k : ℕ, 60 ≤ s ∧ k < 27 ∧ 93 ≤ j ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      ∃ m L β ξ c y v : ℝ, RowCode s m L β ξ c ∧ Necessary p true s i j k m L β ξ c y v := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hz] : 10 ≤ a) ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  have hs' : 60 ≤ s := le_of_not_gt (fun h => not_lt.mpr hz (h₆.mp h))
  obtain ⟨hl,hl',hj₁,hg₀,_⟩ := late_position hp hr hs' hj' hk' hn
  have hk₂ : p.k^2=0.04 := by rw [hk];norm_num
  have hp' := strong_data ht hp hk₂ hi ha ho hq hc hh hj₁ hg₀ hl hl' hv
  exact ⟨s,i,j,k,hs',hk',hj₁,hh,_,_,_,_,_,_,_,hr,upgrade ht hp hk₂ he hq hc hh hp' hn⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasReach191 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 25000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {r a q u m L β ξ c y v : ℝ}

theorem clear191 : Clear 27000 46500 93 191 22 26 1020 :=
  offset_split 117 sectionAsh (offset_split 124 sectionCliff (offset_split 151 sectionBirch sectionDune))

theorem far192 (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 66 ≤ j) (hk : k < 27) (hv : 22 ≤ k)
    (hn : Necessary p true s i j k m L β ξ c y v) :
    192 ≤ i-j ∧ i-j ≤ 224 ∧ 192 ≤ j ∧ i ≤ 2*j ∧ 1020 ≤ spanGap i j ∧
    27000 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 46500 := by
  obtain ⟨hl,hu,_,hg,ha,hb⟩ := late_position hp hr hs hj hk hn
  have hh := Gain.Second.Risk27.offset_le hn.gate (by omega) hv
  have hd : 192 ≤ i-j := by
    by_contra! h
    exact clear191 hp (by omega) hu hv (by omega) hg ha hb (by omega) (by omega) hv (by omega) hn
  exact ⟨hd,by omega,by omega,hh,hg,ha,hb⟩

theorem late_long (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 25 ≤ a)
    (hv : R (p.fit T) u ∈ Ico (0.22:ℝ) 0.27) :
    4.8 ≤ q ∧ 4.8 ≤ u-(a+q) ∧ u-(a+q) < 5.625 := by
  obtain ⟨s,i,j,k,hs,hl,hj,hh,_,_,_,_,_,_,_,hr,hn⟩ :=
    actual_late ht hp hk hi ha ho hq hu hc hz hv.2
  have hv' : 22 ≤ k := by
    have hx := hh.vCell.2
    unfold floorV at hx
    by_contra! ht'
    have hy : (k:ℝ) ≤ 21 := by exact_mod_cast Nat.le_of_lt_succ ht'
    linarith only [hx,hy,hv.1]
  obtain ⟨hl',hd,hj',_⟩ := far192 hp hr hs (by omega) hl hv' hn
  have he : (j:ℝ)+192 ≤ i := by exact_mod_cast (show j+192 ≤ i by omega)
  have ht' : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
  have hj'' : (192:ℝ) ≤ j := by exact_mod_cast hj'
  have hx := hh.qCell.1
  have hy := hh.dCell
  unfold floorD node at hy
  unfold node at hx
  exact ⟨by linarith only [hx,hj''],by linarith only [he,hy.1],by linarith only [ht',hy.2]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasBelow25 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k b : ℕ} {r a q u m L β ξ c y v : ℝ}

namespace Tight.Short
theorem late_low (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p true s i j k m L β ξ c y v) : k < 22 := by
  by_contra! hv
  obtain ⟨hl,hu,_,he,hg,ha,hb⟩ := far192 hp hr hs hj hk hv hn
  have hd : i < j+225 := by omega
  by_cases hh : i-j ≤ 210
  · exact sectionElm hp (by omega) hd hv (by omega) hg ha hb hl hh hv (by omega) hn
  have hm : 30000 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  exact sectionFir hp (by omega) hd hv (by omega) hg hm hb (by omega) hu hv (by omega) hn

theorem late_iff (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 25 ≤ a) :
    R (p.fit T) u < 0.27 ↔ R (p.fit T) u < 0.22 := by
  refine ⟨fun hv => ?_,fun h => h.trans (by norm_num)⟩
  obtain ⟨s,i,j,k,hs,hl,hj,hh,_,_,_,_,_,_,_,hr,hn⟩ :=
    actual_late ht hp hk hi ha ho hq hu hc hz hv
  have hv' : (k:ℝ) ≤ 21 := by
    exact_mod_cast Nat.le_of_lt_succ (late_low hp hr hs (by omega) hl hn)
  have hx := hh.vCell.2
  unfold floorV at hx
  linarith only [hv',hx]

end Tight.Short

namespace Screen
def Below25 (p : Parameters) : Prop :=
  ∀ (s : Fin 60) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem high_below (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    s < 60 := by
  by_contra! hs
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  have hz := Finset.mem_Ico.mp hg.2.2.1
  have hj := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans
    (le_trans (le_max_left _ _) hz.1)
  exact not_lt.mpr (above hp hg hn) (Tight.Short.late_low hp (pack hg.2.1) hs hj (below hg) hh)

theorem remaining_iff_below25 (hp : p.σ=5) : Remaining p true ↔ Below25 p := by
  rw [remaining_iff_high hp]
  constructor
  · exact fun h s => h ⟨s.val,by omega⟩
  intro h s b i j k hg hn
  exact h ⟨s.val,high_below hp hg hn⟩ b i j k hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewAtlasMint4622Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4622
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_244_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4622
end

/- V14NewAtlasMint4623Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4623
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_250_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4623
end

/- V14NewAtlasMint4723Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4723
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_256_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4723
end

/- V14NewAtlasMint4822Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4822
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_262_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4822
end

/- V14NewAtlasMintE -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_263_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4622 : Quote := ⟨46,22,15,2375018299490104832,154833023417513710,644,374,60,154080717418745757696⟩
theorem mint4622_ok : Good mint4622 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_263_use_entries (q:=mint4622) (h:=600) (by decide +kernel) Acc.Mint4622.trialOK_here Acc.Mint4622.pricing⟩


def mint4623 : Quote := ⟨46,23,15,2375018299490104832,163814986895899050,644,378,60,170285527927451418624⟩
theorem mint4623_ok : Good mint4623 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_263_use_entries (q:=mint4623) (h:=600) (by decide +kernel) Acc.Mint4623.trialOK_here Acc.Mint4623.pricing⟩


def mint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
theorem mint4723_ok : Good mint4723 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_263_use_entries (q:=mint4723) (h:=600) (by decide +kernel) Acc.Mint4723.trialOK_here Acc.Mint4723.pricing⟩


def mint4822 : Quote := ⟨48,22,15,2375018299490104832,130677047580597661,642,364,60,119998183381895413760⟩
theorem mint4822_ok : Good mint4822 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_263_use_entries (q:=mint4822) (h:=600) (by decide +kernel) Acc.Mint4822.trialOK_here Acc.Mint4822.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- Source module: V14CP94Depot016_T -/
@[expose] public section

/- V14NewAtlasMint4626Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4626
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_269_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4626
end

/- V14NewAtlasMint4826Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4826
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_275_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4826
end

/- V14NewAtlasMintF -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_276_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4626 : Quote := ⟨46,26,19,2029141848108050688,195363546575583991,664,366,64,126150621807055863808⟩
theorem mint4626_ok : Good mint4626 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_276_use_entries (q:=mint4626) (h:=620) (by decide +kernel) Acc.Mint4626.trialOK_here Acc.Mint4626.pricing⟩


def mint4826 : Quote := ⟨48,26,21,1798557547186681344,180971997999440324,652,367,62,129344140002308390912⟩
theorem mint4826_ok : Good mint4826 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_276_use_entries (q:=mint4826) (h:=610) (by decide +kernel) Acc.Mint4826.trialOK_here Acc.Mint4826.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorGrove -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_277_partGrove0 : Clear 22325 25200 79 96 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove1 : Clear 25200 30500 79 96 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove2 : Clear 22325 23325 97 104 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove3 : Clear 23325 25075 97 104 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove4 : Clear 25075 27950 97 104 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove5 : Clear 27950 30500 97 104 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove6 : Clear 22325 23325 105 106 22 22 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove7 : Clear 23325 24575 105 106 22 22 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove8 : Clear 24575 26450 105 106 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove9 : Clear 26450 28950 105 106 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove10 : Clear 28950 30500 105 106 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove11 : Clear 22325 23325 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove12 : Clear 23325 24825 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove13 : Clear 24825 26950 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove14 : Clear 26950 29825 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove15 : Clear 29825 30500 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove16 : Clear 22325 30500 79 94 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove17 : Clear 22325 25075 95 105 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove18 : Clear 25075 30500 95 105 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove19 : Clear 22325 25825 106 109 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove20 : Clear 25825 30500 106 109 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove21 : Clear 22325 23200 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove22 : Clear 23200 24325 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove23 : Clear 24325 25575 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove24 : Clear 25575 26950 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove25 : Clear 26950 28325 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove26 : Clear 28325 29575 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove27 : Clear 29575 30500 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove28 : Clear 22325 25700 79 99 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove29 : Clear 25700 30500 79 99 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove30 : Clear 22325 23950 100 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove31 : Clear 23950 26200 100 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove32 : Clear 26200 28825 100 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove33 : Clear 28825 30500 100 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove34 : Clear 22325 23950 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove35 : Clear 23950 25700 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove36 : Clear 25700 27450 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove37 : Clear 27450 28950 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove38 : Clear 28950 30075 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove39 : Clear 30075 30500 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionGrove : Clear 22325 30500 79 113 22 26 920 :=
  (risk_split 22 (offset_split 96 (radius_split 25200 p94_277_partGrove0 p94_277_partGrove1) (offset_split 104 (radius_split 23325 p94_277_partGrove2 (radius_split 25075 p94_277_partGrove3 (radius_split 27950 p94_277_partGrove4 p94_277_partGrove5))) (offset_split 106 (radius_split 23325 p94_277_partGrove6 (radius_split 24575 p94_277_partGrove7 (radius_split 26450 p94_277_partGrove8 (radius_split 28950 p94_277_partGrove9 p94_277_partGrove10)))) (radius_split 23325 p94_277_partGrove11 (radius_split 24825 p94_277_partGrove12 (radius_split 26950 p94_277_partGrove13 (radius_split 29825 p94_277_partGrove14 p94_277_partGrove15))))))) (risk_split 23 (offset_split 94 p94_277_partGrove16 (offset_split 105 (radius_split 25075 p94_277_partGrove17 p94_277_partGrove18) (offset_split 109 (radius_split 25825 p94_277_partGrove19 p94_277_partGrove20) (radius_split 23200 p94_277_partGrove21 (radius_split 24325 p94_277_partGrove22 (radius_split 25575 p94_277_partGrove23 (radius_split 26950 p94_277_partGrove24 (radius_split 28325 p94_277_partGrove25 (radius_split 29575 p94_277_partGrove26 p94_277_partGrove27))))))))) (offset_split 99 (radius_split 25700 p94_277_partGrove28 p94_277_partGrove29) (offset_split 106 (radius_split 23950 p94_277_partGrove30 (radius_split 26200 p94_277_partGrove31 (radius_split 28825 p94_277_partGrove32 p94_277_partGrove33))) (radius_split 23950 p94_277_partGrove34 (radius_split 25700 p94_277_partGrove35 (radius_split 27450 p94_277_partGrove36 (radius_split 28950 p94_277_partGrove37 (radius_split 30075 p94_277_partGrove38 p94_277_partGrove39)))))))))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorHill -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_278_partHill0 : Clear 22325 25450 114 120 22 23 920 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill1 : Clear 25450 30500 114 120 22 23 920 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill2 : Clear 22325 30500 121 125 22 23 920 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill3 : Clear 22325 25950 126 136 22 23 920 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill4 : Clear 25950 30500 126 136 22 23 920 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill5 : Clear 22325 24450 137 151 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill6 : Clear 24450 28450 137 151 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill7 : Clear 28450 30500 137 151 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill8 : Clear 22325 25950 114 125 24 26 920 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill9 : Clear 25950 30500 114 125 24 26 920 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill10 : Clear 22325 30500 126 137 24 26 920 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill11 : Clear 22325 30500 138 151 24 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionHill : Clear 22325 30500 114 151 22 26 920 :=
  (risk_split 23 (offset_split 120 (radius_split 25450 p94_278_partHill0 p94_278_partHill1) (offset_split 125 p94_278_partHill2 (offset_split 136 (radius_split 25950 p94_278_partHill3 p94_278_partHill4) (radius_split 24450 p94_278_partHill5 (radius_split 28450 p94_278_partHill6 p94_278_partHill7))))) (offset_split 125 (radius_split 25950 p94_278_partHill8 p94_278_partHill9) (offset_split 137 p94_278_partHill10 p94_278_partHill11)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorIsle -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_279_partIsle0 : Clear 22325 24075 152 153 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle1 : Clear 24075 26825 152 153 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle2 : Clear 26825 30500 152 153 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle3 : Clear 22325 23700 154 173 22 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle4 : Clear 23700 25950 154 173 22 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle5 : Clear 25950 29325 154 173 22 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle6 : Clear 29325 30500 154 173 22 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle7 : Clear 22325 22825 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle8 : Clear 22825 23700 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle9 : Clear 23700 25200 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle10 : Clear 25200 27700 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle11 : Clear 27700 30500 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle12 : Clear 22325 30500 152 154 24 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle13 : Clear 22325 25575 155 181 24 26 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle14 : Clear 25575 30500 155 181 24 26 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle15 : Clear 22325 30500 182 191 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionIsle : Clear 22325 30500 152 191 22 26 920 :=
  (risk_split 23 (offset_split 153 (radius_split 24075 p94_279_partIsle0 (radius_split 26825 p94_279_partIsle1 p94_279_partIsle2)) (offset_split 173 (radius_split 23700 p94_279_partIsle3 (radius_split 25950 p94_279_partIsle4 (radius_split 29325 p94_279_partIsle5 p94_279_partIsle6))) (radius_split 22825 p94_279_partIsle7 (radius_split 23700 p94_279_partIsle8 (radius_split 25200 p94_279_partIsle9 (radius_split 27700 p94_279_partIsle10 p94_279_partIsle11)))))) (offset_split 154 p94_279_partIsle12 (offset_split 181 (radius_split 25575 p94_279_partIsle13 p94_279_partIsle14) p94_279_partIsle15)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorJet -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_280_partJet0 : Clear 24750 25125 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet1 : Clear 25125 25750 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet2 : Clear 25750 27000 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet3 : Clear 27000 29375 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet4 : Clear 29375 30500 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet5 : Clear 24750 27500 192 201 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet6 : Clear 27500 30500 192 201 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet7 : Clear 24750 30500 202 208 24 26 920 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionJet : Clear 24750 30500 192 208 22 26 920 :=
  (risk_split 23 (radius_split 25125 p94_280_partJet0 (radius_split 25750 p94_280_partJet1 (radius_split 27000 p94_280_partJet2 (radius_split 29375 p94_280_partJet3 p94_280_partJet4)))) (offset_split 201 (radius_split 27500 p94_280_partJet5 p94_280_partJet6) p94_280_partJet7))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorKnoll -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_281_partKnoll0 : Clear 28000 29375 209 217 22 23 920 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_281_partKnoll1 : Clear 29375 30500 209 217 22 23 920 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_281_partKnoll2 : Clear 28000 30500 209 217 24 26 920 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionKnoll : Clear 28000 30500 209 217 22 26 920 :=
  (risk_split 23 (radius_split 29375 p94_281_partKnoll0 p94_281_partKnoll1) p94_281_partKnoll2)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasBelow20 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k b : ℕ} {r a q u m L β ξ c y v : ℝ}

namespace Tight.Short

theorem clear_up_to_191 : Clear 22325 30500 79 191 22 26 920 :=
  offset_split 113 sectionGrove (offset_split 151 sectionHill sectionIsle)

theorem outer_low (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p true s i j k m L β ξ c y v) : k < 22 := by
  by_cases ht : 60 ≤ s
  · exact late_low hp hr ht hj hk hn
  by_contra! hv
  obtain ⟨hl,hu,he,hg,ha,hb,ha',ha''⟩ := medium_position hp hr hs (by omega) hj hk hv hn
  have hij : j ≤ i := by omega
  by_cases hd : i-j ≤ 191
  · exact clear_up_to_191 hp hij hu hv (by omega) hg ha hb (by omega) hd hv (by omega) hn
  by_cases hm : i-j ≤ 208
  · exact sectionJet hp hij hu hv (by omega) hg (ha' (by omega)) hb (by omega) hm hv (by omega) hn
  exact sectionKnoll hp hij hu hv (by omega) hg (ha'' (by omega)) hb (by omega) he hv (by omega) hn

theorem outer_iff (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 20 ≤ a) :
    R (p.fit T) u < 0.27 ↔ R (p.fit T) u < 0.22 := by
  refine ⟨fun hv => ?_,fun h => h.trans (by norm_num)⟩
  obtain ⟨s,i,j,k,hs,hl,hj,hh,_,_,_,_,_,_,_,hr,hn⟩ :=
    actual_outer ht hp hk hi ha ho hq hu hc hz hv
  have hv' : (k:ℝ) ≤ 21 := by
    exact_mod_cast Nat.le_of_lt_succ (outer_low hp hr hs (by omega) hl hn)
  have hx := hh.vCell.2
  unfold floorV at hx
  linarith only [hv',hx]

end Tight.Short

namespace Screen
def Below20 (p : Parameters) : Prop :=
  ∀ (s : Fin 40) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem high_under20 (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    s < 40 := by
  by_contra! hs
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  have hz := Finset.mem_Ico.mp hg.2.2.1
  have hj := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans
    (le_trans (le_max_left _ _) hz.1)
  exact not_lt.mpr (above hp hg hn) (Tight.Short.outer_low hp (pack hg.2.1) hs hj (below hg) hh)

theorem remaining_iff_below20 (hp : p.σ=5) : Remaining p true ↔ Below20 p := by
  rw [remaining_iff_high hp]
  constructor
  · exact fun h s => h ⟨s.val,by omega⟩
  intro h s b i j k hg hn
  exact h ⟨s.val,high_under20 hp hg hn⟩ b i j k hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end
end

/- Source module: V14CP94Depot017_T -/
@[expose] public section

/- V14NewAtlasNorth26 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false
private theorem p94_283_partNorth26V00 : Clear 18825 21075 76 93 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V01 : Clear 21075 25500 76 93 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V02 : Clear 18825 19950 94 102 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V03 : Clear 19950 21950 94 102 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V04 : Clear 21950 25500 94 102 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V05 : Clear 18825 19075 103 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V06 : Clear 19075 19575 103 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V07 : Clear 19575 20325 103 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V08 : Clear 20325 21450 103 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V09 : Clear 21450 23075 103 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V010 : Clear 23075 25325 103 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V011 : Clear 25325 25500 103 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V012 : Clear 18825 19450 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V013 : Clear 19450 20325 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V014 : Clear 20325 21450 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V015 : Clear 21450 22950 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V016 : Clear 22950 24700 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V017 : Clear 24700 25500 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionNorth26V0 : Clear 18825 25500 76 113 24 26 920 :=
  (offset_split 93 (radius_split 21075 p94_283_partNorth26V00 p94_283_partNorth26V01) (offset_split 102 (radius_split 19950 p94_283_partNorth26V02 (radius_split 21950 p94_283_partNorth26V03 p94_283_partNorth26V04)) (offset_split 106 (radius_split 19075 p94_283_partNorth26V05 (radius_split 19575 p94_283_partNorth26V06 (radius_split 20325 p94_283_partNorth26V07 (radius_split 21450 p94_283_partNorth26V08 (radius_split 23075 p94_283_partNorth26V09 (radius_split 25325 p94_283_partNorth26V010 p94_283_partNorth26V011)))))) (radius_split 19450 p94_283_partNorth26V012 (radius_split 20325 p94_283_partNorth26V013 (radius_split 21450 p94_283_partNorth26V014 (radius_split 22950 p94_283_partNorth26V015 (radius_split 24700 p94_283_partNorth26V016 p94_283_partNorth26V017))))))))
private theorem p94_283_partNorth26V10 : Clear 19350 25500 114 118 24 26 920 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V11 : Clear 19350 25500 119 125 24 26 920 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V12 : Clear 19350 21975 126 141 24 26 920 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V13 : Clear 21975 25500 126 141 24 26 920 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V14 : Clear 19350 25500 142 151 24 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionNorth26V1 : Clear 19350 25500 114 151 24 26 920 :=
  (offset_split 118 p94_283_partNorth26V10 (offset_split 125 p94_283_partNorth26V11 (offset_split 141 (radius_split 21975 p94_283_partNorth26V12 p94_283_partNorth26V13) p94_283_partNorth26V14)))
private theorem p94_283_partNorth26V20 : Clear 20300 25500 152 155 24 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V21 : Clear 20300 22800 156 180 24 26 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V22 : Clear 22800 25500 156 180 24 26 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V23 : Clear 20300 25500 181 191 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionNorth26V2 : Clear 20300 25500 152 191 24 26 920 :=
  (offset_split 155 p94_283_partNorth26V20 (offset_split 180 (radius_split 22800 p94_283_partNorth26V21 p94_283_partNorth26V22) p94_283_partNorth26V23))
private theorem p94_283_partNorth26V30 : Clear 21300 22425 192 202 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V31 : Clear 22425 23800 192 202 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_283_partNorth26V32 : Clear 23800 25500 192 202 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionNorth26V3 : Clear 21300 25500 192 202 24 26 920 :=
  (radius_split 22425 p94_283_partNorth26V30 (radius_split 23800 p94_283_partNorth26V31 p94_283_partNorth26V32))
private theorem p94_283_partNorth26V40 : Clear 21575 25500 203 208 24 26 920 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionNorth26V4 : Clear 21575 25500 203 208 24 26 920 :=
  p94_283_partNorth26V40
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint4722Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4722
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_289_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4722
end

/- V14NewAtlasMint5023Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5023
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_295_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5023
end

/- V14NewAtlasMint9222Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9222
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_301_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9222
end

/- V14NewAtlasMint6722Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6722
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_307_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6722
end

/- V14NewAtlasMint7622Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint7622
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_313_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint7622
end

/- V14NewAtlasMint8322Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint8322
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_319_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint8322
end

/- V14NewAtlasMintH -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_320_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4722 : Quote := ⟨47,22,15,2375018299490104832,141946195342185708,643,369,60,135975755870056759296⟩
theorem mint4722_ok : Good mint4722 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_320_use_entries (q:=mint4722) (h:=600) (by decide +kernel) Acc.Mint4722.trialOK_here Acc.Mint4722.pricing⟩


def mint5023 : Quote := ⟨50,23,13,2490310449950789632,130433470610475582,620,383,56,192958782550640394240⟩
theorem mint5023_ok : Good mint5023 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_320_use_entries (q:=mint5023) (h:=580) (by decide +kernel) Acc.Mint5023.trialOK_here Acc.Mint5023.pricing⟩


def mint9222 : Quote := ⟨92,22,7,2951479051793528320,22507476606961373,492,391,34,235680389218582495232⟩
theorem mint9222_ok : Good mint9222 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_320_use_entries (q:=mint9222) (h:=470) (by decide +kernel) Acc.Mint9222.trialOK_here Acc.Mint9222.pricing⟩


def mint6722 : Quote := ⟨67,22,10,2605602600411473920,61466902826438593,550,391,44,235680389218582495232⟩
theorem mint6722_ok : Good mint6722 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_320_use_entries (q:=mint6722) (h:=520) (by decide +kernel) Acc.Mint6722.trialOK_here Acc.Mint6722.pricing⟩


def mint7622 : Quote := ⟨76,22,7,3066771202254213120,31567055741948719,527,390,40,229861419675547598848⟩
theorem mint7622_ok : Good mint7622 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_320_use_entries (q:=mint7622) (h:=500) (by decide +kernel) Acc.Mint7622.trialOK_here Acc.Mint7622.pricing⟩


def mint8322 : Quote := ⟨83,22,8,2836186901332843520,28331636449576096,515,381,38,183548071677983031296⟩
theorem mint8322_ok : Good mint8322 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_320_use_entries (q:=mint8322) (h:=490) (by decide +kernel) Acc.Mint8322.trialOK_here Acc.Mint8322.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end
