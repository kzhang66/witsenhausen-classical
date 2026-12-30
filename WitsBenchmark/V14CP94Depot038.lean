/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP94Depot033_T

public import WitsBenchmark.V14CP94Depot012_T
public import WitsBenchmark.BP_V14CP94Depot033_M




/- Source module: V14CP94Depot034_T -/
@[expose] public section

/- V14NewAtlasMint9022Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9022
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_684_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9022
end

/- V14NewAtlasMint5323Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5323
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_690_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5323
end

/- V14NewAtlasMintJ -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_691_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4922 : Quote := ⟨49,22,14,2375018299490104832,139743637281090964,621,384,56,197843557387134304256⟩
theorem mint4922_ok : Good mint4922 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint4922) (h:=580) (by decide +kernel) Acc.Mint4922.trialOK_here Acc.Mint4922.pricing⟩


def mint4923 : Quote := ⟨49,23,16,2259726149029420032,131805495017074103,641,363,60,117035417677800275968⟩
theorem mint4923_ok : Good mint4923 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint4923) (h:=600) (by decide +kernel) Acc.Mint4923.trialOK_here Acc.Mint4923.pricing⟩


def mint5022 : Quote := ⟨50,22,14,2375018299490104832,127371969328614109,620,379,56,174596326590449942528⟩
theorem mint5022_ok : Good mint5022 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint5022) (h:=580) (by decide +kernel) Acc.Mint5022.trialOK_here Acc.Mint5022.pricing⟩


def mint9022 : Quote := ⟨90,22,7,2951479051793528320,25442595728775499,493,399,34,287860677435803860992⟩
theorem mint9022_ok : Good mint9022 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint9022) (h:=470) (by decide +kernel) Acc.Mint9022.trialOK_here Acc.Mint9022.pricing⟩


def mint5323 : Quote := ⟨53,23,14,2375018299490104832,104303550266913713,618,368,56,132618502495620923392⟩
theorem mint5323_ok : Good mint5323 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint5323) (h:=580) (by decide +kernel) Acc.Mint5323.trialOK_here Acc.Mint5323.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint4726Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4726
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_697_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4726
end

/- V14NewAtlasMint4823Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4823
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_703_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4823
end

/- V14NewAtlasMintK -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_704_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4726 : Quote := ⟨47,26,21,1798557547186681344,198736280154418085,653,372,62,146566112156880683008⟩
theorem mint4726_ok : Good mint4726 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_704_use_entries (q:=mint4726) (h:=610) (by decide +kernel) Acc.Mint4726.trialOK_here Acc.Mint4726.pricing⟩


def mint4823 : Quote := ⟨48,23,18,2029141848108050688,156720528953677412,642,368,60,132618502495620923392⟩
theorem mint4823_ok : Good mint4823 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_704_use_entries (q:=mint4823) (h:=600) (by decide +kernel) Acc.Mint4823.trialOK_here Acc.Mint4823.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasRebateSlice -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C E : ℕ} {next : Bool}




open Rapid (mean_order price_order)
variable {K R D : ℕ} {m L β ξ c y w : ℝ}
theorem reject_slice (hp : p.σ=5) (hq : Good q) (h : Region q K r R d D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hi : i < j+225)
    (hr₁ : r ≤ Rapid.radius s j) (hr₂ : Rapid.radius s j ≤ R)
    (hlo : d ≤ width i j) (hhi : width i j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hk' : k ≤ 22) :
    ¬Necessary p true s i j k m L β ξ c y w := by
  intro hn
  have hm := h.1
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
    have hy : (j:ℝ) ≤ 229 := by exact_mod_cast hj'
    unfold gapFloor slopeEdge Saving.Near.rate node
    split <;> linarith only [hx,hy,Nat.cast_nonneg (α:=ℝ) j]
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 0.23 := by
    have hx : (k:ℝ) ≤ 22 := by exact_mod_cast hk'
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 :=
    fun _ => h₄.trans (by norm_num)
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (Rapid.radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (Rapid.radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (ready h₄ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := regional_mean hp h hr₁ hlo h₄
  have hh : pt (Rapid.radius s j+275) ≤ pt (R+275) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hr₂ 275)) (by norm_num)
  have hu := mean_order hp hh
  have hs := (sub_le_sub_left (rate_right hp R) 0)
  have hd₃ : pt (width i j) ≤ pt D := div_le_div_of_nonneg_right (Nat.cast_le.mpr hhi) (by norm_num)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (Rapid.radius s j+275))-pt (Rapid.radius s j+275)) ≤
      pt D+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs]
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar h.2.2.2]



open FineGate.Force (spanGap)

theorem offset_le (hh : priceGate i j k) (hj : j ≤ i) (hk : 22 ≤ k) : i ≤ 2*j := by
  have h : 400*(k:ℤ)+(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j)^2 else ((i:ℤ)-j+1)^2) <
      8800+((j:ℤ)+1)^2 := hh.2.1
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at h
  by_contra! he
  have hx := pow_le_pow_left₀ (show (0:ℤ) ≤ j+1 by omega) (show (j:ℤ)+1 ≤ (i:ℤ)-j by omega) 2
  omega

def Clear (r R d D f F M : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ},
  p.σ=5 → j ≤ i → i < j+225 → 22 ≤ k → k ≤ 22 →
  M ≤ spanGap i j → r ≤ Rapid.radius s j → Rapid.radius s j ≤ R →
  d ≤ i-j → i-j ≤ D → f ≤ k → k ≤ F → ¬Necessary p true s i j k m L β ξ c y w

variable {f F M t : ℕ}
theorem cover (hq : Good q) (hl : Region q f r R (25*d) (25*D))
    (hg : 20*q.m ≤ max M (9*d-1)) (hk : F ≤ q.k) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm ha hb hd he hf hF hn
  have hl' := offset_le hn.gate hj hv
  have hz : 20*q.m ≤ spanGap i j := by unfold spanGap at *;omega
  exact reject_slice hp hq hl hz hj hi ha hb (by unfold width;omega)
    (by unfold width;omega) hf (hF.trans hk) hu hn

theorem radius_split (t : ℕ) (ha : Clear r t d D f F M)
    (hb : Clear t R d D f F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  rcases le_total (Rapid.radius s j) t with h|h
  · exact ha hp hj hi hv hu hm hr h hd hD hf hF hn
  exact hb hp hj hi hv hu hm h hR hd hD hf hF hn

theorem offset_split (t : ℕ) (ha : Clear r R d t f F M)
    (hb : Clear r R (t+1) D f F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  by_cases h : i-j ≤ t
  · exact ha hp hj hi hv hu hm hr hR hd h hf hF hn
  exact hb hp hj hi hv hu hm hr hR (by omega) hD hf hF hn

theorem risk_split (t : ℕ) (ha : Clear r R d D f t M)
    (hb : Clear r R d D (t+1) F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  by_cases h : k ≤ t
  · exact ha hp hj hi hv hu hm hr hR hd hD hf h hn
  exact hb hp hj hi hv hu hm hr hR hd hD (by omega) hF hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
end
end

/- Source module: V14CP94Depot036_T -/
@[expose] public section

/- V14NewAtlasMint4522Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4522
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_712_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4522
end

/- V14NewAtlasMint4523Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4523
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_718_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4523
end

/- V14NewAtlasMint4526Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4526
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_724_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4526
end

/- V14NewAtlasMintG -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_725_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
theorem mint4522_ok : Good mint4522 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_725_use_entries (q:=mint4522) (h:=610) (by decide +kernel) Acc.Mint4522.trialOK_here Acc.Mint4522.pricing⟩


def mint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
theorem mint4523_ok : Good mint4523 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_725_use_entries (q:=mint4523) (h:=610) (by decide +kernel) Acc.Mint4523.trialOK_here Acc.Mint4523.pricing⟩


def mint4526 : Quote := ⟨45,26,21,1913849697647365888,204904792633838815,675,360,66,108578846420293140480⟩
theorem mint4526_ok : Good mint4526 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_725_use_entries (q:=mint4526) (h:=630) (by decide +kernel) Acc.Mint4526.trialOK_here Acc.Mint4526.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint5026Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5026
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_731_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5026
end

/- V14NewAtlasMintL -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_732_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint5026 : Quote := ⟨50,26,18,2029141848108050688,153199464564468180,640,369,60,135975755870056759296⟩
theorem mint5026_ok : Good mint5026 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_732_use_entries (q:=mint5026) (h:=600) (by decide +kernel) Acc.Mint5026.trialOK_here Acc.Mint5026.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- Source module: V14CP94Depot037 -/
@[expose] public section

/- V14NewAtlasTierHigh -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofCove0 : Clear 15825 16450 76 91 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove1 : Clear 16450 18200 76 91 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove2 : Clear 18200 21700 76 91 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove3 : Clear 15825 16575 92 99 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove4 : Clear 16575 18325 92 99 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove5 : Clear 18325 21700 92 99 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove6 : Clear 15825 16200 100 103 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove7 : Clear 16200 17075 100 103 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove8 : Clear 17075 18700 100 103 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove9 : Clear 18700 21700 100 103 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove10 : Clear 15825 15950 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove11 : Clear 15950 16200 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove12 : Clear 16200 16825 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove13 : Clear 16825 17950 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove14 : Clear 17950 19825 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove15 : Clear 19825 21700 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove0 : Clear 15825 21700 76 105 24 24 940 :=
  (offset_split 91 (radius_split 16450 p94_733_proofCove0 (radius_split 18200 p94_733_proofCove1 p94_733_proofCove2)) (offset_split 99 (radius_split 16575 p94_733_proofCove3 (radius_split 18325 p94_733_proofCove4 p94_733_proofCove5)) (offset_split 103 (radius_split 16200 p94_733_proofCove6 (radius_split 17075 p94_733_proofCove7 (radius_split 18700 p94_733_proofCove8 p94_733_proofCove9))) (radius_split 15950 p94_733_proofCove10 (radius_split 16200 p94_733_proofCove11 (radius_split 16825 p94_733_proofCove12 (radius_split 17950 p94_733_proofCove13 (radius_split 19825 p94_733_proofCove14 p94_733_proofCove15))))))))

private theorem p94_733_proofCove16 : Clear 16150 16525 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove17 : Clear 16525 17150 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove18 : Clear 17150 18275 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove19 : Clear 18275 20275 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove20 : Clear 20275 21700 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove21 : Clear 16150 16900 107 109 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove22 : Clear 16900 18275 107 109 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove23 : Clear 18275 20775 107 109 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove24 : Clear 20775 21700 107 109 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove25 : Clear 16150 16525 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove26 : Clear 16525 17150 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove27 : Clear 17150 18150 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove28 : Clear 18150 19775 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove29 : Clear 19775 21700 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove30 : Clear 16150 17025 112 117 24 24 940 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove31 : Clear 17025 18775 112 117 24 24 940 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove32 : Clear 18775 21700 112 117 24 24 940 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove33 : Clear 16150 18275 118 125 24 24 940 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove34 : Clear 18275 21700 118 125 24 24 940 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove1 : Clear 16150 21700 106 125 24 24 940 :=
  (offset_split 106 (radius_split 16525 p94_733_proofCove16 (radius_split 17150 p94_733_proofCove17 (radius_split 18275 p94_733_proofCove18 (radius_split 20275 p94_733_proofCove19 p94_733_proofCove20)))) (offset_split 109 (radius_split 16900 p94_733_proofCove21 (radius_split 18275 p94_733_proofCove22 (radius_split 20775 p94_733_proofCove23 p94_733_proofCove24))) (offset_split 111 (radius_split 16525 p94_733_proofCove25 (radius_split 17150 p94_733_proofCove26 (radius_split 18150 p94_733_proofCove27 (radius_split 19775 p94_733_proofCove28 p94_733_proofCove29)))) (offset_split 117 (radius_split 17025 p94_733_proofCove30 (radius_split 18775 p94_733_proofCove31 p94_733_proofCove32)) (radius_split 18275 p94_733_proofCove33 p94_733_proofCove34)))))

private theorem p94_733_proofCove35 : Clear 16650 18650 126 137 24 24 940 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove36 : Clear 18650 21700 126 137 24 24 940 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove37 : Clear 16650 18275 138 151 24 24 940 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove38 : Clear 18275 21700 138 151 24 24 940 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove2 : Clear 16650 21700 126 151 24 24 940 :=
  (offset_split 137 (radius_split 18650 p94_733_proofCove35 p94_733_proofCove36) (radius_split 18275 p94_733_proofCove37 p94_733_proofCove38))

private theorem p94_733_proofCove39 : Clear 17300 18675 152 156 24 24 940 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove40 : Clear 18675 21700 152 156 24 24 940 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove41 : Clear 17300 18675 157 177 24 24 940 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove42 : Clear 18675 21700 157 177 24 24 940 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove43 : Clear 17300 21700 178 191 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove3 : Clear 17300 21700 152 191 24 24 940 :=
  (offset_split 156 (radius_split 18675 p94_733_proofCove39 p94_733_proofCove40) (offset_split 177 (radius_split 18675 p94_733_proofCove41 p94_733_proofCove42) p94_733_proofCove43))

private theorem p94_733_proofCove44 : Clear 18300 19800 192 199 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove45 : Clear 19800 21700 192 199 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove4 : Clear 18300 21700 192 199 24 24 940 :=
  (radius_split 19800 p94_733_proofCove44 p94_733_proofCove45)

private theorem p94_733_proofCove46 : Clear 18500 19875 200 200 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove47 : Clear 19875 21700 200 200 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove48 : Clear 18500 21700 201 208 24 24 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove5 : Clear 18500 21700 200 208 24 24 940 :=
  (offset_split 200 (radius_split 19875 p94_733_proofCove46 p94_733_proofCove47) p94_733_proofCove48)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofCoral0 : Clear 15825 16450 76 88 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral1 : Clear 16450 18450 76 88 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral2 : Clear 18450 21700 76 88 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral3 : Clear 15825 16075 89 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral4 : Clear 16075 16700 89 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral5 : Clear 16700 18450 89 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral6 : Clear 18450 21700 89 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral7 : Clear 15825 16200 98 101 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral8 : Clear 16200 17200 98 101 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral9 : Clear 17200 19575 98 101 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral10 : Clear 19575 21700 98 101 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral11 : Clear 15825 16075 102 103 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral12 : Clear 16075 16700 102 103 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral13 : Clear 16700 18200 102 103 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral14 : Clear 18200 21700 102 103 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral15 : Clear 15825 16075 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral16 : Clear 16075 16575 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral17 : Clear 16575 17700 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral18 : Clear 17700 20200 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral19 : Clear 20200 21700 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral0 : Clear 15825 21700 76 104 23 23 940 :=
  (offset_split 88 (radius_split 16450 p94_733_proofCoral0 (radius_split 18450 p94_733_proofCoral1 p94_733_proofCoral2)) (offset_split 97 (radius_split 16075 p94_733_proofCoral3 (radius_split 16700 p94_733_proofCoral4 (radius_split 18450 p94_733_proofCoral5 p94_733_proofCoral6))) (offset_split 101 (radius_split 16200 p94_733_proofCoral7 (radius_split 17200 p94_733_proofCoral8 (radius_split 19575 p94_733_proofCoral9 p94_733_proofCoral10))) (offset_split 103 (radius_split 16075 p94_733_proofCoral11 (radius_split 16700 p94_733_proofCoral12 (radius_split 18200 p94_733_proofCoral13 p94_733_proofCoral14))) (radius_split 16075 p94_733_proofCoral15 (radius_split 16575 p94_733_proofCoral16 (radius_split 17700 p94_733_proofCoral17 (radius_split 20200 p94_733_proofCoral18 p94_733_proofCoral19))))))))

private theorem p94_733_proofCoral20 : Clear 16125 16500 105 105 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral21 : Clear 16500 17250 105 105 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral22 : Clear 17250 18875 105 105 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral23 : Clear 18875 21700 105 105 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral24 : Clear 16125 16250 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral25 : Clear 16250 16500 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral26 : Clear 16500 17000 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral27 : Clear 17000 18000 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral28 : Clear 18000 20125 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral29 : Clear 20125 21700 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral30 : Clear 16125 17125 107 108 23 23 940 :=
  cover mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral31 : Clear 17125 19250 107 108 23 23 940 :=
  cover mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral32 : Clear 19250 21700 107 108 23 23 940 :=
  cover mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral33 : Clear 16125 16875 109 111 23 23 940 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral34 : Clear 16875 18625 109 111 23 23 940 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral35 : Clear 18625 21700 109 111 23 23 940 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral36 : Clear 16125 16375 112 114 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral37 : Clear 16375 17000 112 114 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral38 : Clear 17000 18625 112 114 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral39 : Clear 18625 21700 112 114 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral40 : Clear 16125 17625 115 117 23 23 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral41 : Clear 17625 21700 115 117 23 23 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral42 : Clear 16125 17250 118 125 23 23 940 :=
  cover mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral43 : Clear 17250 20125 118 125 23 23 940 :=
  cover mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral44 : Clear 20125 21700 118 125 23 23 940 :=
  cover mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral1 : Clear 16125 21700 105 125 23 23 940 :=
  (offset_split 105 (radius_split 16500 p94_733_proofCoral20 (radius_split 17250 p94_733_proofCoral21 (radius_split 18875 p94_733_proofCoral22 p94_733_proofCoral23))) (offset_split 106 (radius_split 16250 p94_733_proofCoral24 (radius_split 16500 p94_733_proofCoral25 (radius_split 17000 p94_733_proofCoral26 (radius_split 18000 p94_733_proofCoral27 (radius_split 20125 p94_733_proofCoral28 p94_733_proofCoral29))))) (offset_split 108 (radius_split 17125 p94_733_proofCoral30 (radius_split 19250 p94_733_proofCoral31 p94_733_proofCoral32)) (offset_split 111 (radius_split 16875 p94_733_proofCoral33 (radius_split 18625 p94_733_proofCoral34 p94_733_proofCoral35)) (offset_split 114 (radius_split 16375 p94_733_proofCoral36 (radius_split 17000 p94_733_proofCoral37 (radius_split 18625 p94_733_proofCoral38 p94_733_proofCoral39))) (offset_split 117 (radius_split 17625 p94_733_proofCoral40 p94_733_proofCoral41) (radius_split 17250 p94_733_proofCoral42 (radius_split 20125 p94_733_proofCoral43 p94_733_proofCoral44))))))))

private theorem p94_733_proofCoral45 : Clear 16650 18400 126 136 23 23 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral46 : Clear 18400 21700 126 136 23 23 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral47 : Clear 16650 18150 137 147 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral48 : Clear 18150 21700 137 147 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral49 : Clear 16650 17150 148 152 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral50 : Clear 17150 18400 148 152 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral51 : Clear 18400 21700 148 152 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral2 : Clear 16650 21700 126 152 23 23 940 :=
  (offset_split 136 (radius_split 18400 p94_733_proofCoral45 p94_733_proofCoral46) (offset_split 147 (radius_split 18150 p94_733_proofCoral47 p94_733_proofCoral48) (radius_split 17150 p94_733_proofCoral49 (radius_split 18400 p94_733_proofCoral50 p94_733_proofCoral51))))

private theorem p94_733_proofCoral52 : Clear 17325 18825 153 153 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral53 : Clear 18825 21700 153 153 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral54 : Clear 17325 18825 154 173 23 23 940 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral55 : Clear 18825 21700 154 173 23 23 940 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral56 : Clear 17325 17825 174 191 23 23 940 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral57 : Clear 17825 18950 174 191 23 23 940 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral58 : Clear 18950 21700 174 191 23 23 940 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral3 : Clear 17325 21700 153 191 23 23 940 :=
  (offset_split 153 (radius_split 18825 p94_733_proofCoral52 p94_733_proofCoral53) (offset_split 173 (radius_split 18825 p94_733_proofCoral54 p94_733_proofCoral55) (radius_split 17825 p94_733_proofCoral56 (radius_split 18950 p94_733_proofCoral57 p94_733_proofCoral58))))

private theorem p94_733_proofCoral59 : Clear 18300 19300 192 204 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral60 : Clear 19300 21700 192 204 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral61 : Clear 18300 19300 205 207 23 23 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral62 : Clear 19300 21050 205 207 23 23 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral63 : Clear 21050 21700 205 207 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral4 : Clear 18300 21700 192 207 23 23 940 :=
  (offset_split 204 (radius_split 19300 p94_733_proofCoral59 p94_733_proofCoral60) (radius_split 19300 p94_733_proofCoral61 (radius_split 21050 p94_733_proofCoral62 p94_733_proofCoral63)))

private theorem p94_733_proofCoral64 : Clear 18700 19575 208 208 23 23 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral65 : Clear 19575 21075 208 208 23 23 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral66 : Clear 21075 21700 208 208 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral5 : Clear 18700 21700 208 208 23 23 940 :=
  (radius_split 19575 p94_733_proofCoral64 (radius_split 21075 p94_733_proofCoral65 p94_733_proofCoral66))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofPearl0 : Clear 15825 16700 76 91 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl1 : Clear 16700 19325 76 91 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl2 : Clear 19325 21700 76 91 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl3 : Clear 15825 16700 92 100 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl4 : Clear 16700 18950 92 100 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl5 : Clear 18950 21700 92 100 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl6 : Clear 15825 16700 101 104 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl7 : Clear 16700 18700 101 104 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl8 : Clear 18700 21700 101 104 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl0 : Clear 15825 21700 76 104 25 26 920 :=
  (offset_split 91 (radius_split 16700 p94_733_proofPearl0 (radius_split 19325 p94_733_proofPearl1 p94_733_proofPearl2)) (offset_split 100 (radius_split 16700 p94_733_proofPearl3 (radius_split 18950 p94_733_proofPearl4 p94_733_proofPearl5)) (radius_split 16700 p94_733_proofPearl6 (radius_split 18700 p94_733_proofPearl7 p94_733_proofPearl8))))

private theorem p94_733_proofPearl9 : Clear 16125 16625 105 111 25 26 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl10 : Clear 16625 17625 105 111 25 26 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl11 : Clear 17625 19375 105 111 25 26 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl12 : Clear 19375 21700 105 111 25 26 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl13 : Clear 16125 18000 112 121 25 26 920 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl14 : Clear 18000 21700 112 121 25 26 920 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl15 : Clear 16125 21700 122 125 25 26 920 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl1 : Clear 16125 21700 105 125 25 26 920 :=
  (offset_split 111 (radius_split 16625 p94_733_proofPearl9 (radius_split 17625 p94_733_proofPearl10 (radius_split 19375 p94_733_proofPearl11 p94_733_proofPearl12))) (offset_split 121 (radius_split 18000 p94_733_proofPearl13 p94_733_proofPearl14) p94_733_proofPearl15))

private theorem p94_733_proofPearl16 : Clear 16650 21700 126 138 25 26 920 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl17 : Clear 16650 21700 139 151 25 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl2 : Clear 16650 21700 126 151 25 26 920 :=
  (offset_split 138 p94_733_proofPearl16 p94_733_proofPearl17)

private theorem p94_733_proofPearl18 : Clear 17300 21700 152 158 25 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl19 : Clear 17300 21700 159 180 25 26 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl20 : Clear 17300 21700 181 191 25 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl3 : Clear 17300 21700 152 191 25 26 920 :=
  (offset_split 158 p94_733_proofPearl18 (offset_split 180 p94_733_proofPearl19 p94_733_proofPearl20))

private theorem p94_733_proofPearl21 : Clear 18300 19800 192 208 25 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl22 : Clear 19800 21700 192 208 25 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl4 : Clear 18300 21700 192 208 25 26 920 :=
  (radius_split 19800 p94_733_proofPearl21 p94_733_proofPearl22)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofHilltop0 : Clear 17825 18825 76 88 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop1 : Clear 18825 21700 76 88 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop2 : Clear 17825 19075 89 95 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop3 : Clear 19075 21700 89 95 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop4 : Clear 17825 19200 96 98 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop5 : Clear 19200 21700 96 98 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop6 : Clear 17825 18325 99 101 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop7 : Clear 18325 19575 99 101 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop8 : Clear 19575 21700 99 101 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop9 : Clear 17825 17950 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop10 : Clear 17950 18200 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop11 : Clear 18200 18825 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop12 : Clear 18825 20200 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop13 : Clear 20200 21700 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop0 : Clear 17825 21700 76 103 23 23 920 :=
  (offset_split 88 (radius_split 18825 p94_733_proofHilltop0 p94_733_proofHilltop1) (offset_split 95 (radius_split 19075 p94_733_proofHilltop2 p94_733_proofHilltop3) (offset_split 98 (radius_split 19200 p94_733_proofHilltop4 p94_733_proofHilltop5) (offset_split 101 (radius_split 18325 p94_733_proofHilltop6 (radius_split 19575 p94_733_proofHilltop7 p94_733_proofHilltop8)) (radius_split 17950 p94_733_proofHilltop9 (radius_split 18200 p94_733_proofHilltop10 (radius_split 18825 p94_733_proofHilltop11 (radius_split 20200 p94_733_proofHilltop12 p94_733_proofHilltop13))))))))

private theorem p94_733_proofHilltop14 : Clear 18100 18475 104 104 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop15 : Clear 18475 19350 104 104 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop16 : Clear 19350 21225 104 104 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop17 : Clear 21225 21700 104 104 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop18 : Clear 18100 19100 105 108 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop19 : Clear 19100 20975 105 108 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop20 : Clear 20975 21700 105 108 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop21 : Clear 18100 19350 109 115 23 23 920 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop22 : Clear 19350 21700 109 115 23 23 920 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop23 : Clear 18100 21700 116 119 23 23 920 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop24 : Clear 18100 21700 120 125 23 23 920 :=
  cover mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop1 : Clear 18100 21700 104 125 23 23 920 :=
  (offset_split 104 (radius_split 18475 p94_733_proofHilltop14 (radius_split 19350 p94_733_proofHilltop15 (radius_split 21225 p94_733_proofHilltop16 p94_733_proofHilltop17))) (offset_split 108 (radius_split 19100 p94_733_proofHilltop18 (radius_split 20975 p94_733_proofHilltop19 p94_733_proofHilltop20)) (offset_split 115 (radius_split 19350 p94_733_proofHilltop21 p94_733_proofHilltop22) (offset_split 119 p94_733_proofHilltop23 p94_733_proofHilltop24))))

private theorem p94_733_proofHilltop25 : Clear 18650 21700 126 139 23 23 920 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop26 : Clear 18650 21700 140 151 23 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop2 : Clear 18650 21700 126 151 23 23 920 :=
  (offset_split 139 p94_733_proofHilltop25 p94_733_proofHilltop26)

private theorem p94_733_proofHilltop27 : Clear 19300 21700 152 156 23 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop28 : Clear 19300 21700 157 176 23 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop29 : Clear 19300 21700 177 191 23 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop3 : Clear 19300 21700 152 191 23 23 920 :=
  (offset_split 156 p94_733_proofHilltop27 (offset_split 176 p94_733_proofHilltop28 p94_733_proofHilltop29))

private theorem p94_733_proofHilltop30 : Clear 20300 21700 192 208 23 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop4 : Clear 20300 21700 192 208 23 23 920 :=
  p94_733_proofHilltop30
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofOcean0 : Clear 17825 21700 76 87 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean1 : Clear 17825 19200 88 97 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean2 : Clear 19200 21700 88 97 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean3 : Clear 17825 19075 98 101 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean4 : Clear 19075 21700 98 101 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean5 : Clear 17825 18200 102 104 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean6 : Clear 18200 18950 102 104 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean7 : Clear 18950 20200 102 104 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean8 : Clear 20200 21700 102 104 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean0 : Clear 17825 21700 76 104 24 24 920 :=
  (offset_split 87 p94_733_proofOcean0 (offset_split 97 (radius_split 19200 p94_733_proofOcean1 p94_733_proofOcean2) (offset_split 101 (radius_split 19075 p94_733_proofOcean3 p94_733_proofOcean4) (radius_split 18200 p94_733_proofOcean5 (radius_split 18950 p94_733_proofOcean6 (radius_split 20200 p94_733_proofOcean7 p94_733_proofOcean8))))))

private theorem p94_733_proofOcean9 : Clear 18125 19375 105 107 24 24 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean10 : Clear 19375 21250 105 107 24 24 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean11 : Clear 21250 21700 105 107 24 24 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean12 : Clear 18125 19500 108 111 24 24 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean13 : Clear 19500 21700 108 111 24 24 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean14 : Clear 18125 20000 112 119 24 24 920 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean15 : Clear 20000 21700 112 119 24 24 920 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean16 : Clear 18125 21700 120 125 24 24 920 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean1 : Clear 18125 21700 105 125 24 24 920 :=
  (offset_split 107 (radius_split 19375 p94_733_proofOcean9 (radius_split 21250 p94_733_proofOcean10 p94_733_proofOcean11)) (offset_split 111 (radius_split 19500 p94_733_proofOcean12 p94_733_proofOcean13) (offset_split 119 (radius_split 20000 p94_733_proofOcean14 p94_733_proofOcean15) p94_733_proofOcean16)))

private theorem p94_733_proofOcean17 : Clear 18650 21700 126 139 24 24 920 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean18 : Clear 18650 21700 140 151 24 24 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean2 : Clear 18650 21700 126 151 24 24 920 :=
  (offset_split 139 p94_733_proofOcean17 p94_733_proofOcean18)

private theorem p94_733_proofOcean19 : Clear 19300 21700 152 157 24 24 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean20 : Clear 19300 21700 158 179 24 24 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean21 : Clear 19300 21700 180 191 24 24 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean3 : Clear 19300 21700 152 191 24 24 920 :=
  (offset_split 157 p94_733_proofOcean19 (offset_split 179 p94_733_proofOcean20 p94_733_proofOcean21))

private theorem p94_733_proofOcean22 : Clear 20300 21700 192 201 24 24 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean23 : Clear 20300 21700 202 208 24 24 920 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean4 : Clear 20300 21700 192 208 24 24 920 :=
  (offset_split 201 p94_733_proofOcean22 p94_733_proofOcean23)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofMesa0 : Clear 17825 21700 76 90 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa1 : Clear 17825 21700 91 96 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa2 : Clear 17825 18450 97 104 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa3 : Clear 18450 19700 97 104 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa4 : Clear 19700 21700 97 104 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa0 : Clear 17825 21700 76 104 25 26 900 :=
  (offset_split 90 p94_733_proofMesa0 (offset_split 96 p94_733_proofMesa1 (radius_split 18450 p94_733_proofMesa2 (radius_split 19700 p94_733_proofMesa3 p94_733_proofMesa4))))

private theorem p94_733_proofMesa5 : Clear 18125 21700 105 108 25 26 900 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa6 : Clear 18125 21700 109 113 25 26 900 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa7 : Clear 18125 21700 114 125 25 26 900 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa1 : Clear 18125 21700 105 125 25 26 900 :=
  (offset_split 108 p94_733_proofMesa5 (offset_split 113 p94_733_proofMesa6 p94_733_proofMesa7))

private theorem p94_733_proofMesa8 : Clear 18650 21700 126 146 25 26 900 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa9 : Clear 18650 21700 147 151 25 26 900 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa2 : Clear 18650 21700 126 151 25 26 900 :=
  (offset_split 146 p94_733_proofMesa8 p94_733_proofMesa9)

private theorem p94_733_proofMesa10 : Clear 19300 21700 152 165 25 26 900 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa11 : Clear 19300 21700 166 188 25 26 900 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa12 : Clear 19300 21700 189 191 25 26 900 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa3 : Clear 19300 21700 152 191 25 26 900 :=
  (offset_split 165 p94_733_proofMesa10 (offset_split 188 p94_733_proofMesa11 p94_733_proofMesa12))

private theorem p94_733_proofMesa13 : Clear 20300 21700 192 208 25 26 900 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa4 : Clear 20300 21700 192 208 25 26 900 :=
  p94_733_proofMesa13
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- Source module: V14CP94Depot035 -/
@[expose] public section

/- V14NewAtlasTierLow -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_706_proofPlane0 : Clear 17825 18950 76 88 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane1 : Clear 18950 21700 76 88 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane2 : Clear 17825 18325 89 97 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane3 : Clear 18325 19700 89 97 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane4 : Clear 19700 21700 89 97 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane5 : Clear 17825 18325 98 101 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane6 : Clear 18325 19575 98 101 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane7 : Clear 19575 21700 98 101 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane8 : Clear 17825 18075 102 103 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane9 : Clear 18075 18700 102 103 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane10 : Clear 18700 20075 102 103 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane11 : Clear 20075 21700 102 103 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane12 : Clear 17825 17950 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane13 : Clear 17950 18200 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane14 : Clear 18200 18825 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane15 : Clear 18825 20075 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane16 : Clear 20075 21700 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane0 : Clear 17825 21700 76 104 22 22 920 :=
  (offset_split 88 (radius_split 18950 p94_706_proofPlane0 p94_706_proofPlane1) (offset_split 97 (radius_split 18325 p94_706_proofPlane2 (radius_split 19700 p94_706_proofPlane3 p94_706_proofPlane4)) (offset_split 101 (radius_split 18325 p94_706_proofPlane5 (radius_split 19575 p94_706_proofPlane6 p94_706_proofPlane7)) (offset_split 103 (radius_split 18075 p94_706_proofPlane8 (radius_split 18700 p94_706_proofPlane9 (radius_split 20075 p94_706_proofPlane10 p94_706_proofPlane11))) (radius_split 17950 p94_706_proofPlane12 (radius_split 18200 p94_706_proofPlane13 (radius_split 18825 p94_706_proofPlane14 (radius_split 20075 p94_706_proofPlane15 p94_706_proofPlane16))))))))

private theorem p94_706_proofPlane17 : Clear 18125 18750 105 108 22 22 920 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane18 : Clear 18750 20000 105 108 22 22 920 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane19 : Clear 20000 21700 105 108 22 22 920 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane20 : Clear 18125 19500 109 114 22 22 920 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane21 : Clear 19500 21700 109 114 22 22 920 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane22 : Clear 18125 19375 115 121 22 22 920 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane23 : Clear 19375 21700 115 121 22 22 920 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane24 : Clear 18125 21700 122 125 22 22 920 :=
  cover Risk27.mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane1 : Clear 18125 21700 105 125 22 22 920 :=
  (offset_split 108 (radius_split 18750 p94_706_proofPlane17 (radius_split 20000 p94_706_proofPlane18 p94_706_proofPlane19)) (offset_split 114 (radius_split 19500 p94_706_proofPlane20 p94_706_proofPlane21) (offset_split 121 (radius_split 19375 p94_706_proofPlane22 p94_706_proofPlane23) p94_706_proofPlane24)))

private theorem p94_706_proofPlane25 : Clear 18650 21700 126 136 22 22 920 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane26 : Clear 18650 20400 137 151 22 22 920 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane27 : Clear 20400 21700 137 151 22 22 920 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane2 : Clear 18650 21700 126 151 22 22 920 :=
  (offset_split 136 p94_706_proofPlane25 (radius_split 20400 p94_706_proofPlane26 p94_706_proofPlane27))

private theorem p94_706_proofPlane28 : Clear 19300 21700 152 171 22 22 920 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane29 : Clear 19300 20800 172 191 22 22 920 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane30 : Clear 20800 21700 172 191 22 22 920 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane3 : Clear 19300 21700 152 191 22 22 920 :=
  (offset_split 171 p94_706_proofPlane28 (radius_split 20800 p94_706_proofPlane29 p94_706_proofPlane30))

private theorem p94_706_proofPlane31 : Clear 20300 21425 192 208 22 22 920 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane32 : Clear 21425 21700 192 208 22 22 920 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane4 : Clear 20300 21700 192 208 22 22 920 :=
  (radius_split 21425 p94_706_proofPlane31 p94_706_proofPlane32)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_706_proofRiver0 : Clear 16825 18075 76 89 22 22 940 :=
  cover Risk27.mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver1 : Clear 18075 21700 76 89 22 22 940 :=
  cover Risk27.mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver2 : Clear 16825 17450 90 98 22 22 940 :=
  cover Risk27.mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver3 : Clear 17450 18950 90 98 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver4 : Clear 18950 21700 90 98 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver5 : Clear 16825 17450 99 102 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver6 : Clear 17450 19075 99 102 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver7 : Clear 19075 21700 99 102 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver8 : Clear 16825 17450 103 104 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver9 : Clear 17450 18825 103 104 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver10 : Clear 18825 21700 103 104 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver0 : Clear 16825 21700 76 104 22 22 940 :=
  (offset_split 89 (radius_split 18075 p94_706_proofRiver0 p94_706_proofRiver1) (offset_split 98 (radius_split 17450 p94_706_proofRiver2 (radius_split 18950 p94_706_proofRiver3 p94_706_proofRiver4)) (offset_split 102 (radius_split 17450 p94_706_proofRiver5 (radius_split 19075 p94_706_proofRiver6 p94_706_proofRiver7)) (radius_split 17450 p94_706_proofRiver8 (radius_split 18825 p94_706_proofRiver9 p94_706_proofRiver10)))))

private theorem p94_706_proofRiver11 : Clear 17125 17500 105 106 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver12 : Clear 17500 18250 105 106 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver13 : Clear 18250 20000 105 106 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver14 : Clear 20000 21700 105 106 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver15 : Clear 17125 18500 107 108 22 22 940 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver16 : Clear 18500 21700 107 108 22 22 940 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver17 : Clear 17125 17750 109 113 22 22 940 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver18 : Clear 17750 19125 109 113 22 22 940 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver19 : Clear 19125 21700 109 113 22 22 940 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver20 : Clear 17125 18500 114 118 22 22 940 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver21 : Clear 18500 21700 114 118 22 22 940 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver22 : Clear 17125 18875 119 125 22 22 940 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver23 : Clear 18875 21700 119 125 22 22 940 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver1 : Clear 17125 21700 105 125 22 22 940 :=
  (offset_split 106 (radius_split 17500 p94_706_proofRiver11 (radius_split 18250 p94_706_proofRiver12 (radius_split 20000 p94_706_proofRiver13 p94_706_proofRiver14))) (offset_split 108 (radius_split 18500 p94_706_proofRiver15 p94_706_proofRiver16) (offset_split 113 (radius_split 17750 p94_706_proofRiver17 (radius_split 19125 p94_706_proofRiver18 p94_706_proofRiver19)) (offset_split 118 (radius_split 18500 p94_706_proofRiver20 p94_706_proofRiver21) (radius_split 18875 p94_706_proofRiver22 p94_706_proofRiver23)))))

private theorem p94_706_proofRiver24 : Clear 17650 19025 126 137 22 22 940 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver25 : Clear 19025 21700 126 137 22 22 940 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver26 : Clear 17650 18150 138 151 22 22 940 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver27 : Clear 18150 19400 138 151 22 22 940 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver28 : Clear 19400 21700 138 151 22 22 940 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver2 : Clear 17650 21700 126 151 22 22 940 :=
  (offset_split 137 (radius_split 19025 p94_706_proofRiver24 p94_706_proofRiver25) (radius_split 18150 p94_706_proofRiver26 (radius_split 19400 p94_706_proofRiver27 p94_706_proofRiver28)))

private theorem p94_706_proofRiver29 : Clear 18300 19925 152 171 22 22 940 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver30 : Clear 19925 21700 152 171 22 22 940 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver31 : Clear 18300 21700 172 185 22 22 940 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver32 : Clear 18300 21700 186 191 22 22 940 :=
  cover Risk27.mint8322_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver3 : Clear 18300 21700 152 191 22 22 940 :=
  (offset_split 171 (radius_split 19925 p94_706_proofRiver29 p94_706_proofRiver30) (offset_split 185 p94_706_proofRiver31 p94_706_proofRiver32))

private theorem p94_706_proofRiver33 : Clear 19300 21700 192 204 22 22 940 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver34 : Clear 19300 21700 205 208 22 22 940 :=
  cover Risk27.mint9222_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver4 : Clear 19300 21700 192 208 22 22 940 :=
  (offset_split 204 p94_706_proofRiver33 p94_706_proofRiver34)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_706_proofPeak0 : Clear 15825 17200 76 88 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak1 : Clear 17200 21700 76 88 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak2 : Clear 15825 16700 89 97 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak3 : Clear 16700 19075 89 97 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak4 : Clear 19075 21700 89 97 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak5 : Clear 15825 16450 98 102 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak6 : Clear 16450 17950 98 102 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak7 : Clear 17950 21700 98 102 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak8 : Clear 15825 16575 103 104 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak9 : Clear 16575 18325 103 104 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak10 : Clear 18325 21700 103 104 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak11 : Clear 15825 16075 105 106 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak12 : Clear 16075 16575 105 106 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak13 : Clear 16575 17825 105 106 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak14 : Clear 17825 20700 105 106 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak15 : Clear 20700 21700 105 106 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak16 : Clear 15825 15950 107 107 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak17 : Clear 15950 16200 107 107 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak18 : Clear 16200 16825 107 107 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak19 : Clear 16825 18200 107 107 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak20 : Clear 18200 21575 107 107 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak21 : Clear 21575 21700 107 107 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak0 : Clear 15825 21700 76 107 22 22 960 :=
  (offset_split 88 (radius_split 17200 p94_706_proofPeak0 p94_706_proofPeak1) (offset_split 97 (radius_split 16700 p94_706_proofPeak2 (radius_split 19075 p94_706_proofPeak3 p94_706_proofPeak4)) (offset_split 102 (radius_split 16450 p94_706_proofPeak5 (radius_split 17950 p94_706_proofPeak6 p94_706_proofPeak7)) (offset_split 104 (radius_split 16575 p94_706_proofPeak8 (radius_split 18325 p94_706_proofPeak9 p94_706_proofPeak10)) (offset_split 106 (radius_split 16075 p94_706_proofPeak11 (radius_split 16575 p94_706_proofPeak12 (radius_split 17825 p94_706_proofPeak13 (radius_split 20700 p94_706_proofPeak14 p94_706_proofPeak15)))) (radius_split 15950 p94_706_proofPeak16 (radius_split 16200 p94_706_proofPeak17 (radius_split 16825 p94_706_proofPeak18 (radius_split 18200 p94_706_proofPeak19 (radius_split 21575 p94_706_proofPeak20 p94_706_proofPeak21))))))))))

private theorem p94_706_proofPeak22 : Clear 16200 16575 108 108 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak23 : Clear 16575 17450 108 108 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak24 : Clear 17450 19325 108 108 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak25 : Clear 19325 21700 108 108 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak26 : Clear 16200 16450 109 111 22 22 960 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak27 : Clear 16450 17075 109 111 22 22 960 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak28 : Clear 17075 18575 109 111 22 22 960 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak29 : Clear 18575 21700 109 111 22 22 960 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak30 : Clear 16200 17825 112 113 22 22 960 :=
  cover Risk27.mint5022_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak31 : Clear 17825 21700 112 113 22 22 960 :=
  cover Risk27.mint5022_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak32 : Clear 16200 16950 114 117 22 22 960 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak33 : Clear 16950 18700 114 117 22 22 960 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak34 : Clear 18700 21700 114 117 22 22 960 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak35 : Clear 16200 16700 118 125 22 22 960 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak36 : Clear 16700 17825 118 125 22 22 960 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak37 : Clear 17825 20200 118 125 22 22 960 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak38 : Clear 20200 21700 118 125 22 22 960 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak1 : Clear 16200 21700 108 125 22 22 960 :=
  (offset_split 108 (radius_split 16575 p94_706_proofPeak22 (radius_split 17450 p94_706_proofPeak23 (radius_split 19325 p94_706_proofPeak24 p94_706_proofPeak25))) (offset_split 111 (radius_split 16450 p94_706_proofPeak26 (radius_split 17075 p94_706_proofPeak27 (radius_split 18575 p94_706_proofPeak28 p94_706_proofPeak29))) (offset_split 113 (radius_split 17825 p94_706_proofPeak30 p94_706_proofPeak31) (offset_split 117 (radius_split 16950 p94_706_proofPeak32 (radius_split 18700 p94_706_proofPeak33 p94_706_proofPeak34)) (radius_split 16700 p94_706_proofPeak35 (radius_split 17825 p94_706_proofPeak36 (radius_split 20200 p94_706_proofPeak37 p94_706_proofPeak38)))))))

private theorem p94_706_proofPeak39 : Clear 16650 18400 126 134 22 22 960 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak40 : Clear 18400 21700 126 134 22 22 960 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak41 : Clear 16650 16900 135 148 22 22 960 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak42 : Clear 16900 17400 135 148 22 22 960 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak43 : Clear 17400 18650 135 148 22 22 960 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak44 : Clear 18650 21700 135 148 22 22 960 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak45 : Clear 16650 21700 149 151 22 22 960 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak2 : Clear 16650 21700 126 151 22 22 960 :=
  (offset_split 134 (radius_split 18400 p94_706_proofPeak39 p94_706_proofPeak40) (offset_split 148 (radius_split 16900 p94_706_proofPeak41 (radius_split 17400 p94_706_proofPeak42 (radius_split 18650 p94_706_proofPeak43 p94_706_proofPeak44))) p94_706_proofPeak45))

private theorem p94_706_proofPeak46 : Clear 17300 18675 152 169 22 22 960 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak47 : Clear 18675 21700 152 169 22 22 960 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak48 : Clear 17300 18800 170 185 22 22 960 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak49 : Clear 18800 21700 170 185 22 22 960 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak50 : Clear 17300 21700 186 191 22 22 960 :=
  cover Risk27.mint8322_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak3 : Clear 17300 21700 152 191 22 22 960 :=
  (offset_split 169 (radius_split 18675 p94_706_proofPeak46 p94_706_proofPeak47) (offset_split 185 (radius_split 18800 p94_706_proofPeak48 p94_706_proofPeak49) p94_706_proofPeak50))

private theorem p94_706_proofPeak51 : Clear 18300 19800 192 203 22 22 960 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak52 : Clear 19800 21700 192 203 22 22 960 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak53 : Clear 18300 21700 204 208 22 22 960 :=
  cover Risk27.mint9022_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak4 : Clear 18300 21700 192 208 22 22 960 :=
  (offset_split 203 (radius_split 19800 p94_706_proofPeak51 p94_706_proofPeak52) p94_706_proofPeak53)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
end

/- Source module: V14CP94Depot038 -/
@[expose] public section

/- V14NewAtlasTierResult -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 70000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k b : ℕ} {r a q u m L β ξ c y v : ℝ}

namespace Tight.Short


private theorem p94_734_cutHilltop (hp : p.σ=5) (hs : 22 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 920 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 23 ≤ k) (hk : k ≤ 23) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 15500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 17825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h103 : i-j ≤ 103
  · exact tierHilltop0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierHilltop1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierHilltop2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierHilltop3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierHilltop4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutOcean (hp : p.σ=5) (hs : 22 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 920 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 24 ≤ k) (hk : k ≤ 24) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 15500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 17825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact tierOcean0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierOcean1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierOcean2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierOcean3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierOcean4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutMesa (hp : p.σ=5) (hs : 22 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 900 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 25 ≤ k) (hk : k ≤ 26) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 15500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 17825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact tierMesa0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierMesa1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierMesa2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierMesa3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierMesa4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutCoral (hp : p.σ=5) (hs : 14 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 940 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 23 ≤ k) (hk : k ≤ 23) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 13500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 15825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact tierCoral0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierCoral1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h152 : i-j ≤ 152
  · exact tierCoral2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierCoral3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h207 : i-j ≤ 207
  · exact tierCoral4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierCoral5 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutCove (hp : p.σ=5) (hs : 14 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 940 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 24 ≤ k) (hk : k ≤ 24) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 13500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 15825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h105 : i-j ≤ 105
  · exact tierCove0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierCove1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierCove2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierCove3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h199 : i-j ≤ 199
  · exact tierCove4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierCove5 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutPearl (hp : p.σ=5) (hs : 14 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 920 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 25 ≤ k) (hk : k ≤ 26) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 13500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 15825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact tierPearl0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierPearl1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierPearl2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierPearl3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierPearl4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutPlane (hp : p.σ=5) (hs : 22 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 920 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 22 ≤ k) (hk : k ≤ 22) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 15500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 17825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact Gain.Second.Rebate.tierPlane0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact Gain.Second.Rebate.tierPlane1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact Gain.Second.Rebate.tierPlane2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact Gain.Second.Rebate.tierPlane3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact Gain.Second.Rebate.tierPlane4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutRiver (hp : p.σ=5) (hs : 18 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 940 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 22 ≤ k) (hk : k ≤ 22) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 14500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 16825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact Gain.Second.Rebate.tierRiver0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact Gain.Second.Rebate.tierRiver1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact Gain.Second.Rebate.tierRiver2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact Gain.Second.Rebate.tierRiver3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact Gain.Second.Rebate.tierRiver4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutPeak (hp : p.σ=5) (hs : 14 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 960 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 22 ≤ k) (hk : k ≤ 22) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 13500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 15825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h107 : i-j ≤ 107
  · exact Gain.Second.Rebate.tierPeak0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact Gain.Second.Rebate.tierPeak1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact Gain.Second.Rebate.tierPeak2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact Gain.Second.Rebate.tierPeak3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact Gain.Second.Rebate.tierPeak4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

theorem outer_tier (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : Guard14.Tier s m) (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p true s i j k m L β ξ c y v) : k < 22 := by
  by_cases ht : 26 ≤ s
  · exact outer_26 hp hr ht hl hj hk hn
  by_contra! hv
  have hij : j ≤ i := by omega
  have hu : j ≤ 217 := by
    have he := hn.early (by omega)
    unfold node at he
    have hx : (j:ℝ) < 218 := by linarith only [he]
    have hy : j < 218 := by exact_mod_cast hx
    omega
  have he := Gain.Second.Risk27.offset_le hn.gate hij hv
  have hh : i-j ≤ 208 := by
    have hu' := Calc.Ray.length_limit hp hr hn
    unfold lengthMilli at hu'
    split_ifs at hu' <;> omega
  have hi : i < j+225 := by omega
  have hR : Gain.Rapid.radius s j ≤ 21700 := by unfold Gain.Rapid.radius;omega

  obtain ⟨hs1,hM,hm,hz,ht'⟩ := Guard14.angle14 hp hr hs (by omega) hl hj hk hn
  by_cases hb : 22 ≤ s
  · by_cases h : k ≤ 22
    · exact p94_734_cutPlane hp hb hl hj he hh (hm (by omega)) hR hv h hn
    by_cases hh' : k ≤ 23
    · exact p94_734_cutHilltop hp hb hl hj he hh (hm (by omega)) hR (by omega) hh' hn
    by_cases hh'' : k ≤ 24
    · exact p94_734_cutOcean hp hb hl hj he hh (hm hh'') hR (by omega) hh'' hn
    exact p94_734_cutMesa hp hb hl hj he hh hM hR (by omega) (by omega) hn
  obtain ⟨hl',hm'⟩ := hz (by omega)
  by_cases h : k ≤ 22
  · by_cases h₁ : 18 ≤ s
    · exact p94_734_cutRiver hp h₁ hl hj he hh (hm' (by omega)) hR hv h hn
    exact p94_734_cutPeak hp hs1 hl hj he hh (ht' (by omega) h) hR hv h hn
  by_cases hh' : k ≤ 23
  · exact p94_734_cutCoral hp hs1 hl hj he hh (hm' (by omega)) hR (by omega) hh' hn
  by_cases hh'' : k ≤ 24
  · exact p94_734_cutCove hp hs1 hl hj he hh (hm' hh'') hR (by omega) hh'' hn
  exact p94_734_cutPearl hp hs1 hl hj he hh hl' hR (by omega) (by omega) hn

end Tight.Short

namespace Screen
def EarlyBand (s b : ℕ) : Prop :=
  (b = 5 ∧ s < 22) ∨ (b = 7 ∧ s < 18) ∨ (b = 10 ∧ s < 14)

theorem early_band (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    EarlyBand s b := by
  have hs := narrow hp hg hn
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  obtain ⟨_,hj,hl,_,hk⟩ := firstOK_true hg
  have h : ¬ Tight.Guard14.Tier s ((width b:ℝ)/40) :=
    fun hw => not_lt.mpr (above hp hg hn) (Tight.Short.outer_tier hp (pack hg.2.1) hw hl hj hk hh)
  have hb := hg.2.1
  simp only [bands,if_pos (show s < 40 by omega),List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl <;> norm_num [Tight.Guard14.Tier,width,EarlyBand] at h ⊢ <;> omega

def Early (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_early (hp : p.σ=5) : Remaining p true ↔ Early p := by
  rw [remaining_iff_initial hp]
  constructor
  · exact fun h s b i j k _ => h ⟨s.val,by omega⟩ b i j k
  intro h s b i j k hg hn
  have hb := early_band hp hg hn
  have hs : s.val < 22 := by unfold EarlyBand at hb;omega
  exact h ⟨s.val,hs⟩ b i j k hb hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighNextDebit -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s j t : ℕ} {m L β ξ c y : ℝ}


theorem full_bill (hp : p.σ=5) (hs : 40 ≤ s) (hc : RowCode s m L β ξ c)
    (ht : Check s t j) (hy : 0.04*(pt t)^2 ≤ y) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c <
      coneMean p (centerLo s+node j) y := by
  have hv : b0 (pt (start s+250)) (pt (trialQ j)) 0=pt (trialV s j 0) := by
    unfold b0 pt start trialQ trialV
    rw [Nat.sub_zero]
    push_cast
    ring
  have hq : pt (trialQ j) = node j + 0.025 := by
    unfold pt trialQ node
    push_cast
    ring
  have h := strong_bill hp ht hv (by norm_num : (0.46:ℝ) ∈ Icc (0:ℝ) 0.46)
  rw [pt_length,pt_high,pt_start,hq,add_sub_cancel_right] at h
  have hx := h.trans_le (floor_cost hp le_rfl (by unfold pt; positivity) hy)
  cases hc <;> first | omega | exact hx

theorem full_early_upper (hp : p.σ=5) (hs : 40 ≤ s) (hc : RowCode s m L β ξ c)
    (ht : Early s j) (hy : 0.04*(pt 7100)^2 ≤ y) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c <
      coneMean p (centerLo s+node j) y := by
  have hv : b0 (pt (start s+250)) (pt (trialQ j)) 0=pt (trialV s j 0) := by
    unfold b0 pt start trialQ trialV
    rw [Nat.sub_zero]
    push_cast
    ring
  have hq : pt (trialQ j) = node j + 0.025 := by
    unfold pt trialQ node
    push_cast
    ring
  have h := basic_bill hp ht hv
  rw [pt_length,pt_high,pt_start,hq,add_sub_cancel_right] at h
  have hx := h.trans_le (floor_cost hp le_rfl (by unfold pt; positivity) hy)
  cases hc <;> first | omega | exact hx

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Calc.Ray.Late
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k l u h B z t d g : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem exclude_all_late_early (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (ht : Calc.Ray.Late.Early s j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough 7100 z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt 7100)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (full_early_upper hp (by omega) hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := full_early_upper hp (by omega) hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

theorem exclude_all_late (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (ht : Check s t j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough t z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt t)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (full_bill hp (by omega) hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := full_bill hp (by omega) hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- V14NewRapidHighNextStrip81 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Strip81 (s : Nat) := Range (Early s) 101 123

private theorem p94_736_line80_101 : Range (Early 80) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line80_107 : Range (Early 80) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line80_113 : Range (Early 80) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line80_119 : Range (Early 80) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_pass80 : Strip81 80 := (appendRange (appendRange p94_736_line80_101 p94_736_line80_107) (appendRange p94_736_line80_113 p94_736_line80_119))

private theorem p94_736_line81_101 : Range (Early 81) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line81_107 : Range (Early 81) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line81_113 : Range (Early 81) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line81_119 : Range (Early 81) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_pass81 : Strip81 81 := (appendRange (appendRange p94_736_line81_101 p94_736_line81_107) (appendRange p94_736_line81_113 p94_736_line81_119))

private theorem p94_736_line82_101 : Range (Early 82) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line82_107 : Range (Early 82) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line82_113 : Range (Early 82) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line82_119 : Range (Early 82) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_pass82 : Strip81 82 := (appendRange (appendRange p94_736_line82_101 p94_736_line82_107) (appendRange p94_736_line82_113 p94_736_line82_119))

private theorem p94_736_line83_101 : Range (Early 83) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line83_107 : Range (Early 83) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line83_113 : Range (Early 83) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line83_119 : Range (Early 83) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_pass83 : Strip81 83 := (appendRange (appendRange p94_736_line83_101 p94_736_line83_107) (appendRange p94_736_line83_113 p94_736_line83_119))

private theorem p94_736_line84_101 : Range (Early 84) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line84_107 : Range (Early 84) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line84_113 : Range (Early 84) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line84_119 : Range (Early 84) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_pass84 : Strip81 84 := (appendRange (appendRange p94_736_line84_101 p94_736_line84_107) (appendRange p94_736_line84_113 p94_736_line84_119))

private theorem p94_736_line85_101 : Range (Early 85) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line85_107 : Range (Early 85) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line85_113 : Range (Early 85) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line85_119 : Range (Early 85) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_pass85 : Strip81 85 := (appendRange (appendRange p94_736_line85_101 p94_736_line85_107) (appendRange p94_736_line85_113 p94_736_line85_119))

private theorem p94_736_line86_101 : Range (Early 86) 101 107 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line86_107 : Range (Early 86) 107 113 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line86_113 : Range (Early 86) 113 119 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_line86_119 : Range (Early 86) 119 123 := Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late.early (by decide +kernel)
private theorem p94_736_pass86 : Strip81 86 := (appendRange (appendRange p94_736_line86_101 p94_736_line86_107) (appendRange p94_736_line86_113 p94_736_line86_119))

theorem certStrip81 : Range Strip81 80 87 := by
  intro s hs hu
  by_cases h80 : s=80
  · subst s; exact p94_736_pass80
  by_cases h81 : s=81
  · subst s; exact p94_736_pass81
  by_cases h82 : s=82
  · subst s; exact p94_736_pass82
  by_cases h83 : s=83
  · subst s; exact p94_736_pass83
  by_cases h84 : s=84
  · subst s; exact p94_736_pass84
  by_cases h85 : s=85
  · subst s; exact p94_736_pass85
  have h : s=86 := by omega
  subst s; exact p94_736_pass86

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextStrip82 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Strip82 (s : Nat) := Range (Check s 7000) 123 173

private theorem p94_737_line80_123 : Range (Check 80 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line80_129 : Range (Check 80 7000) 129 135 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line80_135 : Range (Check 80 7000) 135 141 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line80_141 : Range (Check 80 7000) 141 147 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line80_147 : Range (Check 80 7000) 147 153 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line80_153 : Range (Check 80 7000) 153 159 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line80_159 : Range (Check 80 7000) 159 165 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line80_165 : Range (Check 80 7000) 165 171 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line80_171 : Range (Check 80 7000) 171 173 := BW.Ray.check (by decide +kernel)
private theorem p94_737_pass80 : Strip82 80 := (appendRange (appendRange (appendRange p94_737_line80_123 p94_737_line80_129) (appendRange p94_737_line80_135 p94_737_line80_141)) (appendRange (appendRange p94_737_line80_147 p94_737_line80_153) (appendRange p94_737_line80_159 (appendRange p94_737_line80_165 p94_737_line80_171))))

private theorem p94_737_line81_123 : Range (Check 81 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line81_129 : Range (Check 81 7000) 129 135 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line81_135 : Range (Check 81 7000) 135 141 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line81_141 : Range (Check 81 7000) 141 147 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line81_147 : Range (Check 81 7000) 147 153 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line81_153 : Range (Check 81 7000) 153 159 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line81_159 : Range (Check 81 7000) 159 165 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line81_165 : Range (Check 81 7000) 165 171 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line81_171 : Range (Check 81 7000) 171 173 := BW.Ray.check (by decide +kernel)
private theorem p94_737_pass81 : Strip82 81 := (appendRange (appendRange (appendRange p94_737_line81_123 p94_737_line81_129) (appendRange p94_737_line81_135 p94_737_line81_141)) (appendRange (appendRange p94_737_line81_147 p94_737_line81_153) (appendRange p94_737_line81_159 (appendRange p94_737_line81_165 p94_737_line81_171))))

private theorem p94_737_line82_123 : Range (Check 82 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line82_129 : Range (Check 82 7000) 129 135 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line82_135 : Range (Check 82 7000) 135 141 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line82_141 : Range (Check 82 7000) 141 147 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line82_147 : Range (Check 82 7000) 147 153 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line82_153 : Range (Check 82 7000) 153 159 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line82_159 : Range (Check 82 7000) 159 165 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line82_165 : Range (Check 82 7000) 165 171 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line82_171 : Range (Check 82 7000) 171 173 := BW.Ray.check (by decide +kernel)
private theorem p94_737_pass82 : Strip82 82 := (appendRange (appendRange (appendRange p94_737_line82_123 p94_737_line82_129) (appendRange p94_737_line82_135 p94_737_line82_141)) (appendRange (appendRange p94_737_line82_147 p94_737_line82_153) (appendRange p94_737_line82_159 (appendRange p94_737_line82_165 p94_737_line82_171))))

private theorem p94_737_line83_123 : Range (Check 83 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line83_129 : Range (Check 83 7000) 129 135 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line83_135 : Range (Check 83 7000) 135 141 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line83_141 : Range (Check 83 7000) 141 147 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line83_147 : Range (Check 83 7000) 147 153 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line83_153 : Range (Check 83 7000) 153 159 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line83_159 : Range (Check 83 7000) 159 165 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line83_165 : Range (Check 83 7000) 165 171 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line83_171 : Range (Check 83 7000) 171 173 := BW.Ray.check (by decide +kernel)
private theorem p94_737_pass83 : Strip82 83 := (appendRange (appendRange (appendRange p94_737_line83_123 p94_737_line83_129) (appendRange p94_737_line83_135 p94_737_line83_141)) (appendRange (appendRange p94_737_line83_147 p94_737_line83_153) (appendRange p94_737_line83_159 (appendRange p94_737_line83_165 p94_737_line83_171))))

private theorem p94_737_line84_123 : Range (Check 84 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line84_129 : Range (Check 84 7000) 129 135 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line84_135 : Range (Check 84 7000) 135 141 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line84_141 : Range (Check 84 7000) 141 147 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line84_147 : Range (Check 84 7000) 147 153 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line84_153 : Range (Check 84 7000) 153 159 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line84_159 : Range (Check 84 7000) 159 165 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line84_165 : Range (Check 84 7000) 165 171 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line84_171 : Range (Check 84 7000) 171 173 := BW.Ray.check (by decide +kernel)
private theorem p94_737_pass84 : Strip82 84 := (appendRange (appendRange (appendRange p94_737_line84_123 p94_737_line84_129) (appendRange p94_737_line84_135 p94_737_line84_141)) (appendRange (appendRange p94_737_line84_147 p94_737_line84_153) (appendRange p94_737_line84_159 (appendRange p94_737_line84_165 p94_737_line84_171))))

private theorem p94_737_line85_123 : Range (Check 85 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line85_129 : Range (Check 85 7000) 129 135 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line85_135 : Range (Check 85 7000) 135 141 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line85_141 : Range (Check 85 7000) 141 147 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line85_147 : Range (Check 85 7000) 147 153 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line85_153 : Range (Check 85 7000) 153 159 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line85_159 : Range (Check 85 7000) 159 165 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line85_165 : Range (Check 85 7000) 165 171 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line85_171 : Range (Check 85 7000) 171 173 := BW.Ray.check (by decide +kernel)
private theorem p94_737_pass85 : Strip82 85 := (appendRange (appendRange (appendRange p94_737_line85_123 p94_737_line85_129) (appendRange p94_737_line85_135 p94_737_line85_141)) (appendRange (appendRange p94_737_line85_147 p94_737_line85_153) (appendRange p94_737_line85_159 (appendRange p94_737_line85_165 p94_737_line85_171))))

private theorem p94_737_line86_123 : Range (Check 86 7000) 123 129 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line86_129 : Range (Check 86 7000) 129 135 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line86_135 : Range (Check 86 7000) 135 141 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line86_141 : Range (Check 86 7000) 141 147 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line86_147 : Range (Check 86 7000) 147 153 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line86_153 : Range (Check 86 7000) 153 159 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line86_159 : Range (Check 86 7000) 159 165 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line86_165 : Range (Check 86 7000) 165 171 := BW.Ray.check (by decide +kernel)
private theorem p94_737_line86_171 : Range (Check 86 7000) 171 173 := BW.Ray.check (by decide +kernel)
private theorem p94_737_pass86 : Strip82 86 := (appendRange (appendRange (appendRange p94_737_line86_123 p94_737_line86_129) (appendRange p94_737_line86_135 p94_737_line86_141)) (appendRange (appendRange p94_737_line86_147 p94_737_line86_153) (appendRange p94_737_line86_159 (appendRange p94_737_line86_165 p94_737_line86_171))))

theorem certStrip82 : Range Strip82 80 87 := by
  intro s hs hu
  by_cases h80 : s=80
  · subst s; exact p94_737_pass80
  by_cases h81 : s=81
  · subst s; exact p94_737_pass81
  by_cases h82 : s=82
  · subst s; exact p94_737_pass82
  by_cases h83 : s=83
  · subst s; exact p94_737_pass83
  by_cases h84 : s=84
  · subst s; exact p94_737_pass84
  by_cases h85 : s=85
  · subst s; exact p94_737_pass85
  have h : s=86 := by omega
  subst s; exact p94_737_pass86

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextStrip80 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Strip80 (s : Nat) := Range (Check s 5300) 173 204

private theorem p94_738_line80_173 : Range (Check 80 5300) 173 179 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line80_179 : Range (Check 80 5300) 179 185 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line80_185 : Range (Check 80 5300) 185 191 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line80_191 : Range (Check 80 5300) 191 197 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line80_197 : Range (Check 80 5300) 197 203 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line80_203 : Range (Check 80 5300) 203 204 := BW.Ray.check (by decide +kernel)
private theorem p94_738_pass80 : Strip80 80 := (appendRange (appendRange p94_738_line80_173 (appendRange p94_738_line80_179 p94_738_line80_185)) (appendRange p94_738_line80_191 (appendRange p94_738_line80_197 p94_738_line80_203)))

private theorem p94_738_line81_173 : Range (Check 81 5300) 173 179 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line81_179 : Range (Check 81 5300) 179 185 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line81_185 : Range (Check 81 5300) 185 191 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line81_191 : Range (Check 81 5300) 191 197 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line81_197 : Range (Check 81 5300) 197 203 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line81_203 : Range (Check 81 5300) 203 204 := BW.Ray.check (by decide +kernel)
private theorem p94_738_pass81 : Strip80 81 := (appendRange (appendRange p94_738_line81_173 (appendRange p94_738_line81_179 p94_738_line81_185)) (appendRange p94_738_line81_191 (appendRange p94_738_line81_197 p94_738_line81_203)))

private theorem p94_738_line82_173 : Range (Check 82 5300) 173 179 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line82_179 : Range (Check 82 5300) 179 185 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line82_185 : Range (Check 82 5300) 185 191 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line82_191 : Range (Check 82 5300) 191 197 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line82_197 : Range (Check 82 5300) 197 203 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line82_203 : Range (Check 82 5300) 203 204 := BW.Ray.check (by decide +kernel)
private theorem p94_738_pass82 : Strip80 82 := (appendRange (appendRange p94_738_line82_173 (appendRange p94_738_line82_179 p94_738_line82_185)) (appendRange p94_738_line82_191 (appendRange p94_738_line82_197 p94_738_line82_203)))

private theorem p94_738_line83_173 : Range (Check 83 5300) 173 179 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line83_179 : Range (Check 83 5300) 179 185 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line83_185 : Range (Check 83 5300) 185 191 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line83_191 : Range (Check 83 5300) 191 197 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line83_197 : Range (Check 83 5300) 197 203 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line83_203 : Range (Check 83 5300) 203 204 := BW.Ray.check (by decide +kernel)
private theorem p94_738_pass83 : Strip80 83 := (appendRange (appendRange p94_738_line83_173 (appendRange p94_738_line83_179 p94_738_line83_185)) (appendRange p94_738_line83_191 (appendRange p94_738_line83_197 p94_738_line83_203)))

private theorem p94_738_line84_173 : Range (Check 84 5300) 173 179 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line84_179 : Range (Check 84 5300) 179 185 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line84_185 : Range (Check 84 5300) 185 191 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line84_191 : Range (Check 84 5300) 191 197 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line84_197 : Range (Check 84 5300) 197 203 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line84_203 : Range (Check 84 5300) 203 204 := BW.Ray.check (by decide +kernel)
private theorem p94_738_pass84 : Strip80 84 := (appendRange (appendRange p94_738_line84_173 (appendRange p94_738_line84_179 p94_738_line84_185)) (appendRange p94_738_line84_191 (appendRange p94_738_line84_197 p94_738_line84_203)))

private theorem p94_738_line85_173 : Range (Check 85 5300) 173 179 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line85_179 : Range (Check 85 5300) 179 185 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line85_185 : Range (Check 85 5300) 185 191 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line85_191 : Range (Check 85 5300) 191 197 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line85_197 : Range (Check 85 5300) 197 203 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line85_203 : Range (Check 85 5300) 203 204 := BW.Ray.check (by decide +kernel)
private theorem p94_738_pass85 : Strip80 85 := (appendRange (appendRange p94_738_line85_173 (appendRange p94_738_line85_179 p94_738_line85_185)) (appendRange p94_738_line85_191 (appendRange p94_738_line85_197 p94_738_line85_203)))

private theorem p94_738_line86_173 : Range (Check 86 5300) 173 179 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line86_179 : Range (Check 86 5300) 179 185 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line86_185 : Range (Check 86 5300) 185 191 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line86_191 : Range (Check 86 5300) 191 197 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line86_197 : Range (Check 86 5300) 197 203 := BW.Ray.check (by decide +kernel)
private theorem p94_738_line86_203 : Range (Check 86 5300) 203 204 := BW.Ray.check (by decide +kernel)
private theorem p94_738_pass86 : Strip80 86 := (appendRange (appendRange p94_738_line86_173 (appendRange p94_738_line86_179 p94_738_line86_185)) (appendRange p94_738_line86_191 (appendRange p94_738_line86_197 p94_738_line86_203)))

theorem certStrip80 : Range Strip80 80 87 := by
  intro s hs hu
  by_cases h80 : s=80
  · subst s; exact p94_738_pass80
  by_cases h81 : s=81
  · subst s; exact p94_738_pass81
  by_cases h82 : s=82
  · subst s; exact p94_738_pass82
  by_cases h83 : s=83
  · subst s; exact p94_738_pass83
  by_cases h84 : s=84
  · subst s; exact p94_738_pass84
  by_cases h85 : s=85
  · subst s; exact p94_738_pass85
  have h : s=86 := by omega
  subst s; exact p94_738_pass86

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextDuty -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_739_duty101 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := certStrip81 s hs hu j (by omega) (by omega)
  exact Toll.exclude_all_late_early (z:=61) (l:=101) (u:=126) (B:=4) (d:=20) (g:=382)
    hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

theorem duty_start (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  exact p94_739_duty101 hp hc hs hu (by omega) hh hn

private theorem p94_739_duty123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 123 ≤ j) (hh : j ≤ 172)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := certStrip82 s hs hu j (by omega) (by omega)
  by_cases h111 : i ≤ 111
  · exact Toll.exclude_all_late (z:=69) (l:=101) (u:=111) (B:=8) (d:=70) (g:=332)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h137 : i ≤ 137
  · exact Toll.exclude_all_late (z:=69) (l:=112) (u:=137) (B:=4) (d:=59) (g:=387)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h166 : i ≤ 166
  · exact Toll.exclude_all_late (z:=69) (l:=138) (u:=166) (B:=2) (d:=33) (g:=517)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late (z:=69) (l:=167) (u:=181) (B:=1) (d:=4) (g:=662)
    hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

theorem duty_central (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 123 ≤ j) (hh : j ≤ 172)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  exact p94_739_duty123 hp hc hs hu (by omega) hh hn

private theorem p94_739_duty173 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 173 ≤ j) (hh : j ≤ 189)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=84) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := certStrip80 s hs hu j (by omega) (by omega)
  by_cases h150 : i ≤ 150
  · exact Toll.exclude_all_late (z:=86) (l:=101) (u:=150) (B:=1) (d:=87) (g:=315)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h206 : i ≤ 206
  · exact Toll.exclude_all_late (z:=86) (l:=151) (u:=206) (B:=1) (d:=37) (g:=565)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h229 : i ≤ 229
  · exact Toll.exclude_all_late (z:=86) (l:=207) (u:=229) (B:=1) (d:=0) (g:=826)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h235 : i ≤ 235
  · exact Toll.exclude_all_late (z:=86) (l:=230) (u:=235) (B:=1) (d:=0) (g:=918)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h236 : i ≤ 236
  · exact Toll.exclude_all_late (z:=86) (l:=236) (u:=236) (B:=1) (d:=0) (g:=942)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late (z:=86) (l:=237) (u:=237) (B:=1) (d:=0) (g:=946)
    hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

private theorem p94_739_duty190 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 190 ≤ j) (hh : j ≤ 203)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=90) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := certStrip80 s hs hu j (by omega) (by omega)
  by_cases h154 : i ≤ 154
  · exact Toll.exclude_all_late (z:=92) (l:=101) (u:=154) (B:=1) (d:=101) (g:=301)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h213 : i ≤ 213
  · exact Toll.exclude_all_late (z:=92) (l:=155) (u:=213) (B:=1) (d:=47) (g:=571)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  by_cases h236 : i ≤ 236
  · exact Toll.exclude_all_late (z:=92) (l:=214) (u:=236) (B:=1) (d:=0) (g:=854)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn
  exact Toll.exclude_all_late (z:=92) (l:=237) (u:=240) (B:=1) (d:=0) (g:=946)
    hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (Toll.enough_fast (by decide +kernel)) hn

theorem duty_outer (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 173 ≤ j) (hh : j ≤ 203)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_cases h189 : j ≤ 189
  · exact p94_739_duty173 hp hc hs hu (by omega) h189 hn
  exact p94_739_duty190 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextFine -/
section
/-! A rectangular version of the sharp pressure estimate, retaining the row weight. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 400000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u a h b t K : ℕ} {m L β ξ c y v : ℝ} {next : Bool}


def ratio (z l u t : ℕ) := adjusted (l-57) (Sharp.share z (u-10) t) t
def piece (z l u t : ℕ) :=
  let r := ratio z l u t
  3989*ar ((t+1)^2)*r*r/(1000000*unit^2)
def score (z l u : ℕ) := block (fun v => piece z l u (80+v)) (Aligned.count l)
def budget (z l u b h : ℕ) := (spanGap l h)^2*score z (l+b) (u+b)/(400*unit)

/-- the budget test by the fast sum -/
theorem budget_fast {K z l u b h : ℕ} (e : BW.Low.bdg2 K z l u b h = true) : K ≤ budget z l u b h := BW.Low.budget_ok2 e

private theorem p94_740_transfer (hm : 0 < Sharp.trialM z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    baseOdds (Sharp.trialM z) (baseP u β+0.05) (edge t) ≤
      baseOdds (Sharp.trialM z) (baseP i β+0.05) (edge t) := by
  have hd : baseP i β+0.05 ≤ baseP u β+0.05 := by
    have hv : (i:ℝ) ≤ u := by exact_mod_cast hi
    unfold baseP node
    linarith only [hv]
  have he : 0 ≤ edge t + (baseP i β+0.05) := by linarith only [ht]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm.le
  linarith only [mul_nonneg (sub_nonneg.mpr hd) he,
    sq_nonneg ((baseP u β+0.05)-(baseP i β+0.05))]

theorem start_point (hl : 101 ≤ l) (hi : l ≤ i) (hw : β=(b:ℝ)/40) :
    1.275-baseP i β ≤ edge (80+Aligned.count (l+b)) := by
  apply le_trans _ (Aligned.usable hl hw)
  have hv : (l:ℝ) ≤ i := by exact_mod_cast hi
  unfold baseP node
  linarith only [hv]

theorem single (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : 0 < t)
    (he : 1.275-baseP i β ≤ edge t) :
    val (piece z (l+b) (u+b) t) ≤
      rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) t / 100 := by
  have hg : ((l+b-57:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    have h₀ : (l:ℝ) ≤ i := by exact_mod_cast hi
    linarith only [hw,h₀]
  have hs := Sharp.share_lower ((Aligned.matched (t:=t) (show 101 ≤ u by omega) hw hz).trans
    (p94_740_transfer (Sharp.trialM_pos hz) hu he))
  have h := relative (by omega : 0 < l+b-57) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z (l+b) (u+b) t * ratio z (l+b) (u+b) t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem p94_740_sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]


theorem price (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (score z (l+b) (u+b)) ≤ debitRows (Sharp.trialM z) β i (Aligned.count (l+b)) := by
  apply p94_740_sum_le (Aligned.count (l+b)) (fun v => piece z (l+b) (u+b) (80+v))
    (fun t => rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro t ht
  exact single hl hi hu hw hz (by omega) ((start_point hl hi hw).trans (edge_order _ _ (by omega)))

theorem budget_le (hl : l ≤ i) (hj : j ≤ h) (hi : 101 ≤ i) (hr : j ≤ 229) :
    floorV (budget z l u b h) ≤ (gapFloor i j)^2 * val (score z (l+b) (u+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap l h)^2 * score z (l+b) (u+b)) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have h₀ : (spanGap l h:ℝ)/200 ≤ (spanGap i j:ℝ)/200 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold spanGap;omega)) (by norm_num)
  have hn := pow_le_pow_left₀ (by positivity) (h₀.trans (span_lower hi hr)) 2
  unfold floorV budget val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (score z (l+b) (u+b)))]

theorem discard (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hw : β=(b:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hj : j ≤ h) (he : K ≤ budget z l u b h) (hk : k < K)
    (hn : Pressure p s i j k m β) : False := by
  have hg := (budget_le (z:=z) (b:=b) (u:=u) hi hj hn.start hn.stop).trans
    (mul_le_mul_of_nonneg_left (price hl hi hu hw hz) (sq_nonneg _))
  have hx := hn.bound _ _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
  have hs : (k:ℝ)+1 ≤ budget z l u b h := by exact_mod_cast (show k+1 ≤ budget z l u b h by omega)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end
end

/- V14NewRapidHighNextCheck80 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


theorem weight80 (hc : RowCode s m L β ξ c) (hs : 80 ≤ s) : β=(8:ℝ)/40 := by
  cases hc <;> first | omega | norm_num
theorem cap_end {a : ℕ} (hi : a ≤ i) (hj : j ≤ h)
    (he : 8800+(h+1)^2 ≤ (a-h)^2)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at h₁ h₂ he
  omega

theorem smallCap (hw : β=(8:ℝ)/40)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hr : K ≤ budget z l u 8 h)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  have hk : k < K := by omega
  exact discard hl hi hu hw hm hz hj hr hk (fromCell hn)



private theorem p94_741_first80row48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=43) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  have hi := hn.indices.2.1
  by_cases h119 : i ≤ 119
  · exact smallCap (l:=101) (u:=119) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h158 : i ≤ 158
  · exact smallCap (l:=120) (u:=158) (K:=47) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h193 : i ≤ 193
  · exact smallCap (l:=159) (u:=193) (K:=39) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h218 : i ≤ 218
  · exact smallCap (l:=194) (u:=218) (K:=26) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h241 : i ≤ 241
  · exact smallCap (l:=219) (u:=241) (K:=13) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact cap_end (a:=242) (by omega) hh (by decide) hn

theorem first80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_741_first80row48 hp hc hs (by omega) hh hn

private theorem p94_741_start80row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  by_cases h130 : i ≤ 130
  · exact smallCap (l:=106) (u:=130) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h180 : i ≤ 180
  · exact smallCap (l:=131) (u:=180) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h212 : i ≤ 212
  · exact smallCap (l:=181) (u:=212) (K:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=213) (u:=229) (K:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h240 : i ≤ 240
  · exact smallCap (l:=230) (u:=240) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=241) (u:=247) (K:=25) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem start80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_741_start80row101 hp hc hs (by omega) hh hd hu hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextCheck81 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_742_mid80row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 131) (_hd : j+10 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  by_cases h187 : i ≤ 187
  · exact smallCap (l:=133) (u:=187) (K:=66) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h219 : i ≤ 219
  · exact smallCap (l:=188) (u:=219) (K:=58) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h235 : i ≤ 235
  · exact smallCap (l:=220) (u:=235) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h243 : i ≤ 243
  · exact smallCap (l:=236) (u:=243) (K:=38) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h248 : i ≤ 248
  · exact smallCap (l:=244) (u:=248) (K:=34) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h251 : i ≤ 251
  · exact smallCap (l:=249) (u:=251) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h253 : i ≤ 253
  · exact smallCap (l:=252) (u:=253) (K:=29) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h255 : i ≤ 255
  · exact smallCap (l:=254) (u:=255) (K:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=256) (u:=256) (K:=27) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_742_mid80row132 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 132 ≤ j) (hh : j ≤ 132) (_hd : j+10 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  by_cases h197 : i ≤ 197
  · exact smallCap (l:=142) (u:=197) (K:=66) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h226 : i ≤ 226
  · exact smallCap (l:=198) (u:=226) (K:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h241 : i ≤ 241
  · exact smallCap (l:=227) (u:=241) (K:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h249 : i ≤ 249
  · exact smallCap (l:=242) (u:=249) (K:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h253 : i ≤ 253
  · exact smallCap (l:=250) (u:=253) (K:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h256 : i ≤ 256
  · exact smallCap (l:=254) (u:=256) (K:=30) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=257) (u:=257) (K:=28) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem mid80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 132) (hd : j+10 ≤ i) (hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h131 : j ≤ 131
  · exact p94_742_mid80row123 hp hc hs (by omega) h131 hd hu hn
  exact p94_742_mid80row132 hp hc hs (by omega) hh hd hu hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextCheck82 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_743_ridge80row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 153) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _ht
  by_cases h189 : i ≤ 189
  · exact smallCap (l:=143) (u:=189) (K:=82) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h213 : i ≤ 213
  · exact smallCap (l:=190) (u:=213) (K:=78) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h223 : i ≤ 223
  · exact smallCap (l:=214) (u:=223) (K:=72) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h227 : i ≤ 227
  · exact smallCap (l:=224) (u:=227) (K:=69) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=228) (u:=229) (K:=68) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=230) (u:=230) (K:=67) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_743_ridge80row154 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 154 ≤ j) (hh : j ≤ 164) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=77) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _ht
  by_cases h204 : i ≤ 204
  · exact smallCap (l:=164) (u:=204) (K:=91) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h222 : i ≤ 222
  · exact smallCap (l:=205) (u:=222) (K:=86) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=223) (u:=229) (K:=82) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h231 : i ≤ 231
  · exact smallCap (l:=230) (u:=231) (K:=80) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=232) (u:=232) (K:=79) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_743_ridge80row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 170) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=81) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _ht
  by_cases h211 : i ≤ 211
  · exact smallCap (l:=175) (u:=211) (K:=96) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h226 : i ≤ 226
  · exact smallCap (l:=212) (u:=226) (K:=91) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h231 : i ≤ 231
  · exact smallCap (l:=227) (u:=231) (K:=87) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h233 : i ≤ 233
  · exact smallCap (l:=232) (u:=233) (K:=86) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=234) (u:=234) (K:=85) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

private theorem p94_743_ridge80row171 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 171 ≤ j) (hh : j ≤ 172) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=83) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _ht
  by_cases h215 : i ≤ 215
  · exact smallCap (l:=181) (u:=215) (K:=97) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=216) (u:=229) (K:=92) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  by_cases h233 : i ≤ 233
  · exact smallCap (l:=230) (u:=233) (K:=89) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn
  exact smallCap (l:=234) (u:=234) (K:=88) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (budget_fast (by decide +kernel)) hn

theorem ridge80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 172) (hd : j+10 ≤ i) (hu : i-j < 126) (ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h153 : j ≤ 153
  · exact p94_743_ridge80row133 hp hc hs (by omega) h153 hd hu ht hn
  by_cases h164 : j ≤ 164
  · exact p94_743_ridge80row154 hp hc hs (by omega) h164 hd hu ht hn
  by_cases h170 : j ≤ 170
  · exact p94_743_ridge80row165 hp hc hs (by omega) h170 hd hu ht hn
  exact p94_743_ridge80row171 hp hc hs (by omega) hh hd hu ht hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextGeometry80 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem front80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 101 ≤ j := by
  by_contra! hj
  exact Tight.Window.first80 hp hc hs hn.indices.2.2.2.1 (by omega) hn

theorem geometry80 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hd : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    133 ≤ j ∧ j ≤ 203 ∧ 1000 ≤ spanGap i j ∧
      33325 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 36600 ∧ i ≤ 416 := by
  have he : ∀ t : Fin 87, Calc.Ray.stop t ≤ 204 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 204 := he ⟨s,hu⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
  have hj := front80 hp hc hs hn
  have hf : 123 ≤ j := by
    by_contra! hl
    exact Tight.Window.start80 hp hc hs hj (by omega)
      (duty_start hp hc hs hu hj (by omega) hn) hd hn
  have hh : 133 ≤ j := by
    by_contra! hl
    exact Tight.Window.mid80 hp hc hs hf (by omega)
      (duty_central hp hc hs hu hf (by omega) hn) hd hn
  have hg : 1000 ≤ spanGap i j := by
    rcases le_or_gt 173 j with hl|hl
    · exact duty_outer hp hc hs hu hl (by omega) hn
    by_contra! he
    exact Tight.Window.ridge80 hp hc hs hh (by omega)
      (duty_central hp hc hs hu hf (by omega) hn) hd he hn
  unfold Gain.Rapid.radius
  omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextCap80 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
theorem cap80 {K d : ℕ} (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hk : K ≤ k)
    (h₁ : 5300^2 ≤ 250000*K+625*((d+1)*(d+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : i-j ≤ d := by
  by_contra! hi
  have hd : d+1 ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul hd hd
  have hj : 173 ≤ j := by
    by_contra! hj
    have hr := risk_max s j
    have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have ha : j+1 ≤ 173 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  have hk' : FineGate.RayCap.boundary 5300 i j ≤ k := by
    unfold FineGate.RayCap.boundary
    split
    · exact Nat.zero_le _
    rw [pow_two (base i j)]
    omega
  have he : ∀ t : Fin 87, Calc.Ray.stop t ≤ 204 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 204 := he ⟨s,hu⟩
  have ht := certStrip80 s hs hu j hj ((Calc.Ray.restrict hp hc hn).trans_le hb)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (full_bill hp (by omega) hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]

theorem far80 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hk : 27 ≤ k) (hd : 126 ≤ i-j)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    33325 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 36600 ∧
      i ≤ 416 ∧ k < 80 ∧ i-j ≤ 184 := by
  have he : ∀ t : Fin 87, Calc.Ray.stop t ≤ 204 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 204 := he ⟨s,hu⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
  have hj : 133 ≤ j := by
    by_contra! hj
    have hl := Nat.mul_le_mul (show j+1 ≤ 133 by omega) (show j+1 ≤ 133 by omega)
    have hd' : 126 ≤ base i j := by unfold base;omega
    have hh := Nat.mul_le_mul hd' hd'
    have hr := risk_max s j
    have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    omega
  have h₀ : k < 80 := by
    by_contra! hk'
    have hh : i-j ≤ 124 := cap80 hp hc hs hu hk' (by decide) hn
    omega
  have h₁ : i-j ≤ 184 := cap80 hp hc hs hu hk (by decide) hn
  unfold Gain.Rapid.radius
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextVal80 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_746_long80_27zone126 : FirstGrid.Region FirstGrid.band115 high589 27 33325 36600 138 := by decide +kernel
private theorem p94_746_long80_27zone139 : FirstGrid.Region FirstGrid.band115 high639 27 33325 36600 152 := by decide +kernel
private theorem p94_746_long80_27zone153 : FirstGrid.Region FirstGrid.band115 high709 27 33325 36600 168 := by decide +kernel
private theorem p94_746_long80_27zone169 : FirstGrid.Region FirstGrid.band160 high709 27 33325 36600 175 := by decide +kernel
private theorem p94_746_long80_27zone176 : FirstGrid.Region FirstGrid.band160 high780 27 33325 36600 184 := by decide +kernel

theorem long80_27 (hp : p.σ=5) (hk : 27 ≤ k) (hu : k < 30)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 184)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h138 : i-j ≤ 138
  · have hg : 1160 ≤ spanGap i j := corner (d:=126) (t:=133) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high589_ok p94_746_long80_27zone126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h152 : i-j ≤ 152
  · have hg : 1260 ≤ spanGap i j := corner (d:=139) (t:=146) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high639_ok p94_746_long80_27zone139 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h168 : i-j ≤ 168
  · have hg : 1400 ≤ spanGap i j := corner (d:=153) (t:=159) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high709_ok p94_746_long80_27zone153 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h175 : i-j ≤ 175
  · have hg : 1400 ≤ spanGap i j := corner (d:=169) (t:=174) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid160 high709_ok p94_746_long80_27zone169 hg (by omega) hi hr hR
      (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  have hg : 1560 ≤ spanGap i j := corner (d:=176) (t:=181) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high780_ok p94_746_long80_27zone176 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 30 by omega)
    (show k < 35 by omega) hn

private theorem p94_746_long80_30zone126 : FirstGrid.Region FirstGrid.band115 high596 30 33325 36600 145 := by decide +kernel
private theorem p94_746_long80_30zone146 : FirstGrid.Region FirstGrid.band115 high646 30 33325 36600 160 := by decide +kernel
private theorem p94_746_long80_30zone161 : FirstGrid.Region FirstGrid.band160 high736 30 33325 36600 181 := by decide +kernel

theorem long80_30 (hp : p.σ=5) (hk : 30 ≤ k) (hu : k < 31)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 181)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h145 : i-j ≤ 145
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high596_ok p94_746_long80_30zone126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h160 : i-j ≤ 160
  · have hg : 1280 ≤ spanGap i j := corner (d:=146) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high646_ok p94_746_long80_30zone146 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=161) (t:=170) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high736_ok p94_746_long80_30zone161 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private theorem p94_746_long80_31zone126 : FirstGrid.Region FirstGrid.band115 high596 31 33325 36600 151 := by decide +kernel
private theorem p94_746_long80_31zone152 : FirstGrid.Region FirstGrid.band115 high650 31 33325 36600 166 := by decide +kernel
private theorem p94_746_long80_31zone167 : FirstGrid.Region FirstGrid.band160 high736 31 33325 36600 180 := by decide +kernel

theorem long80_31 (hp : p.σ=5) (hk : 31 ≤ k) (hu : k < 35)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 180)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h151 : i-j ≤ 151
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=139) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high596_ok p94_746_long80_31zone126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h166 : i-j ≤ 166
  · have hg : 1300 ≤ spanGap i j := corner (d:=152) (t:=163) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high650_ok p94_746_long80_31zone152 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 35 by omega) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=167) (t:=177) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high736_ok p94_746_long80_31zone167 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private theorem p94_746_long80_35zone126 : Gain.Rapid.Band high596 35 33325 36600 3150 3275 1229 := by decide +kernel
private theorem p94_746_long80_35zone132 : Gain.Rapid.Band high596 35 33325 36600 3300 3350 1188 := by decide +kernel
private theorem p94_746_long80_35zone135 : Gain.Rapid.Band high646 35 33325 36600 3375 3675 1169 := by decide +kernel
private theorem p94_746_long80_35zone148 : Gain.Rapid.Band high646 35 33325 36600 3700 3800 1090 := by decide +kernel
private theorem p94_746_long80_35zone153 : Gain.Rapid.Band high646 35 33325 36600 3825 3850 1062 := by decide +kernel
private theorem p94_746_long80_35zone155 : Gain.Rapid.Band high646 35 33325 36600 3875 3875 1052 := by decide +kernel
private theorem p94_746_long80_35zone156 : Gain.Rapid.Band high736 35 33325 36600 3900 4300 1046 := by decide +kernel
private theorem p94_746_long80_35zone173 : Gain.Rapid.Band high736 35 33325 36600 4325 4375 963 := by decide +kernel

theorem long80_35 (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 37)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 175)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h131 : i-j ≤ 131
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=145) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high596_ok p94_746_long80_35zone126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h134 : i-j ≤ 134
  · have hg : 1180 ≤ spanGap i j := corner (d:=132) (t:=150) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high596_ok p94_746_long80_35zone132 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h147 : i-j ≤ 147
  · have hg : 1280 ≤ spanGap i j := corner (d:=135) (t:=153) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_746_long80_35zone135 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h152 : i-j ≤ 152
  · have hg : 1280 ≤ spanGap i j := corner (d:=148) (t:=164) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_746_long80_35zone148 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h154 : i-j ≤ 154
  · have hg : 1280 ≤ spanGap i j := corner (d:=153) (t:=169) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_746_long80_35zone153 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h155 : i-j ≤ 155
  · have hg : 1280 ≤ spanGap i j := corner (d:=155) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_746_long80_35zone155 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h172 : i-j ≤ 172
  · have hg : 1460 ≤ spanGap i j := corner (d:=156) (t:=171) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high736_ok p94_746_long80_35zone156 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=173) (t:=187) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high736_ok p94_746_long80_35zone173 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 36 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end
end
