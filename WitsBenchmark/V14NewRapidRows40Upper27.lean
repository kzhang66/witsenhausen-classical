/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14NewRapidRows40Upper30

public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.V14GainTrace


public import WitsBenchmark.V14NewRapidRows40Front_T
public import WitsBenchmark.V14NewRapidRows40Gap


/- Source module: V14NewRapidRows40Upper29 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack
private def bid29Row40_lower48_30 : Gain.Quote := {lower48_30 with k := 29}
private theorem bid29Row40_lower48_30_ok : Gain.Good bid29Row40_lower48_30 :=
  limit_quote lower48_30_ok (k:=29) (by decide)
private def grid29Row40_74 : Gain.Early.Band := ⟨74,30,5241,3053,0⟩
private theorem grid29Row40_74_ok : Gain.Early.Rows40Advanced.Raised grid29Row40_74 := by rwk
private theorem band29Row40_74 :
    Gain.Rows60Rapid.FirstGrid.Region grid29Row40_74 bid29Row40_lower48_30 29 22525 25725 91 := by rwk
private def grid29Row40_92 : Gain.Early.Band := ⟨92,30,5688,2813,0⟩
private theorem grid29Row40_92_ok : Gain.Early.Rows40Advanced.Raised grid29Row40_92 := by rwk
private theorem band29Row40_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid29Row40_92 bid29Row40_lower48_30 29 22650 25725 95 := by rwk
private theorem band29Row40_96 :
    Gain.Rows40LowCost.Region bid29Row40_lower48_30 29 22725 25725 111 := by rwk
private def bid29Row40_lower51_29 : Gain.Quote := {lower51_29 with k := 29}
private theorem bid29Row40_lower51_29_ok : Gain.Good bid29Row40_lower51_29 :=
  limit_quote lower51_29_ok (k:=29) (by decide)
private theorem band29Row40_112 :
    Gain.Rows40LowCost.Region bid29Row40_lower51_29 29 23075 25725 124 := by rwk
private def bid29Row40_589 : Gain.Quote := {high589 with k := 29}
private theorem bid29Row40_589_ok : Gain.Good bid29Row40_589 :=
  limit_quote high589_ok (k:=29) (by decide)
private theorem band29Row40_125 :
    Gain.Rows40LowCost.Region bid29Row40_589 29 23375 25725 149 := by rwk
private def bid29Row40_639 : Gain.Quote := {high639 with k := 29}
private theorem bid29Row40_639_ok : Gain.Good bid29Row40_639 :=
  limit_quote high639_ok (k:=29) (by decide)
private theorem band29Row40_150 :
    Gain.Rows40LowCost.Region bid29Row40_639 29 23975 25725 163 := by rwk
private def bid29Row40_733 : Gain.Quote := {high733 with k := 29}
private theorem bid29Row40_733_ok : Gain.Good bid29Row40_733 :=
  limit_quote high733_ok (k:=29) (by decide)
private theorem band29Row40_164 :
    Gain.Rows40LowCost.Region bid29Row40_733 29 24300 25725 173 := by rwk

theorem range29Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 45)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 29 ≤ k) (hK : k ≤ 29) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 74 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=30) (J:=149) (Z:=74) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 173 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=74) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29Row40_74_ok bid29Row40_lower48_30_ok band29Row40_74 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 74 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := cornerSplitJ (d:=92) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29Row40_92_ok bid29Row40_lower48_30_ok band29Row40_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h111 : i-j ≤ 111
  · have hj' := cornerSplitJ (d:=96) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row40_lower48_30_ok band29Row40_96 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h124 : i-j ≤ 124
  · have hj' := cornerSplitJ (d:=112) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row40_lower51_29_ok band29Row40_112 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h149 : i-j ≤ 149
  · have hj' := cornerSplitJ (d:=125) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row40_589_ok band29Row40_125 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h163 : i-j ≤ 163
  · have hj' := cornerSplitJ (d:=150) (t:=159) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row40_639_ok band29Row40_150 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=164) (t:=172) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid29Row40_733_ok band29Row40_164 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid29Row45_lower48_30 : Gain.Quote := {lower48_30 with k := 29}
private theorem bid29Row45_lower48_30_ok : Gain.Good bid29Row45_lower48_30 :=
  limit_quote lower48_30_ok (k:=29) (by decide)
private def grid29Row45_74 : Gain.Early.Band := ⟨74,30,5241,3053,0⟩
private theorem grid29Row45_74_ok : Gain.Early.Rows40Advanced.Raised grid29Row45_74 := by rwk
private theorem band29Row45_74 :
    Gain.Rows60Rapid.FirstGrid.Region grid29Row45_74 bid29Row45_lower48_30 29 23775 29475 91 := by rwk
private def grid29Row45_92 : Gain.Early.Band := ⟨92,30,5688,2813,0⟩
private theorem grid29Row45_92_ok : Gain.Early.Rows40Advanced.Raised grid29Row45_92 := by rwk
private theorem band29Row45_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid29Row45_92 bid29Row45_lower48_30 29 23900 29475 95 := by rwk
private theorem band29Row45_96 :
    Gain.Rows40LowCost.Region bid29Row45_lower48_30 29 23975 29475 110 := by rwk
private def bid29Row45_lower51_29 : Gain.Quote := {lower51_29 with k := 29}
private theorem bid29Row45_lower51_29_ok : Gain.Good bid29Row45_lower51_29 :=
  limit_quote lower51_29_ok (k:=29) (by decide)
private theorem band29Row45_111 :
    Gain.Rows40LowCost.Region bid29Row45_lower51_29 29 24300 29475 123 := by rwk
private def bid29Row45_579 : Gain.Quote := {high579 with k := 29}
private theorem bid29Row45_579_ok : Gain.Good bid29Row45_579 :=
  limit_quote high579_ok (k:=29) (by decide)
private theorem band29Row45_124 :
    Gain.Rows40LowCost.Region bid29Row45_579 29 24600 29475 145 := by rwk
private def bid29Row45_639 : Gain.Quote := {high639 with k := 29}
private theorem bid29Row45_639_ok : Gain.Good bid29Row45_639 :=
  limit_quote high639_ok (k:=29) (by decide)
private theorem band29Row45_146 :
    Gain.Rows40LowCost.Region bid29Row45_639 29 25125 29475 164 := by rwk
private def bid29Row45_733 : Gain.Quote := {high733 with k := 29}
private theorem bid29Row45_733_ok : Gain.Good bid29Row45_733 :=
  limit_quote high733_ok (k:=29) (by decide)
private theorem band29Row45_165 :
    Gain.Rows40LowCost.Region bid29Row45_733 29 25575 29475 173 := by rwk

theorem range29Row45 (hp : p.σ=5) (hs : 45 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 29 ≤ k) (hK : k ≤ 29) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 74 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=30) (J:=149) (Z:=74) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 173 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=74) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29Row45_74_ok bid29Row45_lower48_30_ok band29Row45_74 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 74 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h95 : i-j ≤ 95
  · have hj' := cornerSplitJ (d:=92) (t:=106) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29Row45_92_ok bid29Row45_lower48_30_ok band29Row45_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h110 : i-j ≤ 110
  · have hj' := cornerSplitJ (d:=96) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row45_lower48_30_ok band29Row45_96 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h123 : i-j ≤ 123
  · have hj' := cornerSplitJ (d:=111) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row45_lower51_29_ok band29Row45_111 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h145 : i-j ≤ 145
  · have hj' := cornerSplitJ (d:=124) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row45_579_ok band29Row45_124 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h164 : i-j ≤ 164
  · have hj' := cornerSplitJ (d:=146) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29Row45_639_ok band29Row45_146 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=165) (t:=173) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid29Row45_733_ok band29Row45_165 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below29 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 29 := by
  by_contra! hk
  have hu := below30 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread28 hp hr hs hS (by omega) (by omega) hn
  by_cases h45 : s < 45
  · exact range29Row40 hp (by omega) h45 hj hJ hg hk (by omega) hd hc hn
  exact range29Row45 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual29 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.29 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 28 := by
      exact_mod_cast Nat.le_of_lt_succ (below29 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Bid19_T -/
@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_28


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_28
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower49_27


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower49_27
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower52_27


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower52_27
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower48_28 : Quote := ⟨48,28,22,1729382256910271232,196199295284287319,662,362,64,114145802919501070336⟩
theorem lower48_28_ok : Good lower48_28 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_28) (h:=620) (by decide +kernel) Acc.Rows40Orders.lower48_28.trialOK_here Acc.Rows40Orders.lower48_28.pricing⟩

def lower49_27 : Quote := ⟨49,27,21,1752440687002408192,184059400031670604,651,365,62,123035951856966811648⟩
theorem lower49_27_ok : Good lower49_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower49_27) (h:=610) (by decide +kernel) Acc.Rows40Orders.lower49_27.trialOK_here Acc.Rows40Orders.lower49_27.pricing⟩

def lower52_27 : Quote := ⟨52,27,20,1752440687002408192,162787687083104948,634,369,59,135975755870056759296⟩
theorem lower52_27_ok : Good lower52_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower52_27) (h:=595) (by decide +kernel) Acc.Rows40Orders.lower52_27.trialOK_here Acc.Rows40Orders.lower52_27.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
end

/- Source module: V14NewRapidRows40Upper28 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack
private def bid28Row40_lower48_28 : Gain.Quote := {lower48_28 with k := 28}
private theorem bid28Row40_lower48_28_ok : Gain.Good bid28Row40_lower48_28 :=
  limit_quote lower48_28_ok (k:=28) (by decide)
private def grid28Row40_75 : Gain.Early.Band := ⟨75,29,5278,3032,0⟩
private theorem grid28Row40_75_ok : Gain.Early.Rows40Advanced.Raised grid28Row40_75 := by rwk
private theorem band28Row40_75 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row40_75 bid28Row40_lower48_28 28 22525 25725 88 := by rwk
private def grid28Row40_89 : Gain.Early.Band := ⟨89,29,5631,2842,0⟩
private theorem grid28Row40_89_ok : Gain.Early.Rows40Advanced.Raised grid28Row40_89 := by rwk
private theorem band28Row40_89 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row40_89 bid28Row40_lower48_28 28 22525 25725 91 := by rwk
private def grid28Row40_92 : Gain.Early.Band := ⟨92,29,5704,2806,0⟩
private theorem grid28Row40_92_ok : Gain.Early.Rows40Advanced.Raised grid28Row40_92 := by rwk
private theorem band28Row40_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row40_92 bid28Row40_lower48_28 28 22600 25725 92 := by rwk
private theorem band28Row40_93 :
    Gain.Rows40LowerCost.Region bid28Row40_lower48_28 28 22625 25725 109 := by rwk
private def bid28Row40_lower51_29 : Gain.Quote := {lower51_29 with k := 28}
private theorem bid28Row40_lower51_29_ok : Gain.Good bid28Row40_lower51_29 :=
  limit_quote lower51_29_ok (k:=28) (by decide)
private theorem band28Row40_110 :
    Gain.Rows40LowCost.Region bid28Row40_lower51_29 28 23000 25725 118 := by rwk
private def bid28Row40_990 : Gain.Quote := {high990 with k := 28}
private theorem bid28Row40_990_ok : Gain.Good bid28Row40_990 :=
  limit_quote high990_ok (k:=28) (by decide)
private theorem band28Row40_119 :
    Gain.Rows40LowCost.Region bid28Row40_990 28 23200 25725 131 := by rwk
private def bid28Row40_lower60_30 : Gain.Quote := {lower60_30 with k := 28}
private theorem bid28Row40_lower60_30_ok : Gain.Good bid28Row40_lower60_30 :=
  limit_quote lower60_30_ok (k:=28) (by decide)
private theorem band28Row40_132 :
    Gain.Rows40LowCost.Region bid28Row40_lower60_30 28 23500 25725 142 := by rwk
private def bid28Row40_639 : Gain.Quote := {high639 with k := 28}
private theorem bid28Row40_639_ok : Gain.Good bid28Row40_639 :=
  limit_quote high639_ok (k:=28) (by decide)
private theorem band28Row40_143 :
    Gain.Rows40LowCost.Region bid28Row40_639 28 23775 25725 154 := by rwk
private def bid28Row40_709 : Gain.Quote := {high709 with k := 28}
private theorem bid28Row40_709_ok : Gain.Good bid28Row40_709 :=
  limit_quote high709_ok (k:=28) (by decide)
private theorem band28Row40_155 :
    Gain.Rows40LowCost.Region bid28Row40_709 28 24050 25725 172 := by rwk
private def bid28Row40_780 : Gain.Quote := {high780 with k := 28}
private theorem bid28Row40_780_ok : Gain.Good bid28Row40_780 :=
  limit_quote high780_ok (k:=28) (by decide)
private theorem band28Row40_173 :
    Gain.Rows40LowCost.Region bid28Row40_780 28 24475 25725 174 := by rwk

theorem range28Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 45)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 28 ≤ k) (hK : k ≤ 28) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 75 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=29) (J:=148) (Z:=75) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 174 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerSplitJ (d:=75) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row40_75_ok bid28Row40_lower48_28_ok band28Row40_75 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 75 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=89) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row40_89_ok bid28Row40_lower48_28_ok band28Row40_89 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 89 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=92) (t:=104) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row40_92_ok bid28Row40_lower48_28_ok band28Row40_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=93) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid28Row40_lower48_28_ok band28Row40_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h118 : i-j ≤ 118
  · have hj' := cornerSplitJ (d:=110) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_lower51_29_ok band28Row40_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h131 : i-j ≤ 131
  · have hj' := cornerSplitJ (d:=119) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_990_ok band28Row40_119 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h142 : i-j ≤ 142
  · have hj' := cornerSplitJ (d:=132) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_lower60_30_ok band28Row40_132 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h154 : i-j ≤ 154
  · have hj' := cornerSplitJ (d:=143) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_639_ok band28Row40_143 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h172 : i-j ≤ 172
  · have hj' := cornerSplitJ (d:=155) (t:=162) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row40_709_ok band28Row40_155 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=173) (t:=179) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1560 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid28Row40_780_ok band28Row40_173 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid28Row45_lower48_28 : Gain.Quote := {lower48_28 with k := 28}
private theorem bid28Row45_lower48_28_ok : Gain.Good bid28Row45_lower48_28 :=
  limit_quote lower48_28_ok (k:=28) (by decide)
private def grid28Row45_75 : Gain.Early.Band := ⟨75,29,5278,3032,0⟩
private theorem grid28Row45_75_ok : Gain.Early.Rows40Advanced.Raised grid28Row45_75 := by rwk
private theorem band28Row45_75 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row45_75 bid28Row45_lower48_28 28 23775 29475 88 := by rwk
private def grid28Row45_89 : Gain.Early.Band := ⟨89,29,5631,2842,0⟩
private theorem grid28Row45_89_ok : Gain.Early.Rows40Advanced.Raised grid28Row45_89 := by rwk
private theorem band28Row45_89 :
    Gain.Rows60Rapid.FirstGrid.Region grid28Row45_89 bid28Row45_lower48_28 28 23775 29475 92 := by rwk
private theorem band28Row45_93 :
    Gain.Rows40LowerCost.Region bid28Row45_lower48_28 28 23875 29475 108 := by rwk
private def bid28Row45_lower51_29 : Gain.Quote := {lower51_29 with k := 28}
private theorem bid28Row45_lower51_29_ok : Gain.Good bid28Row45_lower51_29 :=
  limit_quote lower51_29_ok (k:=28) (by decide)
private theorem band28Row45_109 :
    Gain.Rows40LowCost.Region bid28Row45_lower51_29 28 24225 29475 117 := by rwk
private def bid28Row45_990 : Gain.Quote := {high990 with k := 28}
private theorem bid28Row45_990_ok : Gain.Good bid28Row45_990 :=
  limit_quote high990_ok (k:=28) (by decide)
private theorem band28Row45_118 :
    Gain.Rows40LowCost.Region bid28Row45_990 28 24425 29475 131 := by rwk
private def bid28Row45_589 : Gain.Quote := {high589 with k := 28}
private theorem bid28Row45_589_ok : Gain.Good bid28Row45_589 :=
  limit_quote high589_ok (k:=28) (by decide)
private theorem band28Row45_132 :
    Gain.Rows40LowCost.Region bid28Row45_589 28 24750 29475 143 := by rwk
private def bid28Row45_639 : Gain.Quote := {high639 with k := 28}
private theorem bid28Row45_639_ok : Gain.Good bid28Row45_639 :=
  limit_quote high639_ok (k:=28) (by decide)
private theorem band28Row45_144 :
    Gain.Rows40LowCost.Region bid28Row45_639 28 25050 29475 156 := by rwk
private def bid28Row45_709 : Gain.Quote := {high709 with k := 28}
private theorem bid28Row45_709_ok : Gain.Good bid28Row45_709 :=
  limit_quote high709_ok (k:=28) (by decide)
private theorem band28Row45_157 :
    Gain.Rows40LowCost.Region bid28Row45_709 28 25350 29475 174 := by rwk

theorem range28Row45 (hp : p.σ=5) (hs : 45 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 960 ≤ spanGap i j)
    (hk : 28 ≤ k) (hK : k ≤ 28) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 75 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=29) (J:=148) (Z:=75) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 174 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerSplitJ (d:=75) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row45_75_ok bid28Row45_lower48_28_ok band28Row45_75 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 75 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=89) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28Row45_89_ok bid28Row45_lower48_28_ok band28Row45_89 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 89 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := cornerSplitJ (d:=93) (t:=105) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid28Row45_lower48_28_ok band28Row45_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h117 : i-j ≤ 117
  · have hj' := cornerSplitJ (d:=109) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row45_lower51_29_ok band28Row45_109 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h131 : i-j ≤ 131
  · have hj' := cornerSplitJ (d:=118) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row45_990_ok band28Row45_118 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h143 : i-j ≤ 143
  · have hj' := cornerSplitJ (d:=132) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row45_589_ok band28Row45_132 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h156 : i-j ≤ 156
  · have hj' := cornerSplitJ (d:=144) (t:=152) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28Row45_639_ok band28Row45_144 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=157) (t:=164) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid28Row45_709_ok band28Row45_157 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below28 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 28 := by
  by_contra! hk
  have hu := below29 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread28 hp hr hs hS (by omega) (by omega) hn
  by_cases h45 : s < 45
  · exact range28Row40 hp (by omega) h45 hj hJ hg hk (by omega) hd hc hn
  exact range28Row45 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual28 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.28 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 27 := by
      exact_mod_cast Nat.le_of_lt_succ (below28 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact (Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc).trans (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Spread27 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem press27 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=28 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 28) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower27_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 109) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=35) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 209 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 101 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h149 : i ≤ 149
  · exact press27 (l:=111) (u:=149) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press27 (l:=150) (u:=188) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press27 (l:=189) (u:=207) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=208) (u:=209) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower27_110 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 110 ≤ j) (hJ : j ≤ 113) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=37) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 217 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 105 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h151 : i ≤ 151
  · exact press27 (l:=111) (u:=151) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h192 : i ≤ 192
  · exact press27 (l:=152) (u:=192) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press27 (l:=193) (u:=211) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h216 : i ≤ 216
  · exact press27 (l:=212) (u:=216) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=217) (u:=217) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower27_114 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 114 ≤ j) (hJ : j ≤ 117) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=38) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 219 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 103 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h158 : i ≤ 158
  · exact press27 (l:=115) (u:=158) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h197 : i ≤ 197
  · exact press27 (l:=159) (u:=197) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press27 (l:=198) (u:=213) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h218 : i ≤ 218
  · exact press27 (l:=214) (u:=218) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=219) (u:=219) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower27_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 118 ≤ j) (hJ : j ≤ 123) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=39) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 220 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 98 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h163 : i ≤ 163
  · exact press27 (l:=119) (u:=163) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press27 (l:=164) (u:=201) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h215 : i ≤ 215
  · exact press27 (l:=202) (u:=215) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h219 : i ≤ 219
  · exact press27 (l:=216) (u:=219) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=220) (u:=220) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower27_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 124 ≤ j) (hJ : j ≤ 130) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=41) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 222 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 93 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h171 : i ≤ 171
  · exact press27 (l:=125) (u:=171) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press27 (l:=172) (u:=205) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h217 : i ≤ 217
  · exact press27 (l:=206) (u:=217) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h221 : i ≤ 221
  · exact press27 (l:=218) (u:=221) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=222) (u:=222) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower27_131 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 131 ≤ j) (hJ : j ≤ 140) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 224 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 85 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h180 : i ≤ 180
  · exact press27 (l:=132) (u:=180) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press27 (l:=181) (u:=211) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h221 : i ≤ 221
  · exact press27 (l:=212) (u:=221) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h223 : i ≤ 223
  · exact press27 (l:=222) (u:=223) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=224) (u:=224) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower27_141 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 141 ≤ j) (hJ : j ≤ 154) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 226 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 73 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h191 : i ≤ 191
  · exact press27 (l:=142) (u:=191) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h217 : i ≤ 217
  · exact press27 (l:=192) (u:=217) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h225 : i ≤ 225
  · exact press27 (l:=218) (u:=225) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=226) (u:=226) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower27_155 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 155 ≤ j) (hJ : j ≤ 170) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=48) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 230 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 61 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h203 : i ≤ 203
  · exact press27 (l:=156) (u:=203) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h223 : i ≤ 223
  · exact press27 (l:=204) (u:=223) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h229 : i ≤ 229
  · exact press27 (l:=224) (u:=229) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=230) (u:=230) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

private theorem lower27_171 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 171 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 27 ≤ k)
    (hK : k < 28) (_hg : spanGap i j < 980)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=52) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 233 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 45 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h214 : i ≤ 214
  · exact press27 (l:=172) (u:=214) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  by_cases h230 : i ≤ 230
  · exact press27 (l:=215) (u:=230) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn
  exact press27 (l:=231) (u:=233) (A:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by rwk) hK hd.le hn

theorem spread27 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 27 ≤ k) (hK : k < 28)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 980 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h109 : j ≤ 109
  · exact lower27_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h113 : j ≤ 113
  · exact lower27_110 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact lower27_114 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact lower27_118 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h130 : j ≤ 130
  · exact lower27_124 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h140 : j ≤ 140
  · exact lower27_131 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h154 : j ≤ 154
  · exact lower27_141 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h170 : j ≤ 170
  · exact lower27_155 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower27_171 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end

/- Source module: V14NewRapidRows40Upper27 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack
private def bid27Row40_lower49_27 : Gain.Quote := {lower49_27 with k := 27}
private theorem bid27Row40_lower49_27_ok : Gain.Good bid27Row40_lower49_27 :=
  limit_quote lower49_27_ok (k:=27) (by decide)
private def grid27Row40_79 : Gain.Early.Band := ⟨79,28,5395,2966,0⟩
private theorem grid27Row40_79_ok : Gain.Early.Rows40Advanced.Raised grid27Row40_79 := by rwk
private theorem band27Row40_79 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row40_79 bid27Row40_lower49_27 27 22525 25225 88 := by rwk
private def grid27Row40_89 : Gain.Early.Band := ⟨89,28,5644,2835,0⟩
private theorem grid27Row40_89_ok : Gain.Early.Rows40Advanced.Raised grid27Row40_89 := by rwk
private theorem band27Row40_89 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row40_89 bid27Row40_lower49_27 27 22525 25225 91 := by rwk
private def grid27Row40_92 : Gain.Early.Band := ⟨92,28,5719,2798,0⟩
private theorem grid27Row40_92_ok : Gain.Early.Rows40Advanced.Raised grid27Row40_92 := by rwk
private theorem band27Row40_92 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row40_92 bid27Row40_lower49_27 27 22550 25225 92 := by rwk
private theorem band27Row40_93 :
    Gain.Rows40LowerCost.Region bid27Row40_lower49_27 27 22575 25225 109 := by rwk
private def bid27Row40_lower51_29 : Gain.Quote := {lower51_29 with k := 27}
private theorem bid27Row40_lower51_29_ok : Gain.Good bid27Row40_lower51_29 :=
  limit_quote lower51_29_ok (k:=27) (by decide)
private theorem band27Row40_110 :
    Gain.Rows40LowCost.Region bid27Row40_lower51_29 27 22950 25225 112 := by rwk
private def bid27Row40_lower52_27 : Gain.Quote := {lower52_27 with k := 27}
private theorem bid27Row40_lower52_27_ok : Gain.Good bid27Row40_lower52_27 :=
  limit_quote lower52_27_ok (k:=27) (by decide)
private theorem band27Row40_113 :
    Gain.Rows40LowCost.Region bid27Row40_lower52_27 27 23025 25225 120 := by rwk
private def bid27Row40_990 : Gain.Quote := {high990 with k := 27}
private theorem bid27Row40_990_ok : Gain.Good bid27Row40_990 :=
  limit_quote high990_ok (k:=27) (by decide)
private theorem band27Row40_121 :
    Gain.Rows40LowCost.Region bid27Row40_990 27 23225 25225 125 := by rwk
private def bid27Row40_589 : Gain.Quote := {high589 with k := 27}
private theorem bid27Row40_589_ok : Gain.Good bid27Row40_589 :=
  limit_quote high589_ok (k:=27) (by decide)
private theorem band27Row40_126 :
    Gain.Rows40LowCost.Region bid27Row40_589 27 23325 25225 135 := by rwk
private def bid27Row40_lower60_30 : Gain.Quote := {lower60_30 with k := 27}
private theorem bid27Row40_lower60_30_ok : Gain.Good bid27Row40_lower60_30 :=
  limit_quote lower60_30_ok (k:=27) (by decide)
private theorem band27Row40_136 :
    Gain.Rows40LowCost.Region bid27Row40_lower60_30 27 23575 25225 137 := by rwk
private def bid27Row40_639 : Gain.Quote := {high639 with k := 27}
private theorem bid27Row40_639_ok : Gain.Good bid27Row40_639 :=
  limit_quote high639_ok (k:=27) (by decide)
private theorem band27Row40_138 :
    Gain.Rows40LowCost.Region bid27Row40_639 27 23625 25225 146 := by rwk
private def bid27Row40_lower65_30 : Gain.Quote := {lower65_30 with k := 27}
private theorem bid27Row40_lower65_30_ok : Gain.Good bid27Row40_lower65_30 :=
  limit_quote lower65_30_ok (k:=27) (by decide)
private theorem band27Row40_147 :
    Gain.Rows40LowCost.Region bid27Row40_lower65_30 27 23825 25225 148 := by rwk
private def bid27Row40_992 : Gain.Quote := {high992 with k := 27}
private theorem bid27Row40_992_ok : Gain.Good bid27Row40_992 :=
  limit_quote high992_ok (k:=27) (by decide)
private theorem band27Row40_149 :
    Gain.Rows40LowCost.Region bid27Row40_992 27 23875 25225 163 := by rwk
private def bid27Row40_709 : Gain.Quote := {high709 with k := 27}
private theorem bid27Row40_709_ok : Gain.Good bid27Row40_709 :=
  limit_quote high709_ok (k:=27) (by decide)
private theorem band27Row40_164 :
    Gain.Rows40LowCost.Region bid27Row40_709 27 24225 25225 165 := by rwk
private def bid27Row40_993 : Gain.Quote := {high993 with k := 27}
private theorem bid27Row40_993_ok : Gain.Good bid27Row40_993 :=
  limit_quote high993_ok (k:=27) (by decide)
private theorem band27Row40_166 :
    Gain.Rows40LowCost.Region bid27Row40_993 27 24275 25225 175 := by rwk

theorem range27Row40 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 43)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 980 ≤ spanGap i j)
    (hk : 27 ≤ k) (hK : k ≤ 27) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 79 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=28) (J:=148) (Z:=79) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 175 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h88 : i-j ≤ 88
  · have hj' := cornerSplitJ (d:=79) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row40_79_ok bid27Row40_lower49_27_ok band27Row40_79 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 79 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h91 : i-j ≤ 91
  · have hj' := cornerSplitJ (d:=89) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row40_89_ok bid27Row40_lower49_27_ok band27Row40_89 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 89 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=92) (t:=102) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row40_92_ok bid27Row40_lower49_27_ok band27Row40_92 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 92 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=93) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid27Row40_lower49_27_ok band27Row40_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h112 : i-j ≤ 112
  · have hj' := cornerSplitJ (d:=110) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_lower51_29_ok band27Row40_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=113) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_lower52_27_ok band27Row40_113 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h125 : i-j ≤ 125
  · have hj' := cornerSplitJ (d:=121) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_990_ok band27Row40_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h135 : i-j ≤ 135
  · have hj' := cornerSplitJ (d:=126) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_589_ok band27Row40_126 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h137 : i-j ≤ 137
  · have hj' := cornerSplitJ (d:=136) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_lower60_30_ok band27Row40_136 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h146 : i-j ≤ 146
  · have hj' := cornerSplitJ (d:=138) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_639_ok band27Row40_138 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h148 : i-j ≤ 148
  · have hj' := cornerSplitJ (d:=147) (t:=153) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_lower65_30_ok band27Row40_147 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h163 : i-j ≤ 163
  · have hj' := cornerSplitJ (d:=149) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1360 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_992_ok band27Row40_149 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h165 : i-j ≤ 165
  · have hj' := cornerSplitJ (d:=164) (t:=169) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row40_709_ok band27Row40_164 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=166) (t:=171) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1500 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid27Row40_993_ok band27Row40_166 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid27Row43_lower49_27 : Gain.Quote := {lower49_27 with k := 27}
private theorem bid27Row43_lower49_27_ok : Gain.Good bid27Row43_lower49_27 :=
  limit_quote lower49_27_ok (k:=27) (by decide)
private def grid27Row43_79 : Gain.Early.Band := ⟨79,28,5395,2966,0⟩
private theorem grid27Row43_79_ok : Gain.Early.Rows40Advanced.Raised grid27Row43_79 := by rwk
private theorem band27Row43_79 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row43_79 bid27Row43_lower49_27 27 23275 26725 90 := by rwk
private def grid27Row43_91 : Gain.Early.Band := ⟨91,28,5693,2811,0⟩
private theorem grid27Row43_91_ok : Gain.Early.Rows40Advanced.Raised grid27Row43_91 := by rwk
private theorem band27Row43_91 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row43_91 bid27Row43_lower49_27 27 23275 26725 92 := by rwk
private theorem band27Row43_93 :
    Gain.Rows40LowerCost.Region bid27Row43_lower49_27 27 23325 26725 109 := by rwk
private def bid27Row43_lower51_29 : Gain.Quote := {lower51_29 with k := 27}
private theorem bid27Row43_lower51_29_ok : Gain.Good bid27Row43_lower51_29 :=
  limit_quote lower51_29_ok (k:=27) (by decide)
private theorem band27Row43_110 :
    Gain.Rows40LowCost.Region bid27Row43_lower51_29 27 23700 26725 113 := by rwk
private def bid27Row43_lower52_27 : Gain.Quote := {lower52_27 with k := 27}
private theorem bid27Row43_lower52_27_ok : Gain.Good bid27Row43_lower52_27 :=
  limit_quote lower52_27_ok (k:=27) (by decide)
private theorem band27Row43_114 :
    Gain.Rows40LowCost.Region bid27Row43_lower52_27 27 23800 26725 120 := by rwk
private def bid27Row43_990 : Gain.Quote := {high990 with k := 27}
private theorem bid27Row43_990_ok : Gain.Good bid27Row43_990 :=
  limit_quote high990_ok (k:=27) (by decide)
private theorem band27Row43_121 :
    Gain.Rows40LowCost.Region bid27Row43_990 27 23975 26725 126 := by rwk
private def bid27Row43_589 : Gain.Quote := {high589 with k := 27}
private theorem bid27Row43_589_ok : Gain.Good bid27Row43_589 :=
  limit_quote high589_ok (k:=27) (by decide)
private theorem band27Row43_127 :
    Gain.Rows40LowCost.Region bid27Row43_589 27 24100 26725 136 := by rwk
private def bid27Row43_639 : Gain.Quote := {high639 with k := 27}
private theorem bid27Row43_639_ok : Gain.Good bid27Row43_639 :=
  limit_quote high639_ok (k:=27) (by decide)
private theorem band27Row43_137 :
    Gain.Rows40LowCost.Region bid27Row43_639 27 24350 26725 148 := by rwk
private def bid27Row43_992 : Gain.Quote := {high992 with k := 27}
private theorem bid27Row43_992_ok : Gain.Good bid27Row43_992 :=
  limit_quote high992_ok (k:=27) (by decide)
private theorem band27Row43_149 :
    Gain.Rows40LowCost.Region bid27Row43_992 27 24625 26725 164 := by rwk
private def bid27Row43_993 : Gain.Quote := {high993 with k := 27}
private theorem bid27Row43_993_ok : Gain.Good bid27Row43_993 :=
  limit_quote high993_ok (k:=27) (by decide)
private theorem band27Row43_165 :
    Gain.Rows40LowCost.Region bid27Row43_993 27 25000 26725 175 := by rwk

theorem range27Row43 (hp : p.σ=5) (hs : 43 ≤ s) (hS : s < 49)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 980 ≤ spanGap i j)
    (hk : 27 ≤ k) (hK : k ≤ 27) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 79 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=28) (J:=148) (Z:=79) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 175 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h90 : i-j ≤ 90
  · have hj' := cornerSplitJ (d:=79) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row43_79_ok bid27Row43_lower49_27_ok band27Row43_79 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 79 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=91) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row43_91_ok bid27Row43_lower49_27_ok band27Row43_91 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 91 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := cornerSplitJ (d:=93) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid27Row43_lower49_27_ok band27Row43_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h113 : i-j ≤ 113
  · have hj' := cornerSplitJ (d:=110) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_lower51_29_ok band27Row43_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := cornerSplitJ (d:=114) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_lower52_27_ok band27Row43_114 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h126 : i-j ≤ 126
  · have hj' := cornerSplitJ (d:=121) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_990_ok band27Row43_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h136 : i-j ≤ 136
  · have hj' := cornerSplitJ (d:=127) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_589_ok band27Row43_127 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h148 : i-j ≤ 148
  · have hj' := cornerSplitJ (d:=137) (t:=144) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_639_ok band27Row43_137 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h164 : i-j ≤ 164
  · have hj' := cornerSplitJ (d:=149) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1360 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row43_992_ok band27Row43_149 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=165) (t:=170) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1500 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid27Row43_993_ok band27Row43_165 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid27Row49_lower49_27 : Gain.Quote := {lower49_27 with k := 27}
private theorem bid27Row49_lower49_27_ok : Gain.Good bid27Row49_lower49_27 :=
  limit_quote lower49_27_ok (k:=27) (by decide)
private def grid27Row49_79 : Gain.Early.Band := ⟨79,28,5395,2966,0⟩
private theorem grid27Row49_79_ok : Gain.Early.Rows40Advanced.Raised grid27Row49_79 := by rwk
private theorem band27Row49_79 :
    Gain.Rows60Rapid.FirstGrid.Region grid27Row49_79 bid27Row49_lower49_27 27 24775 29475 92 := by rwk
private theorem band27Row49_93 :
    Gain.Rows40LowerCost.Region bid27Row49_lower49_27 27 24825 29475 111 := by rwk
private def bid27Row49_lower51_29 : Gain.Quote := {lower51_29 with k := 27}
private theorem bid27Row49_lower51_29_ok : Gain.Good bid27Row49_lower51_29 :=
  limit_quote lower51_29_ok (k:=27) (by decide)
private theorem band27Row49_112 :
    Gain.Rows40LowCost.Region bid27Row49_lower51_29 27 25250 29475 114 := by rwk
private def bid27Row49_lower52_27 : Gain.Quote := {lower52_27 with k := 27}
private theorem bid27Row49_lower52_27_ok : Gain.Good bid27Row49_lower52_27 :=
  limit_quote lower52_27_ok (k:=27) (by decide)
private theorem band27Row49_115 :
    Gain.Rows40LowCost.Region bid27Row49_lower52_27 27 25325 29475 121 := by rwk
private def bid27Row49_990 : Gain.Quote := {high990 with k := 27}
private theorem bid27Row49_990_ok : Gain.Good bid27Row49_990 :=
  limit_quote high990_ok (k:=27) (by decide)
private theorem band27Row49_122 :
    Gain.Rows40LowCost.Region bid27Row49_990 27 25475 29475 127 := by rwk
private def bid27Row49_589 : Gain.Quote := {high589 with k := 27}
private theorem bid27Row49_589_ok : Gain.Good bid27Row49_589 :=
  limit_quote high589_ok (k:=27) (by decide)
private theorem band27Row49_128 :
    Gain.Rows40LowCost.Region bid27Row49_589 27 25625 29475 139 := by rwk
private def bid27Row49_639 : Gain.Quote := {high639 with k := 27}
private theorem bid27Row49_639_ok : Gain.Good bid27Row49_639 :=
  limit_quote high639_ok (k:=27) (by decide)
private theorem band27Row49_140 :
    Gain.Rows40LowCost.Region bid27Row49_639 27 25900 29475 152 := by rwk
private def bid27Row49_709 : Gain.Quote := {high709 with k := 27}
private theorem bid27Row49_709_ok : Gain.Good bid27Row49_709 :=
  limit_quote high709_ok (k:=27) (by decide)
private theorem band27Row49_153 :
    Gain.Rows40LowCost.Region bid27Row49_709 27 26225 29475 169 := by rwk
private def bid27Row49_993 : Gain.Quote := {high993 with k := 27}
private theorem bid27Row49_993_ok : Gain.Good bid27Row49_993 :=
  limit_quote high993_ok (k:=27) (by decide)
private theorem band27Row49_170 :
    Gain.Rows40LowCost.Region bid27Row49_993 27 26625 29475 175 := by rwk

theorem range27Row49 (hp : p.σ=5) (hs : 49 ≤ s) (hS : s < 60)
    (hj : 101 ≤ j) (hJ : j ≤ 189) (hg : 980 ≤ spanGap i j)
    (hk : 27 ≤ k) (hK : k ≤ 27) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 79 ≤ i-j := by
    by_contra! hx
    have hm := cornerLower (K:=28) (J:=148) (Z:=79) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 175 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h92 : i-j ≤ 92
  · have hj' := cornerSplitJ (d:=79) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27Row49_79_ok bid27Row49_lower49_27_ok band27Row49_79 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 79 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h111 : i-j ≤ 111
  · have hj' := cornerSplitJ (d:=93) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowerCost.reject hp bid27Row49_lower49_27_ok band27Row49_93 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := cornerSplitJ (d:=112) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_lower51_29_ok band27Row49_112 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h121 : i-j ≤ 121
  · have hj' := cornerSplitJ (d:=115) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_lower52_27_ok band27Row49_115 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := cornerSplitJ (d:=122) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_990_ok band27Row49_122 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h139 : i-j ≤ 139
  · have hj' := cornerSplitJ (d:=128) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_589_ok band27Row49_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h152 : i-j ≤ 152
  · have hj' := cornerSplitJ (d:=140) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_639_ok band27Row49_140 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h169 : i-j ≤ 169
  · have hj' := cornerSplitJ (d:=153) (t:=159) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid27Row49_709_ok band27Row49_153 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := cornerSplitJ (d:=170) (t:=175) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1500 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid27Row49_993_ok band27Row49_170 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below27 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  have hu := below28 hp hr hs hS hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  obtain ⟨hj,hg⟩ := spread27 hp hr hs hS (by omega) (by omega) hn
  by_cases h43 : s < 43
  · exact range27Row40 hp (by omega) h43 hj hJ hg hk (by omega) hd hc hn
  by_cases h49 : s < 49
  · exact range27Row43 hp (by omega) h49 hj hJ hg hk (by omega) hd hc hn
  exact range27Row49 hp (by omega) hS hj hJ hg hk (by omega) hd hc hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- True first-passage candidates, including minimizers other than T(a+q). -/
theorem actual27 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.27 := by
  rcases lt_or_ge a 25 with hx|hx
  · obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ⟨ha.1,hx⟩ ho hq hu hc
    have h' : (k:ℝ) ≤ 26 := by
      exact_mod_cast Nat.le_of_lt_succ (below27 hp (.middle hs hS) hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,h']
  exact Rows60.low_band ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
end
end
