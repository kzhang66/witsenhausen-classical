/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoEntry0341

public import WitsBenchmark.V14GeoSliceSum




public import WitsBenchmark.WarmReplayGeoSeed

public import WitsBenchmark.WarmReplayGeoExitBlock1

/- Source module: BWGeoRegion30 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock30 : inspectAll (fun n => regionTest (30+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough33 (n : ℕ) (hn : n < 33) : regionTest n = true := by
  rcases lt_or_ge n 30 with h|h
  · exact regThrough30 n h
  have ht := inspect_spec (fun m => regionTest (30+m)) regBlock30 (by omega : n-30 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion33 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock33 : inspectAll (fun n => regionTest (33+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough36 (n : ℕ) (hn : n < 36) : regionTest n = true := by
  rcases lt_or_ge n 33 with h|h
  · exact regThrough33 n h
  have ht := inspect_spec (fun m => regionTest (33+m)) regBlock33 (by omega : n-33 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion36 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock36 : inspectAll (fun n => regionTest (36+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough39 (n : ℕ) (hn : n < 39) : regionTest n = true := by
  rcases lt_or_ge n 36 with h|h
  · exact regThrough36 n h
  have ht := inspect_spec (fun m => regionTest (36+m)) regBlock36 (by omega : n-36 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion39 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock39 : inspectAll (fun n => regionTest (39+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough42 (n : ℕ) (hn : n < 42) : regionTest n = true := by
  rcases lt_or_ge n 39 with h|h
  · exact regThrough39 n h
  have ht := inspect_spec (fun m => regionTest (39+m)) regBlock39 (by omega : n-39 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion42 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock42 : inspectAll (fun n => regionTest (42+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough45 (n : ℕ) (hn : n < 45) : regionTest n = true := by
  rcases lt_or_ge n 42 with h|h
  · exact regThrough42 n h
  have ht := inspect_spec (fun m => regionTest (42+m)) regBlock42 (by omega : n-42 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion45 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock45 : inspectAll (fun n => regionTest (45+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough48 (n : ℕ) (hn : n < 48) : regionTest n = true := by
  rcases lt_or_ge n 45 with h|h
  · exact regThrough45 n h
  have ht := inspect_spec (fun m => regionTest (45+m)) regBlock45 (by omega : n-45 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion48 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock48 : inspectAll (fun n => regionTest (48+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough51 (n : ℕ) (hn : n < 51) : regionTest n = true := by
  rcases lt_or_ge n 48 with h|h
  · exact regThrough48 n h
  have ht := inspect_spec (fun m => regionTest (48+m)) regBlock48 (by omega : n-48 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion51 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock51 : inspectAll (fun n => regionTest (51+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough54 (n : ℕ) (hn : n < 54) : regionTest n = true := by
  rcases lt_or_ge n 51 with h|h
  · exact regThrough51 n h
  have ht := inspect_spec (fun m => regionTest (51+m)) regBlock51 (by omega : n-51 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion54 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock54 : inspectAll (fun n => regionTest (54+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough57 (n : ℕ) (hn : n < 57) : regionTest n = true := by
  rcases lt_or_ge n 54 with h|h
  · exact regThrough54 n h
  have ht := inspect_spec (fun m => regionTest (54+m)) regBlock54 (by omega : n-54 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoBoxSavings -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {I J X Y : ℕ}

theorem box_debit (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Sector i j I J) (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J) :
    tableBase*testDebit p X Y ≤ ((boxStage i j I J + boxCode i j I J:ℕ):ℝ) := by
  have hv := box_upper hp hQ hs h hx hy
  rw [show (100:ℝ)*prec = tableBase by rw [tableBase,Nat.cast_mul,Nat.cast_ofNat],
    le_div_iff₀ tableBase_pos,mul_comm] at hv
  rw [testDebit,mul_add,Nat.cast_add]
  exact add_le_add (box_effort hp hQ h hx hy) hv

theorem box_from_digits (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Sector i j I J) (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (ht : ∀ n ≤ 80, (F n:ℝ) ≤ 10^18*f n)
    (hm : (m:ℝ) = tableBase*(x+0.0001))
    (hc : m+(boxStage i j I J + boxCode i j I J) ≤ boxMoney i j I J F) :
    x ≤ tableDelta p X Y f 0 := by
  have hu := box_debit hp hQ hs h hx hy
  have hv := box_total hp hQ h hx hy ht
  have he : (m:ℝ) + ((boxStage i j I J+boxCode i j I J:ℕ):ℝ) ≤ boxMoney i j I J F := by
    exact_mod_cast hc
  apply le_of_mul_le_mul_left _ tableBase_pos
  unfold tableDelta
  linarith only [hv,he,hu,hm]

theorem sector_far (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (hx : X ∈ Icc (iL k) (iH k)) (hy : Y ∈ Icc (jL k) (jH k))
    (ht : regionTest k = true) (hc : regionPay k = true) :
    0.0150 ≤ tableDelta p X Y (farValues Y) 0 := by
  rw [regionTest,decide_eq_true_eq] at ht
  dsimp only [regionPay] at hc
  rw [decide_eq_true_eq,← ht] at hc
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  have h : Sector (iL k) (jL k) (iH k) (jH k) :=
    ⟨h1,h3,h2,h4,hx.1.trans hx.2,hy.1.trans hy.2⟩
  exact box_from_digits hp hQ hs h hx hy (fun n _ => box_far hy.2 n)
    (by norm_num [tableBase,prec]) h5

end Wits.Gaussian.V14.Geo
end
end

/- Source module: BWGeoRegion57 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock57 : inspectAll (fun n => regionTest (57+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough60 (n : ℕ) (hn : n < 60) : regionTest n = true := by
  rcases lt_or_ge n 57 with h|h
  · exact regThrough57 n h
  have ht := inspect_spec (fun m => regionTest (57+m)) regBlock57 (by omega : n-57 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion60 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock60 : inspectAll (fun n => regionTest (60+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough63 (n : ℕ) (hn : n < 63) : regionTest n = true := by
  rcases lt_or_ge n 60 with h|h
  · exact regThrough60 n h
  have ht := inspect_spec (fun m => regionTest (60+m)) regBlock60 (by omega : n-60 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion63 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock63 : inspectAll (fun n => regionTest (63+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough66 (n : ℕ) (hn : n < 66) : regionTest n = true := by
  rcases lt_or_ge n 63 with h|h
  · exact regThrough63 n h
  have ht := inspect_spec (fun m => regionTest (63+m)) regBlock63 (by omega : n-63 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion66 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock66 : inspectAll (fun n => regionTest (66+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough69 (n : ℕ) (hn : n < 69) : regionTest n = true := by
  rcases lt_or_ge n 66 with h|h
  · exact regThrough66 n h
  have ht := inspect_spec (fun m => regionTest (66+m)) regBlock66 (by omega : n-66 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion69 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock69 : inspectAll (fun n => regionTest (69+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough72 (n : ℕ) (hn : n < 72) : regionTest n = true := by
  rcases lt_or_ge n 69 with h|h
  · exact regThrough69 n h
  have ht := inspect_spec (fun m => regionTest (69+m)) regBlock69 (by omega : n-69 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion72 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock72 : inspectAll (fun n => regionTest (72+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough75 (n : ℕ) (hn : n < 75) : regionTest n = true := by
  rcases lt_or_ge n 72 with h|h
  · exact regThrough72 n h
  have ht := inspect_spec (fun m => regionTest (72+m)) regBlock72 (by omega : n-72 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion75 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock75 : inspectAll (fun n => regionTest (75+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough78 (n : ℕ) (hn : n < 78) : regionTest n = true := by
  rcases lt_or_ge n 75 with h|h
  · exact regThrough75 n h
  have ht := inspect_spec (fun m => regionTest (75+m)) regBlock75 (by omega : n-75 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion78 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock78 : inspectAll (fun n => regionTest (78+n)) 1 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough79 (n : ℕ) (hn : n < 79) : regionTest n = true := by
  rcases lt_or_ge n 78 with h|h
  · exact regThrough78 n h
  have ht := inspect_spec (fun m => regionTest (78+m)) regBlock78 (by omega : n-78 < 1)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: WarmReplayGeoExit -/
@[expose] public section

-- V14GeoFarDone 986ab8db89af1ea8a0519396c8b96f81e421e13bfa1a25a598f26675577e58ad
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {X Y : ℕ} {T : ℝ → ℝ}

theorem far_interior (hp : p.σ=5) (hx : X ∈ Icc (40:ℕ) 113) (hy : Y ∈ Icc (60:ℕ) 166) :
    0.0150 ≤ tableDelta p X Y (farValues Y) 0 := by
  obtain ⟨h1,h2⟩ := hx
  obtain ⟨h3,h4⟩ := hy
  have ht := inspect_spec (sectorHit (X-40)) (checkedCover74 _ (by omega)) (by omega : Y-60 < 107)
  dsimp only [sectorHit] at ht
  rw [decide_eq_true_eq,Nat.add_sub_of_le h1,Nat.add_sub_of_le h3] at ht
  obtain ⟨hk,hi,hI,hj,hJ⟩ := ht
  exact sector_far hp tails_verified sheet_verified ⟨hi,hI⟩ ⟨hj,hJ⟩
    (regThrough79 _ hk) (checkedPay79 _ hk)

theorem far_all (hp : p.σ=5) {i j : ℤ} (hi : columnsA i) (hj : columnsQ j) :
    0.0150 ≤ tableDelta p i j (farValues j) 0 := by
  have hl : 40 ≤ i := by exact_mod_cast hi.1
  have hu : i ≤ 113 := by exact_mod_cast hi.2
  have hv : 60 ≤ j := by exact_mod_cast hj.1
  have hw : j ≤ 167 := by exact_mod_cast hj.2
  rcases hw.eq_or_lt with he|he
  · subst j
    simpa only [Int.cast_ofNat] using (final_column hp hi).2
  have ht := far_interior hp (X:=i.toNat) (Y:=j.toNat)
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  rwa [← Int.cast_natCast,← Int.cast_natCast (j.toNat),Int.toNat_of_nonneg (by omega : 0 ≤ i),
    Int.toNat_of_nonneg (by omega : 0 ≤ j)] at ht

variable {F : ℤ → ℤ → ℕ → ℝ}

theorem tables_of_flight (hp : p.σ=5)
    (hr : ∀ α k, columnsDV α k → Flight α k (F α k))
    (hb : ∀ i j α k, columnsA i → columnsQ j → columnsDV α k → retained j α k →
      excluded j α k → ∃ N : ℝ, 0 < N ∧
        0.0035 ≤ tableDelta p i j (F α k) (press p i j α k N)) :
    RealTables p F :=
  ⟨hr, fun _ hi => (final_column hp hi).1, fun _ _ hi hj => far_all hp hi hj, hb⟩

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoExitAll a7edd2170cdd2de29406b1f3380230bd70f0dc646b546197b245aa8861887ef1
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def topTile : Tile := ⟨40,60,126,0,113,167,360,86⟩

def pageLine (a k : ℤ) := certLine a k

theorem strict_ranges {j a k : ℤ} (hj : columnsQ j) (hv : columnsDV a k)
    (hr : retained j a k) : 126 ≤ j+a ∧ j+a ≤ 360 ∧ a ≤ 186 ∧ k ≤ 86 := by
  have ⟨h1,h2,_,h4⟩ := hr
  let t : ℝ := max (max 0 (a:ℝ)) (-a-1)
  have hj' := pow_le_pow_left₀ (by linarith [hj.1] : 0 ≤ (j:ℝ)+1)
    (by linarith [hj.2] : (j:ℝ)+1 ≤ 168) 2
  have ha : (a:ℝ) ≤ t := (le_max_right ..).trans (le_max_left ..)
  have hk := hv.2.1
  have hh : k < 87 := by
    have : (k:ℝ) < 87 := by linarith only [h4,hj',sq_nonneg t]
    exact_mod_cast this
  have ht : a < 187 := by
    by_contra! hx
    have h : (187:ℝ) ≤ a := by exact_mod_cast hx
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 187) (h.trans ha) 2
    linarith only [h4,hk,hj',h']
  exact ⟨by exact_mod_cast (by linarith only [h1] : 126 ≤ (j:ℝ)+a),
    by exact_mod_cast h2,by omega,by omega⟩

theorem exit_all (ht : Settled p topTile) {i j a k : ℤ}
    (hi : columnsA i) (hj : columnsQ j) (hv : columnsDV a k)
    (hr : retained j a k) (he : excluded j a k) :
    ∃ N : ℝ, 0 < N ∧ 0.0035 ≤ tableDelta p i j (pageLine a k) (press p i j a k N) := by
  obtain ⟨h1,h2,h3,h4⟩ := strict_ranges hj hv hr
  have hx : 40 ≤ i ∧ i ≤ 113 := ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩
  have hy : 60 ≤ j ∧ j ≤ 167 := ⟨by exact_mod_cast hj.1,by exact_mod_cast hj.2⟩
  have hk : 0 ≤ k := by exact_mod_cast hv.2.1
  have hx' : i.toNat ∈ Icc (40:ℕ) 113 := ⟨by omega,by omega⟩
  have hy' : j.toNat ∈ Icc (60:ℕ) 167 := ⟨by omega,by omega⟩
  have hz : ((j+a).toNat:ℝ) - j.toNat = a := by
    rw [← Int.cast_natCast,← Int.cast_natCast j.toNat,Int.toNat_of_nonneg (by omega : 0 ≤ j+a),
      Int.toNat_of_nonneg (by omega : 0 ≤ j),Int.cast_add,add_sub_cancel_left]
  have hyz : (j.toNat:ℝ) = j := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have hkz : (k.toNat:ℝ) = k := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hk]
  have hix : (i.toNat:ℝ) = i := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have hs : Subject i.toNat j.toNat (j+a).toNat k.toNat :=
    ⟨hx',hy',by omega,by rwa [hz,hyz,hkz],by rwa [hz,hyz,hkz]⟩
  have hm : Visit topTile i.toNat j.toNat (j+a).toNat k.toNat :=
    ⟨hx',hy',by change _ ∈ Icc 126 360;exact ⟨by omega,by omega⟩,
      by change _ ∈ Icc 0 86;exact ⟨by omega,by omega⟩⟩
  have H := ht _ _ _ _ hs hm
  unfold Outcome at H
  rwa [hz,hix,hyz,hkz] at H

theorem tables_of_settled (hp : p.σ=5) (ht : Settled p topTile) : RealTables p pageLine :=
  tables_of_flight hp (fun _ _ _ => cert_flight _ _) (fun _ _ _ _ hi hj hv => exit_all ht hi hj hv)

end Wits.Gaussian.V14.Geo

end
end
end
