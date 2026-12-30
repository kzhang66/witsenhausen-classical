/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoEntry0341

public import WitsBenchmark.V14GeoSliceSum




public import WitsBenchmark.WarmReplayGeoSeed

public import WitsBenchmark.WarmReplayGeoExitBlock0

/- Source module: V14GeoCover00 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover0 : inspectAll (fun n => sectorRow (0+n)) 10 = true := by decide +kernel

theorem checkedCover10 (n : ℕ) (hn : n < 10) : sectorRow n = true := by
  have h : 0 ≤ n := Nat.zero_le _
  have ht := inspect_spec (fun m => sectorRow (0+m)) okCover0 (by omega : n-0 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoCover10 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover10 : inspectAll (fun n => sectorRow (10+n)) 10 = true := by decide +kernel

theorem checkedCover20 (n : ℕ) (hn : n < 20) : sectorRow n = true := by
  rcases lt_or_ge n 10 with h|h
  · exact checkedCover10 n h
  have ht := inspect_spec (fun m => sectorRow (10+m)) okCover10 (by omega : n-10 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoCover20 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover20 : inspectAll (fun n => sectorRow (20+n)) 10 = true := by decide +kernel

theorem checkedCover30 (n : ℕ) (hn : n < 30) : sectorRow n = true := by
  rcases lt_or_ge n 20 with h|h
  · exact checkedCover20 n h
  have ht := inspect_spec (fun m => sectorRow (20+m)) okCover20 (by omega : n-20 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoCover30 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover30 : inspectAll (fun n => sectorRow (30+n)) 10 = true := by decide +kernel

theorem checkedCover40 (n : ℕ) (hn : n < 40) : sectorRow n = true := by
  rcases lt_or_ge n 30 with h|h
  · exact checkedCover30 n h
  have ht := inspect_spec (fun m => sectorRow (30+m)) okCover30 (by omega : n-30 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoCover40 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover40 : inspectAll (fun n => sectorRow (40+n)) 10 = true := by decide +kernel

theorem checkedCover50 (n : ℕ) (hn : n < 50) : sectorRow n = true := by
  rcases lt_or_ge n 40 with h|h
  · exact checkedCover40 n h
  have ht := inspect_spec (fun m => sectorRow (40+m)) okCover40 (by omega : n-40 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoCover50 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover50 : inspectAll (fun n => sectorRow (50+n)) 10 = true := by decide +kernel

theorem checkedCover60 (n : ℕ) (hn : n < 60) : sectorRow n = true := by
  rcases lt_or_ge n 50 with h|h
  · exact checkedCover50 n h
  have ht := inspect_spec (fun m => sectorRow (50+m)) okCover50 (by omega : n-50 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoCover60 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover60 : inspectAll (fun n => sectorRow (60+n)) 10 = true := by decide +kernel

theorem checkedCover70 (n : ℕ) (hn : n < 70) : sectorRow n = true := by
  rcases lt_or_ge n 60 with h|h
  · exact checkedCover60 n h
  have ht := inspect_spec (fun m => sectorRow (60+m)) okCover60 (by omega : n-60 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoCover70 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover70 : inspectAll (fun n => sectorRow (70+n)) 4 = true := by decide +kernel

theorem checkedCover74 (n : ℕ) (hn : n < 74) : sectorRow n = true := by
  rcases lt_or_ge n 70 with h|h
  · exact checkedCover70 n h
  have ht := inspect_spec (fun m => sectorRow (70+m)) okCover70 (by omega : n-70 < 4)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoReg -/
@[expose] public section

/-! `regionTest` from the fast test -/
namespace BW.Geo
open Wits.Gaussian.V14.Geo BW
theorem region_of {a n : Nat} (h : all (fun x => force (Nat.add a x) fun k => bxT (iL k) (jL k) (iH k) (jH k) (regionCost k)) 0 n = true) : inspectAll (fun x => regionTest (a+x)) n = true :=
  inspect_of (fun x hx => by rw [force_eq] at hx; exact decide_eq_true (bxT_ok hx)) h
end BW.Geo
end

/- Source module: BWGeoRegion00 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock0 : inspectAll (fun n => regionTest (0+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough3 (n : ℕ) (hn : n < 3) : regionTest n = true := by
  have h : 0 ≤ n := Nat.zero_le _
  have ht := inspect_spec (fun m => regionTest (0+m)) regBlock0 (by omega : n-0 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion03 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock3 : inspectAll (fun n => regionTest (3+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough6 (n : ℕ) (hn : n < 6) : regionTest n = true := by
  rcases lt_or_ge n 3 with h|h
  · exact regThrough3 n h
  have ht := inspect_spec (fun m => regionTest (3+m)) regBlock3 (by omega : n-3 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion06 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock6 : inspectAll (fun n => regionTest (6+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough9 (n : ℕ) (hn : n < 9) : regionTest n = true := by
  rcases lt_or_ge n 6 with h|h
  · exact regThrough6 n h
  have ht := inspect_spec (fun m => regionTest (6+m)) regBlock6 (by omega : n-6 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion09 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock9 : inspectAll (fun n => regionTest (9+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough12 (n : ℕ) (hn : n < 12) : regionTest n = true := by
  rcases lt_or_ge n 9 with h|h
  · exact regThrough9 n h
  have ht := inspect_spec (fun m => regionTest (9+m)) regBlock9 (by omega : n-9 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion12 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock12 : inspectAll (fun n => regionTest (12+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough15 (n : ℕ) (hn : n < 15) : regionTest n = true := by
  rcases lt_or_ge n 12 with h|h
  · exact regThrough12 n h
  have ht := inspect_spec (fun m => regionTest (12+m)) regBlock12 (by omega : n-12 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion15 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock15 : inspectAll (fun n => regionTest (15+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough18 (n : ℕ) (hn : n < 18) : regionTest n = true := by
  rcases lt_or_ge n 15 with h|h
  · exact regThrough15 n h
  have ht := inspect_spec (fun m => regionTest (15+m)) regBlock15 (by omega : n-15 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion18 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock18 : inspectAll (fun n => regionTest (18+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough21 (n : ℕ) (hn : n < 21) : regionTest n = true := by
  rcases lt_or_ge n 18 with h|h
  · exact regThrough18 n h
  have ht := inspect_spec (fun m => regionTest (18+m)) regBlock18 (by omega : n-18 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion21 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock21 : inspectAll (fun n => regionTest (21+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough24 (n : ℕ) (hn : n < 24) : regionTest n = true := by
  rcases lt_or_ge n 21 with h|h
  · exact regThrough21 n h
  have ht := inspect_spec (fun m => regionTest (21+m)) regBlock21 (by omega : n-21 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion24 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock24 : inspectAll (fun n => regionTest (24+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough27 (n : ℕ) (hn : n < 27) : regionTest n = true := by
  rcases lt_or_ge n 24 with h|h
  · exact regThrough24 n h
  have ht := inspect_spec (fun m => regionTest (24+m)) regBlock24 (by omega : n-24 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: BWGeoRegion27 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock27 : inspectAll (fun n => regionTest (27+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough30 (n : ℕ) (hn : n < 30) : regionTest n = true := by
  rcases lt_or_ge n 27 with h|h
  · exact regThrough27 n h
  have ht := inspect_spec (fun m => regionTest (27+m)) regBlock27 (by omega : n-27 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

