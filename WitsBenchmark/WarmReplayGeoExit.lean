/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoEntry0341

public import WitsBenchmark.V14GeoSliceSum




public import WitsBenchmark.WarmReplayGeoSeed

/- Source module: V14GeoEntry0350 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries350 : inspectAll (fun n => entryTest (350+n)) 9 = true := by decide +kernel

theorem throughEntry359 (n : ℕ) (hn : n < 359) : entryTest n = true := by
  rcases lt_or_ge n 350 with h|h
  · exact throughEntry350 n h
  have ht := inspect_spec (fun m => entryTest (350+m)) checkEntries350 (by omega : n-350 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0359 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries359 : inspectAll (fun n => entryTest (359+n)) 9 = true := by decide +kernel

theorem throughEntry368 (n : ℕ) (hn : n < 368) : entryTest n = true := by
  rcases lt_or_ge n 359 with h|h
  · exact throughEntry359 n h
  have ht := inspect_spec (fun m => entryTest (359+m)) checkEntries359 (by omega : n-359 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0368 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries368 : inspectAll (fun n => entryTest (368+n)) 9 = true := by decide +kernel

theorem throughEntry377 (n : ℕ) (hn : n < 377) : entryTest n = true := by
  rcases lt_or_ge n 368 with h|h
  · exact throughEntry368 n h
  have ht := inspect_spec (fun m => entryTest (368+m)) checkEntries368 (by omega : n-368 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0377 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries377 : inspectAll (fun n => entryTest (377+n)) 9 = true := by decide +kernel

theorem throughEntry386 (n : ℕ) (hn : n < 386) : entryTest n = true := by
  rcases lt_or_ge n 377 with h|h
  · exact throughEntry377 n h
  have ht := inspect_spec (fun m => entryTest (377+m)) checkEntries377 (by omega : n-377 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0386 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries386 : inspectAll (fun n => entryTest (386+n)) 9 = true := by decide +kernel

theorem throughEntry395 (n : ℕ) (hn : n < 395) : entryTest n = true := by
  rcases lt_or_ge n 386 with h|h
  · exact throughEntry386 n h
  have ht := inspect_spec (fun m => entryTest (386+m)) checkEntries386 (by omega : n-386 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0395 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries395 : inspectAll (fun n => entryTest (395+n)) 9 = true := by decide +kernel

theorem throughEntry404 (n : ℕ) (hn : n < 404) : entryTest n = true := by
  rcases lt_or_ge n 395 with h|h
  · exact throughEntry395 n h
  have ht := inspect_spec (fun m => entryTest (395+m)) checkEntries395 (by omega : n-395 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0404 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries404 : inspectAll (fun n => entryTest (404+n)) 9 = true := by decide +kernel

theorem throughEntry413 (n : ℕ) (hn : n < 413) : entryTest n = true := by
  rcases lt_or_ge n 404 with h|h
  · exact throughEntry404 n h
  have ht := inspect_spec (fun m => entryTest (404+m)) checkEntries404 (by omega : n-404 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0413 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries413 : inspectAll (fun n => entryTest (413+n)) 3 = true := by decide +kernel

theorem throughEntry416 (n : ℕ) (hn : n < 416) : entryTest n = true := by
  rcases lt_or_ge n 413 with h|h
  · exact throughEntry413 n h
  have ht := inspect_spec (fun m => entryTest (413+m)) checkEntries413 (by omega : n-413 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

theorem checkEntries416 : inspectAll (fun n => entryTest (416+n)) 3 = true := by decide +kernel

theorem throughEntry419 (n : ℕ) (hn : n < 419) : entryTest n = true := by
  rcases lt_or_ge n 416 with h|h
  · exact throughEntry416 n h
  have ht := inspect_spec (fun m => entryTest (416+m)) checkEntries416 (by omega : n-416 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

theorem checkEntries419 : inspectAll (fun n => entryTest (419+n)) 3 = true := by decide +kernel

theorem throughEntry422 (n : ℕ) (hn : n < 422) : entryTest n = true := by
  rcases lt_or_ge n 419 with h|h
  · exact throughEntry419 n h
  have ht := inspect_spec (fun m => entryTest (419+m)) checkEntries419 (by omega : n-419 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0422 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries422 : inspectAll (fun n => entryTest (422+n)) 3 = true := by decide +kernel

theorem throughEntry425 (n : ℕ) (hn : n < 425) : entryTest n = true := by
  rcases lt_or_ge n 422 with h|h
  · exact throughEntry422 n h
  have ht := inspect_spec (fun m => entryTest (422+m)) checkEntries422 (by omega : n-422 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

theorem checkEntries425 : inspectAll (fun n => entryTest (425+n)) 3 = true := by decide +kernel

theorem throughEntry428 (n : ℕ) (hn : n < 428) : entryTest n = true := by
  rcases lt_or_ge n 425 with h|h
  · exact throughEntry425 n h
  have ht := inspect_spec (fun m => entryTest (425+m)) checkEntries425 (by omega : n-425 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

theorem checkEntries428 : inspectAll (fun n => entryTest (428+n)) 3 = true := by decide +kernel

theorem throughEntry431 (n : ℕ) (hn : n < 431) : entryTest n = true := by
  rcases lt_or_ge n 428 with h|h
  · exact throughEntry428 n h
  have ht := inspect_spec (fun m => entryTest (428+m)) checkEntries428 (by omega : n-428 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPay00 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay0 : inspectAll (fun n => regionPay (0+n)) 11 = true := by decide +kernel

theorem checkedPay11 (n : ℕ) (hn : n < 11) : regionPay n = true := by
  have h : 0 ≤ n := Nat.zero_le _
  have ht := inspect_spec (fun m => regionPay (0+m)) okPay0 (by omega : n-0 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPay11 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay11 : inspectAll (fun n => regionPay (11+n)) 11 = true := by decide +kernel

theorem checkedPay22 (n : ℕ) (hn : n < 22) : regionPay n = true := by
  rcases lt_or_ge n 11 with h|h
  · exact checkedPay11 n h
  have ht := inspect_spec (fun m => regionPay (11+m)) okPay11 (by omega : n-11 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPay22 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay22 : inspectAll (fun n => regionPay (22+n)) 11 = true := by decide +kernel

theorem checkedPay33 (n : ℕ) (hn : n < 33) : regionPay n = true := by
  rcases lt_or_ge n 22 with h|h
  · exact checkedPay22 n h
  have ht := inspect_spec (fun m => regionPay (22+m)) okPay22 (by omega : n-22 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPay33 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay33 : inspectAll (fun n => regionPay (33+n)) 11 = true := by decide +kernel

theorem checkedPay44 (n : ℕ) (hn : n < 44) : regionPay n = true := by
  rcases lt_or_ge n 33 with h|h
  · exact checkedPay33 n h
  have ht := inspect_spec (fun m => regionPay (33+m)) okPay33 (by omega : n-33 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPay44 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay44 : inspectAll (fun n => regionPay (44+n)) 11 = true := by decide +kernel

theorem checkedPay55 (n : ℕ) (hn : n < 55) : regionPay n = true := by
  rcases lt_or_ge n 44 with h|h
  · exact checkedPay44 n h
  have ht := inspect_spec (fun m => regionPay (44+m)) okPay44 (by omega : n-44 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPay55 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay55 : inspectAll (fun n => regionPay (55+n)) 11 = true := by decide +kernel

theorem checkedPay66 (n : ℕ) (hn : n < 66) : regionPay n = true := by
  rcases lt_or_ge n 55 with h|h
  · exact checkedPay55 n h
  have ht := inspect_spec (fun m => regionPay (55+m)) okPay55 (by omega : n-55 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPay66 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay66 : inspectAll (fun n => regionPay (66+n)) 11 = true := by decide +kernel

theorem checkedPay77 (n : ℕ) (hn : n < 77) : regionPay n = true := by
  rcases lt_or_ge n 66 with h|h
  · exact checkedPay66 n h
  have ht := inspect_spec (fun m => regionPay (66+m)) okPay66 (by omega : n-66 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoPay77 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay77 : inspectAll (fun n => regionPay (77+n)) 2 = true := by decide +kernel

theorem checkedPay79 (n : ℕ) (hn : n < 79) : regionPay n = true := by
  rcases lt_or_ge n 77 with h|h
  · exact checkedPay77 n h
  have ht := inspect_spec (fun m => regionPay (77+m)) okPay77 (by omega : n-77 < 2)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoCoverCode -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

def sectorIndex (x y : ℕ) := (0x1010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c00000001010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c00000001010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c00000001010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c00000001010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c00000001010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c00000001010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d01010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d01010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d01010102020202030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d0101010e0e0e0e030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d0f0f0f0e0e0e0e030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d0f0f0f0e0e0e0e030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d0f0f0f0e0e0e0e030303030404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d0f0f0f0e0e0e0e101010100404040404050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c0d0d0d0f0f0f0e0e0e0e101010101111111111050505050505050606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1212120f0f0f0e0e0e0e101010101111111111131313131313130606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1212120f0f0f0e0e0e0e101010101111111111131313131313130606060606060606070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1212120f0f0f0e0e0e0e101010101111111111131313131313131414141414141414070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1212120f0f0f0e0e0e0e101010101111111111131313131313131414141414141414070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1212120f0f0f0e0e0e0e101010101111111111131313131313131414141414141414070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1212120f0f0f0e0e0e0e101010101111111111131313131313131414141414141414070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1212120f0f0f15151515101010101111111111131313131313131414141414141414070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1212120f0f0f15151515101010101111111111131313131313131414141414141414070707070707070708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c12121216161615151515101010101111111111131313131313131414141414141414171717171717171708080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c12121216161615151515101010101111111111131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919190a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1a1a1a16161615151515101010101111111111131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919190a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1a1a1a16161615151515101010101111111111131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919190a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1a1a1a16161615151515101010101111111111131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1a1a1a16161615151515101010101111111111131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1a1a1a161616151515151c1c1c1c1111111111131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1a1a1a161616151515151c1c1c1c1111111111131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1a1a1a161616151515151c1c1c1c1d1d1d1d1d131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0c0c0c0c0c0c0c0c0c1a1a1a161616151515151c1c1c1c1d1d1d1d1d131313131313131414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c1a1a1a161616151515151c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f1414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c1a1a1a161616202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f1414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121161616202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f1414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f1414141414141414171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c212121222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c242424222222202020201c1c1c1c1d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c24242422222220202020252525251d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c24242422222226262626252525251d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171718181818181818181818181819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c24242422222226262626252525251d1d1d1d1d1f1f1f1f1f1f1f2323232323232323171717171717171727272727272727272727272819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0c0c0c0c0c0c0c0c0c0c0c24242429292926262626252525252a2a2a2a2a1f1f1f1f1f1f1f23232323232323232b2b2b2b2b2b2b2b27272727272727272727272819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c24242429292926262626252525252a2a2a2a2a1f1f1f1f1f1f1f23232323232323232b2b2b2b2b2b2b2b27272727272727272727272819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c24242429292926262626252525252a2a2a2a2a1f1f1f1f1f1f1f23232323232323232b2b2b2b2b2b2b2b27272727272727272727272819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c24242429292926262626252525252a2a2a2a2a2d2d2d2d2d2d2d23232323232323232b2b2b2b2b2b2b2b27272727272727272727272819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c2e2e2e29292926262626252525252a2a2a2a2a2d2d2d2d2d2d2d23232323232323232b2b2b2b2b2b2b2b27272727272727272727272819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c2e2e2e29292926262626252525252a2a2a2a2a2d2d2d2d2d2d2d23232323232323232b2b2b2b2b2b2b2b27272727272727272727272819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c2e2e2e29292926262626252525252a2a2a2a2a2d2d2d2d2d2d2d23232323232323232b2b2b2b2b2b2b2b27272727272727272727272819191919191919191919191b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c2e2e2e29292926262626252525252a2a2a2a2a2d2d2d2d2d2d2d23232323232323232b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c2e2e2e29292930303030252525252a2a2a2a2a2d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c2e2e2e29292930303030252525252a2a2a2a2a2d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c33333333343430303030353535352a2a2a2a2a2d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c33333333343430303030353535352a2a2a2a2a2d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c33333333343430303030353535352a2a2a2a2a2d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c36363637343430303030353535352a2a2a2a2a2d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c363636373434303030303535353538383838382d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c363636373434393939393535353538383838382d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c3a3a3a373434393939393535353538383838382d2d2d2d2d2d2d31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232321e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2c2c2c2c2c2c2c2c2c2c2c3a3a3a373434393939393535353538383838383b3b3b3b3b3b3b31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c3d3d3e373f3f393939393535353538383838383b3b3b3b3b3b3b31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c3d3d3e373f3f393939393535353538383838383b3b3b3b3b3b3b31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c40403e373f3f414141414242424238383838383b3b3b3b3b3b3b31313131313131312b2b2b2b2b2b2b2b2727272727272727272727282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c40403e433f3f414141414242424238383838383b3b3b3b3b3b3b313131313131313144444444444444444444444444444444444545282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c46463e433f3f414141414242424238383838383b3b3b3b3b3b3b313131313131313144444444444444444444444444444444444545282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c474848434949494a4a4a424242424b4b4b4b4b3b3b3b3b3b3b3b4c4c4c4c4c4c4c4c44444444444444444444444444444444444545282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c474d4e434949494a4a4a424242424b4b4b4b4b3b3b3b3b3b3b3b4c4c4c4c4c4c4c4c44444444444444444444444444444444444545282f2f2f2f2f2f2f2f2f2f2f3232323232323232323232323232323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c >>> (8*(107*x+y))) % 256


def sectorHit (x y : ℕ) :=
  let k := sectorIndex x y
  decide (k < 79 ∧ iL k ≤ 40+x ∧ 40+x ≤ iH k ∧ jL k ≤ 60+y ∧ 60+y ≤ jH k)

def sectorRow (x : ℕ) := inspectAll (sectorHit x) 107

end Wits.Gaussian.V14.Geo
end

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
