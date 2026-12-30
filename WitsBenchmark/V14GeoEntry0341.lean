/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoEntry0170


/- Source module: V14GeoEntry0179 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries179 : inspectAll (fun n => entryTest (179+n)) 9 = true := by decide +kernel

theorem throughEntry188 (n : ℕ) (hn : n < 188) : entryTest n = true := by
  rcases lt_or_ge n 179 with h|h
  · exact throughEntry179 n h
  have ht := inspect_spec (fun m => entryTest (179+m)) checkEntries179 (by omega : n-179 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0188 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries188 : inspectAll (fun n => entryTest (188+n)) 9 = true := by decide +kernel

theorem throughEntry197 (n : ℕ) (hn : n < 197) : entryTest n = true := by
  rcases lt_or_ge n 188 with h|h
  · exact throughEntry188 n h
  have ht := inspect_spec (fun m => entryTest (188+m)) checkEntries188 (by omega : n-188 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0197 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries197 : inspectAll (fun n => entryTest (197+n)) 9 = true := by decide +kernel

theorem throughEntry206 (n : ℕ) (hn : n < 206) : entryTest n = true := by
  rcases lt_or_ge n 197 with h|h
  · exact throughEntry197 n h
  have ht := inspect_spec (fun m => entryTest (197+m)) checkEntries197 (by omega : n-197 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0206 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries206 : inspectAll (fun n => entryTest (206+n)) 9 = true := by decide +kernel

theorem throughEntry215 (n : ℕ) (hn : n < 215) : entryTest n = true := by
  rcases lt_or_ge n 206 with h|h
  · exact throughEntry206 n h
  have ht := inspect_spec (fun m => entryTest (206+m)) checkEntries206 (by omega : n-206 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0215 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries215 : inspectAll (fun n => entryTest (215+n)) 9 = true := by decide +kernel

theorem throughEntry224 (n : ℕ) (hn : n < 224) : entryTest n = true := by
  rcases lt_or_ge n 215 with h|h
  · exact throughEntry215 n h
  have ht := inspect_spec (fun m => entryTest (215+m)) checkEntries215 (by omega : n-215 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0224 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries224 : inspectAll (fun n => entryTest (224+n)) 9 = true := by decide +kernel

theorem throughEntry233 (n : ℕ) (hn : n < 233) : entryTest n = true := by
  rcases lt_or_ge n 224 with h|h
  · exact throughEntry224 n h
  have ht := inspect_spec (fun m => entryTest (224+m)) checkEntries224 (by omega : n-224 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0233 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries233 : inspectAll (fun n => entryTest (233+n)) 9 = true := by decide +kernel

theorem throughEntry242 (n : ℕ) (hn : n < 242) : entryTest n = true := by
  rcases lt_or_ge n 233 with h|h
  · exact throughEntry233 n h
  have ht := inspect_spec (fun m => entryTest (233+m)) checkEntries233 (by omega : n-233 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0242 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries242 : inspectAll (fun n => entryTest (242+n)) 9 = true := by decide +kernel

theorem throughEntry251 (n : ℕ) (hn : n < 251) : entryTest n = true := by
  rcases lt_or_ge n 242 with h|h
  · exact throughEntry242 n h
  have ht := inspect_spec (fun m => entryTest (242+m)) checkEntries242 (by omega : n-242 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0251 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries251 : inspectAll (fun n => entryTest (251+n)) 9 = true := by decide +kernel

theorem throughEntry260 (n : ℕ) (hn : n < 260) : entryTest n = true := by
  rcases lt_or_ge n 251 with h|h
  · exact throughEntry251 n h
  have ht := inspect_spec (fun m => entryTest (251+m)) checkEntries251 (by omega : n-251 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0260 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries260 : inspectAll (fun n => entryTest (260+n)) 9 = true := by decide +kernel

theorem throughEntry269 (n : ℕ) (hn : n < 269) : entryTest n = true := by
  rcases lt_or_ge n 260 with h|h
  · exact throughEntry260 n h
  have ht := inspect_spec (fun m => entryTest (260+m)) checkEntries260 (by omega : n-260 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0269 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries269 : inspectAll (fun n => entryTest (269+n)) 9 = true := by decide +kernel

theorem throughEntry278 (n : ℕ) (hn : n < 278) : entryTest n = true := by
  rcases lt_or_ge n 269 with h|h
  · exact throughEntry269 n h
  have ht := inspect_spec (fun m => entryTest (269+m)) checkEntries269 (by omega : n-269 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0278 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries278 : inspectAll (fun n => entryTest (278+n)) 9 = true := by decide +kernel

theorem throughEntry287 (n : ℕ) (hn : n < 287) : entryTest n = true := by
  rcases lt_or_ge n 278 with h|h
  · exact throughEntry278 n h
  have ht := inspect_spec (fun m => entryTest (278+m)) checkEntries278 (by omega : n-278 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0287 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries287 : inspectAll (fun n => entryTest (287+n)) 9 = true := by decide +kernel

theorem throughEntry296 (n : ℕ) (hn : n < 296) : entryTest n = true := by
  rcases lt_or_ge n 287 with h|h
  · exact throughEntry287 n h
  have ht := inspect_spec (fun m => entryTest (287+m)) checkEntries287 (by omega : n-287 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0296 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries296 : inspectAll (fun n => entryTest (296+n)) 9 = true := by decide +kernel

theorem throughEntry305 (n : ℕ) (hn : n < 305) : entryTest n = true := by
  rcases lt_or_ge n 296 with h|h
  · exact throughEntry296 n h
  have ht := inspect_spec (fun m => entryTest (296+m)) checkEntries296 (by omega : n-296 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0305 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries305 : inspectAll (fun n => entryTest (305+n)) 9 = true := by decide +kernel

theorem throughEntry314 (n : ℕ) (hn : n < 314) : entryTest n = true := by
  rcases lt_or_ge n 305 with h|h
  · exact throughEntry305 n h
  have ht := inspect_spec (fun m => entryTest (305+m)) checkEntries305 (by omega : n-305 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0314 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries314 : inspectAll (fun n => entryTest (314+n)) 9 = true := by decide +kernel

theorem throughEntry323 (n : ℕ) (hn : n < 323) : entryTest n = true := by
  rcases lt_or_ge n 314 with h|h
  · exact throughEntry314 n h
  have ht := inspect_spec (fun m => entryTest (314+m)) checkEntries314 (by omega : n-314 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0323 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries323 : inspectAll (fun n => entryTest (323+n)) 9 = true := by decide +kernel

theorem throughEntry332 (n : ℕ) (hn : n < 332) : entryTest n = true := by
  rcases lt_or_ge n 323 with h|h
  · exact throughEntry323 n h
  have ht := inspect_spec (fun m => entryTest (323+m)) checkEntries323 (by omega : n-323 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0332 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries332 : inspectAll (fun n => entryTest (332+n)) 9 = true := by decide +kernel

theorem throughEntry341 (n : ℕ) (hn : n < 341) : entryTest n = true := by
  rcases lt_or_ge n 332 with h|h
  · exact throughEntry332 n h
  have ht := inspect_spec (fun m => entryTest (332+m)) checkEntries332 (by omega : n-332 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0341 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries341 : inspectAll (fun n => entryTest (341+n)) 9 = true := by decide +kernel

theorem throughEntry350 (n : ℕ) (hn : n < 350) : entryTest n = true := by
  rcases lt_or_ge n 341 with h|h
  · exact throughEntry341 n h
  have ht := inspect_spec (fun m => entryTest (341+m)) checkEntries341 (by omega : n-341 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end
