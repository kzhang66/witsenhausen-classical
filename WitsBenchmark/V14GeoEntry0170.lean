/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoSliceSum


/- Source module: V14GeoEntry0008 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries8 : inspectAll (fun n => entryTest (8+n)) 9 = true := by decide +kernel

theorem throughEntry17 (n : ℕ) (hn : n < 17) : entryTest n = true := by
  rcases lt_or_ge n 8 with h|h
  · exact throughEntry8 n h
  have ht := inspect_spec (fun m => entryTest (8+m)) checkEntries8 (by omega : n-8 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0017 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries17 : inspectAll (fun n => entryTest (17+n)) 9 = true := by decide +kernel

theorem throughEntry26 (n : ℕ) (hn : n < 26) : entryTest n = true := by
  rcases lt_or_ge n 17 with h|h
  · exact throughEntry17 n h
  have ht := inspect_spec (fun m => entryTest (17+m)) checkEntries17 (by omega : n-17 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0026 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries26 : inspectAll (fun n => entryTest (26+n)) 9 = true := by decide +kernel

theorem throughEntry35 (n : ℕ) (hn : n < 35) : entryTest n = true := by
  rcases lt_or_ge n 26 with h|h
  · exact throughEntry26 n h
  have ht := inspect_spec (fun m => entryTest (26+m)) checkEntries26 (by omega : n-26 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0035 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries35 : inspectAll (fun n => entryTest (35+n)) 9 = true := by decide +kernel

theorem throughEntry44 (n : ℕ) (hn : n < 44) : entryTest n = true := by
  rcases lt_or_ge n 35 with h|h
  · exact throughEntry35 n h
  have ht := inspect_spec (fun m => entryTest (35+m)) checkEntries35 (by omega : n-35 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0044 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries44 : inspectAll (fun n => entryTest (44+n)) 9 = true := by decide +kernel

theorem throughEntry53 (n : ℕ) (hn : n < 53) : entryTest n = true := by
  rcases lt_or_ge n 44 with h|h
  · exact throughEntry44 n h
  have ht := inspect_spec (fun m => entryTest (44+m)) checkEntries44 (by omega : n-44 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0053 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries53 : inspectAll (fun n => entryTest (53+n)) 9 = true := by decide +kernel

theorem throughEntry62 (n : ℕ) (hn : n < 62) : entryTest n = true := by
  rcases lt_or_ge n 53 with h|h
  · exact throughEntry53 n h
  have ht := inspect_spec (fun m => entryTest (53+m)) checkEntries53 (by omega : n-53 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0062 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries62 : inspectAll (fun n => entryTest (62+n)) 9 = true := by decide +kernel

theorem throughEntry71 (n : ℕ) (hn : n < 71) : entryTest n = true := by
  rcases lt_or_ge n 62 with h|h
  · exact throughEntry62 n h
  have ht := inspect_spec (fun m => entryTest (62+m)) checkEntries62 (by omega : n-62 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0071 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries71 : inspectAll (fun n => entryTest (71+n)) 9 = true := by decide +kernel

theorem throughEntry80 (n : ℕ) (hn : n < 80) : entryTest n = true := by
  rcases lt_or_ge n 71 with h|h
  · exact throughEntry71 n h
  have ht := inspect_spec (fun m => entryTest (71+m)) checkEntries71 (by omega : n-71 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0080 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries80 : inspectAll (fun n => entryTest (80+n)) 9 = true := by decide +kernel

theorem throughEntry89 (n : ℕ) (hn : n < 89) : entryTest n = true := by
  rcases lt_or_ge n 80 with h|h
  · exact throughEntry80 n h
  have ht := inspect_spec (fun m => entryTest (80+m)) checkEntries80 (by omega : n-80 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0089 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries89 : inspectAll (fun n => entryTest (89+n)) 9 = true := by decide +kernel

theorem throughEntry98 (n : ℕ) (hn : n < 98) : entryTest n = true := by
  rcases lt_or_ge n 89 with h|h
  · exact throughEntry89 n h
  have ht := inspect_spec (fun m => entryTest (89+m)) checkEntries89 (by omega : n-89 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0098 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries98 : inspectAll (fun n => entryTest (98+n)) 9 = true := by decide +kernel

theorem throughEntry107 (n : ℕ) (hn : n < 107) : entryTest n = true := by
  rcases lt_or_ge n 98 with h|h
  · exact throughEntry98 n h
  have ht := inspect_spec (fun m => entryTest (98+m)) checkEntries98 (by omega : n-98 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0107 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries107 : inspectAll (fun n => entryTest (107+n)) 9 = true := by decide +kernel

theorem throughEntry116 (n : ℕ) (hn : n < 116) : entryTest n = true := by
  rcases lt_or_ge n 107 with h|h
  · exact throughEntry107 n h
  have ht := inspect_spec (fun m => entryTest (107+m)) checkEntries107 (by omega : n-107 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0116 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries116 : inspectAll (fun n => entryTest (116+n)) 9 = true := by decide +kernel

theorem throughEntry125 (n : ℕ) (hn : n < 125) : entryTest n = true := by
  rcases lt_or_ge n 116 with h|h
  · exact throughEntry116 n h
  have ht := inspect_spec (fun m => entryTest (116+m)) checkEntries116 (by omega : n-116 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0125 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries125 : inspectAll (fun n => entryTest (125+n)) 9 = true := by decide +kernel

theorem throughEntry134 (n : ℕ) (hn : n < 134) : entryTest n = true := by
  rcases lt_or_ge n 125 with h|h
  · exact throughEntry125 n h
  have ht := inspect_spec (fun m => entryTest (125+m)) checkEntries125 (by omega : n-125 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0134 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries134 : inspectAll (fun n => entryTest (134+n)) 9 = true := by decide +kernel

theorem throughEntry143 (n : ℕ) (hn : n < 143) : entryTest n = true := by
  rcases lt_or_ge n 134 with h|h
  · exact throughEntry134 n h
  have ht := inspect_spec (fun m => entryTest (134+m)) checkEntries134 (by omega : n-134 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0143 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries143 : inspectAll (fun n => entryTest (143+n)) 9 = true := by decide +kernel

theorem throughEntry152 (n : ℕ) (hn : n < 152) : entryTest n = true := by
  rcases lt_or_ge n 143 with h|h
  · exact throughEntry143 n h
  have ht := inspect_spec (fun m => entryTest (143+m)) checkEntries143 (by omega : n-143 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0152 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries152 : inspectAll (fun n => entryTest (152+n)) 9 = true := by decide +kernel

theorem throughEntry161 (n : ℕ) (hn : n < 161) : entryTest n = true := by
  rcases lt_or_ge n 152 with h|h
  · exact throughEntry152 n h
  have ht := inspect_spec (fun m => entryTest (152+m)) checkEntries152 (by omega : n-152 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0161 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries161 : inspectAll (fun n => entryTest (161+n)) 9 = true := by decide +kernel

theorem throughEntry170 (n : ℕ) (hn : n < 170) : entryTest n = true := by
  rcases lt_or_ge n 161 with h|h
  · exact throughEntry161 n h
  have ht := inspect_spec (fun m => entryTest (161+m)) checkEntries161 (by omega : n-161 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end

/- Source module: V14GeoEntry0170 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries170 : inspectAll (fun n => entryTest (170+n)) 9 = true := by decide +kernel

theorem throughEntry179 (n : ℕ) (hn : n < 179) : entryTest n = true := by
  rcases lt_or_ge n 170 with h|h
  · exact throughEntry170 n h
  have ht := inspect_spec (fun m => entryTest (170+m)) checkEntries170 (by omega : n-170 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
end
