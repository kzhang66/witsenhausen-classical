/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.FW3
public import WitsBenchmark.V14GeoBareBands
public import WitsBenchmark.V14GeoBareSmall


public import WitsBenchmark.WarmReplayGeoExit

public import WitsBenchmark.WarmReplayGeoSeed
public import WitsBenchmark.V14GeoBareAudit
public import WitsBenchmark.V14GeoBarePart0242



public import WitsBenchmark.WarmReplayGeoTablesBlock1

/- Source module: V14GeoBareEntry0872_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify872 : inspectAll (fun n => entryTest (872+n)) 3 = true := Fast.entries_of (g := fun n => 872+n) (by decide +kernel)

theorem throughEntry875 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 875, entryTest i = true := add_checks (p:=entryTest) (throughEntry872 seed) verify872

theorem verify875 : inspectAll (fun n => entryTest (875+n)) 3 = true := Fast.entries_of (g := fun n => 875+n) (by decide +kernel)

theorem throughEntry878 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 878, entryTest i = true := add_checks (p:=entryTest) (throughEntry875 seed) verify875

theorem verify878 : inspectAll (fun n => entryTest (878+n)) 3 = true := Fast.entries_of (g := fun n => 878+n) (by decide +kernel)

theorem throughEntry881 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 881, entryTest i = true := add_checks (p:=entryTest) (throughEntry878 seed) verify878

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0881_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify881 : inspectAll (fun n => entryTest (881+n)) 3 = true := Fast.entries_of (g := fun n => 881+n) (by decide +kernel)

theorem throughEntry884 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 884, entryTest i = true := add_checks (p:=entryTest) (throughEntry881 seed) verify881

theorem verify884 : inspectAll (fun n => entryTest (884+n)) 3 = true := Fast.entries_of (g := fun n => 884+n) (by decide +kernel)

theorem throughEntry887 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 887, entryTest i = true := add_checks (p:=entryTest) (throughEntry884 seed) verify884

theorem verify887 : inspectAll (fun n => entryTest (887+n)) 3 = true := Fast.entries_of (g := fun n => 887+n) (by decide +kernel)

theorem throughEntry890 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 890, entryTest i = true := add_checks (p:=entryTest) (throughEntry887 seed) verify887

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0890_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify890 : inspectAll (fun n => entryTest (890+n)) 3 = true := Fast.entries_of (g := fun n => 890+n) (by decide +kernel)

theorem throughEntry893 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 893, entryTest i = true := add_checks (p:=entryTest) (throughEntry890 seed) verify890

theorem verify893 : inspectAll (fun n => entryTest (893+n)) 3 = true := Fast.entries_of (g := fun n => 893+n) (by decide +kernel)

theorem throughEntry896 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 896, entryTest i = true := add_checks (p:=entryTest) (throughEntry893 seed) verify893

theorem verify896 : inspectAll (fun n => entryTest (896+n)) 3 = true := Fast.entries_of (g := fun n => 896+n) (by decide +kernel)

theorem throughEntry899 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 899, entryTest i = true := add_checks (p:=entryTest) (throughEntry896 seed) verify896

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0899_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify899 : inspectAll (fun n => entryTest (899+n)) 3 = true := Fast.entries_of (g := fun n => 899+n) (by decide +kernel)

theorem throughEntry902 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 902, entryTest i = true := add_checks (p:=entryTest) (throughEntry899 seed) verify899

theorem verify902 : inspectAll (fun n => entryTest (902+n)) 3 = true := Fast.entries_of (g := fun n => 902+n) (by decide +kernel)

theorem throughEntry905 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 905, entryTest i = true := add_checks (p:=entryTest) (throughEntry902 seed) verify902

theorem verify905 : inspectAll (fun n => entryTest (905+n)) 3 = true := Fast.entries_of (g := fun n => 905+n) (by decide +kernel)

theorem throughEntry908 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 908, entryTest i = true := add_checks (p:=entryTest) (throughEntry905 seed) verify905

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0908_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify908 : inspectAll (fun n => entryTest (908+n)) 3 = true := Fast.entries_of (g := fun n => 908+n) (by decide +kernel)

theorem throughEntry911 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 911, entryTest i = true := add_checks (p:=entryTest) (throughEntry908 seed) verify908

theorem verify911 : inspectAll (fun n => entryTest (911+n)) 3 = true := Fast.entries_of (g := fun n => 911+n) (by decide +kernel)

theorem throughEntry914 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 914, entryTest i = true := add_checks (p:=entryTest) (throughEntry911 seed) verify911

theorem verify914 : inspectAll (fun n => entryTest (914+n)) 3 = true := Fast.entries_of (g := fun n => 914+n) (by decide +kernel)

theorem throughEntry917 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 917, entryTest i = true := add_checks (p:=entryTest) (throughEntry914 seed) verify914

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0917_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify917 : inspectAll (fun n => entryTest (917+n)) 3 = true := Fast.entries_of (g := fun n => 917+n) (by decide +kernel)

theorem throughEntry920 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 920, entryTest i = true := add_checks (p:=entryTest) (throughEntry917 seed) verify917

theorem verify920 : inspectAll (fun n => entryTest (920+n)) 3 = true := Fast.entries_of (g := fun n => 920+n) (by decide +kernel)

theorem throughEntry923 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 923, entryTest i = true := add_checks (p:=entryTest) (throughEntry920 seed) verify920

theorem verify923 : inspectAll (fun n => entryTest (923+n)) 3 = true := Fast.entries_of (g := fun n => 923+n) (by decide +kernel)

theorem throughEntry926 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 926, entryTest i = true := add_checks (p:=entryTest) (throughEntry923 seed) verify923

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0926_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify926 : inspectAll (fun n => entryTest (926+n)) 3 = true := Fast.entries_of (g := fun n => 926+n) (by decide +kernel)

theorem throughEntry929 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 929, entryTest i = true := add_checks (p:=entryTest) (throughEntry926 seed) verify926

theorem verify929 : inspectAll (fun n => entryTest (929+n)) 3 = true := Fast.entries_of (g := fun n => 929+n) (by decide +kernel)

theorem throughEntry932 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 932, entryTest i = true := add_checks (p:=entryTest) (throughEntry929 seed) verify929

theorem verify932 : inspectAll (fun n => entryTest (932+n)) 3 = true := Fast.entries_of (g := fun n => 932+n) (by decide +kernel)

theorem throughEntry935 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 935, entryTest i = true := add_checks (p:=entryTest) (throughEntry932 seed) verify932

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0935_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify935 : inspectAll (fun n => entryTest (935+n)) 3 = true := Fast.entries_of (g := fun n => 935+n) (by decide +kernel)

theorem throughEntry938 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 938, entryTest i = true := add_checks (p:=entryTest) (throughEntry935 seed) verify935

theorem verify938 : inspectAll (fun n => entryTest (938+n)) 3 = true := Fast.entries_of (g := fun n => 938+n) (by decide +kernel)

theorem throughEntry941 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 941, entryTest i = true := add_checks (p:=entryTest) (throughEntry938 seed) verify938

theorem verify941 : inspectAll (fun n => entryTest (941+n)) 3 = true := Fast.entries_of (g := fun n => 941+n) (by decide +kernel)

theorem throughEntry944 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 944, entryTest i = true := add_checks (p:=entryTest) (throughEntry941 seed) verify941

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0944_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify944 : inspectAll (fun n => entryTest (944+n)) 3 = true := Fast.entries_of (g := fun n => 944+n) (by decide +kernel)

theorem throughEntry947 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 947, entryTest i = true := add_checks (p:=entryTest) (throughEntry944 seed) verify944

theorem verify947 : inspectAll (fun n => entryTest (947+n)) 3 = true := Fast.entries_of (g := fun n => 947+n) (by decide +kernel)

theorem throughEntry950 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 950, entryTest i = true := add_checks (p:=entryTest) (throughEntry947 seed) verify947

theorem verify950 : inspectAll (fun n => entryTest (950+n)) 3 = true := Fast.entries_of (g := fun n => 950+n) (by decide +kernel)

theorem throughEntry953 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 953, entryTest i = true := add_checks (p:=entryTest) (throughEntry950 seed) verify950

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0953_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify953 : inspectAll (fun n => entryTest (953+n)) 3 = true := Fast.entries_of (g := fun n => 953+n) (by decide +kernel)

theorem throughEntry956 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 956, entryTest i = true := add_checks (p:=entryTest) (throughEntry953 seed) verify953

theorem verify956 : inspectAll (fun n => entryTest (956+n)) 3 = true := Fast.entries_of (g := fun n => 956+n) (by decide +kernel)

theorem throughEntry959 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 959, entryTest i = true := add_checks (p:=entryTest) (throughEntry956 seed) verify956

theorem verify959 : inspectAll (fun n => entryTest (959+n)) 3 = true := Fast.entries_of (g := fun n => 959+n) (by decide +kernel)

theorem throughEntry962 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 962, entryTest i = true := add_checks (p:=entryTest) (throughEntry959 seed) verify959

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0962_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify962 : inspectAll (fun n => entryTest (962+n)) 3 = true := Fast.entries_of (g := fun n => 962+n) (by decide +kernel)

theorem throughEntry965 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 965, entryTest i = true := add_checks (p:=entryTest) (throughEntry962 seed) verify962

theorem verify965 : inspectAll (fun n => entryTest (965+n)) 3 = true := Fast.entries_of (g := fun n => 965+n) (by decide +kernel)

theorem throughEntry968 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 968, entryTest i = true := add_checks (p:=entryTest) (throughEntry965 seed) verify965

theorem verify968 : inspectAll (fun n => entryTest (968+n)) 3 = true := Fast.entries_of (g := fun n => 968+n) (by decide +kernel)

theorem throughEntry971 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 971, entryTest i = true := add_checks (p:=entryTest) (throughEntry968 seed) verify968

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0971_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify971 : inspectAll (fun n => entryTest (971+n)) 3 = true := Fast.entries_of (g := fun n => 971+n) (by decide +kernel)

theorem throughEntry974 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 974, entryTest i = true := add_checks (p:=entryTest) (throughEntry971 seed) verify971

theorem verify974 : inspectAll (fun n => entryTest (974+n)) 3 = true := Fast.entries_of (g := fun n => 974+n) (by decide +kernel)

theorem throughEntry977 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 977, entryTest i = true := add_checks (p:=entryTest) (throughEntry974 seed) verify974

theorem verify977 : inspectAll (fun n => entryTest (977+n)) 3 = true := Fast.entries_of (g := fun n => 977+n) (by decide +kernel)

theorem throughEntry980 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 980, entryTest i = true := add_checks (p:=entryTest) (throughEntry977 seed) verify977

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0980_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify980 : inspectAll (fun n => entryTest (980+n)) 3 = true := Fast.entries_of (g := fun n => 980+n) (by decide +kernel)

theorem throughEntry983 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 983, entryTest i = true := add_checks (p:=entryTest) (throughEntry980 seed) verify980

theorem verify983 : inspectAll (fun n => entryTest (983+n)) 3 = true := Fast.entries_of (g := fun n => 983+n) (by decide +kernel)

theorem throughEntry986 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 986, entryTest i = true := add_checks (p:=entryTest) (throughEntry983 seed) verify983

theorem verify986 : inspectAll (fun n => entryTest (986+n)) 3 = true := Fast.entries_of (g := fun n => 986+n) (by decide +kernel)

theorem throughEntry989 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 989, entryTest i = true := add_checks (p:=entryTest) (throughEntry986 seed) verify986

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0989_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify989 : inspectAll (fun n => entryTest (989+n)) 3 = true := Fast.entries_of (g := fun n => 989+n) (by decide +kernel)

theorem throughEntry992 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 992, entryTest i = true := add_checks (p:=entryTest) (throughEntry989 seed) verify989

theorem verify992 : inspectAll (fun n => entryTest (992+n)) 3 = true := Fast.entries_of (g := fun n => 992+n) (by decide +kernel)

theorem throughEntry995 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 995, entryTest i = true := add_checks (p:=entryTest) (throughEntry992 seed) verify992

theorem verify995 : inspectAll (fun n => entryTest (995+n)) 3 = true := Fast.entries_of (g := fun n => 995+n) (by decide +kernel)

theorem throughEntry998 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 998, entryTest i = true := add_checks (p:=entryTest) (throughEntry995 seed) verify995

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0998_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify998 : inspectAll (fun n => entryTest (998+n)) 3 = true := Fast.entries_of (g := fun n => 998+n) (by decide +kernel)

theorem throughEntry1001 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1001, entryTest i = true := add_checks (p:=entryTest) (throughEntry998 seed) verify998

theorem verify1001 : inspectAll (fun n => entryTest (1001+n)) 3 = true := Fast.entries_of (g := fun n => 1001+n) (by decide +kernel)

theorem throughEntry1004 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1004, entryTest i = true := add_checks (p:=entryTest) (throughEntry1001 seed) verify1001

theorem verify1004 : inspectAll (fun n => entryTest (1004+n)) 3 = true := Fast.entries_of (g := fun n => 1004+n) (by decide +kernel)

theorem throughEntry1007 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1007, entryTest i = true := add_checks (p:=entryTest) (throughEntry1004 seed) verify1004

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1007_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1007 : inspectAll (fun n => entryTest (1007+n)) 3 = true := Fast.entries_of (g := fun n => 1007+n) (by decide +kernel)

theorem throughEntry1010 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1010, entryTest i = true := add_checks (p:=entryTest) (throughEntry1007 seed) verify1007

theorem verify1010 : inspectAll (fun n => entryTest (1010+n)) 3 = true := Fast.entries_of (g := fun n => 1010+n) (by decide +kernel)

theorem throughEntry1013 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1013, entryTest i = true := add_checks (p:=entryTest) (throughEntry1010 seed) verify1010

theorem verify1013 : inspectAll (fun n => entryTest (1013+n)) 3 = true := Fast.entries_of (g := fun n => 1013+n) (by decide +kernel)

theorem throughEntry1016 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1016, entryTest i = true := add_checks (p:=entryTest) (throughEntry1013 seed) verify1013

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1016_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1016 : inspectAll (fun n => entryTest (1016+n)) 3 = true := Fast.entries_of (g := fun n => 1016+n) (by decide +kernel)

theorem throughEntry1019 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1019, entryTest i = true := add_checks (p:=entryTest) (throughEntry1016 seed) verify1016

theorem verify1019 : inspectAll (fun n => entryTest (1019+n)) 3 = true := Fast.entries_of (g := fun n => 1019+n) (by decide +kernel)

theorem throughEntry1022 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1022, entryTest i = true := add_checks (p:=entryTest) (throughEntry1019 seed) verify1019

theorem verify1022 : inspectAll (fun n => entryTest (1022+n)) 3 = true := Fast.entries_of (g := fun n => 1022+n) (by decide +kernel)

theorem throughEntry1025 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1025, entryTest i = true := add_checks (p:=entryTest) (throughEntry1022 seed) verify1022

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1025_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1025 : inspectAll (fun n => entryTest (1025+n)) 3 = true := Fast.entries_of (g := fun n => 1025+n) (by decide +kernel)

theorem throughEntry1028 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1028, entryTest i = true := add_checks (p:=entryTest) (throughEntry1025 seed) verify1025

theorem verify1028 : inspectAll (fun n => entryTest (1028+n)) 3 = true := Fast.entries_of (g := fun n => 1028+n) (by decide +kernel)

theorem throughEntry1031 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1031, entryTest i = true := add_checks (p:=entryTest) (throughEntry1028 seed) verify1028

theorem verify1031 : inspectAll (fun n => entryTest (1031+n)) 3 = true := Fast.entries_of (g := fun n => 1031+n) (by decide +kernel)

theorem throughEntry1034 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1034, entryTest i = true := add_checks (p:=entryTest) (throughEntry1031 seed) verify1031

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1034_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1034 : inspectAll (fun n => entryTest (1034+n)) 3 = true := Fast.entries_of (g := fun n => 1034+n) (by decide +kernel)

theorem throughEntry1037 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1037, entryTest i = true := add_checks (p:=entryTest) (throughEntry1034 seed) verify1034

theorem verify1037 : inspectAll (fun n => entryTest (1037+n)) 3 = true := Fast.entries_of (g := fun n => 1037+n) (by decide +kernel)

theorem throughEntry1040 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1040, entryTest i = true := add_checks (p:=entryTest) (throughEntry1037 seed) verify1037

theorem verify1040 : inspectAll (fun n => entryTest (1040+n)) 3 = true := Fast.entries_of (g := fun n => 1040+n) (by decide +kernel)

theorem throughEntry1043 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1043, entryTest i = true := add_checks (p:=entryTest) (throughEntry1040 seed) verify1040

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1043_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1043 : inspectAll (fun n => entryTest (1043+n)) 3 = true := Fast.entries_of (g := fun n => 1043+n) (by decide +kernel)

theorem throughEntry1046 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1046, entryTest i = true := add_checks (p:=entryTest) (throughEntry1043 seed) verify1043

theorem verify1046 : inspectAll (fun n => entryTest (1046+n)) 3 = true := Fast.entries_of (g := fun n => 1046+n) (by decide +kernel)

theorem throughEntry1049 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1049, entryTest i = true := add_checks (p:=entryTest) (throughEntry1046 seed) verify1046

theorem verify1049 : inspectAll (fun n => entryTest (1049+n)) 3 = true := Fast.entries_of (g := fun n => 1049+n) (by decide +kernel)

theorem throughEntry1052 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1052, entryTest i = true := add_checks (p:=entryTest) (throughEntry1049 seed) verify1049

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareLocks3460 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3460 : inspectAll (fun n => ticketOK (lockAt (3460+n))) 240 = true := by decide +kernel

theorem lockProof3700 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 3700, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3460 seed) verify3460

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareLocks3700 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3700 : inspectAll (fun n => ticketOK (lockAt (3700+n))) 240 = true := by decide +kernel

theorem lockProof3940 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 3940, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3700 seed) verify3700

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareLocks3940 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify3940 : inspectAll (fun n => ticketOK (lockAt (3940+n))) 240 = true := by decide +kernel

theorem lockProof4180 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 4180, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof3940 seed) verify3940

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareLocks4180 -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify4180 : inspectAll (fun n => ticketOK (lockAt (4180+n))) 61 = true := by decide +kernel

theorem lockProof4241 (seed : ∀ i < 3220, ticketOK (lockAt i) = true) :
    ∀ i < 4241, ticketOK (lockAt i) = true := add_checks (p:=(fun i => ticketOK (lockAt i))) (lockProof4180 seed) verify4180

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry1052_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1052 : inspectAll (fun n => entryTest (1052+n)) 3 = true := Fast.entries_of (g := fun n => 1052+n) (by decide +kernel)

theorem throughEntry1055 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1055, entryTest i = true := add_checks (p:=entryTest) (throughEntry1052 seed) verify1052

theorem verify1055 : inspectAll (fun n => entryTest (1055+n)) 3 = true := Fast.entries_of (g := fun n => 1055+n) (by decide +kernel)

theorem throughEntry1058 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1058, entryTest i = true := add_checks (p:=entryTest) (throughEntry1055 seed) verify1055

theorem verify1058 : inspectAll (fun n => entryTest (1058+n)) 3 = true := Fast.entries_of (g := fun n => 1058+n) (by decide +kernel)

theorem throughEntry1061 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1061, entryTest i = true := add_checks (p:=entryTest) (throughEntry1058 seed) verify1058

end Wits.Gaussian.V14.Geo.Bare
end

