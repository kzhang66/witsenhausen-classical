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



public import WitsBenchmark.WarmReplayGeoTablesBlock0

/- Source module: V14GeoBareEntry0647_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify647 : inspectAll (fun n => entryTest (647+n)) 3 = true := Fast.entries_of (g := fun n => 647+n) (by decide +kernel)

theorem throughEntry650 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 650, entryTest i = true := add_checks (p:=entryTest) (throughEntry647 seed) verify647

theorem verify650 : inspectAll (fun n => entryTest (650+n)) 3 = true := Fast.entries_of (g := fun n => 650+n) (by decide +kernel)

theorem throughEntry653 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 653, entryTest i = true := add_checks (p:=entryTest) (throughEntry650 seed) verify650

theorem verify653 : inspectAll (fun n => entryTest (653+n)) 3 = true := Fast.entries_of (g := fun n => 653+n) (by decide +kernel)

theorem throughEntry656 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 656, entryTest i = true := add_checks (p:=entryTest) (throughEntry653 seed) verify653

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0656_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify656 : inspectAll (fun n => entryTest (656+n)) 3 = true := Fast.entries_of (g := fun n => 656+n) (by decide +kernel)

theorem throughEntry659 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 659, entryTest i = true := add_checks (p:=entryTest) (throughEntry656 seed) verify656

theorem verify659 : inspectAll (fun n => entryTest (659+n)) 3 = true := Fast.entries_of (g := fun n => 659+n) (by decide +kernel)

theorem throughEntry662 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 662, entryTest i = true := add_checks (p:=entryTest) (throughEntry659 seed) verify659

theorem verify662 : inspectAll (fun n => entryTest (662+n)) 3 = true := Fast.entries_of (g := fun n => 662+n) (by decide +kernel)

theorem throughEntry665 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 665, entryTest i = true := add_checks (p:=entryTest) (throughEntry662 seed) verify662

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0665_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify665 : inspectAll (fun n => entryTest (665+n)) 3 = true := Fast.entries_of (g := fun n => 665+n) (by decide +kernel)

theorem throughEntry668 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 668, entryTest i = true := add_checks (p:=entryTest) (throughEntry665 seed) verify665

theorem verify668 : inspectAll (fun n => entryTest (668+n)) 3 = true := Fast.entries_of (g := fun n => 668+n) (by decide +kernel)

theorem throughEntry671 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 671, entryTest i = true := add_checks (p:=entryTest) (throughEntry668 seed) verify668

theorem verify671 : inspectAll (fun n => entryTest (671+n)) 3 = true := Fast.entries_of (g := fun n => 671+n) (by decide +kernel)

theorem throughEntry674 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 674, entryTest i = true := add_checks (p:=entryTest) (throughEntry671 seed) verify671

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0674_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify674 : inspectAll (fun n => entryTest (674+n)) 3 = true := Fast.entries_of (g := fun n => 674+n) (by decide +kernel)

theorem throughEntry677 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 677, entryTest i = true := add_checks (p:=entryTest) (throughEntry674 seed) verify674

theorem verify677 : inspectAll (fun n => entryTest (677+n)) 3 = true := Fast.entries_of (g := fun n => 677+n) (by decide +kernel)

theorem throughEntry680 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 680, entryTest i = true := add_checks (p:=entryTest) (throughEntry677 seed) verify677

theorem verify680 : inspectAll (fun n => entryTest (680+n)) 3 = true := Fast.entries_of (g := fun n => 680+n) (by decide +kernel)

theorem throughEntry683 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 683, entryTest i = true := add_checks (p:=entryTest) (throughEntry680 seed) verify680

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0683_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify683 : inspectAll (fun n => entryTest (683+n)) 3 = true := Fast.entries_of (g := fun n => 683+n) (by decide +kernel)

theorem throughEntry686 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 686, entryTest i = true := add_checks (p:=entryTest) (throughEntry683 seed) verify683

theorem verify686 : inspectAll (fun n => entryTest (686+n)) 3 = true := Fast.entries_of (g := fun n => 686+n) (by decide +kernel)

theorem throughEntry689 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 689, entryTest i = true := add_checks (p:=entryTest) (throughEntry686 seed) verify686

theorem verify689 : inspectAll (fun n => entryTest (689+n)) 3 = true := Fast.entries_of (g := fun n => 689+n) (by decide +kernel)

theorem throughEntry692 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 692, entryTest i = true := add_checks (p:=entryTest) (throughEntry689 seed) verify689

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0692_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify692 : inspectAll (fun n => entryTest (692+n)) 3 = true := Fast.entries_of (g := fun n => 692+n) (by decide +kernel)

theorem throughEntry695 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 695, entryTest i = true := add_checks (p:=entryTest) (throughEntry692 seed) verify692

theorem verify695 : inspectAll (fun n => entryTest (695+n)) 3 = true := Fast.entries_of (g := fun n => 695+n) (by decide +kernel)

theorem throughEntry698 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 698, entryTest i = true := add_checks (p:=entryTest) (throughEntry695 seed) verify695

theorem verify698 : inspectAll (fun n => entryTest (698+n)) 3 = true := Fast.entries_of (g := fun n => 698+n) (by decide +kernel)

theorem throughEntry701 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 701, entryTest i = true := add_checks (p:=entryTest) (throughEntry698 seed) verify698

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0701_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify701 : inspectAll (fun n => entryTest (701+n)) 3 = true := Fast.entries_of (g := fun n => 701+n) (by decide +kernel)

theorem throughEntry704 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 704, entryTest i = true := add_checks (p:=entryTest) (throughEntry701 seed) verify701

theorem verify704 : inspectAll (fun n => entryTest (704+n)) 3 = true := Fast.entries_of (g := fun n => 704+n) (by decide +kernel)

theorem throughEntry707 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 707, entryTest i = true := add_checks (p:=entryTest) (throughEntry704 seed) verify704

theorem verify707 : inspectAll (fun n => entryTest (707+n)) 3 = true := Fast.entries_of (g := fun n => 707+n) (by decide +kernel)

theorem throughEntry710 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 710, entryTest i = true := add_checks (p:=entryTest) (throughEntry707 seed) verify707

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0710_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify710 : inspectAll (fun n => entryTest (710+n)) 3 = true := Fast.entries_of (g := fun n => 710+n) (by decide +kernel)

theorem throughEntry713 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 713, entryTest i = true := add_checks (p:=entryTest) (throughEntry710 seed) verify710

theorem verify713 : inspectAll (fun n => entryTest (713+n)) 3 = true := Fast.entries_of (g := fun n => 713+n) (by decide +kernel)

theorem throughEntry716 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 716, entryTest i = true := add_checks (p:=entryTest) (throughEntry713 seed) verify713

theorem verify716 : inspectAll (fun n => entryTest (716+n)) 3 = true := Fast.entries_of (g := fun n => 716+n) (by decide +kernel)

theorem throughEntry719 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 719, entryTest i = true := add_checks (p:=entryTest) (throughEntry716 seed) verify716

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0719_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify719 : inspectAll (fun n => entryTest (719+n)) 3 = true := Fast.entries_of (g := fun n => 719+n) (by decide +kernel)

theorem throughEntry722 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 722, entryTest i = true := add_checks (p:=entryTest) (throughEntry719 seed) verify719

theorem verify722 : inspectAll (fun n => entryTest (722+n)) 3 = true := Fast.entries_of (g := fun n => 722+n) (by decide +kernel)

theorem throughEntry725 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 725, entryTest i = true := add_checks (p:=entryTest) (throughEntry722 seed) verify722

theorem verify725 : inspectAll (fun n => entryTest (725+n)) 3 = true := Fast.entries_of (g := fun n => 725+n) (by decide +kernel)

theorem throughEntry728 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 728, entryTest i = true := add_checks (p:=entryTest) (throughEntry725 seed) verify725

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0728_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify728 : inspectAll (fun n => entryTest (728+n)) 3 = true := Fast.entries_of (g := fun n => 728+n) (by decide +kernel)

theorem throughEntry731 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 731, entryTest i = true := add_checks (p:=entryTest) (throughEntry728 seed) verify728

theorem verify731 : inspectAll (fun n => entryTest (731+n)) 3 = true := Fast.entries_of (g := fun n => 731+n) (by decide +kernel)

theorem throughEntry734 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 734, entryTest i = true := add_checks (p:=entryTest) (throughEntry731 seed) verify731

theorem verify734 : inspectAll (fun n => entryTest (734+n)) 3 = true := Fast.entries_of (g := fun n => 734+n) (by decide +kernel)

theorem throughEntry737 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 737, entryTest i = true := add_checks (p:=entryTest) (throughEntry734 seed) verify734

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0737_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify737 : inspectAll (fun n => entryTest (737+n)) 3 = true := Fast.entries_of (g := fun n => 737+n) (by decide +kernel)

theorem throughEntry740 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 740, entryTest i = true := add_checks (p:=entryTest) (throughEntry737 seed) verify737

theorem verify740 : inspectAll (fun n => entryTest (740+n)) 3 = true := Fast.entries_of (g := fun n => 740+n) (by decide +kernel)

theorem throughEntry743 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 743, entryTest i = true := add_checks (p:=entryTest) (throughEntry740 seed) verify740

theorem verify743 : inspectAll (fun n => entryTest (743+n)) 3 = true := Fast.entries_of (g := fun n => 743+n) (by decide +kernel)

theorem throughEntry746 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 746, entryTest i = true := add_checks (p:=entryTest) (throughEntry743 seed) verify743

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0746_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify746 : inspectAll (fun n => entryTest (746+n)) 3 = true := Fast.entries_of (g := fun n => 746+n) (by decide +kernel)

theorem throughEntry749 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 749, entryTest i = true := add_checks (p:=entryTest) (throughEntry746 seed) verify746

theorem verify749 : inspectAll (fun n => entryTest (749+n)) 3 = true := Fast.entries_of (g := fun n => 749+n) (by decide +kernel)

theorem throughEntry752 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 752, entryTest i = true := add_checks (p:=entryTest) (throughEntry749 seed) verify749

theorem verify752 : inspectAll (fun n => entryTest (752+n)) 3 = true := Fast.entries_of (g := fun n => 752+n) (by decide +kernel)

theorem throughEntry755 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 755, entryTest i = true := add_checks (p:=entryTest) (throughEntry752 seed) verify752

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0755_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify755 : inspectAll (fun n => entryTest (755+n)) 3 = true := Fast.entries_of (g := fun n => 755+n) (by decide +kernel)

theorem throughEntry758 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 758, entryTest i = true := add_checks (p:=entryTest) (throughEntry755 seed) verify755

theorem verify758 : inspectAll (fun n => entryTest (758+n)) 3 = true := Fast.entries_of (g := fun n => 758+n) (by decide +kernel)

theorem throughEntry761 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 761, entryTest i = true := add_checks (p:=entryTest) (throughEntry758 seed) verify758

theorem verify761 : inspectAll (fun n => entryTest (761+n)) 3 = true := Fast.entries_of (g := fun n => 761+n) (by decide +kernel)

theorem throughEntry764 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 764, entryTest i = true := add_checks (p:=entryTest) (throughEntry761 seed) verify761

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0764_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify764 : inspectAll (fun n => entryTest (764+n)) 3 = true := Fast.entries_of (g := fun n => 764+n) (by decide +kernel)

theorem throughEntry767 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 767, entryTest i = true := add_checks (p:=entryTest) (throughEntry764 seed) verify764

theorem verify767 : inspectAll (fun n => entryTest (767+n)) 3 = true := Fast.entries_of (g := fun n => 767+n) (by decide +kernel)

theorem throughEntry770 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 770, entryTest i = true := add_checks (p:=entryTest) (throughEntry767 seed) verify767

theorem verify770 : inspectAll (fun n => entryTest (770+n)) 3 = true := Fast.entries_of (g := fun n => 770+n) (by decide +kernel)

theorem throughEntry773 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 773, entryTest i = true := add_checks (p:=entryTest) (throughEntry770 seed) verify770

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0773_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify773 : inspectAll (fun n => entryTest (773+n)) 3 = true := Fast.entries_of (g := fun n => 773+n) (by decide +kernel)

theorem throughEntry776 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 776, entryTest i = true := add_checks (p:=entryTest) (throughEntry773 seed) verify773

theorem verify776 : inspectAll (fun n => entryTest (776+n)) 3 = true := Fast.entries_of (g := fun n => 776+n) (by decide +kernel)

theorem throughEntry779 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 779, entryTest i = true := add_checks (p:=entryTest) (throughEntry776 seed) verify776

theorem verify779 : inspectAll (fun n => entryTest (779+n)) 3 = true := Fast.entries_of (g := fun n => 779+n) (by decide +kernel)

theorem throughEntry782 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 782, entryTest i = true := add_checks (p:=entryTest) (throughEntry779 seed) verify779

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0782_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify782 : inspectAll (fun n => entryTest (782+n)) 3 = true := Fast.entries_of (g := fun n => 782+n) (by decide +kernel)

theorem throughEntry785 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 785, entryTest i = true := add_checks (p:=entryTest) (throughEntry782 seed) verify782

theorem verify785 : inspectAll (fun n => entryTest (785+n)) 3 = true := Fast.entries_of (g := fun n => 785+n) (by decide +kernel)

theorem throughEntry788 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 788, entryTest i = true := add_checks (p:=entryTest) (throughEntry785 seed) verify785

theorem verify788 : inspectAll (fun n => entryTest (788+n)) 3 = true := Fast.entries_of (g := fun n => 788+n) (by decide +kernel)

theorem throughEntry791 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 791, entryTest i = true := add_checks (p:=entryTest) (throughEntry788 seed) verify788

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0791_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify791 : inspectAll (fun n => entryTest (791+n)) 3 = true := Fast.entries_of (g := fun n => 791+n) (by decide +kernel)

theorem throughEntry794 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 794, entryTest i = true := add_checks (p:=entryTest) (throughEntry791 seed) verify791

theorem verify794 : inspectAll (fun n => entryTest (794+n)) 3 = true := Fast.entries_of (g := fun n => 794+n) (by decide +kernel)

theorem throughEntry797 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 797, entryTest i = true := add_checks (p:=entryTest) (throughEntry794 seed) verify794

theorem verify797 : inspectAll (fun n => entryTest (797+n)) 3 = true := Fast.entries_of (g := fun n => 797+n) (by decide +kernel)

theorem throughEntry800 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 800, entryTest i = true := add_checks (p:=entryTest) (throughEntry797 seed) verify797

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0800_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify800 : inspectAll (fun n => entryTest (800+n)) 3 = true := Fast.entries_of (g := fun n => 800+n) (by decide +kernel)

theorem throughEntry803 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 803, entryTest i = true := add_checks (p:=entryTest) (throughEntry800 seed) verify800

theorem verify803 : inspectAll (fun n => entryTest (803+n)) 3 = true := Fast.entries_of (g := fun n => 803+n) (by decide +kernel)

theorem throughEntry806 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 806, entryTest i = true := add_checks (p:=entryTest) (throughEntry803 seed) verify803

theorem verify806 : inspectAll (fun n => entryTest (806+n)) 3 = true := Fast.entries_of (g := fun n => 806+n) (by decide +kernel)

theorem throughEntry809 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 809, entryTest i = true := add_checks (p:=entryTest) (throughEntry806 seed) verify806

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0809_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify809 : inspectAll (fun n => entryTest (809+n)) 3 = true := Fast.entries_of (g := fun n => 809+n) (by decide +kernel)

theorem throughEntry812 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 812, entryTest i = true := add_checks (p:=entryTest) (throughEntry809 seed) verify809

theorem verify812 : inspectAll (fun n => entryTest (812+n)) 3 = true := Fast.entries_of (g := fun n => 812+n) (by decide +kernel)

theorem throughEntry815 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 815, entryTest i = true := add_checks (p:=entryTest) (throughEntry812 seed) verify812

theorem verify815 : inspectAll (fun n => entryTest (815+n)) 3 = true := Fast.entries_of (g := fun n => 815+n) (by decide +kernel)

theorem throughEntry818 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 818, entryTest i = true := add_checks (p:=entryTest) (throughEntry815 seed) verify815

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0818_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify818 : inspectAll (fun n => entryTest (818+n)) 3 = true := Fast.entries_of (g := fun n => 818+n) (by decide +kernel)

theorem throughEntry821 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 821, entryTest i = true := add_checks (p:=entryTest) (throughEntry818 seed) verify818

theorem verify821 : inspectAll (fun n => entryTest (821+n)) 3 = true := Fast.entries_of (g := fun n => 821+n) (by decide +kernel)

theorem throughEntry824 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 824, entryTest i = true := add_checks (p:=entryTest) (throughEntry821 seed) verify821

theorem verify824 : inspectAll (fun n => entryTest (824+n)) 3 = true := Fast.entries_of (g := fun n => 824+n) (by decide +kernel)

theorem throughEntry827 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 827, entryTest i = true := add_checks (p:=entryTest) (throughEntry824 seed) verify824

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0827_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify827 : inspectAll (fun n => entryTest (827+n)) 3 = true := Fast.entries_of (g := fun n => 827+n) (by decide +kernel)

theorem throughEntry830 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 830, entryTest i = true := add_checks (p:=entryTest) (throughEntry827 seed) verify827

theorem verify830 : inspectAll (fun n => entryTest (830+n)) 3 = true := Fast.entries_of (g := fun n => 830+n) (by decide +kernel)

theorem throughEntry833 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 833, entryTest i = true := add_checks (p:=entryTest) (throughEntry830 seed) verify830

theorem verify833 : inspectAll (fun n => entryTest (833+n)) 3 = true := Fast.entries_of (g := fun n => 833+n) (by decide +kernel)

theorem throughEntry836 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 836, entryTest i = true := add_checks (p:=entryTest) (throughEntry833 seed) verify833

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0836_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify836 : inspectAll (fun n => entryTest (836+n)) 3 = true := Fast.entries_of (g := fun n => 836+n) (by decide +kernel)

theorem throughEntry839 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 839, entryTest i = true := add_checks (p:=entryTest) (throughEntry836 seed) verify836

theorem verify839 : inspectAll (fun n => entryTest (839+n)) 3 = true := Fast.entries_of (g := fun n => 839+n) (by decide +kernel)

theorem throughEntry842 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 842, entryTest i = true := add_checks (p:=entryTest) (throughEntry839 seed) verify839

theorem verify842 : inspectAll (fun n => entryTest (842+n)) 3 = true := Fast.entries_of (g := fun n => 842+n) (by decide +kernel)

theorem throughEntry845 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 845, entryTest i = true := add_checks (p:=entryTest) (throughEntry842 seed) verify842

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0845_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify845 : inspectAll (fun n => entryTest (845+n)) 3 = true := Fast.entries_of (g := fun n => 845+n) (by decide +kernel)

theorem throughEntry848 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 848, entryTest i = true := add_checks (p:=entryTest) (throughEntry845 seed) verify845

theorem verify848 : inspectAll (fun n => entryTest (848+n)) 3 = true := Fast.entries_of (g := fun n => 848+n) (by decide +kernel)

theorem throughEntry851 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 851, entryTest i = true := add_checks (p:=entryTest) (throughEntry848 seed) verify848

theorem verify851 : inspectAll (fun n => entryTest (851+n)) 3 = true := Fast.entries_of (g := fun n => 851+n) (by decide +kernel)

theorem throughEntry854 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 854, entryTest i = true := add_checks (p:=entryTest) (throughEntry851 seed) verify851

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0854_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify854 : inspectAll (fun n => entryTest (854+n)) 3 = true := Fast.entries_of (g := fun n => 854+n) (by decide +kernel)

theorem throughEntry857 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 857, entryTest i = true := add_checks (p:=entryTest) (throughEntry854 seed) verify854

theorem verify857 : inspectAll (fun n => entryTest (857+n)) 3 = true := Fast.entries_of (g := fun n => 857+n) (by decide +kernel)

theorem throughEntry860 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 860, entryTest i = true := add_checks (p:=entryTest) (throughEntry857 seed) verify857

theorem verify860 : inspectAll (fun n => entryTest (860+n)) 3 = true := Fast.entries_of (g := fun n => 860+n) (by decide +kernel)

theorem throughEntry863 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 863, entryTest i = true := add_checks (p:=entryTest) (throughEntry860 seed) verify860

end Wits.Gaussian.V14.Geo.Bare
end

/- Source module: V14GeoBareEntry0863_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify863 : inspectAll (fun n => entryTest (863+n)) 3 = true := Fast.entries_of (g := fun n => 863+n) (by decide +kernel)

theorem throughEntry866 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 866, entryTest i = true := add_checks (p:=entryTest) (throughEntry863 seed) verify863

theorem verify866 : inspectAll (fun n => entryTest (866+n)) 3 = true := Fast.entries_of (g := fun n => 866+n) (by decide +kernel)

theorem throughEntry869 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 869, entryTest i = true := add_checks (p:=entryTest) (throughEntry866 seed) verify866

theorem verify869 : inspectAll (fun n => entryTest (869+n)) 3 = true := Fast.entries_of (g := fun n => 869+n) (by decide +kernel)

theorem throughEntry872 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 872, entryTest i = true := add_checks (p:=entryTest) (throughEntry869 seed) verify869

end Wits.Gaussian.V14.Geo.Bare
end

