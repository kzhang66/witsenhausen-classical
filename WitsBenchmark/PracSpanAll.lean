/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWGridL


public import WitsBenchmark.PracPriceCut





public import WitsBenchmark.BWPracNumeric032_M






public import WitsBenchmark.BWPracNumeric016_M




public import WitsBenchmark.BWPracNumeric000_M
















/- Source module: BWPracNumeric048_M -/
@[expose] public section

/-! ### BWPracNumeric048 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_80_0 : checkGrid 17600 17827 165 1000 720 557481 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_80_1 : checkGrid 17600 17827 170 1000 720 563029 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_81_0 : checkGrid 17827 18159 165 1000 720 570606 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_82_0 : checkGrid 18159 18601 160 2000 360 592758 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_83_0 : checkGrid 18601 19462 150 3000 240 629695 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_84_0 : checkGrid 19462 20982 140 6000 120 722786 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_85_0 : checkGrid 20982 24174 120 6000 120 865863 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_86_0 : checkGrid 24174 30877 90 6000 120 1238861 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_87_0 : checkGrid 30877 44953 55 6000 120 2357621 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_88_0 : checkGrid 44953 62749 25 6000 120 4206815 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_89_0 : checkGrid 62749 76970 15 6000 120 5641606 = true := BW.Grid.checkL (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric049 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_90_0 : checkGrid 76970 86671 10 6000 120 6427281 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_91_0 : checkGrid 86671 93051 5 6000 120 6835940 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_92_0 : checkGrid 93051 97227 5 6000 120 7087092 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_93_0 : checkGrid 97227 99967 5 6000 120 7238494 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_94_0 : checkGrid 99967 101770 5 6000 120 7332746 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_95_0 : checkGrid 101770 104767 5 3000 240 7363503 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_96_0 : checkGrid 104767 106774 5 3000 240 7459362 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_97_0 : checkGrid 106774 108123 5 3000 240 7521601 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_98_0 : checkGrid 108123 109658 5 2000 360 7551951 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_99_0 : checkGrid 109658 110699 5 2000 360 7597740 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_100_0 : checkGrid 110699 111723 5 1500 480 7622637 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_101_0 : checkGrid 111723 112613 5 1200 600 7649032 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_102_0 : checkGrid 112613 113349 5 1000 720 7672084 = true := BW.Grid.checkL (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end

/-! ### BWPracNumeric050 -/
section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem cut_103_0 : checkGrid 113349 113852 5 1000 720 7692664 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_104_0 : checkGrid 113852 114456 5 600 1200 7702517 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_105_0 : checkGrid 114456 114808 5 600 1200 7702537 = true := BW.Grid.checkL (by decide +kernel)
theorem cut_106_0 : checkGrid 114808 115200 5 400 1800 7715409 = true := BW.Grid.checkL (by decide +kernel)

end Wits.Gaussian.Local.Low.GridBound
end
end

/- Source module: PracJoined090 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_90 : Window 76970 86671 0 1600 :=
  (check_window (l := 0) (u := 1600) 5378719 5378719 5378719 5378719 cut_90_0 (by decide +kernel))

theorem strip_91 : Window 86671 93051 0 1600 :=
  (check_window (l := 0) (u := 1600) 4776685 4776685 4776685 4776685 cut_91_0 (by decide +kernel))

theorem strip_92 : Window 93051 97227 0 1600 :=
  (check_window (l := 0) (u := 1600) 4449174 4449174 4449174 4449174 cut_92_0 (by decide +kernel))

theorem strip_93 : Window 97227 99967 0 1600 :=
  (check_window (l := 0) (u := 1600) 4258077 4258077 4258077 4258077 cut_93_0 (by decide +kernel))

theorem strip_94 : Window 99967 101770 0 1600 :=
  (check_window (l := 0) (u := 1600) 4141367 4141367 4141367 4141367 cut_94_0 (by decide +kernel))

theorem strip_95 : Window 101770 104767 0 1600 :=
  (check_window (l := 0) (u := 1600) 4067997 4067997 4067997 4067997 cut_95_0 (by decide +kernel))

theorem strip_96 : Window 104767 106774 0 1600 :=
  (check_window (l := 0) (u := 1600) 3951626 3951626 3951626 3951626 cut_96_0 (by decide +kernel))

theorem strip_97 : Window 106774 108123 0 1600 :=
  (check_window (l := 0) (u := 1600) 3877349 3877349 3877349 3877349 cut_97_0 (by decide +kernel))

theorem strip_98 : Window 108123 109658 0 1600 :=
  (check_window (l := 0) (u := 1600) 3828973 3828973 3828973 3828973 cut_98_0 (by decide +kernel))

theorem strip_99 : Window 109658 110699 0 1600 :=
  (check_window (l := 0) (u := 1600) 3775375 3775375 3775375 3775375 cut_99_0 (by decide +kernel))

theorem strip_100 : Window 110699 111723 0 1600 :=
  (check_window (l := 0) (u := 1600) 3739872 3739872 3739872 3739872 cut_100_0 (by decide +kernel))

theorem strip_101 : Window 111723 112613 0 1600 :=
  (check_window (l := 0) (u := 1600) 3705594 3705594 3705594 3705594 cut_101_0 (by decide +kernel))

theorem strip_102 : Window 112613 113349 0 1600 :=
  (check_window (l := 0) (u := 1600) 3676308 3676308 3676308 3676308 cut_102_0 (by decide +kernel))

theorem strip_103 : Window 113349 113852 0 1600 :=
  (check_window (l := 0) (u := 1600) 3652437 3652437 3652437 3652437 cut_103_0 (by decide +kernel))

theorem strip_104 : Window 113852 114456 0 1600 :=
  (check_window (l := 0) (u := 1600) 3636300 3636300 3636300 3636300 cut_104_0 (by decide +kernel))

theorem interval_90 : Window 76970 114456 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_90 (Window.distance strip_91 strip_92)) (Window.distance (Window.distance strip_93 strip_94) (Window.distance strip_95 strip_96))) (Window.distance (Window.distance (Window.distance strip_97 strip_98) (Window.distance strip_99 strip_100)) (Window.distance (Window.distance strip_101 strip_102) (Window.distance strip_103 strip_104))))

end Wits.Gaussian.Local.Low.GridBound
end

/- Source module: PracJoined105 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_105 : Window 114456 114808 0 1600 :=
  (check_window (l := 0) (u := 1600) 3617111 3617111 3617111 3617111 cut_105_0 (by decide +kernel))

theorem strip_106 : Window 114808 115200 0 1600 :=
  (check_window (l := 0) (u := 1600) 3606021 3606021 3606021 3606021 cut_106_0 (by decide +kernel))

theorem interval_105 : Window 114456 115200 0 1600 :=
  (Window.distance strip_105 strip_106)

end Wits.Gaussian.Local.Low.GridBound
end

/- Source module: PracJoined075 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_75 : Window 16972 17079 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 115) 23993403 0 24393119 24393119 cut_75_0 (by decide +kernel)) (check_window (l := 115) (u := 1600) 24393119 24393119 24393119 24393119 cut_75_1 (by decide +kernel)))

theorem strip_76 : Window 17079 17175 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 23978329 0 24240296 24240296 cut_76_0 (by decide +kernel)) (check_window (l := 116) (u := 1600) 24240296 24240296 24240296 24240296 cut_76_1 (by decide +kernel)))

theorem strip_77 : Window 17175 17285 0 1600 :=
  (check_window (l := 0) (u := 1600) 23964769 0 24104804 24104804 cut_77_0 (by decide +kernel))

theorem strip_78 : Window 17285 17417 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 114) 23949193 0 23951403 23951403 cut_78_0 (by decide +kernel)) (check_window (l := 114) (u := 1600) 23951403 23951403 23951403 23951403 cut_78_1 (by decide +kernel)))

theorem strip_79 : Window 17417 17600 0 1600 :=
  (check_window (l := 0) (u := 1600) 23769881 23769881 23769881 23769881 cut_79_0 (by decide +kernel))

theorem strip_80 : Window 17600 17827 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 111) 23522728 23522728 23522728 23522728 cut_80_0 (by decide +kernel)) (check_window (l := 111) (u := 1600) 23522728 23522728 23522728 23522728 cut_80_1 (by decide +kernel)))

theorem strip_81 : Window 17827 18159 0 1600 :=
  (check_window (l := 0) (u := 1600) 23223201 23223201 23223201 23223201 cut_81_0 (by decide +kernel))

theorem strip_82 : Window 18159 18601 0 1600 :=
  (check_window (l := 0) (u := 1600) 22798613 22798613 22798613 22798613 cut_82_0 (by decide +kernel))

theorem strip_83 : Window 18601 19462 0 1600 :=
  (check_window (l := 0) (u := 1600) 22256868 22256868 22256868 22256868 cut_83_0 (by decide +kernel))

theorem strip_84 : Window 19462 20982 0 1600 :=
  (check_window (l := 0) (u := 1600) 21272223 21272223 21272223 21272223 cut_84_0 (by decide +kernel))

theorem strip_85 : Window 20982 24174 0 1600 :=
  (check_window (l := 0) (u := 1600) 19731199 19731199 19731199 19731199 cut_85_0 (by decide +kernel))

theorem strip_86 : Window 24174 30877 0 1600 :=
  (check_window (l := 0) (u := 1600) 17125838 17125838 17125838 17125838 cut_86_0 (by decide +kernel))

theorem strip_87 : Window 30877 44953 0 1600 :=
  (check_window (l := 0) (u := 1600) 13408039 13408039 13408039 13408039 cut_87_0 (by decide +kernel))

theorem strip_88 : Window 44953 62749 0 1600 :=
  (check_window (l := 0) (u := 1600) 9209619 9209619 9209619 9209619 cut_88_0 (by decide +kernel))

theorem strip_89 : Window 62749 76970 0 1600 :=
  (check_window (l := 0) (u := 1600) 6597715 6597715 6597715 6597715 cut_89_0 (by decide +kernel))

theorem interval_75 : Window 16972 76970 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_75 (Window.distance strip_76 strip_77)) (Window.distance (Window.distance strip_78 strip_79) (Window.distance strip_80 strip_81))) (Window.distance (Window.distance (Window.distance strip_82 strip_83) (Window.distance strip_84 strip_85)) (Window.distance (Window.distance strip_86 strip_87) (Window.distance strip_88 strip_89))))

end Wits.Gaussian.Local.Low.GridBound
end

/- Source module: PracJoined060 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_60 : Window 15531 15639 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 150) 24192153 0 24806751 0 cut_60_0 (by decide +kernel)) (check_window (l := 150) (u := 1600) 24806751 0 26656365 26656365 cut_60_1 (by decide +kernel)))

theorem strip_61 : Window 15639 15762 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 24177551 0 24703267 0 cut_61_0 (by decide +kernel)) (check_window (l := 129) (u := 1600) 24703267 0 26472281 26472281 cut_61_1 (by decide +kernel)))

theorem strip_62 : Window 15762 15847 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 126) 24160859 0 24672768 0 cut_62_0 (by decide +kernel)) (check_window (l := 126) (u := 1600) 24672768 0 26265703 26265703 cut_62_1 (by decide +kernel)))

theorem strip_63 : Window 15847 15947 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 128) 24149287 0 24668517 0 cut_63_0 (by decide +kernel)) (check_window (l := 128) (u := 1600) 24668517 0 26124819 26124819 cut_63_1 (by decide +kernel)))

theorem strip_64 : Window 15947 16044 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 128) 24135634 0 24653740 0 cut_64_0 (by decide +kernel)) (check_window (l := 128) (u := 1600) 24653740 0 25960996 25960996 cut_64_1 (by decide +kernel)))

theorem strip_65 : Window 16044 16138 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 24122351 0 24643480 0 cut_65_0 (by decide +kernel)) (check_window (l := 129) (u := 1600) 24643480 0 25804039 25804039 cut_65_1 (by decide +kernel)))

theorem strip_66 : Window 16138 16230 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 128) 24109443 0 24625400 0 cut_66_0 (by decide +kernel)) (check_window (l := 128) (u := 1600) 24625400 0 25653737 25653737 cut_66_1 (by decide +kernel)))

theorem strip_67 : Window 16230 16318 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 130) 24096774 0 24619890 0 cut_67_0 (by decide +kernel)) (check_window (l := 130) (u := 1600) 24619890 0 25508318 25508318 cut_67_1 (by decide +kernel)))

theorem strip_68 : Window 16318 16404 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 24084625 0 24602643 0 cut_68_0 (by decide +kernel)) (check_window (l := 129) (u := 1600) 24602643 0 25370757 25370757 cut_68_1 (by decide +kernel)))

theorem strip_69 : Window 16404 16488 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 24072722 0 24589764 0 cut_69_0 (by decide +kernel)) (check_window (l := 129) (u := 1600) 24589764 0 25237747 25237747 cut_69_1 (by decide +kernel)))

theorem strip_70 : Window 16488 16583 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 24061068 0 24540539 0 cut_70_0 (by decide +kernel)) (check_window (l := 120) (u := 1600) 24540539 0 25109171 25109171 cut_70_1 (by decide +kernel)))

theorem strip_71 : Window 16583 16695 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24047856 0 24530381 0 cut_71_0 (by decide +kernel)) (check_window (l := 121) (u := 1600) 24530381 0 24965326 24965326 cut_71_1 (by decide +kernel)))

theorem strip_72 : Window 16695 16784 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 24032236 0 24505480 0 cut_72_0 (by decide +kernel)) (check_window (l := 119) (u := 1600) 24505480 0 24797844 24797844 cut_72_1 (by decide +kernel)))

theorem strip_73 : Window 16784 16869 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24019789 0 24500176 0 cut_73_0 (by decide +kernel)) (check_window (l := 121) (u := 1600) 24500176 0 24666349 24666349 cut_73_1 (by decide +kernel)))

theorem strip_74 : Window 16869 16972 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24007875 0 24487358 0 cut_74_0 (by decide +kernel)) (check_window (l := 121) (u := 1600) 24487358 0 24542060 24542060 cut_74_1 (by decide +kernel)))

theorem interval_60 : Window 15531 16972 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_60 (Window.distance strip_61 strip_62)) (Window.distance (Window.distance strip_63 strip_64) (Window.distance strip_65 strip_66))) (Window.distance (Window.distance (Window.distance strip_67 strip_68) (Window.distance strip_69 strip_70)) (Window.distance (Window.distance strip_71 strip_72) (Window.distance strip_73 strip_74))))

end Wits.Gaussian.Local.Low.GridBound
end

/- Source module: PracJoined045 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_45 : Window 13710 13851 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24430112 0 24925577 0 cut_45_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 375) 24925577 0 26083367 0 cut_45_1 (by decide +kernel)) (check_window (l := 375) (u := 1600) 26083367 0 30196937 30196937 cut_45_2 (by decide +kernel))))

theorem strip_46 : Window 13851 13987 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24412284 0 24910644 0 cut_46_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 384) 24910644 0 26102511 0 cut_46_1 (by decide +kernel)) (check_window (l := 384) (u := 1600) 26102511 0 29889539 29889539 cut_46_2 (by decide +kernel))))

theorem strip_47 : Window 13987 14118 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24394987 0 24891978 0 cut_47_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 392) 24891978 0 26117537 0 cut_47_1 (by decide +kernel)) (check_window (l := 392) (u := 1600) 26117537 0 29598914 29598914 cut_47_2 (by decide +kernel))))

theorem strip_48 : Window 14118 14245 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24378234 0 24873902 0 cut_48_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 400) 24873902 0 26133141 0 cut_48_1 (by decide +kernel)) (check_window (l := 400) (u := 1600) 26133141 0 29324267 29324267 cut_48_2 (by decide +kernel))))

theorem strip_49 : Window 14245 14368 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 24361908 0 24860556 0 cut_49_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 408) 24860556 0 26149179 0 cut_49_1 (by decide +kernel)) (check_window (l := 408) (u := 1600) 26149179 0 29062830 29062830 cut_49_2 (by decide +kernel))))

theorem strip_50 : Window 14368 14487 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 24346018 0 24843406 0 cut_50_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 416) 24843406 0 26165671 0 cut_50_1 (by decide +kernel)) (check_window (l := 416) (u := 1600) 26165671 0 28814032 28814032 cut_50_2 (by decide +kernel))))

theorem strip_51 : Window 14487 14631 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24330572 0 24835231 0 cut_51_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 561) 24835231 0 26833831 0 cut_51_1 (by decide +kernel)) (check_window (l := 561) (u := 1600) 26833831 0 28577346 28577346 cut_51_2 (by decide +kernel))))

theorem strip_52 : Window 14631 14770 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24311786 0 24814940 0 cut_52_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 434) 24814940 0 26204377 0 cut_52_1 (by decide +kernel)) (check_window (l := 434) (u := 1600) 26204377 0 28296084 28296084 cut_52_2 (by decide +kernel))))

theorem strip_53 : Window 14770 14901 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 141) 24293557 0 24879929 0 cut_53_0 (by decide +kernel)) (check_window (l := 141) (u := 1600) 24879929 0 28029791 28029791 cut_53_1 (by decide +kernel)))

theorem strip_54 : Window 14901 15028 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 142) 24276292 0 24865285 0 cut_54_0 (by decide +kernel)) (check_window (l := 142) (u := 1600) 24865285 0 27783371 27783371 cut_54_1 (by decide +kernel)))

theorem strip_55 : Window 15028 15135 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 140) 24259477 0 24838446 0 cut_55_0 (by decide +kernel)) (check_window (l := 140) (u := 1600) 24838446 0 27548576 27548576 cut_55_1 (by decide +kernel)))

theorem strip_56 : Window 15135 15239 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 141) 24245252 0 24827121 0 cut_56_0 (by decide +kernel)) (check_window (l := 141) (u := 1600) 24827121 0 27353816 27353816 cut_56_1 (by decide +kernel)))

theorem strip_57 : Window 15239 15339 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 142) 24231375 0 24816161 0 cut_57_0 (by decide +kernel)) (check_window (l := 142) (u := 1600) 24816161 0 27167137 27167137 cut_57_1 (by decide +kernel)))

theorem strip_58 : Window 15339 15436 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 143) 24217985 0 24805720 0 cut_58_0 (by decide +kernel)) (check_window (l := 143) (u := 1600) 24805720 0 26990026 26990026 cut_58_1 (by decide +kernel)))

theorem strip_59 : Window 15436 15531 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 144) 24204955 0 24795657 0 cut_59_0 (by decide +kernel)) (check_window (l := 144) (u := 1600) 24795657 0 26820420 26820420 cut_59_1 (by decide +kernel)))

theorem interval_45 : Window 13710 15531 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_45 (Window.distance strip_46 strip_47)) (Window.distance (Window.distance strip_48 strip_49) (Window.distance strip_50 strip_51))) (Window.distance (Window.distance (Window.distance strip_52 strip_53) (Window.distance strip_54 strip_55)) (Window.distance (Window.distance strip_56 strip_57) (Window.distance strip_58 strip_59))))

end Wits.Gaussian.Local.Low.GridBound
end

/- Source module: PracJoined030 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_30 : Window 11175 11361 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24730565 0 25250386 0 cut_30_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 363) 25250386 0 26411433 0 cut_30_1 (by decide +kernel)) (check_window (l := 363) (u := 1600) 26411433 0 34032312 0 cut_30_2 (by decide +kernel))))

theorem strip_31 : Window 11361 11539 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24709925 0 25232544 0 cut_31_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 373) 25232544 0 26433953 0 cut_31_1 (by decide +kernel)) (check_window (l := 373) (u := 1600) 26433953 0 33963998 0 cut_31_2 (by decide +kernel))))

theorem strip_32 : Window 11539 11711 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24689949 0 25210899 0 cut_32_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 382) 25210899 0 26452239 0 cut_32_1 (by decide +kernel)) (check_window (l := 382) (u := 1600) 26452239 0 33898301 0 cut_32_2 (by decide +kernel))))

theorem strip_33 : Window 11711 11876 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 24670443 0 25194255 0 cut_33_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 391) 25194255 0 26470969 0 cut_33_1 (by decide +kernel)) (check_window (l := 391) (u := 1600) 26470969 0 33834537 0 cut_33_2 (by decide +kernel))))

theorem strip_34 : Window 11876 12034 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 24651545 0 25178249 0 cut_34_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 400) 25178249 0 26490333 0 cut_34_1 (by decide +kernel)) (check_window (l := 400) (u := 1600) 26490333 0 33773122 0 cut_34_2 (by decide +kernel))))

theorem strip_35 : Window 12034 12187 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 24633282 0 25158449 0 cut_35_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 409) 25158449 0 26510378 0 cut_35_1 (by decide +kernel)) (check_window (l := 409) (u := 1600) 26510378 0 33714100 0 cut_35_2 (by decide +kernel))))

theorem strip_36 : Window 12187 12383 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 122) 24615444 0 25148013 0 cut_36_0 (by decide +kernel)) (Window.risk (check_window (l := 122) (u := 546) 25148013 0 27171711 0 cut_36_1 (by decide +kernel)) (check_window (l := 546) (u := 1600) 27171711 0 33656759 0 cut_36_2 (by decide +kernel))))

theorem strip_37 : Window 12383 12571 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 124) 24592374 0 25131853 0 cut_37_0 (by decide +kernel)) (Window.risk (check_window (l := 124) (u := 558) 25131853 0 27199364 0 cut_37_1 (by decide +kernel)) (check_window (l := 558) (u := 1600) 27199364 0 33432933 33432933 cut_37_2 (by decide +kernel))))

theorem strip_38 : Window 12571 12752 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 125) 24570021 0 25111996 0 cut_38_0 (by decide +kernel)) (Window.risk (check_window (l := 125) (u := 569) 25111996 0 27222694 0 cut_38_1 (by decide +kernel)) (check_window (l := 569) (u := 1600) 27222694 0 32932941 32932941 cut_38_2 (by decide +kernel))))

theorem strip_39 : Window 12752 12926 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24548295 0 25048789 0 cut_39_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 319) 25048789 0 25970144 0 cut_39_1 (by decide +kernel)) (check_window (l := 319) (u := 1600) 25970144 0 32465496 32465496 cut_39_2 (by decide +kernel))))

theorem strip_40 : Window 12926 13095 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 115) 24527224 0 25021660 0 cut_40_0 (by decide +kernel)) (Window.risk (check_window (l := 115) (u := 328) 25021660 0 25986150 0 cut_40_1 (by decide +kernel)) (check_window (l := 328) (u := 1600) 25986150 0 32028470 32028470 cut_40_2 (by decide +kernel))))

theorem strip_41 : Window 13095 13257 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24506587 0 25003763 0 cut_41_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 339) 25003763 0 26011883 0 cut_41_1 (by decide +kernel)) (check_window (l := 339) (u := 1600) 26011883 0 31615121 31615121 cut_41_2 (by decide +kernel))))

theorem strip_42 : Window 13257 13413 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24486650 0 24986598 0 cut_42_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 348) 24986598 0 26028954 0 cut_42_1 (by decide +kernel)) (check_window (l := 348) (u := 1600) 26028954 0 31228785 31228785 cut_42_2 (by decide +kernel))))

theorem strip_43 : Window 13413 13564 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24467309 0 24965719 0 cut_43_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 357) 24965719 0 26046616 0 cut_43_1 (by decide +kernel)) (check_window (l := 357) (u := 1600) 26046616 0 30865579 30865579 cut_43_2 (by decide +kernel))))

theorem strip_44 : Window 13564 13710 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24448458 0 24945373 0 cut_44_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 366) 24945373 0 26064745 0 cut_44_1 (by decide +kernel)) (check_window (l := 366) (u := 1600) 26064745 0 30521970 30521970 cut_44_2 (by decide +kernel))))

theorem interval_30 : Window 11175 13710 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_30 (Window.distance strip_31 strip_32)) (Window.distance (Window.distance strip_33 strip_34) (Window.distance strip_35 strip_36))) (Window.distance (Window.distance (Window.distance strip_37 strip_38) (Window.distance strip_39 strip_40)) (Window.distance (Window.distance strip_41 strip_42) (Window.distance strip_43 strip_44))))

end Wits.Gaussian.Local.Low.GridBound
end

/- Source module: PracJoined000 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_0 : Window 0 1179 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 131) 25396826 0 26046754 0 cut_0_0 (by decide +kernel)) (Window.risk (check_window (l := 131) (u := 405) 26046754 0 27519780 0 cut_0_1 (by decide +kernel)) (check_window (l := 405) (u := 1600) 27519780 0 36529681 0 cut_0_2 (by decide +kernel))))

theorem strip_1 : Window 1179 2057 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 25388802 0 26027719 0 cut_1_0 (by decide +kernel)) (Window.risk (check_window (l := 129) (u := 410) 26027719 0 27537104 0 cut_1_1 (by decide +kernel)) (check_window (l := 410) (u := 1600) 27537104 0 36495400 0 cut_1_2 (by decide +kernel))))

theorem strip_2 : Window 2057 2779 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 128) 25372448 0 26004597 0 cut_2_0 (by decide +kernel)) (Window.risk (check_window (l := 128) (u := 418) 26004597 0 27559874 0 cut_2_1 (by decide +kernel)) (check_window (l := 418) (u := 1600) 27559874 0 36425925 0 cut_2_2 (by decide +kernel))))

theorem strip_3 : Window 2779 3402 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25352436 0 25977479 0 cut_3_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 318) 25977479 0 26977402 0 cut_3_1 (by decide +kernel)) (check_window (l := 318) (u := 1600) 26977402 0 36341618 0 cut_3_2 (by decide +kernel))))

theorem strip_4 : Window 3402 3953 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25330475 0 25953282 0 cut_4_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 328) 25953282 0 27003517 0 cut_4_1 (by decide +kernel)) (check_window (l := 328) (u := 1600) 27003517 0 36249973 0 cut_4_2 (by decide +kernel))))

theorem strip_5 : Window 3953 4449 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25307486 0 25927962 0 cut_5_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 338) 25927962 0 27028091 0 cut_5_1 (by decide +kernel)) (check_window (l := 338) (u := 1600) 27028091 0 36154991 0 cut_5_2 (by decide +kernel))))

theorem strip_6 : Window 4449 4901 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25283974 0 25902077 0 cut_6_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 348) 25902077 0 27051755 0 cut_6_1 (by decide +kernel)) (check_window (l := 348) (u := 1600) 27051755 0 36058841 0 cut_6_2 (by decide +kernel))))

theorem strip_7 : Window 4901 5317 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25260264 0 25875985 0 cut_7_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 359) 25875985 0 27080346 0 cut_7_1 (by decide +kernel)) (check_window (l := 359) (u := 1600) 27080346 0 35962860 0 cut_7_2 (by decide +kernel))))

theorem strip_8 : Window 5317 5702 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25236549 0 25849898 0 cut_8_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 369) 25849898 0 27103259 0 cut_8_1 (by decide +kernel)) (check_window (l := 369) (u := 1600) 27103259 0 35867827 0 cut_8_2 (by decide +kernel))))

theorem strip_9 : Window 5702 6060 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 127) 25213013 0 25824019 0 cut_9_0 (by decide +kernel)) (Window.risk (check_window (l := 127) (u := 380) 25824019 0 27131588 0 cut_9_1 (by decide +kernel)) (check_window (l := 380) (u := 1600) 27131588 0 35774439 0 cut_9_2 (by decide +kernel))))

theorem strip_10 : Window 6060 6393 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 129) 25189781 0 25808298 0 cut_10_0 (by decide +kernel)) (Window.risk (check_window (l := 129) (u := 502) 25808298 0 27775093 0 cut_10_1 (by decide +kernel)) (check_window (l := 502) (u := 1600) 27775093 0 35683140 0 cut_10_2 (by decide +kernel))))

theorem strip_11 : Window 6393 6705 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 25167025 0 25734442 0 cut_11_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 286) 25734442 0 26573937 0 cut_11_1 (by decide +kernel)) (check_window (l := 286) (u := 1600) 26573937 0 35594548 0 cut_11_2 (by decide +kernel))))

theorem strip_12 : Window 6705 6998 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 25144719 0 25710090 0 cut_12_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 296) 25710090 0 26598053 0 cut_12_1 (by decide +kernel)) (check_window (l := 296) (u := 1600) 26598053 0 35508489 0 cut_12_2 (by decide +kernel))))

theorem strip_13 : Window 6998 7274 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 119) 25122918 0 25686297 0 cut_13_0 (by decide +kernel)) (Window.risk (check_window (l := 119) (u := 305) 25686297 0 26617415 0 cut_13_1 (by decide +kernel)) (check_window (l := 305) (u := 1600) 26617415 0 35425107 0 cut_13_2 (by decide +kernel))))

theorem strip_14 : Window 7274 7602 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 25101637 0 25667901 0 cut_14_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 316) 25667901 0 26647601 0 cut_14_1 (by decide +kernel)) (check_window (l := 316) (u := 1600) 26647601 0 35344399 0 cut_14_2 (by decide +kernel))))

theorem interval_0 : Window 0 7602 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_0 (Window.distance strip_1 strip_2)) (Window.distance (Window.distance strip_3 strip_4) (Window.distance strip_5 strip_6))) (Window.distance (Window.distance (Window.distance strip_7 strip_8) (Window.distance strip_9 strip_10)) (Window.distance (Window.distance strip_11 strip_12) (Window.distance strip_13 strip_14))))

end Wits.Gaussian.Local.Low.GridBound
end

/- Source module: PracJoined015 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem strip_15 : Window 7602 7911 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 25075425 0 25639292 0 cut_15_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 328) 25639292 0 26676491 0 cut_15_1 (by decide +kernel)) (check_window (l := 328) (u := 1600) 26676491 0 35245889 0 cut_15_2 (by decide +kernel))))

theorem strip_16 : Window 7911 8204 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 120) 25049830 0 25611370 0 cut_16_0 (by decide +kernel)) (Window.risk (check_window (l := 120) (u := 339) 25611370 0 26700707 0 cut_16_1 (by decide +kernel)) (check_window (l := 339) (u := 1600) 26700707 0 35150644 0 cut_16_2 (by decide +kernel))))

theorem strip_17 : Window 8204 8482 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 25024770 0 25588802 0 cut_17_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 350) 25588802 0 26725338 0 cut_17_1 (by decide +kernel)) (check_window (l := 350) (u := 1600) 26725338 0 35058264 0 cut_17_2 (by decide +kernel))))

theorem strip_18 : Window 8482 8746 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 25000293 0 25562101 0 cut_18_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 361) 25562101 0 26750461 0 cut_18_1 (by decide +kernel)) (check_window (l := 361) (u := 1600) 26750461 0 34968856 0 cut_18_2 (by decide +kernel))))

theorem strip_19 : Window 8746 8997 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 121) 24976431 0 25536080 0 cut_19_0 (by decide +kernel)) (Window.risk (check_window (l := 121) (u := 372) 25536080 0 26776130 0 cut_19_1 (by decide +kernel)) (check_window (l := 372) (u := 1600) 26776130 0 34882454 0 cut_19_2 (by decide +kernel))))

theorem strip_20 : Window 8997 9236 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 122) 24953196 0 25515457 0 cut_20_0 (by decide +kernel)) (Window.risk (check_window (l := 122) (u := 383) 25515457 0 26802377 0 cut_20_1 (by decide +kernel)) (check_window (l := 383) (u := 1600) 26802377 0 34799027 0 cut_20_2 (by decide +kernel))))

theorem strip_21 : Window 9236 9464 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 122) 24930583 0 25490798 0 cut_21_0 (by decide +kernel)) (Window.risk (check_window (l := 122) (u := 393) 25490798 0 26824049 0 cut_21_1 (by decide +kernel)) (check_window (l := 393) (u := 1600) 26824049 0 34718492 0 cut_21_2 (by decide +kernel))))

theorem strip_22 : Window 9464 9681 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 124) 24908575 0 25476155 0 cut_22_0 (by decide +kernel)) (Window.risk (check_window (l := 124) (u := 523) 25476155 0 27478710 0 cut_22_1 (by decide +kernel)) (check_window (l := 523) (u := 1600) 27478710 0 34640718 0 cut_22_2 (by decide +kernel))))

theorem strip_23 : Window 9681 9888 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 124) 24887240 0 25452871 0 cut_23_0 (by decide +kernel)) (Window.risk (check_window (l := 124) (u := 533) 25452871 0 27501243 0 cut_23_1 (by decide +kernel)) (check_window (l := 533) (u := 1600) 27501243 0 34565883 0 cut_23_2 (by decide +kernel))))

theorem strip_24 : Window 9888 10126 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24866540 0 25393197 0 cut_24_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 301) 25393197 0 26277629 0 cut_24_1 (by decide +kernel)) (check_window (l := 301) (u := 1600) 26277629 0 34493796 0 cut_24_2 (by decide +kernel))))

theorem strip_25 : Window 10126 10354 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24842328 0 25366941 0 cut_25_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 312) 25366941 0 26301823 0 cut_25_1 (by decide +kernel)) (check_window (l := 312) (u := 1600) 26301823 0 34410112 0 cut_25_2 (by decide +kernel))))

theorem strip_26 : Window 10354 10573 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 116) 24818728 0 25341356 0 cut_26_0 (by decide +kernel)) (Window.risk (check_window (l := 116) (u := 322) 25341356 0 26321613 0 cut_26_1 (by decide +kernel)) (check_window (l := 322) (u := 1600) 26321613 0 34329187 0 cut_26_2 (by decide +kernel))))

theorem strip_27 : Window 10573 10782 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24795691 0 25320968 0 cut_27_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 333) 25320968 0 26346813 0 cut_27_1 (by decide +kernel)) (check_window (l := 333) (u := 1600) 26346813 0 34250798 0 cut_27_2 (by decide +kernel))))

theorem strip_28 : Window 10782 10983 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 117) 24773377 0 25296777 0 cut_28_0 (by decide +kernel)) (Window.risk (check_window (l := 117) (u := 343) 25296777 0 26367783 0 cut_28_1 (by decide +kernel)) (check_window (l := 343) (u := 1600) 26367783 0 34175424 0 cut_28_2 (by decide +kernel))))

theorem strip_29 : Window 10983 11175 0 1600 :=
  (Window.risk (check_window (l := 0) (u := 118) 24751618 0 25277741 0 cut_29_0 (by decide +kernel)) (Window.risk (check_window (l := 118) (u := 353) 25277741 0 26389255 0 cut_29_1 (by decide +kernel)) (check_window (l := 353) (u := 1600) 26389255 0 34102445 0 cut_29_2 (by decide +kernel))))

theorem interval_15 : Window 7602 11175 0 1600 :=
  (Window.distance (Window.distance (Window.distance strip_15 (Window.distance strip_16 strip_17)) (Window.distance (Window.distance strip_18 strip_19) (Window.distance strip_20 strip_21))) (Window.distance (Window.distance (Window.distance strip_22 strip_23) (Window.distance strip_24 strip_25)) (Window.distance (Window.distance strip_26 strip_27) (Window.distance strip_28 strip_29))))

end Wits.Gaussian.Local.Low.GridBound
end

/- Source module: PracSpanAll -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

theorem all_windows : Window 0 115200 0 1600 :=
  (Window.distance (Window.distance (Window.distance interval_0 interval_15) (Window.distance interval_30 interval_45)) (Window.distance (Window.distance interval_60 interval_75) (Window.distance interval_90 interval_105)))

end Wits.Gaussian.Local.Low.GridBound
end
