/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP98Slab




public import WitsBenchmark.V14CP98Pure042
public import WitsBenchmark.V14CP98SlabTight
public import WitsBenchmark.V14CP98SlabSound

/- Source module: V14CP98SlabRun08 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run08_0 : BW.both (BW.both (BW.both (BW.both (pair 16384 712 166 129 263 147 449 432 655 453 57) (pair 16384 994 165 147 30 154 964 432 193 453 801)) (BW.both (pair 16384 645 165 129 73 147 572 453 20 475 625) (pair 16384 1016 165 129 613 147 403 475 113 506 903))) (BW.both (BW.both (pair 16384 963 164 165 831 173 132 453 266 475 697) (pair 16384 815 164 165 583 173 232 453 339 475 476)) (BW.both (pair 16384 797 164 165 393 173 404 453 496 475 301) (pair 16384 733 164 165 145 173 588 453 653 475 80)))) (BW.both (BW.both (BW.both (pair 16384 822 164 156 7 165 815 453 112 475 710) (pair 16384 540 164 156 430 165 110 475 253 506 287)) (BW.both (pair 16384 662 164 156 440 165 222 475 382 506 280) (pair 16384 571 164 156 305 165 266 475 390 506 181))) (BW.both (BW.both (pair 16384 743 164 156 299 165 444 475 586 506 157) (pair 16384 776 164 156 210 165 566 475 693 506 83)) (BW.both (pair 16384 991 164 156 139 165 852 475 986 506 5) (pair 16384 864 164 154 734 156 130 475 118 506 746)))) = true := by decide +kernel
theorem test166_144 : pair 16384 712 166 129 263 147 449 432 655 453 57 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).1).1).1).1
theorem test165_152 : pair 16384 994 165 147 30 154 964 432 193 453 801 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).1).1).1).2
theorem test165_144 : pair 16384 645 165 129 73 147 572 453 20 475 625 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).1).1).2).1
theorem test165_136 : pair 16384 1016 165 129 613 147 403 475 113 506 903 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).1).1).2).2
theorem test164_158 : pair 16384 963 164 165 831 173 132 453 266 475 697 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).1).2).1).1
theorem test164_159 : pair 16384 815 164 165 583 173 232 453 339 475 476 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).1).2).1).2
theorem test164_160 : pair 16384 797 164 165 393 173 404 453 496 475 301 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).1).2).2).1
theorem test164_162 : pair 16384 733 164 165 145 173 588 453 653 475 80 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).1).2).2).2
theorem test164_157 : pair 16384 822 164 156 7 165 815 453 112 475 710 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).2).1).1).1
theorem test164_151 : pair 16384 540 164 156 430 165 110 475 253 506 287 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).2).1).1).2
theorem test164_152 : pair 16384 662 164 156 440 165 222 475 382 506 280 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).2).1).2).1
theorem test164_153 : pair 16384 571 164 156 305 165 266 475 390 506 181 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).2).1).2).2
theorem test164_154 : pair 16384 743 164 156 299 165 444 475 586 506 157 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).2).2).1).1
theorem test164_155 : pair 16384 776 164 156 210 165 566 475 693 506 83 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).2).2).1).2
theorem test164_156 : pair 16384 991 164 156 139 165 852 475 986 506 5 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).2).2).2).1
theorem test164_148 : pair 16384 864 164 154 734 156 130 475 118 506 746 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_0).2).2).2).2
theorem run08_1 : BW.both (BW.both (BW.both (BW.both (pair 16384 726 171 38 477 47 249 697 113 729 613) (pair 16384 798 171 38 428 47 370 697 507 729 291)) (BW.both (pair 16384 1013 170 38 85 47 928 729 466 737 547) (pair 16384 894 171 38 660 47 234 729 261 737 633))) (BW.both (BW.both (pair 16384 963 172 36 953 38 10 697 220 729 743) (pair 16384 964 172 36 157 38 807 661 54 697 910)) (BW.both (pair 16384 704 171 38 264 47 440 661 157 697 547) (pair 16384 760 168 47 69 66 691 661 51 697 709)))) (BW.both (BW.both (BW.both (pair 16384 791 169 47 328 66 463 661 441 697 350) (pair 16384 818 170 47 617 66 201 661 651 697 167)) (BW.both (pair 16384 826 168 47 194 66 632 697 243 729 583) (pair 16384 941 169 47 556 66 385 697 523 729 418))) (BW.both (BW.both (pair 16384 698 170 47 641 66 57 697 542 729 156) (pair 16384 1001 168 66 990 72 11 661 506 697 495)) (BW.both (pair 16384 606 168 66 462 72 144 661 500 697 106) (pair 16384 990 188 36 504 38 486 72 422 81 568)))) = true := by decide +kernel
theorem test171_67 : pair 16384 726 171 38 477 47 249 697 113 729 613 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).1).1).1).1
theorem test171_68 : pair 16384 798 171 38 428 47 370 697 507 729 291 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).1).1).1).2
theorem test170_70 : pair 16384 1013 170 38 85 47 928 729 466 737 547 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).1).1).2).1
theorem test171_66 : pair 16384 894 171 38 660 47 234 729 261 737 633 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).1).1).2).2
theorem test172_63 : pair 16384 963 172 36 953 38 10 697 220 729 743 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).1).2).1).1
theorem test172_64 : pair 16384 964 172 36 157 38 807 661 54 697 910 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).1).2).1).2
theorem test171_70 : pair 16384 704 171 38 264 47 440 661 157 697 547 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).1).2).2).1
theorem test168_84 : pair 16384 760 168 47 69 66 691 661 51 697 709 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).1).2).2).2
theorem test169_80 : pair 16384 791 169 47 328 66 463 661 441 697 350 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).2).1).1).1
theorem test170_76 : pair 16384 818 170 47 617 66 201 661 651 697 167 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).2).1).1).2
theorem test168_80 : pair 16384 826 168 47 194 66 632 697 243 729 583 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).2).1).2).1
theorem test169_76 : pair 16384 941 169 47 556 66 385 697 523 729 418 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).2).1).2).2
theorem test170_72 : pair 16384 698 170 47 641 66 57 697 542 729 156 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).2).2).1).1
theorem test168_86 : pair 16384 1001 168 66 990 72 11 661 506 697 495 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).2).2).1).2
theorem test168_88 : pair 16384 606 168 66 462 72 144 661 500 697 106 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).2).2).2).1
theorem test188_128 : pair 16384 990 188 36 504 38 486 72 422 81 568 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_1).2).2).2).2
theorem run08_2 : BW.both (BW.both (pair 16384 968 170 72 518 81 450 453 632 475 336) (BW.both (pair 16384 1000 165 72 316 81 684 753 125 808 875) (pair 16384 682 166 72 510 81 172 753 623 808 59))) (BW.both (BW.both (pair 16384 895 161 72 62 81 833 977 326 1155 569) (pair 16384 622 162 72 247 81 375 977 398 1155 224)) (BW.both (pair 16384 539 163 72 414 81 125 977 503 1155 36) (pair 16384 883 155 177 127 181 756 977 220 1155 663))) = true := by decide +kernel
theorem test170_96 : pair 16384 968 170 72 518 81 450 453 632 475 336 = true := (BW.both_iff.mp (BW.both_iff.mp run08_2).1).1
theorem test165_80 : pair 16384 1000 165 72 316 81 684 753 125 808 875 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_2).1).2).1
theorem test166_80 : pair 16384 682 166 72 510 81 172 753 623 808 59 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_2).1).2).2
theorem test161_64 : pair 16384 895 161 72 62 81 833 977 326 1155 569 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_2).2).1).1
theorem test162_64 : pair 16384 622 162 72 247 81 375 977 398 1155 224 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_2).2).1).2
theorem test163_64 : pair 16384 539 163 72 414 81 125 977 503 1155 36 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_2).2).2).1
theorem test155_112 : pair 16384 883 155 177 127 181 756 977 220 1155 663 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_2).2).2).2
theorem run08_3 : BW.both (BW.both (BW.both (pair 16384 721 165 21 233 36 488 1368 362 1493 359) (BW.both (pair 16384 710 167 21 552 36 158 1368 42 1493 668) (pair 16384 606 168 21 519 36 87 1368 478 1493 128))) (BW.both (pair 16384 799 162 21 59 36 740 1493 166 1742 633) (BW.both (pair 16384 617 163 21 100 36 517 1493 374 1742 243) (pair 16384 723 164 21 182 36 541 1493 715 1742 8)))) (BW.both (BW.both (pair 16384 895 150 206 890 231 5 1368 192 1493 703) (BW.both (pair 16384 974 148 206 428 231 546 1493 418 1742 556) (pair 16384 1000 149 206 715 231 285 1493 782 1742 218))) (BW.both (pair 16384 779 186 11 42 21 737 206 371 231 408) (BW.both (pair 16384 866 183 21 683 36 183 206 338 231 528) (pair 16384 898 184 21 804 36 94 206 880 231 18)))) = true := by decide +kernel
theorem test165_32 : pair 16384 721 165 21 233 36 488 1368 362 1493 359 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).1).1).1
theorem test167_32 : pair 16384 710 167 21 552 36 158 1368 42 1493 668 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).1).1).2).1
theorem test168_32 : pair 16384 606 168 21 519 36 87 1368 478 1493 128 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).1).1).2).2
theorem test162_32 : pair 16384 799 162 21 59 36 740 1493 166 1742 633 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).1).2).1
theorem test163_32 : pair 16384 617 163 21 100 36 517 1493 374 1742 243 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).1).2).2).1
theorem test164_32 : pair 16384 723 164 21 182 36 541 1493 715 1742 8 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).1).2).2).2
theorem test150_96 : pair 16384 895 150 206 890 231 5 1368 192 1493 703 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).2).1).1
theorem test148_96 : pair 16384 974 148 206 428 231 546 1493 418 1742 556 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).2).1).2).1
theorem test149_96 : pair 16384 1000 149 206 715 231 285 1493 782 1742 218 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).2).1).2).2
theorem test186_80 : pair 16384 779 186 11 42 21 737 206 371 231 408 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).2).2).1
theorem test183_64 : pair 16384 866 183 21 683 36 183 206 338 231 528 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).2).2).2).1
theorem test184_64 : pair 16384 898 184 21 804 36 94 206 880 231 18 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_3).2).2).2).2
theorem run08_4 : BW.both (BW.both (pair 16384 774 168 90 419 101 355 475 435 506 339) (pair 16384 916 166 101 168 129 748 475 552 506 364)) (BW.both (pair 16384 912 169 81 854 90 58 475 331 506 581) (BW.both (pair 16384 772 173 90 17 101 755 206 598 231 174) (pair 16384 746 172 101 576 129 170 206 159 231 587))) = true := by decide +kernel
theorem test168_112 : pair 16384 774 168 90 419 101 355 475 435 506 339 = true := (BW.both_iff.mp (BW.both_iff.mp run08_4).1).1
theorem test166_128 : pair 16384 916 166 101 168 129 748 475 552 506 364 = true := (BW.both_iff.mp (BW.both_iff.mp run08_4).1).2
theorem test169_96 : pair 16384 912 169 81 854 90 58 475 331 506 581 = true := (BW.both_iff.mp (BW.both_iff.mp run08_4).2).1
theorem test173_128 : pair 16384 772 173 90 17 101 755 206 598 231 174 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_4).2).2).1
theorem test172_128 : pair 16384 746 172 101 576 129 170 206 159 231 587 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_4).2).2).2
theorem run08_5 : BW.both (BW.both (pair 16384 937 169 47 719 66 218 745 45 749 892) (pair 16384 520 167 66 448 72 72 745 372 749 148)) (BW.both (pair 16384 950 171 38 778 47 172 745 799 749 151) (BW.both (pair 16384 592 175 38 322 47 270 388 451 404 141) (pair 16384 651 172 47 16 66 635 388 445 404 206))) = true := by decide +kernel
theorem test169_72 : pair 16384 937 169 47 719 66 218 745 45 749 892 = true := (BW.both_iff.mp (BW.both_iff.mp run08_5).1).1
theorem test167_80 : pair 16384 520 167 66 448 72 72 745 372 749 148 = true := (BW.both_iff.mp (BW.both_iff.mp run08_5).1).2
theorem test171_65 : pair 16384 950 171 38 778 47 172 745 799 749 151 = true := (BW.both_iff.mp (BW.both_iff.mp run08_5).2).1
theorem test175_64 : pair 16384 592 175 38 322 47 270 388 451 404 141 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_5).2).2).1
theorem test172_96 : pair 16384 651 172 47 16 66 635 388 445 404 206 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run08_5).2).2).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98SlabRun03 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run03_0 : BW.both (BW.both (BW.both (BW.both (pair 16384 1014 166 156 117 165 897 370 941 388 73) (BW.both (pair 16384 1002 162 259 446 265 556 370 453 388 549) (pair 16384 877 150 0 877 0 0 3415 23 4098 854))) (BW.both (pair 16384 928 162 0 928 0 0 3415 237 4098 691) (BW.both (pair 16384 877 163 0 877 0 0 3415 460 4098 417) (pair 16384 892 164 0 892 0 0 3415 705 4098 187)))) (BW.both (BW.both (pair 16384 714 146 0 714 0 0 4098 139 4781 575) (BW.both (pair 16384 973 147 0 973 0 0 4098 416 4781 557) (pair 16384 933 148 0 933 0 0 4098 627 4781 306))) (BW.both (BW.both (pair 16384 569 149 0 569 0 0 4098 474 4781 95) (pair 16384 870 158 0 870 0 0 4098 123 4781 747)) (BW.both (pair 16384 727 159 0 727 0 0 4098 307 4781 420) (pair 16384 909 160 0 909 0 0 4098 633 4781 276))))) (BW.both (BW.both (BW.both (pair 16384 1001 161 0 1001 0 0 4098 978 4781 23) (BW.both (pair 16384 927 128 156 715 165 212 3415 16 4098 911) (pair 16384 871 129 156 685 165 186 3415 101 4098 770))) (BW.both (BW.both (pair 16384 1012 130 156 800 165 212 3415 241 4098 771) (pair 16384 955 131 156 762 165 193 3415 362 4098 593)) (BW.both (pair 16384 1014 132 156 739 165 275 3415 516 4098 498) (pair 16384 877 133 156 549 165 328 3415 569 4098 308)))) (BW.both (BW.both (pair 16384 557 134 156 298 165 259 3415 445 4098 112) (BW.both (pair 16384 925 135 156 308 165 617 3415 863 4098 62) (pair 16384 594 123 156 29 165 565 4098 386 4781 208))) (BW.both (BW.both (pair 16384 878 124 156 252 165 626 4098 616 4781 262) (pair 16384 787 125 156 384 165 403 4098 610 4781 177)) (BW.both (pair 16384 624 126 156 377 165 247 4098 532 4781 92) (pair 16384 972 127 156 690 165 282 4098 904 4781 68))))) = true := by decide +kernel
theorem test166_160 : pair 16384 1014 166 156 117 165 897 370 941 388 73 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).1).1).1
theorem test162_208 : pair 16384 1002 162 259 446 265 556 370 453 388 549 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).1).1).2).1
theorem test150_0 : pair 16384 877 150 0 877 0 0 3415 23 4098 854 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).1).1).2).2
theorem test162_0 : pair 16384 928 162 0 928 0 0 3415 237 4098 691 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).1).2).1
theorem test163_0 : pair 16384 877 163 0 877 0 0 3415 460 4098 417 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).1).2).2).1
theorem test164_0 : pair 16384 892 164 0 892 0 0 3415 705 4098 187 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).1).2).2).2
theorem test146_0 : pair 16384 714 146 0 714 0 0 4098 139 4781 575 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).2).1).1
theorem test147_0 : pair 16384 973 147 0 973 0 0 4098 416 4781 557 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).2).1).2).1
theorem test148_0 : pair 16384 933 148 0 933 0 0 4098 627 4781 306 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).2).1).2).2
theorem test149_0 : pair 16384 569 149 0 569 0 0 4098 474 4781 95 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).2).2).1).1
theorem test158_0 : pair 16384 870 158 0 870 0 0 4098 123 4781 747 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).2).2).1).2
theorem test159_0 : pair 16384 727 159 0 727 0 0 4098 307 4781 420 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).2).2).2).1
theorem test160_0 : pair 16384 909 160 0 909 0 0 4098 633 4781 276 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).1).2).2).2).2
theorem test161_0 : pair 16384 1001 161 0 1001 0 0 4098 978 4781 23 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).1).1).1
theorem test128_64 : pair 16384 927 128 156 715 165 212 3415 16 4098 911 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).1).1).2).1
theorem test129_64 : pair 16384 871 129 156 685 165 186 3415 101 4098 770 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).1).1).2).2
theorem test130_64 : pair 16384 1012 130 156 800 165 212 3415 241 4098 771 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).1).2).1).1
theorem test131_64 : pair 16384 955 131 156 762 165 193 3415 362 4098 593 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).1).2).1).2
theorem test132_64 : pair 16384 1014 132 156 739 165 275 3415 516 4098 498 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).1).2).2).1
theorem test133_64 : pair 16384 877 133 156 549 165 328 3415 569 4098 308 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).1).2).2).2
theorem test134_64 : pair 16384 557 134 156 298 165 259 3415 445 4098 112 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).2).1).1
theorem test135_64 : pair 16384 925 135 156 308 165 617 3415 863 4098 62 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).2).1).2).1
theorem test123_64 : pair 16384 594 123 156 29 165 565 4098 386 4781 208 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).2).1).2).2
theorem test124_64 : pair 16384 878 124 156 252 165 626 4098 616 4781 262 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).2).2).1).1
theorem test125_64 : pair 16384 787 125 156 384 165 403 4098 610 4781 177 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).2).2).1).2
theorem test126_64 : pair 16384 624 126 156 377 165 247 4098 532 4781 92 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).2).2).2).1
theorem test127_64 : pair 16384 972 127 156 690 165 282 4098 904 4781 68 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_0).2).2).2).2).2
theorem run03_1 : BW.both (BW.both (BW.both (pair 16384 632 170 38 329 47 303 753 238 808 394) (BW.both (pair 16384 1020 170 38 262 47 758 753 998 808 22) (pair 16384 1004 171 38 902 47 102 753 935 808 69))) (BW.both (BW.both (pair 16384 943 168 47 496 66 447 753 567 808 376) (pair 16384 881 171 36 724 38 157 753 151 808 730)) (BW.both (pair 16384 864 171 36 233 38 631 753 435 808 429) (pair 16384 974 170 36 242 38 732 808 658 977 316)))) (BW.both (BW.both (BW.both (pair 16384 853 169 38 68 47 785 808 827 977 26) (pair 16384 942 168 36 270 38 672 977 637 1155 305)) (BW.both (pair 16384 575 167 38 497 47 78 977 204 1155 371) (pair 16384 1012 165 47 308 66 704 808 71 977 941))) (BW.both (BW.both (pair 16384 686 166 47 307 66 379 808 249 977 437) (pair 16384 535 167 47 316 66 219 808 346 977 189)) (BW.both (pair 16384 948 168 47 860 66 88 808 650 977 298) (pair 16384 945 164 66 194 72 751 808 221 977 724)))) = true := by decide +kernel
theorem test170_64 : pair 16384 632 170 38 329 47 303 753 238 808 394 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).1).1).1
theorem test170_68 : pair 16384 1020 170 38 262 47 758 753 998 808 22 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).1).1).2).1
theorem test171_64 : pair 16384 1004 171 38 902 47 102 753 935 808 69 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).1).1).2).2
theorem test168_72 : pair 16384 943 168 47 496 66 447 753 567 808 376 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).1).2).1).1
theorem test171_60 : pair 16384 881 171 36 724 38 157 753 151 808 730 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).1).2).1).2
theorem test171_62 : pair 16384 864 171 36 233 38 631 753 435 808 429 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).1).2).2).1
theorem test170_56 : pair 16384 974 170 36 242 38 732 808 658 977 316 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).1).2).2).2
theorem test169_64 : pair 16384 853 169 38 68 47 785 808 827 977 26 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).2).1).1).1
theorem test168_48 : pair 16384 942 168 36 270 38 672 977 637 1155 305 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).2).1).1).2
theorem test167_48 : pair 16384 575 167 38 497 47 78 977 204 1155 371 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).2).1).2).1
theorem test165_64 : pair 16384 1012 165 47 308 66 704 808 71 977 941 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).2).1).2).2
theorem test166_64 : pair 16384 686 166 47 307 66 379 808 249 977 437 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).2).2).1).1
theorem test167_64 : pair 16384 535 167 47 316 66 219 808 346 977 189 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).2).2).1).2
theorem test168_64 : pair 16384 948 168 47 860 66 88 808 650 977 298 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).2).2).2).1
theorem test164_64 : pair 16384 945 164 66 194 72 751 808 221 977 724 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_1).2).2).2).2
theorem run03_2 : BW.both (BW.both (BW.both (pair 16384 1017 164 185 865 205 152 404 434 428 583) (pair 16384 762 164 185 558 205 204 404 481 428 281)) (BW.both (pair 16384 975 164 185 541 205 434 404 906 428 69) (BW.both (pair 16384 1007 164 181 147 185 860 404 112 428 895) (pair 16384 873 164 185 177 205 696 388 651 404 222)))) (BW.both (BW.both (pair 16384 663 165 181 64 185 599 370 385 388 278) (pair 16384 771 148 388 145 404 626 808 300 977 471)) (BW.both (pair 16384 783 149 388 766 404 17 808 474 977 309) (BW.both (pair 16384 715 147 404 250 428 465 808 61 977 654) (pair 16384 802 150 370 760 388 42 808 704 977 98)))) = true := by decide +kernel
theorem test164_176 : pair 16384 1017 164 185 865 205 152 404 434 428 583 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).1).1).1
theorem test164_178 : pair 16384 762 164 185 558 205 204 404 481 428 281 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).1).1).2
theorem test164_180 : pair 16384 975 164 185 541 205 434 404 906 428 69 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).1).2).1
theorem test164_172 : pair 16384 1007 164 181 147 185 860 404 112 428 895 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).1).2).2).1
theorem test164_184 : pair 16384 873 164 185 177 205 696 388 651 404 222 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).1).2).2).2
theorem test165_176 : pair 16384 663 165 181 64 185 599 370 385 388 278 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).2).1).1
theorem test148_128 : pair 16384 771 148 388 145 404 626 808 300 977 471 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).2).1).2
theorem test149_128 : pair 16384 783 149 388 766 404 17 808 474 977 309 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).2).2).1
theorem test147_128 : pair 16384 715 147 404 250 428 465 808 61 977 654 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).2).2).2).1
theorem test150_128 : pair 16384 802 150 370 760 388 42 808 704 977 98 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_2).2).2).2).2
theorem run03_3 : BW.both (BW.both (pair 16384 823 165 165 643 173 180 404 434 428 389) (pair 16384 1020 162 238 794 251 226 404 665 428 355)) (BW.both (pair 16384 774 161 259 56 265 718 404 313 428 461) (BW.both (pair 16384 644 153 404 29 428 615 565 178 599 466) (pair 16384 1008 154 404 685 428 323 565 932 599 76))) = true := by decide +kernel
theorem test165_160 : pair 16384 823 165 165 643 173 180 404 434 428 389 = true := (BW.both_iff.mp (BW.both_iff.mp run03_3).1).1
theorem test162_192 : pair 16384 1020 162 238 794 251 226 404 665 428 355 = true := (BW.both_iff.mp (BW.both_iff.mp run03_3).1).2
theorem test161_192 : pair 16384 774 161 259 56 265 718 404 313 428 461 = true := (BW.both_iff.mp (BW.both_iff.mp run03_3).2).1
theorem test153_192 : pair 16384 644 153 404 29 428 615 565 178 599 466 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_3).2).2).1
theorem test154_192 : pair 16384 1008 154 404 685 428 323 565 932 599 76 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_3).2).2).2
theorem run03_4 : BW.both (BW.both (BW.both (pair 16384 541 192 0 541 0 0 81 254 90 287) (pair 16384 1024 191 0 1024 0 0 90 521 101 503)) (BW.both (pair 16384 771 175 81 107 90 664 185 728 205 43) (pair 16384 848 174 90 507 101 341 185 284 205 564))) (BW.both (BW.both (pair 16384 1002 190 0 1002 0 0 185 481 205 521) (pair 16384 980 186 38 493 47 487 81 137 90 843)) (BW.both (pair 16384 989 187 38 808 47 181 81 794 90 195) (pair 16384 865 185 38 147 47 718 90 465 101 400))) = true := by decide +kernel
theorem test192_0 : pair 16384 541 192 0 541 0 0 81 254 90 287 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_4).1).1).1
theorem test191_0 : pair 16384 1024 191 0 1024 0 0 90 521 101 503 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_4).1).1).2
theorem test175_128 : pair 16384 771 175 81 107 90 664 185 728 205 43 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_4).1).2).1
theorem test174_128 : pair 16384 848 174 90 507 101 341 185 284 205 564 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_4).1).2).2
theorem test190_0 : pair 16384 1002 190 0 1002 0 0 185 481 205 521 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_4).2).1).1
theorem test186_128 : pair 16384 980 186 38 493 47 487 81 137 90 843 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_4).2).1).2
theorem test187_128 : pair 16384 989 187 38 808 47 181 81 794 90 195 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_4).2).2).1
theorem test185_128 : pair 16384 865 185 38 147 47 718 90 465 101 400 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_4).2).2).2
theorem run03_5 : BW.both (BW.both (pair 16384 800 173 21 165 36 635 661 101 697 699) (BW.both (pair 16384 1018 174 21 431 36 587 661 771 697 247) (pair 16384 972 175 21 732 36 240 661 42 697 930))) (BW.both (pair 16384 923 176 21 855 36 68 661 536 697 387) (BW.both (pair 16384 739 172 21 83 36 656 749 499 753 240) (pair 16384 766 175 21 686 36 80 749 465 753 301))) = true := by decide +kernel
theorem test173_60 : pair 16384 800 173 21 165 36 635 661 101 697 699 = true := (BW.both_iff.mp (BW.both_iff.mp run03_5).1).1
theorem test174_56 : pair 16384 1018 174 21 431 36 587 661 771 697 247 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_5).1).2).1
theorem test175_52 : pair 16384 972 175 21 732 36 240 661 42 697 930 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_5).1).2).2
theorem test176_48 : pair 16384 923 176 21 855 36 68 661 536 697 387 = true := (BW.both_iff.mp (BW.both_iff.mp run03_5).2).1
theorem test172_60 : pair 16384 739 172 21 83 36 656 749 499 753 240 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_5).2).2).1
theorem test175_48 : pair 16384 766 175 21 686 36 80 749 465 753 301 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run03_5).2).2).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98SlabRun04 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run04_0 : BW.both (BW.both (BW.both (BW.both (pair 16384 581 189 11 287 21 294 129 47 147 534) (BW.both (pair 16384 867 160 129 666 147 201 808 724 977 143) (pair 16384 952 176 11 282 21 670 753 247 808 705))) (BW.both (pair 16384 987 178 11 727 21 260 753 887 808 100) (BW.both (pair 16384 734 174 11 52 21 682 808 324 977 410) (pair 16384 712 175 11 131 21 581 808 546 977 166)))) (BW.both (BW.both (pair 16384 656 176 11 474 21 182 808 159 977 497) (BW.both (pair 16384 1022 177 11 660 21 362 808 989 977 33) (pair 16384 800 172 21 200 36 600 753 295 808 505))) (BW.both (BW.both (pair 16384 625 173 21 338 36 287 753 182 808 443) (pair 16384 950 174 21 724 36 226 753 392 808 558)) (BW.both (pair 16384 593 171 21 251 36 342 808 168 977 425) (pair 16384 730 171 21 91 36 639 808 602 977 128))))) (BW.both (BW.both (BW.both (pair 16384 699 172 21 370 36 329 808 425 977 274) (BW.both (pair 16384 856 173 21 607 36 249 808 635 977 221) (pair 16384 999 174 21 840 36 159 808 956 977 43))) (BW.both (pair 16384 859 172 11 146 21 713 977 189 1155 670) (BW.both (pair 16384 944 173 11 252 21 692 977 548 1155 396) (pair 16384 787 174 11 435 21 352 977 384 1155 403)))) (BW.both (BW.both (pair 16384 1020 175 11 651 21 369 977 886 1155 134) (BW.both (pair 16384 996 171 11 72 21 924 1155 868 1368 128) (pair 16384 694 169 21 15 36 679 977 683 1155 11))) (BW.both (BW.both (pair 16384 891 170 21 289 36 602 977 870 1155 21) (pair 16384 984 166 21 389 36 595 1155 25 1368 959)) (BW.both (pair 16384 986 169 21 923 36 63 1155 281 1368 705) (pair 16384 957 170 21 945 36 12 1155 547 1368 410))))) = true := by decide +kernel
theorem test189_64 : pair 16384 581 189 11 287 21 294 129 47 147 534 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).1).1).1
theorem test160_96 : pair 16384 867 160 129 666 147 201 808 724 977 143 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).1).1).2).1
theorem test176_40 : pair 16384 952 176 11 282 21 670 753 247 808 705 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).1).1).2).2
theorem test178_32 : pair 16384 987 178 11 727 21 260 753 887 808 100 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).1).2).1
theorem test174_40 : pair 16384 734 174 11 52 21 682 808 324 977 410 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).1).2).2).1
theorem test175_40 : pair 16384 712 175 11 131 21 581 808 546 977 166 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).1).2).2).2
theorem test176_32 : pair 16384 656 176 11 474 21 182 808 159 977 497 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).2).1).1
theorem test177_32 : pair 16384 1022 177 11 660 21 362 808 989 977 33 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).2).1).2).1
theorem test172_56 : pair 16384 800 172 21 200 36 600 753 295 808 505 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).2).1).2).2
theorem test173_52 : pair 16384 625 173 21 338 36 287 753 182 808 443 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).2).2).1).1
theorem test174_50 : pair 16384 950 174 21 724 36 226 753 392 808 558 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).2).2).1).2
theorem test171_48 : pair 16384 593 171 21 251 36 342 808 168 977 425 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).2).2).2).1
theorem test171_56 : pair 16384 730 171 21 91 36 639 808 602 977 128 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).1).2).2).2).2
theorem test172_48 : pair 16384 699 172 21 370 36 329 808 425 977 274 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).1).1).1
theorem test173_48 : pair 16384 856 173 21 607 36 249 808 635 977 221 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).1).1).2).1
theorem test174_48 : pair 16384 999 174 21 840 36 159 808 956 977 43 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).1).1).2).2
theorem test172_32 : pair 16384 859 172 11 146 21 713 977 189 1155 670 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).1).2).1
theorem test173_32 : pair 16384 944 173 11 252 21 692 977 548 1155 396 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).1).2).2).1
theorem test174_32 : pair 16384 787 174 11 435 21 352 977 384 1155 403 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).1).2).2).2
theorem test175_32 : pair 16384 1020 175 11 651 21 369 977 886 1155 134 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).2).1).1
theorem test171_32 : pair 16384 996 171 11 72 21 924 1155 868 1368 128 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).2).1).2).1
theorem test169_48 : pair 16384 694 169 21 15 36 679 977 683 1155 11 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).2).1).2).2
theorem test170_48 : pair 16384 891 170 21 289 36 602 977 870 1155 21 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).2).2).1).1
theorem test166_32 : pair 16384 984 166 21 389 36 595 1155 25 1368 959 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).2).2).1).2
theorem test169_32 : pair 16384 986 169 21 923 36 63 1155 281 1368 705 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).2).2).2).1
theorem test170_32 : pair 16384 957 170 21 945 36 12 1155 547 1368 410 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_0).2).2).2).2).2
theorem run04_1 : BW.both (BW.both (BW.both (BW.both (pair 16384 616 152 101 277 129 339 1742 171 1916 445) (pair 16384 642 153 101 349 129 293 1742 494 1916 148)) (BW.both (pair 16384 858 148 101 84 129 774 1916 225 2439 633) (pair 16384 536 149 101 94 129 442 1916 265 2439 271))) (BW.both (BW.both (pair 16384 596 150 101 159 129 437 1916 423 2439 173) (pair 16384 935 151 101 342 129 593 1916 860 2439 75)) (BW.both (pair 16384 937 154 101 628 129 309 1493 209 1742 728) (pair 16384 1019 155 101 888 129 131 1493 756 1742 263)))) (BW.both (BW.both (BW.both (pair 16384 804 138 129 752 147 52 3415 511 4098 293) (pair 16384 653 136 101 47 129 606 3415 198 4098 455)) (BW.both (pair 16384 948 137 101 31 129 917 3415 453 4098 495) (pair 16384 760 139 101 490 129 270 3415 271 4098 489))) (BW.both (BW.both (pair 16384 722 140 101 710 129 12 3415 206 4098 516) (pair 16384 663 140 101 31 129 632 3415 511 4098 152)) (BW.both (pair 16384 757 144 129 642 147 115 2439 450 3415 307) (pair 16384 956 145 129 843 147 113 2439 701 3415 255)))) = true := by decide +kernel
theorem test152_64 : pair 16384 616 152 101 277 129 339 1742 171 1916 445 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).1).1).1).1
theorem test153_64 : pair 16384 642 153 101 349 129 293 1742 494 1916 148 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).1).1).1).2
theorem test148_64 : pair 16384 858 148 101 84 129 774 1916 225 2439 633 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).1).1).2).1
theorem test149_64 : pair 16384 536 149 101 94 129 442 1916 265 2439 271 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).1).1).2).2
theorem test150_64 : pair 16384 596 150 101 159 129 437 1916 423 2439 173 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).1).2).1).1
theorem test151_64 : pair 16384 935 151 101 342 129 593 1916 860 2439 75 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).1).2).1).2
theorem test154_64 : pair 16384 937 154 101 628 129 309 1493 209 1742 728 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).1).2).2).1
theorem test155_64 : pair 16384 1019 155 101 888 129 131 1493 756 1742 263 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).1).2).2).2
theorem test138_64 : pair 16384 804 138 129 752 147 52 3415 511 4098 293 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).2).1).1).1
theorem test136_64 : pair 16384 653 136 101 47 129 606 3415 198 4098 455 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).2).1).1).2
theorem test137_64 : pair 16384 948 137 101 31 129 917 3415 453 4098 495 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).2).1).2).1
theorem test139_64 : pair 16384 760 139 101 490 129 270 3415 271 4098 489 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).2).1).2).2
theorem test140_64 : pair 16384 722 140 101 710 129 12 3415 206 4098 516 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).2).2).1).1
theorem test140_72 : pair 16384 663 140 101 31 129 632 3415 511 4098 152 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).2).2).1).2
theorem test144_64 : pair 16384 757 144 129 642 147 115 2439 450 3415 307 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).2).2).2).1
theorem test145_64 : pair 16384 956 145 129 843 147 113 2439 701 3415 255 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_1).2).2).2).2
theorem run04_2 : BW.both (BW.both (BW.both (pair 16384 709 170 101 94 129 615 259 92 265 617) (pair 16384 959 169 101 366 129 593 339 905 355 54)) (BW.both (pair 16384 620 163 259 426 265 194 339 513 355 107) (BW.both (pair 16384 840 163 251 729 259 111 339 80 355 760) (pair 16384 932 163 251 369 259 563 339 386 355 546)))) (BW.both (BW.both (pair 16384 831 140 251 78 259 753 2439 808 3415 23) (pair 16384 746 136 259 352 265 394 2439 371 3415 375)) (BW.both (pair 16384 606 137 259 299 265 307 2439 370 3415 236) (BW.both (pair 16384 955 138 259 536 265 419 2439 695 3415 260) (pair 16384 876 139 259 671 265 205 2439 743 3415 133)))) = true := by decide +kernel
theorem test170_128 : pair 16384 709 170 101 94 129 615 259 92 265 617 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).1).1).1
theorem test169_128 : pair 16384 959 169 101 366 129 593 339 905 355 54 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).1).1).2
theorem test163_224 : pair 16384 620 163 259 426 265 194 339 513 355 107 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).1).2).1
theorem test163_218 : pair 16384 840 163 251 729 259 111 339 80 355 760 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).1).2).2).1
theorem test163_220 : pair 16384 932 163 251 369 259 563 339 386 355 546 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).1).2).2).2
theorem test140_96 : pair 16384 831 140 251 78 259 753 2439 808 3415 23 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).2).1).1
theorem test136_96 : pair 16384 746 136 259 352 265 394 2439 371 3415 375 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).2).1).2
theorem test137_96 : pair 16384 606 137 259 299 265 307 2439 370 3415 236 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).2).2).1
theorem test138_96 : pair 16384 955 138 259 536 265 419 2439 695 3415 260 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).2).2).2).1
theorem test139_96 : pair 16384 876 139 259 671 265 205 2439 743 3415 133 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_2).2).2).2).2
theorem run04_3 : BW.both (BW.both (pair 16384 641 180 11 585 21 56 634 208 661 433) (BW.both (pair 16384 912 178 11 38 21 874 506 61 543 851) (pair 16384 588 179 11 98 21 490 506 586 543 2))) (BW.both (pair 16384 990 181 11 812 21 178 506 630 543 360) (BW.both (pair 16384 748 168 181 76 185 672 251 705 259 43) (pair 16384 898 160 181 686 185 212 634 414 661 484))) = true := by decide +kernel
theorem test180_32 : pair 16384 641 180 11 585 21 56 634 208 661 433 = true := (BW.both_iff.mp (BW.both_iff.mp run04_3).1).1
theorem test178_48 : pair 16384 912 178 11 38 21 874 506 61 543 851 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_3).1).2).1
theorem test179_48 : pair 16384 588 179 11 98 21 490 506 586 543 2 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_3).1).2).2
theorem test181_32 : pair 16384 990 181 11 812 21 178 506 630 543 360 = true := (BW.both_iff.mp (BW.both_iff.mp run04_3).2).1
theorem test168_192 : pair 16384 748 168 181 76 185 672 251 705 259 43 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_3).2).2).1
theorem test160_128 : pair 16384 898 160 181 686 185 212 634 414 661 484 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_3).2).2).2
theorem run04_4 : BW.both (BW.both (pair 16384 704 162 101 203 129 501 749 344 753 360) (BW.both (pair 16384 555 161 101 38 129 517 753 150 808 405) (pair 16384 794 163 101 644 129 150 753 694 808 100))) (BW.both (BW.both (pair 16384 626 157 101 398 129 228 977 16 1155 610) (pair 16384 579 158 101 447 129 132 977 187 1155 392)) (BW.both (pair 16384 605 159 101 550 129 55 977 367 1155 238) (pair 16384 769 156 101 353 129 416 1155 542 1368 227))) = true := by decide +kernel
theorem test162_96 : pair 16384 704 162 101 203 129 501 749 344 753 360 = true := (BW.both_iff.mp (BW.both_iff.mp run04_4).1).1
theorem test161_96 : pair 16384 555 161 101 38 129 517 753 150 808 405 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_4).1).2).1
theorem test163_96 : pair 16384 794 163 101 644 129 150 753 694 808 100 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_4).1).2).2
theorem test157_64 : pair 16384 626 157 101 398 129 228 977 16 1155 610 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_4).2).1).1
theorem test158_64 : pair 16384 579 158 101 447 129 132 977 187 1155 392 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_4).2).1).2
theorem test159_64 : pair 16384 605 159 101 550 129 55 977 367 1155 238 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_4).2).2).1
theorem test156_64 : pair 16384 769 156 101 353 129 416 1155 542 1368 227 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run04_4).2).2).2
theorem run04_5 : BW.both (BW.both (pair 16384 594 173 21 222 36 372 737 445 745 149) (pair 16384 773 174 21 501 36 272 737 201 745 572)) (BW.both (pair 16384 935 172 21 41 36 894 729 480 737 455) (pair 16384 925 187 21 670 36 255 147 716 154 209)) = true := by decide +kernel
theorem test173_56 : pair 16384 594 173 21 222 36 372 737 445 745 149 = true := (BW.both_iff.mp (BW.both_iff.mp run04_5).1).1
theorem test174_52 : pair 16384 773 174 21 501 36 272 737 201 745 572 = true := (BW.both_iff.mp (BW.both_iff.mp run04_5).1).2
theorem test172_62 : pair 16384 935 172 21 41 36 894 729 480 737 455 = true := (BW.both_iff.mp (BW.both_iff.mp run04_5).2).1
theorem test187_96 : pair 16384 925 187 21 670 36 255 147 716 154 209 = true := (BW.both_iff.mp (BW.both_iff.mp run04_5).2).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98SlabRun06 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run06_0 : BW.both (BW.both (BW.both (BW.both (pair 16384 969 163 231 924 236 45 370 201 388 768) (pair 16384 779 163 231 545 236 234 370 249 388 530)) (BW.both (pair 16384 976 163 231 438 236 538 370 419 388 557) (BW.both (pair 16384 712 163 231 141 236 571 370 383 388 329) (pair 16384 1010 163 206 42 231 968 370 95 388 915)))) (BW.both (BW.both (pair 16384 638 164 206 525 231 113 370 456 388 182) (pair 16384 975 163 236 219 238 756 370 736 388 239)) (BW.both (pair 16384 861 163 206 318 231 543 388 217 404 644) (BW.both (pair 16384 998 163 206 293 231 705 388 453 404 545) (pair 16384 762 163 206 185 231 577 388 448 404 314))))) (BW.both (BW.both (BW.both (pair 16384 950 163 206 183 231 767 388 683 404 267) (pair 16384 1022 163 206 145 231 877 388 869 404 153)) (BW.both (pair 16384 894 163 206 82 231 812 388 875 404 19) (BW.both (pair 16384 769 163 206 672 231 97 404 165 428 604) (pair 16384 789 163 206 610 231 179 404 326 428 463)))) (BW.both (BW.both (pair 16384 976 163 206 656 231 320 404 593 428 383) (pair 16384 923 163 206 527 231 396 404 737 428 186)) (BW.both (pair 16384 859 163 206 404 231 455 404 846 428 13) (BW.both (pair 16384 840 165 206 691 231 149 331 772 339 68) (pair 16384 904 164 231 384 236 520 331 87 339 817))))) = true := by decide +kernel
theorem test163_202 : pair 16384 969 163 231 924 236 45 370 201 388 768 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).1).1).1
theorem test163_203 : pair 16384 779 163 231 545 236 234 370 249 388 530 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).1).1).2
theorem test163_204 : pair 16384 976 163 231 438 236 538 370 419 388 557 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).1).2).1
theorem test163_205 : pair 16384 712 163 231 141 236 571 370 383 388 329 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).1).2).2).1
theorem test163_201 : pair 16384 1010 163 206 42 231 968 370 95 388 915 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).1).2).2).2
theorem test164_192 : pair 16384 638 164 206 525 231 113 370 456 388 182 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).2).1).1
theorem test163_207 : pair 16384 975 163 236 219 238 756 370 736 388 239 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).2).1).2
theorem test163_194 : pair 16384 861 163 206 318 231 543 388 217 404 644 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).2).2).1
theorem test163_196 : pair 16384 998 163 206 293 231 705 388 453 404 545 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).2).2).2).1
theorem test163_197 : pair 16384 762 163 206 185 231 577 388 448 404 314 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).1).2).2).2).2
theorem test163_198 : pair 16384 950 163 206 183 231 767 388 683 404 267 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).1).1).1
theorem test163_199 : pair 16384 1022 163 206 145 231 877 388 869 404 153 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).1).1).2
theorem test163_200 : pair 16384 894 163 206 82 231 812 388 875 404 19 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).1).2).1
theorem test163_184 : pair 16384 769 163 206 672 231 97 404 165 428 604 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).1).2).2).1
theorem test163_186 : pair 16384 789 163 206 610 231 179 404 326 428 463 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).1).2).2).2
theorem test163_188 : pair 16384 976 163 206 656 231 320 404 593 428 383 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).2).1).1
theorem test163_190 : pair 16384 923 163 206 527 231 396 404 737 428 186 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).2).1).2
theorem test163_192 : pair 16384 859 163 206 404 231 455 404 846 428 13 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).2).2).1
theorem test165_192 : pair 16384 840 165 206 691 231 149 331 772 339 68 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).2).2).2).1
theorem test164_208 : pair 16384 904 164 231 384 236 520 331 87 339 817 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_0).2).2).2).2).2
theorem run06_1 : BW.both (BW.both (BW.both (pair 16384 855 172 38 636 47 219 634 210 661 645) (BW.both (pair 16384 775 169 47 185 66 590 634 446 661 329) (pair 16384 866 171 47 862 66 4 634 557 661 309))) (BW.both (BW.both (pair 16384 889 121 38 6 47 883 4781 612 9820 277) (pair 16384 717 122 38 77 47 640 4781 501 9820 216)) (BW.both (pair 16384 728 123 38 153 47 575 4781 516 9820 212) (pair 16384 992 124 38 308 47 684 4781 714 9820 278)))) (BW.both (BW.both (pair 16384 603 117 47 483 66 120 4781 389 9820 214) (BW.both (pair 16384 525 118 47 448 66 77 4781 344 9820 181) (pair 16384 855 119 47 774 66 81 4781 570 9820 285))) (BW.both (BW.both (pair 16384 942 120 47 900 66 42 4781 638 9820 304) (pair 16384 785 173 47 727 66 58 475 639 506 146)) (BW.both (pair 16384 920 172 47 684 66 236 506 628 543 292) (pair 16384 912 174 38 729 47 183 475 56 506 856)))) = true := by decide +kernel
theorem test172_68 : pair 16384 855 172 38 636 47 219 634 210 661 645 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).1).1).1
theorem test169_84 : pair 16384 775 169 47 185 66 590 634 446 661 329 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).1).1).2).1
theorem test171_72 : pair 16384 866 171 47 862 66 4 634 557 661 309 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).1).1).2).2
theorem test121_32 : pair 16384 889 121 38 6 47 883 4781 612 9820 277 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).1).2).1).1
theorem test122_32 : pair 16384 717 122 38 77 47 640 4781 501 9820 216 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).1).2).1).2
theorem test123_32 : pair 16384 728 123 38 153 47 575 4781 516 9820 212 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).1).2).2).1
theorem test124_32 : pair 16384 992 124 38 308 47 684 4781 714 9820 278 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).1).2).2).2
theorem test117_32 : pair 16384 603 117 47 483 66 120 4781 389 9820 214 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).2).1).1
theorem test118_32 : pair 16384 525 118 47 448 66 77 4781 344 9820 181 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).2).1).2).1
theorem test119_32 : pair 16384 855 119 47 774 66 81 4781 570 9820 285 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).2).1).2).2
theorem test120_32 : pair 16384 942 120 47 900 66 42 4781 638 9820 304 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).2).2).1).1
theorem test173_80 : pair 16384 785 173 47 727 66 58 475 639 506 146 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).2).2).1).2
theorem test172_80 : pair 16384 920 172 47 684 66 236 506 628 543 292 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).2).2).2).1
theorem test174_64 : pair 16384 912 174 38 729 47 183 475 56 506 856 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_1).2).2).2).2
theorem run06_2 : BW.both (BW.both (BW.both (pair 16384 901 173 38 828 47 73 565 36 599 865) (pair 16384 885 172 38 275 47 610 599 810 634 75)) (BW.both (pair 16384 617 165 101 376 129 241 565 5 599 612) (BW.both (pair 16384 973 165 101 440 129 533 565 581 599 392) (pair 16384 698 166 101 683 129 15 565 307 599 391)))) (BW.both (BW.both (pair 16384 640 164 101 201 129 439 599 169 634 471) (pair 16384 834 165 101 639 129 195 599 331 634 503)) (BW.both (pair 16384 749 176 21 497 36 252 565 338 599 411) (BW.both (pair 16384 747 177 21 684 36 63 565 235 599 512) (pair 16384 921 175 21 501 36 420 599 199 634 722)))) = true := by decide +kernel
theorem test173_64 : pair 16384 901 173 38 828 47 73 565 36 599 865 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).1).1).1
theorem test172_72 : pair 16384 885 172 38 275 47 610 599 810 634 75 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).1).1).2
theorem test165_116 : pair 16384 617 165 101 376 129 241 565 5 599 612 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).1).2).1
theorem test165_120 : pair 16384 973 165 101 440 129 533 565 581 599 392 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).1).2).2).1
theorem test166_112 : pair 16384 698 166 101 683 129 15 565 307 599 391 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).1).2).2).2
theorem test164_112 : pair 16384 640 164 101 201 129 439 599 169 634 471 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).2).1).1
theorem test165_112 : pair 16384 834 165 101 639 129 195 599 331 634 503 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).2).1).2
theorem test176_56 : pair 16384 749 176 21 497 36 252 565 338 599 411 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).2).2).1
theorem test177_48 : pair 16384 747 177 21 684 36 63 565 235 599 512 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).2).2).2).1
theorem test175_56 : pair 16384 921 175 21 501 36 420 599 199 634 722 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_2).2).2).2).2
theorem run06_3 : BW.both (BW.both (BW.both (pair 16384 868 121 165 394 173 474 4098 494 4781 374) (pair 16384 711 122 165 536 173 175 4098 434 4781 277)) (BW.both (pair 16384 968 119 173 505 177 463 4098 477 4781 491) (pair 16384 778 120 173 659 177 119 4098 373 4781 405))) (BW.both (BW.both (pair 16384 1021 118 177 632 181 389 4098 482 4781 539) (pair 16384 778 117 181 232 185 546 4098 328 4781 450)) (BW.both (pair 16384 764 164 177 252 181 512 432 625 453 139) (BW.both (pair 16384 843 164 173 678 177 165 432 135 453 708) (pair 16384 521 164 173 112 177 409 432 223 453 298)))) = true := by decide +kernel
theorem test121_64 : pair 16384 868 121 165 394 173 474 4098 494 4781 374 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).1).1).1
theorem test122_64 : pair 16384 711 122 165 536 173 175 4098 434 4781 277 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).1).1).2
theorem test119_64 : pair 16384 968 119 173 505 177 463 4098 477 4781 491 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).1).2).1
theorem test120_64 : pair 16384 778 120 173 659 177 119 4098 373 4781 405 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).1).2).2
theorem test118_64 : pair 16384 1021 118 177 632 181 389 4098 482 4781 539 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).2).1).1
theorem test117_64 : pair 16384 778 117 181 232 185 546 4098 328 4781 450 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).2).1).2
theorem test164_168 : pair 16384 764 164 177 252 181 512 432 625 453 139 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).2).2).1
theorem test164_164 : pair 16384 843 164 173 678 177 165 432 135 453 708 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).2).2).2).1
theorem test164_166 : pair 16384 521 164 173 112 177 409 432 223 453 298 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_3).2).2).2).2
theorem run06_4 : BW.both (BW.both (pair 16384 633 138 565 596 599 37 1368 49 1493 584) (BW.both (pair 16384 907 136 565 179 599 728 1493 484 1742 423) (pair 16384 754 137 565 419 599 335 1493 591 1742 163))) (BW.both (pair 16384 845 139 543 481 565 364 1368 501 1493 344) (BW.both (pair 16384 718 171 47 402 66 316 543 344 565 374) (pair 16384 792 170 47 291 66 501 565 138 599 654))) = true := by decide +kernel
theorem test138_128 : pair 16384 633 138 565 596 599 37 1368 49 1493 584 = true := (BW.both_iff.mp (BW.both_iff.mp run06_4).1).1
theorem test136_128 : pair 16384 907 136 565 179 599 728 1493 484 1742 423 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_4).1).2).1
theorem test137_128 : pair 16384 754 137 565 419 599 335 1493 591 1742 163 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_4).1).2).2
theorem test139_128 : pair 16384 845 139 543 481 565 364 1368 501 1493 344 = true := (BW.both_iff.mp (BW.both_iff.mp run06_4).2).1
theorem test171_80 : pair 16384 718 171 47 402 66 316 543 344 565 374 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_4).2).2).1
theorem test170_80 : pair 16384 792 170 47 291 66 501 565 138 599 654 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_4).2).2).2
theorem run06_5 : BW.both (BW.both (pair 16384 970 152 185 580 205 390 1155 206 1368 764) (BW.both (pair 16384 633 151 185 190 205 443 1368 535 1493 98) (pair 16384 710 153 181 349 185 361 1155 178 1368 532))) (BW.both (BW.both (pair 16384 874 181 0 874 0 0 1155 304 1368 570) (pair 16384 990 182 0 990 0 0 1155 740 1368 250)) (BW.both (pair 16384 949 179 0 949 0 0 1368 99 1493 850) (pair 16384 533 180 0 533 0 0 1368 461 1493 72))) = true := by decide +kernel
theorem test152_96 : pair 16384 970 152 185 580 205 390 1155 206 1368 764 = true := (BW.both_iff.mp (BW.both_iff.mp run06_5).1).1
theorem test151_96 : pair 16384 633 151 185 190 205 443 1368 535 1493 98 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_5).1).2).1
theorem test153_104 : pair 16384 710 153 181 349 185 361 1155 178 1368 532 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_5).1).2).2
theorem test181_0 : pair 16384 874 181 0 874 0 0 1155 304 1368 570 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_5).2).1).1
theorem test182_0 : pair 16384 990 182 0 990 0 0 1155 740 1368 250 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_5).2).1).2
theorem test179_0 : pair 16384 949 179 0 949 0 0 1368 99 1493 850 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_5).2).2).1
theorem test180_0 : pair 16384 533 180 0 533 0 0 1368 461 1493 72 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run06_5).2).2).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98SlabRun07 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run07_0 : BW.both (BW.both (BW.both (BW.both (pair 16384 911 169 66 857 72 54 599 808 634 103) (pair 16384 969 168 72 834 81 135 599 343 634 626)) (BW.both (pair 16384 1007 168 66 617 72 390 634 41 661 966) (pair 16384 593 168 66 275 72 318 634 183 661 410))) (BW.both (BW.both (pair 16384 976 168 66 306 72 670 634 559 661 417) (pair 16384 961 168 66 86 72 875 634 921 661 40)) (BW.both (pair 16384 766 167 72 166 81 600 634 297 661 469) (BW.both (pair 16384 534 167 72 59 81 475 634 339 661 195) (pair 16384 974 167 81 718 90 256 599 351 634 623))))) (BW.both (BW.both (BW.both (pair 16384 816 167 81 428 90 388 599 579 634 237) (pair 16384 873 166 90 606 101 267 599 132 634 741)) (BW.both (pair 16384 922 166 90 296 101 626 599 750 634 172) (pair 16384 956 166 81 79 90 877 634 262 661 694))) (BW.both (BW.both (pair 16384 546 167 81 519 90 27 634 545 661 1) (pair 16384 912 165 90 17 101 895 634 214 661 698)) (BW.both (pair 16384 838 168 72 318 81 520 565 220 599 618) (BW.both (pair 16384 808 167 81 2 90 806 565 435 599 373) (pair 16384 889 168 81 523 90 366 543 806 565 83))))) = true := by decide +kernel
theorem test169_88 : pair 16384 911 169 66 857 72 54 599 808 634 103 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).1).1).1
theorem test168_94 : pair 16384 969 168 72 834 81 135 599 343 634 626 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).1).1).2
theorem test168_89 : pair 16384 1007 168 66 617 72 390 634 41 661 966 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).1).2).1
theorem test168_90 : pair 16384 593 168 66 275 72 318 634 183 661 410 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).1).2).2
theorem test168_91 : pair 16384 976 168 66 306 72 670 634 559 661 417 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).2).1).1
theorem test168_92 : pair 16384 961 168 66 86 72 875 634 921 661 40 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).2).1).2
theorem test167_96 : pair 16384 766 167 72 166 81 600 634 297 661 469 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).2).2).1
theorem test167_97 : pair 16384 534 167 72 59 81 475 634 339 661 195 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).2).2).2).1
theorem test167_100 : pair 16384 974 167 81 718 90 256 599 351 634 623 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).1).2).2).2).2
theorem test167_102 : pair 16384 816 167 81 428 90 388 599 579 634 237 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).1).1).1
theorem test166_104 : pair 16384 873 166 90 606 101 267 599 132 634 741 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).1).1).2
theorem test166_108 : pair 16384 922 166 90 296 101 626 599 750 634 172 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).1).2).1
theorem test166_100 : pair 16384 956 166 81 79 90 877 634 262 661 694 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).1).2).2
theorem test167_98 : pair 16384 546 167 81 519 90 27 634 545 661 1 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).2).1).1
theorem test165_104 : pair 16384 912 165 90 17 101 895 634 214 661 698 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).2).1).2
theorem test168_96 : pair 16384 838 168 72 318 81 520 565 220 599 618 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).2).2).1
theorem test167_104 : pair 16384 808 167 81 2 90 806 565 435 599 373 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).2).2).2).1
theorem test168_104 : pair 16384 889 168 81 523 90 366 543 806 565 83 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_0).2).2).2).2).2
theorem run07_1 : BW.both (BW.both (BW.both (BW.both (pair 16384 977 156 238 697 251 280 697 410 729 567) (pair 16384 821 144 238 413 251 408 1916 637 2439 184)) (BW.both (pair 16384 852 145 238 756 251 96 1916 831 2439 21) (pair 16384 952 131 634 719 661 233 1742 44 1916 908))) (BW.both (BW.both (pair 16384 871 129 634 108 661 763 1916 698 2439 173) (pair 16384 974 130 634 398 661 576 1916 879 2439 95)) (BW.both (pair 16384 1008 123 661 125 697 883 1916 412 2439 596) (BW.both (pair 16384 1018 124 661 288 697 730 1916 457 2439 561) (pair 16384 559 125 661 261 697 298 1916 284 2439 275))))) (BW.both (BW.both (BW.both (pair 16384 579 126 661 359 697 220 1916 333 2439 246) (pair 16384 694 127 661 537 697 157 1916 445 2439 249)) (BW.both (pair 16384 557 128 661 518 697 39 1916 399 2439 158) (pair 16384 653 117 697 8 729 645 1916 198 2439 455))) (BW.both (BW.both (pair 16384 857 118 697 179 729 678 1916 255 2439 602) (pair 16384 778 119 697 326 729 452 1916 234 2439 544)) (BW.both (pair 16384 1009 120 697 619 729 390 1916 321 2439 688) (BW.both (pair 16384 926 121 697 740 729 186 1916 324 2439 602) (pair 16384 926 122 697 899 729 27 1916 352 2439 574))))) = true := by decide +kernel
theorem test156_128 : pair 16384 977 156 238 697 251 280 697 410 729 567 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).1).1).1
theorem test144_96 : pair 16384 821 144 238 413 251 408 1916 637 2439 184 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).1).1).2
theorem test145_96 : pair 16384 852 145 238 756 251 96 1916 831 2439 21 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).1).2).1
theorem test131_128 : pair 16384 952 131 634 719 661 233 1742 44 1916 908 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).1).2).2
theorem test129_128 : pair 16384 871 129 634 108 661 763 1916 698 2439 173 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).2).1).1
theorem test130_128 : pair 16384 974 130 634 398 661 576 1916 879 2439 95 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).2).1).2
theorem test123_128 : pair 16384 1008 123 661 125 697 883 1916 412 2439 596 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).2).2).1
theorem test124_128 : pair 16384 1018 124 661 288 697 730 1916 457 2439 561 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).2).2).2).1
theorem test125_128 : pair 16384 559 125 661 261 697 298 1916 284 2439 275 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).1).2).2).2).2
theorem test126_128 : pair 16384 579 126 661 359 697 220 1916 333 2439 246 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).1).1).1
theorem test127_128 : pair 16384 694 127 661 537 697 157 1916 445 2439 249 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).1).1).2
theorem test128_128 : pair 16384 557 128 661 518 697 39 1916 399 2439 158 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).1).2).1
theorem test117_128 : pair 16384 653 117 697 8 729 645 1916 198 2439 455 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).1).2).2
theorem test118_128 : pair 16384 857 118 697 179 729 678 1916 255 2439 602 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).2).1).1
theorem test119_128 : pair 16384 778 119 697 326 729 452 1916 234 2439 544 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).2).1).2
theorem test120_128 : pair 16384 1009 120 697 619 729 390 1916 321 2439 688 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).2).2).1
theorem test121_128 : pair 16384 926 121 697 740 729 186 1916 324 2439 602 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).2).2).2).1
theorem test122_128 : pair 16384 926 122 697 899 729 27 1916 352 2439 574 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_1).2).2).2).2).2
theorem run07_2 : BW.both (BW.both (BW.both (pair 16384 843 177 0 843 0 0 1493 202 1742 641) (pair 16384 963 178 0 963 0 0 1493 630 1742 333)) (BW.both (pair 16384 810 175 0 810 0 0 1742 70 1916 740) (BW.both (pair 16384 577 176 0 577 0 0 1742 419 1916 158) (pair 16384 725 134 599 399 634 326 1493 23 1742 702)))) (BW.both (BW.both (pair 16384 849 135 599 735 634 114 1493 238 1742 611) (pair 16384 956 132 599 28 634 928 1742 350 1916 606)) (BW.both (pair 16384 1016 133 599 275 634 741 1742 711 1916 305) (BW.both (pair 16384 909 159 206 721 231 188 599 381 634 528) (pair 16384 955 158 206 364 231 591 634 320 661 635)))) = true := by decide +kernel
theorem test177_0 : pair 16384 843 177 0 843 0 0 1493 202 1742 641 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).1).1).1
theorem test178_0 : pair 16384 963 178 0 963 0 0 1493 630 1742 333 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).1).1).2
theorem test175_0 : pair 16384 810 175 0 810 0 0 1742 70 1916 740 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).1).2).1
theorem test176_0 : pair 16384 577 176 0 577 0 0 1742 419 1916 158 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).1).2).2).1
theorem test134_128 : pair 16384 725 134 599 399 634 326 1493 23 1742 702 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).1).2).2).2
theorem test135_128 : pair 16384 849 135 599 735 634 114 1493 238 1742 611 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).2).1).1
theorem test132_128 : pair 16384 956 132 599 28 634 928 1742 350 1916 606 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).2).1).2
theorem test133_128 : pair 16384 1016 133 599 275 634 741 1742 711 1916 305 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).2).2).1
theorem test159_128 : pair 16384 909 159 206 721 231 188 599 381 634 528 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).2).2).2).1
theorem test158_128 : pair 16384 955 158 206 364 231 591 634 320 661 635 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_2).2).2).2).2
theorem run07_3 : BW.both (BW.both (BW.both (pair 16384 846 162 154 490 156 356 599 450 634 396) (pair 16384 732 161 165 2 173 730 599 400 634 332)) (BW.both (pair 16384 802 147 154 102 156 700 1916 596 2439 206) (pair 16384 619 146 156 556 165 63 1916 357 2439 262))) (BW.both (BW.both (pair 16384 784 141 156 123 165 661 2439 563 3415 221) (pair 16384 782 142 156 60 165 722 2439 637 3415 145)) (BW.both (pair 16384 817 143 156 84 165 733 2439 758 3415 59) (BW.both (pair 16384 1005 139 165 711 173 294 2439 171 3415 834) (pair 16384 619 140 165 331 173 288 2439 179 3415 440)))) = true := by decide +kernel
theorem test162_128 : pair 16384 846 162 154 490 156 356 599 450 634 396 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).1).1).1
theorem test161_128 : pair 16384 732 161 165 2 173 730 599 400 634 332 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).1).1).2
theorem test147_64 : pair 16384 802 147 154 102 156 700 1916 596 2439 206 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).1).2).1
theorem test146_64 : pair 16384 619 146 156 556 165 63 1916 357 2439 262 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).1).2).2
theorem test141_64 : pair 16384 784 141 156 123 165 661 2439 563 3415 221 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).2).1).1
theorem test142_64 : pair 16384 782 142 156 60 165 722 2439 637 3415 145 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).2).1).2
theorem test143_64 : pair 16384 817 143 156 84 165 733 2439 758 3415 59 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).2).2).1
theorem test139_80 : pair 16384 1005 139 165 711 173 294 2439 171 3415 834 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).2).2).2).1
theorem test140_80 : pair 16384 619 140 165 331 173 288 2439 179 3415 440 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_3).2).2).2).2
theorem run07_4 : BW.both (BW.both (pair 16384 1024 195 0 1024 0 0 66 539 72 485) (BW.both (pair 16384 923 193 0 923 0 0 72 128 81 795) (pair 16384 532 194 0 532 0 0 72 407 81 125))) (BW.both (pair 16384 672 171 66 106 72 566 428 639 432 33) (BW.both (pair 16384 838 188 0 838 0 0 428 73 432 765) (pair 16384 987 163 205 635 206 352 428 443 432 544))) = true := by decide +kernel
theorem test195_0 : pair 16384 1024 195 0 1024 0 0 66 539 72 485 = true := (BW.both_iff.mp (BW.both_iff.mp run07_4).1).1
theorem test193_0 : pair 16384 923 193 0 923 0 0 72 128 81 795 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_4).1).2).1
theorem test194_0 : pair 16384 532 194 0 532 0 0 72 407 81 125 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_4).1).2).2
theorem test171_96 : pair 16384 672 171 66 106 72 566 428 639 432 33 = true := (BW.both_iff.mp (BW.both_iff.mp run07_4).2).1
theorem test188_0 : pair 16384 838 188 0 838 0 0 428 73 432 765 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_4).2).2).1
theorem test163_180 : pair 16384 987 163 205 635 206 352 428 443 432 544 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_4).2).2).2
theorem run07_5 : BW.both (BW.both (pair 16384 575 153 277 307 294 268 808 388 977 187) (pair 16384 905 152 294 866 305 39 808 419 977 486)) (BW.both (pair 16384 945 163 277 18 294 927 294 90 305 855) (BW.both (pair 16384 1012 155 251 471 259 541 808 949 977 63) (pair 16384 952 154 238 210 251 742 808 342 977 610))) = true := by decide +kernel
theorem test153_128 : pair 16384 575 153 277 307 294 268 808 388 977 187 = true := (BW.both_iff.mp (BW.both_iff.mp run07_5).1).1
theorem test152_128 : pair 16384 905 152 294 866 305 39 808 419 977 486 = true := (BW.both_iff.mp (BW.both_iff.mp run07_5).1).2
theorem test163_248 : pair 16384 945 163 277 18 294 927 294 90 305 855 = true := (BW.both_iff.mp (BW.both_iff.mp run07_5).2).1
theorem test155_144 : pair 16384 1012 155 251 471 259 541 808 949 977 63 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_5).2).2).1
theorem test154_128 : pair 16384 952 154 238 210 251 742 808 342 977 610 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run07_5).2).2).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98SlabRun05 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run05_0 : BW.both (BW.both (BW.both (BW.both (pair 16384 738 196 0 738 0 0 47 81 66 657) (BW.both (pair 16384 700 197 0 700 0 0 47 246 66 454) (pair 16384 863 198 0 863 0 0 47 497 66 366))) (BW.both (pair 16384 648 199 0 648 0 0 47 509 66 139) (BW.both (pair 16384 816 173 47 191 66 625 363 180 370 636) (pair 16384 1017 171 0 1017 0 0 1916 50 2439 967)))) (BW.both (BW.both (pair 16384 695 172 0 695 0 0 1916 220 2439 475) (BW.both (pair 16384 667 173 0 667 0 0 1916 378 2439 289) (pair 16384 525 174 0 525 0 0 1916 425 2439 100))) (BW.both (pair 16384 827 165 0 827 0 0 2439 27 3415 800) (BW.both (pair 16384 815 166 0 815 0 0 2439 169 3415 646) (pair 16384 1024 167 0 1024 0 0 2439 390 3415 634))))) (BW.both (BW.both (BW.both (pair 16384 772 168 0 772 0 0 2439 426 3415 346) (BW.both (pair 16384 592 169 0 592 0 0 2439 426 3415 166) (pair 16384 817 170 0 817 0 0 2439 716 3415 101))) (BW.both (pair 16384 724 156 38 450 47 274 1916 35 2439 689) (BW.both (pair 16384 909 157 38 648 47 261 1916 276 2439 633) (pair 16384 944 158 38 775 47 169 1916 523 2439 421)))) (BW.both (BW.both (pair 16384 988 159 38 928 47 60 1916 781 2439 207) (BW.both (pair 16384 807 151 38 308 47 499 2439 210 3415 597) (pair 16384 846 152 38 339 47 507 2439 355 3415 491))) (BW.both (pair 16384 937 153 38 408 47 529 2439 541 3415 396) (BW.both (pair 16384 811 154 38 390 47 421 2439 591 3415 220) (pair 16384 769 155 38 417 47 352 2439 676 3415 93))))) = true := by decide +kernel
theorem test196_0 : pair 16384 738 196 0 738 0 0 47 81 66 657 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).1).1).1
theorem test197_0 : pair 16384 700 197 0 700 0 0 47 246 66 454 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).1).1).2).1
theorem test198_0 : pair 16384 863 198 0 863 0 0 47 497 66 366 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).1).1).2).2
theorem test199_0 : pair 16384 648 199 0 648 0 0 47 509 66 139 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).1).2).1
theorem test173_96 : pair 16384 816 173 47 191 66 625 363 180 370 636 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).1).2).2).1
theorem test171_0 : pair 16384 1017 171 0 1017 0 0 1916 50 2439 967 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).1).2).2).2
theorem test172_0 : pair 16384 695 172 0 695 0 0 1916 220 2439 475 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).2).1).1
theorem test173_0 : pair 16384 667 173 0 667 0 0 1916 378 2439 289 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).2).1).2).1
theorem test174_0 : pair 16384 525 174 0 525 0 0 1916 425 2439 100 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).2).1).2).2
theorem test165_0 : pair 16384 827 165 0 827 0 0 2439 27 3415 800 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).2).2).1
theorem test166_0 : pair 16384 815 166 0 815 0 0 2439 169 3415 646 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).2).2).2).1
theorem test167_0 : pair 16384 1024 167 0 1024 0 0 2439 390 3415 634 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).1).2).2).2).2
theorem test168_0 : pair 16384 772 168 0 772 0 0 2439 426 3415 346 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).1).1).1
theorem test169_0 : pair 16384 592 169 0 592 0 0 2439 426 3415 166 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).1).1).2).1
theorem test170_0 : pair 16384 817 170 0 817 0 0 2439 716 3415 101 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).1).1).2).2
theorem test156_32 : pair 16384 724 156 38 450 47 274 1916 35 2439 689 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).1).2).1
theorem test157_32 : pair 16384 909 157 38 648 47 261 1916 276 2439 633 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).1).2).2).1
theorem test158_32 : pair 16384 944 158 38 775 47 169 1916 523 2439 421 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).1).2).2).2
theorem test159_32 : pair 16384 988 159 38 928 47 60 1916 781 2439 207 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).2).1).1
theorem test151_32 : pair 16384 807 151 38 308 47 499 2439 210 3415 597 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).2).1).2).1
theorem test152_32 : pair 16384 846 152 38 339 47 507 2439 355 3415 491 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).2).1).2).2
theorem test153_32 : pair 16384 937 153 38 408 47 529 2439 541 3415 396 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).2).2).1
theorem test154_32 : pair 16384 811 154 38 390 47 421 2439 591 3415 220 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).2).2).2).1
theorem test155_32 : pair 16384 769 155 38 417 47 352 2439 676 3415 93 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_0).2).2).2).2).2
theorem run05_1 : BW.both (BW.both (BW.both (pair 16384 1004 154 206 859 231 145 977 447 1155 557) (BW.both (pair 16384 638 153 206 585 231 53 1155 592 1368 46) (pair 16384 550 155 206 167 231 383 808 179 977 371))) (BW.both (pair 16384 861 186 0 861 0 0 808 281 977 580) (BW.both (pair 16384 639 183 0 639 0 0 977 98 1155 541) (pair 16384 811 184 0 811 0 0 977 461 1155 350)))) (BW.both (BW.both (pair 16384 736 185 0 736 0 0 977 705 1155 31) (BW.both (pair 16384 967 161 206 458 231 509 475 188 506 779) (pair 16384 905 160 206 2 231 903 506 370 543 535))) (BW.both (BW.both (pair 16384 870 142 475 32 506 838 1155 548 1368 322) (pair 16384 1023 143 475 551 506 472 1155 913 1368 110)) (BW.both (pair 16384 962 140 506 170 543 792 1155 67 1368 895) (pair 16384 714 141 506 449 543 265 1155 263 1368 451)))) = true := by decide +kernel
theorem test154_120 : pair 16384 1004 154 206 859 231 145 977 447 1155 557 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).1).1).1
theorem test153_112 : pair 16384 638 153 206 585 231 53 1155 592 1368 46 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).1).1).2).1
theorem test155_128 : pair 16384 550 155 206 167 231 383 808 179 977 371 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).1).1).2).2
theorem test186_0 : pair 16384 861 186 0 861 0 0 808 281 977 580 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).1).2).1
theorem test183_0 : pair 16384 639 183 0 639 0 0 977 98 1155 541 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).1).2).2).1
theorem test184_0 : pair 16384 811 184 0 811 0 0 977 461 1155 350 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).1).2).2).2
theorem test185_0 : pair 16384 736 185 0 736 0 0 977 705 1155 31 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).2).1).1
theorem test161_160 : pair 16384 967 161 206 458 231 509 475 188 506 779 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).2).1).2).1
theorem test160_160 : pair 16384 905 160 206 2 231 903 506 370 543 535 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).2).1).2).2
theorem test142_128 : pair 16384 870 142 475 32 506 838 1155 548 1368 322 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).2).2).1).1
theorem test143_128 : pair 16384 1023 143 475 551 506 472 1155 913 1368 110 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).2).2).1).2
theorem test140_128 : pair 16384 962 140 506 170 543 792 1155 67 1368 895 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).2).2).2).1
theorem test141_128 : pair 16384 714 141 506 449 543 265 1155 263 1368 451 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_1).2).2).2).2
theorem run05_2 : BW.both (BW.both (BW.both (pair 16384 962 176 81 714 90 248 173 593 177 369) (pair 16384 985 160 81 619 90 366 1155 967 1368 18)) (BW.both (pair 16384 519 154 165 496 173 23 1155 151 1368 368) (BW.both (pair 16384 713 154 156 643 165 70 1155 25 1368 688) (pair 16384 882 154 156 381 165 501 1155 146 1368 736)))) (BW.both (BW.both (pair 16384 1005 155 156 650 165 355 1155 695 1368 310) (pair 16384 1000 153 165 384 173 616 1368 775 1493 225)) (BW.both (pair 16384 710 153 156 494 165 216 1368 130 1493 580) (BW.both (pair 16384 767 153 156 149 165 618 1368 326 1493 441) (pair 16384 844 154 173 298 177 546 1155 496 1368 348)))) = true := by decide +kernel
theorem test176_128 : pair 16384 962 176 81 714 90 248 173 593 177 369 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).1).1).1
theorem test160_64 : pair 16384 985 160 81 619 90 366 1155 967 1368 18 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).1).1).2
theorem test154_102 : pair 16384 519 154 165 496 173 23 1155 151 1368 368 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).1).2).1
theorem test154_98 : pair 16384 713 154 156 643 165 70 1155 25 1368 688 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).1).2).2).1
theorem test154_100 : pair 16384 882 154 156 381 165 501 1155 146 1368 736 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).1).2).2).2
theorem test155_96 : pair 16384 1005 155 156 650 165 355 1155 695 1368 310 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).2).1).1
theorem test153_100 : pair 16384 1000 153 165 384 173 616 1368 775 1493 225 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).2).1).2
theorem test153_96 : pair 16384 710 153 156 494 165 216 1368 130 1493 580 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).2).2).1
theorem test153_98 : pair 16384 767 153 156 149 165 618 1368 326 1493 441 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).2).2).2).1
theorem test154_104 : pair 16384 844 154 173 298 177 546 1155 496 1368 348 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_2).2).2).2).2
theorem run05_3 : BW.both (BW.both (pair 16384 630 176 38 552 47 78 355 19 363 611) (BW.both (pair 16384 1022 164 206 455 231 567 355 454 363 568) (pair 16384 976 180 38 241 47 735 206 184 231 792))) (BW.both (pair 16384 883 181 38 496 47 387 206 680 231 203) (BW.both (pair 16384 685 161 305 52 311 633 355 337 363 348) (pair 16384 562 151 355 418 363 144 753 164 808 398))) = true := by decide +kernel
theorem test176_64 : pair 16384 630 176 38 552 47 78 355 19 363 611 = true := (BW.both_iff.mp (BW.both_iff.mp run05_3).1).1
theorem test164_200 : pair 16384 1022 164 206 455 231 567 355 454 363 568 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_3).1).2).1
theorem test180_112 : pair 16384 976 180 38 241 47 735 206 184 231 792 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_3).1).2).2
theorem test181_112 : pair 16384 883 181 38 496 47 387 206 680 231 203 = true := (BW.both_iff.mp (BW.both_iff.mp run05_3).2).1
theorem test161_224 : pair 16384 685 161 305 52 311 633 355 337 363 348 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_3).2).2).1
theorem test151_128 : pair 16384 562 151 355 418 363 144 753 164 808 398 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run05_3).2).2).2
theorem run05_4 : BW.both (BW.both (pair 16384 907 159 314 830 331 77 432 906 453 1) (pair 16384 903 152 432 139 453 764 599 292 634 611)) (BW.both (pair 16384 1008 163 265 1 271 1007 314 104 331 904) (pair 16384 777 163 265 656 271 121 331 351 339 426)) = true := by decide +kernel
theorem test159_192 : pair 16384 907 159 314 830 331 77 432 906 453 1 = true := (BW.both_iff.mp (BW.both_iff.mp run05_4).1).1
theorem test152_192 : pair 16384 903 152 432 139 453 764 599 292 634 611 = true := (BW.both_iff.mp (BW.both_iff.mp run05_4).1).2
theorem test163_232 : pair 16384 1008 163 265 1 271 1007 314 104 331 904 = true := (BW.both_iff.mp (BW.both_iff.mp run05_4).2).1
theorem test163_228 : pair 16384 777 163 265 656 271 121 331 351 339 426 = true := (BW.both_iff.mp (BW.both_iff.mp run05_4).2).2
theorem run05_5 : BW.both (pair 16384 822 179 11 678 21 144 697 608 729 214) (BW.both (pair 16384 863 155 294 352 305 511 697 842 729 21) (pair 16384 978 187 11 506 21 472 236 247 238 731)) = true := by decide +kernel
theorem test179_32 : pair 16384 822 179 11 678 21 144 697 608 729 214 = true := (BW.both_iff.mp run05_5).1
theorem test155_160 : pair 16384 863 155 294 352 305 511 697 842 729 21 = true := (BW.both_iff.mp (BW.both_iff.mp run05_5).2).1
theorem test187_64 : pair 16384 978 187 11 506 21 472 236 247 238 731 = true := (BW.both_iff.mp (BW.both_iff.mp run05_5).2).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98SlabRun02 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run02_0 : BW.both (BW.both (BW.both (BW.both (BW.both (pair 16384 719 185 0 100 11 619 370 386 388 333) (pair 16384 997 184 0 79 11 918 404 931 428 66)) (BW.both (pair 16384 1023 189 0 1023 0 0 388 95 404 928) (BW.both (pair 16384 613 155 388 423 404 190 506 36 543 577) (pair 16384 1024 117 0 1024 0 0 4781 1 9820 1023)))) (BW.both (BW.both (pair 16384 966 118 0 966 0 0 4781 22 9820 944) (pair 16384 838 119 0 838 0 0 4781 39 9820 799)) (BW.both (pair 16384 863 120 0 863 0 0 4781 60 9820 803) (BW.both (pair 16384 1020 121 0 1020 0 0 4781 94 9820 926) (pair 16384 982 122 0 982 0 0 4781 112 9820 870))))) (BW.both (BW.both (BW.both (pair 16384 957 123 0 957 0 0 4781 130 9820 827) (pair 16384 929 124 0 929 0 0 4781 147 9820 782)) (BW.both (pair 16384 763 125 0 763 0 0 4781 445 9820 318) (BW.both (pair 16384 699 126 0 699 0 0 4781 417 9820 282) (pair 16384 535 127 0 535 0 0 4781 333 9820 202)))) (BW.both (BW.both (pair 16384 761 128 0 761 0 0 4781 484 9820 277) (pair 16384 534 129 0 534 0 0 4781 347 9820 187)) (BW.both (pair 16384 672 130 0 672 0 0 4781 448 9820 224) (BW.both (pair 16384 697 131 0 697 0 0 4781 478 9820 219) (pair 16384 911 132 0 911 0 0 4781 639 9820 272)))))) (BW.both (BW.both (BW.both (BW.both (pair 16384 722 133 0 722 0 0 4781 518 9820 204) (pair 16384 574 134 0 574 0 0 4781 422 9820 152)) (BW.both (pair 16384 782 135 0 782 0 0 4781 590 9820 192) (BW.both (pair 16384 587 136 0 587 0 0 4781 454 9820 133) (pair 16384 843 137 0 843 0 0 4781 669 9820 174)))) (BW.both (BW.both (pair 16384 696 138 0 696 0 0 4781 567 9820 129) (pair 16384 938 139 0 938 0 0 4781 786 9820 152)) (BW.both (pair 16384 814 140 0 814 0 0 4781 697 9820 117) (BW.both (pair 16384 961 141 0 961 0 0 4781 856 9820 105) (pair 16384 878 142 0 878 0 0 4781 803 9820 75))))) (BW.both (BW.both (BW.both (pair 16384 811 143 0 811 0 0 4781 762 9820 49) (pair 16384 873 144 0 873 0 0 4781 845 9820 28)) (BW.both (pair 16384 923 145 0 923 0 0 4781 920 9820 3) (BW.both (pair 16384 785 151 0 785 0 0 4781 603 9820 182) (pair 16384 850 152 0 850 0 0 4781 681 9820 169)))) (BW.both (BW.both (pair 16384 1004 153 0 1004 0 0 4781 839 9820 165) (pair 16384 894 154 0 894 0 0 4781 778 9820 116)) (BW.both (pair 16384 694 155 0 694 0 0 4781 629 9820 65) (BW.both (pair 16384 1015 156 0 1015 0 0 4781 958 9820 57) (pair 16384 882 157 0 882 0 0 4781 865 9820 17)))))) = true := by decide +kernel
theorem test185_32 : pair 16384 719 185 0 100 11 619 370 386 388 333 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).1).1).1
theorem test184_32 : pair 16384 997 184 0 79 11 918 404 931 428 66 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).1).1).2
theorem test189_0 : pair 16384 1023 189 0 1023 0 0 388 95 404 928 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).1).2).1
theorem test155_192 : pair 16384 613 155 388 423 404 190 506 36 543 577 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).1).2).2).1
theorem test117_0 : pair 16384 1024 117 0 1024 0 0 4781 1 9820 1023 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).1).2).2).2
theorem test118_0 : pair 16384 966 118 0 966 0 0 4781 22 9820 944 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).2).1).1
theorem test119_0 : pair 16384 838 119 0 838 0 0 4781 39 9820 799 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).2).1).2
theorem test120_0 : pair 16384 863 120 0 863 0 0 4781 60 9820 803 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).2).2).1
theorem test121_0 : pair 16384 1020 121 0 1020 0 0 4781 94 9820 926 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).2).2).2).1
theorem test122_0 : pair 16384 982 122 0 982 0 0 4781 112 9820 870 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).1).2).2).2).2
theorem test123_0 : pair 16384 957 123 0 957 0 0 4781 130 9820 827 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).1).1).1
theorem test124_0 : pair 16384 929 124 0 929 0 0 4781 147 9820 782 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).1).1).2
theorem test125_0 : pair 16384 763 125 0 763 0 0 4781 445 9820 318 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).1).2).1
theorem test126_0 : pair 16384 699 126 0 699 0 0 4781 417 9820 282 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).1).2).2).1
theorem test127_0 : pair 16384 535 127 0 535 0 0 4781 333 9820 202 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).1).2).2).2
theorem test128_0 : pair 16384 761 128 0 761 0 0 4781 484 9820 277 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).2).1).1
theorem test129_0 : pair 16384 534 129 0 534 0 0 4781 347 9820 187 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).2).1).2
theorem test130_0 : pair 16384 672 130 0 672 0 0 4781 448 9820 224 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).2).2).1
theorem test131_0 : pair 16384 697 131 0 697 0 0 4781 478 9820 219 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).2).2).2).1
theorem test132_0 : pair 16384 911 132 0 911 0 0 4781 639 9820 272 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).1).2).2).2).2).2
theorem test133_0 : pair 16384 722 133 0 722 0 0 4781 518 9820 204 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).1).1).1
theorem test134_0 : pair 16384 574 134 0 574 0 0 4781 422 9820 152 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).1).1).2
theorem test135_0 : pair 16384 782 135 0 782 0 0 4781 590 9820 192 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).1).2).1
theorem test136_0 : pair 16384 587 136 0 587 0 0 4781 454 9820 133 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).1).2).2).1
theorem test137_0 : pair 16384 843 137 0 843 0 0 4781 669 9820 174 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).1).2).2).2
theorem test138_0 : pair 16384 696 138 0 696 0 0 4781 567 9820 129 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).2).1).1
theorem test139_0 : pair 16384 938 139 0 938 0 0 4781 786 9820 152 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).2).1).2
theorem test140_0 : pair 16384 814 140 0 814 0 0 4781 697 9820 117 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).2).2).1
theorem test141_0 : pair 16384 961 141 0 961 0 0 4781 856 9820 105 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).2).2).2).1
theorem test142_0 : pair 16384 878 142 0 878 0 0 4781 803 9820 75 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).1).2).2).2).2
theorem test143_0 : pair 16384 811 143 0 811 0 0 4781 762 9820 49 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).1).1).1
theorem test144_0 : pair 16384 873 144 0 873 0 0 4781 845 9820 28 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).1).1).2
theorem test145_0 : pair 16384 923 145 0 923 0 0 4781 920 9820 3 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).1).2).1
theorem test151_0 : pair 16384 785 151 0 785 0 0 4781 603 9820 182 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).1).2).2).1
theorem test152_0 : pair 16384 850 152 0 850 0 0 4781 681 9820 169 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).1).2).2).2
theorem test153_0 : pair 16384 1004 153 0 1004 0 0 4781 839 9820 165 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).2).1).1
theorem test154_0 : pair 16384 894 154 0 894 0 0 4781 778 9820 116 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).2).1).2
theorem test155_0 : pair 16384 694 155 0 694 0 0 4781 629 9820 65 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).2).2).1
theorem test156_0 : pair 16384 1015 156 0 1015 0 0 4781 958 9820 57 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).2).2).2).1
theorem test157_0 : pair 16384 882 157 0 882 0 0 4781 865 9820 17 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_0).2).2).2).2).2).2
theorem run02_1 : BW.both (BW.both (BW.both (BW.both (pair 16384 795 164 147 703 154 92 506 456 543 339) (pair 16384 869 164 147 549 154 320 506 630 543 239)) (BW.both (pair 16384 628 164 147 290 154 338 506 518 543 110) (pair 16384 850 164 147 250 154 600 506 784 543 66))) (BW.both (BW.both (pair 16384 738 164 129 209 147 529 506 34 543 704) (pair 16384 558 164 129 48 147 510 506 205 543 353)) (BW.both (pair 16384 758 165 129 733 147 25 506 354 543 404) (pair 16384 710 164 129 387 147 323 543 229 565 481)))) (BW.both (BW.both (BW.both (pair 16384 824 163 129 4 147 820 565 407 599 417) (pair 16384 983 164 129 793 147 190 565 679 599 304)) (BW.both (pair 16384 561 165 101 54 129 507 506 74 543 487) (pair 16384 528 166 101 325 129 203 506 104 543 424))) (BW.both (BW.both (pair 16384 625 167 101 622 129 3 506 368 543 257) (pair 16384 985 165 101 290 129 695 543 225 565 760)) (BW.both (pair 16384 970 165 101 170 129 800 543 810 565 160) (pair 16384 923 166 101 768 129 155 543 53 565 870)))) = true := by decide +kernel
theorem test164_142 : pair 16384 795 164 147 703 154 92 506 456 543 339 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).1).1).1).1
theorem test164_144 : pair 16384 869 164 147 549 154 320 506 630 543 239 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).1).1).1).2
theorem test164_145 : pair 16384 628 164 147 290 154 338 506 518 543 110 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).1).1).2).1
theorem test164_146 : pair 16384 850 164 147 250 154 600 506 784 543 66 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).1).1).2).2
theorem test164_136 : pair 16384 738 164 129 209 147 529 506 34 543 704 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).1).2).1).1
theorem test164_140 : pair 16384 558 164 129 48 147 510 506 205 543 353 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).1).2).1).2
theorem test165_132 : pair 16384 758 165 129 733 147 25 506 354 543 404 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).1).2).2).1
theorem test164_132 : pair 16384 710 164 129 387 147 323 543 229 565 481 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).1).2).2).2
theorem test163_128 : pair 16384 824 163 129 4 147 820 565 407 599 417 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).2).1).1).1
theorem test164_128 : pair 16384 983 164 129 793 147 190 565 679 599 304 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).2).1).1).2
theorem test165_130 : pair 16384 561 165 101 54 129 507 506 74 543 487 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).2).1).2).1
theorem test166_120 : pair 16384 528 166 101 325 129 203 506 104 543 424 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).2).1).2).2
theorem test167_112 : pair 16384 625 167 101 622 129 3 506 368 543 257 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).2).2).1).1
theorem test165_124 : pair 16384 985 165 101 290 129 695 543 225 565 760 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).2).2).1).2
theorem test165_128 : pair 16384 970 165 101 170 129 800 543 810 565 160 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).2).2).2).1
theorem test166_116 : pair 16384 923 166 101 768 129 155 543 53 565 870 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_1).2).2).2).2
theorem run02_2 : BW.both (BW.both (BW.both (pair 16384 939 163 185 396 205 543 432 208 453 731) (BW.both (pair 16384 971 163 185 228 205 743 432 584 453 387) (pair 16384 789 163 185 583 205 206 453 462 475 327))) (BW.both (pair 16384 621 163 185 340 205 281 453 599 475 22) (BW.both (pair 16384 980 146 432 714 453 266 977 775 1155 205) (pair 16384 1006 144 453 120 475 886 977 189 1155 817)))) (BW.both (BW.both (pair 16384 824 145 453 744 475 80 977 411 1155 413) (BW.both (pair 16384 731 154 185 449 205 282 977 2 1155 729) (pair 16384 730 155 185 605 205 125 977 343 1155 387))) (BW.both (pair 16384 641 155 185 150 205 491 977 495 1155 146) (BW.both (pair 16384 681 163 181 416 185 265 475 577 506 104) (pair 16384 841 162 185 296 205 545 475 285 506 556)))) = true := by decide +kernel
theorem test163_174 : pair 16384 939 163 185 396 205 543 432 208 453 731 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).1).1).1
theorem test163_176 : pair 16384 971 163 185 228 205 743 432 584 453 387 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).1).1).2).1
theorem test163_168 : pair 16384 789 163 185 583 205 206 453 462 475 327 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).1).1).2).2
theorem test163_172 : pair 16384 621 163 185 340 205 281 453 599 475 22 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).1).2).1
theorem test146_128 : pair 16384 980 146 432 714 453 266 977 775 1155 205 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).1).2).2).1
theorem test144_128 : pair 16384 1006 144 453 120 475 886 977 189 1155 817 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).1).2).2).2
theorem test145_128 : pair 16384 824 145 453 744 475 80 977 411 1155 413 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).2).1).1
theorem test154_112 : pair 16384 731 154 185 449 205 282 977 2 1155 729 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).2).1).2).1
theorem test155_116 : pair 16384 730 155 185 605 205 125 977 343 1155 387 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).2).1).2).2
theorem test155_120 : pair 16384 641 155 185 150 205 491 977 495 1155 146 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).2).2).1
theorem test163_160 : pair 16384 681 163 181 416 185 265 475 577 506 104 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).2).2).2).1
theorem test162_160 : pair 16384 841 162 185 296 205 545 475 285 506 556 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_2).2).2).2).2
theorem run02_3 : BW.both (BW.both (pair 16384 665 180 36 18 38 647 265 83 271 582) (pair 16384 997 167 185 357 205 640 265 218 271 779)) (BW.both (pair 16384 795 177 36 736 38 59 331 744 339 51) (BW.both (pair 16384 772 160 36 218 38 554 1742 29 1916 743) (pair 16384 841 161 36 758 38 83 1742 575 1916 266))) = true := by decide +kernel
theorem test180_100 : pair 16384 665 180 36 18 38 647 265 83 271 582 = true := (BW.both_iff.mp (BW.both_iff.mp run02_3).1).1
theorem test167_192 : pair 16384 997 167 185 357 205 640 265 218 271 779 = true := (BW.both_iff.mp (BW.both_iff.mp run02_3).1).2
theorem test177_64 : pair 16384 795 177 36 736 38 59 331 744 339 51 = true := (BW.both_iff.mp (BW.both_iff.mp run02_3).2).1
theorem test160_32 : pair 16384 772 160 36 218 38 554 1742 29 1916 743 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_3).2).2).1
theorem test161_32 : pair 16384 841 161 36 758 38 83 1742 575 1916 266 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_3).2).2).2
theorem run02_4 : BW.both (BW.both (BW.both (pair 16384 905 167 72 582 81 323 661 461 697 444) (pair 16384 1022 167 72 549 81 473 661 725 697 297)) (BW.both (pair 16384 783 167 72 337 81 446 661 710 697 73) (pair 16384 891 166 81 485 90 406 661 422 697 469))) (BW.both (BW.both (pair 16384 648 167 72 593 81 55 697 640 729 8) (pair 16384 682 164 101 681 129 1 697 209 729 473)) (BW.both (pair 16384 831 163 101 65 129 766 661 823 697 8) (pair 16384 1016 165 90 839 101 177 697 718 729 298))) = true := by decide +kernel
theorem test167_92 : pair 16384 905 167 72 582 81 323 661 461 697 444 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_4).1).1).1
theorem test167_93 : pair 16384 1022 167 72 549 81 473 661 725 697 297 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_4).1).1).2
theorem test167_94 : pair 16384 783 167 72 337 81 446 661 710 697 73 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_4).1).2).1
theorem test166_96 : pair 16384 891 166 81 485 90 406 661 422 697 469 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_4).1).2).2
theorem test167_88 : pair 16384 648 167 72 593 81 55 697 640 729 8 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_4).2).1).1
theorem test164_96 : pair 16384 682 164 101 681 129 1 697 209 729 473 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_4).2).1).2
theorem test163_112 : pair 16384 831 163 101 65 129 766 661 823 697 8 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_4).2).2).1
theorem test165_96 : pair 16384 1016 165 90 839 101 177 697 718 729 298 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run02_4).2).2).2
theorem run02_5 : BW.both (pair 16384 837 162 206 390 231 447 432 110 453 727) (BW.both (pair 16384 819 160 277 710 294 109 432 430 453 389) (pair 16384 867 166 206 668 231 199 277 265 294 602)) = true := by decide +kernel
theorem test162_176 : pair 16384 837 162 206 390 231 447 432 110 453 727 = true := (BW.both_iff.mp run02_5).1
theorem test160_192 : pair 16384 819 160 277 710 294 109 432 430 453 389 = true := (BW.both_iff.mp (BW.both_iff.mp run02_5).2).1
theorem test166_192 : pair 16384 867 166 206 668 231 199 277 265 294 602 = true := (BW.both_iff.mp (BW.both_iff.mp run02_5).2).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98SlabRun01 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run01_0 : BW.both (pair 16436785 1 164 157165 1 157165 0 496443 1 496443 0) (pair 14262431 1 171 33241 1 33241 0 668938 1 668938 0) = true := by decide +kernel
theorem test164_150 : pair 16436785 1 164 157165 1 157165 0 496443 1 496443 0 = true := (BW.both_iff.mp run01_0).1
theorem test171_63 : pair 14262431 1 171 33241 1 33241 0 668938 1 668938 0 = true := (BW.both_iff.mp run01_0).2
theorem run01_1 : BW.both (BW.both (BW.both (pair 16384 1010 157 339 447 355 563 475 933 506 77) (pair 16384 949 156 363 873 370 76 475 215 506 734)) (BW.both (pair 16384 866 163 238 266 251 600 355 269 363 597) (BW.both (pair 16384 650 163 238 73 251 577 355 491 363 159) (pair 16384 914 163 238 680 251 234 363 164 370 750)))) (BW.both (BW.both (pair 16384 928 163 238 601 251 327 363 411 370 517) (pair 16384 602 163 238 331 251 271 363 426 370 176)) (BW.both (pair 16384 929 163 238 420 251 509 363 901 370 28) (BW.both (pair 16384 585 165 238 206 251 379 277 322 294 263) (pair 16384 894 162 277 526 294 368 339 163 355 731)))) = true := by decide +kernel
theorem test157_192 : pair 16384 1010 157 339 447 355 563 475 933 506 77 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).1).1).1
theorem test156_192 : pair 16384 949 156 363 873 370 76 475 215 506 734 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).1).1).2
theorem test163_214 : pair 16384 866 163 238 266 251 600 355 269 363 597 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).1).2).1
theorem test163_216 : pair 16384 650 163 238 73 251 577 355 491 363 159 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).1).2).2).1
theorem test163_210 : pair 16384 914 163 238 680 251 234 363 164 370 750 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).1).2).2).2
theorem test163_211 : pair 16384 928 163 238 601 251 327 363 411 370 517 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).2).1).1
theorem test163_212 : pair 16384 602 163 238 331 251 271 363 426 370 176 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).2).1).2
theorem test163_213 : pair 16384 929 163 238 420 251 509 363 901 370 28 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).2).2).1
theorem test165_224 : pair 16384 585 165 238 206 251 379 277 322 294 263 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).2).2).2).1
theorem test162_224 : pair 16384 894 162 277 526 294 368 339 163 355 731 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_1).2).2).2).2
theorem run01_2 : BW.both (BW.both (BW.both (pair 16384 783 181 21 543 36 240 314 522 331 261) (pair 16384 781 178 21 109 36 672 305 84 311 697)) (BW.both (pair 16384 655 163 277 497 294 158 314 519 331 136) (pair 16384 962 163 271 153 277 809 314 436 331 526))) (BW.both (BW.both (pair 16384 905 164 271 771 277 134 277 131 294 774) (pair 16384 735 163 277 340 294 395 311 503 314 232)) (BW.both (pair 16384 940 162 305 899 311 41 314 199 331 741) (BW.both (pair 16384 937 180 36 814 38 123 277 701 294 236) (pair 16384 916 179 21 259 36 657 277 196 294 720)))) = true := by decide +kernel
theorem test181_64 : pair 16384 783 181 21 543 36 240 314 522 331 261 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).1).1).1
theorem test178_64 : pair 16384 781 178 21 109 36 672 305 84 311 697 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).1).1).2
theorem test163_240 : pair 16384 655 163 277 497 294 158 314 519 331 136 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).1).2).1
theorem test163_236 : pair 16384 962 163 271 153 277 809 314 436 331 526 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).1).2).2
theorem test164_240 : pair 16384 905 164 271 771 277 134 277 131 294 774 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).2).1).1
theorem test163_244 : pair 16384 735 163 277 340 294 395 311 503 314 232 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).2).1).2
theorem test162_240 : pair 16384 940 162 305 899 311 41 314 199 331 741 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).2).2).1
theorem test180_96 : pair 16384 937 180 36 814 38 123 277 701 294 236 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).2).2).2).1
theorem test179_64 : pair 16384 916 179 21 259 36 657 277 196 294 720 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_2).2).2).2).2
theorem run01_3 : BW.both (BW.both (pair 16384 972 169 165 287 173 685 231 749 236 223) (pair 16384 888 157 231 777 236 111 661 318 697 570)) (BW.both (pair 16384 964 163 165 704 173 260 506 613 543 351) (pair 16384 719 162 173 105 177 614 543 507 565 212)) = true := by decide +kernel
theorem test169_192 : pair 16384 972 169 165 287 173 685 231 749 236 223 = true := (BW.both_iff.mp (BW.both_iff.mp run01_3).1).1
theorem test157_128 : pair 16384 888 157 231 777 236 111 661 318 697 570 = true := (BW.both_iff.mp (BW.both_iff.mp run01_3).1).2
theorem test163_144 : pair 16384 964 163 165 704 173 260 506 613 543 351 = true := (BW.both_iff.mp (BW.both_iff.mp run01_3).2).1
theorem test162_144 : pair 16384 719 162 173 105 177 614 543 507 565 212 = true := (BW.both_iff.mp (BW.both_iff.mp run01_3).2).2
theorem run01_4 : BW.both (BW.both (pair 16384 1021 183 0 16 11 1005 432 889 453 132) (BW.both (pair 16384 962 180 11 303 21 659 453 604 475 358) (pair 16384 856 182 11 804 21 52 453 356 475 500))) (BW.both (pair 16384 538 187 0 538 0 0 453 304 475 234) (BW.both (pair 16384 684 158 331 590 339 94 453 613 475 71) (pair 16384 999 186 0 192 11 807 339 121 355 878))) = true := by decide +kernel
theorem test183_32 : pair 16384 1021 183 0 16 11 1005 432 889 453 132 = true := (BW.both_iff.mp (BW.both_iff.mp run01_4).1).1
theorem test180_48 : pair 16384 962 180 11 303 21 659 453 604 475 358 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_4).1).2).1
theorem test182_32 : pair 16384 856 182 11 804 21 52 453 356 475 500 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_4).1).2).2
theorem test187_0 : pair 16384 538 187 0 538 0 0 453 304 475 234 = true := (BW.both_iff.mp (BW.both_iff.mp run01_4).2).1
theorem test158_192 : pair 16384 684 158 331 590 339 94 453 613 475 71 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_4).2).2).1
theorem test186_32 : pair 16384 999 186 0 192 11 807 339 121 355 878 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run01_4).2).2).2
theorem run01_5 : BW.both (pair 16384 700 160 314 141 331 559 370 355 388 345) (pair 16384 959 154 314 926 331 33 729 351 737 608) = true := by decide +kernel
theorem test160_224 : pair 16384 700 160 314 141 331 559 370 355 388 345 = true := (BW.both_iff.mp run01_5).1
theorem test154_160 : pair 16384 959 154 314 926 331 33 729 351 737 608 = true := (BW.both_iff.mp run01_5).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98SlabRun00 -/
@[expose] public section

/-! Tests of the bands of mass ratios; the tests of one theorem share their rows. -/
namespace Wits.Gaussian.V14.FitPath.Affine.Slab
set_option maxRecDepth 8800
set_option exponentiation.threshold 270000
set_option Elab.async false

theorem run00_0 : BW.both (pair 13836817 1 163 202751 1 202751 0 312990 1 312990 0) (BW.both (pair 13974752 1 164 130600 1 130600 0 431008 1 431008 0) (pair 16655507 1 164 158051 1 158051 0 506560 1 506560 0)) = true := by decide +kernel
theorem test163_209 : pair 13836817 1 163 202751 1 202751 0 312990 1 312990 0 = true := (BW.both_iff.mp run00_0).1
theorem test164_147 : pair 13974752 1 164 130600 1 130600 0 431008 1 431008 0 = true := (BW.both_iff.mp (BW.both_iff.mp run00_0).2).1
theorem test164_149 : pair 16655507 1 164 158051 1 158051 0 506560 1 506560 0 = true := (BW.both_iff.mp (BW.both_iff.mp run00_0).2).2
theorem run00_1 : BW.both (BW.both (BW.both (pair 16384 1022 188 11 387 21 635 156 995 165 27) (pair 16384 687 186 21 416 36 271 156 438 165 249)) (BW.both (pair 16384 974 187 11 183 21 791 185 26 205 948) (BW.both (pair 16384 798 185 21 794 36 4 185 492 205 306) (pair 16384 982 186 21 877 36 105 185 276 205 706)))) (BW.both (BW.both (pair 16384 955 187 21 947 36 8 185 902 205 53) (pair 16384 904 181 21 26 36 878 251 675 259 229)) (BW.both (pair 16384 688 182 21 401 36 287 251 682 259 6) (BW.both (pair 16384 546 181 21 73 36 473 259 151 265 395) (pair 16384 918 186 11 374 21 544 251 527 259 391)))) = true := by decide +kernel
theorem test188_64 : pair 16384 1022 188 11 387 21 635 156 995 165 27 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).1).1).1
theorem test186_96 : pair 16384 687 186 21 416 36 271 156 438 165 249 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).1).1).2
theorem test187_80 : pair 16384 974 187 11 183 21 791 185 26 205 948 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).1).2).1
theorem test185_64 : pair 16384 798 185 21 794 36 4 185 492 205 306 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).1).2).2).1
theorem test186_88 : pair 16384 982 186 21 877 36 105 185 276 205 706 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).1).2).2).2
theorem test187_88 : pair 16384 955 187 21 947 36 8 185 902 205 53 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).2).1).1
theorem test181_100 : pair 16384 904 181 21 26 36 878 251 675 259 229 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).2).1).2
theorem test182_64 : pair 16384 688 182 21 401 36 287 251 682 259 6 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).2).2).1
theorem test181_96 : pair 16384 546 181 21 73 36 473 259 151 265 395 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).2).2).2).1
theorem test186_64 : pair 16384 918 186 11 374 21 544 251 527 259 391 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_1).2).2).2).2
theorem run00_2 : BW.both (BW.both (BW.both (pair 16384 783 180 21 454 36 329 339 657 355 126) (pair 16384 814 174 47 355 66 459 339 502 355 312)) (BW.both (pair 16384 962 189 21 98 36 864 66 17 72 945) (BW.both (pair 16384 710 190 21 184 36 526 66 598 72 112) (pair 16384 783 180 47 79 66 704 129 566 147 217)))) (BW.both (BW.both (pair 16384 646 179 66 374 72 272 129 133 147 513) (pair 16384 856 181 47 276 66 580 101 116 129 740)) (BW.both (pair 16384 639 182 47 339 66 300 101 275 129 364) (BW.both (pair 16384 956 183 47 695 66 261 101 677 129 279) (pair 16384 619 184 47 563 66 56 101 599 129 20)))) = true := by decide +kernel
theorem test180_64 : pair 16384 783 180 21 454 36 329 339 657 355 126 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).1).1).1
theorem test174_96 : pair 16384 814 174 47 355 66 459 339 502 355 312 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).1).1).2
theorem test189_128 : pair 16384 962 189 21 98 36 864 66 17 72 945 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).1).2).1
theorem test190_128 : pair 16384 710 190 21 184 36 526 66 598 72 112 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).1).2).2).1
theorem test180_128 : pair 16384 783 180 47 79 66 704 129 566 147 217 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).1).2).2).2
theorem test179_128 : pair 16384 646 179 66 374 72 272 129 133 147 513 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).2).1).1
theorem test181_128 : pair 16384 856 181 47 276 66 580 101 116 129 740 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).2).1).2
theorem test182_128 : pair 16384 639 182 47 339 66 300 101 275 129 364 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).2).2).1
theorem test183_128 : pair 16384 956 183 47 695 66 261 101 677 129 279 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).2).2).2).1
theorem test184_128 : pair 16384 619 184 47 563 66 56 101 599 129 20 = true := (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp (BW.both_iff.mp run00_2).2).2).2).2
theorem run00_3 : BW.both (BW.both (pair 16384 952 178 72 824 81 128 147 117 154 835) (pair 16384 966 177 72 307 81 659 156 156 165 810)) (BW.both (pair 16384 940 167 147 21 154 919 339 417 355 523) (pair 16384 713 154 147 138 154 575 1368 591 1493 122)) = true := by decide +kernel
theorem test178_128 : pair 16384 952 178 72 824 81 128 147 117 154 835 = true := (BW.both_iff.mp (BW.both_iff.mp run00_3).1).1
theorem test177_128 : pair 16384 966 177 72 307 81 659 156 156 165 810 = true := (BW.both_iff.mp (BW.both_iff.mp run00_3).1).2
theorem test167_160 : pair 16384 940 167 147 21 154 919 339 417 355 523 = true := (BW.both_iff.mp (BW.both_iff.mp run00_3).2).1
theorem test154_96 : pair 16384 713 154 147 138 154 575 1368 591 1493 122 = true := (BW.both_iff.mp (BW.both_iff.mp run00_3).2).2
theorem run00_4 : BW.both (BW.both (pair 16384 861 181 36 69 38 792 238 826 251 35) (pair 16384 874 171 101 454 129 420 238 699 251 175)) (BW.both (pair 16384 546 168 101 46 129 500 363 439 370 107) (pair 16384 987 167 101 215 129 772 428 319 432 668)) = true := by decide +kernel
theorem test181_104 : pair 16384 861 181 36 69 38 792 238 826 251 35 = true := (BW.both_iff.mp (BW.both_iff.mp run00_4).1).1
theorem test171_128 : pair 16384 874 171 101 454 129 420 238 699 251 175 = true := (BW.both_iff.mp (BW.both_iff.mp run00_4).1).2
theorem test168_128 : pair 16384 546 168 101 46 129 500 363 439 370 107 = true := (BW.both_iff.mp (BW.both_iff.mp run00_4).2).1
theorem test167_128 : pair 16384 987 167 101 215 129 772 428 319 432 668 = true := (BW.both_iff.mp (BW.both_iff.mp run00_4).2).2
theorem run00_5 : BW.both (pair 16384 1016 180 38 747 47 269 251 526 259 490) (pair 16384 1023 164 251 763 259 260 311 181 314 842) = true := by decide +kernel
theorem test180_104 : pair 16384 1016 180 38 747 47 269 251 526 259 490 = true := (BW.both_iff.mp run00_5).1
theorem test164_224 : pair 16384 1023 164 251 763 259 260 311 181 314 842 = true := (BW.both_iff.mp run00_5).2
end Wits.Gaussian.V14.FitPath.Affine.Slab
end

/- Source module: V14CP98Pure021_F -/
@[expose] public section

/- V14FitBarePolarN0124 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment124 : post 157 0xffbf7f3f1f 5 0 2100 0x46464605414646400646192d46351146464646464646464646464646464646464646 34 0x1c566f2b51f18ddb0fbec00000000000000000000000000000152a9f3afb6aa0b00860c000000000000000000000000000000dd36960df0324a74755e000000000000000000000000000000658d4d6f078bda1656e80000000000000000000000000000002a3e5a88fa26c827c644 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0125 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment125 : post 158 0xffbf7f3f1f 5 0 2100 0x323232321b1732320b27322c06322d053232320c263232323232323232323232323232323232323232323232323232 47 0x1a86b3567bd5ca660f9e60000000000000000000000000000013d0d649ad25f4e3596dd000000000000000000000000000000cf3be49d234d435129480000000000000000000000000000005f7d83cba1c91ab17ffd000000000000000000000000000000281d923091a99a778ac3 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0126 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment126 : post 159 0xffbf7f3f1f 5 0 2100 0x1919191919191919190e0b191919191603191919191905141919190415191919191914051919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919 89 0x18c1f35bfc482c5dcad7a00000000000000000000000000000127f41ae61b02ae2a2b1f000000000000000000000000000000c19618d9da4c5c094abc000000000000000000000000000000598afb62f93075a4735300000000000000000000000000000025f97ebf8b62b69d51eb = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end
end

/- Source module: V14CP98Pure022_F -/
@[expose] public section

/- V14FitBarePolarN0127 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment127 : post 160 0xffdfbf9f7f5f3f1f 8 0 2100 0x23232323232323051e23232102232323190a2323131023232323091a23232323232323232323232323232323232323232323232323232323232323232323232323 65 0x16eb0d2c085164455f2200000000000000000000000000000014099500e0408c1320f7300000000000000000000000000000111ffdbe506708df3d707000000000000000000000000000000e2e7e550e721f7173bac000000000000000000000000000000b359cd4e43df3d77cc1a00000000000000000000000000000083688b88d5cf19dd12390000000000000000000000000000005343d65d7ce7584cfa2600000000000000000000000000000023a5bd24a4c28321468a = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0128 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment128 : post 161 0xffdfbf9f7f5f3f1f 8 0 1476 0x1212121212121212120111121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212 83 0xa28a4c67ec8170424d200000000000000000000000000000008f74d42faf34726946100000000000000000000000000000007ed537b74f6a6f5678a000000000000000000000000000000070a3e4b2c0f4e0691d0000000000000000000000000000000064cada3d755704b047a00000000000000000000000000000005b072a2d03459ddee03000000000000000000000000000000052574f3783fe4fa525d0000000000000000000000000000000447953b304ca5e5ad12 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0129 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment129 : post 161 0xffdfbf9f7f5f3f1f 8 1476 2100 0xc12121212121212121212121212100212121212121212030f1212121212120909121212121101 39 0x14af95d780dfa6ec5cf0a000000000000000000000000000001214b2e0b9ee3e44e1cd5000000000000000000000000000000f6fff8944816345297f5000000000000000000000000000000cc1bbb12d6033f54e666000000000000000000000000000000a0a862057d059a79b98200000000000000000000000000000074bd2d96399fb85fe4ab0000000000000000000000000000004898712a2d2a8bc054ea0000000000000000000000000000001d455ecc2ad1e81cc291 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0130 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment130 : post 162 0xefdf 2 0 360 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303 120 0x400370694dda779d00000000000000000000000000000000003c276c43c4e6725f = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0131 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment131 : post 162 0xefdf 2 360 720 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303 120 0x6434af032cbe295170000000000000000000000000000000005e2a0cb34a863e8e8 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0132 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment132 : post 162 0xefdf 2 720 1080 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303 120 0x73bc8aa76f49119649000000000000000000000000000000006cc1f0c7640ac1749e = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0133 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment133 : post 162 0xefdf 2 1080 1440 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303 120 0x6276d8b7255f3f960ed00000000000000000000000000000005c83b360342aafbc920 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0134 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment134 : post 162 0xefdf 2 1440 1794 0x30303030303030303030303030303030303030303030303030303030303030302010303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030201030303030303030303 120 0x3a6752edd5c3afcf8d1700000000000000000000000000000036d1ac008baa3aaacdc0 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end
end

/- Source module: V14CP98Pure023_F -/
@[expose] public section

/- V14FitBarePolarN0135 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment135 : post 162 0xefdf 2 1794 2100 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303 102 0xe7bb5d8d59889699628d000000000000000000000000000000d7c59f66bbf5855a5b69 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0136 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment136 : post 162 0xffcfbfaf9f8f7f5f3f1f 10 0 1050 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e 75 0x66e5d4c55f994ae74000000000000000000000000000000000556950078d0a1ab916000000000000000000000000000000005062b43bb52fdbd2d8000000000000000000000000000000004bc2d7ef28b164a456000000000000000000000000000000004789affc8c5bd48d3a0000000000000000000000000000000043b72991e84d27334000000000000000000000000000000000404b243950b7dc5e1c000000000000000000000000000000003aa57d699acf6f8b6600000000000000000000000000000000369239aaf73f8526d60000000000000000000000000000000033dcea042b58a8c64c = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0137 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment137 : post 162 0xffcfbfaf9f8f7f5f3f1f 10 1050 2030 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e07070e0e0e0e0e0e0e0e0c020e0e0e0e0e0e0e0e0e020c0e0e0e0e0e0e020c0e0e0e0e0e0e0e0e0e0e0b030e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e 75 0xefd8b3f97cfc4bee824a000000000000000000000000000000c39c718b1c31d26f1a43000000000000000000000000000000b5287800526e92743c7f000000000000000000000000000000a6cea1bc8740f182be710000000000000000000000000000009882dee08cd48b58a5590000000000000000000000000000008a349762b6b2b383f6220000000000000000000000000000007bce1623230ac2e679530000000000000000000000000000005e4723e0d4fd47a1a8ed0000000000000000000000000000003ee574688710d4583bbc0000000000000000000000000000001cd37ca2388bdc7b75c5 = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitBarePolarN0138 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem payment138 : post 162 0xffcfbfaf9f8f7f5f3f1f 10 2030 2100 0xe0e0e0e0e 5 0x4c2177c59676cffe8bb40000000000000000000000000000003ca491041d5be921ed6e00000000000000000000000000000036fa5e6da016e6ecc470000000000000000000000000000000311bdc4798c96a6425c60000000000000000000000000000002b15eed520fabce83e5a00000000000000000000000000000024fa6cea9a58ae142e080000000000000000000000000000001ee0e2c273e319b65d90000000000000000000000000000000133137503d40b0bbd2ae000000000000000000000000000000093c5a7a034658b5131a000000000000000000000000000000026e7f26e779d25e240c = true := Wits.Gaussian.V14.FitPath.Fast98.post_of (by decide +kernel)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end
end

/- Source module: V14CP98Pure024 -/
@[expose] public section
end

/- Source module: V14CP98Pure025 -/
@[expose] public section
end

/- Source module: V14CP98Proof007 -/
@[expose] public section

/- V14ChainPolarBundle117 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed117_0 : manifest 117 0xff7f3f1f 4 0 2100 0xfb205096be8cf87bd9b2e000000000000000000000000000006c71678c3e6c77a22f7be00000000000000000000000000000268c545cc452a0ba59c4d000000000000000000000000000000cd22d8236d5eb69c529a :=
  (certify payment0)

theorem point117_32 : priced 117 32 936459 :=
  sampled (by decide) (by decide) sealed117_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point117_64 : priced 117 64 2835839 :=
  sampled (by decide) (by decide) sealed117_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point117_128 : priced 117 128 7977732 :=
  sampled (by decide) (by decide) sealed117_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point117_256 : priced 117 256 18365672 :=
  sampled (by decide) (by decide) sealed117_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath117 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee117x0 : Segment 117 0 32 :=
  Slab.segment_of (u:=0) (v₁:=936459) (by decide) (by decide) (start_price 117) point117_32 (by decide) (by decide +kernel) Slab.test117_0

theorem guarantee117x32 : Segment 117 32 64 :=
  Slab.segment_of (u:=936459) (v₁:=2815958) (by decide) (by decide) point117_32 (point117_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test117_32

theorem guarantee117x64 : Segment 117 64 128 :=
  Slab.segment_of (u:=2835839) (v₁:=7977732) (by decide) (by decide) point117_64 point117_128 (by decide) (by decide +kernel) Slab.test117_64

theorem guarantee117x128 : Segment 117 128 256 :=
  Slab.segment_of (u:=7926732) (v₁:=18365672) (by decide) (by decide) (point117_128.smaller (by decide)) point117_256 (by decide) (by decide +kernel) Slab.test117_128

theorem sweep117 : Segment 117 0 256 :=
  (Segment.join (Segment.join guarantee117x0 guarantee117x32) (Segment.join guarantee117x64 guarantee117x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle118 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed118_0 : manifest 118 0xff7f3f1f 4 0 2100 0xf31619ac5c1b5ea78ff38000000000000000000000000000006895bc8e6623f167462390000000000000000000000000000024f99ab7b0260c4666de6000000000000000000000000000000c43a420b293dbd37e734 :=
  (certify payment69)

theorem point118_32 : priced 118 32 925564 :=
  sampled (by decide) (by decide) sealed118_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point118_64 : priced 118 64 2790453 :=
  sampled (by decide) (by decide) sealed118_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point118_128 : priced 118 128 7892879 :=
  sampled (by decide) (by decide) sealed118_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point118_256 : priced 118 256 18345391 :=
  sampled (by decide) (by decide) sealed118_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath118 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee118x0 : Segment 118 0 32 :=
  Slab.segment_of (u:=0) (v₁:=925564) (by decide) (by decide) (start_price 118) point118_32 (by decide) (by decide +kernel) Slab.test118_0

theorem guarantee118x32 : Segment 118 32 64 :=
  Slab.segment_of (u:=925564) (v₁:=2790453) (by decide) (by decide) point118_32 point118_64 (by decide) (by decide +kernel) Slab.test118_32

theorem guarantee118x64 : Segment 118 64 128 :=
  Slab.segment_of (u:=2790453) (v₁:=7892879) (by decide) (by decide) point118_64 point118_128 (by decide) (by decide +kernel) Slab.test118_64

theorem guarantee118x128 : Segment 118 128 256 :=
  Slab.segment_of (u:=7892879) (v₁:=18345391) (by decide) (by decide) point118_128 point118_256 (by decide) (by decide +kernel) Slab.test118_128

theorem sweep118 : Segment 118 0 256 :=
  (Segment.join (Segment.join guarantee118x0 guarantee118x32) (Segment.join guarantee118x64 guarantee118x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle119 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed119_0 : manifest 119 0xff7f3f1f 4 0 2100 0xec58b11765008a45669f400000000000000000000000000000656839397a6f3b0af59480000000000000000000000000000023b23dae4aa7dec868916000000000000000000000000000000bcf62f6e87617e9445a1 :=
  (certify payment70)

theorem point119_32 : priced 119 32 914144 :=
  sampled (by decide) (by decide) sealed119_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point119_64 : priced 119 64 2763019 :=
  sampled (by decide) (by decide) sealed119_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point119_128 : priced 119 128 7849279 :=
  sampled (by decide) (by decide) sealed119_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point119_256 : priced 119 256 18294072 :=
  sampled (by decide) (by decide) sealed119_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath119 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee119x0 : Segment 119 0 32 :=
  Slab.segment_of (u:=0) (v₁:=914144) (by decide) (by decide) (start_price 119) point119_32 (by decide) (by decide +kernel) Slab.test119_0

theorem guarantee119x32 : Segment 119 32 64 :=
  Slab.segment_of (u:=914144) (v₁:=2763019) (by decide) (by decide) point119_32 point119_64 (by decide) (by decide +kernel) Slab.test119_32

theorem guarantee119x64 : Segment 119 64 128 :=
  Slab.segment_of (u:=2763019) (v₁:=7849279) (by decide) (by decide) point119_64 point119_128 (by decide) (by decide +kernel) Slab.test119_64

theorem guarantee119x128 : Segment 119 128 256 :=
  Slab.segment_of (u:=7849279) (v₁:=18294072) (by decide) (by decide) point119_128 point119_256 (by decide) (by decide +kernel) Slab.test119_128

theorem sweep119 : Segment 119 0 256 :=
  (Segment.join (Segment.join guarantee119x0 guarantee119x32) (Segment.join guarantee119x64 guarantee119x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle120 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed120_0 : manifest 120 0xff7f3f1f 4 0 2100 0xe6d929d51d388c48af2740000000000000000000000000000062f7cd7dc07ca1201cc5e0000000000000000000000000000022c14464ed796b20fd9e9000000000000000000000000000000b78fad3143b2605043e1 :=
  (certify payment71)

theorem point120_32 : priced 120 32 903100 :=
  sampled (by decide) (by decide) sealed120_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point120_64 : priced 120 64 2758549 :=
  sampled (by decide) (by decide) sealed120_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point120_128 : priced 120 128 7855229 :=
  sampled (by decide) (by decide) sealed120_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point120_256 : priced 120 256 18200675 :=
  sampled (by decide) (by decide) sealed120_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath120 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee120x0 : Segment 120 0 32 :=
  Slab.segment_of (u:=0) (v₁:=903100) (by decide) (by decide) (start_price 120) point120_32 (by decide) (by decide +kernel) Slab.test120_0

theorem guarantee120x32 : Segment 120 32 64 :=
  Slab.segment_of (u:=903100) (v₁:=2736211) (by decide) (by decide) point120_32 (point120_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test120_32

theorem guarantee120x64 : Segment 120 64 128 :=
  Slab.segment_of (u:=2758549) (v₁:=7855229) (by decide) (by decide) point120_64 point120_128 (by decide) (by decide +kernel) Slab.test120_64

theorem guarantee120x128 : Segment 120 128 256 :=
  Slab.segment_of (u:=7797468) (v₁:=18200675) (by decide) (by decide) (point120_128.smaller (by decide)) point120_256 (by decide) (by decide +kernel) Slab.test120_128

theorem sweep120 : Segment 120 0 256 :=
  (Segment.join (Segment.join guarantee120x0 guarantee120x32) (Segment.join guarantee120x64 guarantee120x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end
end

/- Source module: V14CP98Proof008 -/
@[expose] public section

/- V14ChainPolarBundle121 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed121_0 : manifest 121 0xff7f3f1f 4 0 2100 0xddfaf6a5508215eb42372000000000000000000000000000005f114c0f96c77b0bea77200000000000000000000000000000214b8451988671fce82c5000000000000000000000000000000af6f639e7d8fed38cc92 :=
  (certify payment72)

theorem point121_32 : priced 121 32 892222 :=
  sampled (by decide) (by decide) sealed121_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point121_64 : priced 121 64 2709289 :=
  sampled (by decide) (by decide) sealed121_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point121_128 : priced 121 128 7735865 :=
  sampled (by decide) (by decide) sealed121_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point121_256 : priced 121 256 18063047 :=
  sampled (by decide) (by decide) sealed121_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath121 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee121x0 : Segment 121 0 32 :=
  Slab.segment_of (u:=0) (v₁:=892222) (by decide) (by decide) (start_price 121) point121_32 (by decide) (by decide +kernel) Slab.test121_0

theorem guarantee121x32 : Segment 121 32 64 :=
  Slab.segment_of (u:=892222) (v₁:=2709289) (by decide) (by decide) point121_32 point121_64 (by decide) (by decide +kernel) Slab.test121_32

theorem guarantee121x64 : Segment 121 64 128 :=
  Slab.segment_of (u:=2709289) (v₁:=7735865) (by decide) (by decide) point121_64 point121_128 (by decide) (by decide +kernel) Slab.test121_64

theorem guarantee121x128 : Segment 121 128 256 :=
  Slab.segment_of (u:=7735865) (v₁:=18063047) (by decide) (by decide) point121_128 point121_256 (by decide) (by decide +kernel) Slab.test121_128

theorem sweep121 : Segment 121 0 256 :=
  (Segment.join (Segment.join guarantee121x0 guarantee121x32) (Segment.join guarantee121x64 guarantee121x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle122 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed122_0 : manifest 122 0xff7f3f1f 4 0 2100 0xd701c6a9cc758654d6c78000000000000000000000000000005c0eab0b53132cee9baf200000000000000000000000000000202d9de29cc1d7d4fa590000000000000000000000000000000a923510336c4d64f1507 :=
  (certify payment73)

theorem point122_32 : priced 122 32 881700 :=
  sampled (by decide) (by decide) sealed122_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point122_64 : priced 122 64 2683870 :=
  sampled (by decide) (by decide) sealed122_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point122_128 : priced 122 128 7678177 :=
  sampled (by decide) (by decide) sealed122_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point122_256 : priced 122 256 17932976 :=
  sampled (by decide) (by decide) sealed122_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath122 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee122x0 : Segment 122 0 32 :=
  Slab.segment_of (u:=0) (v₁:=881700) (by decide) (by decide) (start_price 122) point122_32 (by decide) (by decide +kernel) Slab.test122_0

theorem guarantee122x32 : Segment 122 32 64 :=
  Slab.segment_of (u:=881700) (v₁:=2683870) (by decide) (by decide) point122_32 point122_64 (by decide) (by decide +kernel) Slab.test122_32

theorem guarantee122x64 : Segment 122 64 128 :=
  Slab.segment_of (u:=2683870) (v₁:=7678177) (by decide) (by decide) point122_64 point122_128 (by decide) (by decide +kernel) Slab.test122_64

theorem guarantee122x128 : Segment 122 128 256 :=
  Slab.segment_of (u:=7678177) (v₁:=17932976) (by decide) (by decide) point122_128 point122_256 (by decide) (by decide +kernel) Slab.test122_128

theorem sweep122 : Segment 122 0 256 :=
  (Segment.join (Segment.join guarantee122x0 guarantee122x32) (Segment.join guarantee122x64 guarantee122x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle123 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed123_0 : manifest 123 0xff7f3f1f 4 0 2100 0xd05a10cce48ee3f5c1a2800000000000000000000000000000592d82978df69bb8a1448000000000000000000000000000001f1b9923a2213c0abb657000000000000000000000000000000a31612257e9608511ba6 :=
  (certify payment74)

theorem point123_32 : priced 123 32 871230 :=
  sampled (by decide) (by decide) sealed123_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point123_64 : priced 123 64 2658919 :=
  sampled (by decide) (by decide) sealed123_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point123_128 : priced 123 128 7622411 :=
  sampled (by decide) (by decide) sealed123_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point123_256 : priced 123 256 17808734 :=
  sampled (by decide) (by decide) sealed123_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath123 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee123x0 : Segment 123 0 32 :=
  Slab.segment_of (u:=0) (v₁:=871230) (by decide) (by decide) (start_price 123) point123_32 (by decide) (by decide +kernel) Slab.test123_0

theorem guarantee123x32 : Segment 123 32 64 :=
  Slab.segment_of (u:=871230) (v₁:=2658919) (by decide) (by decide) point123_32 point123_64 (by decide) (by decide +kernel) Slab.test123_32

theorem guarantee123x64 : Segment 123 64 128 :=
  Slab.segment_of (u:=2658919) (v₁:=7622411) (by decide) (by decide) point123_64 point123_128 (by decide) (by decide +kernel) Slab.test123_64

theorem guarantee123x128 : Segment 123 128 256 :=
  Slab.segment_of (u:=7622411) (v₁:=17808734) (by decide) (by decide) point123_128 point123_256 (by decide) (by decide +kernel) Slab.test123_128

theorem sweep123 : Segment 123 0 256 :=
  (Segment.join (Segment.join guarantee123x0 guarantee123x32) (Segment.join guarantee123x64 guarantee123x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle124 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed124_0 : manifest 124 0xff7f3f1f 4 0 2100 0xc97cc85a7982158b695aa000000000000000000000000000005645ab0941de4a676edb2000000000000000000000000000001e0ecb3f35c67481d0f280000000000000000000000000000009d34d5e052222eb05c0b :=
  (certify payment75)

theorem point124_32 : priced 124 32 860469 :=
  sampled (by decide) (by decide) sealed124_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point124_64 : priced 124 64 2632343 :=
  sampled (by decide) (by decide) sealed124_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point124_128 : priced 124 128 7555375 :=
  sampled (by decide) (by decide) sealed124_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point124_256 : priced 124 256 17645478 :=
  sampled (by decide) (by decide) sealed124_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath124 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee124x0 : Segment 124 0 32 :=
  Slab.segment_of (u:=0) (v₁:=860469) (by decide) (by decide) (start_price 124) point124_32 (by decide) (by decide +kernel) Slab.test124_0

theorem guarantee124x32 : Segment 124 32 64 :=
  Slab.segment_of (u:=860469) (v₁:=2632343) (by decide) (by decide) point124_32 point124_64 (by decide) (by decide +kernel) Slab.test124_32

theorem guarantee124x64 : Segment 124 64 128 :=
  Slab.segment_of (u:=2632343) (v₁:=7555375) (by decide) (by decide) point124_64 point124_128 (by decide) (by decide +kernel) Slab.test124_64

theorem guarantee124x128 : Segment 124 128 256 :=
  Slab.segment_of (u:=7555375) (v₁:=17645478) (by decide) (by decide) point124_128 point124_256 (by decide) (by decide +kernel) Slab.test124_128

theorem sweep124 : Segment 124 0 256 :=
  (Segment.join (Segment.join guarantee124x0 guarantee124x32) (Segment.join guarantee124x64 guarantee124x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle125 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed125_0 : manifest 125 0xff7f3f 3 0 2100 0xc38fa88667551c31c56ca0000000000000000000000000000053e62d5e35114bae499d3000000000000000000000000000001d427c5f0a97a2f6b9f28 :=
  (certify payment76)

theorem point125_64 : priced 125 64 2624946 :=
  sampled (by decide) (by decide) sealed125_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point125_128 : priced 125 128 7467758 :=
  sampled (by decide) (by decide) sealed125_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point125_256 : priced 125 256 17416290 :=
  sampled (by decide) (by decide) sealed125_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath125 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee125x0 : Segment 125 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2624946) (by decide) (by decide) (start_price 125) point125_64 (by decide) (by decide +kernel) Slab.test125_0

theorem guarantee125x64 : Segment 125 64 128 :=
  Slab.segment_of (u:=2602173) (v₁:=7467758) (by decide) (by decide) (point125_64.smaller (by decide)) point125_128 (by decide) (by decide +kernel) Slab.test125_64

theorem guarantee125x128 : Segment 125 128 256 :=
  Slab.segment_of (u:=7467758) (v₁:=17416290) (by decide) (by decide) point125_128 point125_256 (by decide) (by decide +kernel) Slab.test125_128

theorem sweep125 : Segment 125 0 256 :=
  (Segment.join (Segment.join guarantee125x0 guarantee125x64) guarantee125x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle126 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed126_0 : manifest 126 0xff7f3f 3 0 2100 0xbc4a4c11df4df00a561240000000000000000000000000000050fe5485e5b4b3669544c000000000000000000000000000001c4a178ad9d6beca09202 :=
  (certify payment77)

theorem point126_64 : priced 126 64 2599298 :=
  sampled (by decide) (by decide) sealed126_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point126_128 : priced 126 128 7380611 :=
  sampled (by decide) (by decide) sealed126_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point126_256 : priced 126 256 17168556 :=
  sampled (by decide) (by decide) sealed126_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath126 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee126x0 : Segment 126 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2599298) (by decide) (by decide) (start_price 126) point126_64 (by decide) (by decide +kernel) Slab.test126_0

theorem guarantee126x64 : Segment 126 64 128 :=
  Slab.segment_of (u:=2575581) (v₁:=7380611) (by decide) (by decide) (point126_64.smaller (by decide)) point126_128 (by decide) (by decide +kernel) Slab.test126_64

theorem guarantee126x128 : Segment 126 128 256 :=
  Slab.segment_of (u:=7380611) (v₁:=17168556) (by decide) (by decide) point126_128 point126_256 (by decide) (by decide +kernel) Slab.test126_128

theorem sweep126 : Segment 126 0 256 :=
  (Segment.join (Segment.join guarantee126x0 guarantee126x64) guarantee126x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle127 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed127_0 : manifest 127 0xff7f3f 3 0 2100 0xb3df93e7017d08021cb62000000000000000000000000000004d86368d29a09096587d6000000000000000000000000000001b1918c388457f2fa8dc5 :=
  (certify payment78)

theorem point127_64 : priced 127 64 2549584 :=
  sampled (by decide) (by decide) sealed127_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point127_128 : priced 127 128 7294058 :=
  sampled (by decide) (by decide) sealed127_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point127_256 : priced 127 256 16923820 :=
  sampled (by decide) (by decide) sealed127_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath127 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee127x0 : Segment 127 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2549584) (by decide) (by decide) (start_price 127) point127_64 (by decide) (by decide +kernel) Slab.test127_0

theorem guarantee127x64 : Segment 127 64 128 :=
  Slab.segment_of (u:=2549584) (v₁:=7294058) (by decide) (by decide) point127_64 point127_128 (by decide) (by decide +kernel) Slab.test127_64

theorem guarantee127x128 : Segment 127 128 256 :=
  Slab.segment_of (u:=7294058) (v₁:=16923820) (by decide) (by decide) point127_128 point127_256 (by decide) (by decide +kernel) Slab.test127_128

theorem sweep127 : Segment 127 0 256 :=
  (Segment.join (Segment.join guarantee127x0 guarantee127x64) guarantee127x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle128 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed128_0 : manifest 128 0xff7f3f 3 0 2100 0xacd835814c263ac50c140000000000000000000000000000004abe2aa5fce129b4377ca000000000000000000000000000001a326cdec323120613786 :=
  (certify payment79)

theorem point128_64 : priced 128 64 2523489 :=
  sampled (by decide) (by decide) sealed128_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point128_128 : priced 128 128 7199791 :=
  sampled (by decide) (by decide) sealed128_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point128_256 : priced 128 256 16649686 :=
  sampled (by decide) (by decide) sealed128_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath128 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee128x0 : Segment 128 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2523489) (by decide) (by decide) (start_price 128) point128_64 (by decide) (by decide +kernel) Slab.test128_0

theorem guarantee128x64 : Segment 128 64 128 :=
  Slab.segment_of (u:=2523489) (v₁:=7199791) (by decide) (by decide) point128_64 point128_128 (by decide) (by decide +kernel) Slab.test128_64

theorem guarantee128x128 : Segment 128 128 256 :=
  Slab.segment_of (u:=7199791) (v₁:=16649686) (by decide) (by decide) point128_128 point128_256 (by decide) (by decide +kernel) Slab.test128_128

theorem sweep128 : Segment 128 0 256 :=
  (Segment.join (Segment.join guarantee128x0 guarantee128x64) guarantee128x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle129 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed129_0 : manifest 129 0xff7f3f 3 0 2100 0xa5bd51e57b53dd56f6a900000000000000000000000000000047f76b5ec1f997f398f3e000000000000000000000000000001952c1b12cb4b02ff6232 :=
  (certify payment80)

theorem point129_64 : priced 129 64 2496946 :=
  sampled (by decide) (by decide) sealed129_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point129_128 : priced 129 128 7096101 :=
  sampled (by decide) (by decide) sealed129_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point129_256 : priced 129 256 16342393 :=
  sampled (by decide) (by decide) sealed129_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath129 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee129x0 : Segment 129 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2496946) (by decide) (by decide) (start_price 129) point129_64 (by decide) (by decide +kernel) Slab.test129_0

theorem guarantee129x64 : Segment 129 64 128 :=
  Slab.segment_of (u:=2496946) (v₁:=7096101) (by decide) (by decide) point129_64 point129_128 (by decide) (by decide +kernel) Slab.test129_64

theorem guarantee129x128 : Segment 129 128 256 :=
  Slab.segment_of (u:=7096101) (v₁:=16342393) (by decide) (by decide) point129_128 point129_256 (by decide) (by decide +kernel) Slab.test129_128

theorem sweep129 : Segment 129 0 256 :=
  (Segment.join (Segment.join guarantee129x0 guarantee129x64) guarantee129x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle130 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed130_0 : manifest 130 0xff7f3f 3 0 2100 0x9e4821350ebbc5e7eac2e00000000000000000000000000000450df0034e3e582d2e16300000000000000000000000000000186cfd5c78c02156e1842 :=
  (certify payment81)

theorem point130_64 : priced 130 64 2464893 :=
  sampled (by decide) (by decide) sealed130_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point130_128 : priced 130 128 6968544 :=
  sampled (by decide) (by decide) sealed130_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point130_256 : priced 130 256 15972810 :=
  sampled (by decide) (by decide) sealed130_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath130 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee130x0 : Segment 130 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2464893) (by decide) (by decide) (start_price 130) point130_64 (by decide) (by decide +kernel) Slab.test130_0

theorem guarantee130x64 : Segment 130 64 128 :=
  Slab.segment_of (u:=2464893) (v₁:=6968544) (by decide) (by decide) point130_64 point130_128 (by decide) (by decide +kernel) Slab.test130_64

theorem guarantee130x128 : Segment 130 128 256 :=
  Slab.segment_of (u:=6968544) (v₁:=15972810) (by decide) (by decide) point130_128 point130_256 (by decide) (by decide +kernel) Slab.test130_128

theorem sweep130 : Segment 130 0 256 :=
  (Segment.join (Segment.join guarantee130x0 guarantee130x64) guarantee130x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle131 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed131_0 : manifest 131 0xff7f3f 3 0 2100 0x96a4075d3c5ed92775dfc00000000000000000000000000000420f1c16b51ea53879f17000000000000000000000000000001782e05a88e95402391da :=
  (certify payment82)

theorem point131_64 : priced 131 64 2427782 :=
  sampled (by decide) (by decide) sealed131_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point131_128 : priced 131 128 6821288 :=
  sampled (by decide) (by decide) sealed131_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point131_256 : priced 131 256 15555240 :=
  sampled (by decide) (by decide) sealed131_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath131 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee131x0 : Segment 131 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2427782) (by decide) (by decide) (start_price 131) point131_64 (by decide) (by decide +kernel) Slab.test131_0

theorem guarantee131x64 : Segment 131 64 128 :=
  Slab.segment_of (u:=2427782) (v₁:=6821288) (by decide) (by decide) point131_64 point131_128 (by decide) (by decide +kernel) Slab.test131_64

theorem guarantee131x128 : Segment 131 128 256 :=
  Slab.segment_of (u:=6821288) (v₁:=15555240) (by decide) (by decide) point131_128 point131_256 (by decide) (by decide +kernel) Slab.test131_128

theorem sweep131 : Segment 131 0 256 :=
  (Segment.join (Segment.join guarantee131x0 guarantee131x64) guarantee131x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle132 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed132_0 : manifest 132 0xff7f3f 3 0 2100 0x8f96149e071d232297806000000000000000000000000000003f52fbd2c709aa16a11950000000000000000000000000000016b24f3c2d8953dcc1b5c :=
  (certify payment83)

theorem point132_64 : priced 132 64 2397736 :=
  sampled (by decide) (by decide) sealed132_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point132_128 : priced 132 128 6689776 :=
  sampled (by decide) (by decide) sealed132_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point132_256 : priced 132 256 15168934 :=
  sampled (by decide) (by decide) sealed132_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath132 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee132x0 : Segment 132 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2397736) (by decide) (by decide) (start_price 132) point132_64 (by decide) (by decide +kernel) Slab.test132_0

theorem guarantee132x64 : Segment 132 64 128 :=
  Slab.segment_of (u:=2397736) (v₁:=6689776) (by decide) (by decide) point132_64 point132_128 (by decide) (by decide +kernel) Slab.test132_64

theorem guarantee132x128 : Segment 132 128 256 :=
  Slab.segment_of (u:=6689776) (v₁:=15168934) (by decide) (by decide) point132_128 point132_256 (by decide) (by decide +kernel) Slab.test132_128

theorem sweep132 : Segment 132 0 256 :=
  (Segment.join (Segment.join guarantee132x0 guarantee132x64) guarantee132x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle133 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed133_0 : manifest 133 0xff7f3f 3 0 2100 0x889d6a5c2023a0f494448000000000000000000000000000003c9bfb7e1f03d03e8f02f0000000000000000000000000000015e73fe1a280575ecf265 :=
  (certify payment84)

theorem point133_64 : priced 133 64 2366929 :=
  sampled (by decide) (by decide) sealed133_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point133_128 : priced 133 128 6549598 :=
  sampled (by decide) (by decide) sealed133_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point133_256 : priced 133 256 14762959 :=
  sampled (by decide) (by decide) sealed133_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath133 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee133x0 : Segment 133 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2366929) (by decide) (by decide) (start_price 133) point133_64 (by decide) (by decide +kernel) Slab.test133_0

theorem guarantee133x64 : Segment 133 64 128 :=
  Slab.segment_of (u:=2366929) (v₁:=6549598) (by decide) (by decide) point133_64 point133_128 (by decide) (by decide +kernel) Slab.test133_64

theorem guarantee133x128 : Segment 133 128 256 :=
  Slab.segment_of (u:=6549598) (v₁:=14762959) (by decide) (by decide) point133_128 point133_256 (by decide) (by decide +kernel) Slab.test133_128

theorem sweep133 : Segment 133 0 256 :=
  (Segment.join (Segment.join guarantee133x0 guarantee133x64) guarantee133x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle134 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed134_0 : manifest 134 0xff7f3f 3 0 2100 0x81b7d4aad1b9f22ccf8580000000000000000000000000000039e468eb0e9d8d6db366000000000000000000000000000000151baa95a247665a430de :=
  (certify payment85)

theorem point134_64 : priced 134 64 2332831 :=
  sampled (by decide) (by decide) sealed134_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point134_128 : priced 134 128 6398159 :=
  sampled (by decide) (by decide) sealed134_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point134_256 : priced 134 256 14336243 :=
  sampled (by decide) (by decide) sealed134_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath134 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee134x0 : Segment 134 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2332831) (by decide) (by decide) (start_price 134) point134_64 (by decide) (by decide +kernel) Slab.test134_0

theorem guarantee134x64 : Segment 134 64 128 :=
  Slab.segment_of (u:=2332831) (v₁:=6398159) (by decide) (by decide) point134_64 point134_128 (by decide) (by decide +kernel) Slab.test134_64

theorem guarantee134x128 : Segment 134 128 256 :=
  Slab.segment_of (u:=6398159) (v₁:=14336243) (by decide) (by decide) point134_128 point134_256 (by decide) (by decide +kernel) Slab.test134_128

theorem sweep134 : Segment 134 0 256 :=
  (Segment.join (Segment.join guarantee134x0 guarantee134x64) guarantee134x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle135 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed135_0 : manifest 135 0xff7f3f 3 0 2100 0x7b90b7f0d1358075b97a800000000000000000000000000000377a1c511329fd40bbefc00000000000000000000000000000146e6fcd471cca3981e46 :=
  (certify payment86)

theorem point135_64 : priced 135 64 2308977 :=
  sampled (by decide) (by decide) sealed135_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point135_128 : priced 135 128 6269525 :=
  sampled (by decide) (by decide) sealed135_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point135_256 : priced 135 256 13891012 :=
  sampled (by decide) (by decide) sealed135_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath135 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee135x0 : Segment 135 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2295762) (by decide) (by decide) (start_price 135) (point135_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test135_0

theorem guarantee135x64 : Segment 135 64 128 :=
  Slab.segment_of (u:=2308977) (v₁:=6269525) (by decide) (by decide) point135_64 point135_128 (by decide) (by decide +kernel) Slab.test135_64

theorem guarantee135x128 : Segment 135 128 256 :=
  Slab.segment_of (u:=6236288) (v₁:=13891012) (by decide) (by decide) (point135_128.smaller (by decide)) point135_256 (by decide) (by decide +kernel) Slab.test135_128

theorem sweep135 : Segment 135 0 256 :=
  (Segment.join (Segment.join guarantee135x0 guarantee135x64) guarantee135x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle136 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed136_0 : manifest 136 0xff7f5f3f 4 0 2100 0x744a93010cccac96ca406000000000000000000000000000003489f146791983b95ee1700000000000000000000000000000239cb54219a850480444f00000000000000000000000000000138ded9893e2eb5c10e87 :=
  (certify payment87)

theorem point136_64 : priced 136 64 2259341 :=
  sampled (by decide) (by decide) sealed136_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point136_96 : priced 136 96 4114672 :=
  sampled (by decide) (by decide) sealed136_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point136_128 : priced 136 128 6070404 :=
  sampled (by decide) (by decide) sealed136_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point136_256 : priced 136 256 13436445 :=
  sampled (by decide) (by decide) sealed136_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath136 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee136x0 : Segment 136 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2259341) (by decide) (by decide) (start_price 136) point136_64 (by decide) (by decide +kernel) Slab.test136_0

theorem guarantee136x64 : Segment 136 64 96 :=
  Slab.segment_of (u:=2259341) (v₁:=4114672) (by decide) (by decide) point136_64 point136_96 (by decide) (by decide +kernel) Slab.test136_64

theorem guarantee136x96 : Segment 136 96 128 :=
  Slab.segment_of (u:=4114672) (v₁:=6070404) (by decide) (by decide) point136_96 point136_128 (by decide) (by decide +kernel) Slab.test136_96

theorem guarantee136x128 : Segment 136 128 256 :=
  Slab.segment_of (u:=6070404) (v₁:=13436445) (by decide) (by decide) point136_128 point136_256 (by decide) (by decide +kernel) Slab.test136_128

theorem sweep136 : Segment 136 0 256 :=
  (Segment.join (Segment.join guarantee136x0 guarantee136x64) (Segment.join guarantee136x96 guarantee136x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle137 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed137_0 : manifest 137 0xff7f5f3f 4 0 2100 0x6dea0aebad3d9ff8552e20000000000000000000000000000031f65487fd655ed89731700000000000000000000000000000220737a34d5b5f843dec10000000000000000000000000000012cd13dbce90905c0c357 :=
  (certify payment88)

theorem point137_64 : priced 137 64 2220572 :=
  sampled (by decide) (by decide) sealed137_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point137_96 : priced 137 96 4019027 :=
  sampled (by decide) (by decide) sealed137_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point137_128 : priced 137 128 5900976 :=
  sampled (by decide) (by decide) sealed137_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point137_256 : priced 137 256 12981833 :=
  sampled (by decide) (by decide) sealed137_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath137 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee137x0 : Segment 137 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2220572) (by decide) (by decide) (start_price 137) point137_64 (by decide) (by decide +kernel) Slab.test137_0

theorem guarantee137x64 : Segment 137 64 96 :=
  Slab.segment_of (u:=2220572) (v₁:=4019027) (by decide) (by decide) point137_64 point137_96 (by decide) (by decide +kernel) Slab.test137_64

theorem guarantee137x96 : Segment 137 96 128 :=
  Slab.segment_of (u:=4019027) (v₁:=5900976) (by decide) (by decide) point137_96 point137_128 (by decide) (by decide +kernel) Slab.test137_96

theorem guarantee137x128 : Segment 137 128 256 :=
  Slab.segment_of (u:=5900976) (v₁:=12981833) (by decide) (by decide) point137_128 point137_256 (by decide) (by decide +kernel) Slab.test137_128

theorem sweep137 : Segment 137 0 256 :=
  (Segment.join (Segment.join guarantee137x0 guarantee137x64) (Segment.join guarantee137x96 guarantee137x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle138 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed138_0 : manifest 138 0xff7f5f3f 4 0 2100 0x6835c04fb31add72432e4000000000000000000000000000002faab27cb06743a32acb50000000000000000000000000000020a1f867931cacd695bf8000000000000000000000000000001228e55a9f2cccf769f7b :=
  (certify payment89)

theorem point138_64 : priced 138 64 2192136 :=
  sampled (by decide) (by decide) sealed138_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point138_96 : priced 138 96 3939223 :=
  sampled (by decide) (by decide) sealed138_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point138_128 : priced 138 128 5723994 :=
  sampled (by decide) (by decide) sealed138_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point138_256 : priced 138 256 12514112 :=
  sampled (by decide) (by decide) sealed138_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath138 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee138x0 : Segment 138 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2180083) (by decide) (by decide) (start_price 138) (point138_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test138_0

theorem guarantee138x64 : Segment 138 64 96 :=
  Slab.segment_of (u:=2192136) (v₁:=3939223) (by decide) (by decide) point138_64 point138_96 (by decide) (by decide +kernel) Slab.test138_64

theorem guarantee138x96 : Segment 138 96 128 :=
  Slab.segment_of (u:=3918397) (v₁:=5723994) (by decide) (by decide) (point138_96.smaller (by decide)) point138_128 (by decide) (by decide +kernel) Slab.test138_96

theorem guarantee138x128 : Segment 138 128 256 :=
  Slab.segment_of (u:=5723994) (v₁:=12514112) (by decide) (by decide) point138_128 point138_256 (by decide) (by decide +kernel) Slab.test138_128

theorem sweep138 : Segment 138 0 256 :=
  (Segment.join (Segment.join guarantee138x0 guarantee138x64) (Segment.join guarantee138x96 guarantee138x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle139 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed139_0 : manifest 139 0xff7f5f4f3f 5 0 2100 0x621a250fcc3045d840aee000000000000000000000000000002d245aa1781f586117fc1000000000000000000000000000001f0f55f96b62edc46face00000000000000000000000000000181d2a62c324a71798d57000000000000000000000000000001168c095a67df4c9755b7 :=
  (certify payment90)

theorem point139_64 : priced 139 64 2147550 :=
  sampled (by decide) (by decide) sealed139_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point139_80 : priced 139 80 2974628 :=
  sampled (by decide) (by decide) sealed139_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point139_96 : priced 139 96 3809986 :=
  sampled (by decide) (by decide) sealed139_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point139_128 : priced 139 128 5537119 :=
  sampled (by decide) (by decide) sealed139_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point139_256 : priced 139 256 12032275 :=
  sampled (by decide) (by decide) sealed139_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath139 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee139x0 : Segment 139 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2135302) (by decide) (by decide) (start_price 139) (point139_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test139_0

theorem guarantee139x64 : Segment 139 64 80 :=
  Slab.segment_of (u:=2147550) (v₁:=2974628) (by decide) (by decide) point139_64 point139_80 (by decide) (by decide +kernel) Slab.test139_64

theorem guarantee139x80 : Segment 139 80 96 :=
  Slab.segment_of (u:=2957919) (v₁:=3809986) (by decide) (by decide) (point139_80.smaller (by decide)) point139_96 (by decide) (by decide +kernel) Slab.test139_80

theorem guarantee139x96 : Segment 139 96 128 :=
  Slab.segment_of (u:=3809986) (v₁:=5537119) (by decide) (by decide) point139_96 point139_128 (by decide) (by decide +kernel) Slab.test139_96

theorem guarantee139x128 : Segment 139 128 256 :=
  Slab.segment_of (u:=5537119) (v₁:=12032275) (by decide) (by decide) point139_128 point139_256 (by decide) (by decide +kernel) Slab.test139_128

theorem sweep139 : Segment 139 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee139x0 guarantee139x64) (Segment.join guarantee139x80 guarantee139x96)) guarantee139x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle140 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed140_0 : manifest 140 0xff7f5f4f473f 6 0 2100 0x5c8f57022ac6dde8a094a000000000000000000000000000002ad4e08bd6bc80fcfb2d7000000000000000000000000000001d9e1409bf72d7bb342b5000000000000000000000000000001712ef0909aefce4c1ce50000000000000000000000000000013dd6398c60eb4e1b84240000000000000000000000000000010ba170dd061d523051d8 :=
  (certify payment91)

theorem point140_64 : priced 140 64 2108241 :=
  sampled (by decide) (by decide) sealed140_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_72 : priced 140 72 2503737 :=
  sampled (by decide) (by decide) sealed140_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_80 : priced 140 80 2908216 :=
  sampled (by decide) (by decide) sealed140_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_96 : priced 140 96 3718686 :=
  sampled (by decide) (by decide) sealed140_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_128 : priced 140 128 5339077 :=
  sampled (by decide) (by decide) sealed140_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_256 : priced 140 256 11533378 :=
  sampled (by decide) (by decide) sealed140_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath140 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee140x0 : Segment 140 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2100101) (by decide) (by decide) (start_price 140) (point140_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test140_0

theorem guarantee140x64 : Segment 140 64 72 :=
  Slab.segment_of (u:=2108241) (v₁:=2503737) (by decide) (by decide) point140_64 point140_72 (by decide) (by decide +kernel) Slab.test140_64

theorem guarantee140x72 : Segment 140 72 80 :=
  Slab.segment_of (u:=2503737) (v₁:=2908216) (by decide) (by decide) point140_72 point140_80 (by decide) (by decide +kernel) Slab.test140_72

theorem guarantee140x80 : Segment 140 80 96 :=
  Slab.segment_of (u:=2897085) (v₁:=3718686) (by decide) (by decide) (point140_80.smaller (by decide)) point140_96 (by decide) (by decide +kernel) Slab.test140_80

theorem guarantee140x96 : Segment 140 96 128 :=
  Slab.segment_of (u:=3692835) (v₁:=5339077) (by decide) (by decide) (point140_96.smaller (by decide)) point140_128 (by decide) (by decide +kernel) Slab.test140_96

theorem guarantee140x128 : Segment 140 128 256 :=
  Slab.segment_of (u:=5339077) (v₁:=11533378) (by decide) (by decide) point140_128 point140_256 (by decide) (by decide +kernel) Slab.test140_128

theorem sweep140 : Segment 140 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee140x0 guarantee140x64) (Segment.join guarantee140x72 guarantee140x80)) (Segment.join guarantee140x96 guarantee140x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle141 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed141_0 : manifest 141 0xff7f3f 3 0 2100 0x55c3c2b79e3dfc512b9c40000000000000000000000000000027eb34c0865b93512d100000000000000000000000000000000fcbb0c89916f792f038a :=
  (certify payment92)

theorem point141_64 : priced 141 64 2033834 :=
  sampled (by decide) (by decide) sealed141_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point141_128 : priced 141 128 5139903 :=
  sampled (by decide) (by decide) sealed141_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point141_256 : priced 141 256 11042979 :=
  sampled (by decide) (by decide) sealed141_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath141 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee141x0 : Segment 141 0 64 :=
  Slab.segment_of (u:=0) (v₁:=2033834) (by decide) (by decide) (start_price 141) point141_64 (by decide) (by decide +kernel) Slab.test141_0

theorem guarantee141x64 : Segment 141 64 128 :=
  Slab.segment_of (u:=2033834) (v₁:=5139903) (by decide) (by decide) point141_64 point141_128 (by decide) (by decide +kernel) Slab.test141_64

theorem guarantee141x128 : Segment 141 128 256 :=
  Slab.segment_of (u:=5139903) (v₁:=11042979) (by decide) (by decide) point141_128 point141_256 (by decide) (by decide +kernel) Slab.test141_128

theorem sweep141 : Segment 141 0 256 :=
  (Segment.join (Segment.join guarantee141x0 guarantee141x64) guarantee141x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle142 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed142_0 : manifest 142 0xff7f3f 3 0 2100 0x514d81652fc163c0afd4c000000000000000000000000000002605c597dca8c683545ba000000000000000000000000000000f3988246380fc84548e9 :=
  (certify payment93)

theorem point142_64 : priced 142 64 2002327 :=
  sampled (by decide) (by decide) sealed142_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point142_128 : priced 142 128 5000652 :=
  sampled (by decide) (by decide) sealed142_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point142_256 : priced 142 256 10612158 :=
  sampled (by decide) (by decide) sealed142_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath142 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee142x0 : Segment 142 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1988007) (by decide) (by decide) (start_price 142) (point142_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test142_0

theorem guarantee142x64 : Segment 142 64 128 :=
  Slab.segment_of (u:=2002327) (v₁:=5000652) (by decide) (by decide) point142_64 point142_128 (by decide) (by decide +kernel) Slab.test142_64

theorem guarantee142x128 : Segment 142 128 256 :=
  Slab.segment_of (u:=4964111) (v₁:=10612158) (by decide) (by decide) (point142_128.smaller (by decide)) point142_256 (by decide) (by decide +kernel) Slab.test142_128

theorem sweep142 : Segment 142 0 256 :=
  (Segment.join (Segment.join guarantee142x0 guarantee142x64) guarantee142x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle143 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed143_0 : manifest 143 0xff7f3f 3 0 2100 0x4c87540415de3b1da1a9c0000000000000000000000000000023f6e60950d9cc6e0b56e000000000000000000000000000000e953ff8c720ffc5e67b1 :=
  (certify payment94)

theorem point143_64 : priced 143 64 1958734 :=
  sampled (by decide) (by decide) sealed143_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point143_128 : priced 143 128 4830609 :=
  sampled (by decide) (by decide) sealed143_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point143_256 : priced 143 256 10175935 :=
  sampled (by decide) (by decide) sealed143_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath143 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee143x0 : Segment 143 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1939950) (by decide) (by decide) (start_price 143) (point143_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test143_0

theorem guarantee143x64 : Segment 143 64 128 :=
  Slab.segment_of (u:=1958734) (v₁:=4830609) (by decide) (by decide) point143_64 point143_128 (by decide) (by decide +kernel) Slab.test143_64

theorem guarantee143x128 : Segment 143 128 256 :=
  Slab.segment_of (u:=4783907) (v₁:=10175935) (by decide) (by decide) (point143_128.smaller (by decide)) point143_256 (by decide) (by decide +kernel) Slab.test143_128

theorem sweep143 : Segment 143 0 256 :=
  (Segment.join (Segment.join guarantee143x0 guarantee143x64) guarantee143x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle144 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed144_0 : manifest 144 0xff7f5f3f 4 0 2100 0x46eea86cafee11f0386c400000000000000000000000000000217fc5796b078cf974a7500000000000000000000000000000179a4ebc4de6fbfc171ae000000000000000000000000000000dbf3fd0579f1ce7fe8a3 :=
  (certify payment95)

theorem point144_64 : priced 144 64 1885462 :=
  sampled (by decide) (by decide) sealed144_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point144_96 : priced 144 96 3237209 :=
  sampled (by decide) (by decide) sealed144_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point144_128 : priced 144 128 4594530 :=
  sampled (by decide) (by decide) sealed144_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point144_256 : priced 144 256 9728629 :=
  sampled (by decide) (by decide) sealed144_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath144 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee144x0 : Segment 144 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1885462) (by decide) (by decide) (start_price 144) point144_64 (by decide) (by decide +kernel) Slab.test144_0

theorem guarantee144x64 : Segment 144 64 96 :=
  Slab.segment_of (u:=1885462) (v₁:=3237209) (by decide) (by decide) point144_64 point144_96 (by decide) (by decide +kernel) Slab.test144_64

theorem guarantee144x96 : Segment 144 96 128 :=
  Slab.segment_of (u:=3237209) (v₁:=4594530) (by decide) (by decide) point144_96 point144_128 (by decide) (by decide +kernel) Slab.test144_96

theorem guarantee144x128 : Segment 144 128 256 :=
  Slab.segment_of (u:=4594530) (v₁:=9728629) (by decide) (by decide) point144_128 point144_256 (by decide) (by decide +kernel) Slab.test144_128

theorem sweep144 : Segment 144 0 256 :=
  (Segment.join (Segment.join guarantee144x0 guarantee144x64) (Segment.join guarantee144x96 guarantee144x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle145 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed145_0 : manifest 145 0xff7f5f3f 4 0 2100 0x424fae5dcc61e31cb4388000000000000000000000000000001f74d76e17582b8f4c101000000000000000000000000000001642c2b462cbfbb65a414000000000000000000000000000000d11a545109b799ba5678 :=
  (certify payment96)

theorem point145_64 : priced 145 64 1830056 :=
  sampled (by decide) (by decide) sealed145_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point145_96 : priced 145 96 3117201 :=
  sampled (by decide) (by decide) sealed145_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point145_128 : priced 145 128 4404875 :=
  sampled (by decide) (by decide) sealed145_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point145_256 : priced 145 256 9285636 :=
  sampled (by decide) (by decide) sealed145_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath145 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee145x0 : Segment 145 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1830056) (by decide) (by decide) (start_price 145) point145_64 (by decide) (by decide +kernel) Slab.test145_0

theorem guarantee145x64 : Segment 145 64 96 :=
  Slab.segment_of (u:=1830056) (v₁:=3117201) (by decide) (by decide) point145_64 point145_96 (by decide) (by decide +kernel) Slab.test145_64

theorem guarantee145x96 : Segment 145 96 128 :=
  Slab.segment_of (u:=3117201) (v₁:=4404875) (by decide) (by decide) point145_96 point145_128 (by decide) (by decide +kernel) Slab.test145_96

theorem guarantee145x128 : Segment 145 128 256 :=
  Slab.segment_of (u:=4404875) (v₁:=9285636) (by decide) (by decide) point145_128 point145_256 (by decide) (by decide +kernel) Slab.test145_128

theorem sweep145 : Segment 145 0 256 :=
  (Segment.join (Segment.join guarantee145x0 guarantee145x64) (Segment.join guarantee145x96 guarantee145x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle146 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed146_0 : manifest 146 0xff7f3f 3 0 2100 0x3dfe6d155f112e52fac72000000000000000000000000000001d83d402a6dd84f07ba3c000000000000000000000000000000c6757bb16b26cb93f5ae :=
  (certify payment97)

theorem point146_64 : priced 146 64 1773085 :=
  sampled (by decide) (by decide) sealed146_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point146_128 : priced 146 128 4219112 :=
  sampled (by decide) (by decide) sealed146_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point146_256 : priced 146 256 8861915 :=
  sampled (by decide) (by decide) sealed146_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath146 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee146x0 : Segment 146 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1773085) (by decide) (by decide) (start_price 146) point146_64 (by decide) (by decide +kernel) Slab.test146_0

theorem guarantee146x64 : Segment 146 64 128 :=
  Slab.segment_of (u:=1773085) (v₁:=4219112) (by decide) (by decide) point146_64 point146_128 (by decide) (by decide +kernel) Slab.test146_64

theorem guarantee146x128 : Segment 146 128 256 :=
  Slab.segment_of (u:=4219112) (v₁:=8861915) (by decide) (by decide) point146_128 point146_256 (by decide) (by decide +kernel) Slab.test146_128

theorem sweep146 : Segment 146 0 256 :=
  (Segment.join (Segment.join guarantee146x0 guarantee146x64) guarantee146x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle147 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed147_0 : manifest 147 0xff7f3f 3 0 2100 0x3a8972786a2da207af424000000000000000000000000000001bf52122d952d13b8ec93000000000000000000000000000000be031316f33217b66179 :=
  (certify payment98)

theorem point147_64 : priced 147 64 1732740 :=
  sampled (by decide) (by decide) sealed147_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point147_128 : priced 147 128 4079165 :=
  sampled (by decide) (by decide) sealed147_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point147_256 : priced 147 256 8436257 :=
  sampled (by decide) (by decide) sealed147_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath147 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee147x0 : Segment 147 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1712414) (by decide) (by decide) (start_price 147) (point147_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test147_0

theorem guarantee147x64 : Segment 147 64 128 :=
  Slab.segment_of (u:=1732740) (v₁:=4079165) (by decide) (by decide) point147_64 point147_128 (by decide) (by decide +kernel) Slab.test147_64

theorem guarantee147x128 : Segment 147 128 256 :=
  Slab.segment_of (u:=4029891) (v₁:=8436257) (by decide) (by decide) (point147_128.smaller (by decide)) point147_256 (by decide) (by decide +kernel) Slab.test147_128

theorem sweep147 : Segment 147 0 256 :=
  (Segment.join (Segment.join guarantee147x0 guarantee147x64) guarantee147x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle148 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed148_0 : manifest 148 0xff7f5f3f 4 0 2100 0x35c9bd410c7b63dc6202a0000000000000000000000000000019c63ead222cc41f43c7e000000000000000000000000000001271921785bfd25c3150a000000000000000000000000000000b12865319eb241ef4adc :=
  (certify payment99)

theorem point148_64 : priced 148 64 1648715 :=
  sampled (by decide) (by decide) sealed148_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point148_96 : priced 148 96 2746326 :=
  sampled (by decide) (by decide) sealed148_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point148_128 : priced 148 128 3837903 :=
  sampled (by decide) (by decide) sealed148_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point148_256 : priced 148 256 8009240 :=
  sampled (by decide) (by decide) sealed148_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath148 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee148x0 : Segment 148 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1648715) (by decide) (by decide) (start_price 148) point148_64 (by decide) (by decide +kernel) Slab.test148_0

theorem guarantee148x64 : Segment 148 64 96 :=
  Slab.segment_of (u:=1648715) (v₁:=2746326) (by decide) (by decide) point148_64 point148_96 (by decide) (by decide +kernel) Slab.test148_64

theorem guarantee148x96 : Segment 148 96 128 :=
  Slab.segment_of (u:=2746326) (v₁:=3837903) (by decide) (by decide) point148_96 point148_128 (by decide) (by decide +kernel) Slab.test148_96

theorem guarantee148x128 : Segment 148 128 256 :=
  Slab.segment_of (u:=3837903) (v₁:=8009240) (by decide) (by decide) point148_128 point148_256 (by decide) (by decide +kernel) Slab.test148_128

theorem sweep148 : Segment 148 0 256 :=
  (Segment.join (Segment.join guarantee148x0 guarantee148x64) (Segment.join guarantee148x96 guarantee148x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle149 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed149_0 : manifest 149 0xff7f5f3f 4 0 2100 0x32bc828b177c001b660d80000000000000000000000000000018624e4ef48ccb3de7b8f000000000000000000000000000001180f22d680ea75262b73000000000000000000000000000000a9327637eb08092967da :=
  (certify payment100)

theorem point149_64 : priced 149 64 1606764 :=
  sampled (by decide) (by decide) sealed149_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point149_96 : priced 149 96 2628879 :=
  sampled (by decide) (by decide) sealed149_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point149_128 : priced 149 128 3704966 :=
  sampled (by decide) (by decide) sealed149_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point149_256 : priced 149 256 7709009 :=
  sampled (by decide) (by decide) sealed149_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath149 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee149x0 : Segment 149 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1606764) (by decide) (by decide) (start_price 149) point149_64 (by decide) (by decide +kernel) Slab.test149_0

theorem guarantee149x64 : Segment 149 64 96 :=
  Slab.segment_of (u:=1589168) (v₁:=2628879) (by decide) (by decide) (point149_64.smaller (by decide)) point149_96 (by decide) (by decide +kernel) Slab.test149_64

theorem guarantee149x96 : Segment 149 96 128 :=
  Slab.segment_of (u:=2628879) (v₁:=3661802) (by decide) (by decide) point149_96 (point149_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test149_96

theorem guarantee149x128 : Segment 149 128 256 :=
  Slab.segment_of (u:=3704966) (v₁:=7709009) (by decide) (by decide) point149_128 point149_256 (by decide) (by decide +kernel) Slab.test149_128

theorem sweep149 : Segment 149 0 256 :=
  (Segment.join (Segment.join guarantee149x0 guarantee149x64) (Segment.join guarantee149x96 guarantee149x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle150 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed150_0 : manifest 150 0xff7f5f3f 4 0 2100 0x2f9ff33cab17213e25d440000000000000000000000000000016f29a45f2a5e08295338000000000000000000000000000001084db3b66cbd40d0fcd8000000000000000000000000000000a0a402b4b1aadc345e7d :=
  (certify payment101)

theorem point150_64 : priced 150 64 1556430 :=
  sampled (by decide) (by decide) sealed150_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point150_96 : priced 150 96 2516617 :=
  sampled (by decide) (by decide) sealed150_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point150_128 : priced 150 128 3528484 :=
  sampled (by decide) (by decide) sealed150_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point150_256 : priced 150 256 7321768 :=
  sampled (by decide) (by decide) sealed150_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath150 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee150x0 : Segment 150 0 64 :=
  Slab.segment_of (u:=0) (v₁:=1556430) (by decide) (by decide) (start_price 150) point150_64 (by decide) (by decide +kernel) Slab.test150_0

theorem guarantee150x64 : Segment 150 64 96 :=
  Slab.segment_of (u:=1530608) (v₁:=2516617) (by decide) (by decide) (point150_64.smaller (by decide)) point150_96 (by decide) (by decide +kernel) Slab.test150_64

theorem guarantee150x96 : Segment 150 96 128 :=
  Slab.segment_of (u:=2516617) (v₁:=3495403) (by decide) (by decide) point150_96 (point150_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test150_96

theorem guarantee150x128 : Segment 150 128 256 :=
  Slab.segment_of (u:=3528484) (v₁:=7321768) (by decide) (by decide) point150_128 point150_256 (by decide) (by decide +kernel) Slab.test150_128

theorem sweep150 : Segment 150 0 256 :=
  (Segment.join (Segment.join guarantee150x0 guarantee150x64) (Segment.join guarantee150x96 guarantee150x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle151 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed151_0 : manifest 151 0xff7f5f3f1f 5 0 2100 0x2c586eb98c54fc8d8185400000000000000000000000000000156bebd488a2bd2a7f12b000000000000000000000000000000f76c4b7d8dd0b60a0f4a000000000000000000000000000000974e95d603e3e6ebec930000000000000000000000000000003a4bdd039a3c750d380d :=
  (certify payment102)

theorem point151_32 : priced 151 32 567368 :=
  sampled (by decide) (by decide) sealed151_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point151_64 : priced 151 64 1471744 :=
  sampled (by decide) (by decide) sealed151_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point151_96 : priced 151 96 2405370 :=
  sampled (by decide) (by decide) sealed151_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point151_128 : priced 151 128 3387680 :=
  sampled (by decide) (by decide) sealed151_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point151_256 : priced 151 256 7012941 :=
  sampled (by decide) (by decide) sealed151_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath151 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee151x0 : Segment 151 0 32 :=
  Slab.segment_of (u:=0) (v₁:=567368) (by decide) (by decide) (start_price 151) point151_32 (by decide) (by decide +kernel) Slab.test151_0

theorem guarantee151x32 : Segment 151 32 64 :=
  Slab.segment_of (u:=567368) (v₁:=1471744) (by decide) (by decide) point151_32 point151_64 (by decide) (by decide +kernel) Slab.test151_32

theorem guarantee151x64 : Segment 151 64 96 :=
  Slab.segment_of (u:=1471744) (v₁:=2405370) (by decide) (by decide) point151_64 point151_96 (by decide) (by decide +kernel) Slab.test151_64

theorem guarantee151x96 : Segment 151 96 128 :=
  Slab.segment_of (u:=2405370) (v₁:=3331528) (by decide) (by decide) point151_96 (point151_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test151_96

theorem guarantee151x128 : Segment 151 128 256 :=
  Slab.segment_of (u:=3387680) (v₁:=7012941) (by decide) (by decide) point151_128 point151_256 (by decide) (by decide +kernel) Slab.test151_128

theorem sweep151 : Segment 151 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee151x0 guarantee151x32) (Segment.join guarantee151x64 guarantee151x96)) guarantee151x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle152 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed152_0 : manifest 152 0xffbf7f5f3f1f 6 0 2100 0x28eea5957850ee1cbd252000000000000000000000000000001e8954bcb4ce01f933be20000000000000000000000000000013d13140889b40ae2248f000000000000000000000000000000e57c3e5e8b6b5cd18dda0000000000000000000000000000008d25c94873a60805ed6b00000000000000000000000000000037267d8a3bd616ad5e09 :=
  (certify payment103)

theorem point152_32 : priced 152 32 551498 :=
  sampled (by decide) (by decide) sealed152_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_64 : priced 152 64 1422999 :=
  sampled (by decide) (by decide) sealed152_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_96 : priced 152 96 2313588 :=
  sampled (by decide) (by decide) sealed152_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_128 : priced 152 128 3196631 :=
  sampled (by decide) (by decide) sealed152_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_192 : priced 152 192 4882979 :=
  sampled (by decide) (by decide) sealed152_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_256 : priced 152 256 6545725 :=
  sampled (by decide) (by decide) sealed152_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath152 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee152x0 : Segment 152 0 32 :=
  Slab.segment_of (u:=0) (v₁:=551498) (by decide) (by decide) (start_price 152) point152_32 (by decide) (by decide +kernel) Slab.test152_0

theorem guarantee152x32 : Segment 152 32 64 :=
  Slab.segment_of (u:=551498) (v₁:=1411364) (by decide) (by decide) point152_32 (point152_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test152_32

theorem guarantee152x64 : Segment 152 64 96 :=
  Slab.segment_of (u:=1422999) (v₁:=2313588) (by decide) (by decide) point152_64 point152_96 (by decide) (by decide +kernel) Slab.test152_64

theorem guarantee152x96 : Segment 152 96 128 :=
  Slab.segment_of (u:=2313588) (v₁:=3196631) (by decide) (by decide) point152_96 point152_128 (by decide) (by decide +kernel) Slab.test152_96

theorem guarantee152x128 : Segment 152 128 192 :=
  Slab.segment_of (u:=3168735) (v₁:=4882979) (by decide) (by decide) (point152_128.smaller (by decide)) point152_192 (by decide) (by decide +kernel) Slab.test152_128

theorem guarantee152x192 : Segment 152 192 256 :=
  Slab.segment_of (u:=4882979) (v₁:=6545725) (by decide) (by decide) point152_192 point152_256 (by decide) (by decide +kernel) Slab.test152_192

theorem sweep152 : Segment 152 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee152x0 guarantee152x32) (Segment.join guarantee152x64 guarantee152x96)) (Segment.join guarantee152x128 guarantee152x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle153 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed153_0 : manifest 153 0x6f6763615f 5 0 2100 0x1023eddfb42d9e859dadd000000000000000000000000000000eda68a7ab053450d6a38000000000000000000000000000000e354d7e9b9d2c6601cd2000000000000000000000000000000de2ab3bffd4e57d0e837000000000000000000000000000000d8ffbde5db79c9b7f7d5 :=
  (join (join (join (certify payment104) (certify payment105)) (join (certify payment106) (certify payment107))) (certify payment108))

theorem point153_96 : priced 153 96 2230672 :=
  sampled (by decide) (by decide) sealed153_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_98 : priced 153 98 2284303 :=
  sampled (by decide) (by decide) sealed153_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_100 : priced 153 100 2337406 :=
  sampled (by decide) (by decide) sealed153_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_104 : priced 153 104 2443506 :=
  sampled (by decide) (by decide) sealed153_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_112 : priced 153 112 2652964 :=
  sampled (by decide) (by decide) sealed153_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed153_1 : manifest 153 0xffbf7f3f1f 5 0 2100 0x26705c812632342ad9dee000000000000000000000000000001caf331e243dfb9b9e9550000000000000000000000000000012a46353871ca8cca907d00000000000000000000000000000085a8ebd5751cd0511fb000000000000000000000000000000034e4de1b6f116085cc89 :=
  (certify payment109)

theorem point153_32 : priced 153 32 534928 :=
  sampled (by decide) (by decide) sealed153_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_64 : priced 153 64 1374281 :=
  sampled (by decide) (by decide) sealed153_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_128 : priced 153 128 3055831 :=
  sampled (by decide) (by decide) sealed153_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_192 : priced 153 192 4701802 :=
  sampled (by decide) (by decide) sealed153_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_256 : priced 153 256 6204365 :=
  sampled (by decide) (by decide) sealed153_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath153 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee153x0 : Segment 153 0 32 :=
  Slab.segment_of (u:=0) (v₁:=534928) (by decide) (by decide) (start_price 153) point153_32 (by decide) (by decide +kernel) Slab.test153_0

theorem guarantee153x32 : Segment 153 32 64 :=
  Slab.segment_of (u:=534928) (v₁:=1350745) (by decide) (by decide) point153_32 (point153_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test153_32

theorem guarantee153x64 : Segment 153 64 96 :=
  Slab.segment_of (u:=1374281) (v₁:=2224060) (by decide) (by decide) point153_64 (point153_96.smaller (by decide)) (by decide) (by decide +kernel) Slab.test153_64

theorem guarantee153x96 : Segment 153 96 98 :=
  Slab.segment_of (u:=2230672) (v₁:=2283795) (by decide) (by decide) point153_96 (point153_98.smaller (by decide)) (by decide) (by decide +kernel) Slab.test153_96

theorem guarantee153x98 : Segment 153 98 100 :=
  Slab.segment_of (u:=2284303) (v₁:=2337406) (by decide) (by decide) point153_98 point153_100 (by decide) (by decide +kernel) Slab.test153_98

theorem guarantee153x100 : Segment 153 100 104 :=
  Slab.segment_of (u:=2337406) (v₁:=2443506) (by decide) (by decide) point153_100 point153_104 (by decide) (by decide +kernel) Slab.test153_100

theorem guarantee153x104 : Segment 153 104 112 :=
  Slab.segment_of (u:=2441402) (v₁:=2652964) (by decide) (by decide) (point153_104.smaller (by decide)) point153_112 (by decide) (by decide +kernel) Slab.test153_104

theorem guarantee153x112 : Segment 153 112 128 :=
  Slab.segment_of (u:=2637277) (v₁:=3055831) (by decide) (by decide) (point153_112.smaller (by decide)) point153_128 (by decide) (by decide +kernel) Slab.test153_112

theorem guarantee153x128 : Segment 153 128 192 :=
  Slab.segment_of (u:=3055831) (v₁:=4701802) (by decide) (by decide) point153_128 point153_192 (by decide) (by decide +kernel) Slab.test153_128

theorem guarantee153x192 : Segment 153 192 256 :=
  Slab.segment_of (u:=4629955) (v₁:=6204365) (by decide) (by decide) (point153_192.smaller (by decide)) point153_256 (by decide) (by decide +kernel) Slab.test153_192

theorem sweep153 : Segment 153 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee153x0 guarantee153x32) (Segment.join guarantee153x64 guarantee153x96)) (Segment.join (Segment.join guarantee153x98 guarantee153x100) (Segment.join guarantee153x104 guarantee153x112))) (Segment.join guarantee153x128 guarantee153x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle154 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed154_0 : manifest 154 0x7f776f676563615f3f 9 0 2100 0x116d61ac153744a39edb700000000000000000000000000000103dc1ec09fb0d76ef574000000000000000000000000000000f0d3945a0fccde797a0e000000000000000000000000000000ddbd3e9b0361aec6aaea000000000000000000000000000000d8f5a0497452793a84e6000000000000000000000000000000d42d3c0e5e109b975521000000000000000000000000000000cf64181be9027c92a517000000000000000000000000000000ca9a3b4eadbb24945f440000000000000000000000000000007dc1984adf41fd2c1ae3 :=
  (join (join (join (certify payment110) (certify payment111)) (join (certify payment112) (certify payment113))) (join (join (certify payment114) (certify payment115)) (certify payment116)))

theorem point154_64 : priced 154 64 1316231 :=
  sampled (by decide) (by decide) sealed154_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_96 : priced 154 96 2124197 :=
  sampled (by decide) (by decide) sealed154_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_98 : priced 154 98 2174465 :=
  sampled (by decide) (by decide) sealed154_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_100 : priced 154 100 2224642 :=
  sampled (by decide) (by decide) sealed154_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_102 : priced 154 102 2274724 :=
  sampled (by decide) (by decide) sealed154_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_104 : priced 154 104 2324837 :=
  sampled (by decide) (by decide) sealed154_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_112 : priced 154 112 2525031 :=
  sampled (by decide) (by decide) sealed154_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_120 : priced 154 120 2724593 :=
  sampled (by decide) (by decide) sealed154_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_128 : priced 154 128 2920844 :=
  sampled (by decide) (by decide) sealed154_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed154_1 : manifest 154 0xffbf9f1f 4 0 2100 0x23bcee15dbbd59daba0f6000000000000000000000000000001aad1bf161ded2803779300000000000000000000000000000160cdbc5a65ebfb10a8ea000000000000000000000000000000323c152747931c6ba5d9 :=
  (certify payment117)

theorem point154_32 : priced 154 32 518306 :=
  sampled (by decide) (by decide) sealed154_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_160 : priced 154 160 3699096 :=
  sampled (by decide) (by decide) sealed154_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_192 : priced 154 192 4461354 :=
  sampled (by decide) (by decide) sealed154_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_256 : priced 154 256 5976919 :=
  sampled (by decide) (by decide) sealed154_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath154 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee154x0 : Segment 154 0 32 :=
  Slab.segment_of (u:=0) (v₁:=518306) (by decide) (by decide) (start_price 154) point154_32 (by decide) (by decide +kernel) Slab.test154_0

theorem guarantee154x32 : Segment 154 32 64 :=
  Slab.segment_of (u:=518306) (v₁:=1291859) (by decide) (by decide) point154_32 (point154_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test154_32

theorem guarantee154x64 : Segment 154 64 96 :=
  Slab.segment_of (u:=1316231) (v₁:=2120398) (by decide) (by decide) point154_64 (point154_96.smaller (by decide)) (by decide) (by decide +kernel) Slab.test154_64

theorem guarantee154x96 : Segment 154 96 98 :=
  Slab.segment_of (u:=2124197) (v₁:=2174403) (by decide) (by decide) point154_96 (point154_98.smaller (by decide)) (by decide) (by decide +kernel) Slab.test154_96

theorem guarantee154x98 : Segment 154 98 100 :=
  Slab.segment_of (u:=2174465) (v₁:=2224642) (by decide) (by decide) point154_98 point154_100 (by decide) (by decide +kernel) Slab.test154_98

theorem guarantee154x100 : Segment 154 100 102 :=
  Slab.segment_of (u:=2224579) (v₁:=2274724) (by decide) (by decide) (point154_100.smaller (by decide)) point154_102 (by decide) (by decide +kernel) Slab.test154_100

theorem guarantee154x102 : Segment 154 102 104 :=
  Slab.segment_of (u:=2274724) (v₁:=2324837) (by decide) (by decide) point154_102 point154_104 (by decide) (by decide +kernel) Slab.test154_102

theorem guarantee154x104 : Segment 154 104 112 :=
  Slab.segment_of (u:=2323634) (v₁:=2523645) (by decide) (by decide) (point154_104.smaller (by decide)) (point154_112.smaller (by decide)) (by decide) (by decide +kernel) Slab.test154_104

theorem guarantee154x112 : Segment 154 112 120 :=
  Slab.segment_of (u:=2525031) (v₁:=2724593) (by decide) (by decide) point154_112 point154_120 (by decide) (by decide +kernel) Slab.test154_112

theorem guarantee154x120 : Segment 154 120 128 :=
  Slab.segment_of (u:=2722072) (v₁:=2920844) (by decide) (by decide) (point154_120.smaller (by decide)) point154_128 (by decide) (by decide +kernel) Slab.test154_120

theorem guarantee154x128 : Segment 154 128 160 :=
  Slab.segment_of (u:=2912635) (v₁:=3699096) (by decide) (by decide) (point154_128.smaller (by decide)) point154_160 (by decide) (by decide +kernel) Slab.test154_128

theorem guarantee154x160 : Segment 154 160 192 :=
  Slab.segment_of (u:=3670241) (v₁:=4440314) (by decide) (by decide) (point154_160.smaller (by decide)) (point154_192.smaller (by decide)) (by decide) (by decide +kernel) Slab.test154_160

theorem guarantee154x192 : Segment 154 192 256 :=
  Slab.segment_of (u:=4461354) (v₁:=5976919) (by decide) (by decide) point154_192 point154_256 (by decide) (by decide +kernel) Slab.test154_192

theorem sweep154 : Segment 154 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee154x0 guarantee154x32) (Segment.join guarantee154x64 guarantee154x96)) (Segment.join (Segment.join guarantee154x98 guarantee154x100) (Segment.join guarantee154x102 guarantee154x104))) (Segment.join (Segment.join (Segment.join guarantee154x112 guarantee154x120) (Segment.join guarantee154x128 guarantee154x160)) guarantee154x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle155 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed155_0 : manifest 155 0xffbf9f8f7f77736f5f 9 0 2100 0x215980c946e03038522f00000000000000000000000000000018e62cd6b4ee6e3c0bd15000000000000000000000000000001496efebde87bd6719cee00000000000000000000000000000126a0834916cbed71af19000000000000000000000000000001039b57d61c184c3238a0000000000000000000000000000000f204faf58561ba6106f4000000000000000000000000000000e9350bb91e4855d84df2000000000000000000000000000000e0620ac3295822e698fe000000000000000000000000000000bcf9769950a6323ccf22 :=
  (join (join (certify payment118) (certify payment119)) (join (certify payment120) (certify payment121)))

theorem point155_96 : priced 155 96 2019301 :=
  sampled (by decide) (by decide) sealed155_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_112 : priced 155 112 2398752 :=
  sampled (by decide) (by decide) sealed155_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_116 : priced 155 116 2493087 :=
  sampled (by decide) (by decide) sealed155_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_120 : priced 155 120 2587294 :=
  sampled (by decide) (by decide) sealed155_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_128 : priced 155 128 2775310 :=
  sampled (by decide) (by decide) sealed155_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_144 : priced 155 144 3144151 :=
  sampled (by decide) (by decide) sealed155_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_160 : priced 155 160 3509599 :=
  sampled (by decide) (by decide) sealed155_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_192 : priced 155 192 4255230 :=
  sampled (by decide) (by decide) sealed155_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_256 : priced 155 256 5699395 :=
  sampled (by decide) (by decide) sealed155_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed155_1 : manifest 155 0x3f1f 2 0 2100 0x734b147dc1960f54a8f20000000000000000000000000000002edc5793f0b5f12b89fb :=
  (certify payment122)

theorem point155_32 : priced 155 32 500961 :=
  sampled (by decide) (by decide) sealed155_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_64 : priced 155 64 1232535 :=
  sampled (by decide) (by decide) sealed155_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end
end

/- Source module: V14CP98Proof009 -/
@[expose] public section

/- V14ChainPolarPath155 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee155x0 : Segment 155 0 32 :=
  Slab.segment_of (u:=0) (v₁:=500961) (by decide) (by decide) (start_price 155) point155_32 (by decide) (by decide +kernel) Slab.test155_0

theorem guarantee155x32 : Segment 155 32 64 :=
  Slab.segment_of (u:=500961) (v₁:=1232535) (by decide) (by decide) point155_32 point155_64 (by decide) (by decide +kernel) Slab.test155_32

theorem guarantee155x64 : Segment 155 64 96 :=
  Slab.segment_of (u:=1232535) (v₁:=1975103) (by decide) (by decide) point155_64 (point155_96.smaller (by decide)) (by decide) (by decide +kernel) Slab.test155_64

theorem guarantee155x96 : Segment 155 96 112 :=
  Slab.segment_of (u:=2019301) (v₁:=2397651) (by decide) (by decide) point155_96 (point155_112.smaller (by decide)) (by decide) (by decide +kernel) Slab.test155_96

theorem guarantee155x112 : Segment 155 112 116 :=
  Slab.segment_of (u:=2398752) (v₁:=2493087) (by decide) (by decide) point155_112 point155_116 (by decide) (by decide +kernel) Slab.test155_112

theorem guarantee155x116 : Segment 155 116 120 :=
  Slab.segment_of (u:=2492678) (v₁:=2586869) (by decide) (by decide) (point155_116.smaller (by decide)) (point155_120.smaller (by decide)) (by decide) (by decide +kernel) Slab.test155_116

theorem guarantee155x120 : Segment 155 120 128 :=
  Slab.segment_of (u:=2587294) (v₁:=2775310) (by decide) (by decide) point155_120 point155_128 (by decide) (by decide +kernel) Slab.test155_120

theorem guarantee155x128 : Segment 155 128 144 :=
  Slab.segment_of (u:=2770453) (v₁:=3144151) (by decide) (by decide) (point155_128.smaller (by decide)) point155_144 (by decide) (by decide +kernel) Slab.test155_128

theorem guarantee155x144 : Segment 155 144 160 :=
  Slab.segment_of (u:=3138812) (v₁:=3509599) (by decide) (by decide) (point155_144.smaller (by decide)) point155_160 (by decide) (by decide +kernel) Slab.test155_144

theorem guarantee155x160 : Segment 155 160 192 :=
  Slab.segment_of (u:=3497827) (v₁:=4229826) (by decide) (by decide) (point155_160.smaller (by decide)) (point155_192.smaller (by decide)) (by decide) (by decide +kernel) Slab.test155_160

theorem guarantee155x192 : Segment 155 192 256 :=
  Slab.segment_of (u:=4255230) (v₁:=5699395) (by decide) (by decide) point155_192 point155_256 (by decide) (by decide +kernel) Slab.test155_192

theorem sweep155 : Segment 155 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee155x0 guarantee155x32) (Segment.join guarantee155x64 guarantee155x96)) (Segment.join (Segment.join guarantee155x112 guarantee155x116) (Segment.join guarantee155x120 guarantee155x128))) (Segment.join (Segment.join guarantee155x144 guarantee155x160) guarantee155x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle156 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed156_0 : manifest 156 0xffbf7f3f1f 5 0 2100 0x1e30a8a849a10c28de1da00000000000000000000000000000168c97112cbf06607c01c000000000000000000000000000000eb8e80f77fcbf1f63f490000000000000000000000000000006baca1fef87216b35d390000000000000000000000000000002c4fce396ec96e1a8d3a :=
  (certify payment123)

theorem point156_32 : priced 156 32 482939 :=
  sampled (by decide) (by decide) sealed156_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point156_64 : priced 156 64 1173509 :=
  sampled (by decide) (by decide) sealed156_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point156_128 : priced 156 128 2567258 :=
  sampled (by decide) (by decide) sealed156_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point156_192 : priced 156 192 3932103 :=
  sampled (by decide) (by decide) sealed156_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point156_256 : priced 156 256 5264515 :=
  sampled (by decide) (by decide) sealed156_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath156 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee156x0 : Segment 156 0 32 :=
  Slab.segment_of (u:=0) (v₁:=482939) (by decide) (by decide) (start_price 156) point156_32 (by decide) (by decide +kernel) Slab.test156_0

theorem guarantee156x32 : Segment 156 32 64 :=
  Slab.segment_of (u:=482939) (v₁:=1173509) (by decide) (by decide) point156_32 point156_64 (by decide) (by decide +kernel) Slab.test156_32

theorem guarantee156x64 : Segment 156 64 128 :=
  Slab.segment_of (u:=1173509) (v₁:=2567258) (by decide) (by decide) point156_64 point156_128 (by decide) (by decide +kernel) Slab.test156_64

theorem guarantee156x128 : Segment 156 128 192 :=
  Slab.segment_of (u:=2567258) (v₁:=3932103) (by decide) (by decide) point156_128 point156_192 (by decide) (by decide +kernel) Slab.test156_128

theorem guarantee156x192 : Segment 156 192 256 :=
  Slab.segment_of (u:=3932103) (v₁:=5264515) (by decide) (by decide) point156_192 point156_256 (by decide) (by decide +kernel) Slab.test156_192

theorem sweep156 : Segment 156 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee156x0 guarantee156x32) (Segment.join guarantee156x64 guarantee156x128)) guarantee156x192)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle157 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed157_0 : manifest 157 0xffbf7f3f1f 5 0 2100 0x1c566f2b51f18ddb0fbec00000000000000000000000000000152a9f3afb6aa0b00860c000000000000000000000000000000dd36960df0324a74755e000000000000000000000000000000658d4d6f078bda1656e80000000000000000000000000000002a3e5a88fa26c827c644 :=
  (certify payment124)

theorem point157_32 : priced 157 32 465215 :=
  sampled (by decide) (by decide) sealed157_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point157_64 : priced 157 64 1117586 :=
  sampled (by decide) (by decide) sealed157_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point157_128 : priced 157 128 2457595 :=
  sampled (by decide) (by decide) sealed157_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point157_192 : priced 157 192 3762428 :=
  sampled (by decide) (by decide) sealed157_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point157_256 : priced 157 256 5037127 :=
  sampled (by decide) (by decide) sealed157_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath157 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee157x0 : Segment 157 0 32 :=
  Slab.segment_of (u:=0) (v₁:=465215) (by decide) (by decide) (start_price 157) point157_32 (by decide) (by decide +kernel) Slab.test157_0

theorem guarantee157x32 : Segment 157 32 64 :=
  Slab.segment_of (u:=465215) (v₁:=1117586) (by decide) (by decide) point157_32 point157_64 (by decide) (by decide +kernel) Slab.test157_32

theorem guarantee157x64 : Segment 157 64 128 :=
  Slab.segment_of (u:=1117586) (v₁:=2434174) (by decide) (by decide) point157_64 (point157_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test157_64

theorem guarantee157x128 : Segment 157 128 192 :=
  Slab.segment_of (u:=2457595) (v₁:=3762428) (by decide) (by decide) point157_128 point157_192 (by decide) (by decide +kernel) Slab.test157_128

theorem guarantee157x192 : Segment 157 192 256 :=
  Slab.segment_of (u:=3762428) (v₁:=5037127) (by decide) (by decide) point157_192 point157_256 (by decide) (by decide +kernel) Slab.test157_192

theorem sweep157 : Segment 157 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee157x0 guarantee157x32) (Segment.join guarantee157x64 guarantee157x128)) guarantee157x192)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle158 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed158_0 : manifest 158 0xffbf7f3f1f 5 0 2100 0x1a86b3567bd5ca660f9e60000000000000000000000000000013d0d649ad25f4e3596dd000000000000000000000000000000cf3be49d234d435129480000000000000000000000000000005f7d83cba1c91ab17ffd000000000000000000000000000000281d923091a99a778ac3 :=
  (certify payment125)

theorem point158_32 : priced 158 32 446743 :=
  sampled (by decide) (by decide) sealed158_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point158_64 : priced 158 64 1074116 :=
  sampled (by decide) (by decide) sealed158_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point158_128 : priced 158 128 2346565 :=
  sampled (by decide) (by decide) sealed158_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point158_192 : priced 158 192 3590067 :=
  sampled (by decide) (by decide) sealed158_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point158_256 : priced 158 256 4805806 :=
  sampled (by decide) (by decide) sealed158_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath158 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee158x0 : Segment 158 0 32 :=
  Slab.segment_of (u:=0) (v₁:=446743) (by decide) (by decide) (start_price 158) point158_32 (by decide) (by decide +kernel) Slab.test158_0

theorem guarantee158x32 : Segment 158 32 64 :=
  Slab.segment_of (u:=446743) (v₁:=1061648) (by decide) (by decide) point158_32 (point158_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test158_32

theorem guarantee158x64 : Segment 158 64 128 :=
  Slab.segment_of (u:=1074116) (v₁:=2330118) (by decide) (by decide) point158_64 (point158_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test158_64

theorem guarantee158x128 : Segment 158 128 192 :=
  Slab.segment_of (u:=2346565) (v₁:=3590067) (by decide) (by decide) point158_128 point158_192 (by decide) (by decide +kernel) Slab.test158_128

theorem guarantee158x192 : Segment 158 192 256 :=
  Slab.segment_of (u:=3590067) (v₁:=4805806) (by decide) (by decide) point158_192 point158_256 (by decide) (by decide +kernel) Slab.test158_192

theorem sweep158 : Segment 158 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee158x0 guarantee158x32) (Segment.join guarantee158x64 guarantee158x128)) guarantee158x192)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle159 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed159_0 : manifest 159 0xffbf7f3f1f 5 0 2100 0x18c1f35bfc482c5dcad7a00000000000000000000000000000127f41ae61b02ae2a2b1f000000000000000000000000000000c19618d9da4c5c094abc000000000000000000000000000000598afb62f93075a4735300000000000000000000000000000025f97ebf8b62b69d51eb :=
  (certify payment126)

theorem point159_32 : priced 159 32 428446 :=
  sampled (by decide) (by decide) sealed159_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point159_64 : priced 159 64 1031414 :=
  sampled (by decide) (by decide) sealed159_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point159_128 : priced 159 128 2233914 :=
  sampled (by decide) (by decide) sealed159_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point159_192 : priced 159 192 3415193 :=
  sampled (by decide) (by decide) sealed159_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point159_256 : priced 159 256 4562179 :=
  sampled (by decide) (by decide) sealed159_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath159 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee159x0 : Segment 159 0 32 :=
  Slab.segment_of (u:=0) (v₁:=428446) (by decide) (by decide) (start_price 159) point159_32 (by decide) (by decide +kernel) Slab.test159_0

theorem guarantee159x32 : Segment 159 32 64 :=
  Slab.segment_of (u:=428446) (v₁:=1007968) (by decide) (by decide) point159_32 (point159_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test159_32

theorem guarantee159x64 : Segment 159 64 128 :=
  Slab.segment_of (u:=1031414) (v₁:=2229640) (by decide) (by decide) point159_64 (point159_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test159_64

theorem guarantee159x128 : Segment 159 128 192 :=
  Slab.segment_of (u:=2233914) (v₁:=3415193) (by decide) (by decide) point159_128 point159_192 (by decide) (by decide +kernel) Slab.test159_128

theorem guarantee159x192 : Segment 159 192 256 :=
  Slab.segment_of (u:=3408552) (v₁:=4562179) (by decide) (by decide) (point159_192.smaller (by decide)) point159_256 (by decide) (by decide +kernel) Slab.test159_192

theorem sweep159 : Segment 159 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee159x0 guarantee159x32) (Segment.join guarantee159x64 guarantee159x128)) guarantee159x192)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle160 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed160_0 : manifest 160 0xffdfbf9f7f5f3f1f 8 0 2100 0x16eb0d2c085164455f2200000000000000000000000000000014099500e0408c1320f7300000000000000000000000000000111ffdbe506708df3d707000000000000000000000000000000e2e7e550e721f7173bac000000000000000000000000000000b359cd4e43df3d77cc1a00000000000000000000000000000083688b88d5cf19dd12390000000000000000000000000000005343d65d7ce7584cfa2600000000000000000000000000000023a5bd24a4c28321468a :=
  (certify payment127)

theorem point160_32 : priced 160 32 410593 :=
  sampled (by decide) (by decide) sealed160_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_64 : priced 160 64 956895 :=
  sampled (by decide) (by decide) sealed160_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_96 : priced 160 96 1530268 :=
  sampled (by decide) (by decide) sealed160_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_128 : priced 160 128 2100115 :=
  sampled (by decide) (by decide) sealed160_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_160 : priced 160 160 2668124 :=
  sampled (by decide) (by decide) sealed160_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_192 : priced 160 192 3221885 :=
  sampled (by decide) (by decide) sealed160_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_224 : priced 160 224 3769835 :=
  sampled (by decide) (by decide) sealed160_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_256 : priced 160 256 4311816 :=
  sampled (by decide) (by decide) sealed160_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath160 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee160x0 : Segment 160 0 32 :=
  Slab.segment_of (u:=0) (v₁:=410593) (by decide) (by decide) (start_price 160) point160_32 (by decide) (by decide +kernel) Slab.test160_0

theorem guarantee160x32 : Segment 160 32 64 :=
  Slab.segment_of (u:=410593) (v₁:=956895) (by decide) (by decide) point160_32 point160_64 (by decide) (by decide +kernel) Slab.test160_32

theorem guarantee160x64 : Segment 160 64 96 :=
  Slab.segment_of (u:=956895) (v₁:=1509498) (by decide) (by decide) point160_64 (point160_96.smaller (by decide)) (by decide) (by decide +kernel) Slab.test160_64

theorem guarantee160x96 : Segment 160 96 128 :=
  Slab.segment_of (u:=1530268) (v₁:=2088275) (by decide) (by decide) point160_96 (point160_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test160_96

theorem guarantee160x128 : Segment 160 128 160 :=
  Slab.segment_of (u:=2100115) (v₁:=2656772) (by decide) (by decide) point160_128 (point160_160.smaller (by decide)) (by decide) (by decide +kernel) Slab.test160_128

theorem guarantee160x160 : Segment 160 160 192 :=
  Slab.segment_of (u:=2668124) (v₁:=3221885) (by decide) (by decide) point160_160 point160_192 (by decide) (by decide +kernel) Slab.test160_160

theorem guarantee160x192 : Segment 160 192 224 :=
  Slab.segment_of (u:=3221885) (v₁:=3769835) (by decide) (by decide) point160_192 point160_224 (by decide) (by decide +kernel) Slab.test160_192

theorem guarantee160x224 : Segment 160 224 256 :=
  Slab.segment_of (u:=3769835) (v₁:=4311816) (by decide) (by decide) point160_224 point160_256 (by decide) (by decide +kernel) Slab.test160_224

theorem sweep160 : Segment 160 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee160x0 guarantee160x32) (Segment.join guarantee160x64 guarantee160x96)) (Segment.join (Segment.join guarantee160x128 guarantee160x160) (Segment.join guarantee160x192 guarantee160x224)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle161 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed161_0 : manifest 161 0xffdfbf9f7f5f3f1f 8 0 2100 0x15522023e8cc285c9f3dc0000000000000000000000000000012a427b4e99d72b74b136000000000000000000000000000000feed4c0fbd0cdb47ff7f000000000000000000000000000000d325f95e02128d5b7836000000000000000000000000000000a6f50fa9545b0ac4bdfc0000000000000000000000000000007a6da03909d4123dd2ae0000000000000000000000000000004dbde61da56a70baa747000000000000000000000000000000218cf4075b1e8e026fa3 :=
  (join (certify payment128) (certify payment129))

theorem point161_32 : priced 161 32 392313 :=
  sampled (by decide) (by decide) sealed161_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_64 : priced 161 64 906449 :=
  sampled (by decide) (by decide) sealed161_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_96 : priced 161 96 1456409 :=
  sampled (by decide) (by decide) sealed161_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_128 : priced 161 128 1994007 :=
  sampled (by decide) (by decide) sealed161_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_160 : priced 161 160 2529680 :=
  sampled (by decide) (by decide) sealed161_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_192 : priced 161 192 3054174 :=
  sampled (by decide) (by decide) sealed161_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_224 : priced 161 224 3573325 :=
  sampled (by decide) (by decide) sealed161_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_256 : priced 161 256 4086971 :=
  sampled (by decide) (by decide) sealed161_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath161 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee161x0 : Segment 161 0 32 :=
  Slab.segment_of (u:=0) (v₁:=392313) (by decide) (by decide) (start_price 161) point161_32 (by decide) (by decide +kernel) Slab.test161_0

theorem guarantee161x32 : Segment 161 32 64 :=
  Slab.segment_of (u:=392313) (v₁:=906449) (by decide) (by decide) point161_32 point161_64 (by decide) (by decide +kernel) Slab.test161_32

theorem guarantee161x64 : Segment 161 64 96 :=
  Slab.segment_of (u:=906449) (v₁:=1426281) (by decide) (by decide) point161_64 (point161_96.smaller (by decide)) (by decide) (by decide +kernel) Slab.test161_64

theorem guarantee161x96 : Segment 161 96 128 :=
  Slab.segment_of (u:=1456409) (v₁:=1985885) (by decide) (by decide) point161_96 (point161_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test161_96

theorem guarantee161x128 : Segment 161 128 160 :=
  Slab.segment_of (u:=1994007) (v₁:=2521758) (by decide) (by decide) point161_128 (point161_160.smaller (by decide)) (by decide) (by decide +kernel) Slab.test161_128

theorem guarantee161x160 : Segment 161 160 192 :=
  Slab.segment_of (u:=2529680) (v₁:=3054174) (by decide) (by decide) point161_160 point161_192 (by decide) (by decide +kernel) Slab.test161_160

theorem guarantee161x192 : Segment 161 192 224 :=
  Slab.segment_of (u:=3050892) (v₁:=3569484) (by decide) (by decide) (point161_192.smaller (by decide)) (point161_224.smaller (by decide)) (by decide) (by decide +kernel) Slab.test161_192

theorem guarantee161x224 : Segment 161 224 256 :=
  Slab.segment_of (u:=3573325) (v₁:=4086971) (by decide) (by decide) point161_224 point161_256 (by decide) (by decide +kernel) Slab.test161_224

theorem sweep161 : Segment 161 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee161x0 guarantee161x32) (Segment.join guarantee161x64 guarantee161x96)) (Segment.join (Segment.join guarantee161x128 guarantee161x160) (Segment.join guarantee161x192 guarantee161x224)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle162 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed162_0 : manifest 162 0xefdf 2 0 2100 0x128c45ddfa9ad9d30f38e00000000000000000000000000000114d2675649bee30cc22e :=
  (join (join (join (certify payment130) (certify payment131)) (join (certify payment132) (certify payment133))) (join (certify payment134) (certify payment135)))

theorem point162_224 : priced 162 224 3378671 :=
  sampled (by decide) (by decide) sealed162_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_240 : priced 162 240 3622106 :=
  sampled (by decide) (by decide) sealed162_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed162_1 : manifest 162 0xffcfbfaf9f8f7f5f3f1f 10 0 2100 0x13c611193d8d2b537f53e00000000000000000000000000000100966bdf411ac5abc0c7000000000000000000000000000000ec7339222e3aa93cd3c7000000000000000000000000000000d83640dc0f330d4b888d000000000000000000000000000000c3e05765aa5ba41570ed000000000000000000000000000000af72bb76e2f3aebf576a0000000000000000000000000000009aef4409d03e947934ff00000000000000000000000000000071b300ae7bd8c7cd07010000000000000000000000000000004858611c354e6c9275ac0000000000000000000000000000001f75d8b324310782601d :=
  (join (join (certify payment136) (certify payment137)) (certify payment138))

theorem point162_32 : priced 162 32 374181 :=
  sampled (by decide) (by decide) sealed162_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_64 : priced 162 64 869733 :=
  sampled (by decide) (by decide) sealed162_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_96 : priced 162 96 1382703 :=
  sampled (by decide) (by decide) sealed162_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_128 : priced 162 128 1884080 :=
  sampled (by decide) (by decide) sealed162_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_144 : priced 162 144 2137923 :=
  sampled (by decide) (by decide) sealed162_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_160 : priced 162 160 2389619 :=
  sampled (by decide) (by decide) sealed162_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_176 : priced 162 176 2637703 :=
  sampled (by decide) (by decide) sealed162_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_192 : priced 162 192 2885924 :=
  sampled (by decide) (by decide) sealed162_1 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_208 : priced 162 208 3131706 :=
  sampled (by decide) (by decide) sealed162_1 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_256 : priced 162 256 3861476 :=
  sampled (by decide) (by decide) sealed162_1 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath162 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee162x0 : Segment 162 0 32 :=
  Slab.segment_of (u:=0) (v₁:=374181) (by decide) (by decide) (start_price 162) point162_32 (by decide) (by decide +kernel) Slab.test162_0

theorem guarantee162x32 : Segment 162 32 64 :=
  Slab.segment_of (u:=374181) (v₁:=857771) (by decide) (by decide) point162_32 (point162_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test162_32

theorem guarantee162x64 : Segment 162 64 96 :=
  Slab.segment_of (u:=869733) (v₁:=1366170) (by decide) (by decide) point162_64 (point162_96.smaller (by decide)) (by decide) (by decide +kernel) Slab.test162_64

theorem guarantee162x96 : Segment 162 96 128 :=
  Slab.segment_of (u:=1382703) (v₁:=1884080) (by decide) (by decide) point162_96 point162_128 (by decide) (by decide +kernel) Slab.test162_96

theorem guarantee162x128 : Segment 162 128 144 :=
  Slab.segment_of (u:=1884080) (v₁:=2133502) (by decide) (by decide) point162_128 (point162_144.smaller (by decide)) (by decide) (by decide +kernel) Slab.test162_128

theorem guarantee162x144 : Segment 162 144 160 :=
  Slab.segment_of (u:=2137923) (v₁:=2386838) (by decide) (by decide) point162_144 (point162_160.smaller (by decide)) (by decide) (by decide +kernel) Slab.test162_144

theorem guarantee162x160 : Segment 162 160 176 :=
  Slab.segment_of (u:=2389619) (v₁:=2637703) (by decide) (by decide) point162_160 point162_176 (by decide) (by decide +kernel) Slab.test162_160

theorem guarantee162x176 : Segment 162 176 192 :=
  Slab.segment_of (u:=2637703) (v₁:=2884598) (by decide) (by decide) point162_176 (point162_192.smaller (by decide)) (by decide) (by decide +kernel) Slab.test162_176

theorem guarantee162x192 : Segment 162 192 208 :=
  Slab.segment_of (u:=2885924) (v₁:=3131706) (by decide) (by decide) point162_192 point162_208 (by decide) (by decide +kernel) Slab.test162_192

theorem guarantee162x208 : Segment 162 208 224 :=
  Slab.segment_of (u:=3131706) (v₁:=3376235) (by decide) (by decide) point162_208 (point162_224.smaller (by decide)) (by decide) (by decide +kernel) Slab.test162_208

theorem guarantee162x224 : Segment 162 224 240 :=
  Slab.segment_of (u:=3378671) (v₁:=3622106) (by decide) (by decide) point162_224 point162_240 (by decide) (by decide +kernel) Slab.test162_224

theorem guarantee162x240 : Segment 162 240 256 :=
  Slab.segment_of (u:=3619494) (v₁:=3861476) (by decide) (by decide) (point162_240.smaller (by decide)) point162_256 (by decide) (by decide +kernel) Slab.test162_240

theorem sweep162 : Segment 162 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee162x0 guarantee162x32) (Segment.join guarantee162x64 guarantee162x96)) (Segment.join (Segment.join guarantee162x128 guarantee162x144) (Segment.join guarantee162x160 guarantee162x176))) (Segment.join (Segment.join guarantee162x192 guarantee162x208) (Segment.join guarantee162x224 guarantee162x240)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle163 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed163_0 : manifest 163 0xefebe7dfdbd9d7d5d4d3d2d1cecdcccbcac9c8c7c6c5c4c3c1bfbdbbafad 30 0 2100 0x113045e872d21bb5c8dd90000000000000000000000000000010e67ec3c50342946d48500000000000000000000000000000109c9f5d4081e0c53f82c00000000000000000000000000000100897f0a0a4055586ddf000000000000000000000000000000fbe7002da6b939ece5f9000000000000000000000000000000f995304932f79dca7d07000000000000000000000000000000f74300441daf0b179ac4000000000000000000000000000000f4f0704472cd1159eead000000000000000000000000000000f3c704534f413b23f2ed000000000000000000000000000000f29d8073163dc071bd0a000000000000000000000000000000f173e4a95acfb6742d56000000000000000000000000000000f04a30fbe1401a5e8c90000000000000000000000000000000eccc86d9a1ffb05b950c000000000000000000000000000000eba273dad667ce4cd889000000000000000000000000000000ea78491827e14eda72b8000000000000000000000000000000e94e06989793a903610e000000000000000000000000000000e823ac635f3f7ebe3565000000000000000000000000000000e6f93a7ff263c69760ff000000000000000000000000000000e5ceb0f5ff69603f37df000000000000000000000000000000e4a40fcd70d53e194db4000000000000000000000000000000e379570e6e814f2b3293000000000000000000000000000000e24e86c15edc562182f7000000000000000000000000000000e1239eeee830db883ae5000000000000000000000000000000dff89f9ff1f36ac6fb41000000000000000000000000000000dda25ab17270e6212e0f000000000000000000000000000000db4bb84266bc79ae3c36000000000000000000000000000000d8f4b8a3c07d58b98c86000000000000000000000000000000d69d5c2b0bdce5e365a1000000000000000000000000000000c889a8a0fc5c6e920828000000000000000000000000000000c62fcd3ae01540c1df24 :=
  (join (join (join (join (join (join (certify payment1) (certify payment2)) (join (certify payment3) (certify payment4))) (join (join (certify payment5) (certify payment6)) (join (certify payment7) (certify payment8)))) (join (join (join (certify payment9) (certify payment10)) (join (certify payment11) (certify payment12))) (join (join (certify payment13) (certify payment14)) (join (certify payment15) (certify payment16))))) (join (join (join (join (certify payment17) (certify payment18)) (join (certify payment19) (certify payment20))) (join (join (certify payment21) (certify payment22)) (join (certify payment23) (certify payment24)))) (join (join (join (certify payment25) (certify payment26)) (join (certify payment27) (certify payment28))) (join (join (certify payment29) (certify payment30)) (join (certify payment31) (certify payment32)))))) (join (join (join (join (join (certify payment33) (certify payment34)) (join (certify payment35) (certify payment36))) (join (join (certify payment37) (certify payment38)) (join (certify payment39) (certify payment40)))) (join (join (join (certify payment41) (certify payment42)) (join (certify payment43) (certify payment44))) (join (join (certify payment45) (certify payment46)) (join (certify payment47) (certify payment48))))) (join (join (join (certify payment49) (certify payment50)) (join (certify payment51) (certify payment52))) (join (join (certify payment53) (certify payment54)) (join (certify payment55) (certify payment56))))))

theorem point163_174 : priced 163 174 2463952 :=
  sampled (by decide) (by decide) sealed163_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_176 : priced 163 176 2493181 :=
  sampled (by decide) (by decide) sealed163_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_188 : priced 163 188 2668192 :=
  sampled (by decide) (by decide) sealed163_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_190 : priced 163 190 2697334 :=
  sampled (by decide) (by decide) sealed163_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_192 : priced 163 192 2726424 :=
  sampled (by decide) (by decide) sealed163_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_194 : priced 163 194 2755497 :=
  sampled (by decide) (by decide) sealed163_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_196 : priced 163 196 2784552 :=
  sampled (by decide) (by decide) sealed163_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_197 : priced 163 197 2799073 :=
  sampled (by decide) (by decide) sealed163_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_198 : priced 163 198 2813589 :=
  sampled (by decide) (by decide) sealed163_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_199 : priced 163 199 2828101 :=
  sampled (by decide) (by decide) sealed163_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_200 : priced 163 200 2842608 :=
  sampled (by decide) (by decide) sealed163_0 (i:=10) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_201 : priced 163 201 2857111 :=
  sampled (by decide) (by decide) sealed163_0 (i:=11) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_202 : priced 163 202 2871610 :=
  sampled (by decide) (by decide) sealed163_0 (i:=12) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_203 : priced 163 203 2886104 :=
  sampled (by decide) (by decide) sealed163_0 (i:=13) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_204 : priced 163 204 2900593 :=
  sampled (by decide) (by decide) sealed163_0 (i:=14) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_205 : priced 163 205 2915078 :=
  sampled (by decide) (by decide) sealed163_0 (i:=15) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_206 : priced 163 206 2929559 :=
  sampled (by decide) (by decide) sealed163_0 (i:=16) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_207 : priced 163 207 2944035 :=
  sampled (by decide) (by decide) sealed163_0 (i:=17) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_210 : priced 163 210 2987435 :=
  sampled (by decide) (by decide) sealed163_0 (i:=18) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_211 : priced 163 211 3001893 :=
  sampled (by decide) (by decide) sealed163_0 (i:=19) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_212 : priced 163 212 3016347 :=
  sampled (by decide) (by decide) sealed163_0 (i:=20) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_213 : priced 163 213 3030796 :=
  sampled (by decide) (by decide) sealed163_0 (i:=21) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_214 : priced 163 214 3045240 :=
  sampled (by decide) (by decide) sealed163_0 (i:=22) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_216 : priced 163 216 3074115 :=
  sampled (by decide) (by decide) sealed163_0 (i:=23) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_218 : priced 163 218 3102971 :=
  sampled (by decide) (by decide) sealed163_0 (i:=24) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_220 : priced 163 220 3131810 :=
  sampled (by decide) (by decide) sealed163_0 (i:=25) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_224 : priced 163 224 3189432 :=
  sampled (by decide) (by decide) sealed163_0 (i:=26) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_232 : priced 163 232 3304456 :=
  sampled (by decide) (by decide) sealed163_0 (i:=27) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_236 : priced 163 236 3361858 :=
  sampled (by decide) (by decide) sealed163_0 (i:=28) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_240 : priced 163 240 3419144 :=
  sampled (by decide) (by decide) sealed163_0 (i:=29) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed163_1 : manifest 163 0xf7f3e3b9b7b3aba79f8f7f6f 12 0 2100 0x11c36478b9f9e53f7a5fb000000000000000000000000000001179ce8c1c71374bdc544000000000000000000000000000001052840c7dc8cb89f58c2000000000000000000000000000000d443d36fd9de5e17d7f4000000000000000000000000000000d1ebc37e8f6268fc2c7f000000000000000000000000000000cd3a90d58aaaed9110bf000000000000000000000000000000c3d3ecccd593da8a9214000000000000000000000000000000bf1e835f827ac9e943e1000000000000000000000000000000b5af98ce417be92cfb3c000000000000000000000000000000a2c206c80ec042cdd1370000000000000000000000000000008fc10e3023d4d9bc22260000000000000000000000000000007caf5d345e65aa227590 :=
  (join (join (join (join (certify payment57) (certify payment58)) (join (certify payment59) (certify payment60))) (join (join (certify payment61) (certify payment62)) (join (certify payment63) (certify payment64)))) (join (join (certify payment65) (certify payment66)) (certify payment67)))

theorem point163_112 : priced 163 112 1546607 :=
  sampled (by decide) (by decide) sealed163_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_128 : priced 163 128 1785089 :=
  sampled (by decide) (by decide) sealed163_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_144 : priced 163 144 2023452 :=
  sampled (by decide) (by decide) sealed163_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_160 : priced 163 160 2258771 :=
  sampled (by decide) (by decide) sealed163_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_168 : priced 163 168 2375733 :=
  sampled (by decide) (by decide) sealed163_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_172 : priced 163 172 2434656 :=
  sampled (by decide) (by decide) sealed163_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_180 : priced 163 180 2551534 :=
  sampled (by decide) (by decide) sealed163_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_184 : priced 163 184 2609870 :=
  sampled (by decide) (by decide) sealed163_1 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_186 : priced 163 186 2639012 :=
  sampled (by decide) (by decide) sealed163_1 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_228 : priced 163 228 3246873 :=
  sampled (by decide) (by decide) sealed163_1 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_244 : priced 163 244 3476325 :=
  sampled (by decide) (by decide) sealed163_1 (i:=10) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_248 : priced 163 248 3533504 :=
  sampled (by decide) (by decide) sealed163_1 (i:=11) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed163_2 : manifest 163 0x5f3f1f 3 0 2100 0x68a4f248b1f339d3612000000000000000000000000000000042b780540ade52e7761e0000000000000000000000000000001d3b71f17d4a030f235c :=
  (certify payment68)

theorem point163_32 : priced 163 32 356651 :=
  sampled (by decide) (by decide) sealed163_2 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_64 : priced 163 64 829465 :=
  sampled (by decide) (by decide) sealed163_2 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_96 : priced 163 96 1301004 :=
  sampled (by decide) (by decide) sealed163_2 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitPathCurveActive -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
open Local Local.Table Local.Route
set_option maxHeartbeats 1100000
set_option Elab.async false

private theorem c98_1065_sum171 : Hot.block 171 63 0 2100 = 0x9d7d944cad8c52a81ed600000000000000000000000000000024a86490e1a7ae8d0d7500000000000000000000000000000024064d26ec8d2f114f63 :=
  Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.block171_0) Hot.block171_1) Hot.block171_2) Hot.block171_3) Hot.block171_4) Hot.block171_5) Hot.block171_6) Hot.block171_7) Hot.block171_8) Hot.block171_9) Hot.block171_10) Hot.block171_11) Hot.block171_12) Hot.block171_13

private def c98_1065_tri171 := Hot.exact_points (x:=517116) (y:=526205) (z:=2260701) (by decide) (by decide) (by decide) c98_1065_sum171 (by decide +kernel)

theorem point171_63 : ordinateRow (tableList 171) 63 = 517116 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri171.1

theorem point171_64 : ordinateRow (tableList 171) 64 = 526205 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri171.2.1

theorem point171_256 : ordinateRow (tableList 171) 256 = 2260701 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri171.2.2

private theorem c98_1065_sum164 : Hot.block 164 149 0 2100 = 0x10fc9d5ca2d1a45541cd60000000000000000000000000000009d6624dcc16473ca8dd20000000000000000000000000000009c4d9fc2448ea33ee2cb :=
  Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.block164_0) Hot.block164_1) Hot.block164_2) Hot.block164_3) Hot.block164_4) Hot.block164_5) Hot.block164_6) Hot.block164_7) Hot.block164_8) Hot.block164_9) Hot.block164_10) Hot.block164_11) Hot.block164_12) Hot.block164_13

private def c98_1065_tri164 := Hot.exact_points (x:=1979246) (y:=1993122) (z:=3441620) (by decide) (by decide) (by decide) c98_1065_sum164 (by decide +kernel)

theorem point164_149 : ordinateRow (tableList 164) 149 = 1979246 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri164.1

theorem point164_150 : ordinateRow (tableList 164) 150 = 1993122 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri164.2.1

theorem point164_256 : ordinateRow (tableList 164) 256 = 3441620 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri164.2.2

private theorem c98_1065_sum163 : Hot.block 163 208 0 2100 = 0x12566f75f15bdfbe9bf8a000000000000000000000000000000ef206570a01044ab5fd8000000000000000000000000000000edf6820dc0fbc17f7ece :=
  Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.block163_0) Hot.block163_1) Hot.block163_2) Hot.block163_3) Hot.block163_4) Hot.block163_5) Hot.block163_6) Hot.block163_7) Hot.block163_8) Hot.block163_9) Hot.block163_10) Hot.block163_11) Hot.block163_12) Hot.block163_13

private def c98_1065_tri163 := Hot.exact_points (x:=2958506) (y:=2972973) (z:=3647763) (by decide) (by decide) (by decide) c98_1065_sum163 (by decide +kernel)

theorem point163_208 : ordinateRow (tableList 163) 208 = 2958506 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri163.1

theorem point163_209 : ordinateRow (tableList 163) 209 = 2972973 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri163.2.1

theorem point163_256 : ordinateRow (tableList 163) 256 = 3647763 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri163.2.2

private theorem c98_1065_sum167 : Hot.block 167 95 0 2100 = 0xd79255debe827a67143a0000000000000000000000000000004dd87db535e6023b34190000000000000000000000000000004cf899db1b9741a35614 :=
  Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.block167_0) Hot.block167_1) Hot.block167_2) Hot.block167_3) Hot.block167_4) Hot.block167_5) Hot.block167_6) Hot.block167_7) Hot.block167_8) Hot.block167_9) Hot.block167_10) Hot.block167_11) Hot.block167_12) Hot.block167_13

private def c98_1065_tri167 := Hot.exact_points (x:=1029147) (y:=1040840) (z:=2882314) (by decide) (by decide) (by decide) c98_1065_sum167 (by decide +kernel)

theorem point167_95 : ordinateRow (tableList 167) 95 = 1029147 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri167.1

theorem point167_96 : ordinateRow (tableList 167) 96 = 1040840 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri167.2.1

theorem point167_256 : ordinateRow (tableList 167) 256 = 2882314 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri167.2.2

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14ChainPolarPath163 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem point163_208 : priced 163 208 2958506 := by
  rw [priced,Curve.point163_208]
  norm_num

theorem point163_209 : priced 163 209 2972973 := by
  rw [priced,Curve.point163_209]
  norm_num

theorem point163_256 : priced 163 256 3647641 := by
  rw [priced,Curve.point163_256]
  norm_num

theorem guarantee163x0 : Segment 163 0 32 :=
  Slab.segment_of (u:=0) (v₁:=356651) (by decide) (by decide) (start_price 163) point163_32 (by decide) (by decide +kernel) Slab.test163_0

theorem guarantee163x32 : Segment 163 32 64 :=
  Slab.segment_of (u:=356651) (v₁:=811859) (by decide) (by decide) point163_32 (point163_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_32

theorem guarantee163x64 : Segment 163 64 96 :=
  Slab.segment_of (u:=829465) (v₁:=1301004) (by decide) (by decide) point163_64 point163_96 (by decide) (by decide +kernel) Slab.test163_64

theorem guarantee163x96 : Segment 163 96 112 :=
  Slab.segment_of (u:=1301004) (v₁:=1536539) (by decide) (by decide) point163_96 (point163_112.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_96

theorem guarantee163x112 : Segment 163 112 128 :=
  Slab.segment_of (u:=1546607) (v₁:=1783123) (by decide) (by decide) point163_112 (point163_128.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_112

theorem guarantee163x128 : Segment 163 128 144 :=
  Slab.segment_of (u:=1785089) (v₁:=2021064) (by decide) (by decide) point163_128 (point163_144.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_128

theorem guarantee163x144 : Segment 163 144 160 :=
  Slab.segment_of (u:=2023452) (v₁:=2258771) (by decide) (by decide) point163_144 point163_160 (by decide) (by decide +kernel) Slab.test163_144

theorem guarantee163x160 : Segment 163 160 168 :=
  Slab.segment_of (u:=2258022) (v₁:=2375259) (by decide) (by decide) (point163_160.smaller (by decide)) (point163_168.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_160

theorem guarantee163x168 : Segment 163 168 172 :=
  Slab.segment_of (u:=2375733) (v₁:=2434265) (by decide) (by decide) point163_168 (point163_172.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_168

theorem guarantee163x172 : Segment 163 172 174 :=
  Slab.segment_of (u:=2434656) (v₁:=2463901) (by decide) (by decide) point163_172 (point163_174.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_172

theorem guarantee163x174 : Segment 163 174 176 :=
  Slab.segment_of (u:=2463952) (v₁:=2493181) (by decide) (by decide) point163_174 point163_176 (by decide) (by decide +kernel) Slab.test163_174

theorem guarantee163x176 : Segment 163 176 180 :=
  Slab.segment_of (u:=2492966) (v₁:=2551368) (by decide) (by decide) (point163_176.smaller (by decide)) (point163_180.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_176

theorem guarantee163x180 : Segment 163 180 184 :=
  Slab.segment_of (u:=2551534) (v₁:=2609870) (by decide) (by decide) point163_180 point163_184 (by decide) (by decide +kernel) Slab.test163_180

theorem guarantee163x184 : Segment 163 184 186 :=
  Slab.segment_of (u:=2609870) (v₁:=2639012) (by decide) (by decide) point163_184 point163_186 (by decide) (by decide +kernel) Slab.test163_184

theorem guarantee163x186 : Segment 163 186 188 :=
  Slab.segment_of (u:=2639012) (v₁:=2668137) (by decide) (by decide) point163_186 (point163_188.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_186

theorem guarantee163x188 : Segment 163 188 190 :=
  Slab.segment_of (u:=2668192) (v₁:=2697300) (by decide) (by decide) point163_188 (point163_190.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_188

theorem guarantee163x190 : Segment 163 190 192 :=
  Slab.segment_of (u:=2697334) (v₁:=2726424) (by decide) (by decide) point163_190 point163_192 (by decide) (by decide +kernel) Slab.test163_190

theorem guarantee163x192 : Segment 163 192 194 :=
  Slab.segment_of (u:=2726424) (v₁:=2755497) (by decide) (by decide) point163_192 point163_194 (by decide) (by decide +kernel) Slab.test163_192

theorem guarantee163x194 : Segment 163 194 196 :=
  Slab.segment_of (u:=2755497) (v₁:=2784552) (by decide) (by decide) point163_194 point163_196 (by decide) (by decide +kernel) Slab.test163_194

theorem guarantee163x196 : Segment 163 196 197 :=
  Slab.segment_of (u:=2784552) (v₁:=2799073) (by decide) (by decide) point163_196 point163_197 (by decide) (by decide +kernel) Slab.test163_196

theorem guarantee163x197 : Segment 163 197 198 :=
  Slab.segment_of (u:=2799073) (v₁:=2813589) (by decide) (by decide) point163_197 point163_198 (by decide) (by decide +kernel) Slab.test163_197

theorem guarantee163x198 : Segment 163 198 199 :=
  Slab.segment_of (u:=2813589) (v₁:=2828101) (by decide) (by decide) point163_198 point163_199 (by decide) (by decide +kernel) Slab.test163_198

theorem guarantee163x199 : Segment 163 199 200 :=
  Slab.segment_of (u:=2828101) (v₁:=2842608) (by decide) (by decide) point163_199 point163_200 (by decide) (by decide +kernel) Slab.test163_199

theorem guarantee163x200 : Segment 163 200 201 :=
  Slab.segment_of (u:=2842608) (v₁:=2857111) (by decide) (by decide) point163_200 point163_201 (by decide) (by decide +kernel) Slab.test163_200

theorem guarantee163x201 : Segment 163 201 202 :=
  Slab.segment_of (u:=2857111) (v₁:=2871610) (by decide) (by decide) point163_201 point163_202 (by decide) (by decide +kernel) Slab.test163_201

theorem guarantee163x202 : Segment 163 202 203 :=
  Slab.segment_of (u:=2871610) (v₁:=2886104) (by decide) (by decide) point163_202 point163_203 (by decide) (by decide +kernel) Slab.test163_202

theorem guarantee163x203 : Segment 163 203 204 :=
  Slab.segment_of (u:=2886104) (v₁:=2900593) (by decide) (by decide) point163_203 point163_204 (by decide) (by decide +kernel) Slab.test163_203

theorem guarantee163x204 : Segment 163 204 205 :=
  Slab.segment_of (u:=2900593) (v₁:=2915078) (by decide) (by decide) point163_204 point163_205 (by decide) (by decide +kernel) Slab.test163_204

theorem guarantee163x205 : Segment 163 205 206 :=
  Slab.segment_of (u:=2915078) (v₁:=2929559) (by decide) (by decide) point163_205 point163_206 (by decide) (by decide +kernel) Slab.test163_205

theorem guarantee163x206 : Segment 163 206 207 :=
  secured (by decide) (by decide) point163_206 point163_207 (by decide) Slab.Tight.band163_206_0 Slab.Tight.band163_206_1

theorem guarantee163x207 : Segment 163 207 208 :=
  Slab.segment_of (u:=2944035) (v₁:=2958506) (by decide) (by decide) point163_207 point163_208 (by decide) (by decide +kernel) Slab.test163_207

theorem guarantee163x208 : Segment 163 208 209 :=
  secured (by decide) (by decide) point163_208 point163_209 (by decide) Slab.Tight.band163_208_0 Slab.Tight.band163_208_1

theorem guarantee163x209 : Segment 163 209 210 :=
  Slab.segment_of (u:=2972973) (v₁:=2987435) (by decide) (by decide) point163_209 point163_210 (by decide) (by decide +kernel) Slab.test163_209

theorem guarantee163x210 : Segment 163 210 211 :=
  Slab.segment_of (u:=2987435) (v₁:=3001893) (by decide) (by decide) point163_210 point163_211 (by decide) (by decide +kernel) Slab.test163_210

theorem guarantee163x211 : Segment 163 211 212 :=
  Slab.segment_of (u:=3001893) (v₁:=3016347) (by decide) (by decide) point163_211 point163_212 (by decide) (by decide +kernel) Slab.test163_211

theorem guarantee163x212 : Segment 163 212 213 :=
  Slab.segment_of (u:=3016347) (v₁:=3030796) (by decide) (by decide) point163_212 point163_213 (by decide) (by decide +kernel) Slab.test163_212

theorem guarantee163x213 : Segment 163 213 214 :=
  Slab.segment_of (u:=3030796) (v₁:=3045240) (by decide) (by decide) point163_213 point163_214 (by decide) (by decide +kernel) Slab.test163_213

theorem guarantee163x214 : Segment 163 214 216 :=
  Slab.segment_of (u:=3045240) (v₁:=3074115) (by decide) (by decide) point163_214 point163_216 (by decide) (by decide +kernel) Slab.test163_214

theorem guarantee163x216 : Segment 163 216 218 :=
  Slab.segment_of (u:=3074115) (v₁:=3102971) (by decide) (by decide) point163_216 point163_218 (by decide) (by decide +kernel) Slab.test163_216

theorem guarantee163x218 : Segment 163 218 220 :=
  Slab.segment_of (u:=3102932) (v₁:=3131770) (by decide) (by decide) (point163_218.smaller (by decide)) (point163_220.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_218

theorem guarantee163x220 : Segment 163 220 224 :=
  Slab.segment_of (u:=3131810) (v₁:=3189432) (by decide) (by decide) point163_220 point163_224 (by decide) (by decide +kernel) Slab.test163_220

theorem guarantee163x224 : Segment 163 224 228 :=
  Slab.segment_of (u:=3189326) (v₁:=3246873) (by decide) (by decide) (point163_224.smaller (by decide)) point163_228 (by decide) (by decide +kernel) Slab.test163_224

theorem guarantee163x228 : Segment 163 228 232 :=
  Slab.segment_of (u:=3246873) (v₁:=3304346) (by decide) (by decide) point163_228 (point163_232.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_228

theorem guarantee163x232 : Segment 163 232 236 :=
  Slab.segment_of (u:=3304456) (v₁:=3361858) (by decide) (by decide) point163_232 point163_236 (by decide) (by decide +kernel) Slab.test163_232

theorem guarantee163x236 : Segment 163 236 240 :=
  Slab.segment_of (u:=3361816) (v₁:=3419144) (by decide) (by decide) (point163_236.smaller (by decide)) point163_240 (by decide) (by decide +kernel) Slab.test163_236

theorem guarantee163x240 : Segment 163 240 244 :=
  Slab.segment_of (u:=3419073) (v₁:=3476325) (by decide) (by decide) (point163_240.smaller (by decide)) point163_244 (by decide) (by decide +kernel) Slab.test163_240

theorem guarantee163x244 : Segment 163 244 248 :=
  Slab.segment_of (u:=3476098) (v₁:=3533273) (by decide) (by decide) (point163_244.smaller (by decide)) (point163_248.smaller (by decide)) (by decide) (by decide +kernel) Slab.test163_244

theorem guarantee163x248 : Segment 163 248 256 :=
  Slab.segment_of (u:=3533504) (v₁:=3647641) (by decide) (by decide) point163_248 point163_256 (by decide) (by decide +kernel) Slab.test163_248

theorem sweep163 : Segment 163 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee163x0 guarantee163x32) (Segment.join guarantee163x64 guarantee163x96)) (Segment.join (Segment.join guarantee163x112 guarantee163x128) (Segment.join guarantee163x144 guarantee163x160))) (Segment.join (Segment.join (Segment.join guarantee163x168 guarantee163x172) (Segment.join guarantee163x174 guarantee163x176)) (Segment.join (Segment.join guarantee163x180 guarantee163x184) (Segment.join guarantee163x186 guarantee163x188)))) (Segment.join (Segment.join (Segment.join (Segment.join guarantee163x190 guarantee163x192) (Segment.join guarantee163x194 guarantee163x196)) (Segment.join (Segment.join guarantee163x197 guarantee163x198) (Segment.join guarantee163x199 guarantee163x200))) (Segment.join (Segment.join (Segment.join guarantee163x201 guarantee163x202) (Segment.join guarantee163x203 guarantee163x204)) (Segment.join (Segment.join guarantee163x205 guarantee163x206) (Segment.join guarantee163x207 guarantee163x208))))) (Segment.join (Segment.join (Segment.join (Segment.join guarantee163x209 guarantee163x210) (Segment.join guarantee163x211 guarantee163x212)) (Segment.join (Segment.join guarantee163x213 guarantee163x214) (Segment.join guarantee163x216 guarantee163x218))) (Segment.join (Segment.join (Segment.join guarantee163x220 guarantee163x224) (Segment.join guarantee163x228 guarantee163x232)) (Segment.join (Segment.join guarantee163x236 guarantee163x240) (Segment.join guarantee163x244 guarantee163x248)))))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle164 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed164_0 : manifest 164 0xefdfbfb7b3b1afaba7a5a3a19f9e9d9c9b9a99989796939291908f8d8b87 30 0 2100 0xfec22fe840bba9a1bbda000000000000000000000000000000eda484c8d0980d588ee1000000000000000000000000000000cb27e5ad0199b1afba46000000000000000000000000000000c27b6b5f564fc0de3919000000000000000000000000000000be233baeedd13f94113e000000000000000000000000000000bbf6a89a37b95b3385b2000000000000000000000000000000b9c9c3f450052fdb4d82000000000000000000000000000000b56f07de99a141ea7a8a000000000000000000000000000000b1130b81dc9fdaa9b4a8000000000000000000000000000000aee4969cf60541996138000000000000000000000000000000acb5d3603f17ebee2393000000000000000000000000000000aa86c26ed6eed991095e000000000000000000000000000000a85764740f42888f7866000000000000000000000000000000a73f98cb0696b7c238c2000000000000000000000000000000a627ba23ccc14c847d3b000000000000000000000000000000a50fc89645f734884859000000000000000000000000000000a3f7c43aec9b7d0981dd000000000000000000000000000000a2dfad2ad4bb2eca396a000000000000000000000000000000a1c7837fafa1c4a4474a000000000000000000000000000000a0af4753cf87160dc1610000000000000000000000000000009f96f8c22b579868f50d0000000000000000000000000000009e7e97e66297e3f6a5300000000000000000000000000000009b3508b49dd7f71fa6120000000000000000000000000000009a1c5fd2384ccd2778ea0000000000000000000000000000009903a53a3cbf997e063400000000000000000000000000000097ead90c9665e7bd447c00000000000000000000000000000096d1fb69f79863a08f7a00000000000000000000000000000094a00c4c9b344aeeea36000000000000000000000000000000926dd8f806b9710289230000000000000000000000000000008e08aa460d35b002433c :=
  (join (join (join (join (join (join (certify payment139) (certify payment140)) (join (certify payment141) (certify payment142))) (join (join (certify payment143) (certify payment144)) (join (certify payment145) (certify payment146)))) (join (join (join (certify payment147) (certify payment148)) (join (certify payment149) (certify payment150))) (join (join (certify payment151) (certify payment152)) (join (certify payment153) (certify payment154))))) (join (join (join (join (certify payment155) (certify payment156)) (join (certify payment157) (certify payment158))) (join (join (certify payment159) (certify payment160)) (join (certify payment161) (certify payment162)))) (join (join (join (certify payment163) (certify payment164)) (join (certify payment165) (certify payment166))) (join (join (certify payment167) (certify payment168)) (join (certify payment169) (certify payment170)))))) (join (join (join (join (join (certify payment171) (certify payment172)) (join (certify payment173) (certify payment174))) (join (join (certify payment175) (certify payment176)) (join (certify payment177) (certify payment178)))) (join (join (join (certify payment179) (certify payment180)) (join (certify payment181) (certify payment182))) (join (join (certify payment183) (certify payment184)) (join (certify payment185) (certify payment186))))) (join (join (join (certify payment187) (certify payment188)) (join (certify payment189) (certify payment190))) (join (join (certify payment191) (certify payment192)) (join (certify payment193) (certify payment194))))))

theorem point164_136 : priced 164 136 1798532 :=
  sampled (by decide) (by decide) sealed164_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_140 : priced 164 140 1854187 :=
  sampled (by decide) (by decide) sealed164_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_142 : priced 164 142 1882020 :=
  sampled (by decide) (by decide) sealed164_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_144 : priced 164 144 1909816 :=
  sampled (by decide) (by decide) sealed164_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_145 : priced 164 145 1923709 :=
  sampled (by decide) (by decide) sealed164_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_146 : priced 164 146 1937598 :=
  sampled (by decide) (by decide) sealed164_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_147 : priced 164 147 1951484 :=
  sampled (by decide) (by decide) sealed164_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_148 : priced 164 148 1965367 :=
  sampled (by decide) (by decide) sealed164_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_151 : priced 164 151 2006994 :=
  sampled (by decide) (by decide) sealed164_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_152 : priced 164 152 2020863 :=
  sampled (by decide) (by decide) sealed164_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_153 : priced 164 153 2034728 :=
  sampled (by decide) (by decide) sealed164_0 (i:=10) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_154 : priced 164 154 2048590 :=
  sampled (by decide) (by decide) sealed164_0 (i:=11) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_155 : priced 164 155 2062448 :=
  sampled (by decide) (by decide) sealed164_0 (i:=12) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_156 : priced 164 156 2076302 :=
  sampled (by decide) (by decide) sealed164_0 (i:=13) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_157 : priced 164 157 2090153 :=
  sampled (by decide) (by decide) sealed164_0 (i:=14) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_158 : priced 164 158 2104000 :=
  sampled (by decide) (by decide) sealed164_0 (i:=15) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_159 : priced 164 159 2117844 :=
  sampled (by decide) (by decide) sealed164_0 (i:=16) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_160 : priced 164 160 2131684 :=
  sampled (by decide) (by decide) sealed164_0 (i:=17) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_162 : priced 164 162 2159352 :=
  sampled (by decide) (by decide) sealed164_0 (i:=18) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_164 : priced 164 164 2186978 :=
  sampled (by decide) (by decide) sealed164_0 (i:=19) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_166 : priced 164 166 2214616 :=
  sampled (by decide) (by decide) sealed164_0 (i:=20) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_168 : priced 164 168 2242269 :=
  sampled (by decide) (by decide) sealed164_0 (i:=21) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_172 : priced 164 172 2297470 :=
  sampled (by decide) (by decide) sealed164_0 (i:=22) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_176 : priced 164 176 2352610 :=
  sampled (by decide) (by decide) sealed164_0 (i:=23) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_178 : priced 164 178 2380125 :=
  sampled (by decide) (by decide) sealed164_0 (i:=24) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_180 : priced 164 180 2407687 :=
  sampled (by decide) (by decide) sealed164_0 (i:=25) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_184 : priced 164 184 2462700 :=
  sampled (by decide) (by decide) sealed164_0 (i:=26) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_192 : priced 164 192 2572535 :=
  sampled (by decide) (by decide) sealed164_0 (i:=27) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_224 : priced 164 224 3009236 :=
  sampled (by decide) (by decide) sealed164_0 (i:=28) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_240 : priced 164 240 3225973 :=
  sampled (by decide) (by decide) sealed164_0 (i:=29) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed164_1 : manifest 164 0xcfc7837f6f5f3f 7 0 2100 0xdc6d68f38d26e2a93cd5000000000000000000000000000000d3cbac96f83348d0f55800000000000000000000000000000089a0400cbef2a71846ca000000000000000000000000000000853929c40abf62828f6b00000000000000000000000000000073942639e3772c0d43f300000000000000000000000000000061e46862a5505b8c7c930000000000000000000000000000003e8065a2be520659d27c :=
  (join (join (join (certify payment195) (certify payment196)) (join (certify payment197) (certify payment198))) (join (join (certify payment199) (certify payment200)) (certify payment201)))

theorem point164_64 : priced 164 64 789556 :=
  sampled (by decide) (by decide) sealed164_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_96 : priced 164 96 1236580 :=
  sampled (by decide) (by decide) sealed164_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_112 : priced 164 112 1463557 :=
  sampled (by decide) (by decide) sealed164_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_128 : priced 164 128 1686988 :=
  sampled (by decide) (by decide) sealed164_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_132 : priced 164 132 1742674 :=
  sampled (by decide) (by decide) sealed164_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_200 : priced 164 200 2681838 :=
  sampled (by decide) (by decide) sealed164_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_208 : priced 164 208 2790290 :=
  sampled (by decide) (by decide) sealed164_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed164_2 : manifest 164 0x1f 1 0 2100 0x1acc3653ec9340d2c782 :=
  (certify payment202)

theorem point164_32 : priced 164 32 339335 :=
  sampled (by decide) (by decide) sealed164_2 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath164 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem point164_149 : priced 164 149 1979246 := by
  rw [priced,Curve.point164_149]
  norm_num

theorem point164_150 : priced 164 150 1993122 := by
  rw [priced,Curve.point164_150]
  norm_num

theorem point164_256 : priced 164 256 3438894 := by
  rw [priced,Curve.point164_256]
  norm_num

theorem guarantee164x0 : Segment 164 0 32 :=
  Slab.segment_of (u:=0) (v₁:=339335) (by decide) (by decide) (start_price 164) point164_32 (by decide) (by decide +kernel) Slab.test164_0

theorem guarantee164x32 : Segment 164 32 64 :=
  Slab.segment_of (u:=339335) (v₁:=767274) (by decide) (by decide) point164_32 (point164_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_32

theorem guarantee164x64 : Segment 164 64 96 :=
  Slab.segment_of (u:=789556) (v₁:=1236580) (by decide) (by decide) point164_64 point164_96 (by decide) (by decide +kernel) Slab.test164_64

theorem guarantee164x96 : Segment 164 96 112 :=
  Slab.segment_of (u:=1234000) (v₁:=1456910) (by decide) (by decide) (point164_96.smaller (by decide)) (point164_112.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_96

theorem guarantee164x112 : Segment 164 112 128 :=
  Slab.segment_of (u:=1463557) (v₁:=1686988) (by decide) (by decide) point164_112 point164_128 (by decide) (by decide +kernel) Slab.test164_112

theorem guarantee164x128 : Segment 164 128 132 :=
  Slab.segment_of (u:=1686760) (v₁:=1742503) (by decide) (by decide) (point164_128.smaller (by decide)) (point164_132.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_128

theorem guarantee164x132 : Segment 164 132 136 :=
  Slab.segment_of (u:=1742674) (v₁:=1798374) (by decide) (by decide) point164_132 (point164_136.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_132

theorem guarantee164x136 : Segment 164 136 140 :=
  Slab.segment_of (u:=1798532) (v₁:=1854187) (by decide) (by decide) point164_136 point164_140 (by decide) (by decide +kernel) Slab.test164_136

theorem guarantee164x140 : Segment 164 140 142 :=
  Slab.segment_of (u:=1854149) (v₁:=1881957) (by decide) (by decide) (point164_140.smaller (by decide)) (point164_142.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_140

theorem guarantee164x142 : Segment 164 142 144 :=
  Slab.segment_of (u:=1882020) (v₁:=1909816) (by decide) (by decide) point164_142 point164_144 (by decide) (by decide +kernel) Slab.test164_142

theorem guarantee164x144 : Segment 164 144 145 :=
  Slab.segment_of (u:=1909791) (v₁:=1923684) (by decide) (by decide) (point164_144.smaller (by decide)) (point164_145.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_144

theorem guarantee164x145 : Segment 164 145 146 :=
  Slab.segment_of (u:=1923709) (v₁:=1937598) (by decide) (by decide) point164_145 point164_146 (by decide) (by decide +kernel) Slab.test164_145

theorem guarantee164x146 : Segment 164 146 147 :=
  Slab.segment_of (u:=1937598) (v₁:=1951484) (by decide) (by decide) point164_146 point164_147 (by decide) (by decide +kernel) Slab.test164_146

theorem guarantee164x147 : Segment 164 147 148 :=
  Slab.segment_of (u:=1951484) (v₁:=1965367) (by decide) (by decide) point164_147 point164_148 (by decide) (by decide +kernel) Slab.test164_147

theorem guarantee164x148 : Segment 164 148 149 :=
  Slab.segment_of (u:=1965367) (v₁:=1979246) (by decide) (by decide) point164_148 point164_149 (by decide) (by decide +kernel) Slab.test164_148

theorem guarantee164x149 : Segment 164 149 150 :=
  Slab.segment_of (u:=1979246) (v₁:=1993122) (by decide) (by decide) point164_149 point164_150 (by decide) (by decide +kernel) Slab.test164_149

theorem guarantee164x150 : Segment 164 150 151 :=
  Slab.segment_of (u:=1993122) (v₁:=2006994) (by decide) (by decide) point164_150 point164_151 (by decide) (by decide +kernel) Slab.test164_150

theorem guarantee164x151 : Segment 164 151 152 :=
  Slab.segment_of (u:=2006994) (v₁:=2020863) (by decide) (by decide) point164_151 point164_152 (by decide) (by decide +kernel) Slab.test164_151

theorem guarantee164x152 : Segment 164 152 153 :=
  Slab.segment_of (u:=2020863) (v₁:=2034728) (by decide) (by decide) point164_152 point164_153 (by decide) (by decide +kernel) Slab.test164_152

theorem guarantee164x153 : Segment 164 153 154 :=
  Slab.segment_of (u:=2034728) (v₁:=2048590) (by decide) (by decide) point164_153 point164_154 (by decide) (by decide +kernel) Slab.test164_153

theorem guarantee164x154 : Segment 164 154 155 :=
  Slab.segment_of (u:=2048590) (v₁:=2062448) (by decide) (by decide) point164_154 point164_155 (by decide) (by decide +kernel) Slab.test164_154

theorem guarantee164x155 : Segment 164 155 156 :=
  Slab.segment_of (u:=2062448) (v₁:=2076302) (by decide) (by decide) point164_155 point164_156 (by decide) (by decide +kernel) Slab.test164_155

theorem guarantee164x156 : Segment 164 156 157 :=
  Slab.segment_of (u:=2076302) (v₁:=2090153) (by decide) (by decide) point164_156 point164_157 (by decide) (by decide +kernel) Slab.test164_156

theorem guarantee164x157 : Segment 164 157 158 :=
  Slab.segment_of (u:=2090153) (v₁:=2104000) (by decide) (by decide) point164_157 point164_158 (by decide) (by decide +kernel) Slab.test164_157

theorem guarantee164x158 : Segment 164 158 159 :=
  Slab.segment_of (u:=2104000) (v₁:=2117844) (by decide) (by decide) point164_158 point164_159 (by decide) (by decide +kernel) Slab.test164_158

theorem guarantee164x159 : Segment 164 159 160 :=
  Slab.segment_of (u:=2117816) (v₁:=2131656) (by decide) (by decide) (point164_159.smaller (by decide)) (point164_160.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_159

theorem guarantee164x160 : Segment 164 160 162 :=
  Slab.segment_of (u:=2131684) (v₁:=2159352) (by decide) (by decide) point164_160 point164_162 (by decide) (by decide +kernel) Slab.test164_160

theorem guarantee164x162 : Segment 164 162 164 :=
  Slab.segment_of (u:=2159325) (v₁:=2186978) (by decide) (by decide) (point164_162.smaller (by decide)) point164_164 (by decide) (by decide +kernel) Slab.test164_162

theorem guarantee164x164 : Segment 164 164 166 :=
  Slab.segment_of (u:=2186978) (v₁:=2214616) (by decide) (by decide) point164_164 point164_166 (by decide) (by decide +kernel) Slab.test164_164

theorem guarantee164x166 : Segment 164 166 168 :=
  Slab.segment_of (u:=2214570) (v₁:=2242193) (by decide) (by decide) (point164_166.smaller (by decide)) (point164_168.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_166

theorem guarantee164x168 : Segment 164 168 172 :=
  Slab.segment_of (u:=2242269) (v₁:=2297470) (by decide) (by decide) point164_168 point164_172 (by decide) (by decide +kernel) Slab.test164_168

theorem guarantee164x172 : Segment 164 172 176 :=
  Slab.segment_of (u:=2297470) (v₁:=2352610) (by decide) (by decide) point164_172 point164_176 (by decide) (by decide +kernel) Slab.test164_172

theorem guarantee164x176 : Segment 164 176 178 :=
  Slab.segment_of (u:=2352579) (v₁:=2380125) (by decide) (by decide) (point164_176.smaller (by decide)) point164_178 (by decide) (by decide +kernel) Slab.test164_176

theorem guarantee164x178 : Segment 164 178 180 :=
  Slab.segment_of (u:=2380075) (v₁:=2407605) (by decide) (by decide) (point164_178.smaller (by decide)) (point164_180.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_178

theorem guarantee164x180 : Segment 164 180 184 :=
  Slab.segment_of (u:=2407687) (v₁:=2462700) (by decide) (by decide) point164_180 point164_184 (by decide) (by decide +kernel) Slab.test164_180

theorem guarantee164x184 : Segment 164 184 192 :=
  Slab.segment_of (u:=2462700) (v₁:=2572535) (by decide) (by decide) point164_184 point164_192 (by decide) (by decide +kernel) Slab.test164_184

theorem guarantee164x192 : Segment 164 192 200 :=
  Slab.segment_of (u:=2572275) (v₁:=2681838) (by decide) (by decide) (point164_192.smaller (by decide)) point164_200 (by decide) (by decide +kernel) Slab.test164_192

theorem guarantee164x200 : Segment 164 200 208 :=
  Slab.segment_of (u:=2681024) (v₁:=2790290) (by decide) (by decide) (point164_200.smaller (by decide)) point164_208 (by decide) (by decide +kernel) Slab.test164_200

theorem guarantee164x208 : Segment 164 208 224 :=
  Slab.segment_of (u:=2790290) (v₁:=3008019) (by decide) (by decide) point164_208 (point164_224.smaller (by decide)) (by decide) (by decide +kernel) Slab.test164_208

theorem guarantee164x224 : Segment 164 224 240 :=
  Slab.segment_of (u:=3009236) (v₁:=3225973) (by decide) (by decide) point164_224 point164_240 (by decide) (by decide +kernel) Slab.test164_224

theorem guarantee164x240 : Segment 164 240 256 :=
  Slab.segment_of (u:=3223418) (v₁:=3438894) (by decide) (by decide) (point164_240.smaller (by decide)) point164_256 (by decide) (by decide +kernel) Slab.test164_240

theorem sweep164 : Segment 164 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee164x0 guarantee164x32) (Segment.join guarantee164x64 guarantee164x96)) (Segment.join (Segment.join guarantee164x112 guarantee164x128) (Segment.join guarantee164x132 guarantee164x136))) (Segment.join (Segment.join (Segment.join guarantee164x140 guarantee164x142) (Segment.join guarantee164x144 guarantee164x145)) (Segment.join (Segment.join guarantee164x146 guarantee164x147) (Segment.join guarantee164x148 guarantee164x149)))) (Segment.join (Segment.join (Segment.join (Segment.join guarantee164x150 guarantee164x151) (Segment.join guarantee164x152 guarantee164x153)) (Segment.join (Segment.join guarantee164x154 guarantee164x155) (Segment.join guarantee164x156 guarantee164x157))) (Segment.join (Segment.join (Segment.join guarantee164x158 guarantee164x159) (Segment.join guarantee164x160 guarantee164x162)) (Segment.join (Segment.join guarantee164x164 guarantee164x166) (Segment.join guarantee164x168 guarantee164x172))))) (Segment.join (Segment.join (Segment.join (Segment.join guarantee164x176 guarantee164x178) (Segment.join guarantee164x180 guarantee164x184)) (Segment.join (Segment.join guarantee164x192 guarantee164x200) (Segment.join guarantee164x208 guarantee164x224))) guarantee164x240))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle165 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed165_0 : manifest 165 0x978f8783817f7b77736f 10 0 2100 0x93ceabfc2c62b35545c50000000000000000000000000000008bb1533e5ce1c1e0850700000000000000000000000000000083901d3fd3ef5b4e5e970000000000000000000000000000007f7e256a2fbee01753880000000000000000000000000000007d74d6b4e4403e2db9330000000000000000000000000000007b6b52a8775ca78663170000000000000000000000000000007757b086a4526152b19500000000000000000000000000000073434bc3486a777c9f510000000000000000000000000000006f2e3272ecec5f2fe5180000000000000000000000000000006b187428cc02094dfd4d :=
  (join (join (join (join (certify payment203) (certify payment204)) (join (certify payment205) (certify payment206))) (join (join (certify payment207) (certify payment208)) (join (certify payment209) (certify payment210)))) (join (certify payment211) (certify payment212)))

theorem point165_112 : priced 165 112 1380862 :=
  sampled (by decide) (by decide) sealed165_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_116 : priced 165 116 1433532 :=
  sampled (by decide) (by decide) sealed165_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_120 : priced 165 120 1486170 :=
  sampled (by decide) (by decide) sealed165_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_124 : priced 165 124 1538927 :=
  sampled (by decide) (by decide) sealed165_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_128 : priced 165 128 1591496 :=
  sampled (by decide) (by decide) sealed165_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_130 : priced 165 130 1617875 :=
  sampled (by decide) (by decide) sealed165_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_132 : priced 165 132 1644136 :=
  sampled (by decide) (by decide) sealed165_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_136 : priced 165 136 1696624 :=
  sampled (by decide) (by decide) sealed165_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_144 : priced 165 144 1801465 :=
  sampled (by decide) (by decide) sealed165_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_152 : priced 165 152 1905389 :=
  sampled (by decide) (by decide) sealed165_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed165_1 : manifest 165 0xffdfbfaf9f675f4f3f1f 10 0 2100 0xfb77e64f3417a7d15936000000000000000000000000000000dbe0e59c7484406e4091000000000000000000000000000000bbfab2f65a4efdc4910c000000000000000000000000000000abeac924870063879a6e0000000000000000000000000000009bc89997e5a64318592900000000000000000000000000000062d79bc17534358853250000000000000000000000000000005aaa78d2df71bb292df90000000000000000000000000000004a4e90792689990e2ade00000000000000000000000000000039f89f8f529708f61bca00000000000000000000000000000019b2fb34e3002cbf02ab :=
  (join (join (certify payment213) (certify payment214)) (certify payment215))

theorem point165_32 : priced 165 32 326541 :=
  sampled (by decide) (by decide) sealed165_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_64 : priced 165 64 735736 :=
  sampled (by decide) (by decide) sealed165_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_80 : priced 165 80 954536 :=
  sampled (by decide) (by decide) sealed165_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_96 : priced 165 96 1167313 :=
  sampled (by decide) (by decide) sealed165_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_104 : priced 165 104 1274661 :=
  sampled (by decide) (by decide) sealed165_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_160 : priced 165 160 2008972 :=
  sampled (by decide) (by decide) sealed165_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_176 : priced 165 176 2215978 :=
  sampled (by decide) (by decide) sealed165_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_192 : priced 165 192 2423013 :=
  sampled (by decide) (by decide) sealed165_1 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_224 : priced 165 224 2834182 :=
  sampled (by decide) (by decide) sealed165_1 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_256 : priced 165 256 3241367 :=
  sampled (by decide) (by decide) sealed165_1 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath165 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee165x0 : Segment 165 0 32 :=
  Slab.segment_of (u:=0) (v₁:=322641) (by decide) (by decide) (start_price 165) (point165_32.smaller (by decide)) (by decide) (by decide +kernel) Slab.test165_0

theorem guarantee165x32 : Segment 165 32 64 :=
  Slab.segment_of (u:=326541) (v₁:=735736) (by decide) (by decide) point165_32 point165_64 (by decide) (by decide +kernel) Slab.test165_32

theorem guarantee165x64 : Segment 165 64 80 :=
  Slab.segment_of (u:=735736) (v₁:=942834) (by decide) (by decide) point165_64 (point165_80.smaller (by decide)) (by decide) (by decide +kernel) Slab.test165_64

theorem guarantee165x80 : Segment 165 80 96 :=
  Slab.segment_of (u:=954536) (v₁:=1164640) (by decide) (by decide) point165_80 (point165_96.smaller (by decide)) (by decide) (by decide +kernel) Slab.test165_80

theorem guarantee165x96 : Segment 165 96 104 :=
  Slab.segment_of (u:=1167313) (v₁:=1272573) (by decide) (by decide) point165_96 (point165_104.smaller (by decide)) (by decide) (by decide +kernel) Slab.test165_96

theorem guarantee165x104 : Segment 165 104 112 :=
  Slab.segment_of (u:=1274661) (v₁:=1380018) (by decide) (by decide) point165_104 (point165_112.smaller (by decide)) (by decide) (by decide +kernel) Slab.test165_104

theorem guarantee165x112 : Segment 165 112 116 :=
  Slab.segment_of (u:=1380862) (v₁:=1433532) (by decide) (by decide) point165_112 point165_116 (by decide) (by decide +kernel) Slab.test165_112

theorem guarantee165x116 : Segment 165 116 120 :=
  Slab.segment_of (u:=1433532) (v₁:=1486170) (by decide) (by decide) point165_116 point165_120 (by decide) (by decide +kernel) Slab.test165_116

theorem guarantee165x120 : Segment 165 120 124 :=
  Slab.segment_of (u:=1486170) (v₁:=1538772) (by decide) (by decide) point165_120 (point165_124.smaller (by decide)) (by decide) (by decide +kernel) Slab.test165_120

theorem guarantee165x124 : Segment 165 124 128 :=
  Slab.segment_of (u:=1538927) (v₁:=1591496) (by decide) (by decide) point165_124 point165_128 (by decide) (by decide +kernel) Slab.test165_124

theorem guarantee165x128 : Segment 165 128 130 :=
  Slab.segment_of (u:=1591496) (v₁:=1617765) (by decide) (by decide) point165_128 (point165_130.smaller (by decide)) (by decide) (by decide +kernel) Slab.test165_128

theorem guarantee165x130 : Segment 165 130 132 :=
  Slab.segment_of (u:=1617875) (v₁:=1644136) (by decide) (by decide) point165_130 point165_132 (by decide) (by decide +kernel) Slab.test165_130

theorem guarantee165x132 : Segment 165 132 136 :=
  Slab.segment_of (u:=1644087) (v₁:=1696574) (by decide) (by decide) (point165_132.smaller (by decide)) (point165_136.smaller (by decide)) (by decide) (by decide +kernel) Slab.test165_132

theorem guarantee165x136 : Segment 165 136 144 :=
  Slab.segment_of (u:=1696624) (v₁:=1801465) (by decide) (by decide) point165_136 point165_144 (by decide) (by decide +kernel) Slab.test165_136

theorem guarantee165x144 : Segment 165 144 152 :=
  Slab.segment_of (u:=1800784) (v₁:=1905389) (by decide) (by decide) (point165_144.smaller (by decide)) point165_152 (by decide) (by decide +kernel) Slab.test165_144

theorem guarantee165x152 : Segment 165 152 160 :=
  Slab.segment_of (u:=1904616) (v₁:=2008972) (by decide) (by decide) (point165_152.smaller (by decide)) point165_160 (by decide) (by decide +kernel) Slab.test165_152

theorem guarantee165x160 : Segment 165 160 176 :=
  Slab.segment_of (u:=2008023) (v₁:=2215978) (by decide) (by decide) (point165_160.smaller (by decide)) point165_176 (by decide) (by decide +kernel) Slab.test165_160

theorem guarantee165x176 : Segment 165 176 192 :=
  Slab.segment_of (u:=2215978) (v₁:=2423013) (by decide) (by decide) point165_176 point165_192 (by decide) (by decide +kernel) Slab.test165_176

theorem guarantee165x192 : Segment 165 192 224 :=
  Slab.segment_of (u:=2423013) (v₁:=2834182) (by decide) (by decide) point165_192 point165_224 (by decide) (by decide +kernel) Slab.test165_192

theorem guarantee165x224 : Segment 165 224 256 :=
  Slab.segment_of (u:=2834182) (v₁:=3241367) (by decide) (by decide) point165_224 point165_256 (by decide) (by decide +kernel) Slab.test165_224

theorem sweep165 : Segment 165 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee165x0 guarantee165x32) (Segment.join guarantee165x64 guarantee165x80)) (Segment.join (Segment.join guarantee165x96 guarantee165x104) (Segment.join guarantee165x112 guarantee165x116))) (Segment.join (Segment.join (Segment.join guarantee165x120 guarantee165x124) (Segment.join guarantee165x128 guarantee165x130)) (Segment.join (Segment.join guarantee165x132 guarantee165x136) (Segment.join guarantee165x144 guarantee165x152)))) (Segment.join (Segment.join guarantee165x160 guarantee165x176) (Segment.join guarantee165x192 guarantee165x224)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle166 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed166_0 : manifest 166 0xffbf9f8f7f77736f6b67635f4f3f1f 15 0 2100 0xe8f130f51df03a53b830000000000000000000000000000000ae23efb9da18f8d344b6000000000000000000000000000000905455821ed1afa313a50000000000000000000000000000008154cd94fb232910214d0000000000000000000000000000007247794597a970207eaf0000000000000000000000000000006abc5b4c97268bae33ed00000000000000000000000000000066f5d972438751ec2d72000000000000000000000000000000632ec92cec5be05fe6670000000000000000000000000000005f673b150d1f9013cf0c0000000000000000000000000000005b9f4194fd7db5f9470d00000000000000000000000000000057d6f125f6526f05ceb5000000000000000000000000000000540e6097f15a5e18cdb400000000000000000000000000000044ebcbf70aa18a66c25f00000000000000000000000000000035cfe522d9969a82ca6100000000000000000000000000000017fa657f58bb13b6d130 :=
  (join (join (join (certify payment216) (certify payment217)) (join (certify payment218) (certify payment219))) (join (join (certify payment220) (certify payment221)) (join (certify payment222) (certify payment223))))

theorem point166_32 : priced 166 32 313487 :=
  sampled (by decide) (by decide) sealed166_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_64 : priced 166 64 703327 :=
  sampled (by decide) (by decide) sealed166_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_80 : priced 166 80 904968 :=
  sampled (by decide) (by decide) sealed166_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_96 : priced 166 96 1103698 :=
  sampled (by decide) (by decide) sealed166_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_100 : priced 166 100 1153493 :=
  sampled (by decide) (by decide) sealed166_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_104 : priced 166 104 1203164 :=
  sampled (by decide) (by decide) sealed166_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_108 : priced 166 108 1252817 :=
  sampled (by decide) (by decide) sealed166_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_112 : priced 166 112 1302449 :=
  sampled (by decide) (by decide) sealed166_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_116 : priced 166 116 1352056 :=
  sampled (by decide) (by decide) sealed166_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_120 : priced 166 120 1401189 :=
  sampled (by decide) (by decide) sealed166_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_128 : priced 166 128 1499614 :=
  sampled (by decide) (by decide) sealed166_0 (i:=10) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_144 : priced 166 144 1697130 :=
  sampled (by decide) (by decide) sealed166_0 (i:=11) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_160 : priced 166 160 1890615 :=
  sampled (by decide) (by decide) sealed166_0 (i:=12) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_192 : priced 166 192 2283883 :=
  sampled (by decide) (by decide) sealed166_0 (i:=13) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_256 : priced 166 256 3055073 :=
  sampled (by decide) (by decide) sealed166_0 (i:=14) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath166 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee166x0 : Segment 166 0 32 :=
  Slab.segment_of (u:=0) (v₁:=306379) (by decide) (by decide) (start_price 166) (point166_32.smaller (by decide)) (by decide) (by decide +kernel) Slab.test166_0

theorem guarantee166x32 : Segment 166 32 64 :=
  Slab.segment_of (u:=313487) (v₁:=703327) (by decide) (by decide) point166_32 point166_64 (by decide) (by decide +kernel) Slab.test166_32

theorem guarantee166x64 : Segment 166 64 80 :=
  Slab.segment_of (u:=700237) (v₁:=896716) (by decide) (by decide) (point166_64.smaller (by decide)) (point166_80.smaller (by decide)) (by decide) (by decide +kernel) Slab.test166_64

theorem guarantee166x80 : Segment 166 80 96 :=
  Slab.segment_of (u:=904968) (v₁:=1103698) (by decide) (by decide) point166_80 point166_96 (by decide) (by decide +kernel) Slab.test166_80

theorem guarantee166x96 : Segment 166 96 100 :=
  Slab.segment_of (u:=1103022) (v₁:=1152669) (by decide) (by decide) (point166_96.smaller (by decide)) (point166_100.smaller (by decide)) (by decide) (by decide +kernel) Slab.test166_96

theorem guarantee166x100 : Segment 166 100 104 :=
  Slab.segment_of (u:=1153493) (v₁:=1203164) (by decide) (by decide) point166_100 point166_104 (by decide) (by decide +kernel) Slab.test166_100

theorem guarantee166x104 : Segment 166 104 108 :=
  Slab.segment_of (u:=1203164) (v₁:=1252817) (by decide) (by decide) point166_104 point166_108 (by decide) (by decide +kernel) Slab.test166_104

theorem guarantee166x108 : Segment 166 108 112 :=
  Slab.segment_of (u:=1252690) (v₁:=1302317) (by decide) (by decide) (point166_108.smaller (by decide)) (point166_112.smaller (by decide)) (by decide) (by decide +kernel) Slab.test166_108

theorem guarantee166x112 : Segment 166 112 116 :=
  Slab.segment_of (u:=1302449) (v₁:=1352056) (by decide) (by decide) point166_112 point166_116 (by decide) (by decide +kernel) Slab.test166_112

theorem guarantee166x116 : Segment 166 116 120 :=
  Slab.segment_of (u:=1351627) (v₁:=1401189) (by decide) (by decide) (point166_116.smaller (by decide)) point166_120 (by decide) (by decide +kernel) Slab.test166_116

theorem guarantee166x120 : Segment 166 120 128 :=
  Slab.segment_of (u:=1400628) (v₁:=1499614) (by decide) (by decide) (point166_120.smaller (by decide)) point166_128 (by decide) (by decide +kernel) Slab.test166_120

theorem guarantee166x128 : Segment 166 128 144 :=
  Slab.segment_of (u:=1499614) (v₁:=1697130) (by decide) (by decide) point166_128 point166_144 (by decide) (by decide +kernel) Slab.test166_128

theorem guarantee166x144 : Segment 166 144 160 :=
  Slab.segment_of (u:=1694159) (v₁:=1890615) (by decide) (by decide) (point166_144.smaller (by decide)) point166_160 (by decide) (by decide +kernel) Slab.test166_144

theorem guarantee166x160 : Segment 166 160 192 :=
  Slab.segment_of (u:=1885984) (v₁:=2275489) (by decide) (by decide) (point166_160.smaller (by decide)) (point166_192.smaller (by decide)) (by decide) (by decide +kernel) Slab.test166_160

theorem guarantee166x192 : Segment 166 192 256 :=
  Slab.segment_of (u:=2283883) (v₁:=3055073) (by decide) (by decide) point166_192 point166_256 (by decide) (by decide +kernel) Slab.test166_192

theorem sweep166 : Segment 166 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee166x0 guarantee166x32) (Segment.join guarantee166x64 guarantee166x80)) (Segment.join (Segment.join guarantee166x96 guarantee166x100) (Segment.join guarantee166x104 guarantee166x108))) (Segment.join (Segment.join (Segment.join guarantee166x112 guarantee166x116) (Segment.join guarantee166x120 guarantee166x128)) (Segment.join (Segment.join guarantee166x144 guarantee166x160) guarantee166x192)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle167 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed167_0 : manifest 167 0x656361605d5c5b 7 0 2100 0x5317a6dab0cddddd23590000000000000000000000000000005157f9bec32a8f39d6830000000000000000000000000000004f984060877281be55fc0000000000000000000000000000004eb86003831d5f5c14390000000000000000000000000000004c18b4dd9a821797a8000000000000000000000000000000004b38cf281e2cc1fb66b40000000000000000000000000000004a58e9293349573da3fe :=
  (join (join (join (join (join (certify payment224) (certify payment225)) (join (certify payment226) (certify payment227))) (join (join (certify payment228) (certify payment229)) (join (certify payment230) (certify payment231)))) (join (join (join (certify payment232) (certify payment233)) (join (certify payment234) (certify payment235))) (join (join (certify payment236) (certify payment237)) (join (certify payment238) (certify payment239))))) (join (join (join (join (certify payment240) (certify payment241)) (join (certify payment242) (certify payment243))) (join (join (certify payment244) (certify payment245)) (join (certify payment246) (certify payment247)))) (certify payment248)))

theorem point167_92 : priced 167 92 994030 :=
  sampled (by decide) (by decide) sealed167_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_93 : priced 167 93 1005745 :=
  sampled (by decide) (by decide) sealed167_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_94 : priced 167 94 1017453 :=
  sampled (by decide) (by decide) sealed167_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_97 : priced 167 97 1052533 :=
  sampled (by decide) (by decide) sealed167_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_98 : priced 167 98 1064226 :=
  sampled (by decide) (by decide) sealed167_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_100 : priced 167 100 1087610 :=
  sampled (by decide) (by decide) sealed167_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_102 : priced 167 102 1110917 :=
  sampled (by decide) (by decide) sealed167_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed167_1 : manifest 167 0x9f7f6f67574f3f 7 0 2100 0x858ea3866c84a02cdab900000000000000000000000000000069c5060204647072fdd10000000000000000000000000000005bcff0b7d6d13b65516a00000000000000000000000000000054d2a531dedb45a2b98600000000000000000000000000000046d57e5445f2cf4bd22a0000000000000000000000000000003fd745350908d830974200000000000000000000000000000031e16c5f0b8660b510a6 :=
  (join (join (certify payment249) (certify payment250)) (join (certify payment251) (certify payment252)))

theorem point167_64 : priced 167 64 665341 :=
  sampled (by decide) (by decide) sealed167_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_80 : priced 167 80 852636 :=
  sampled (by decide) (by decide) sealed167_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_88 : priced 167 88 947090 :=
  sampled (by decide) (by decide) sealed167_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_104 : priced 167 104 1134129 :=
  sampled (by decide) (by decide) sealed167_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_112 : priced 167 112 1227582 :=
  sampled (by decide) (by decide) sealed167_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_128 : priced 167 128 1412597 :=
  sampled (by decide) (by decide) sealed167_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_160 : priced 167 160 1777015 :=
  sampled (by decide) (by decide) sealed167_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed167_2 : manifest 167 0xbf2f1f 3 0 2100 0x9f8f812b7b739f26925100000000000000000000000000000023ae8dbb94e2285f82bf000000000000000000000000000000162362abcff03334686b :=
  (certify payment253)

theorem point167_32 : priced 167 32 290230 :=
  sampled (by decide) (by decide) sealed167_2 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_48 : priced 167 48 473677 :=
  sampled (by decide) (by decide) sealed167_2 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_192 : priced 167 192 2133415 :=
  sampled (by decide) (by decide) sealed167_2 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath167 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem point167_95 : priced 167 95 1029147 := by
  rw [priced,Curve.point167_95]
  norm_num

theorem point167_96 : priced 167 96 1040840 := by
  rw [priced,Curve.point167_96]
  norm_num

theorem point167_256 : priced 167 256 2853562 := by
  rw [priced,Curve.point167_256]
  norm_num

theorem guarantee167x0 : Segment 167 0 32 :=
  Slab.segment_of (u:=0) (v₁:=290230) (by decide) (by decide) (start_price 167) point167_32 (by decide) (by decide +kernel) Slab.test167_0

theorem guarantee167x32 : Segment 167 32 48 :=
  Slab.segment_of (u:=290230) (v₁:=467328) (by decide) (by decide) point167_32 (point167_48.smaller (by decide)) (by decide) (by decide +kernel) Slab.test167_32

theorem guarantee167x48 : Segment 167 48 64 :=
  Slab.segment_of (u:=473677) (v₁:=655899) (by decide) (by decide) point167_48 (point167_64.smaller (by decide)) (by decide) (by decide +kernel) Slab.test167_48

theorem guarantee167x64 : Segment 167 64 80 :=
  Slab.segment_of (u:=665341) (v₁:=851530) (by decide) (by decide) point167_64 (point167_80.smaller (by decide)) (by decide) (by decide +kernel) Slab.test167_64

theorem guarantee167x80 : Segment 167 80 88 :=
  Slab.segment_of (u:=852636) (v₁:=946030) (by decide) (by decide) point167_80 (point167_88.smaller (by decide)) (by decide) (by decide +kernel) Slab.test167_80

theorem guarantee167x88 : Segment 167 88 92 :=
  Slab.segment_of (u:=947090) (v₁:=993854) (by decide) (by decide) point167_88 (point167_92.smaller (by decide)) (by decide) (by decide +kernel) Slab.test167_88

theorem guarantee167x92 : Segment 167 92 93 :=
  Slab.segment_of (u:=994030) (v₁:=1005723) (by decide) (by decide) point167_92 (point167_93.smaller (by decide)) (by decide) (by decide +kernel) Slab.test167_92

theorem guarantee167x93 : Segment 167 93 94 :=
  Slab.segment_of (u:=1005745) (v₁:=1017439) (by decide) (by decide) point167_93 (point167_94.smaller (by decide)) (by decide) (by decide +kernel) Slab.test167_93

theorem guarantee167x94 : Segment 167 94 95 :=
  Slab.segment_of (u:=1017453) (v₁:=1029147) (by decide) (by decide) point167_94 point167_95 (by decide) (by decide +kernel) Slab.test167_94

theorem guarantee167x95 : Segment 167 95 96 :=
  secured (by decide) (by decide) point167_95 point167_96 (by decide) Slab.Tight.band167_95_0 Slab.Tight.band167_95_1

theorem guarantee167x96 : Segment 167 96 97 :=
  Slab.segment_of (u:=1040840) (v₁:=1052533) (by decide) (by decide) point167_96 point167_97 (by decide) (by decide +kernel) Slab.test167_96

theorem guarantee167x97 : Segment 167 97 98 :=
  Slab.segment_of (u:=1052519) (v₁:=1064212) (by decide) (by decide) (point167_97.smaller (by decide)) (point167_98.smaller (by decide)) (by decide) (by decide +kernel) Slab.test167_97

theorem guarantee167x98 : Segment 167 98 100 :=
  Slab.segment_of (u:=1064226) (v₁:=1087610) (by decide) (by decide) point167_98 point167_100 (by decide) (by decide +kernel) Slab.test167_98

theorem guarantee167x100 : Segment 167 100 102 :=
  Slab.segment_of (u:=1087537) (v₁:=1110917) (by decide) (by decide) (point167_100.smaller (by decide)) point167_102 (by decide) (by decide +kernel) Slab.test167_100

theorem guarantee167x102 : Segment 167 102 104 :=
  Slab.segment_of (u:=1110755) (v₁:=1134129) (by decide) (by decide) (point167_102.smaller (by decide)) point167_104 (by decide) (by decide +kernel) Slab.test167_102

theorem guarantee167x104 : Segment 167 104 112 :=
  Slab.segment_of (u:=1134129) (v₁:=1227582) (by decide) (by decide) point167_104 point167_112 (by decide) (by decide +kernel) Slab.test167_104

theorem guarantee167x112 : Segment 167 112 128 :=
  Slab.segment_of (u:=1226196) (v₁:=1412597) (by decide) (by decide) (point167_112.smaller (by decide)) point167_128 (by decide) (by decide +kernel) Slab.test167_112

theorem guarantee167x128 : Segment 167 128 160 :=
  Slab.segment_of (u:=1407336) (v₁:=1777015) (by decide) (by decide) (point167_128.smaller (by decide)) point167_160 (by decide) (by decide +kernel) Slab.test167_128

theorem guarantee167x160 : Segment 167 160 192 :=
  Slab.segment_of (u:=1768451) (v₁:=2133415) (by decide) (by decide) (point167_160.smaller (by decide)) point167_192 (by decide) (by decide +kernel) Slab.test167_160

theorem guarantee167x192 : Segment 167 192 256 :=
  Slab.segment_of (u:=2133415) (v₁:=2853562) (by decide) (by decide) point167_192 point167_256 (by decide) (by decide +kernel) Slab.test167_192

theorem sweep167 : Segment 167 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee167x0 guarantee167x32) (Segment.join guarantee167x48 guarantee167x64)) (Segment.join (Segment.join guarantee167x80 guarantee167x88) (Segment.join guarantee167x92 guarantee167x93))) (Segment.join (Segment.join (Segment.join guarantee167x94 guarantee167x95) (Segment.join guarantee167x96 guarantee167x97)) (Segment.join (Segment.join guarantee167x98 guarantee167x100) (Segment.join guarantee167x102 guarantee167x104)))) (Segment.join (Segment.join guarantee167x112 guarantee167x128) (Segment.join guarantee167x160 guarantee167x192)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end
end
