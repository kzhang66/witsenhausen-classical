/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingMeasureUpper
public import WitsBenchmark.V14SavingRateProof

public import WitsBenchmark.V14SavingPureZRate71_F













/- Source module: V14SavingCertified -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

def Enforced (m k j : ℕ) :=
   let index := (m-53)*14+(j-18)
   let priceIndex := ((m-53)*3+(k-22))*14+(j-18)
   ∃ H W : ℕ → ℝ,
    (∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ H i) ∧
    (∀ i < 2000, WCell ((m:ℝ)/10) (((k:ℝ)+1)/100) (asDyadic (weight index)) ((j:ℝ)/40) i (W i)) ∧
    upperMass H W+1/10^6*((j:ℝ)/40) ≤ asDyadic (fine priceIndex)

theorem enforce {m k start l p c j : ℕ} {F : ℕ → ℕ × ℕ} (hf : GoodPick m k start F)
    (ht : Priced m l p j c F)
    (check : 0 < m ∧ 0 < l ∧ start ≤ c ∧ c ≤ 2000 ∧ j ≤ 40 ∧
      weight ((m-53)*14+(j-18)) = l ∧ fine (((m-53)*3+(k-22))*14+(j-18)) = p) :
    Enforced m k j := by
  obtain ⟨hm,hl,hs,hc,hj,hw,hp⟩ := check
  unfold Enforced
  dsimp only
  rw [hw,hp]
  refine ⟨fun i => readQ (bellNode i),fun i => readQ (rate m l j c F i),
    fun i _ _ h => node_major i h,?_,mass_pay ht⟩
  intro i hi
  rcases lt_or_ge i c with h|h
  · exact short_fee ht.1 hc hj h
  exact long_fee hf hm hl hs hj hi h

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingPureZRate01_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg1_0 : portion (spread 53 1141129453729086336 27 621 pick0) 0 = 1415648771260032696232245422270007076026554189931590776631254278 := (Fast.portion_eq 53 1141129453729086336 27 621 pick0 0).trans (by decide +kernel)
theorem seg1_1 : portion (spread 53 1141129453729086336 27 621 pick0) 500 = 55263668280030731353330945031701244206300288870705081690165427708 := (Fast.portion_eq 53 1141129453729086336 27 621 pick0 500).trans (by decide +kernel)
theorem seg1_2 : portion (spread 53 1141129453729086336 27 621 pick0) 1000 = 5943904970421985501510010704902529908375313462076467567358867 := (Fast.portion_eq 53 1141129453729086336 27 621 pick0 1000).trans (by decide +kernel)
theorem seg1_3 : portion (spread 53 1141129453729086336 27 621 pick0) 1500 = 319686115838854816772565505709323669613520132626664834 := (Fast.portion_eq 53 1141129453729086336 27 621 pick0 1500).trans (by decide +kernel)
theorem bill1 : Priced 53 1141129453729086336 130710425592673328 27 621 pick0 :=
  priced_join (by decide +kernel) seg1_0 seg1_1 seg1_2 seg1_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate03_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg3_0 : portion (spread 54 1255261002177676800 25 613 pick1) 0 = 1564048107015237132143850091067251040929893773999083841855580970 := (Fast.portion_eq 54 1255261002177676800 25 613 pick1 0).trans (by decide +kernel)
theorem seg3_1 : portion (spread 54 1255261002177676800 25 613 pick1) 500 = 51769138776940098732771614058676440165145217144245200327767417141 := (Fast.portion_eq 54 1255261002177676800 25 613 pick1 500).trans (by decide +kernel)
theorem seg3_2 : portion (spread 54 1255261002177676800 25 613 pick1) 1000 = 4020014175367800511048892507582955017119915985068891901322886 := (Fast.portion_eq 54 1255261002177676800 25 613 pick1 1000).trans (by decide +kernel)
theorem seg3_3 : portion (spread 54 1255261002177676800 25 613 pick1) 1500 = 169268074302624093219592456619954847454542415299349300 := (Fast.portion_eq 54 1255261002177676800 25 613 pick1 1500).trans (by decide +kernel)
theorem bill3 : Priced 54 1255261002177676800 122990107962542176 25 613 pick1 :=
  priced_join (by decide +kernel) seg3_0 seg3_1 seg3_2 seg3_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate04_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg4_0 : portion (spread 54 1191595923503870464 26 615 pick1) 0 = 1496526666306299428904001259983661572534281442716289506861791009 := (Fast.portion_eq 54 1191595923503870464 26 615 pick1 0).trans (by decide +kernel)
theorem seg4_1 : portion (spread 54 1191595923503870464 26 615 pick1) 500 = 51810866956637324319046374545112786752301971678484570394210120702 := (Fast.portion_eq 54 1191595923503870464 26 615 pick1 500).trans (by decide +kernel)
theorem seg4_2 : portion (spread 54 1191595923503870464 26 615 pick1) 1000 = 4189965565844568178452653150669482797185052165529574101543473 := (Fast.portion_eq 54 1191595923503870464 26 615 pick1 1000).trans (by decide +kernel)
theorem seg4_3 : portion (spread 54 1191595923503870464 26 615 pick1) 1500 = 176424002520546982192813377389398069511031237052846244 := (Fast.portion_eq 54 1191595923503870464 26 615 pick1 1500).trans (by decide +kernel)
theorem bill4 : Priced 54 1191595923503870464 122931139925338128 26 615 pick1 :=
  priced_join (by decide +kernel) seg4_0 seg4_1 seg4_2 seg4_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate05_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg5_0 : portion (spread 54 1131159848388190208 27 617 pick1) 0 = 1429448429699598139349540132928278802842687533464197386960537945 := (Fast.portion_eq 54 1131159848388190208 27 617 pick1 0).trans (by decide +kernel)
theorem seg5_1 : portion (spread 54 1131159848388190208 27 617 pick1) 500 = 51787120712964058335949128030864277575821672984409524441423740667 := (Fast.portion_eq 54 1131159848388190208 27 617 pick1 500).trans (by decide +kernel)
theorem seg5_2 : portion (spread 54 1131159848388190208 27 617 pick1) 1000 = 4360620978653543983004758893907253302943405260996889274500406 := (Fast.portion_eq 54 1131159848388190208 27 617 pick1 1000).trans (by decide +kernel)
theorem seg5_3 : portion (spread 54 1131159848388190208 27 617 pick1) 1500 = 183609561911234881407015426423344611692580489863720981 := (Fast.portion_eq 54 1131159848388190208 27 617 pick1 1500).trans (by decide +kernel)
theorem bill5 : Priced 54 1131159848388190208 122722221729181168 27 617 pick1 :=
  priced_join (by decide +kernel) seg5_0 seg5_1 seg5_2 seg5_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate06_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg6_0 : portion (spread 54 1073789006295762304 28 620 pick1) 0 = 1363153681122083121602723981599045239413816149540984800908135174 := (Fast.portion_eq 54 1073789006295762304 28 620 pick1 0).trans (by decide +kernel)
theorem seg6_1 : portion (spread 54 1073789006295762304 28 620 pick1) 500 = 51675357041367766122258409451668097204336031331050175352853429972 := (Fast.portion_eq 54 1073789006295762304 28 620 pick1 500).trans (by decide +kernel)
theorem seg6_2 : portion (spread 54 1073789006295762304 28 620 pick1) 1000 = 4531980431134555327755406706595043160472128887836577493584462 := (Fast.portion_eq 54 1073789006295762304 28 620 pick1 1000).trans (by decide +kernel)
theorem seg6_3 : portion (spread 54 1073789006295762304 28 620 pick1) 1500 = 190824752474689143502997049489757226632574546073584045 := (Fast.portion_eq 54 1073789006295762304 28 620 pick1 1500).trans (by decide +kernel)
theorem bill6 : Priced 54 1073789006295762304 122312157385971264 28 620 pick1 :=
  priced_join (by decide +kernel) seg6_0 seg6_1 seg6_2 seg6_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate08_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg8_0 : portion (spread 54 1131159848388190208 27 619 pick2) 0 = 1429448429699598139349540132928278802842687533464197386960537945 := (Fast.portion_eq 54 1131159848388190208 27 619 pick2 0).trans (by decide +kernel)
theorem seg8_1 : portion (spread 54 1131159848388190208 27 619 pick2) 500 = 54808873950959451912630903614255976201463534161127888204548736499 := (Fast.portion_eq 54 1131159848388190208 27 619 pick2 500).trans (by decide +kernel)
theorem seg8_2 : portion (spread 54 1131159848388190208 27 619 pick2) 1000 = 4771289189772859184894196631780629704212781960606629515207207 := (Fast.portion_eq 54 1131159848388190208 27 619 pick2 1000).trans (by decide +kernel)
theorem seg8_3 : portion (spread 54 1131159848388190208 27 619 pick2) 1500 = 200900860886417894394173627882965402243409032699421885 := (Fast.portion_eq 54 1131159848388190208 27 619 pick2 1500).trans (by decide +kernel)
theorem bill8 : Priced 54 1131159848388190208 129690857245159888 27 619 pick2 :=
  priced_join (by decide +kernel) seg8_0 seg8_1 seg8_2 seg8_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate09_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg9_0 : portion (spread 54 1073789006295762304 28 621 pick2) 0 = 1363153681122083121602723981599045239413816149540984800908135174 := (Fast.portion_eq 54 1073789006295762304 28 621 pick2 0).trans (by decide +kernel)
theorem seg9_1 : portion (spread 54 1073789006295762304 28 621 pick2) 500 = 54679791392182382329687243931503838929345661576515695275340271830 := (Fast.portion_eq 54 1073789006295762304 28 621 pick2 500).trans (by decide +kernel)
theorem seg9_2 : portion (spread 54 1073789006295762304 28 621 pick2) 1000 = 4958786976494800249453252558116401269781115375414191541528833 := (Fast.portion_eq 54 1073789006295762304 28 621 pick2 1000).trans (by decide +kernel)
theorem seg9_3 : portion (spread 54 1073789006295762304 28 621 pick2) 1500 = 208795536853029720621301631872734653090356145925837808 := (Fast.portion_eq 54 1073789006295762304 28 621 pick2 1500).trans (by decide +kernel)
theorem bill9 : Priced 54 1073789006295762304 129240895479478112 28 621 pick2 :=
  priced_join (by decide +kernel) seg9_0 seg9_1 seg9_2 seg9_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate12_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg12_0 : portion (spread 55 1456947539635316992 22 604 pick4) 0 = 1785406393218900086936377697107740343720739644896564654144275680 := (Fast.portion_eq 55 1456947539635316992 22 604 pick4 0).trans (by decide +kernel)
theorem seg12_1 : portion (spread 55 1456947539635316992 22 604 pick4) 500 = 48228386418194600064968386977504613626929707834322685668665262421 := (Fast.portion_eq 55 1456947539635316992 22 604 pick4 500).trans (by decide +kernel)
theorem seg12_2 : portion (spread 55 1456947539635316992 22 604 pick4) 1000 = 2598118097756071027831998022184358046865192067318792202463597 := (Fast.portion_eq 55 1456947539635316992 22 604 pick4 1000).trans (by decide +kernel)
theorem seg12_3 : portion (spread 55 1456947539635316992 22 604 pick4) 1500 = 85632728820619080656264122101122531530202616480284586 := (Fast.portion_eq 55 1456947539635316992 22 604 pick4 1500).trans (by decide +kernel)
theorem bill12 : Priced 55 1456947539635316992 115332481799499744 22 604 pick4 :=
  priced_join (by decide +kernel) seg12_0 seg12_1 seg12_2 seg12_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate13_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg13_0 : portion (spread 55 1382603783206339840 23 606 pick4) 0 = 1717869262511382170219667479740049911385022465273134037622527253 := (Fast.portion_eq 55 1382603783206339840 23 606 pick4 0).trans (by decide +kernel)
theorem seg13_1 : portion (spread 55 1382603783206339840 23 606 pick4) 500 = 48513199911226939338082156302996779364459986209335698722540190516 := (Fast.portion_eq 55 1382603783206339840 23 606 pick4 500).trans (by decide +kernel)
theorem seg13_2 : portion (spread 55 1382603783206339840 23 606 pick4) 1000 = 2722094707148400732862542120310095440752988325207356304081237 := (Fast.portion_eq 55 1382603783206339840 23 606 pick4 1000).trans (by decide +kernel)
theorem seg13_3 : portion (spread 55 1382603783206339840 23 606 pick4) 1500 = 89718902913334324818229007487190873945581533704654045 := (Fast.portion_eq 55 1382603783206339840 23 606 pick4 1500).trans (by decide +kernel)
theorem bill13 : Priced 55 1382603783206339840 115833888143373664 23 606 pick4 :=
  priced_join (by decide +kernel) seg13_0 seg13_1 seg13_2 seg13_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate14_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg14_0 : portion (spread 55 1312053570449548544 24 608 pick4) 0 = 1649417817095104159824483820176175966864300059461667234712100914 := (Fast.portion_eq 55 1312053570449548544 24 608 pick4 0).trans (by decide +kernel)
theorem seg14_1 : portion (spread 55 1312053570449548544 24 608 pick4) 500 = 48707113325157413390036090864507347834387018991517124760266313890 := (Fast.portion_eq 55 1312053570449548544 24 608 pick4 500).trans (by decide +kernel)
theorem seg14_2 : portion (spread 55 1312053570449548544 24 608 pick4) 1000 = 2846582700590391641706249015928404167870772476143822693779911 := (Fast.portion_eq 55 1312053570449548544 24 608 pick4 1000).trans (by decide +kernel)
theorem seg14_3 : portion (spread 55 1312053570449548544 24 608 pick4) 1500 = 93821927208499472725483105048431862221635890917320512 := (Fast.portion_eq 55 1312053570449548544 24 608 pick4 1500).trans (by decide +kernel)
theorem bill14 : Priced 55 1312053570449548544 116123586088314624 24 608 pick4 :=
  priced_join (by decide +kernel) seg14_0 seg14_1 seg14_2 seg14_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate15_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg15_0 : portion (spread 55 1245103327966859264 25 610 pick4) 0 = 1580597812279791262929013542569012390339114262073855152768780189 := (Fast.portion_eq 55 1245103327966859264 25 610 pick4 0).trans (by decide +kernel)
theorem seg15_1 : portion (spread 55 1245103327966859264 25 610 pick4) 500 = 48809766846123361161406375945570919979051286096155823968533971833 := (Fast.portion_eq 55 1245103327966859264 25 610 pick4 500).trans (by decide +kernel)
theorem seg15_2 : portion (spread 55 1245103327966859264 25 610 pick4) 1000 = 2971582086598138338102289707086564728524771433737975008530314 := (Fast.portion_eq 55 1245103327966859264 25 610 pick4 1000).trans (by decide +kernel)
theorem seg15_3 : portion (spread 55 1245103327966859264 25 610 pick4) 1500 = 97941801706114939622584917691434374581067330480547763 := (Fast.portion_eq 55 1245103327966859264 25 610 pick4 1500).trans (by decide +kernel)
theorem bill15 : Priced 55 1245103327966859264 116202004386120064 25 610 pick4 :=
  priced_join (by decide +kernel) seg15_0 seg15_1 seg15_2 seg15_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate16_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg16_0 : portion (spread 55 1181569359841648128 26 612 pick4) 0 = 1511878772583327403154805041024316142553223250227220309743759718 := (Fast.portion_eq 55 1181569359841648128 26 612 pick4 0).trans (by decide +kernel)
theorem seg16_1 : portion (spread 55 1181569359841648128 26 612 pick4) 500 = 48841830243402942010863106180108685738390490326907046534580886745 := (Fast.portion_eq 55 1181569359841648128 26 612 pick4 500).trans (by decide +kernel)
theorem seg16_2 : portion (spread 55 1181569359841648128 26 612 pick4) 1000 = 3097092874135831820177532979484246846632136244840677279268507 := (Fast.portion_eq 55 1181569359841648128 26 612 pick4 1000).trans (by decide +kernel)
theorem seg16_3 : portion (spread 55 1181569359841648128 26 612 pick4) 1500 = 102078526406181157631029066268545995380110238572277847 := (Fast.portion_eq 55 1181569359841648128 26 612 pick4 1500).trans (by decide +kernel)
theorem bill16 : Priced 55 1181569359841648128 116117886929630944 26 612 pick4 :=
  priced_join (by decide +kernel) seg16_0 seg16_1 seg16_2 seg16_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate17_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg17_0 : portion (spread 55 1121277343620967680 27 615 pick4) 0 = 1443662328153622369565618092711126706114912384993003723245385760 := (Fast.portion_eq 55 1121277343620967680 27 615 pick4 0).trans (by decide +kernel)
theorem seg17_1 : portion (spread 55 1121277343620967680 27 615 pick4) 500 = 48791194811992823694970145156224764191646032422733372640056045515 := (Fast.portion_eq 55 1121277343620967680 27 615 pick4 500).trans (by decide +kernel)
theorem seg17_2 : portion (spread 55 1121277343620967680 27 615 pick4) 1000 = 3223115072639969093797516697634537608045010456806339156979744 := (Fast.portion_eq 55 1121277343620967680 27 615 pick4 1000).trans (by decide +kernel)
theorem seg17_3 : portion (spread 55 1121277343620967680 27 615 pick4) 1500 = 106232101308698577073999004761458427102190426568791886 := (Fast.portion_eq 55 1121277343620967680 27 615 pick4 1500).trans (by decide +kernel)
theorem bill17 : Priced 55 1121277343620967680 115844239042155472 27 615 pick4 :=
  priced_join (by decide +kernel) seg17_0 seg17_1 seg17_2 seg17_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate18_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg18_0 : portion (spread 55 1064061852015823872 28 617 pick4) 0 = 1376289705025546136422894973559363731825952865666528565244627956 := (Fast.portion_eq 55 1064061852015823872 28 617 pick4 0).trans (by decide +kernel)
theorem seg18_1 : portion (spread 55 1064061852015823872 28 617 pick4) 500 = 48660944853190814809817177306382776321941460570629469864319221728 := (Fast.portion_eq 55 1064061852015823872 28 617 pick4 500).trans (by decide +kernel)
theorem seg18_2 : portion (spread 55 1064061852015823872 28 617 pick4) 1000 = 3349648692044815292388833905754300394159806472218693814789715 := (Fast.portion_eq 55 1064061852015823872 28 617 pick4 1000).trans (by decide +kernel)
theorem seg18_3 : portion (spread 55 1064061852015823872 28 617 pick4) 1500 = 110402526413667667838337003668993617396195809967864844 := (Fast.portion_eq 55 1064061852015823872 28 617 pick4 1500).trans (by decide +kernel)
theorem bill18 : Priced 55 1064061852015823872 115388959451953648 28 617 pick4 :=
  priced_join (by decide +kernel) seg18_0 seg18_1 seg18_2 seg18_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate20_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg20_0 : portion (spread 55 1312053570449548544 24 610 pick5) 0 = 1649417817095104159824483820176175966864300059461667234712100914 := (Fast.portion_eq 55 1312053570449548544 24 610 pick5 0).trans (by decide +kernel)
theorem seg20_1 : portion (spread 55 1312053570449548544 24 610 pick5) 500 = 51574203695948954932566441718016082843384450161554046707402149389 := (Fast.portion_eq 55 1312053570449548544 24 610 pick5 500).trans (by decide +kernel)
theorem seg20_2 : portion (spread 55 1312053570449548544 24 610 pick5) 1000 = 3106885035501316359956801005772712712227391895363939529743225 := (Fast.portion_eq 55 1312053570449548544 24 610 pick5 1000).trans (by decide +kernel)
theorem seg20_3 : portion (spread 55 1312053570449548544 24 610 pick5) 1500 = 102401216687116209894581350368721414613186147171598095 := (Fast.portion_eq 55 1312053570449548544 24 610 pick5 1500).trans (by decide +kernel)
theorem bill20 : Priced 55 1312053570449548544 122735246592989360 24 610 pick5 :=
  priced_join (by decide +kernel) seg20_0 seg20_1 seg20_2 seg20_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate21_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg21_0 : portion (spread 55 1245103327966859264 25 612 pick5) 0 = 1580597812279791262929013542569012390339114262073855152768780189 := (Fast.portion_eq 55 1245103327966859264 25 612 pick5 0).trans (by decide +kernel)
theorem seg21_1 : portion (spread 55 1245103327966859264 25 612 pick5) 500 = 51667130122339214130192422707459057181382992330515055910558251867 := (Fast.portion_eq 55 1245103327966859264 25 612 pick5 500).trans (by decide +kernel)
theorem seg21_2 : portion (spread 55 1245103327966859264 25 612 pick5) 1000 = 3243314967636389234037136693682592583050497212843835547670864 := (Fast.portion_eq 55 1245103327966859264 25 612 pick5 1000).trans (by decide +kernel)
theorem seg21_3 : portion (spread 55 1245103327966859264 25 612 pick5) 1500 = 106897821838030636749350078786597861783043084798124774 := (Fast.portion_eq 55 1245103327966859264 25 612 pick5 1500).trans (by decide +kernel)
theorem bill21 : Priced 55 1245103327966859264 122791262094822160 25 612 pick5 :=
  priced_join (by decide +kernel) seg21_0 seg21_1 seg21_2 seg21_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate22_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg22_0 : portion (spread 55 1181569359841648128 26 614 pick5) 0 = 1511878772583327403154805041024316142553223250227220309743759718 := (Fast.portion_eq 55 1181569359841648128 26 614 pick5 0).trans (by decide +kernel)
theorem seg22_1 : portion (spread 55 1181569359841648128 26 614 pick5) 500 = 51670005337464116033248476135044840686379916294362513485661710040 := (Fast.portion_eq 55 1181569359841648128 26 614 pick5 500).trans (by decide +kernel)
theorem seg22_2 : portion (spread 55 1181569359841648128 26 614 pick5) 1000 = 3380303081949976394632668638063600101566409278289702951132247 := (Fast.portion_eq 55 1181569359841648128 26 614 pick5 1000).trans (by decide +kernel)
theorem seg22_3 : portion (spread 55 1181569359841648128 26 614 pick5) 1500 = 111412818012064950296521907663160225111614277251075860 := (Fast.portion_eq 55 1181569359841648128 26 614 pick5 1500).trans (by decide +kernel)
theorem bill22 : Priced 55 1181569359841648128 122639867737465424 26 614 pick5 :=
  priced_join (by decide +kernel) seg22_0 seg22_1 seg22_2 seg22_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate23_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg23_0 : portion (spread 55 1121277343620967680 27 616 pick5) 0 = 1443662328153622369565618092711126706114912384993003723245385760 := (Fast.portion_eq 55 1121277343620967680 27 616 pick5 0).trans (by decide +kernel)
theorem seg23_1 : portion (spread 55 1121277343620967680 27 616 pick5) 500 = 51597364302345371015143075554409620111459469317211860844422591427 := (Fast.portion_eq 55 1121277343620967680 27 616 pick5 500).trans (by decide +kernel)
theorem seg23_2 : portion (spread 55 1121277343620967680 27 616 pick5) 1000 = 3517849389683269198056138469633750496113435777780198861426836 := (Fast.portion_eq 55 1121277343620967680 27 616 pick5 1000).trans (by decide +kernel)
theorem seg23_3 : portion (spread 55 1121277343620967680 27 616 pick5) 1500 = 115946205209219686981893227936939932783719841058632608 := (Fast.portion_eq 55 1121277343620967680 27 616 pick5 1500).trans (by decide +kernel)
theorem bill23 : Priced 55 1121277343620967680 122315504955291472 27 616 pick5 :=
  priced_join (by decide +kernel) seg23_0 seg23_1 seg23_2 seg23_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate24_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg24_0 : portion (spread 55 1064061852015823872 28 618 pick5) 0 = 1376289705025546136422894973559363731825952865666528565244627956 := (Fast.portion_eq 55 1064061852015823872 28 618 pick5 0).trans (by decide +kernel)
theorem seg24_1 : portion (spread 55 1064061852015823872 28 618 pick5) 500 = 51455135838774284302196573695707253201388716853604996041393390836 := (Fast.portion_eq 55 1064061852015823872 28 618 pick5 500).trans (by decide +kernel)
theorem seg24_2 : portion (spread 55 1064061852015823872 28 618 pick5) 1000 = 3655953902670423399327695508087876750543477683056891068218525 := (Fast.portion_eq 55 1064061852015823872 28 618 pick5 1000).trans (by decide +kernel)
theorem seg24_3 : portion (spread 55 1064061852015823872 28 618 pick5) 1500 = 120497983429495406556412943305392697314356902138999513 := (Fast.portion_eq 55 1064061852015823872 28 618 pick5 1500).trans (by decide +kernel)
theorem bill24 : Priced 55 1064061852015823872 121832631494285568 28 618 pick5 :=
  priced_join (by decide +kernel) seg24_0 seg24_1 seg24_2 seg24_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate27_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg27_0 : portion (spread 56 1524846151676916480 21 598 pick7) 0 = 1873993564609171894069959257591646760410042211099976473661582438 := (Fast.portion_eq 56 1524846151676916480 21 598 pick7 0).trans (by decide +kernel)
theorem seg27_1 : portion (spread 56 1524846151676916480 21 598 pick7) 500 = 44985806081477220878030631029578860263827253745968100324008129899 := (Fast.portion_eq 56 1524846151676916480 21 598 pick7 500).trans (by decide +kernel)
theorem seg27_2 : portion (spread 56 1524846151676916480 21 598 pick7) 1000 = 1802257672733695333015292106216669403651382097068972568046166 := (Fast.portion_eq 56 1524846151676916480 21 598 pick7 1000).trans (by decide +kernel)
theorem seg27_3 : portion (spread 56 1524846151676916480 21 598 pick7) 1500 = 46491266056785326954281849387518082947399008413304900 := (Fast.portion_eq 56 1524846151676916480 21 598 pick7 1500).trans (by decide +kernel)
theorem bill27 : Priced 56 1524846151676916480 108057918287011728 21 598 pick7 :=
  priced_join (by decide +kernel) seg27_0 seg27_1 seg27_2 seg27_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate28_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg28_0 : portion (spread 56 1446567517526958336 22 600 pick7) 0 = 1806543641615404528391645060162055011346819177684030229691502554 := (Fast.portion_eq 56 1446567517526958336 22 600 pick7 0).trans (by decide +kernel)
theorem seg28_1 : portion (spread 56 1446567517526958336 22 600 pick7) 500 = 45333773820181118298745240170418638464889865649281693213054399545 := (Fast.portion_eq 56 1446567517526958336 22 600 pick7 500).trans (by decide +kernel)
theorem seg28_2 : portion (spread 56 1446567517526958336 22 600 pick7) 1000 = 1892105769209962787443243176464708861334782631653006535145132 := (Fast.portion_eq 56 1446567517526958336 22 600 pick7 1000).trans (by decide +kernel)
theorem seg28_3 : portion (spread 56 1446567517526958336 22 600 pick7) 1500 = 48808984772795637206865598504355315515971223769139188 := (Fast.portion_eq 56 1446567517526958336 22 600 pick7 1500).trans (by decide +kernel)
theorem bill28 : Priced 56 1446567517526958336 108705070799084784 22 600 pick7 :=
  priced_join (by decide +kernel) seg28_0 seg28_1 seg28_2 seg28_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate29_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg29_0 : portion (spread 56 1372307350786301184 23 603 pick7) 0 = 1737594901782518256853293284187946888202682087286097304914198764 := (Fast.portion_eq 56 1372307350786301184 23 603 pick7 0).trans (by decide +kernel)
theorem seg29_1 : portion (spread 56 1372307350786301184 23 603 pick7) 500 = 45585165432286418892319659199332441255544144678555884832368129324 := (Fast.portion_eq 56 1372307350786301184 23 603 pick7 500).trans (by decide +kernel)
theorem seg29_2 : portion (spread 56 1372307350786301184 23 603 pick7) 1000 = 1982319919099912271951120098360839106906239989746109415806636 := (Fast.portion_eq 56 1372307350786301184 23 603 pick7 1000).trans (by decide +kernel)
theorem seg29_3 : portion (spread 56 1372307350786301184 23 603 pick7) 1500 = 51136144298241595811495477811779401364893254860917247 := (Fast.portion_eq 56 1372307350786301184 23 603 pick7 1500).trans (by decide +kernel)
theorem bill29 : Priced 56 1372307350786301184 109126078732537472 23 603 pick7 :=
  priced_join (by decide +kernel) seg29_0 seg29_1 seg29_2 seg29_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate30_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg30_0 : portion (spread 56 1301859361699071488 24 605 pick7) 0 = 1667784832992596658003006208139799959310764043825191157196028422 := (Fast.portion_eq 56 1301859361699071488 24 605 pick7 0).trans (by decide +kernel)
theorem seg30_1 : portion (spread 56 1301859361699071488 24 605 pick7) 500 = 45742927547512376650936850391555879411160669327820369266894726441 := (Fast.portion_eq 56 1301859361699071488 24 605 pick7 500).trans (by decide +kernel)
theorem seg30_2 : portion (spread 56 1301859361699071488 24 605 pick7) 1000 = 2072900126893019531259418913812981894492785679877602265882125 := (Fast.portion_eq 56 1301859361699071488 24 605 pick7 1000).trans (by decide +kernel)
theorem seg30_3 : portion (spread 56 1301859361699071488 24 605 pick7) 1500 = 53472744633123337118247184743367241102840485368684795 := (Fast.portion_eq 56 1301859361699071488 24 605 pick7 1500).trans (by decide +kernel)
theorem bill30 : Priced 56 1301859361699071488 109329206499853408 24 605 pick7 :=
  priced_join (by decide +kernel) seg30_0 seg30_1 seg30_2 seg30_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate31_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg31_0 : portion (spread 56 1235027850482434816 25 607 pick7) 0 = 1597663677393295456212864152535657718145352745671692677548385928 := (Fast.portion_eq 56 1235027850482434816 25 607 pick7 0).trans (by decide +kernel)
theorem seg31_1 : portion (spread 56 1235027850482434816 25 607 pick7) 500 = 45825510104651579739753318652112671389223598065990861602977029886 := (Fast.portion_eq 56 1235027850482434816 25 607 pick7 500).trans (by decide +kernel)
theorem seg31_2 : portion (spread 56 1235027850482434816 25 607 pick7) 1000 = 2163846397316410567176861304685019286400338555844915181897543 := (Fast.portion_eq 56 1235027850482434816 25 607 pick7 1000).trans (by decide +kernel)
theorem seg31_3 : portion (spread 56 1235027850482434816 25 607 pick7) 1500 = 55818785777441000803058393793245654884498649194152521 := (Fast.portion_eq 56 1235027850482434816 25 607 pick7 1500).trans (by decide +kernel)
theorem bill31 : Priced 56 1235027850482434816 109358265535476128 25 607 pick7 :=
  priced_join (by decide +kernel) seg31_0 seg31_1 seg31_2 seg31_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate32_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg32_0 : portion (spread 56 1171627163687833600 26 609 pick7) 0 = 1527703997116068563001188149951218220699940794396154987229744220 := (Fast.portion_eq 56 1171627163687833600 26 609 pick7 0).trans (by decide +kernel)
theorem seg32_1 : portion (spread 56 1171627163687833600 26 609 pick7) 500 = 45828078496272329882395960986992537883817517259144895662740779144 := (Fast.portion_eq 56 1171627163687833600 26 609 pick7 500).trans (by decide +kernel)
theorem seg32_2 : portion (spread 56 1171627163687833600 26 609 pick7) 1000 = 2255158735347814891484462826243041012033776791593320962018950 := (Fast.portion_eq 56 1171627163687833600 26 609 pick7 1000).trans (by decide +kernel)
theorem seg32_3 : portion (spread 56 1171627163687833600 26 609 pick7) 1500 = 58174267731194732305479569436065444685490383649601839 := (Fast.portion_eq 56 1171627163687833600 26 609 pick7 1500).trans (by decide +kernel)
theorem bill32 : Priced 56 1171627163687833600 109203197647724528 26 609 pick7 :=
  priced_join (by decide +kernel) seg32_0 seg32_1 seg32_2 seg32_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate33_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg33_0 : portion (spread 56 1111481178464736640 27 612 pick7) 0 = 1458309255456444578313588792996022595497303217464234687590979435 := (Fast.portion_eq 56 1111481178464736640 27 612 pick7 0).trans (by decide +kernel)
theorem seg33_1 : portion (spread 56 1111481178464736640 27 612 pick7) 500 = 45749205027139743860600025266498118915354015117127652471536568903 := (Fast.portion_eq 56 1111481178464736640 27 612 pick7 500).trans (by decide +kernel)
theorem seg33_2 : portion (spread 56 1111481178464736640 27 612 pick7) 1000 = 2346837146229194429396149437563507780450657318669622549471452 := (Fast.portion_eq 56 1111481178464736640 27 612 pick7 1000).trans (by decide +kernel)
theorem seg33_3 : portion (spread 56 1111481178464736640 27 612 pick7) 1500 = 60539190494384683277915622230851171318039668382220866 := (Fast.portion_eq 56 1111481178464736640 27 612 pick7 1500).trans (by decide +kernel)
theorem bill33 : Priced 56 1111481178464736640 108861641118563520 27 612 pick7 :=
  priced_join (by decide +kernel) seg33_0 seg33_1 seg33_2 seg33_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate34_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg34_0 : portion (spread 56 1054422813305982592 28 614 pick7) 0 = 1389821516744633174521379118538523638051248650612889538023466264 := (Fast.portion_eq 56 1054422813305982592 28 614 pick7 0).trans (by decide +kernel)
theorem seg34_1 : portion (spread 56 1054422813305982592 28 614 pick7) 500 = 45598846536573510607778224246702816562486925372290390024285210728 := (Fast.portion_eq 56 1054422813305982592 28 614 pick7 500).trans (by decide +kernel)
theorem seg34_2 : portion (spread 56 1054422813305982592 28 614 pick7) 1000 = 2438881635481083479166417120298326396435870369979761402199447 := (Fast.portion_eq 56 1054422813305982592 28 614 pick7 1000).trans (by decide +kernel)
theorem seg34_3 : portion (spread 56 1054422813305982592 28 614 pick7) 1500 = 62913554067011012048014248703738257648288959888498581 := (Fast.portion_eq 56 1054422813305982592 28 614 pick7 1500).trans (by decide +kernel)
theorem bill34 : Priced 56 1054422813305982592 108357343602977120 28 614 pick7 :=
  priced_join (by decide +kernel) seg34_0 seg34_1 seg34_2 seg34_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate36_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg36_0 : portion (spread 56 1446567517526958336 22 602 pick8) 0 = 1806543641615404528391645060162055011346819177684030229691502554 := (Fast.portion_eq 56 1446567517526958336 22 602 pick8 0).trans (by decide +kernel)
theorem seg36_1 : portion (spread 56 1446567517526958336 22 602 pick8) 500 = 48038836994911091698949748651846716531448685050241735416733677594 := (Fast.portion_eq 56 1446567517526958336 22 602 pick8 500).trans (by decide +kernel)
theorem seg36_2 : portion (spread 56 1446567517526958336 22 602 pick8) 1000 = 2070295602019246752403273042312243111636093788115085968704025 := (Fast.portion_eq 56 1446567517526958336 22 602 pick8 1000).trans (by decide +kernel)
theorem seg36_3 : portion (spread 56 1446567517526958336 22 602 pick8) 1500 = 53405535951429801311767009257138401377393705596206862 := (Fast.portion_eq 56 1446567517526958336 22 602 pick8 1500).trans (by decide +kernel)
theorem bill36 : Priced 56 1446567517526958336 114942932687874832 22 602 pick8 :=
  priced_join (by decide +kernel) seg36_0 seg36_1 seg36_2 seg36_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate37_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg37_0 : portion (spread 56 1372307350786301184 23 604 pick8) 0 = 1737594901782518256853293284187946888202682087286097304914198764 := (Fast.portion_eq 56 1372307350786301184 23 604 pick8 0).trans (by decide +kernel)
theorem seg37_1 : portion (spread 56 1372307350786301184 23 604 pick8) 500 = 48285203103083200177867878316683102692221074059610113711156052543 := (Fast.portion_eq 56 1372307350786301184 23 604 pick8 500).trans (by decide +kernel)
theorem seg37_2 : portion (spread 56 1372307350786301184 23 604 pick8) 1000 = 2169005767726077145594687110075261765463289185143073026508525 := (Fast.portion_eq 56 1372307350786301184 23 604 pick8 1000).trans (by decide +kernel)
theorem seg37_3 : portion (spread 56 1372307350786301184 23 604 pick8) 1500 = 55951854058219173195755171675782434636032087423249833 := (Fast.portion_eq 56 1372307350786301184 23 604 pick8 1500).trans (by decide +kernel)
theorem bill37 : Priced 56 1372307350786301184 115352372188666128 23 604 pick8 :=
  priced_join (by decide +kernel) seg37_0 seg37_1 seg37_2 seg37_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate38_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg38_0 : portion (spread 56 1301859361699071488 24 607 pick8) 0 = 1667784832992596658003006208139799959310764043825191157196028422 := (Fast.portion_eq 56 1301859361699071488 24 607 pick8 0).trans (by decide +kernel)
theorem seg38_1 : portion (spread 56 1301859361699071488 24 607 pick8) 500 = 48438799526892422025077408376868451740731308758453266989415051171 := (Fast.portion_eq 56 1301859361699071488 24 607 pick8 500).trans (by decide +kernel)
theorem seg38_2 : portion (spread 56 1301859361699071488 24 607 pick8) 1000 = 2268116473231609089577340630686765056020560500438829832698793 := (Fast.portion_eq 56 1301859361699071488 24 607 pick8 1000).trans (by decide +kernel)
theorem seg38_3 : portion (spread 56 1301859361699071488 24 607 pick8) 1500 = 58508502055910603597193032785024517390168219475143068 := (Fast.portion_eq 56 1301859361699071488 24 607 pick8 1500).trans (by decide +kernel)
theorem bill38 : Priced 56 1301859361699071488 115545914195561632 24 607 pick8 :=
  priced_join (by decide +kernel) seg38_0 seg38_1 seg38_2 seg38_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate39_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg39_0 : portion (spread 56 1235027850482434816 25 609 pick8) 0 = 1597663677393295456212864152535657718145352745671692677548385928 := (Fast.portion_eq 56 1235027850482434816 25 609 pick8 0).trans (by decide +kernel)
theorem seg39_1 : portion (spread 56 1235027850482434816 25 609 pick8) 500 = 48497060240861619092396513316848337299069289437251288424428038723 := (Fast.portion_eq 56 1235027850482434816 25 609 pick8 500).trans (by decide +kernel)
theorem seg39_2 : portion (spread 56 1235027850482434816 25 609 pick8) 1000 = 2367627724195239911379098424451401833519597366456246757892011 := (Fast.portion_eq 56 1235027850482434816 25 609 pick8 1000).trans (by decide +kernel)
theorem seg39_3 : portion (spread 56 1235027850482434816 25 609 pick8) 1500 = 61075479944504259738506222127797113964454374976550601 := (Fast.portion_eq 56 1235027850482434816 25 609 pick8 1500).trans (by decide +kernel)
theorem bill39 : Priced 56 1235027850482434816 115518910628637824 25 609 pick8 :=
  priced_join (by decide +kernel) seg39_0 seg39_1 seg39_2 seg39_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate40_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg40_0 : portion (spread 56 1171627163687833600 26 611 pick8) 0 = 1527703997116068563001188149951218220699940794396154987229744220 := (Fast.portion_eq 56 1171627163687833600 26 611 pick8 0).trans (by decide +kernel)
theorem seg40_1 : portion (spread 56 1171627163687833600 26 611 pick8) 500 = 48476546088707332386802854374453595984762266124688050238208771377 := (Fast.portion_eq 56 1171627163687833600 26 611 pick8 500).trans (by decide +kernel)
theorem seg40_2 : portion (spread 56 1171627163687833600 26 611 pick8) 1000 = 2467539526576393811425812944693205865689969785014243752316211 := (Fast.portion_eq 56 1171627163687833600 26 611 pick8 1000).trans (by decide +kernel)
theorem seg40_3 : portion (spread 56 1171627163687833600 26 611 pick8) 1500 = 63652787724000315742466475650587630396882093188192467 := (Fast.portion_eq 56 1171627163687833600 26 611 pick8 1500).trans (by decide +kernel)
theorem bill40 : Priced 56 1171627163687833600 115310637847698688 26 611 pick8 :=
  priced_join (by decide +kernel) seg40_0 seg40_1 seg40_2 seg40_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate41_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg41_0 : portion (spread 56 1111481178464736640 27 613 pick8) 0 = 1458309255456444578313588792996022595497303217464234687590979435 := (Fast.portion_eq 56 1111481178464736640 27 613 pick8 0).trans (by decide +kernel)
theorem seg41_1 : portion (spread 56 1111481178464736640 27 613 pick8) 500 = 48383365082108028270563382984389958747660059725304787672962218100 := (Fast.portion_eq 56 1111481178464736640 27 613 pick8 500).trans (by decide +kernel)
theorem seg41_2 : portion (spread 56 1111481178464736640 27 613 pick8) 1000 = 2567851886650838623404679213071824348691765727930568705974323 := (Fast.portion_eq 56 1111481178464736640 27 613 pick8 1000).trans (by decide +kernel)
theorem seg41_3 : portion (spread 56 1111481178464736640 27 613 pick8) 1500 = 66240425394398953169972597652795999174383613214016333 := (Fast.portion_eq 56 1111481178464736640 27 613 pick8 1500).trans (by decide +kernel)
theorem bill41 : Priced 56 1111481178464736640 114936110291823536 27 613 pick8 :=
  priced_join (by decide +kernel) seg41_0 seg41_1 seg41_2 seg41_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end
