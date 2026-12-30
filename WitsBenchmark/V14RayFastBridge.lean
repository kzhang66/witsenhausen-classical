/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14RayLowFalse_M

public import WitsBenchmark.V14RayTightPrice













/- Source module: V14RaySubset_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

theorem one_low (i : Bool) (h : lowTest i n = true) :
    request (L i) (44490+n) (peak (L i) (44490+n) 40) + 0.000031 ≤ lowBill i n := by
  unfold lowTest at h
  have he := real_charge h (by norm_num [lowDen])
  refine le_trans ?_ (cost_low i n)
  unfold lowDen at he
  push_cast at he
  linarith only [he]

theorem one_high (i : Bool) (h : highTest i m n = true) :
    request (H i m) (49500+n) (peak (H i m) (49500+n) 200) + 0.000062 ≤ highBill i m n := by
  unfold highTest at h
  have he := real_charge h (by norm_num [highDen])
  refine le_trans ?_ (cost_high i m n)
  unfold highDen at he
  push_cast at he
  linarith only [he]

def Interior := ∀ i,
  (∀ n, 81 ≤ n → n < 630 → ¬(i = false ∧ n = 376) → ¬(i = true ∧ n = 384) →
    lowTest i n = true) ∧
  (∀ m ≤ 9, ∀ n, 4200 < n → n < 5640 → ¬(i = false ∧ m = 0 ∧ n = 5398) →
    ¬(i = true ∧ m = 1 ∧ n = 4760) → highTest i m n = true)





theorem remaining_count :
    (630-81)*2-2 + ((5640-4201)*20-2) = (29874:ℕ) ∧
    ((630-81)*2-2)*7500 + ((5640-4201)*20-2)*600 = (25486800:ℕ) := by decide +kernel

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayRectTests -/
@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Box
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000
set_option Elab.async false

theorem head00 : headOK 0 1500 200 100 1 = true := by decide +kernel
theorem head01 : headOK 1500 2500 240 60 2 = true := by decide +kernel
theorem head02 : headOK 2500 2900 240 60 3 = true := by decide +kernel
theorem head03 : headOK 2900 3200 240 40 4 = true := by decide +kernel
theorem head04 : headOK 3200 3400 270 30 5 = true := by decide +kernel
theorem head05 : headOK 3400 3550 225 25 8 = true := by decide +kernel
theorem head06 : headOK 3550 3650 260 20 8 = true := by decide +kernel
theorem head07 : headOK 3650 3730 285 15 9 = true := by decide +kernel
theorem head08 : headOK 3730 3800 225 15 16 = true := by decide +kernel
theorem head09 : headOK 3800 3850 264 12 14 = true := by decide +kernel
theorem head10 : headOK 3850 3900 260 10 18 = true := by decide +kernel
theorem head11 : headOK 3900 3930 250 10 20 = true := by decide +kernel
theorem head12 : headOK 3930 3960 272 8 22 = true := by decide +kernel
theorem head13 : headOK 3960 3990 282 6 26 = true := by decide +kernel
theorem head14 : headOK 3990 4010 282 6 27 = true := by decide +kernel
theorem head15 : headOK 4010 4030 258 6 33 = true := by decide +kernel
theorem head16 : headOK 4030 4050 265 5 38 = true := by decide +kernel
theorem head17 : headOK 4050 4070 272 4 45 = true := by decide +kernel
theorem head18 : headOK 4070 4090 232 4 61 = true := by decide +kernel
theorem head19 : headOK 4090 4100 252 4 53 = true := by decide +kernel
theorem head20 : headOK 4100 4110 156 4 92 = true := by decide +kernel
theorem head21 : headOK 4110 4120 264 3 65 = true := by decide +kernel
theorem head22 : headOK 4120 4130 243 3 76 = true := by decide +kernel
theorem head23 : headOK 4130 4140 272 2 91 = true := by decide +kernel
theorem head24 : headOK 4140 4150 262 2 100 = true := by decide +kernel
theorem head25 : headOK 4150 4160 236 2 120 = true := by decide +kernel
theorem head26 : headOK 4160 4170 273 1 183 = true := by decide +kernel
theorem head27 : headOK 4170 4180 261 1 202 = true := by decide +kernel
theorem head28 : headOK 4180 4190 236 1 243 = true := by decide +kernel
theorem head29 : headOK 4190 4195 253 1 216 = true := by decide +kernel
theorem head30 : headOK 4195 4200 238 1 240 = true := by decide +kernel

theorem head_range : span highGoal 0 4200 :=
  (join (join (join (join (head_span head00) (join (head_span head01) (head_span head02))) (join (join (head_span head03) (head_span head04)) (join (head_span head05) (head_span head06)))) (join (join (join (head_span head07) (head_span head08)) (join (head_span head09) (head_span head10))) (join (join (head_span head11) (head_span head12)) (join (head_span head13) (head_span head14))))) (join (join (join (join (head_span head15) (head_span head16)) (join (head_span head17) (head_span head18))) (join (join (head_span head19) (head_span head20)) (join (head_span head21) (head_span head22)))) (join (join (join (head_span head23) (head_span head24)) (join (head_span head25) (head_span head26))) (join (join (head_span head27) (head_span head28)) (join (head_span head29) (head_span head30))))))

theorem tail00 : tailOK 5640 5643 305 1 222 = true := by decide +kernel
theorem tail01 : tailOK 5643 5647 323 1 192 = true := by decide +kernel
theorem tail02 : tailOK 5647 5653 332 1 177 = true := by decide +kernel
theorem tail03 : tailOK 5653 5660 349 1 151 = true := by decide +kernel
theorem tail04 : tailOK 5660 5670 316 2 102 = true := by decide +kernel
theorem tail05 : tailOK 5670 5680 321 3 65 = true := by decide +kernel
theorem tail06 : tailOK 5680 5700 336 3 58 = true := by decide +kernel
theorem tail07 : tailOK 5700 5740 324 4 49 = true := by decide +kernel
theorem tail08 : tailOK 5740 5800 330 10 19 = true := by decide +kernel
theorem tail09 : tailOK 5800 5844 390 30 3 = true := by decide +kernel

theorem tail_range : span highGoal 5640 5844 :=
  (join (join (join (tail_span tail00) (tail_span tail01)) (join (tail_span tail02) (join (tail_span tail03) (tail_span tail04)))) (join (join (tail_span tail05) (tail_span tail06)) (join (tail_span tail07) (join (tail_span tail08) (tail_span tail09)))))

theorem low00 : lowOK 630 635 2100 25 116 = true := by decide +kernel
theorem low01 : lowOK 635 640 2080 40 75 = true := by decide +kernel
theorem low02 : lowOK 640 650 2080 40 75 = true := by decide +kernel
theorem low03 : lowOK 650 670 2080 40 74 = true := by decide +kernel
theorem low04 : lowOK 670 700 2280 60 43 = true := by decide +kernel
theorem low05 : lowOK 700 750 2475 75 30 = true := by decide +kernel
theorem low06 : lowOK 750 820 2550 150 15 = true := by decide +kernel
theorem low07 : lowOK 820 920 2250 250 11 = true := by decide +kernel
theorem low08 : lowOK 920 1050 2700 300 6 = true := by decide +kernel
theorem low09 : lowOK 1050 1250 3000 375 4 = true := by decide +kernel
theorem low10 : lowOK 1250 1550 3000 500 4 = true := by decide +kernel
theorem low11 : lowOK 1550 2100 3500 500 3 = true := by decide +kernel
theorem low12 : lowOK 2100 2800 4000 500 2 = true := by decide +kernel
theorem low13 : lowOK 2800 3900 4500 750 1 = true := by decide +kernel
theorem low14 : lowOK 3900 5010 4500 375 3 = true := by decide +kernel

theorem low_range : span lowGoal 630 5010 :=
  (join (join (join (low_span low00) (join (low_span low01) (low_span low02))) (join (join (low_span low03) (low_span low04)) (join (low_span low05) (low_span low06)))) (join (join (join (low_span low07) (low_span low08)) (join (low_span low09) (low_span low10))) (join (join (low_span low11) (low_span low12)) (join (low_span low13) (low_span low14)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Box
end

/- Source module: V14RayLocalTest -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
def packSite : Bool → ℕ → ℕ
  | false, 0 => 0x156b15601555154a153f1535152a15201516150c150214f814ef14e514dc14d214c914c014b714ae14a5149c1494148b1483147a1472146a146214591452144a1442143a1432142b1423141c1415140d140613ff13f813f113ea13e313dc13d513cf13c813c213bb13b513ae13a813a1139b1395138f13891383137d13771371136b13651360135a1354134f13491343133e13381333132e13281323131e13191313130e1309130412ff12fa12f512f012eb12e612e112dd12d812d312ce12ca12c512c112bc12b712b312ae12aa12a512a1129d129812941290128b12871283127f127a12761272126e126a12661262125e125a12561252124e124a12461242123f123b12371233122f122c122812241220121d121912161212120e120b12071204120011fd11f911f611f211ef11eb11e811e511e111de11db11d711d411d111cd11ca11c711c411c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117d117a117711741171116e116c1169116611631160115d115b11581155
  | false, 1 => 0x156c15611557154c15411537152c15221518150e150414fa14f114e714de14d414cb14c214b914b014a7149e1496148d1485147c1474146c1464145c1454144c1444143c1435142d1426141e141714101409140113fa13f313ec13e513df13d813d113cb13c413be13b713b113aa13a4139e13981391138b1385137f13791374136e13681362135c13571351134c13461341133b13361330132b13261320131b13161311130c1307130212fd12f812f312ee12e912e412df12db12d612d112cd12c812c312bf12ba12b612b112ad12a812a4129f129b12971292128e128a12861282127d127912751271126d126912651261125d125912551251124d124912451241123e123a12361232122f122b122712231220121c121912151211120e120a12071203120011fc11f911f511f211ee11eb11e811e411e111de11da11d711d411d011cd11ca11c711c311c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117d117a117711741172116f116c1169116611631161115e115b1158
  | false, 2 => 0x156e15631558154e15431539152e1524151a1510150614fc14f314e914e014d614cd14c414bb14b214a914a11498148f1487147f1476146e1466145e1456144e1446143f143714301428142114191412140b140413fd13f613ef13e813e113da13d413cd13c713c013ba13b313ad13a713a0139a1394138e13881382137c13761370136a1365135f13591354134e13491343133e13381333132e13281323131e13191314130f1309130412ff12fa12f612f112ec12e712e212dd12d912d412cf12cb12c612c212bd12b812b412b012ab12a712a2129e129a12951291128d128912841280127c127812741270126c126812641260125c125812541250124c124812441241123d123912351232122e122a12261223121f121b121812141211120d120a1206120311ff11fc11f811f511f111ee11eb11e711e411e111dd11da11d711d311d011cd11ca11c611c311c011bd11ba11b711b311b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117d117a117811751172116f116c1169116711641161115e115b
  | false, 3 => 0x15701565155a15501545153b15301526151c1512150814fe14f514eb14e214d814cf14c614bd14b414ab14a3149a1492148914811479147014681460145814501449144114391432142a1423141c1414140d140613ff13f813f113ea13e413dd13d613d013c913c213bc13b613af13a913a3139d13971390138a1384137f13791373136d13671362135c13561351134b13461340133b13361330132b13261321131b13161311130c1307130212fd12f812f312ef12ea12e512e012dc12d712d212ce12c912c412c012bb12b712b212ae12aa12a512a1129c129812941290128b12871283127f127b12771273126f126b12671263125f125b12571253124f124b124712441240123c123812341231122d122912261222121e121b121712141210120d12091206120211ff11fb11f811f411f111ee11ea11e711e411e011dd11da11d611d311d011cd11c911c611c311c011bd11ba11b711b311b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117e117b117811751172116f116c116a116711641161115f
  | false, 4 => 0x15721567155c15511547153c15321528151e1514150a150014f714ed14e414db14d114c814bf14b614ae14a5149c1494148b1483147b1473146b1463145b1453144b1443143c1434142d1425141e141714101409140213fb13f413ed13e613df13d913d213cb13c513bf13b813b213ac13a5139f13991393138d13871381137b13751370136a1364135f13591353134e13481343133e13381333132e13291323131e13191314130f130a1305130012fb12f612f112ed12e812e312de12da12d512d012cc12c712c312be12ba12b512b112ac12a812a4129f129b12971293128e128a12861282127e127a12761272126d126912651262125e125a12561252124e124a12461243123f123b123712341230122c122912251221121e121a121712131210120c12091205120211fe11fb11f711f411f111ed11ea11e711e311e011dd11d911d611d311d011cd11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611841181117e117b1178117511721170116d116a116711641162
  | false, 5 => 0x15741569155e15531549153e1534152a15201516150c150214f914ef14e614dd14d314ca14c114b814b014a7149e1496148e1485147d1475146d1465145d1455144d1446143e1437142f1428142014191412140b140413fd13f613ef13e813e213db13d413ce13c713c113bb13b413ae13a813a2139c13961390138a1384137e13781372136d13671361135c13561351134b13461340133b13361330132b13261321131c13171312130d1308130312fe12f912f412ef12eb12e612e112dc12d812d312cf12ca12c512c112bc12b812b412af12ab12a612a2129e129a12951291128d128912851281127d127812741270126c126812641261125d125912551251124d124912461242123e123a12371233122f122c122812241221121d121a12161213120f120c12081205120111fe11fa11f711f411f011ed11ea11e611e311e011dd11d911d611d311d011cc11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a1119e119b119811951192118f118c118a118711841181117e117b1178117611731170116d116a11681165
  | false, 6 => 0x1576156b15601555154b15401536152c15221518150e150414fb14f114e814df14d514cc14c314bb14b214a914a1149814901487147f1477146f1467145f145714501448144014391431142a1423141c1414140d140613ff13f813f213eb13e413de13d713d013ca13c413bd13b713b113aa13a4139e13981392138c13861380137b1375136f13691364135e13591353134e13481343133e13381333132e13291324131e13191314130f130a1305130112fc12f712f212ed12e912e412df12db12d612d112cd12c812c412bf12bb12b612b212ae12a912a512a1129c129812941290128c12881283127f127b12771273126f126b126712631260125c125812541250124c124912451241123d123a12361232122f122b122712241220121d121912161212120f120b12081204120111fd11fa11f711f311f011ed11e911e611e311e011dc11d911d611d311cf11cc11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a1119e119b1198119511931190118d118a118711841181117e117b1179117611731170116d116b1168
  | false, 7 => 0x1577156c15621557154d15421538152e1524151a1510150614fd14f314ea14e114d814cf14c614bd14b414ab14a3149a1492148a14811479147114691461145a1452144a1443143b1434142c1425141e141714101409140213fb13f413ed13e713e013d913d313cc13c613c013b913b313ad13a713a1139b1395138f13891383137d13771372136c13661361135b13561350134b13461340133b13361331132b13261321131c13171312130d1308130312fe12fa12f512f012eb12e712e212dd12d912d412d012cb12c712c212be12b912b512b112ac12a812a4129f129b12971293128f128a12861282127e127a12761272126e126a12661262125f125b12571253124f124b124812441240123d123912351232122e122a122712231220121c121912151212120e120b12071204120011fd11fa11f611f311f011ec11e911e611e311df11dc11d911d611d311cf11cc11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a1119e119b1199119611931190118d118a118711841181117f117c1179117611731171116e116b
  | false, 8 => 0x1579156e15641559154e1544153a15301526151c1512150814ff14f514ec14e314da14d114c814bf14b614ad14a5149c1494148c1484147c1474146c1464145c1454144d1445143e1436142f1428142014191412140b140413fd13f713f013e913e213dc13d513cf13c913c213bc13b613af13a913a3139d13971391138b13861380137a1374136f13691364135e13591353134e13481343133e13381333132e13291324131f131a13151310130b1306130112fc12f812f312ee12e912e512e012db12d712d212ce12c912c512c012bc12b812b312af12ab12a612a2129e129a12961291128d128912851281127d127912751271126d126912651261125e125a12561252124e124b124712431240123c123812351231122d122a12261223121f121c121812151211120e120a12071203120011fd11f911f611f311ef11ec11e911e611e211df11dc11d911d611d211cf11cc11c911c611c311c011bd11ba11b611b311b011ad11aa11a711a411a2119f119c1199119611931190118d118a118711851182117f117c1179117711741171116e
  | false, 9 => 0x157b15701565155b15501546153c15321528151e1514150a150114f714ee14e514dc14d314ca14c114b814b014a7149f1496148e1486147e1476146e1466145e1457144f1447144014381431142a1423141c1415140e1407140013f913f213ec13e513de13d813d113cb13c513be13b813b213ac13a613a0139a1394138e13881382137d13771371136c13661361135b13561350134b13461340133b13361331132c13271322131d13181313130e1309130412ff12fa12f612f112ec12e812e312de12da12d512d112cc12c812c312bf12bb12b612b212ae12a912a512a1129d129812941290128c128812841280127c127812741270126c126812641261125d125912551251124e124a12461242123f123b123812341230122d122912261222121f121b121812141211120d120a12061203120011fc11f911f611f211ef11ec11e911e511e211df11dc11d911d511d211cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611931190118d118b118811851182117f117c117a117711741171
  | true, 0 => 0x156e15631558154e15431538152e1524151a1510150614fc14f214e914e014d614cd14c414bb14b214a914a01498148f1487147e1476146e1466145e1456144e1446143f1437142f1428142114191412140b140413fd13f613ef13e813e113da13d413cd13c613c013b913b313ad13a613a0139a1394138e13881382137c13761370136a1365135f13591354134e13491343133e13381333132e13281323131e13191314130e1309130412ff12fa12f612f112ec12e712e212dd12d912d412cf12cb12c612c212bd12b912b412b012ab12a712a2129e129a12951291128d128912841280127c127812741270126c126812641260125c125812541250124c124812441241123d123912351232122e122a12271223121f121c121812141211120d120a1206120311ff11fc11f811f511f211ee11eb11e711e411e111dd11da11d711d411d011cd11ca11c711c311c011bd11ba11b711b411b111ad11aa11a711a411a1119e119b119811951192118f118c1189118611831180117e117b117811751172116f116c116a116711641161115e115c
  | true, 1 => 0x15701565155a154f1545153a15301526151c1512150814fe14f514eb14e214d814cf14c614bd14b414ab14a3149a1491148914811478147014681460145814501449144114391432142a1423141c1414140d140613ff13f813f113ea13e313dd13d613cf13c913c213bc13b613af13a913a3139d13961390138a1384137e13791373136d13671362135c13561351134b13461340133b13361330132b13261321131b13161311130c1307130212fd12f812f312ef12ea12e512e012dc12d712d212ce12c912c412c012bb12b712b212ae12aa12a512a1129d129812941290128b12871283127f127b12771273126f126b12671263125f125b12571253124f124b124712441240123c123812351231122d122912261222121f121b121712141210120d12091206120211ff11fb11f811f511f111ee11ea11e711e411e011dd11da11d711d311d011cd11ca11c611c311c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b119811951192118f118c1189118611841181117e117b1178117511721170116d116a116711641162115f
  | true, 2 => 0x15721567155c15511547153c15321528151e1514150a150014f714ed14e414da14d114c814bf14b614ad14a5149c1494148b1483147b1472146a1462145a1453144b1443143c1434142d1425141e141714101408140113fa13f413ed13e613df13d913d213cb13c513be13b813b213ab13a5139f13991393138d13871381137b13751370136a1364135f13591353134e13481343133e13381333132e13281323131e13191314130f130a1305130012fb12f612f112ed12e812e312de12da12d512d012cc12c712c312be12ba12b512b112ac12a812a4129f129b12971293128e128a12861282127e127a12761272126e126a12661262125e125a12561252124e124a12471243123f123b123812341230122c122912251222121e121a121712131210120c12091205120211fe11fb11f811f411f111ed11ea11e711e311e011dd11da11d611d311d011cd11ca11c611c311c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b119811951192118f118c118a118711841181117e117b1178117511731170116d116a116711651162
  | true, 3 => 0x15741569155e15531549153e1534152a15201516150c150214f914ef14e614dc14d314ca14c114b814b014a7149e1496148d1485147d1475146d1465145d1455144d1446143e1436142f1428142014191412140b140413fd13f613ef13e813e213db13d413ce13c713c113bb13b413ae13a813a2139c1395138f138a1384137e13781372136c13671361135c13561351134b13461340133b13361330132b13261321131c13171312130d1308130312fe12f912f412ef12eb12e612e112dc12d812d312cf12ca12c512c112bc12b812b412af12ab12a712a2129e129a12951291128d128912851281127d127812741270126c126812651261125d125912551251124d124912461242123e123a12371233122f122c122812251221121d121a12161213120f120c12081205120111fe11fb11f711f411f011ed11ea11e711e311e011dd11d911d611d311d011cd11c911c611c311c011bd11ba11b711b411b011ad11aa11a711a411a1119e119b1198119511931190118d118a118711841181117e117b1179117611731170116d116b11681165
  | true, 4 => 0x1575156a15601555154a15401536152c15221518150e150414fb14f114e814de14d514cc14c314ba14b214a914a0149814901487147f1477146f1467145f1457144f1448144014391431142a1423141b1414140d140613ff13f813f213eb13e413dd13d713d013ca13c313bd13b713b113aa13a4139e13981392138c13861380137b1375136f13691364135e13591353134e13481343133e13381333132e13291324131e13191314130f130a1305130112fc12f712f212ed12e912e412df12db12d612d112cd12c812c412bf12bb12b612b212ae12a912a512a1129d129812941290128c12881284127f127b12771273126f126b126712641260125c125812541250124c124912451241123d123a12361232122f122b122712241220121d121912161212120f120b12081204120111fe11fa11f711f311f011ed11ea11e611e311e011dc11d911d611d311d011cc11c911c611c311c011bd11ba11b711b411b111ad11aa11a711a411a1119e119c1199119611931190118d118a118711841181117f117c1179117611731171116e116b1168
  | true, 5 => 0x1577156c15621557154c15421538152e1524151a1510150614fd14f314ea14e114d714ce14c514bd14b414ab14a3149a149214891481147914711469146114591452144a1443143b1434142c1425141e141714101409140213fb13f413ed13e713e013d913d313cc13c613c013b913b313ad13a713a1139b1395138f13891383137d13771372136c13661361135b13561350134b13461340133b13361331132b13261321131c13171312130d1308130312fe12fa12f512f012eb12e712e212dd12d912d412d012cb12c712c212be12b912b512b112ac12a812a4129f129b12971293128f128b12861282127e127a12761272126e126a12661263125f125b12571253124f124c124812441240123d123912351232122e122a122712231220121c121912151212120e120b12071204120111fd11fa11f711f311f011ed11e911e611e311e011dc11d911d611d311d011cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611931190118d118a118711851182117f117c1179117611741171116e116b
  | true, 6 => 0x1579156e15631559154e1544153a15301526151c1512150814ff14f514ec14e314d914d014c814bf14b614ad14a5149c1494148c1483147b1473146b1464145c1454144c1445143d1436142f1427142014191412140b140413fd13f613f013e913e213dc13d513cf13c813c213bc13b613af13a913a3139d13971391138b13861380137a1374136f13691363135e13581353134e13481343133e13381333132e13291324131f131a13151310130b1306130112fc12f812f312ee12e912e512e012db12d712d212ce12c912c512c012bc12b812b312af12ab12a612a2129e129a12961292128d128912851281127d127912751271126d126912651262125e125a12561252124f124b124712431240123c123812351231122d122a12261223121f121c121812151211120e120a12071204120011fd11fa11f611f311f011ec11e911e611e311df11dc11d911d611d311cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611931190118d118a118811851182117f117c117a117711741171116e
  | true, 7 => 0x157b15701565155b15501546153c15311527151e1514150a150114f714ee14e514dc14d314ca14c114b814af14a7149f1496148e1486147e1476146e1466145e1456144f1447144014381431142a1423141b1414140d1406140013f913f213eb13e513de13d813d113cb13c513be13b813b213ac13a613a0139a1394138e13881382137d13771371136c13661361135b13561350134b13461340133b13361331132c13271321131c13171313130e1309130412ff12fa12f612f112ec12e812e312de12da12d512d112cc12c812c312bf12bb12b612b212ae12a912a512a1129d129912941290128c128812841280127c127812741270126c126812641261125d125912551251124e124a12461243123f123b123812341230122d122912261222121f121b121812141211120d120a12071203120011fd11f911f611f311ef11ec11e911e611e211df11dc11d911d611d211cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611931190118e118b118811851182117f117d117a117711741172
  | true, 8 => 0x157d15721567155d15521548153e1533152915201516150c150314f914f014e714de14d514cc14c314ba14b214a914a11498149014881480147814701468146014591451144a1442143b1433142c1425141e141714101409140213fb13f513ee13e713e113da13d413cd13c713c113bb13b413ae13a813a2139c13961391138b1385137f137a1374136e13691363135e13581353134e13481343133e13391333132e13291324131f131a13151310130b1307130212fd12f812f412ef12ea12e612e112dd12d812d312cf12cb12c612c212bd12b912b512b012ac12a812a412a0129b12971293128f128b12871283127f127b12771273126f126b126712641260125c125812541251124d124912461242123e123b123712331230122c122912251222121e121b121712141210120d120a12061203120011fc11f911f611f211ef11ec11e911e511e211df11dc11d911d611d211cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c1199119611941191118e118b1188118511831180117d117a11781175
  | true, 9 => 0x157e15741569155e1554154a153f1535152b15221518150e150514fb14f214e914e014d714ce14c514bc14b414ab14a3149b1492148a1482147a1472146a1463145b1453144c1444143d1436142e1427142014191412140b140413fe13f713f013ea13e313dd13d613d013ca13c313bd13b713b113ab13a5139f13991393138d13881382137c13771371136b13661360135b13561350134b13461340133b13361331132c13271322131d13181313130e13091305130012fb12f612f212ed12e812e412df12db12d612d212cd12c912c512c012bc12b812b312af12ab12a712a2129e129a12961292128e128a12861282127e127a12761272126e126a12661263125f125b125712541250124c124812451241123e123a12361233122f122c122812251221121e121a121712131210120d12091206120311ff11fc11f911f511f211ef11ec11e811e511e211df11dc11d911d511d211cf11cc11c911c611c311c011bd11ba11b711b411b111ae11ab11a811a511a2119f119c119a119711941191118e118b1189118611831180117d117b1178
  | _, _ => 0
def site (i : Bool) (m k : ℕ) := (packSite i m >>> (16*k)) % 65536
def valid (i : Bool) (m k : ℕ) := decide (4200 < site i m k ∧ site i m k < 5640)
def rowValid (i : Bool) (m : ℕ) := scan (valid i m) 201

theorem rows_valid (i : Bool) : scan (rowValid i) 10 = true := by cases i <;> decide +kernel
theorem site_bounds (i : Bool) (hm : m ≤ 9) (hk : k ≤ 200) :
    4200 < site i m k ∧ site i m k < 5640 := by
  have he := scan_elim (rows_valid i) (show m < 10 by omega)
  unfold rowValid at he
  exact of_decide_eq_true (scan_elim he (show k < 201 by omega))

def test (i : Bool) (m k : ℕ) :=
  let s := site i m k
  let center := priceHi i m k s
  decide (target i m k ≤ priceLo i m k s ∧
      center ≤ priceLo i m k (s-1) ∧ center ≤ priceLo i m k (s+1))

theorem at_site (i : Bool) (hm : m ≤ 9) (hk : k ≤ 200) (ht : test i m k = true)
    (ha : 4200 < n) (hb : n < 5640) :
    reading (H i m) k + 0.000062 ≤ price i m k n := by
  have hs := site_bounds i hm hk
  simp only [test,decide_eq_true_eq] at ht
  have hv := price_bounds i m k (site i m k)
  rw [←decode_target]
  refine ((decode_mono ht.1).trans hv.1).trans
    (min_at i hm k hs.1 hs.2 ?_ ?_ ha hb)
  · exact hv.2.trans ((decode_mono ht.2.1).trans (price_bounds ..).1)
  exact hv.2.trans ((decode_mono ht.2.2).trans (price_bounds ..).1)
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayLocalHard -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
set_option maxHeartbeats 30000000
theorem closest_price : test false 3 35 = true := by decide +kernel
theorem closest_neighbor : test false 8 25 = true := by decide +kernel
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayLocal -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def LocalTests := ∀ i,
  (∀ n, 310 < n → n < 480 → ¬(i = false ∧ n = 376) → ¬(i = true ∧ n = 384) →
    lowTest i n = true) ∧
  (∀ m ≤ 9, ∀ k ≤ 200, ¬(i = false ∧ m = 3 ∧ k = 35) →
    ¬(i = false ∧ m = 8 ∧ k = 25) → Jet.test i m k = true)

theorem local_high (h : LocalTests) (i : Bool) (hm : m ≤ 9) (hk : k ≤ 200) :
    Jet.test i m k = true := by
  by_cases ha : i = false ∧ m = 3 ∧ k = 35
  · rcases ha with ⟨rfl,rfl,rfl⟩
    exact Jet.closest_price
  by_cases hb : i = false ∧ m = 8 ∧ k = 25
  · rcases hb with ⟨rfl,rfl,rfl⟩
    exact Jet.closest_neighbor
  exact (h i).2 m hm k hk ha hb

theorem bills_of_local (h : LocalTests) (i : Bool) : Bills i := by
  constructor
  · intro n hl hu
    by_cases ha : n ≤ 310
    · exact Box.before_range n hl ha i
    by_cases hb : 630 ≤ n
    · exact Box.low_range n hb (by omega) i
    by_cases hc : 480 ≤ n
    · exact Box.after_range n hc (by omega) i
    apply one_low
    by_cases hx : i = false ∧ n = 376
    · rcases hx with ⟨rfl,rfl⟩
      exact low_tight_false
    by_cases hy : i = true ∧ n = 384
    · rcases hy with ⟨rfl,rfl⟩
      exact low_tight_true
    exact (h i).1 n (by omega) (by omega) hx hy
  intro m hm n hu
  by_cases ha : n ≤ 4200
  · exact Box.head_range n (Nat.zero_le _) ha i m hm
  by_cases hb : 5640 ≤ n
  · exact Box.tail_range n hb hu.le i m hm
  let k := peak (H i m) (49500+n) 200
  have hk : k ≤ 200 := peak_le ..
  have he := Jet.at_site i hm hk (local_high h i hm hk)
    (by omega : 4200 < n) (by omega : n < 5640)
  rw [Jet.price_eq (n:=n) i m k (by omega) (by omega)] at he
  change request (H i m) (49500+n) k + 0.000062 ≤ highBill i m n
  rw [request,node_high]
  linarith only [he]

theorem finite_of_local (h : LocalTests) : FiniteTests :=
  finite_of_knots fun i => knots_of_bills (bills_of_local h i)

theorem exterior_of_local (h : LocalTests) : FloorTests :=
  guarantee (finite_of_local h)

theorem local_count :
    (480-311)*2-2 + (201*20-2) = (4354:ℕ) ∧
    ((480-311)*2-2)*7500 + (201*20-2)*4*600 = (12163200:ℕ) := by decide +kernel

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/- Source module: V14RayFastBridge -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Fast
open Finset
variable {b : ℕ}

theorem weight_eq (hm : m ≤ 9) : weight m = raw (10*m) := by
  interval_cases m <;> decide +kernel

theorem left_eq (i : Bool) : left i = L i := by cases i <;> rfl

theorem goal_eq (i : Bool) (hm : m ≤ 9) : goal i m = H i m := by
  cases i <;> interval_cases m <;> rfl

theorem center_eq (i : Bool) (hm : m ≤ 9) : center i m = Jet.site i m := by
  funext k
  cases i <;> interval_cases m <;> rfl

theorem meanG_eq (i : Bool) : meanG i = Integer.meanG i := by cases i <;> rfl

theorem peak_eq (p : ℕ → ℕ) (v r : ℕ) : peak p v r = Compact.peak p v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [peak,Compact.peak,ih]
    rfl

theorem bell (h : Ready) {d : ℕ} (hd : d < 8200) :
    cachedLo d = smallQuick (10*d) ∧ cachedHi d = largeQuick (10*d) ∧
      cachedNormal d = normalQuick (10*d) := by
  have he := h.1 d (by omega) hd
  simp only [bellOK,Bool.and_eq_true,beq_iff_eq] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

theorem base (h : Ready) (i : Bool) (hk : k < 600) :
    highAt (pLo i) k = Jet.baseLo i k ∧ highAt (pHi i) k = Jet.baseHi i k := by
  have he := (h.2 i).1 k (by omega) hk
  simp only [highOK,Bool.and_eq_true,beq_iff_eq] at he
  exact he

theorem observed (h : Ready) (i : Bool) (hb : b < 30) (hk : k < 250) :
    packedP (cachedLow i b k) = Integer.densityQuick i (380020+20*(b*250+k)) ∧
    packedM (cachedLow i b k) = Integer.meanQuick i (380020+20*(b*250+k)) := by
  have he := (h.2 i).2 (b*250+k) (by omega) (by omega)
  simp only [lowOK,Bool.and_eq_true,beq_iff_eq] at he
  rw [show (b*250+k)/250 = b by omega,show (b*250+k)%250 = k by omega] at he
  exact he

theorem per_low (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480)
    (hb : b < 30) (hk : k < 250) :
    lowItem i n b k = lowQuick i n (b*250+k) := by
  let d := dist (38001+2*(b*250+k)) (44490+n)
  have ht := (bell h (show d < 8200 by unfold d dist;omega)).2.2
  have hd : 10*d = Integer.dist (380010+20*(b*250+k)) (444900+10*n) := by
    unfold d dist Integer.dist
    omega
  rw [hd] at ht
  unfold d at ht
  have ho := observed h i hb hk
  simp only [lowItem,lowQuick,ht,ho.1,ho.2,show 100000*(44490+n) =
    10000*(444900+10*n) by omega]
  rfl

theorem nat_sum (f : ℕ → ℕ) (r : ℕ) : fold f r = ∑ j ∈ range r, f j := fold_eq f r

theorem low_sum_eq (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480) :
    lowSum i n = lowInt i n := by
  unfold lowSum lowInt
  change _ = Compact.fold (lowPart i n) (30*250)
  rw [batch_fold,nat_sum,fold_eq]
  apply sum_congr rfl
  intro b hb
  rw [batch,nat_sum,fold_eq]
  exact sum_congr rfl (fun k hk => per_low h i ha hc (mem_range.mp hb) (mem_range.mp hk))

theorem low_eq (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480) :
    lowCheck i n = lowTest i n := by
  simp only [lowCheck,lowTest,left_eq,peak_eq,low_sum_eq h i ha hc]
  rfl

theorem position (h : Ready) (ha : 4200 ≤ n) (hc : n ≤ 5640) (hk : k < 600) :
    bellAt (loRow ((n+2495)%10)) ((n+2495)/10-k) =
      Integer.smallQuick (Integer.dist (Jet.Oz k) (Jet.Vx n)) ∧
    bellAt (hiRow ((n+2495)%10)) ((n+2495)/10-k) =
      Integer.largeQuick (Integer.dist (Jet.Oz k) (Jet.Vx n)) := by
  have he := bell h (show n+2495-10*k < 8200 by omega)
  have hd : 10*(n+2495-10*k) = Integer.dist (Jet.Oz k) (Jet.Vx n) := by
    unfold Jet.Oz Jet.Vx Integer.dist
    omega
  rw [hd,cachedLo,cachedHi,show (n+2495-10*k)%10 = (n+2495)%10 by omega,
    show (n+2495-10*k)/10 = (n+2495)/10-k by omega] at he
  exact ⟨he.1,he.2.1⟩

theorem countLo_eq (h : Ready) (i : Bool) (hm : m ≤ 9) (ha : 4200 ≤ n) (hc : n ≤ 5640) :
    countLo i m n = Compact.fold (Jet.cellLo i m n) 600 := by
  rw [countLo,samples,nat_sum,fold_eq,weight_eq hm]
  apply sum_congr rfl
  intro k hk
  rw [show Nat.sub ((n+2495)/10) k = (n+2495)/10-k from rfl,(position h ha hc (mem_range.mp hk)).1,(base h i (mem_range.mp hk)).1]
  rfl

theorem countHi_eq (h : Ready) (i : Bool) (hm : m ≤ 9) (ha : 4200 ≤ n) (hc : n ≤ 5640) :
    countHi i m n = Compact.fold (Jet.cellHi i m n) 600 := by
  rw [countHi,samples,nat_sum,fold_eq,weight_eq hm]
  have he : (600:ℕ) = ∑ _ ∈ range 600, (1:ℕ) := by simp
  conv_lhs => arg 2;rw [he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [show Nat.sub ((n+2495)/10) k = (n+2495)/10-k from rfl,(position h ha hc (mem_range.mp hk)).2,(base h i (mem_range.mp hk)).2]
  rfl

theorem high_eq (h : Ready) (i : Bool) (hm : m ≤ 9) (hk : k ≤ 200) :
    highCheck i m k = Jet.test i m k := by
  have hs := Jet.site_bounds i hm hk
  simp only [highCheck,Jet.test,goal_eq i hm,center_eq i hm,priceLo,priceHi,
    countHi_eq h i hm hs.1.le hs.2.le,countLo_eq h i hm hs.1.le hs.2.le,
    countLo_eq h i hm (by omega : 4200 ≤ Jet.site i m k-1) (by omega),
    countLo_eq h i hm (by omega : 4200 ≤ Jet.site i m k+1) (by omega)]
  rfl

theorem local_of_fast (h : Ready) (p : Paid) : LocalTests := by
  intro i
  constructor
  · intro n ha hb _ _
    rw [← low_eq h i (by omega) hb]
    exact (p i).1 n (by omega) hb
  intro m hm k hk _ _
  rw [← high_eq h i hm hk]
  exact (p i).2 m hm k (by omega) (by omega)
end Fast
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
