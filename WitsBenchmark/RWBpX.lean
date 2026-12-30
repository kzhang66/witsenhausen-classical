/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.RWBpW



/- Source module: RWBpV -/
@[expose] public section

/-! The arc values of a phase as sums over the first five columns, from lists. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.V
open Wits.Gaussian.V13.FixedPath (atIndex arcColumns initial modeIndex)
open Bp.W (forceZ forceZ_eq)
def A0 : List (List ℤ) := [[(Int.negSucc (nat_lit 39519999999999999999999)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
  [(Int.negSucc (nat_lit 32297330547593681305599)),(Int.ofNat (nat_lit 4227594799406632000)),(Int.negSucc (nat_lit 56822203475999)),(Int.negSucc (nat_lit 842249599)),(Int.negSucc (nat_lit 2842399))],
  [(Int.negSucc (nat_lit 25577677563592943206399)),(Int.ofNat (nat_lit 3920141054742445600)),(Int.negSucc (nat_lit 51002222534399)),(Int.negSucc (nat_lit 676849599)),(Int.negSucc (nat_lit 3552799))],
  [(Int.negSucc (nat_lit 19335073035252613119999)),(Int.ofNat (nat_lit 3650912443451008800)),(Int.negSucc (nat_lit 44027238743999)),(Int.negSucc (nat_lit 432779999)),(Int.negSucc (nat_lit 2131999))],
  [(Int.negSucc (nat_lit 13497853731550997708799)),(Int.ofNat (nat_lit 3431429424056016000)),(Int.negSucc (nat_lit 34906729951199)),(Int.negSucc (nat_lit 125150399)),(Int.ofNat (nat_lit 1420800))],
  [(Int.negSucc (nat_lit 7970888267984930406399)),(Int.ofNat (nat_lit 3277533175201152000)),(Int.negSucc (nat_lit 23625027623199)),(Int.ofNat (nat_lit 61296000)),(Int.ofNat (nat_lit 2842400))],
  [(Int.negSucc (nat_lit 2635699710460605235199)),(Int.ofNat (nat_lit 3199972083443062400)),(Int.negSucc (nat_lit 11645999364799)),(Int.ofNat (nat_lit 52632000)),(Int.ofNat (nat_lit 3197600))],
  [(Int.ofNat (nat_lit 2635699698814625328000)),(Int.ofNat (nat_lit 3200000000000000000)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
  [(Int.ofNat (nat_lit 7970888256052771225600)),(Int.ofNat (nat_lit 3277546106962843200)),(Int.ofNat (nat_lit 11692818091200)),(Int.negSucc (nat_lit 68451999)),(Int.ofNat (nat_lit 1420800))],
  [(Int.ofNat (nat_lit 13497853719058264883200)),(Int.ofNat (nat_lit 3431442008830930400)),(Int.ofNat (nat_lit 22413915701600)),(Int.negSucc (nat_lit 334142399)),(Int.negSucc (nat_lit 710399))],
  [(Int.ofNat (nat_lit 19335073021960860467200)),(Int.ofNat (nat_lit 3650925754592810400)),(Int.ofNat (nat_lit 30735367317600)),(Int.negSucc (nat_lit 704664799)),(Int.negSucc (nat_lit 5683999))],
  [(Int.ofNat (nat_lit 25577677549321076736000)),(Int.ofNat (nat_lit 3920155339210644800)),(Int.ofNat (nat_lit 36730201458400)),(Int.negSucc (nat_lit 999271199)),(Int.negSucc (nat_lit 9236799))],
  [(Int.ofNat (nat_lit 32297330532202538598400)),(Int.ofNat (nat_lit 4227610203149683200)),(Int.ofNat (nat_lit 41430864428000)),(Int.negSucc (nat_lit 1212501599)),(Int.negSucc (nat_lit 12789599))],
  [(Int.ofNat (nat_lit 39520000000000000000000)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]]
def A1 : List (List (List ℤ)) := [[[(Int.negSucc (nat_lit 35780134814778300825599)),(Int.ofNat (nat_lit 4319989436598840000)),(Int.negSucc (nat_lit 60026665948799)),(Int.negSucc (nat_lit 819036799)),(Int.negSucc (nat_lit 5683999))],
   [(Int.ofNat (nat_lit 108689242504328473600)),(Int.ofNat (nat_lit 69929833548963200)),(Int.ofNat (nat_lit 776544306400)),(Int.negSucc (nat_lit 109266399)),(Int.negSucc (nat_lit 649599))],
   [(Int.negSucc (nat_lit 1846266680634803199)),(Int.negSucc (nat_lit 2014370287132799)),(Int.negSucc (nat_lit 184288175999)),(Int.ofNat (nat_lit 28696800)),(Int.ofNat (nat_lit 408800))],
   [(Int.negSucc (nat_lit 12277675668475199)),(Int.negSucc (nat_lit 35764614694399)),(Int.negSucc (nat_lit 17836967199)),(Int.negSucc (nat_lit 2812799)),(Int.negSucc (nat_lit 746399))],
   [(Int.ofNat (nat_lit 2496554470245600)),(Int.ofNat (nat_lit 5760552753600)),(Int.ofNat (nat_lit 2275832800)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 19202883938399)),(Int.negSucc (nat_lit 1490724799)),(Int.ofNat (nat_lit 48992000)),(Int.ofNat (nat_lit 788000)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 5655441328799)),(Int.negSucc (nat_lit 21124230399)),(Int.negSucc (nat_lit 15844799)),(Int.ofNat (nat_lit 220800)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 195282767200)),(Int.ofNat (nat_lit 622431200)),(Int.ofNat (nat_lit 852800)),(Int.negSucc (nat_lit 279999)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 11717248800)),(Int.ofNat (nat_lit 65153600)),(Int.negSucc (nat_lit 212799)),(Int.ofNat (nat_lit 642400)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 942249599)),(Int.negSucc (nat_lit 5291999)),(Int.negSucc (nat_lit 212799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 497600))],
   [(Int.negSucc (nat_lit 10509599)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 247199)),(Int.ofNat (nat_lit 248800))]],
  [[(Int.negSucc (nat_lit 28804594965938680627199)),(Int.ofNat (nat_lit 4067040247811138400)),(Int.negSucc (nat_lit 53948676281599)),(Int.negSucc (nat_lit 768597599)),(Int.negSucc (nat_lit 1420799))],
   [(Int.ofNat (nat_lit 103891004696443788800)),(Int.negSucc (nat_lit 3000771988432799)),(Int.ofNat (nat_lit 78487333600)),(Int.ofNat (nat_lit 4325600)),(Int.ofNat (nat_lit 1044000))],
   [(Int.negSucc (nat_lit 1464237822042103199)),(Int.ofNat (nat_lit 219948267347200)),(Int.negSucc (nat_lit 6549534399)),(Int.negSucc (nat_lit 600799)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 11656516272260799)),(Int.ofNat (nat_lit 728985381600)),(Int.ofNat (nat_lit 34354400)),(Int.negSucc (nat_lit 1362399)),(Int.negSucc (nat_lit 372799))],
   [(Int.ofNat (nat_lit 1667741914436000)),(Int.negSucc (nat_lit 428124775199)),(Int.ofNat (nat_lit 28492800)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 248800))],
   [(Int.negSucc (nat_lit 2243999604799)),(Int.ofNat (nat_lit 6696011200)),(Int.negSucc (nat_lit 550399)),(Int.ofNat (nat_lit 534400)),(Int.negSucc (nat_lit 239999))],
   [(Int.negSucc (nat_lit 3268595795199)),(Int.ofNat (nat_lit 1164422400)),(Int.ofNat (nat_lit 337600)),(Int.ofNat (nat_lit 192800)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 71591218400)),(Int.negSucc (nat_lit 48347999)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 466399)),(Int.negSucc (nat_lit 372799))],
   [(Int.ofNat (nat_lit 6474284000)),(Int.negSucc (nat_lit 2358399)),(Int.ofNat (nat_lit 337600)),(Int.negSucc (nat_lit 448799)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 331031999)),(Int.ofNat (nat_lit 962400)),(Int.ofNat (nat_lit 426400)),(Int.negSucc (nat_lit 394399)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 8793599)),(Int.ofNat (nat_lit 463200)),(Int.negSucc (nat_lit 275199)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 386399))]],
  [[(Int.negSucc (nat_lit 22335255277882408959999)),(Int.ofNat (nat_lit 3777870976637116800)),(Int.negSucc (nat_lit 47733406915999)),(Int.negSucc (nat_lit 582629599)),(Int.negSucc (nat_lit 1420799))],
   [(Int.ofNat (nat_lit 99387761539240409600)),(Int.negSucc (nat_lit 2419844910571199)),(Int.ofNat (nat_lit 109820830400)),(Int.ofNat (nat_lit 5672000)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 1132946677232961599)),(Int.ofNat (nat_lit 182721503008000)),(Int.negSucc (nat_lit 5313651999)),(Int.ofNat (nat_lit 342400)),(Int.negSucc (nat_lit 231199))],
   [(Int.negSucc (nat_lit 10419327260221599)),(Int.ofNat (nat_lit 662548645600)),(Int.negSucc (nat_lit 64339999)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 212800))],
   [(Int.ofNat (nat_lit 1098492946428800)),(Int.negSucc (nat_lit 268900917599)),(Int.ofNat (nat_lit 21192000)),(Int.negSucc (nat_lit 250399)),(Int.ofNat (nat_lit 346400))],
   [(Int.ofNat (nat_lit 5067818525600)),(Int.ofNat (nat_lit 2665444800)),(Int.negSucc (nat_lit 212799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 390400))],
   [(Int.negSucc (nat_lit 1797961647199)),(Int.ofNat (nat_lit 660521600)),(Int.negSucc (nat_lit 390399)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 18900076000)),(Int.negSucc (nat_lit 19476799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 469600)),(Int.negSucc (nat_lit 275199))],
   [(Int.ofNat (nat_lit 3303396000)),(Int.negSucc (nat_lit 1100799)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 497599)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 97934399)),(Int.ofNat (nat_lit 216000)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 316800)),(Int.ofNat (nat_lit 524000))],
   [(Int.negSucc (nat_lit 4752799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 204000)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]],
  [[(Int.negSucc (nat_lit 16309909721800920268799)),(Int.ofNat (nat_lit 3530690072365242400)),(Int.negSucc (nat_lit 40123111233599)),(Int.negSucc (nat_lit 332359199)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 96037364358468940800)),(Int.negSucc (nat_lit 1601068974402399)),(Int.ofNat (nat_lit 142474743200)),(Int.ofNat (nat_lit 2245600)),(Int.ofNat (nat_lit 613600))],
   [(Int.negSucc (nat_lit 854415720719383999)),(Int.ofNat (nat_lit 157846739444800)),(Int.negSucc (nat_lit 2457589599)),(Int.ofNat (nat_lit 1033600)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 9909819075635199)),(Int.negSucc (nat_lit 193833431199)),(Int.negSucc (nat_lit 194777599)),(Int.negSucc (nat_lit 317599)),(Int.negSucc (nat_lit 186399))],
   [(Int.ofNat (nat_lit 758540389317600)),(Int.negSucc (nat_lit 150353255999)),(Int.ofNat (nat_lit 14300000)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 7959278846400)),(Int.ofNat (nat_lit 1266484800)),(Int.ofNat (nat_lit 177600)),(Int.ofNat (nat_lit 412800)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 983911999199)),(Int.ofNat (nat_lit 347543200)),(Int.negSucc (nat_lit 355199)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 835839199)),(Int.negSucc (nat_lit 6148799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 1638181600)),(Int.negSucc (nat_lit 521599)),(Int.ofNat (nat_lit 799200)),(Int.negSucc (nat_lit 722399)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 16263999)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 239200)),(Int.ofNat (nat_lit 168800))],
   [(Int.negSucc (nat_lit 2188799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]],
  [[(Int.negSucc (nat_lit 10649940354937511935999)),(Int.ofNat (nat_lit 3337460611566364000)),(Int.negSucc (nat_lit 30528671501599)),(Int.negSucc (nat_lit 70962399)),(Int.ofNat (nat_lit 2842400))],
   [(Int.ofNat (nat_lit 94163443039579084800)),(Int.negSucc (nat_lit 683704276603999)),(Int.ofNat (nat_lit 127429444800)),(Int.negSucc (nat_lit 5207999)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 597796848142958399)),(Int.ofNat (nat_lit 158083160679200)),(Int.ofNat (nat_lit 1999112000)),(Int.ofNat (nat_lit 282400)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 11413338860300799)),(Int.negSucc (nat_lit 1632675352799)),(Int.negSucc (nat_lit 191713599)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 564187058528800)),(Int.negSucc (nat_lit 102340704799)),(Int.negSucc (nat_lit 1287999)),(Int.ofNat (nat_lit 257600)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 10870959896000)),(Int.ofNat (nat_lit 2734978400)),(Int.ofNat (nat_lit 177600)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 595434298399)),(Int.ofNat (nat_lit 144155200)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 177599))],
   [(Int.negSucc (nat_lit 6360815199)),(Int.negSucc (nat_lit 1805599)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 222399))],
   [(Int.ofNat (nat_lit 761065600)),(Int.negSucc (nat_lit 411199)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 210399)),(Int.negSucc (nat_lit 199999))],
   [(Int.ofNat (nat_lit 10150400)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 819999)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]],
  [[(Int.negSucc (nat_lit 5254559182154404659199)),(Int.ofNat (nat_lit 3212474589766377600)),(Int.negSucc (nat_lit 18906687771199)),(Int.ofNat (nat_lit 135481600)),(Int.ofNat (nat_lit 3730400))],
   [(Int.ofNat (nat_lit 93600592896573260800)),(Int.negSucc (nat_lit 85524326539999)),(Int.ofNat (nat_lit 48628961600)),(Int.negSucc (nat_lit 9073599)),(Int.ofNat (nat_lit 164000))],
   [(Int.negSucc (nat_lit 318591346387581599)),(Int.ofNat (nat_lit 182379541875200)),(Int.ofNat (nat_lit 3837121600)),(Int.negSucc (nat_lit 406399)),(Int.negSucc (nat_lit 223999))],
   [(Int.negSucc (nat_lit 14714987801738399)),(Int.negSucc (nat_lit 2003879032799)),(Int.ofNat (nat_lit 132907200)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 353672195708000)),(Int.negSucc (nat_lit 169720934399)),(Int.negSucc (nat_lit 15751999)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 17304329492800)),(Int.ofNat (nat_lit 4488770400)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 387167570399)),(Int.ofNat (nat_lit 156786400)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 10723395999)),(Int.negSucc (nat_lit 3945599)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 377213600)),(Int.negSucc (nat_lit 201599)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 14219200)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]],
  [[(Int.negSucc (nat_lit 5769051934399)),(Int.ofNat (nat_lit 3168683053304068000)),(Int.negSucc (nat_lit 5769066457599)),(Int.ofNat (nat_lit 218639200)),(Int.ofNat (nat_lit 2400800))],
   [(Int.ofNat (nat_lit 93583444683164966400)),(Int.ofNat (nat_lit 602391942400)),(Int.negSucc (nat_lit 7720485599)),(Int.negSucc (nat_lit 195199)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 360643199)),(Int.ofNat (nat_lit 198927179052800)),(Int.negSucc (nat_lit 360632799)),(Int.negSucc (nat_lit 650399)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 16630813475942399)),(Int.negSucc (nat_lit 290273599)),(Int.ofNat (nat_lit 404724000)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 433600)),(Int.negSucc (nat_lit 240393915199)),(Int.ofNat (nat_lit 454400)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 21908361240000)),(Int.ofNat (nat_lit 412800)),(Int.negSucc (nat_lit 1042399)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 285580800)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 15734455199)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 303999)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 16459200)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]],
  [[(Int.ofNat (nat_lit 5254559170459113062400)),(Int.ofNat (nat_lit 3212487378771777600)),(Int.ofNat (nat_lit 7211357377600)),(Int.ofNat (nat_lit 35660800)),(Int.ofNat (nat_lit 1776000))],
   [(Int.ofNat (nat_lit 93600592896216256000)),(Int.ofNat (nat_lit 85316306140000)),(Int.ofNat (nat_lit 48271395200)),(Int.ofNat (nat_lit 8688800)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 318591345722285600)),(Int.ofNat (nat_lit 182376568304800)),(Int.negSucc (nat_lit 4502411999)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 14714987808147199)),(Int.ofNat (nat_lit 2003863173600)),(Int.ofNat (nat_lit 125686400)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 353672195167199)),(Int.negSucc (nat_lit 169711151999)),(Int.ofNat (nat_lit 16351200)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 17304328215200)),(Int.negSucc (nat_lit 4488927999)),(Int.negSucc (nat_lit 168799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 387167597600)),(Int.ofNat (nat_lit 156772800)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 10721838399)),(Int.ofNat (nat_lit 4092000)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 377247199)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 14216800)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]],
  [[(Int.ofNat (nat_lit 10649940342786870476800)),(Int.ofNat (nat_lit 3337472883736745600)),(Int.ofNat (nat_lit 18377964394400)),(Int.negSucc (nat_lit 251696799)),(Int.negSucc (nat_lit 1065599))],
   [(Int.ofNat (nat_lit 94163443037086016000)),(Int.ofNat (nat_lit 683697735248000)),(Int.ofNat (nat_lit 124938254400)),(Int.ofNat (nat_lit 4652800)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 597796847567372800)),(Int.ofNat (nat_lit 158083169009600)),(Int.negSucc (nat_lit 2575344799)),(Int.ofNat (nat_lit 976000)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 11413338864225599)),(Int.ofNat (nat_lit 1632690148000)),(Int.negSucc (nat_lit 197779199)),(Int.negSucc (nat_lit 288799)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 564187058549599)),(Int.negSucc (nat_lit 102340465599)),(Int.ofNat (nat_lit 1883200)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 10870957332800)),(Int.negSucc (nat_lit 2734887999)),(Int.ofNat (nat_lit 417600)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 595434430400)),(Int.ofNat (nat_lit 144176800)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 205600)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 6357839999)),(Int.ofNat (nat_lit 1628800)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 760717599)),(Int.negSucc (nat_lit 441599)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 215199)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 10063200)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 908000)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]],
  [[(Int.ofNat (nat_lit 16309909708946820300800)),(Int.ofNat (nat_lit 3530702949792687200)),(Int.ofNat (nat_lit 27268916369600)),(Int.negSucc (nat_lit 578171999)),(Int.negSucc (nat_lit 4973599))],
   [(Int.ofNat (nat_lit 96037364352637683200)),(Int.ofNat (nat_lit 1601074184203200)),(Int.ofNat (nat_lit 136646455200)),(Int.negSucc (nat_lit 3856799)),(Int.negSucc (nat_lit 330399))],
   [(Int.ofNat (nat_lit 854415720144633600)),(Int.ofNat (nat_lit 157847259899200)),(Int.ofNat (nat_lit 1883453600)),(Int.ofNat (nat_lit 519200)),(Int.negSucc (nat_lit 222399))],
   [(Int.negSucc (nat_lit 9909819072913599)),(Int.ofNat (nat_lit 193835464000)),(Int.negSucc (nat_lit 195505599)),(Int.ofNat (nat_lit 239200)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 758540388525599)),(Int.negSucc (nat_lit 150353067199)),(Int.negSucc (nat_lit 13784799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 7959274826400)),(Int.negSucc (nat_lit 1267151199)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 983912077600)),(Int.ofNat (nat_lit 347481600)),(Int.negSucc (nat_lit 550399)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 831464799)),(Int.ofNat (nat_lit 6538400)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 710400))],
   [(Int.negSucc (nat_lit 1638463999)),(Int.negSucc (nat_lit 782399)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 177600))],
   [(Int.negSucc (nat_lit 16134399)),(Int.negSucc (nat_lit 212799)),(Int.ofNat (nat_lit 337600)),(Int.ofNat (nat_lit 390400)),(Int.negSucc (nat_lit 222399))],
   [(Int.ofNat (nat_lit 2316800)),(Int.ofNat (nat_lit 359200)),(Int.negSucc (nat_lit 452799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))]],
  [[(Int.ofNat (nat_lit 22335255264128470220800)),(Int.ofNat (nat_lit 3777884743383193600)),(Int.ofNat (nat_lit 33979333124800)),(Int.negSucc (nat_lit 881523999)),(Int.negSucc (nat_lit 9236799))],
   [(Int.ofNat (nat_lit 99387761530429273600)),(Int.ofNat (nat_lit 2419853666482400)),(Int.ofNat (nat_lit 101011113600)),(Int.negSucc (nat_lit 3893599)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 1132946676567936000)),(Int.ofNat (nat_lit 182722163024000)),(Int.ofNat (nat_lit 4648814400)),(Int.ofNat (nat_lit 668800)),(Int.negSucc (nat_lit 222399))],
   [(Int.negSucc (nat_lit 10419327254184799)),(Int.negSucc (nat_lit 662550478399)),(Int.negSucc (nat_lit 61283999)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 266399))],
   [(Int.negSucc (nat_lit 1098492945894399)),(Int.negSucc (nat_lit 268902345599)),(Int.negSucc (nat_lit 20694399)),(Int.negSucc (nat_lit 171999)),(Int.negSucc (nat_lit 311199))],
   [(Int.ofNat (nat_lit 5067814391200)),(Int.negSucc (nat_lit 2665975199)),(Int.negSucc (nat_lit 621599)),(Int.ofNat (nat_lit 268000)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 1797961734400)),(Int.ofNat (nat_lit 659951200)),(Int.negSucc (nat_lit 355199)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 177600))],
   [(Int.ofNat (nat_lit 18906120000)),(Int.ofNat (nat_lit 19035200)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 3303314399)),(Int.negSucc (nat_lit 1390399)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 217600)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 97702399)),(Int.negSucc (nat_lit 391999)),(Int.ofNat (nat_lit 177600)),(Int.ofNat (nat_lit 462400)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 4640800)),(Int.negSucc (nat_lit 347199)),(Int.ofNat (nat_lit 266400)),(Int.ofNat (nat_lit 205600)),(Int.ofNat (nat_lit 0))]],
  [[(Int.ofNat (nat_lit 28804594951132027289600)),(Int.ofNat (nat_lit 4067055066669424000)),(Int.ofNat (nat_lit 39141856688800)),(Int.negSucc (nat_lit 1113177599)),(Int.negSucc (nat_lit 12789599))],
   [(Int.ofNat (nat_lit 103891004685511462400)),(Int.ofNat (nat_lit 3000782913070400)),(Int.ofNat (nat_lit 67563177600)),(Int.negSucc (nat_lit 3912799)),(Int.negSucc (nat_lit 793599))],
   [(Int.ofNat (nat_lit 1464237821242084000)),(Int.ofNat (nat_lit 219949067952000)),(Int.ofNat (nat_lit 5746940800)),(Int.negSucc (nat_lit 566399)),(Int.ofNat (nat_lit 408800))],
   [(Int.negSucc (nat_lit 11656516263059199)),(Int.negSucc (nat_lit 728988049599)),(Int.ofNat (nat_lit 36841600)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 212799))],
   [(Int.negSucc (nat_lit 1667741913626399)),(Int.negSucc (nat_lit 428126371999)),(Int.negSucc (nat_lit 26307999)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 435199))],
   [(Int.negSucc (nat_lit 2244006434399)),(Int.negSucc (nat_lit 6697242399)),(Int.negSucc (nat_lit 461599)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 497600))],
   [(Int.ofNat (nat_lit 3268595935200)),(Int.ofNat (nat_lit 1164326400)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 346399))],
   [(Int.ofNat (nat_lit 71598909600)),(Int.ofNat (nat_lit 48565600)),(Int.ofNat (nat_lit 248800)),(Int.ofNat (nat_lit 532800)),(Int.negSucc (nat_lit 301599))],
   [(Int.negSucc (nat_lit 6474060799)),(Int.negSucc (nat_lit 2298399)),(Int.negSucc (nat_lit 727999)),(Int.ofNat (nat_lit 415200)),(Int.negSucc (nat_lit 257599))],
   [(Int.negSucc (nat_lit 331334399)),(Int.negSucc (nat_lit 191199)),(Int.negSucc (nat_lit 461599)),(Int.ofNat (nat_lit 261600)),(Int.negSucc (nat_lit 212799))],
   [(Int.ofNat (nat_lit 8996800)),(Int.ofNat (nat_lit 362400)),(Int.ofNat (nat_lit 168800)),(Int.negSucc (nat_lit 415999)),(Int.ofNat (nat_lit 182400))]],
  [[(Int.ofNat (nat_lit 35780134799050820812800)),(Int.ofNat (nat_lit 4320005176823609600)),(Int.ofNat (nat_lit 44298958812000)),(Int.negSucc (nat_lit 1214811199)),(Int.negSucc (nat_lit 8526399))],
   [(Int.ofNat (nat_lit 108689242758920486400)),(Int.negSucc (nat_lit 69930088381531999)),(Int.ofNat (nat_lit 1031145158400)),(Int.ofNat (nat_lit 104195200)),(Int.negSucc (nat_lit 632799))],
   [(Int.ofNat (nat_lit 1846266687970355200)),(Int.negSucc (nat_lit 2014377631546399)),(Int.ofNat (nat_lit 191622576000)),(Int.ofNat (nat_lit 25884800)),(Int.negSucc (nat_lit 283999))],
   [(Int.negSucc (nat_lit 12277675791963199)),(Int.ofNat (nat_lit 35764745525600)),(Int.negSucc (nat_lit 17967280799)),(Int.ofNat (nat_lit 3716000)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 2496554490672799)),(Int.ofNat (nat_lit 5760574235200)),(Int.negSucc (nat_lit 2297504799)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 19202890791999)),(Int.ofNat (nat_lit 1490619200)),(Int.ofNat (nat_lit 47996800)),(Int.ofNat (nat_lit 312800)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 5655441504800)),(Int.negSucc (nat_lit 21124564799)),(Int.ofNat (nat_lit 15844800)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 248800))],
   [(Int.ofNat (nat_lit 195292974400)),(Int.negSucc (nat_lit 621635999)),(Int.ofNat (nat_lit 212800)),(Int.negSucc (nat_lit 231199)),(Int.ofNat (nat_lit 0))],
   [(Int.negSucc (nat_lit 11716990399)),(Int.ofNat (nat_lit 65040000)),(Int.ofNat (nat_lit 0)),(Int.negSucc (nat_lit 878399)),(Int.negSucc (nat_lit 550399))],
   [(Int.negSucc (nat_lit 941948799)),(Int.ofNat (nat_lit 4224000)),(Int.ofNat (nat_lit 212800)),(Int.ofNat (nat_lit 607200)),(Int.ofNat (nat_lit 0))],
   [(Int.ofNat (nat_lit 10375200)),(Int.negSucc (nat_lit 423999)),(Int.ofNat (nat_lit 0)),(Int.ofNat (nat_lit 530400)),(Int.ofNat (nat_lit 612800))]]]
theorem a0_ok : A0.length = 14 ∧ ∀ i : Fin 14, (A0.getD i []).length = 5 ∧ ∀ k : Fin 5, atIndex (arcColumns (initial i)) k = (A0.getD i []).getD k 0 := by decide +kernel
theorem a1_ok : A1.length = 13 ∧ ∀ i : Fin 13, (A1.getD i []).length = 11 ∧ ∀ j : Fin 11, ((A1.getD i []).getD j []).length = 5 ∧
    ∀ k : Fin 5, atIndex (arcColumns (modeIndex i j)) k = ((A1.getD i []).getD j []).getD k 0 := by decide +kernel
section
variable {α : Type}
def uncL {β : Type} (d : α) (l : List α) (k : α → List α → β) : β := List.rec (motive := fun _ => β) (k d List.nil) (fun h t _ => k h t) l
theorem uncL_eq {β : Type} (d : α) (l : List α) (k : α → List α → β) : ∃ h t, uncL d l k = k h t ∧ h = l.getD 0 d ∧ ∀ i, t.getD i d = l.getD (i+1) d := by
  cases l with
  | nil => exact ⟨d,[],rfl,rfl,fun _ => rfl⟩
  | cons a l => exact ⟨a,l,rfl,rfl,fun _ => rfl⟩
end
def rv (w : List ℤ) (A : List (List ℤ)) : List ℤ → Bool := List.rec (motive := fun _ => List ℤ → Bool) (fun _ => true)
  (fun r _ ih E => uncL (Int.ofNat (nat_lit 0)) E fun e E => gd (Nat.beq (Int.natAbs (Int.sub (dotZ r w) e)) (nat_lit 0)) (ih E)) A
theorem rv_ok {w : List ℤ} {A : List (List ℤ)} {E : List ℤ} (h : rv w A E = true) : ∀ i < A.length, dotZ (A.getD i []) w = E.getD i 0 := by
  induction A generalizing E with
  | nil => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | cons r A ih =>
    obtain ⟨e,E',h1,h2,h3⟩ := uncL_eq (Int.ofNat (nat_lit 0)) E fun e E => gd (Nat.beq (Int.natAbs (Int.sub (dotZ r w) e)) (nat_lit 0)) (rv w A E)
    have h4 : uncL (Int.ofNat (nat_lit 0)) E (fun e E => gd (Nat.beq (Int.natAbs (Int.sub (dotZ r w) e)) (nat_lit 0)) (rv w A E)) = true := h
    rw [h1,gd_iff] at h4
    intro i hi
    cases i with
    | zero =>
      have h5 : dotZ r w-e = 0 := Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h4.1)
      show dotZ r w = _
      rw [sub_eq_zero.mp h5,h2]; rfl
    | succ i =>
      have := ih h4.2 i (by simpa using hi)
      rw [List.getD_cons_succ,this]; exact h3 i
def rvv (w : List ℤ) (A : List (List (List ℤ))) : List (List ℤ) → Bool := List.rec (motive := fun _ => List (List ℤ) → Bool) (fun _ => true)
  (fun R _ ih E => uncL List.nil E fun e E => gd (rv w R e) (ih E)) A
theorem rvv_ok {w : List ℤ} {A : List (List (List ℤ))} {E : List (List ℤ)} (h : rvv w A E = true) : ∀ i < A.length, rv w (A.getD i []) (E.getD i []) = true := by
  induction A generalizing E with
  | nil => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | cons r A ih =>
    obtain ⟨e,E',h1,h2,h3⟩ := uncL_eq List.nil E fun e E => gd (rv w r e) (rvv w A E)
    have h4 : uncL List.nil E (fun e E => gd (rv w r e) (rvv w A E)) = true := h
    rw [h1,gd_iff] at h4
    intro i hi
    cases i with
    | zero => rw [←h2]; exact h4.1
    | succ i =>
      have := ih h4.2 i (by simpa using hi)
      rw [List.getD_cons_succ,←h3 i]; exact this
def tst (v : ℕ → ℤ) (d m : ℤ) (Ve : List ℤ) (Vc : List (List ℤ)) : Bool := forceZ (v 0*d^4*m) fun a => forceZ (v 1*d^3*m) fun b => forceZ (v 2*d^2*m) fun c => forceZ (v 3*d*m) fun e => forceZ (v 4*m) fun f =>
  gd (rv [a,b,c,e,f] A0 Ve) (rvv [a,b,c,e,f] A1 Vc)
theorem row5 (r c : List ℤ) (h : r.length = 5) (hc : ∀ k : Fin 5, atIndex c k = r.getD k 0) (v : ℕ → ℤ) (d m : ℤ) :
    ((List.range 5).map fun k => atIndex c k*v k*d^(4-k)).sum*m = dotZ r [v 0*d^4*m,v 1*d^3*m,v 2*d^2*m,v 3*d*m,v 4*m] := by
  match r, h with
  | [x0,x1,x2,x3,x4], _ =>
    have h0 : atIndex c 0 = x0 := hc 0
    have h1 : atIndex c 1 = x1 := hc 1
    have h2 : atIndex c 2 = x2 := hc 2
    have h3 : atIndex c 3 = x3 := hc 3
    have h4 : atIndex c 4 = x4 := hc 4
    have e : List.range 5 = [0,1,2,3,4] := by decide
    rw [e]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h0,h1,h2,h3,h4]
    show _ = x0*(v 0*d^4*m)+(x1*(v 1*d^3*m)+(x2*(v 2*d^2*m)+(x3*(v 3*d*m)+(x4*(v 4*m)+0))))
    norm_num
    ring
theorem vl_ok {V : Fin 157 → ℤ} (v : ℕ → ℤ) (d m : ℤ) {Ve : List ℤ} {Vc : List (List ℤ)} (hV : ∀ i, V i = ((List.range 5).map fun k => atIndex (arcColumns i) k*v k*d^(4-k)).sum*m)
    (h : tst v d m Ve Vc = true) : VL V Ve Vc := by
  unfold tst at h
  rw [forceZ_eq,forceZ_eq,forceZ_eq,forceZ_eq,forceZ_eq,gd_iff] at h
  refine ⟨fun i => ?_,fun i k => ?_⟩
  · rw [hV,row5 (A0.getD i []) _ (a0_ok.2 i).1 (a0_ok.2 i).2]
    exact rv_ok h.1 i (by rw [a0_ok.1]; exact i.2)
  · have h1 := rvv_ok h.2 i (by rw [a1_ok.1]; exact i.2)
    rw [hV,row5 ((A1.getD i []).getD k []) _ ((a1_ok.2 i).2 k).1 ((a1_ok.2 i).2 k).2]
    exact rv_ok h1 k (by rw [(a1_ok.2 i).1]; exact k.2)
end Bp.V
end
end

/- Source module: RWBpX -/
@[expose] public section

/-! The force test of a phase with the speeds and the sums in natural numbers: the positive and the negative terms are kept apart. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.W
open Finset
def Kc : ℕ := lit% 11*2^3824
theorem Kc_eq : Kc = 11*oA*oB := by decide +kernel
def Cq : ℕ := lit% 2^130
def pq : ℕ := lit% 2^100
def Gg : ℕ := nat_lit 79228162514264337593543950336
def gC : ℕ := lit% 79228162514264337593543950336*2^130
/-- the speed at a node plus `Cq` -/
def qN (a v : List ℕ) (ua uv m D CD : ℕ) (e s : ℤ) (n : Nd) (k : ℕ → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun z => seqN (Nat.add (Nat.mul (Nat.add (dotL a n.t) Kc) m) (Nat.mul z (Nat.add uv (Nat.mul oA n.sd)))) fun P =>
      seqN (Nat.add (Nat.mul (Nat.add ua (Nat.mul oA n.st)) m) (Nat.mul z (Nat.add (dotL v n.d) Kc))) fun N =>
      gd (Nat.ble (Nat.mul N pq) (Nat.add (Nat.mul P pq) CD)) (seqN (Nat.div (Nat.sub (Nat.add (Nat.mul P pq) CD) (Nat.mul N pq)) D) k))
    (fun z => seqN (Nat.add (Nat.mul (Nat.add (dotL a n.t) Kc) m) (Nat.mul (Nat.succ z) (Nat.add (dotL v n.d) Kc))) fun P =>
      seqN (Nat.add (Nat.mul (Nat.add ua (Nat.mul oA n.st)) m) (Nat.mul (Nat.succ z) (Nat.add uv (Nat.mul oA n.sd)))) fun N =>
      gd (Nat.ble (Nat.mul N pq) (Nat.add (Nat.mul P pq) CD)) (seqN (Nat.div (Nat.sub (Nat.add (Nat.mul P pq) CD) (Nat.mul N pq)) D) k))
    (Int.add (Int.mul e n.r) s)
theorem div_off {P N D : ℕ} {T : ℤ} (hD : 0 < D) (hT : T = ((P:ℤ)-N)*2^100) (h : Nat.ble (Nat.mul N pq) (Nat.add (Nat.mul P pq) (Cq*D)) = true) :
    ((Nat.div (Nat.sub (Nat.add (Nat.mul P pq) (Cq*D)) (Nat.mul N pq)) D:ℕ):ℤ) = T/D+Cq := by
  have h1 : N*pq ≤ P*pq+Cq*D := Nat.le_of_ble_eq_true h
  show (((P*pq+Cq*D-N*pq)/D:ℕ):ℤ) = _
  rw [Int.natCast_ediv,Nat.cast_sub h1,hT]
  have e : (((P*pq+Cq*D:ℕ):ℤ)-((N*pq:ℕ):ℤ)) = ((P:ℤ)-N)*2^100+(Cq:ℤ)*D := by
    push_cast
    rw [show ((pq:ℕ):ℤ) = 2^100 by decide +kernel]; ring
  rw [e,Int.add_mul_ediv_right _ _ (by exact_mod_cast hD.ne')]
theorem qN_ok {a v : List ℕ} {m D : ℕ} {e s : ℤ} {n : Nd} {k : ℕ → Bool} (hD : 0 < D) (h : qN a v (oB*sumL a) (oB*sumL v) m D (Cq*D) e s n k = true) :
    ∃ q : ℕ, (q:ℤ) = tN a v (cst (sumL a)) (cst (sumL v)) m e s n/D+Cq ∧ k q = true := by
  have hK : ((Kc:ℕ):ℤ) = 11*oA*oB := by rw [Kc_eq]; push_cast; ring
  have ht : tN a v (cst (sumL a)) (cst (sumL v)) m e s n = (((dotL a n.t:ℤ)+Kc-(oB*sumL a+oA*n.st))*m-(e*n.r+s)*((dotL v n.d:ℤ)+Kc-(oB*sumL v+oA*n.sd)))*2^100 := by
    show ((((dotL a n.t:ℕ):ℤ)+(((11*oA*oB:ℕ):ℤ)-((oB*sumL a:ℕ):ℤ))-((oA*n.st:ℕ):ℤ))*m-(e*n.r+s)*(((dotL v n.d:ℕ):ℤ)+(((11*oA*oB:ℕ):ℤ)-((oB*sumL v:ℕ):ℤ))-((oA*n.sd:ℕ):ℤ)))*((lit% 2^100:ℕ):ℤ) = _
    rw [show ((lit% 2^100:ℕ):ℤ) = 2^100 by norm_num,hK]
    push_cast; ring
  unfold qN at h
  have hz : Int.add (Int.mul e n.r) s = e*n.r+s := rfl
  rw [hz] at h
  rw [ht]
  generalize e*n.r+s = z at h ⊢
  cases z with
  | ofNat z =>
    replace h := h
    dsimp only at h
    rw [seqN_eq,seqN_eq,gd_iff,seqN_eq] at h
    refine ⟨_,div_off hD ?_ h.1,h.2⟩
    show _ = ((((dotL a n.t+Kc)*m+z*(oB*sumL v+oA*n.sd):ℕ):ℤ)-(((oB*sumL a+oA*n.st)*m+z*(dotL v n.d+Kc):ℕ):ℤ))*2^100
    push_cast
    show (_-(z:ℤ)*_)*_ = _
    ring
  | negSucc z =>
    replace h := h
    dsimp only at h
    rw [seqN_eq,seqN_eq,gd_iff,seqN_eq] at h
    refine ⟨_,div_off hD ?_ h.1,h.2⟩
    show _ = ((((dotL a n.t+Kc)*m+(z+1)*(dotL v n.d+Kc):ℕ):ℤ)-(((oB*sumL a+oA*n.st)*m+(z+1)*(oB*sumL v+oA*n.sd):ℕ):ℤ))*2^100
    rw [Int.negSucc_eq]
    push_cast
    ring
def rowQ (N : List Nd) (c0 c1 L : ℕ) (a v : List ℕ) (ua uv m D CD : ℕ) (e s : ℤ) : List ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool) (fun _ W P M k => k W P M) (fun n _ ih g W P M k => unc g fun h t => seqN (wF c0 c1 L n) fun w =>
    qN a v ua uv m D CD e s n fun q => seqN (Nat.add P (Nat.mul w (Nat.add (Nat.mul h q) gC))) fun P => seqN (Nat.add M (Nat.mul w (Nat.add (Nat.mul Gg q) (Nat.mul h Cq)))) fun M =>
      seqN (Nat.add W w) fun W => ih t W P M k) N
theorem rowQ_ok (N : List Nd) (c0 c1 L : ℕ) (a v : List ℕ) (m D : ℕ) (hD : 0 < D) (e s : ℤ) (g : List ℕ) (W P M : ℕ) (k : ℕ → ℕ → ℕ → Bool)
    (h : rowQ N c0 c1 L a v (oB*sumL a) (oB*sumL v) m D (Cq*D) e s g W P M k = true) :
    ∃ W1 P1 M1 : ℕ, k W1 P1 M1 = true ∧ ∀ k2 : ℕ → ℤ → Bool, row N c0 c1 L a v (cst (sumL a)) (cst (sumL v)) m e s D g W ((P:ℤ)-M) k2 = k2 W1 ((P1:ℤ)-M1) := by
  induction N generalizing g W P M with
  | nil => exact ⟨W,P,M,h,fun k2 => rfl⟩
  | cons n N ih =>
    have h : unc g (fun h t => seqN (wF c0 c1 L n) fun w =>
      qN a v (oB*sumL a) (oB*sumL v) m D (Cq*D) e s n fun q => seqN (Nat.add P (Nat.mul w (Nat.add (Nat.mul h q) gC))) fun P => seqN (Nat.add M (Nat.mul w (Nat.add (Nat.mul Gg q) (Nat.mul h Cq)))) fun M =>
        seqN (Nat.add W w) fun W => rowQ N c0 c1 L a v (oB*sumL a) (oB*sumL v) m D (Cq*D) e s t W P M k) = true := h
    rw [unc_eq,seqN_eq] at h
    obtain ⟨q,hq,h⟩ := qN_ok hD h
    rw [seqN_eq,seqN_eq,seqN_eq] at h
    obtain ⟨W1,P1,M1,h1,h2⟩ := ih _ _ _ _ h
    refine ⟨W1,P1,M1,h1,fun k2 => ?_⟩
    rw [←h2 k2]
    have e1 : row (n::N) c0 c1 L a v (cst (sumL a)) (cst (sumL v)) m e s D g W ((P:ℤ)-M) k2 = unc g fun h t => seqN (wF c0 c1 L n) fun w =>
      forceZ (Int.add ((P:ℤ)-M) (Int.mul (Int.sub (Int.ofNat h) g0) (Int.mul (Int.ofNat w) (qT a v (cst (sumL a)) (cst (sumL v)) m e s D n)))) fun S => seqN (Nat.add W w) fun W =>
        row N c0 c1 L a v (cst (sumL a)) (cst (sumL v)) m e s D t W S k2 := rfl
    rw [e1,unc_eq,seqN_eq,forceZ_eq,seqN_eq,qT,forceZ_eq]
    refine congrArg (row N c0 c1 L a v (cst (sumL a)) (cst (sumL v)) m e s D (tl g) (Nat.add W (wF c0 c1 L n)) · k2) ?_
    generalize wF c0 c1 L n = w
    show ((P:ℤ)-M)+(((hd g:ℕ):ℤ)-((Gg:ℕ):ℤ))*((w:ℤ)*(tN a v (cst (sumL a)) (cst (sumL v)) m e s n/D)) = ((P+w*(hd g*q+gC):ℕ):ℤ)-((M+w*(Gg*q+hd g*Cq):ℕ):ℤ)
    rw [show gC = Gg*Cq by decide +kernel]
    generalize tN a v (cst (sumL a)) (cst (sumL v)) m e s n/D = y at hq ⊢
    push_cast
    rw [hq]; ring
theorem cv_two (l : List ℤ) (k : List ℕ → Bool) (h : cv l k = true) : ∃ m, k m = true ∧ ∀ k2 : List ℕ → Bool, cv l k2 = k2 m := by
  induction l generalizing k with
  | nil => exact ⟨[],h,fun _ => rfl⟩
  | cons z l ih =>
    cases z with
    | ofNat n =>
      have e (k : List ℕ → Bool) : cv (Int.ofNat n::l) k = seqN (Nat.add n oA) fun n => cv l fun l => k (List.cons n l) := rfl
      rw [e,seqN_eq] at h
      obtain ⟨m,h1,h2⟩ := ih _ h
      exact ⟨_,h1,fun k2 => by rw [e,seqN_eq,h2]⟩
    | negSucc n =>
      have e (k : List ℕ → Bool) : cv (Int.negSucc n::l) k = gd (Nat.ble (Nat.succ n) oA) (seqN (Nat.sub oA (Nat.succ n)) fun n => cv l fun l => k (List.cons n l)) := rfl
      rw [e,gd_iff,seqN_eq] at h
      obtain ⟨m,h1,h2⟩ := ih _ h.2
      exact ⟨_,h1,fun k2 => by rw [e,h.1,seqN_eq,h2]; rfl⟩
def nz (z : ℤ) (k : ℕ → Bool) : Bool := Int.rec (motive := fun _ => Bool) (fun n => seqN n k) (fun _ => false) z
theorem nz_ok {z : ℤ} {k : ℕ → Bool} (h : nz z k = true) : ∃ n : ℕ, z = n ∧ k n = true := by
  cases z with
  | ofNat n => exact ⟨n,rfl,(seqN_eq n k).symm.trans h⟩
  | negSucc n => exact Bool.noConfusion (h : false = true)
section
variable (Sc : ℤ) (Ve : List ℤ) (Vc : List (List ℤ)) (Re : List ℤ) (Rc : List (List ℤ)) (cs : List ℕ) (gs : List (List ℕ))
def rowIQ (i W P M : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool := seqN (cs.getD i 0) fun c0 => seqN (cs.getD (Nat.succ i) 0) fun c1 => seqN (Nat.sub c1 c0) fun L =>
  cv (Rc.getD i []) fun a => cv (Vc.getD i []) fun v => seqN (Nat.mul oB (sumL a)) fun ua => seqN (Nat.mul oB (sumL v)) fun uv => nz (Int.mul ms (Int.sub (Ve.getD (Nat.succ i) 0) (Ve.getD i 0))) fun m =>
  forceZ (Int.sub (Re.getD (Nat.succ i) 0) (Re.getD i 0)) fun e => forceZ (Int.mul (Int.add (Re.getD (Nat.succ i) 0) (Re.getD i 0)) ms) fun s =>
  nz (Int.mul (Int.mul m11 Sc) (Int.sub (Ve.getD (Nat.succ i) 0) (Ve.getD i 0))) fun D => gd (Nat.ble 1 D) (seqN (Nat.mul Cq D) fun CD => rowQ ND c0 c1 L a v ua uv m D CD e s (gs.getD i []) W P M k)
theorem rowIQ_ok {i W P M : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : rowIQ Sc Ve Vc Re Rc cs gs i W P M k = true) :
    ∃ W1 P1 M1 : ℕ, k W1 P1 M1 = true ∧ ∀ k2 : ℕ → ℤ → Bool, rowI Sc Ve Vc Re Rc cs gs i W ((P:ℤ)-M) k2 = k2 W1 ((P1:ℤ)-M1) := by
  unfold rowIQ at h
  rw [seqN_eq,seqN_eq,seqN_eq] at h
  obtain ⟨a,h,ha⟩ := cv_two _ _ h
  obtain ⟨v,h,hv⟩ := cv_two _ _ h
  rw [seqN_eq,seqN_eq] at h
  obtain ⟨m,hm,h⟩ := nz_ok h
  rw [forceZ_eq,forceZ_eq] at h
  obtain ⟨D,hD,h⟩ := nz_ok h
  rw [gd_iff,seqN_eq] at h
  obtain ⟨W1,P1,M1,h1,h2⟩ := rowQ_ok ND _ _ _ a v m D (Nat.le_of_ble_eq_true h.1) _ _ _ _ _ _ _ h.2
  refine ⟨W1,P1,M1,h1,fun k2 => ?_⟩
  unfold rowI
  rw [seqN_eq,seqN_eq,seqN_eq,ha,hv,forceZ_eq,forceZ_eq,forceZ_eq,forceZ_eq,forceZ_eq,forceZ_eq,hm,hD]
  exact h2 k2
def rowsQ (n : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool) (fun W P M k => k W P M)
  (fun i ih W P M k => rowIQ Sc Ve Vc Re Rc cs gs i W P M fun W P M => ih W P M k) n
theorem rowsQ_ok (n : ℕ) {W P M : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : rowsQ Sc Ve Vc Re Rc cs gs n W P M k = true) :
    ∃ W1 P1 M1 : ℕ, k W1 P1 M1 = true ∧ ∀ k2 : ℕ → ℤ → Bool, rows Sc Ve Vc Re Rc cs gs n W ((P:ℤ)-M) k2 = k2 W1 ((P1:ℤ)-M1) := by
  induction n generalizing W P M k with
  | zero => exact ⟨W,P,M,h,fun _ => rfl⟩
  | succ n ih =>
    have h : rowIQ Sc Ve Vc Re Rc cs gs n W P M (fun W P M => rowsQ Sc Ve Vc Re Rc cs gs n W P M k) = true := h
    obtain ⟨W1,P1,M1,h1,h2⟩ := rowIQ_ok Sc Ve Vc Re Rc cs gs h
    obtain ⟨W2,P2,M2,h3,h4⟩ := ih h1
    refine ⟨W2,P2,M2,h3,fun k2 => ?_⟩
    have e : rows Sc Ve Vc Re Rc cs gs (n+1) W ((P:ℤ)-M) k2 = rowI Sc Ve Vc Re Rc cs gs n W ((P:ℤ)-M) fun W S => rows Sc Ve Vc Re Rc cs gs n W S k2 := rfl
    rw [e,h2,h4]
/-- the whole test -/
def testQ (es : List (List ℕ)) (F : ℤ) : Bool := forceZ Sc fun Sc => rowsQ Sc Ve Vc Re Rc cs gs 13 (nat_lit 0) (nat_lit 0) (nat_lit 0) fun W P M =>
  forceZ (cutT Sc Re cs es) fun e => gd (Nat.ble (Nat.mul 100 W) (Nat.mul 101 (lit% 2^224)))
    (forceZ (Int.sub (Int.ofNat P) (Int.ofNat M)) fun S => forceZ (Int.sub (Int.add (Int.add S S) e) (Int.mul F p320)) fun x => Nat.ble (Int.natAbs x) (lit% 2^320))
theorem testQ_ok {es : List (List ℕ)} {F : ℤ} (h1 : ∀ i : Fin 13, (Vc.getD i []).length = 11 ∧ (Rc.getD i []).length = 11 ∧ Ve.getD i 0 < Ve.getD (i+1) 0)
    (h2 : ∀ k : Fin 12, |rC Re Sc (k+1)| ≤ 2^102) (h : testQ Sc Ve Vc Re Rc cs gs es F = true) : FChk Sc Ve Vc Re Rc cs gs es F := by
  refine test_ok Sc Ve Vc Re Rc cs gs h1 h2 ?_
  unfold testQ at h
  rw [forceZ_eq] at h
  obtain ⟨W1,P1,M1,h3,h4⟩ := rowsQ_ok Sc Ve Vc Re Rc cs gs 13 h
  unfold test
  rw [forceZ_eq]
  refine (h4 _).trans ?_
  rw [forceZ_eq,gd_iff,forceZ_eq] at h3
  rw [forceZ_eq,gd_iff]
  exact h3
end
end Bp.W
end
end
