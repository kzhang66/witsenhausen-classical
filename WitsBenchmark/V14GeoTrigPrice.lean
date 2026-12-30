/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14GeoArrow_M



public import WitsBenchmark.V14GeoTrig14





public import WitsBenchmark.V14GeoAngles

/- Source module: V14GeoTrigData -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {z x d : ℝ} {j n : ℕ}

def num18 (j : ℕ) := 1122080398179273741024630782718750000000000000000*j^0+3195581181537795266847881250000000000000*j^4+130010280194951281125000000000*j^8+747994448565000000*j^12+1170450*j^16
def sub18 (j : ℕ) := 146677176232584802748317749375000000000000000*j^2+27848202017758564416975000000000000*j^6+377662397080468500000000*j^10+1074473100000*j^14+1*j^18
def den18 : ℕ := 1122080398179273741024630782718750000000000000000

def num20 (j : ℕ) := 1630943858753574382579300842681703125000000000000000000*j^0+4644777247365185420363395396875000000000000000*j^4+188969942263361687115187500000000000*j^8+1087209930989227500000000*j^12+1701249075000*j^16+1*j^20
def sub20 (j : ℕ) := 213195275654062010794679848716562500000000000000000*j^2+40477361632812073380073162500000000000000*j^6+548932294156460964750000000000*j^10+1561746650850000000*j^14+1453500*j^18
def den20 : ℕ := 1630943858753574382579300842681703125000000000000000000

def num21 (j : ℕ) := 34249821033825062034165317696315765625000000000000000000*j^1+19508064438933778765526260666875000000000000000*j^5+440929865281177269935437500000000000*j^9+1756262196213367500000000*j^13+2101542975000*j^17+1*j^21
def sub21 (j : ℕ) := 1492366929578434075562758941015937500000000000000000*j^3+121432084898436220140219487500000000000000*j^7+1047961652480516387250000000000*j^11+2186445311190000000*j^15+1606500*j^19
def den21 : ℕ := 3424982103382506203416531769631576562500000000000000000000

def ctg (n : ℕ) := (0x47d00055db0010d520022ad7003ae5500597b4007e6d200a9b8900db5a801134fc0151948019624a01e0fb90232143028969302e6f4b034ab0603b495a04249d6049ac010516f5d0599365062178d06afb450743df207ddef7087ddaf092396e09cf1830a805360b373ca0bf3c7a0cb5e7d0d7d9030e4ab360f1d43b0ff532f10d272c11b4f45129ca8713897fa147b6a01572577166e376176ef9018748b1197edc01a8dda31ba17341cb994f1dd62c71ef726a201c7052145f5b2273a3023a564024db2432614cee27524f128938f829d87ab2b20fad2c6cfa12dbc6202f0f1c6306512631be2d3331a55b347974a35db726374037638a7abb3a11b753b7e41f3ced3333e5e7293fd1e75414778942bf0d444388c645b3dca4730e4948af8ac4a2fb584bb14b34d343204eb84ff503d8b251c3c98534af0f54d2e74565b92357e4d78596e9ce5af8c7f5c833e55e0de595f98a3661235d362adf8c64385b865c26b2674c0d468d52786a5d9f96be55b46d6c4036ef234670771db71fae20737d67774fe941767e4e377fc7c279790437af3cd17c6cbd47de3bba7f58af180cb7ea823c11783aa4ed85161e6867f67a87e6127894a06e8aab2d18c096d58d64b048ebcdea9011e169163a1b92b209093fd00e954473396884a197c86fc9904ced9a3d5239b71e4e9ca27249dcee5e9ef72bca01b2ffa13adf0a256259a36cf0ca47f2dea58ccaaa695b4ea799db0a8992b8a993955aa8907bab79723ac64c4cad4aef9ae2be35af0790eafdde99b0aedf1b17a636b24068db300e23b3bbc2ab470fdab520870b5ca531b66e566b70c861b7a4d77b837406b8c3b71b94a322b9caa87ba45119bab9653bb279babb8fad7bbf193abc4d47cbca2c39bcf2017bd3afbfbd7dae5bdba141bdf0292be1fe9ebe49532be6c622be89148be9f686beaf5c2beb8eeebebc1fe >>> (28*n))%268435456

def stg (n : ℕ) := (0x48749013c92b02309ba03247f104182ca050b94105fea5106f14f507e382b08d52ed09c643b0ab6b110ba666e0c955510d836bb0e709ad0f5cd28104802f11321c8121b0f61302cc213e943114ce64f15b222516946bf177532b18546791931fba1a0ddff1ae805f1bc05ee1c96dc61d6b7011e3e0ba1f0ea121fdd22820a981e2173b1b223ba4623014c923c49cf2485889254402625fffdc26b96e1277046f28247c128d60172984cb22a30cd82ad9fcf2b804e42c23b642cc42a02d619ec2dfc0a02e936162f279ac2fb8ac330468c030d130c315891131dca3f325d60832dabe33354b4933cb3b7343e4af34addb63519e53358261435e7488364894436a63df37003f4375692537a931337f816738433cc388a9f138ce38b390e0513949ffe398225239b671139e6e043a136f63a3c1b73a60e1d3a81bff3a9eb3a3ab7bb03accd463addfe43aeb37a3af47f73af9d543afb3893af8a953af227c3ae7b443ad94f83ac6fa73ab0b663a9684c3a786753a566023a307163a069dc39d8e7e39a752e3971e22393899338fb7bd38ba8e33875d49382d53a37e110337910f6373d56936e5eb4368ad36362c15035c9b683563be734fa33b348d1d3341c82633a86ab3330ddf32b5e42323785831b5ca73130bbc30a8624301cc712f8df392efbf152e66ca22dce87e2d3334d2c94db52bf38602b4f3fb2aa813529fe0c1295135628a19ad27ef482273a4932682aa325c8775250bbd2244c884238ae5722c6e1b22008a12137ebe206d1491fa011b1ed0f101dffc041d2c8da1c576711b805af1aa777b19cccbb18f065b18125471732a6b16516b9156eb20148a89413a500912be27511d60cf10ecc0f10025300f16d2c0e2a5000d3cda80c4e8240b5f5720a6f693097ec86088d84f079baf006a956b05b68c304c35fe03cfe1e02dc22a01e832600f42170000002 >>> (28*n))%268435456


def angleOK (j : ℕ) := decide (
  ctg j*den18 + sub18 j*100000000 ≤ (den18 + num18 j)*100000000 ∧
  (num20 j + den20)*100000000 ≤ (ctg j+5)*den20 + sub20 j*100000000 ∧
  num21 j*100000000 ≤ stg j*den21 + sub21 j*100000000)

theorem angle_all : inspectAll angleOK 195 = true := by decide +kernel

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoTrigSeries -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {z x d : ℝ} {j n : ℕ}


theorem freq_pow2 (j n : ℕ) :
    (freq*((j:ℝ)/100))^(n*2) = ((j:ℝ)^2/3825)^n := by
  rw [Nat.mul_comm n 2,pow_mul,mul_pow,freq_sq]
  congr 1
  ring

theorem freq_pow1 (j n : ℕ) :
    (freq*((j:ℝ)/100))^(n*2+1) = ((j:ℝ)^2/3825)^n * (freq*((j:ℝ)/100)) := by
  rw [pow_succ,freq_pow2]

theorem series18 (j : ℕ) :
    1-(freq*((j:ℝ)/100))^2/2+(freq*((j:ℝ)/100))^4/24-(freq*((j:ℝ)/100))^6/720+(freq*((j:ℝ)/100))^8/40320-(freq*((j:ℝ)/100))^10/3628800+(freq*((j:ℝ)/100))^12/479001600-(freq*((j:ℝ)/100))^14/87178291200+(freq*((j:ℝ)/100))^16/20922789888000-(freq*((j:ℝ)/100))^18/6402373705728000 = ((num18 j:ℝ)-sub18 j)/den18 := by
  rw [show (freq*((j:ℝ)/100))^2 = _ from freq_pow2 j 1]
  rw [show (freq*((j:ℝ)/100))^4 = _ from freq_pow2 j 2]
  rw [show (freq*((j:ℝ)/100))^6 = _ from freq_pow2 j 3]
  rw [show (freq*((j:ℝ)/100))^8 = _ from freq_pow2 j 4]
  rw [show (freq*((j:ℝ)/100))^10 = _ from freq_pow2 j 5]
  rw [show (freq*((j:ℝ)/100))^12 = _ from freq_pow2 j 6]
  rw [show (freq*((j:ℝ)/100))^14 = _ from freq_pow2 j 7]
  rw [show (freq*((j:ℝ)/100))^16 = _ from freq_pow2 j 8]
  rw [show (freq*((j:ℝ)/100))^18 = _ from freq_pow2 j 9]
  unfold num18 sub18 den18
  push_cast
  ring

theorem series20 (j : ℕ) :
    1-(freq*((j:ℝ)/100))^2/2+(freq*((j:ℝ)/100))^4/24-(freq*((j:ℝ)/100))^6/720+(freq*((j:ℝ)/100))^8/40320-(freq*((j:ℝ)/100))^10/3628800+(freq*((j:ℝ)/100))^12/479001600-(freq*((j:ℝ)/100))^14/87178291200+(freq*((j:ℝ)/100))^16/20922789888000-(freq*((j:ℝ)/100))^18/6402373705728000+(freq*((j:ℝ)/100))^20/2432902008176640000 = ((num20 j:ℝ)-sub20 j)/den20 := by
  rw [show (freq*((j:ℝ)/100))^2 = _ from freq_pow2 j 1]
  rw [show (freq*((j:ℝ)/100))^4 = _ from freq_pow2 j 2]
  rw [show (freq*((j:ℝ)/100))^6 = _ from freq_pow2 j 3]
  rw [show (freq*((j:ℝ)/100))^8 = _ from freq_pow2 j 4]
  rw [show (freq*((j:ℝ)/100))^10 = _ from freq_pow2 j 5]
  rw [show (freq*((j:ℝ)/100))^12 = _ from freq_pow2 j 6]
  rw [show (freq*((j:ℝ)/100))^14 = _ from freq_pow2 j 7]
  rw [show (freq*((j:ℝ)/100))^16 = _ from freq_pow2 j 8]
  rw [show (freq*((j:ℝ)/100))^18 = _ from freq_pow2 j 9]
  rw [show (freq*((j:ℝ)/100))^20 = _ from freq_pow2 j 10]
  unfold num20 sub20 den20
  push_cast
  ring

theorem series21 (j : ℕ) :
    (freq*((j:ℝ)/100))-(freq*((j:ℝ)/100))^3/6+(freq*((j:ℝ)/100))^5/120-(freq*((j:ℝ)/100))^7/5040+(freq*((j:ℝ)/100))^9/362880-(freq*((j:ℝ)/100))^11/39916800+(freq*((j:ℝ)/100))^13/6227020800-(freq*((j:ℝ)/100))^15/1307674368000+(freq*((j:ℝ)/100))^17/355687428096000-(freq*((j:ℝ)/100))^19/121645100408832000+(freq*((j:ℝ)/100))^21/51090942171709440000 = ((num21 j:ℝ)-sub21 j)/den21*freq := by
  rw [show (freq*((j:ℝ)/100))^3 = _ from freq_pow1 j 1]
  rw [show (freq*((j:ℝ)/100))^5 = _ from freq_pow1 j 2]
  rw [show (freq*((j:ℝ)/100))^7 = _ from freq_pow1 j 3]
  rw [show (freq*((j:ℝ)/100))^9 = _ from freq_pow1 j 4]
  rw [show (freq*((j:ℝ)/100))^11 = _ from freq_pow1 j 5]
  rw [show (freq*((j:ℝ)/100))^13 = _ from freq_pow1 j 6]
  rw [show (freq*((j:ℝ)/100))^15 = _ from freq_pow1 j 7]
  rw [show (freq*((j:ℝ)/100))^17 = _ from freq_pow1 j 8]
  rw [show (freq*((j:ℝ)/100))^19 = _ from freq_pow1 j 9]
  rw [show (freq*((j:ℝ)/100))^21 = _ from freq_pow1 j 10]
  unfold num21 sub21 den21
  push_cast
  ring

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoTrig21 -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {z x d : ℝ} {j n : ℕ}

theorem deg15 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000) := by
  apply raise_zero (f:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000))
    (d:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200)) _ (by norm_num) deg14 hz
  intro z
  convert ((Real.hasDerivAt_sin z).sub ((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' z).pow 15).div_const 1307674368000))) using 1
  ring

theorem deg16 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-(cos z) := by
  apply raise_zero (f:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-(cos z))
    (d:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000)) _ (by norm_num) deg15 hz
  intro z
  convert ((((((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800)).add (((hasDerivAt_id' z).pow 12).div_const 479001600)).sub (((hasDerivAt_id' z).pow 14).div_const 87178291200)).add (((hasDerivAt_id' z).pow 16).div_const 20922789888000)).sub (Real.hasDerivAt_cos z)) using 1
  ring

theorem deg17 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-(sin z) := by
  apply raise_zero (f:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-(sin z))
    (d:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-(cos z)) _ (by norm_num) deg16 hz
  intro z
  convert ((((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' z).pow 15).div_const 1307674368000)).add (((hasDerivAt_id' z).pow 17).div_const 355687428096000)).sub (Real.hasDerivAt_sin z)) using 1
  ring

theorem deg18 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000) := by
  apply raise_zero (f:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000))
    (d:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-(sin z)) _ (by norm_num) deg17 hz
  intro z
  convert ((Real.hasDerivAt_cos z).sub ((((((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800)).add (((hasDerivAt_id' z).pow 12).div_const 479001600)).sub (((hasDerivAt_id' z).pow 14).div_const 87178291200)).add (((hasDerivAt_id' z).pow 16).div_const 20922789888000)).sub (((hasDerivAt_id' z).pow 18).div_const 6402373705728000))) using 1
  ring

theorem deg19 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000) := by
  apply raise_zero (f:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000))
    (d:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000)) _ (by norm_num) deg18 hz
  intro z
  convert ((Real.hasDerivAt_sin z).sub ((((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' z).pow 15).div_const 1307674368000)).add (((hasDerivAt_id' z).pow 17).div_const 355687428096000)).sub (((hasDerivAt_id' z).pow 19).div_const 121645100408832000))) using 1
  ring

theorem deg20 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000+z^20/2432902008176640000-(cos z) := by
  apply raise_zero (f:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000+z^20/2432902008176640000-(cos z))
    (d:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000)) _ (by norm_num) deg19 hz
  intro z
  convert ((((((((((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720)).add (((hasDerivAt_id' z).pow 8).div_const 40320)).sub (((hasDerivAt_id' z).pow 10).div_const 3628800)).add (((hasDerivAt_id' z).pow 12).div_const 479001600)).sub (((hasDerivAt_id' z).pow 14).div_const 87178291200)).add (((hasDerivAt_id' z).pow 16).div_const 20922789888000)).sub (((hasDerivAt_id' z).pow 18).div_const 6402373705728000)).add (((hasDerivAt_id' z).pow 20).div_const 2432902008176640000)).sub (Real.hasDerivAt_cos z)) using 1
  ring

theorem deg21 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000+z^21/51090942171709440000-(sin z) := by
  apply raise_zero (f:=fun z => z-z^3/6+z^5/120-z^7/5040+z^9/362880-z^11/39916800+z^13/6227020800-z^15/1307674368000+z^17/355687428096000-z^19/121645100408832000+z^21/51090942171709440000-(sin z))
    (d:=fun z => 1-z^2/2+z^4/24-z^6/720+z^8/40320-z^10/3628800+z^12/479001600-z^14/87178291200+z^16/20922789888000-z^18/6402373705728000+z^20/2432902008176640000-(cos z)) _ (by norm_num) deg20 hz
  intro z
  convert ((((((((((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040)).add (((hasDerivAt_id' z).pow 9).div_const 362880)).sub (((hasDerivAt_id' z).pow 11).div_const 39916800)).add (((hasDerivAt_id' z).pow 13).div_const 6227020800)).sub (((hasDerivAt_id' z).pow 15).div_const 1307674368000)).add (((hasDerivAt_id' z).pow 17).div_const 355687428096000)).sub (((hasDerivAt_id' z).pow 19).div_const 121645100408832000)).add (((hasDerivAt_id' z).pow 21).div_const 51090942171709440000)).sub (Real.hasDerivAt_sin z)) using 1
  ring


end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoTrigBox -/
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

theorem trig_box (hj : j ≤ 194) :
    (ctg j:ℝ) ≤ (1+cos (freq*(j/100)))*100000000 ∧
    (1+cos (freq*(j/100)))*100000000 ≤ (ctg j:ℝ)+5 ∧
    (sin (freq*(j/100))/freq)*100000000 ≤ (stg j:ℝ) := by
  have h := inspect_spec angleOK angle_all (by omega : j < 195)
  rw [angleOK,decide_eq_true_eq] at h
  have hx : 0 ≤ freq*((j:ℝ)/100) := mul_nonneg freq_pos.le (by positivity)
  refine ⟨?_,?_,?_⟩
  · have ht := deg18 _ hx
    rw [series18] at ht
    have hu : (ctg j:ℝ)*den18 + sub18 j*100000000 ≤ (den18+(num18 j:ℝ))*100000000 := by
      exact_mod_cast h.1
    have hp : 0 < (den18:ℝ) := by exact_mod_cast (by decide : 0 < den18)
    have hv := (div_le_iff₀ hp).mp (sub_nonneg.mp ht)
    apply le_of_mul_le_mul_right _ hp
    linarith only [hu,hv]
  · have ht := deg20 _ hx
    rw [series20] at ht
    have hu : ((num20 j:ℝ)+den20)*100000000 ≤ ((ctg j:ℝ)+5)*den20+sub20 j*100000000 := by
      exact_mod_cast h.2.1
    have hp : 0 < (den20:ℝ) := by exact_mod_cast (by decide : 0 < den20)
    have hv := (le_div_iff₀ hp).mp (sub_nonneg.mp ht)
    apply le_of_mul_le_mul_right _ hp
    linarith only [hu,hv]
  have ht := deg21 _ hx
  rw [series21] at ht
  have hu : (num21 j:ℝ)*100000000 ≤ (stg j:ℝ)*den21+sub21 j*100000000 := by
    exact_mod_cast h.2.2
  have hp : 0 < (den21:ℝ) := by exact_mod_cast (by decide : 0 < den21)
  have hv := (le_div_iff₀ hp).mp ((div_le_iff₀ freq_pos).mpr (sub_nonneg.mp ht))
  apply le_of_mul_le_mul_right _ hp
  linarith only [hu,hv]

end Wits.Gaussian.V14.Geo
end
end

/- Source module: V14GeoTrigPrice -/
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
variable {A L U K J H c : ℕ}

def pairPrice (k z : ℕ) :=
  k*z + 20000000000 - (k*100000000 + 35*z)

def cosineCost (k K j J : ℕ) :=
  let p := ctg (J+1)
  let q := ctg j+5
  min (min (pairPrice k p) (pairPrice (K+1) p))
    (min (pairPrice k q) (pairPrice (K+1) q))

def sineCost (j J : ℕ) :=
  if J < 97 then stg (J+1) else if 98 ≤ j then stg j else 61847000

def testAngle (A k K j J c : ℕ) :=
  65000000000 + 50000*c + (A-119)*sineCost j J ≤ 5*cosineCost k K j J

theorem c_upper (hj : j ≤ 194) : ctg j ≤ 200000000 := by
  have hh : (ctg j:ℝ) ≤ 200000000 := by
    linarith only [(trig_box hj).1,Real.cos_le_one (freq*((j:ℝ)/100))]
  exact_mod_cast hh

theorem pair_floor (hk : k ≤ 96) (hc : c ≤ 200000005) :
    ((pairPrice k c:ℝ)-16500000000) / 10000000000 =
      ((k:ℝ)/100-0.35) * ((c:ℝ)/100000000-1) := by
  rw [pairPrice,Nat.cast_sub (by omega : k*100000000+35*c ≤ k*c+20000000000)]
  push_cast
  ring

theorem cos_floor (hk : K ≤ 95) (hv : k ≤ K) (hj : j ≤ J) (hJ : J < 194)
    (hx : x ∈ Icc ((k:ℝ)/100) (((K:ℝ)+1)/100))
    (hy : y ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100)) :
    ((cosineCost k K j J:ℝ)-16500000000) / 10000000000 ≤ (x-0.35)*cos (freq*y) := by
  have ht := (trig_box (by omega : J+1 ≤ 194)).1
  rw [Nat.cast_add,Nat.cast_one] at ht
  have hu := (trig_box (by omega : j ≤ 194)).2.1
  have h1 : (J:ℝ)+1 ≤ 194 := by exact_mod_cast (by omega : J+1 ≤ 194)
  have he := (distance_angles (by positivity) (by linarith only [h1]) hy).1
  have h2 : cos (freq*y) ∈ Icc ((ctg (J+1):ℝ)/100000000-1)
      (((ctg j+5:ℕ):ℝ)/100000000-1) := by
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact ⟨by linarith only [he.1,ht],by linarith only [he.2,hu]⟩
  have h3 : x-0.35 ∈ Icc ((k:ℝ)/100-0.35) (((K+1:ℕ):ℝ)/100-0.35) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨sub_le_sub_right hx.1 _,sub_le_sub_right hx.2 _⟩
  refine le_trans ?_ (prod_min h3 h2)
  have hc := c_upper (by omega : J+1 ≤ 194)
  have hd := c_upper (by omega : j ≤ 194)
  have hh {r s : ℕ} (hh1 : r ≤ 96) (hh2 : s ≤ 200000005) (hh3 : cosineCost k K j J ≤ pairPrice r s) :
      ((cosineCost k K j J:ℝ)-16500000000) / 10000000000 ≤
        ((r:ℝ)/100-0.35) * ((s:ℝ)/100000000-1) := by
    rw [← pair_floor hh1 hh2]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hh3) _) (by norm_num)
  unfold rectangleMin
  exact le_min (le_min
      (hh (by omega) (by omega) ((min_le_left ..).trans (min_le_left ..)))
      (hh (by omega) (by omega) ((min_le_left ..).trans (min_le_right ..))))
    (le_min
      (hh (by omega) (by omega) ((min_le_right ..).trans (min_le_left ..)))
      (hh (by omega) (by omega) ((min_le_right ..).trans (min_le_right ..))))

end Wits.Gaussian.V14.Geo
end
end
