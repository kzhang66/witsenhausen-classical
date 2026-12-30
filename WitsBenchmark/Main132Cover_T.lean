/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.BWTrial
public import WitsBenchmark.CP62NoiseJoint
public import WitsBenchmark.CP75Rapid

public import WitsBenchmark.CP85TallyBase


public import WitsBenchmark.BWJ2A20_M
public import WitsBenchmark.CP85TallyTrialOffer0A13B00_M
public import WitsBenchmark.CP85Dispatch
public import WitsBenchmark.CP85TallyOffer5A10B01_M
public import WitsBenchmark.CP85TallyOffer0A10B07_M
public import WitsBenchmark.BWJ1A10
public import WitsBenchmark.P94LinkEntire
public import WitsBenchmark.CP94FirstRising
public import WitsBenchmark.Main96Chain_M
public import WitsBenchmark.Main89Reach_T

/- Source module: BWJ0A10Source -/
@[expose] public section

-- V14StablePartialAverage.lean
section
/-! The upper bound on the outward offset is available separately for
the two halves of the price integral. In particular intervals contained
in [0,0.225] use cap 0.225 throughout their fixed prior certificates. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 13000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
variable {k : CenterRange} {i j : ℕ} {p : Parameters}
variable {x y z v t n₁ n₂ V F : ℝ}

theorem OutwardSum.increasing (h : OutwardSum k n₁ n₂ V F x y v) : x < y := by
  induction h with
  | one xy _ _ _ => exact xy
  | add _ _ ih jh => exact ih.trans jh

theorem OutwardSum.capped (h : OutwardSum k n₁ n₂ V F x y v)
    (hs : Sources p k 0.46 0.90 0.093 0.20 0 t n₁ n₂ V F)
    (hi : i < k.columns) (hj : j < k.rows) (he : y ≤ t) : OffsetSum p k i j x y v := by
  induction h with
  | one xy hx hy estimate =>
    refine .one xy ?_
    intro z hz
    exact hs.point hi hj (by norm_num) (by norm_num)
      ⟨by linarith only [hx,hz.1],hz.2.trans he⟩ (by linarith only [hz.2,hy]) (estimate z hz)
  | add _ r ih jh => exact .add (ih (r.increasing.le.trans he)) (jh he)

def AverageSegment (k : CenterRange) (x y v : ℝ) :=
  ∃ n₁ n₂ V F, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
    WideSource k 0.46 0.90 0.093 0.20 0 y n₁ n₂ V F ∧
    AverageTree k n₁ n₂ V F x y v

theorem AverageSegment.sound (h : AverageSegment k x y v)
    (hp : p.σ=5) (hi : i < k.columns) (hj : j < k.rows) : OffsetSum p k i j x y v := by
  obtain ⟨n₁,n₂,V,F,h₁,h₂,h₃,hF,hs,ht⟩ := h
  exact (ht.sound h₁ h₂ h₃ hF).capped (hs.sound hp (by norm_num) (by norm_num)) hi hj le_rfl

theorem Seven.corners (H : Seven p k) (hi : i < k.columns) (hj : j < k.rows) :
    CornerStages p k i j := by
  refine ⟨?_,H.one.sound hi hj (by norm_num) (by norm_num),
    H.two.sound hi hj (by norm_num) (by norm_num),H.three.sound hi hj (by norm_num) (by norm_num),
    H.four.sound hi hj (by norm_num) (by norm_num),H.five.sound hi hj (by norm_num) (by norm_num),
    H.six.sound hi hj (by norm_num) (by norm_num)⟩
  obtain ⟨n₁,n₂,V,F,v,hs,hv,hv'⟩ := H.start
  exact ⟨v,hv.sound hs hi hj,hv'⟩

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster0At10.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

theorem row0a10p0_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 0 1 := by
  apply PartitionTest.one
  have h := row0a10p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p1 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,210,230,
    90319483068246901,129239911203134128,82577783740814046,123418079468266318,0,
    0,13796300336110081,68781483404703965,13796300336110081,103538076453756025⟩

theorem row0a10p1_valid : row0a10p1.Valid := by decide +kernel

theorem row0a10p1_flux : row0a10p1.Flux := by decide +kernel

theorem row0a10p1_verified : row0a10p1.claim :=
  BW.Trial.claim_of row0a10p1_valid row0a10p1_flux (by decide +kernel)

theorem row0a10p1_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 1 2 := by
  apply PartitionTest.one
  have h := row0a10p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p2 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,230,250,
    102326305077440214,119215532212800767,80505986533713083,120050623743644099,0,
    0,17059477834170914,63446508699542169,17059477834170914,97035110629161200⟩

theorem row0a10p2_valid : row0a10p2.Valid := by decide +kernel

theorem row0a10p2_flux : row0a10p2.Flux := by decide +kernel

theorem row0a10p2_verified : row0a10p2.claim :=
  BW.Trial.claim_of row0a10p2_valid row0a10p2_flux (by decide +kernel)

theorem row0a10p2_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 2 3 := by
  apply PartitionTest.one
  have h := row0a10p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p3 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,250,290,
    127206600618751355,110130339355189109,83172334299207637,124473898150898424,20000000000000000,
    0,20017077992237428,63155256306970209,24790212101747743,92724751610270334⟩

theorem row0a10p3_valid : row0a10p3.Valid := by decide +kernel

theorem row0a10p3_flux : row0a10p3.Flux := by decide +kernel

theorem row0a10p3_verified : row0a10p3.claim :=
  BW.Trial.claim_of row0a10p3_valid row0a10p3_flux (by decide +kernel)

theorem row0a10p3_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 3 5 := by
  apply PartitionTest.one
  have h := row0a10p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p4 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,290,330,
    153004099114092641,94393463632097061,81345435664204773,124435483337654061,50000000000000000,
    20000000000000000,20886157276791946,60459278387412827,28376195881896974,88357079493821258⟩

theorem row0a10p4_valid : row0a10p4.Valid := by decide +kernel

theorem row0a10p4_flux : row0a10p4.Flux := by decide +kernel

theorem row0a10p4_verified : row0a10p4.claim :=
  BW.Trial.claim_of row0a10p4_valid row0a10p4_flux (by decide +kernel)

theorem row0a10p4_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 5 7 := by
  apply PartitionTest.one
  have h := row0a10p4_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p4,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p5 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,330,370,
    179490011810575201,81367579353184504,79857551425086673,125478299550158815,90000000000000000,
    50000000000000000,19554726962465413,60302824462621260,29367802704182565,87686104121972781⟩

theorem row0a10p5_valid : row0a10p5.Valid := by decide +kernel

theorem row0a10p5_flux : row0a10p5.Flux := by decide +kernel

theorem row0a10p5_verified : row0a10p5.claim :=
  BW.Trial.claim_of row0a10p5_valid row0a10p5_flux (by decide +kernel)

theorem row0a10p5_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 7 9 := by
  apply PartitionTest.one
  have h := row0a10p5_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p5,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p6 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,370,410,
    206483551394311191,70532743264569049,78724640916785628,127046880202514606,120000000000000000,
    90000000000000000,20429502953015965,58295137963769663,27662522996006164,90464873938152988⟩

theorem row0a10p6_valid : row0a10p6.Valid := by decide +kernel

theorem row0a10p6_flux : row0a10p6.Flux := by decide +kernel

theorem row0a10p6_verified : row0a10p6.claim :=
  BW.Trial.claim_of row0a10p6_valid row0a10p6_flux (by decide +kernel)

theorem row0a10p6_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 9 11 := by
  apply PartitionTest.one
  have h := row0a10p6_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p6,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p7 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,410,430,
    220123952641875362,61477948912173556,74394736849372828,121528517029121554,150000000000000000,
    120000000000000000,17721478618707094,56673258230665734,24345518455023999,88875895955719661⟩

theorem row0a10p7_valid : row0a10p7.Valid := by decide +kernel

theorem row0a10p7_flux : row0a10p7.Flux := by decide +kernel

theorem row0a10p7_verified : row0a10p7.claim :=
  BW.Trial.claim_of row0a10p7_valid row0a10p7_flux (by decide +kernel)

theorem row0a10p7_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 11 12 := by
  apply PartitionTest.one
  have h := row0a10p7_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p7,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p8 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,430,450,
    233838671357107301,57513220389501075,74148728830680557,122788296235207389,160000000000000000,
    130000000000000000,19160481874533611,54988246956146946,26055788443941805,87745415785371150⟩

theorem row0a10p8_valid : row0a10p8.Valid := by decide +kernel

theorem row0a10p8_flux : row0a10p8.Flux := by decide +kernel

theorem row0a10p8_verified : row0a10p8.claim :=
  BW.Trial.claim_of row0a10p8_valid row0a10p8_flux (by decide +kernel)

theorem row0a10p8_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 12 13 := by
  apply PartitionTest.one
  have h := row0a10p8_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p8,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p9 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,450,470,
    247613402574313911,53876483475625449,73973307436160376,124209056340424900,180000000000000000,
    150000000000000000,18553158929642308,55420148506518068,25284951952989096,89646340369112151⟩

theorem row0a10p9_valid : row0a10p9.Valid := by decide +kernel

theorem row0a10p9_flux : row0a10p9.Flux := by decide +kernel

theorem row0a10p9_verified : row0a10p9.claim :=
  BW.Trial.claim_of row0a10p9_valid row0a10p9_flux (by decide +kernel)

theorem row0a10p9_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 13 14 := by
  apply PartitionTest.one
  have h := row0a10p9_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p9,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p10 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,470,490,
    261435039173773036,50537013441540176,73908498515716828,125830631835939305,200000000000000000,
    170000000000000000,17962481372047280,55946017143669548,24533919470199180,91716501866648957⟩

theorem row0a10p10_valid : row0a10p10.Valid := by decide +kernel

theorem row0a10p10_flux : row0a10p10.Flux := by decide +kernel

theorem row0a10p10_verified : row0a10p10.claim :=
  BW.Trial.claim_of row0a10p10_valid row0a10p10_flux (by decide +kernel)

theorem row0a10p10_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 14 15 := by
  apply PartitionTest.one
  have h := row0a10p10_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p10,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p11 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,190,250,
    109864387735462396,126271923373570515,83994726094011316,125647623131878885,0,
    0,18556194784661232,65438531309350084,18556194784661232,100497996529252567⟩

theorem row0a10p11_valid : row0a10p11.Valid := by decide +kernel

theorem row0a10p11_flux : row0a10p11.Flux := by decide +kernel

theorem row0a10p11_verified : row0a10p11.claim :=
  BW.Trial.claim_of row0a10p11_valid row0a10p11_flux (by decide +kernel)

theorem row0a10p11_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 0 3 := by
  apply PartitionTest.one
  have h := row0a10p11_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p11,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p12 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,250,310,
    150204847213521923,97137053695805854,79829493387829929,121156369834804691,50000000000000000,
    10000000000000000,18929297335416752,60900196052413177,28967259455967339,84715583389002970⟩

theorem row0a10p12_valid : row0a10p12.Valid := by decide +kernel

theorem row0a10p12_flux : row0a10p12.Flux := by decide +kernel

theorem row0a10p12_verified : row0a10p12.claim :=
  BW.Trial.claim_of row0a10p12_valid row0a10p12_flux (by decide +kernel)

theorem row0a10p12_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 3 6 := by
  apply PartitionTest.one
  have h := row0a10p12_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p12,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p13 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,310,370,
    192443609465531033,75716189832403712,76639700167300354,121263963891622816,100000000000000000,
    70000000000000000,19348293374553141,57291406792747213,26619902850397293,86581922672329381⟩

theorem row0a10p13_valid : row0a10p13.Valid := by decide +kernel

theorem row0a10p13_flux : row0a10p13.Flux := by decide +kernel

theorem row0a10p13_verified : row0a10p13.claim :=
  BW.Trial.claim_of row0a10p13_valid row0a10p13_flux (by decide +kernel)

theorem row0a10p13_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 6 9 := by
  apply PartitionTest.one
  have h := row0a10p13_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p13,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p14 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,370,430,
    235901960602812768,59782344867612223,74400767904180484,122810510860009780,160000000000000000,
    130000000000000000,17665574014338865,56735193889841619,24476750858121554,89550201260298752⟩

theorem row0a10p14_valid : row0a10p14.Valid := by decide +kernel

theorem row0a10p14_flux : row0a10p14.Flux := by decide +kernel

theorem row0a10p14_verified : row0a10p14.claim :=
  BW.Trial.claim_of row0a10p14_valid row0a10p14_flux (by decide +kernel)

theorem row0a10p14_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 9 12 := by
  apply PartitionTest.one
  have h := row0a10p14_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p14,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p15 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,430,490,
    280100421839364542,47798518604337001,73032755661240751,125917849108133464,210000000000000000,
    180000000000000000,18097279447255591,54935476213985160,24914430831244248,90834880379105163⟩

theorem row0a10p15_valid : row0a10p15.Valid := by decide +kernel

theorem row0a10p15_flux : row0a10p15.Flux := by decide +kernel

theorem row0a10p15_verified : row0a10p15.claim :=
  BW.Trial.claim_of row0a10p15_valid row0a10p15_flux (by decide +kernel)

theorem row0a10p15_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 12 15 := by
  apply PartitionTest.one
  have h := row0a10p15_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p15,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block0a10_source : WideSource .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) :=
  PartitionTest.sound (PartitionTest.vertical (y:=1) (by decide) (PartitionTest.horizontal (y:=1) (by decide) row0a10p0_promoted (PartitionTest.horizontal (y:=2) (by decide) row0a10p1_promoted (PartitionTest.horizontal (y:=3) (by decide) row0a10p2_promoted (PartitionTest.horizontal (y:=5) (by decide) row0a10p3_promoted (PartitionTest.horizontal (y:=7) (by decide) row0a10p4_promoted (PartitionTest.horizontal (y:=9) (by decide) row0a10p5_promoted (PartitionTest.horizontal (y:=11) (by decide) row0a10p6_promoted (PartitionTest.horizontal (y:=12) (by decide) row0a10p7_promoted (PartitionTest.horizontal (y:=13) (by decide) row0a10p8_promoted (PartitionTest.horizontal (y:=14) (by decide) row0a10p9_promoted row0a10p10_promoted)))))))))) (PartitionTest.horizontal (y:=3) (by decide) row0a10p11_promoted (PartitionTest.horizontal (y:=6) (by decide) row0a10p12_promoted (PartitionTest.horizontal (y:=9) (by decide) row0a10p13_promoted (PartitionTest.horizontal (y:=12) (by decide) row0a10p14_promoted row0a10p15_promoted)))))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/- Source module: CP62BandJoint -/
@[expose] public section

-- V14StableSlab0At20.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def offer0a20p0 : Offer := ⟨.late,460000000000000000,900000000000000000,0,450000000000000000,406491646295721796,47741459996269543,38393622023152004,55525187980701355,4200000000000000000⟩
def offer0a20p0_knots : List ℕ := (((([62,125,156,187,218,250,281,304,319,335,351,367,382,398,413,421] ++ [429,437,444,452,460,468,476,484,492,500,508,517,526,535,543,552]) ++ ([561,570,578,582,587,591,596,600,605,613,617,622,626,631,635,640] ++ [644,648,652,657,661,666,670,675,679,683,687,692,696,699,703,705])) ++ (([708,712,716,720,722,725,729,733,736,745,763,781,807,824,842,859] ++ [877,894,912,929,938,947,956,964,973,982,991,999,1008,1017,1026,1035]) ++ ([1044,1048,1053,1057,1062,1070,1074,1079,1083,1088,1092,1097,1105,1109,1114,1118] ++ [1123,1127,1132,1136,1140,1144,1149,1153,1158,1162,1167,1171,1175,1179,1184,1188,1193]))) ++ ((([1197,1202,1206,1210,1214,1219,1223,1228,1232,1237,1241,1245,1249,1254,1258,1263] ++ [1267,1272,1276,1280,1284,1289,1293,1298,1302,1307,1311,1316,1320,1325,1329,1334]) ++ ([1338,1343,1347,1355,1360,1364,1369,1373,1378,1382,1390,1395,1399,1408,1417,1425] ++ [1434,1443,1452,1461,1470,1479,1488,1496,1505,1514,1523,1531,1540,1549,1558,1566,1575])) ++ (([1584,1593,1602,1611,1620,1629,1637,1646,1655,1664,1672,1681,1690,1699,1707,1716] ++ [1725,1734,1742,1751,1760,1769,1777,1786,1795,1804,1812,1821,1830,1839,1847,1852]) ++ ([1861,1870,1879,1888,1897,1906,1923,1941,1958,1976,1993,2011,2028,2046,2063,2081] ++ [2098,2116,2133,2151,2169,2187,2222,2257,2292,2327,2362,2397,2468,2609,2750,3875,5000]))))

theorem offer0a20p0_grid : offer0a20p0.grid 0 offer0a20p0_knots = true := by decide +kernel

theorem offer0a20p0_due : offer0a20p0.bill 0 offer0a20p0_knots ≤ 326599702812928183010128887375695369886000000000000000 := by decide +kernel

theorem offer0a20p0_verified :
    coeff 493631948579753110 ≤ debit offer0a20p0.k.start (coeff offer0a20p0.w) (coeff offer0a20p0.W)
      (coeff offer0a20p0.X) (coeff offer0a20p0.Y) (coeff offer0a20p0.m₁) (coeff offer0a20p0.m₂)
      (coeff offer0a20p0.V) (coeff offer0a20p0.F) (coeff offer0a20p0.D) :=
  Offer.by_slabs (p:=offer0a20p0) (by decide +kernel) (by decide +kernel)
    offer0a20p0_grid (by decide +kernel) offer0a20p0_due (by decide +kernel)

theorem offer0a20p0_leaf : AverageTree .late (coeff 406491646295721796) (coeff 47741459996269543) (coeff 38393622023152004) (coeff 55525187980701355) 0 0.45 ((coeff 493631948579753110)*(0.45-(0))) := by
  refine AverageTree.leaf (m:=(coeff 493631948579753110)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := offer0a20p0_verified
  norm_num [offer0a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block0a20_test :
    ∃ n₁ n₂ V F v, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
      WideSource .late 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
      AverageTree .late n₁ n₂ V F 0 0.45 v ∧ 0.4934*0.45 ≤ v := by
  refine ⟨_,_,_,_,((coeff 493631948579753110)*(0.45-(0))),?_,?_,?_,?_,block0a20_source,offer0a20p0_leaf,?_⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/- Source module: BWNineteen -/
@[expose] public section

-- V14StableCluster6At20.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def row6a20p0 : Trial :=
  ⟨265,250,43,43,265,
    250,4100,2000,190,310,
    107899323938076526,10316126033707195,6037123966565575,6554395181285541,70000000000000000,
    70000000000000000,1924937924154530,4112186042411045,1924937924154530,4458121670879978⟩

theorem row6a20p0_valid : row6a20p0.Valid := by decide +kernel

theorem row6a20p0_flux : row6a20p0.Flux := by decide +kernel

theorem row6a20p0_verified : row6a20p0.claim :=
  BW.Trial.claim_of row6a20p0_valid row6a20p0_flux (by decide +kernel)

theorem row6a20p0_promoted : PartitionTest .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) 0 21 0 6 := by
  apply PartitionTest.one
  have h := row6a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 236204605279946449)) (m₂:=(coeff 10316126033707195)) (R:=(coeff 6679583992139678)) (G:=(coeff 7524667787543458)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a20p1 : Trial :=
  ⟨265,250,43,43,265,
    250,4100,2000,310,430,
    159212277721862003,4189619702168470,6550165129975672,7133359682105770,120000000000000000,
    120000000000000000,2015057946937527,4535107183038145,2015057946937527,4943539796005322⟩

theorem row6a20p1_valid : row6a20p1.Valid := by decide +kernel

theorem row6a20p1_flux : row6a20p1.Flux := by decide +kernel

theorem row6a20p1_verified : row6a20p1.claim :=
  BW.Trial.claim_of row6a20p1_valid row6a20p1_flux (by decide +kernel)

theorem row6a20p1_promoted : PartitionTest .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) 0 21 6 12 := by
  apply PartitionTest.one
  have h := row6a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 236204605279946449)) (m₂:=(coeff 10316126033707195)) (R:=(coeff 6679583992139678)) (G:=(coeff 7524667787543458)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a20p2 : Trial :=
  ⟨265,250,43,43,265,
    250,4100,2000,430,530,
    202006328442784560,1796753323439318,6386622264220339,7078616015079184,160000000000000000,
    160000000000000000,2228720999392750,4157901264827589,2228720999392750,4614246512132733⟩

theorem row6a20p2_valid : row6a20p2.Valid := by decide +kernel

theorem row6a20p2_flux : row6a20p2.Flux := by decide +kernel

theorem row6a20p2_verified : row6a20p2.claim :=
  BW.Trial.claim_of row6a20p2_valid row6a20p2_flux (by decide +kernel)

theorem row6a20p2_promoted : PartitionTest .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) 0 21 12 17 := by
  apply PartitionTest.one
  have h := row6a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 236204605279946449)) (m₂:=(coeff 10316126033707195)) (R:=(coeff 6679583992139678)) (G:=(coeff 7524667787543458)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a20p3 : Trial :=
  ⟨265,250,43,43,265,
    250,4100,2000,530,610,
    236204605279946449,924640887427677,6188411039761607,7007662139382379,200000000000000000,
    200000000000000000,1759119123768072,4429291915993535,1759119123768072,5012811785756716⟩

theorem row6a20p3_valid : row6a20p3.Valid := by decide +kernel

theorem row6a20p3_flux : row6a20p3.Flux := by decide +kernel

theorem row6a20p3_verified : row6a20p3.claim :=
  BW.Trial.claim_of row6a20p3_valid row6a20p3_flux (by decide +kernel)

theorem row6a20p3_promoted : PartitionTest .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) 0 21 17 21 := by
  apply PartitionTest.one
  have h := row6a20p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 236204605279946449)) (m₂:=(coeff 10316126033707195)) (R:=(coeff 6679583992139678)) (G:=(coeff 7524667787543458)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a20p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block6a20_source : WideSource .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=6) (by decide) row6a20p0_promoted (PartitionTest.horizontal (y:=12) (by decide) row6a20p1_promoted (PartitionTest.horizontal (y:=17) (by decide) row6a20p2_promoted row6a20p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab6At20.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def offer6a20p0 : Offer := ⟨.late,265000000000000000,250000000000000000,-265000000000000000,-10000000000000000,236204605279946449,10316126033707195,6679583992139678,7524667787543458,4200000000000000000⟩
def offer6a20p0_knots : List ℕ := ((([62,125,156,187,218,250,273,288,304,319,335,351,367,382,398,413,421,429,437,444] ++ [452,460,468,476,484,492,500,508,517,526,535,543,552,561,570,578,587,596,605,613,622]) ++ ([631,640,648,657,661,666,670,675,683,687,692,699,703,708,716,720,725,729,734,738,742] ++ [747,751,754,763,781,816,851,921,1062,1202,1343,1413,1484,1554,1589,1602,1607,1613,1618,1624,1627])) ++ (([1631,1635,1639,1644,1648,1653,1657,1662,1666,1670,1674,1679,1683,1688,1692,1697,1701,1709,1716,1721,1725] ++ [1730,1734,1742,1747,1751,1756,1760,1769,1777,1786,1795,1804,1812,1821,1830,1839,1847,1856,1865,1874,1883]) ++ ([1892,1901,1910,1918,1927,1936,1945,1958,1967,1976,1984,1993,2002,2011,2019,2028,2037,2046,2063,2081,2098] ++ [2116,2133,2151,2169,2187,2204,2222,2239,2257,2274,2292,2327,2362,2397,2432,2468,2538,2609,2750,3312,5000])))

theorem offer6a20p0_grid : offer6a20p0.grid 0 offer6a20p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a20p0_due : offer6a20p0.bill 0 offer6a20p0_knots ≤ 62211142122670160681658679785403912390000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a20p0_verified :
    coeff 920743792287291709 ≤ debit offer6a20p0.k.start (coeff offer6a20p0.w) (coeff offer6a20p0.W)
      (coeff offer6a20p0.X) (coeff offer6a20p0.Y) (coeff offer6a20p0.m₁) (coeff offer6a20p0.m₂)
      (coeff offer6a20p0.V) (coeff offer6a20p0.F) (coeff offer6a20p0.D) :=
  Offer.by_slabs (p:=offer6a20p0) (by decide +kernel) (by decide +kernel)
    offer6a20p0_grid (by decide +kernel) offer6a20p0_due (by decide +kernel)

theorem offer6a20p0_leaf : PriceTree .late 0.265 0.25 0.92068 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) (-0.265) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920743792287291709)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a20p0_verified
  norm_num [offer6a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a20p1 : Offer := ⟨.late,265000000000000000,250000000000000000,-10000000000000000,120000000000000000,236204605279946449,10316126033707195,6679583992139678,7524667787543458,4200000000000000000⟩
def offer6a20p1_knots : List ℕ := ((([125,187,218,250,281,312,327,343,359,367,382,398,413,429,444,460,476] ++ [492,500,508,517,526,535,543,552,561,570,578,587,596,605,613,622,631]) ++ ([640,648,652,657,661,666,670,675,683,687,692,699,703,708,712,716,722] ++ [745,781,851,921,991,1062,1202,1272,1343,1413,1448,1484,1519,1531,1538,1542,1547])) ++ (([1551,1556,1560,1564,1568,1573,1577,1584,1589,1593,1598,1602,1607,1611,1620,1629,1637] ++ [1646,1655,1664,1672,1677,1686,1695,1703,1712,1721,1730,1747,1765,1777,1786,1795,1804]) ++ ([1812,1817,1826,1835,1852,1870,1888,1906,1923,1941,1958,1976,1993,2011,2028,2046,2063] ++ [2081,2098,2116,2133,2151,2169,2187,2222,2257,2292,2327,2362,2397,2468,2609,2750,3312,5000])))

theorem offer6a20p1_grid : offer6a20p1.grid 0 offer6a20p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a20p1_due : offer6a20p1.bill 0 offer6a20p1_knots ≤ 62662499930024512700307838738228284912000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a20p1_verified :
    coeff 920796210988313392 ≤ debit offer6a20p1.k.start (coeff offer6a20p1.w) (coeff offer6a20p1.W)
      (coeff offer6a20p1.X) (coeff offer6a20p1.Y) (coeff offer6a20p1.m₁) (coeff offer6a20p1.m₂)
      (coeff offer6a20p1.V) (coeff offer6a20p1.F) (coeff offer6a20p1.D) :=
  Offer.by_slabs (p:=offer6a20p1) (by decide +kernel) (by decide +kernel)
    offer6a20p1_grid (by decide +kernel) offer6a20p1_due (by decide +kernel)

theorem offer6a20p1_leaf : PriceTree .late 0.265 0.25 0.92068 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) (((-10:ℝ)/1000)) ((120:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920796210988313392)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a20p1_verified
  norm_num [offer6a20p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a20p2 : Offer := ⟨.late,265000000000000000,250000000000000000,120000000000000000,250000000000000000,236204605279946449,10316126033707195,6679583992139678,7524667787543458,4200000000000000000⟩
def offer6a20p2_knots : List ℕ := ((((([31,62,77,93,117,132,148,163,179,194,202,210,218,226,234,242,246,253] ++ [261,269,277,284,292,300,304,308,312,315,319,323,327,331,335,339,343,347]) ++ ([351,355,359,363,367,371,373,376,380,384,388,392,396,400,404,407,411,415] ++ [419,423,427,431,435,438,442,446,450,454,458,462,466,470,474,478,482,486])) ++ (([490,494,498,500,504,508,512,515,519,521,524,526,528,530,532,534,536,538] ++ [540,542,544,546,548,550,552,554,556,558,560,562,564,566,568,570,572,574]) ++ ([576,578,580,582,584,586,588,590,592,594,596,598,600,602,604,606,608,610] ++ [612,614,616,618,620,622,624,626,628,630,632,634,636,638,640,642,644,646,648]))) ++ ((([650,652,654,656,658,660,662,664,666,668,670,672,674,676,678,680,682,684] ++ [686,688,690,692,693,696,701,710,718,722,727,731,736,740,745,749,754,758]) ++ ([763,767,772,776,781,789,793,798,807,816,833,851,886,921,991,1062,1132,1202] ++ [1272,1343,1378,1395,1413,1421,1430,1434,1436,1438,1440,1442,1444,1446,1448,1450,1452,1453,1454])) ++ (([1455,1457,1459,1461,1463,1465,1467,1469,1471,1473,1475,1477,1479,1481,1483,1485,1487,1489] ++ [1491,1493,1495,1497,1499,1501,1503,1505,1507,1509,1511,1513,1515,1517,1519,1521,1523,1525]) ++ ([1527,1529,1531,1533,1535,1537,1539,1541,1543,1545,1547,1549,1551,1553,1555,1557,1559,1561] ++ [1563,1565,1567,1569,1571,1573,1575,1577,1579,1581,1583,1585,1587,1589,1591,1593,1595,1597,1599])))) ++ (((([1601,1603,1605,1607,1609,1611,1613,1615,1617,1619,1621,1623,1625,1627,1629,1631,1633,1635] ++ [1637,1639,1641,1643,1645,1647,1649,1651,1653,1655,1657,1659,1661,1663,1665,1667,1669,1671]) ++ ([1673,1675,1677,1679,1681,1683,1685,1687,1689,1691,1693,1695,1697,1699,1701,1703,1705,1707] ++ [1709,1712,1714,1716,1718,1721,1723,1725,1727,1730,1732,1734,1736,1738,1740,1742,1744,1747])) ++ (([1749,1751,1753,1756,1758,1760,1762,1765,1767,1769,1771,1773,1775,1777,1779,1782,1784,1786] ++ [1788,1791,1793,1795,1797,1800,1802,1804,1806,1808,1810,1812,1814,1817,1819,1821,1823,1826]) ++ ([1828,1830,1832,1835,1837,1839,1841,1843,1845,1849,1852,1854,1858,1861,1863,1867,1870,1872] ++ [1876,1879,1881,1885,1888,1890,1894,1897,1899,1903,1906,1908,1912,1916,1920,1923,1927,1929,1932]))) ++ ((([1934,1938,1941,1943,1947,1951,1955,1958,1960,1964,1967,1969,1973,1976,1978,1982,1986,1990] ++ [1993,1995,1999,2002,2004,2008,2011,2013,2017,2021,2025,2028,2030,2034,2037,2039,2043,2046]) ++ ([2048,2052,2056,2060,2063,2065,2069,2072,2074,2078,2081,2083,2087,2091,2095,2098,2100,2104] ++ [2107,2109,2113,2116,2118,2122,2126,2130,2133,2135,2139,2142,2144,2148,2151,2153,2157,2160,2162])) ++ (([2166,2171,2175,2180,2184,2189,2193,2197,2201,2206,2210,2215,2219,2224,2228,2232,2236,2241] ++ [2245,2250,2254,2259,2263,2267,2271,2276,2280,2287,2292,2296,2304,2309,2313,2318,2322,2327]) ++ ([2331,2339,2344,2348,2357,2366,2374,2383,2392,2401,2409,2414,2423,2432,2441,2450,2459,2468] ++ [2485,2503,2520,2538,2555,2573,2591,2609,2626,2644,2679,2714,2750,2820,2890,3031,3312,3875,5000])))))

theorem offer6a20p2_grid : offer6a20p2.grid 0 offer6a20p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a20p2_due : offer6a20p2.bill 0 offer6a20p2_knots ≤ 62264378392309977679488849355025669274000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a20p2_verified :
    coeff 920690556017651892 ≤ debit offer6a20p2.k.start (coeff offer6a20p2.w) (coeff offer6a20p2.W)
      (coeff offer6a20p2.X) (coeff offer6a20p2.Y) (coeff offer6a20p2.m₁) (coeff offer6a20p2.m₂)
      (coeff offer6a20p2.V) (coeff offer6a20p2.F) (coeff offer6a20p2.D) :=
  Offer.by_slabs (p:=offer6a20p2) (by decide +kernel) (by decide +kernel)
    offer6a20p2_grid (by decide +kernel) offer6a20p2_due (by decide +kernel)

theorem offer6a20p2_leaf : PriceTree .late 0.265 0.25 0.92068 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) (((120:ℝ)/1000)) 0.25 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920690556017651892)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a20p2_verified
  norm_num [offer6a20p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block6a20_test : BranchTest .late 0.265 0.25 0.043 0.043 0.92068 := by
  refine ⟨_,_,_,_,?_,?_,?_,block6a20_source,(PriceTree.join offer6a20p0_leaf (PriceTree.join offer6a20p1_leaf offer6a20p2_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end


noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
structure LateFive : Prop where
  one : BranchTest .late 0.46 0.45 0.093 0.20 0.4830
  two : BranchTest .late 0.46 0.45 0.080 0.080 0.6157
  three : BranchTest .late 0.38 0.36 0.062 0.062 0.8090
  four : BranchTest .late 0.305 0.29 0.050 0.050 0.8916
  five : BranchTest .late 0.275 0.26 0.045 0.045 0.9139

theorem late_iff : Adaptive .late ↔ LateFive :=
  ⟨fun h => ⟨h.one,h.two,h.three,h.four,h.five⟩,
   fun h => ⟨block0a20_test,h.one,h.two,h.three,h.four,h.five,block6a20_test⟩⟩

theorem nineteen_iff : (∀ k : CenterRange, Adaptive k) ↔
    Adaptive .early ∧ Adaptive .middle ∧ LateFive := by
  refine ⟨fun h => ⟨h .early,h .middle,late_iff.mp (h .late)⟩,?_⟩
  rintro ⟨a,b,c⟩ k
  cases k
  · exact a
  · exact b
  · exact late_iff.mpr c
end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
end
end

/- Source module: BWJ0A10Left -/
@[expose] public section

-- V14StableCap225.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def half225p0 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,190,210,
    84502875475915432,140315564645073032,86544875355335581,111736378338472610,0,
    0,11868928960668658,74675946394666923,11868928960668658,94092387266626788⟩

theorem half225p0_valid : half225p0.Valid := by decide +kernel

theorem half225p0_flux : half225p0.Flux := by decide +kernel

theorem half225p0_verified : half225p0.claim :=
  BW.Trial.claim_of half225p0_valid half225p0_flux (by decide +kernel)

theorem half225p0_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 0 1 := by
  apply PartitionTest.one
  have h := half225p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p1 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,210,250,
    109864387735462396,129239911203134128,87337678189365197,113962813653443527,0,
    0,18556194784661232,68781483404703965,18556194784661232,89068777452047213⟩

theorem half225p1_valid : half225p1.Valid := by decide +kernel

theorem half225p1_flux : half225p1.Flux := by decide +kernel

theorem half225p1_verified : half225p1.claim :=
  BW.Trial.claim_of half225p1_valid half225p1_flux (by decide +kernel)

theorem half225p1_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 1 3 := by
  apply PartitionTest.one
  have h := half225p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p2 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,250,290,
    136505823382917902,110130339355189109,85016595538938746,111626457114169685,20000000000000000,
    0,21861339231968537,63155256306970209,26992760455523023,78238905420099444⟩

theorem half225p2_valid : half225p2.Valid := by decide +kernel

theorem half225p2_flux : half225p2.Flux := by decide +kernel

theorem half225p2_verified : half225p2.claim :=
  BW.Trial.claim_of half225p2_valid half225p2_flux (by decide +kernel)

theorem half225p2_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 3 5 := by
  apply PartitionTest.one
  have h := half225p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p3 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,290,330,
    164112207922477854,94393463632097061,83272784202122800,111673782217929001,60000000000000000,
    30000000000000000,20560326829644445,62712457372478355,28158383118469940,77104379796200927⟩

theorem half225p3_valid : half225p3.Valid := by decide +kernel

theorem half225p3_flux : half225p3.Flux := by decide +kernel

theorem half225p3_verified : half225p3.claim :=
  BW.Trial.claim_of half225p3_valid half225p3_flux (by decide +kernel)

theorem half225p3_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 5 7 := by
  apply PartitionTest.one
  have h := half225p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p4 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,330,370,
    192443609465531033,81367579353184504,81883691269973489,112760162152013735,100000000000000000,
    60000000000000000,19348293374553141,62535397895420348,29361745126015369,76418947090665547⟩

theorem half225p4_valid : half225p4.Valid := by decide +kernel

theorem half225p4_flux : half225p4.Flux := by decide +kernel

theorem half225p4_verified : half225p4.claim :=
  BW.Trial.claim_of half225p4_valid half225p4_flux (by decide +kernel)

theorem half225p4_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 7 9 := by
  apply PartitionTest.one
  have h := half225p4_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p4,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p5 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,370,410,
    221313077960491618,70532743264569049,80832463137863997,114041293465002946,130000000000000000,
    100000000000000000,20378636894757997,60453826243106000,27802355670910147,78835337687223896⟩

theorem half225p5_valid : half225p5.Valid := by decide +kernel

theorem half225p5_flux : half225p5.Flux := by decide +kernel

theorem half225p5_verified : half225p5.claim :=
  BW.Trial.claim_of half225p5_valid half225p5_flux (by decide +kernel)

theorem half225p5_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 9 11 := by
  apply PartitionTest.one
  have h := half225p5_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p5,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p6 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,410,430,
    235901960602812768,61477948912173556,76444488049156161,109216733469714761,160000000000000000,
    120000000000000000,17665574014338865,58778914034817296,27053683567697150,74959962836667561⟩

theorem half225p6_valid : half225p6.Valid := by decide +kernel

theorem half225p6_flux : half225p6.Flux := by decide +kernel

theorem half225p6_verified : half225p6.claim :=
  BW.Trial.claim_of half225p6_valid half225p6_flux (by decide +kernel)

theorem half225p6_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 11 12 := by
  apply PartitionTest.one
  have h := half225p6_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p6,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p7 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,430,450,
    250572060514544406,57513220389501075,76243198389507508,110286738338903010,170000000000000000,
    140000000000000000,19208560689244776,57034637700262732,26323624335972734,76506526814906115⟩

theorem half225p7_valid : half225p7.Valid := by decide +kernel

theorem half225p7_flux : half225p7.Flux := by decide +kernel

theorem half225p7_verified : half225p7.claim :=
  BW.Trial.claim_of half225p7_valid half225p7_flux (by decide +kernel)

theorem half225p7_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 12 13 := by
  apply PartitionTest.one
  have h := half225p7_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p7,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p8 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,450,470,
    265309174711261202,53876483475625449,76136564927932184,111537277714067205,190000000000000000,
    160000000000000000,18646014288387844,57490550639544340,25610904245574591,78202187927425161⟩

theorem half225p8_valid : half225p8.Valid := by decide +kernel

theorem half225p8_flux : half225p8.Flux := by decide +kernel

theorem half225p8_verified : half225p8.claim :=
  BW.Trial.claim_of half225p8_valid half225p8_flux (by decide +kernel)

theorem half225p8_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 13 14 := by
  apply PartitionTest.one
  have h := half225p8_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p8,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p9 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,470,490,
    280100421839364542,50537013441540176,76142565209448291,112979721416582289,210000000000000000,
    180000000000000000,18097279447255591,58045285762192700,24914430831244248,80058457256224044⟩

theorem half225p9_valid : half225p9.Valid := by decide +kernel

theorem half225p9_flux : half225p9.Flux := by decide +kernel

theorem half225p9_verified : half225p9.claim :=
  BW.Trial.claim_of half225p9_valid half225p9_flux (by decide +kernel)

theorem half225p9_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 14 15 := by
  apply PartitionTest.one
  have h := half225p9_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p9,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem half225_source : WideSource .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=9) (by decide) (PartitionTest.horizontal (y:=3) (by decide) (PartitionTest.horizontal (y:=1) (by decide) half225p0_promoted half225p1_promoted) (PartitionTest.horizontal (y:=5) (by decide) half225p2_promoted (PartitionTest.horizontal (y:=7) (by decide) half225p3_promoted half225p4_promoted))) (PartitionTest.horizontal (y:=12) (by decide) (PartitionTest.horizontal (y:=11) (by decide) half225p5_promoted half225p6_promoted) (PartitionTest.horizontal (y:=13) (by decide) half225p7_promoted (PartitionTest.horizontal (y:=14) (by decide) half225p8_promoted half225p9_promoted))))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/- Source module: BWJ1A20 -/
@[expose] public section

-- V14StableCluster1At20.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def row1a20p0 : Trial :=
  ⟨460,450,74,200,460,
    450,4100,2000,190,290,
    171024981453648941,42670421918844580,31465228512015636,43503759521618130,90000000000000000,
    90000000000000000,8068719587568976,23396508924446660,8068719587568976,32436468537058030⟩

theorem row1a20p0_valid : row1a20p0.Valid := by decide +kernel

theorem row1a20p0_flux : row1a20p0.Flux := by decide +kernel

theorem row1a20p0_verified : row1a20p0.claim :=
  BW.Trial.claim_of row1a20p0_valid row1a20p0_flux (by decide +kernel)

theorem row1a20p0_promoted : PartitionTest .late 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) 0 21 0 5 := by
  apply PartitionTest.one
  have h := row1a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 42670421918844580)) (R:=(coeff 36391031131848037)) (G:=(coeff 51272243509349858)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a20p1 : Trial :=
  ⟨460,450,74,200,460,
    450,4100,2000,290,450,
    288726409498649339,20061249484480331,33365301146640411,48174165073752707,200000000000000000,
    190000000000000000,9305282227642982,24060018918997429,11175633175468444,33305051919451846⟩

theorem row1a20p1_valid : row1a20p1.Valid := by decide +kernel

theorem row1a20p1_flux : row1a20p1.Flux := by decide +kernel

theorem row1a20p1_verified : row1a20p1.claim :=
  BW.Trial.claim_of row1a20p1_valid row1a20p1_flux (by decide +kernel)

theorem row1a20p1_promoted : PartitionTest .late 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) 0 21 5 13 := by
  apply PartitionTest.one
  have h := row1a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 42670421918844580)) (R:=(coeff 36391031131848037)) (G:=(coeff 51272243509349858)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a20p2 : Trial :=
  ⟨460,450,74,200,460,
    450,4100,2000,450,610,
    406491646295721796,6487829056256618,30121527252473339,47071228563444995,320000000000000000,
    310000000000000000,8808299557493922,21313227694979417,10614186370018696,31333102746105078⟩

theorem row1a20p2_valid : row1a20p2.Valid := by decide +kernel

theorem row1a20p2_flux : row1a20p2.Flux := by decide +kernel

theorem row1a20p2_verified : row1a20p2.claim :=
  BW.Trial.claim_of row1a20p2_valid row1a20p2_flux (by decide +kernel)

theorem row1a20p2_promoted : PartitionTest .late 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) 0 21 13 21 := by
  apply PartitionTest.one
  have h := row1a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 42670421918844580)) (R:=(coeff 36391031131848037)) (G:=(coeff 51272243509349858)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block1a20_source : WideSource .late 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=5) (by decide) row1a20p0_promoted (PartitionTest.horizontal (y:=13) (by decide) row1a20p1_promoted row1a20p2_promoted))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab1At20.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def offer1a20p0 : Offer := ⟨.late,460000000000000000,450000000000000000,-460000000000000000,450000000000000000,406491646295721796,42670421918844580,36391031131848037,51272243509349858,4200000000000000000⟩
def offer1a20p0_knots : List ℕ := ((([128,192,256,320,352,384,416,448,480,500,532,564] ++ [596,612,628,644,660,676,692,708,724,740,756,772,788]) ++ ([806,822,838,854,886,918,950,982,1014,1046,1078,1110] ++ [1126,1142,1158,1174,1190,1206,1222,1238,1254,1270,1286,1294,1302])) ++ (([1319,1335,1351,1367,1383,1399,1415,1423,1438,1446,1462,1478] ++ [1494,1510,1526,1542,1558,1574,1590,1606,1622,1638,1654,1670,1686]) ++ ([1702,1718,1734,1750,1766,1782,1798,1814,1846,1878,1910,1942,1974] ++ [2006,2038,2070,2102,2134,2198,2262,2326,2454,2582,2710,3350,5000])))

theorem offer1a20p0_grid : offer1a20p0.grid 0 offer1a20p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer1a20p0_due : offer1a20p0.bill 0 offer1a20p0_knots ≤ 371493243275841243038250710993765307980000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer1a20p0_verified :
    coeff 483503724854366423 ≤ debit offer1a20p0.k.start (coeff offer1a20p0.w) (coeff offer1a20p0.W)
      (coeff offer1a20p0.X) (coeff offer1a20p0.Y) (coeff offer1a20p0.m₁) (coeff offer1a20p0.m₂)
      (coeff offer1a20p0.V) (coeff offer1a20p0.F) (coeff offer1a20p0.D) :=
  Offer.by_slabs (p:=offer1a20p0) (by decide +kernel) (by decide +kernel)
    offer1a20p0_grid (by decide +kernel) offer1a20p0_due (by decide +kernel)

theorem offer1a20p0_leaf : PriceTree .late 0.46 0.45 0.4830 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) (-0.46) 0.45 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 483503724854366423)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer1a20p0_verified
  norm_num [offer1a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block1a20_test : BranchTest .late 0.46 0.45 0.093 0.20 0.4830 := by
  refine ⟨_,_,_,_,?_,?_,?_,block1a20_source,offer1a20p0_leaf⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
theorem late_checked : Adaptive .late :=
  ⟨block0a20_test,block1a20_test,block2a20_test,block3a20_test,block4a20_test,block5a20_test,block6a20_test⟩
end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
end

/- Source module: BWJ0A13 -/
@[expose] public section

-- V14StableCluster3At13.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def row3a13p0 : Trial :=
  ⟨380,360,62,62,380,
    360,2000,1300,190,250,
    89068400097563763,31975699764357053,12923268503047170,15433089293370906,40000000000000000,
    40000000000000000,4693617794086744,8229650708960426,4693617794086744,9771855252556472⟩

theorem row3a13p0_valid : row3a13p0.Valid := by decide +kernel

theorem row3a13p0_flux : row3a13p0.Flux := by decide +kernel

theorem row3a13p0_verified : row3a13p0.claim :=
  BW.Trial.claim_of row3a13p0_valid row3a13p0_flux (by decide +kernel)

theorem row3a13p0_promoted : PartitionTest .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) 0 7 0 3 := by
  apply PartitionTest.one
  have h := row3a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 220672346409052994)) (m₂:=(coeff 31975699764357053)) (R:=(coeff 17267160460313408)) (G:=(coeff 20930488533086806)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a13p1 : Trial :=
  ⟨380,360,62,62,380,
    360,2000,1300,250,350,
    142452952752727198,23599671429583483,16667257330109365,19963447289541262,90000000000000000,
    90000000000000000,5871780945378789,10795476384730576,5871780945378789,12887210585894988⟩

theorem row3a13p1_valid : row3a13p1.Valid := by decide +kernel

theorem row3a13p1_flux : row3a13p1.Flux := by decide +kernel

theorem row3a13p1_verified : row3a13p1.claim :=
  BW.Trial.claim_of row3a13p1_valid row3a13p1_flux (by decide +kernel)

theorem row3a13p1_promoted : PartitionTest .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) 0 7 3 8 := by
  apply PartitionTest.one
  have h := row3a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 220672346409052994)) (m₂:=(coeff 31975699764357053)) (R:=(coeff 17267160460313408)) (G:=(coeff 20930488533086806)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a13p2 : Trial :=
  ⟨380,360,62,62,380,
    360,2000,1300,350,430,
    186882071996643291,14651124295812193,17111769509198761,20590906300356270,140000000000000000,
    140000000000000000,5630060343128537,11481709166070224,5630060343128537,13836570479764798⟩

theorem row3a13p2_valid : row3a13p2.Valid := by decide +kernel

theorem row3a13p2_flux : row3a13p2.Flux := by decide +kernel

theorem row3a13p2_verified : row3a13p2.claim :=
  BW.Trial.claim_of row3a13p2_valid row3a13p2_flux (by decide +kernel)

theorem row3a13p2_promoted : PartitionTest .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) 0 7 8 12 := by
  apply PartitionTest.one
  have h := row3a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 220672346409052994)) (m₂:=(coeff 31975699764357053)) (R:=(coeff 17267160460313408)) (G:=(coeff 20930488533086806)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a13p3 : Trial :=
  ⟨380,360,62,62,380,
    360,2000,1300,430,490,
    220672346409052994,10268489416389792,17267160460313408,20930488533086806,180000000000000000,
    180000000000000000,5165895676239282,12101264784074126,5165895676239282,14734769395582217⟩

theorem row3a13p3_valid : row3a13p3.Valid := by decide +kernel

theorem row3a13p3_flux : row3a13p3.Flux := by decide +kernel

theorem row3a13p3_verified : row3a13p3.claim :=
  BW.Trial.claim_of row3a13p3_valid row3a13p3_flux (by decide +kernel)

theorem row3a13p3_promoted : PartitionTest .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) 0 7 12 15 := by
  apply PartitionTest.one
  have h := row3a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 220672346409052994)) (m₂:=(coeff 31975699764357053)) (R:=(coeff 17267160460313408)) (G:=(coeff 20930488533086806)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block3a13_source : WideSource .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=3) (by decide) row3a13p0_promoted (PartitionTest.horizontal (y:=8) (by decide) row3a13p1_promoted (PartitionTest.horizontal (y:=12) (by decide) row3a13p2_promoted row3a13p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab3At13.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def offer3a13p0 : Offer := ⟨.middle,380000000000000000,360000000000000000,-380000000000000000,-10000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p0_knots : List ℕ := (([128,256,320,384,416,448,480,500,532,564,596,628,660,692] ++ [724,740,756,772,789,801,824,867,940,1049,1182,1307,1398,1451]) ++ ([1479,1503,1518,1534,1558,1574,1590,1622,1654,1686,1718,1750,1782,1814] ++ [1846,1878,1910,1942,1974,2006,2070,2134,2198,2262,2326,2454,2710,3350,5000]))

theorem offer3a13p0_grid : offer3a13p0.grid 0 offer3a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p0_due : offer3a13p0.bill 0 offer3a13p0_knots ≤ 137278746487674054681801604159222174074000000000000000 := Offer.from_tally (p:=offer3a13p0) (a:=0) (xs:=offer3a13p0_knots) Tally.offer3a13p0_ready

theorem offer3a13p0_verified :
    coeff 809398740924433998 ≤ debit offer3a13p0.k.start (coeff offer3a13p0.w) (coeff offer3a13p0.W)
      (coeff offer3a13p0.X) (coeff offer3a13p0.Y) (coeff offer3a13p0.m₁) (coeff offer3a13p0.m₂)
      (coeff offer3a13p0.V) (coeff offer3a13p0.F) (coeff offer3a13p0.D) :=
  Offer.by_slabs (p:=offer3a13p0) (by decide +kernel) (by decide +kernel)
    offer3a13p0_grid (by decide +kernel) offer3a13p0_due (by decide +kernel)

theorem offer3a13p0_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (-0.38) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809398740924433998)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p0_verified
  norm_num [offer3a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a13p1 : Offer := ⟨.middle,380000000000000000,360000000000000000,-10000000000000000,175000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p1_knots : List ℕ := (([128,256,320,384,416,448,480,500,532,564,596,628,660,692] ++ [716,735,751,783,859,892,942,1012,1097,1184,1259,1314,1349,1369]) ++ ([1394,1417,1449,1481,1513,1545,1577,1609,1641,1673,1705,1737,1782,1814] ++ [1846,1878,1910,1942,2006,2070,2134,2198,2262,2326,2454,2710,3350,5000]))

theorem offer3a13p1_grid : offer3a13p1.grid 0 offer3a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p1_due : offer3a13p1.bill 0 offer3a13p1_knots ≤ 140449186340556323944945767236891893190000000000000000 := Offer.from_tally (p:=offer3a13p1) (a:=0) (xs:=offer3a13p1_knots) Tally.offer3a13p1_ready

theorem offer3a13p1_verified :
    coeff 809093684951731312 ≤ debit offer3a13p1.k.start (coeff offer3a13p1.w) (coeff offer3a13p1.W)
      (coeff offer3a13p1.X) (coeff offer3a13p1.Y) (coeff offer3a13p1.m₁) (coeff offer3a13p1.m₂)
      (coeff offer3a13p1.V) (coeff offer3a13p1.F) (coeff offer3a13p1.D) :=
  Offer.by_slabs (p:=offer3a13p1) (by decide +kernel) (by decide +kernel)
    offer3a13p1_grid (by decide +kernel) offer3a13p1_due (by decide +kernel)

theorem offer3a13p1_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (((-10:ℝ)/1000)) ((175:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809093684951731312)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p1_verified
  norm_num [offer3a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a13p2 : Offer := ⟨.middle,380000000000000000,360000000000000000,175000000000000000,265000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p2_knots : List ℕ := (([128,256,320,384,448,500,532,564,596,628,660,684,717,749,813] ++ [849,892,956,1004,1061,1121,1176,1221,1255,1278,1293,1308,1324,1337,1353,1369]) ++ ([1385,1401,1417,1433,1449,1465,1497,1529,1561,1593,1625,1657,1689,1721,1753] ++ [1785,1817,1849,1881,1913,1969,2006,2070,2134,2198,2262,2326,2454,2710,3350,5000]))

theorem offer3a13p2_grid : offer3a13p2.grid 0 offer3a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p2_due : offer3a13p2.bill 0 offer3a13p2_knots ≤ 138523424624421676252355450334869016460000000000000000 := Offer.from_tally (p:=offer3a13p2) (a:=0) (xs:=offer3a13p2_knots) Tally.offer3a13p2_ready

theorem offer3a13p2_verified :
    coeff 809625476131562379 ≤ debit offer3a13p2.k.start (coeff offer3a13p2.w) (coeff offer3a13p2.W)
      (coeff offer3a13p2.X) (coeff offer3a13p2.Y) (coeff offer3a13p2.m₁) (coeff offer3a13p2.m₂)
      (coeff offer3a13p2.V) (coeff offer3a13p2.F) (coeff offer3a13p2.D) :=
  Offer.by_slabs (p:=offer3a13p2) (by decide +kernel) (by decide +kernel)
    offer3a13p2_grid (by decide +kernel) offer3a13p2_due (by decide +kernel)

theorem offer3a13p2_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (((175:ℝ)/1000)) ((265:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809625476131562379)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p2_verified
  norm_num [offer3a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a13p3 : Offer := ⟨.middle,380000000000000000,360000000000000000,265000000000000000,313000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p3_knots : List ℕ := (([128,256,320,384,416,448,480,500,532,564,596,628,644,672,688,720,752,784,816,848,889,920] ++ [944,976,1014,1057,1101,1143,1179,1207,1228,1243,1253,1266,1282,1290,1298,1306,1320,1328,1336,1344,1360,1376,1392]) ++ ([1408,1424,1440,1456,1472,1488,1504,1520,1536,1552,1568,1584,1600,1616,1632,1648,1664,1680,1696,1712,1728,1744] ++ [1760,1776,1808,1840,1872,1904,1936,1968,2000,2032,2064,2102,2134,2198,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem offer3a13p3_grid : offer3a13p3.grid 0 offer3a13p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p3_due : offer3a13p3.bill 0 offer3a13p3_knots ≤ 138212907648894409178880867220591731678000000000000000 := Offer.from_tally (p:=offer3a13p3) (a:=0) (xs:=offer3a13p3_knots) Tally.offer3a13p3_ready

theorem offer3a13p3_verified :
    coeff 809192542154394402 ≤ debit offer3a13p3.k.start (coeff offer3a13p3.w) (coeff offer3a13p3.W)
      (coeff offer3a13p3.X) (coeff offer3a13p3.Y) (coeff offer3a13p3.m₁) (coeff offer3a13p3.m₂)
      (coeff offer3a13p3.V) (coeff offer3a13p3.F) (coeff offer3a13p3.D) :=
  Offer.by_slabs (p:=offer3a13p3) (by decide +kernel) (by decide +kernel)
    offer3a13p3_grid (by decide +kernel) offer3a13p3_due (by decide +kernel)

theorem offer3a13p3_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (((265:ℝ)/1000)) ((313:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809192542154394402)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p3_verified
  norm_num [offer3a13p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a13p4 : Offer := ⟨.middle,380000000000000000,360000000000000000,313000000000000000,360000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p4_knots : List ℕ := (((([61,125,157,189,221,253,285,301,317,333,349,365,381,397,413,429,445,453,461,469] ++ [477,485,493,500,508,516,524,532,540,548,556,564,572,580,588,596,604,612,620,628]) ++ ([636,644,652,660,666,674,690,706,722,738,746,754,762,770,778,786,794,802,810,818] ++ [826,834,842,850,858,866,874,882,890,901,906,913,922,934,950,970,994,1021,1050,1080,1108])) ++ (([1133,1155,1172,1185,1195,1203,1208,1212,1215,1219,1223,1227,1231,1235,1239,1243,1247,1249,1251,1253] ++ [1255,1257,1259,1261,1263,1265,1267,1269,1271,1273,1275,1277,1279,1281,1283,1285,1287,1289,1291,1294,1296]) ++ ([1298,1300,1302,1304,1306,1308,1310,1312,1314,1316,1318,1320,1322,1324,1326,1328,1330,1332,1334,1336] ++ [1338,1340,1342,1344,1346,1348,1350,1352,1354,1356,1358,1362,1366,1370,1374,1378,1382,1386,1390,1394,1398]))) ++ ((([1402,1406,1410,1414,1418,1422,1426,1430,1434,1438,1442,1446,1450,1454,1458,1462,1466,1470,1474,1478] ++ [1482,1486,1490,1494,1498,1502,1506,1510,1514,1518,1522,1526,1530,1534,1538,1542,1546,1550,1554,1558,1562]) ++ ([1566,1570,1574,1578,1582,1586,1590,1594,1598,1602,1606,1610,1614,1618,1622,1626,1630,1634,1638,1642] ++ [1646,1650,1654,1658,1662,1666,1670,1674,1678,1682,1686,1690,1694,1698,1702,1706,1710,1714,1718,1722,1726])) ++ (([1730,1734,1738,1742,1746,1750,1754,1758,1762,1766,1770,1774,1778,1786,1794,1802,1810,1818,1826,1834] ++ [1842,1850,1858,1866,1874,1882,1890,1898,1906,1914,1922,1930,1938,1946,1954,1962,1970,1978,1986,1994,2002]) ++ ([2010,2018,2026,2034,2042,2050,2058,2066,2074,2090,2106,2122,2130,2142,2150,2166,2182,2198,2214,2230] ++ [2246,2262,2278,2294,2310,2326,2342,2358,2390,2422,2454,2486,2518,2550,2582,2646,2710,2838,2966,3350,5000]))))

theorem offer3a13p4_grid : offer3a13p4.grid 0 offer3a13p4_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p4_due : offer3a13p4.bill 0 offer3a13p4_knots ≤ 137666210645576317884574022772771321762000000000000000 := Offer.from_tally (p:=offer3a13p4) (a:=0) (xs:=offer3a13p4_knots) Tally.offer3a13p4_ready

theorem offer3a13p4_verified :
    coeff 809011276766531735 ≤ debit offer3a13p4.k.start (coeff offer3a13p4.w) (coeff offer3a13p4.W)
      (coeff offer3a13p4.X) (coeff offer3a13p4.Y) (coeff offer3a13p4.m₁) (coeff offer3a13p4.m₂)
      (coeff offer3a13p4.V) (coeff offer3a13p4.F) (coeff offer3a13p4.D) :=
  Offer.by_slabs (p:=offer3a13p4) (by decide +kernel) (by decide +kernel)
    offer3a13p4_grid (by decide +kernel) offer3a13p4_due (by decide +kernel)

theorem offer3a13p4_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (((313:ℝ)/1000)) 0.36 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809011276766531735)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p4_verified
  norm_num [offer3a13p4,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block3a13_test : BranchTest .middle 0.38 0.36 0.062 0.062 0.8090 := by
  refine ⟨_,_,_,_,?_,?_,?_,block3a13_source,(PriceTree.join (PriceTree.join offer3a13p0_leaf offer3a13p1_leaf) (PriceTree.join offer3a13p2_leaf (PriceTree.join offer3a13p3_leaf offer3a13p4_leaf)))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster2At13.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def row2a13p0 : Trial :=
  ⟨460,450,80,80,460,
    450,2000,1300,190,270,
    128324677608831183,41255189355183760,23611575484337671,30945642611984932,70000000000000000,
    70000000000000000,7405843662219976,16205731822117695,7405843662219976,21061202988859888⟩

theorem row2a13p0_valid : row2a13p0.Valid := by decide +kernel

theorem row2a13p0_flux : row2a13p0.Flux := by decide +kernel

theorem row2a13p0_verified : row2a13p0.claim :=
  BW.Trial.claim_of row2a13p0_valid row2a13p0_flux (by decide +kernel)

theorem row2a13p0_promoted : PartitionTest .middle 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) 0 7 0 4 := by
  apply PartitionTest.one
  have h := row2a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 284738511495552250)) (m₂:=(coeff 41255189355183760)) (R:=(coeff 32335124470230371)) (G:=(coeff 43923355471236476)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row2a13p1 : Trial :=
  ⟨460,450,80,80,460,
    450,2000,1300,270,390,
    212318369383243443,27598589114818887,30916491218345331,41116819083201889,140000000000000000,
    140000000000000000,10958639121533146,19957852096812185,10958639121533146,26586228531571793⟩

theorem row2a13p1_valid : row2a13p1.Valid := by decide +kernel

theorem row2a13p1_flux : row2a13p1.Flux := by decide +kernel

theorem row2a13p1_verified : row2a13p1.claim :=
  BW.Trial.claim_of row2a13p1_valid row2a13p1_flux (by decide +kernel)

theorem row2a13p1_promoted : PartitionTest .middle 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) 0 7 4 10 := by
  apply PartitionTest.one
  have h := row2a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 284738511495552250)) (m₂:=(coeff 41255189355183760)) (R:=(coeff 32335124470230371)) (G:=(coeff 43923355471236476)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row2a13p2 : Trial :=
  ⟨460,450,80,80,460,
    450,2000,1300,390,490,
    284738511495552250,15780154100028732,32335124470230371,43923355471236476,220000000000000000,
    220000000000000000,10518535302165945,21816589168064426,10518535302165945,30028314830761208⟩

theorem row2a13p2_valid : row2a13p2.Valid := by decide +kernel

theorem row2a13p2_flux : row2a13p2.Flux := by decide +kernel

theorem row2a13p2_verified : row2a13p2.claim :=
  BW.Trial.claim_of row2a13p2_valid row2a13p2_flux (by decide +kernel)

theorem row2a13p2_promoted : PartitionTest .middle 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) 0 7 10 15 := by
  apply PartitionTest.one
  have h := row2a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 284738511495552250)) (m₂:=(coeff 41255189355183760)) (R:=(coeff 32335124470230371)) (G:=(coeff 43923355471236476)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block2a13_source : WideSource .middle 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=4) (by decide) row2a13p0_promoted (PartitionTest.horizontal (y:=10) (by decide) row2a13p1_promoted row2a13p2_promoted))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab2At13.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def offer2a13p0 : Offer := ⟨.middle,460000000000000000,450000000000000000,-460000000000000000,-5000000000000000,284738511495552250,41255189355183760,32335124470230371,43923355471236476,4200000000000000000⟩
def offer2a13p0_knots : List ℕ := ([256,384,448,500,564,628,692,724,756,801,842,873,923,996,1090,1190,1277,1339,1378] ++ [1428,1462,1494,1526,1558,1590,1622,1686,1750,1814,1878,1942,2006,2070,2198,2326,2454,2710,3350,5000])

theorem offer2a13p0_grid : offer2a13p0.grid 0 offer2a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a13p0_due : offer2a13p0.bill 0 offer2a13p0_knots ≤ 256738462867974092088533937011575941506000000000000000 := Offer.from_tally (p:=offer2a13p0) (a:=0) (xs:=offer2a13p0_knots) Tally.offer2a13p0_ready

theorem offer2a13p0_verified :
    coeff 619041895522822030 ≤ debit offer2a13p0.k.start (coeff offer2a13p0.w) (coeff offer2a13p0.W)
      (coeff offer2a13p0.X) (coeff offer2a13p0.Y) (coeff offer2a13p0.m₁) (coeff offer2a13p0.m₂)
      (coeff offer2a13p0.V) (coeff offer2a13p0.F) (coeff offer2a13p0.D) :=
  Offer.by_slabs (p:=offer2a13p0) (by decide +kernel) (by decide +kernel)
    offer2a13p0_grid (by decide +kernel) offer2a13p0_due (by decide +kernel)

theorem offer2a13p0_leaf : PriceTree .middle 0.46 0.45 0.6157 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) (-0.46) ((-5:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 619041895522822030)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a13p0_verified
  norm_num [offer2a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer2a13p1 : Offer := ⟨.middle,460000000000000000,450000000000000000,-5000000000000000,220000000000000000,284738511495552250,41255189355183760,32335124470230371,43923355471236476,4200000000000000000⟩
def offer2a13p1_knots : List ℕ := ([256,384,448,500,564,628,660,692,722,754,786,850,946,1015,1057,1100,1141,1204,1239,1262,1294] ++ [1331,1363,1395,1427,1459,1491,1555,1619,1683,1750,1814,1878,1942,2006,2070,2198,2326,2454,2710,3350,5000])

theorem offer2a13p1_grid : offer2a13p1.grid 0 offer2a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a13p1_due : offer2a13p1.bill 0 offer2a13p1_knots ≤ 265446931001936303644717563177402886324000000000000000 := Offer.from_tally (p:=offer2a13p1) (a:=0) (xs:=offer2a13p1_knots) Tally.offer2a13p1_ready

theorem offer2a13p1_verified :
    coeff 619526585688989613 ≤ debit offer2a13p1.k.start (coeff offer2a13p1.w) (coeff offer2a13p1.W)
      (coeff offer2a13p1.X) (coeff offer2a13p1.Y) (coeff offer2a13p1.m₁) (coeff offer2a13p1.m₂)
      (coeff offer2a13p1.V) (coeff offer2a13p1.F) (coeff offer2a13p1.D) :=
  Offer.by_slabs (p:=offer2a13p1) (by decide +kernel) (by decide +kernel)
    offer2a13p1_grid (by decide +kernel) offer2a13p1_due (by decide +kernel)

theorem offer2a13p1_leaf : PriceTree .middle 0.46 0.45 0.6157 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) (((-5:ℝ)/1000)) ((220:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 619526585688989613)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a13p1_verified
  norm_num [offer2a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer2a13p2 : Offer := ⟨.middle,460000000000000000,450000000000000000,220000000000000000,335000000000000000,284738511495552250,41255189355183760,32335124470230371,43923355471236476,4200000000000000000⟩
def offer2a13p2_knots : List ℕ := (([256,384,448,500,564,628,680,712,744,808,872,936] ++ [971,1014,1056,1104,1136,1168,1200,1216,1232,1248,1268,1284,1316]) ++ ([1348,1380,1412,1444,1476,1508,1540,1572,1604,1636,1668,1700,1732] ++ [1764,1828,1892,1956,2004,2070,2134,2198,2326,2454,2710,3350,5000]))

theorem offer2a13p2_grid : offer2a13p2.grid 0 offer2a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a13p2_due : offer2a13p2.bill 0 offer2a13p2_knots ≤ 263500197218241796719847478625471739660000000000000000 := Offer.from_tally (p:=offer2a13p2) (a:=0) (xs:=offer2a13p2_knots) Tally.offer2a13p2_ready

theorem offer2a13p2_verified :
    coeff 616876740322619222 ≤ debit offer2a13p2.k.start (coeff offer2a13p2.w) (coeff offer2a13p2.W)
      (coeff offer2a13p2.X) (coeff offer2a13p2.Y) (coeff offer2a13p2.m₁) (coeff offer2a13p2.m₂)
      (coeff offer2a13p2.V) (coeff offer2a13p2.F) (coeff offer2a13p2.D) :=
  Offer.by_slabs (p:=offer2a13p2) (by decide +kernel) (by decide +kernel)
    offer2a13p2_grid (by decide +kernel) offer2a13p2_due (by decide +kernel)

theorem offer2a13p2_leaf : PriceTree .middle 0.46 0.45 0.6157 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) (((220:ℝ)/1000)) ((335:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 616876740322619222)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a13p2_verified
  norm_num [offer2a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer2a13p3 : Offer := ⟨.middle,460000000000000000,450000000000000000,335000000000000000,450000000000000000,284738511495552250,41255189355183760,32335124470230371,43923355471236476,4200000000000000000⟩
def offer2a13p3_knots : List ℕ := ((((([64,96,128,160,192,224,240,256,272,288,304,320,336,352,368] ++ [384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,500]) ++ ([508,516,524,532,540,548,556,564,572,580,588,596,604,612,620,628] ++ [636,644,652,660,664,669,673,681,689,697,705,713,721,729,737,745])) ++ (([753,761,769,777,785,793,801,809,817,825,833,841,849,857,861] ++ [865,869,873,877,881,885,889,893,897,901,905,909,913,917,921,925]) ++ ([929,933,937,941,945,949,953,957,961,965,969,973,977,981,985,989] ++ [993,997,1001,1005,1009,1013,1017,1021,1025,1029,1033,1037,1041,1045,1049,1053]))) ++ ((([1057,1061,1065,1069,1073,1077,1081,1085,1087,1089,1091,1093,1095,1097,1099] ++ [1101,1103,1105,1107,1109,1111,1113,1115,1117,1119,1121,1123,1125,1127,1129,1131]) ++ ([1133,1135,1137,1139,1141,1143,1145,1147,1149,1151,1153,1155,1157,1159,1161,1163] ++ [1165,1167,1169,1171,1173,1175,1177,1179,1181,1183,1185,1187,1189,1191,1193,1195])) ++ (([1197,1199,1201,1203,1205,1207,1209,1211,1213,1215,1217,1219,1221,1223,1225] ++ [1227,1229,1231,1233,1235,1236,1238,1240,1242,1244,1246,1248,1250,1252,1254,1256]) ++ ([1258,1260,1262,1264,1266,1268,1270,1272,1274,1276,1278,1280,1282,1284,1286,1288] ++ [1290,1292,1294,1296,1298,1300,1302,1304,1306,1308,1310,1312,1314,1316,1318,1320])))) ++ (((([1322,1324,1326,1328,1330,1332,1334,1336,1338,1340,1342,1344,1346,1348,1350] ++ [1352,1354,1356,1358,1360,1362,1364,1366,1368,1370,1372,1374,1376,1378,1380,1382]) ++ ([1384,1386,1388,1390,1392,1394,1396,1398,1400,1402,1404,1406,1408,1410,1412,1414] ++ [1416,1418,1420,1422,1424,1426,1428,1430,1432,1434,1436,1438,1440,1442,1444,1446])) ++ (([1448,1450,1452,1454,1456,1458,1460,1462,1464,1466,1468,1470,1472,1474,1476] ++ [1478,1480,1482,1484,1486,1488,1490,1492,1494,1496,1498,1500,1502,1504,1508,1512]) ++ ([1516,1520,1524,1528,1532,1536,1540,1544,1548,1552,1556,1560,1564,1568,1572,1576] ++ [1580,1584,1588,1592,1596,1600,1604,1608,1612,1616,1620,1624,1628,1632,1636,1640]))) ++ ((([1644,1648,1652,1656,1660,1664,1668,1672,1676,1680,1684,1688,1692,1696,1700] ++ [1704,1708,1712,1716,1720,1724,1728,1732,1736,1740,1744,1748,1752,1756,1760,1764]) ++ ([1768,1772,1776,1780,1784,1788,1792,1796,1800,1804,1808,1812,1816,1820,1824,1828] ++ [1832,1836,1840,1844,1848,1852,1856,1860,1864,1868,1872,1876,1880,1884,1888,1892])) ++ (([1900,1908,1916,1924,1932,1940,1948,1956,1964,1972,1980,1988,1996,2004,2012] ++ [2020,2028,2036,2044,2052,2060,2068,2076,2084,2092,2100,2108,2116,2124,2132,2140]) ++ ([2150,2158,2166,2174,2182,2198,2214,2230,2246,2262,2278,2294,2310,2326,2342,2358] ++ [2374,2390,2406,2422,2454,2486,2518,2550,2582,2646,2710,2774,2838,2966,3350,5000])))))

theorem offer2a13p3_grid : offer2a13p3.grid 0 offer2a13p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a13p3_due : offer2a13p3.bill 0 offer2a13p3_knots ≤ 260071816059030107250496053951797535196000000000000000 := Offer.from_tally (p:=offer2a13p3) (a:=0) (xs:=offer2a13p3_knots) Tally.offer2a13p3_ready

theorem offer2a13p3_verified :
    coeff 615708542331766014 ≤ debit offer2a13p3.k.start (coeff offer2a13p3.w) (coeff offer2a13p3.W)
      (coeff offer2a13p3.X) (coeff offer2a13p3.Y) (coeff offer2a13p3.m₁) (coeff offer2a13p3.m₂)
      (coeff offer2a13p3.V) (coeff offer2a13p3.F) (coeff offer2a13p3.D) :=
  Offer.by_slabs (p:=offer2a13p3) (by decide +kernel) (by decide +kernel)
    offer2a13p3_grid (by decide +kernel) offer2a13p3_due (by decide +kernel)

theorem offer2a13p3_leaf : PriceTree .middle 0.46 0.45 0.6157 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) (((335:ℝ)/1000)) 0.45 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 615708542331766014)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a13p3_verified
  norm_num [offer2a13p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block2a13_test : BranchTest .middle 0.46 0.45 0.080 0.080 0.6157 := by
  refine ⟨_,_,_,_,?_,?_,?_,block2a13_source,(PriceTree.join (PriceTree.join offer2a13p0_leaf offer2a13p1_leaf) (PriceTree.join offer2a13p2_leaf offer2a13p3_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster1At13.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def row1a13p0 : Trial :=
  ⟨460,450,93,200,460,
    450,2000,1300,190,270,
    149177437720266251,84894849745955362,54584574452453012,77605353106031828,50000000000000000,
    50000000000000000,15828913090444170,38755661362008842,15828913090444170,54215082330802854⟩

theorem row1a13p0_valid : row1a13p0.Valid := by decide +kernel

theorem row1a13p0_flux : row1a13p0.Flux := by decide +kernel

theorem row1a13p0_verified : row1a13p0.claim :=
  BW.Trial.claim_of row1a13p0_valid row1a13p0_flux (by decide +kernel)

theorem row1a13p0_promoted : PartitionTest .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) 0 7 0 4 := by
  apply PartitionTest.one
  have h := row1a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 84894849745955362)) (R:=(coeff 54584574452453012)) (G:=(coeff 81413131137557322)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a13p1 : Trial :=
  ⟨460,450,93,200,460,
    450,2000,1300,270,350,
    213679429129090796,56792323892424718,53827160147484953,78617722116127815,130000000000000000,
    120000000000000000,14169904999830399,39657255147654554,16208263896944468,55359835622991378⟩

theorem row1a13p1_valid : row1a13p1.Valid := by decide +kernel

theorem row1a13p1_flux : row1a13p1.Flux := by decide +kernel

theorem row1a13p1_verified : row1a13p1.claim :=
  BW.Trial.claim_of row1a13p1_valid row1a13p1_flux (by decide +kernel)

theorem row1a13p1_promoted : PartitionTest .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) 0 7 4 8 := by
  apply PartitionTest.one
  have h := row1a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 84894849745955362)) (R:=(coeff 54584574452453012)) (G:=(coeff 81413131137557322)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a13p2 : Trial :=
  ⟨460,450,93,200,460,
    450,2000,1300,350,430,
    280323107994964936,38898444908741213,53650562916785997,81413131137557322,200000000000000000,
    190000000000000000,14559030745454511,39091532171331486,16610126132287431,57953863767669609⟩

theorem row1a13p2_valid : row1a13p2.Valid := by decide +kernel

theorem row1a13p2_flux : row1a13p2.Flux := by decide +kernel

theorem row1a13p2_verified : row1a13p2.claim :=
  BW.Trial.claim_of row1a13p2_valid row1a13p2_flux (by decide +kernel)

theorem row1a13p2_promoted : PartitionTest .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) 0 7 8 12 := by
  apply PartitionTest.one
  have h := row1a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 84894849745955362)) (R:=(coeff 54584574452453012)) (G:=(coeff 81413131137557322)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a13p3 : Trial :=
  ⟨460,450,93,200,460,
    450,2000,1300,430,490,
    331008519613579491,27262636081355284,50816853456068749,79799455953518286,260000000000000000,
    250000000000000000,13408942335281846,37407911120786903,15350394530087608,57918463859670049⟩

theorem row1a13p3_valid : row1a13p3.Valid := by decide +kernel

theorem row1a13p3_flux : row1a13p3.Flux := by decide +kernel

theorem row1a13p3_verified : row1a13p3.claim :=
  BW.Trial.claim_of row1a13p3_valid row1a13p3_flux (by decide +kernel)

theorem row1a13p3_promoted : PartitionTest .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) 0 7 12 15 := by
  apply PartitionTest.one
  have h := row1a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 84894849745955362)) (R:=(coeff 54584574452453012)) (G:=(coeff 81413131137557322)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block1a13_source : WideSource .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=4) (by decide) row1a13p0_promoted (PartitionTest.horizontal (y:=8) (by decide) row1a13p1_promoted (PartitionTest.horizontal (y:=12) (by decide) row1a13p2_promoted row1a13p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab1At13.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def offer1a13p0 : Offer := ⟨.middle,460000000000000000,450000000000000000,-460000000000000000,-5000000000000000,331008519613579491,84894849745955362,54584574452453012,81413131137557322,4200000000000000000⟩
def offer1a13p0_knots : List ℕ := ([256,384,448,500,564,628,660,692,724,756,798,841,861,893,942,1010,1093,1178,1252,1306] ++ [1341,1389,1412,1444,1494,1526,1558,1590,1622,1686,1750,1814,1878,1942,2006,2070,2198,2326,2710,3350,5000])

theorem offer1a13p0_grid : offer1a13p0.grid 0 offer1a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer1a13p0_due : offer1a13p0.bill 0 offer1a13p0_knots ≤ 281844134242996535390606421421457727566000000000000000 := Offer.from_tally (p:=offer1a13p0) (a:=0) (xs:=offer1a13p0_knots) Tally.offer1a13p0_ready

theorem offer1a13p0_verified :
    coeff 487911389585877602 ≤ debit offer1a13p0.k.start (coeff offer1a13p0.w) (coeff offer1a13p0.W)
      (coeff offer1a13p0.X) (coeff offer1a13p0.Y) (coeff offer1a13p0.m₁) (coeff offer1a13p0.m₂)
      (coeff offer1a13p0.V) (coeff offer1a13p0.F) (coeff offer1a13p0.D) :=
  Offer.by_slabs (p:=offer1a13p0) (by decide +kernel) (by decide +kernel)
    offer1a13p0_grid (by decide +kernel) offer1a13p0_due (by decide +kernel)

theorem offer1a13p0_leaf : PriceTree .middle 0.46 0.45 0.4830 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) (-0.46) ((-5:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 487911389585877602)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer1a13p0_verified
  norm_num [offer1a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer1a13p1 : Offer := ⟨.middle,460000000000000000,450000000000000000,-5000000000000000,220000000000000000,331008519613579491,84894849745955362,54584574452453012,81413131137557322,4200000000000000000⟩
def offer1a13p1_knots : List ℕ := ([256,384,448,500,564,628,692,724,759,791,855,904,977,1057,1100,1141,1204,1239,1278] ++ [1311,1343,1375,1407,1471,1535,1599,1663,1711,1750,1814,1878,1942,2070,2198,2454,2710,3350,5000])

theorem offer1a13p1_grid : offer1a13p1.grid 0 offer1a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer1a13p1_due : offer1a13p1.bill 0 offer1a13p1_knots ≤ 298459761636895503157872839479950151454000000000000000 := Offer.from_tally (p:=offer1a13p1) (a:=0) (xs:=offer1a13p1_knots) Tally.offer1a13p1_ready

theorem offer1a13p1_verified :
    coeff 488335530539069381 ≤ debit offer1a13p1.k.start (coeff offer1a13p1.w) (coeff offer1a13p1.W)
      (coeff offer1a13p1.X) (coeff offer1a13p1.Y) (coeff offer1a13p1.m₁) (coeff offer1a13p1.m₂)
      (coeff offer1a13p1.V) (coeff offer1a13p1.F) (coeff offer1a13p1.D) :=
  Offer.by_slabs (p:=offer1a13p1) (by decide +kernel) (by decide +kernel)
    offer1a13p1_grid (by decide +kernel) offer1a13p1_due (by decide +kernel)

theorem offer1a13p1_leaf : PriceTree .middle 0.46 0.45 0.4830 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) (((-5:ℝ)/1000)) ((220:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 488335530539069381)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer1a13p1_verified
  norm_num [offer1a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer1a13p2 : Offer := ⟨.middle,460000000000000000,450000000000000000,220000000000000000,450000000000000000,331008519613579491,84894849745955362,54584574452453012,81413131137557322,4200000000000000000⟩
def offer1a13p2_knots : List ℕ := (((([128,192,256,288,320,352,384,400,416,432,448,464] ++ [480,500,516,532,548,564,580,596,612,628,644,660,676]) ++ ([684,700,716,732,748,764,780,796,812,828,844,860,876] ++ [892,908,924,932,940,948,956,964,972,980,988,996,1004])) ++ (([1012,1020,1028,1036,1044,1052,1060,1068,1076,1084,1092,1100,1108] ++ [1116,1124,1132,1136,1140,1144,1148,1152,1156,1160,1164,1168,1172]) ++ ([1176,1180,1184,1188,1192,1196,1200,1204,1208,1212,1216,1221,1225] ++ [1229,1233,1237,1241,1245,1249,1253,1257,1261,1265,1269,1273,1277]))) ++ ((([1281,1285,1289,1293,1297,1301,1305,1309,1313,1317,1321,1325,1329] ++ [1333,1341,1349,1357,1365,1373,1381,1389,1397,1405,1413,1421,1429]) ++ ([1437,1445,1453,1461,1469,1477,1485,1493,1501,1509,1517,1525,1533] ++ [1541,1549,1557,1565,1573,1581,1589,1597,1605,1613,1621,1629,1637])) ++ (([1645,1653,1661,1669,1677,1685,1693,1701,1709,1717,1725,1733,1741] ++ [1749,1757,1765,1781,1797,1813,1829,1845,1861,1877,1893,1909,1925]) ++ ([1941,1957,1973,1990,2006,2022,2038,2054,2070,2086,2102,2134,2166] ++ [2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000]))))

theorem offer1a13p2_grid : offer1a13p2.grid 0 offer1a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer1a13p2_due : offer1a13p2.bill 0 offer1a13p2_knots ≤ 286740805351541107526199492860498268832000000000000000 := Offer.from_tally (p:=offer1a13p2) (a:=0) (xs:=offer1a13p2_knots) Tally.offer1a13p2_ready

theorem offer1a13p2_verified :
    coeff 483014718477333030 ≤ debit offer1a13p2.k.start (coeff offer1a13p2.w) (coeff offer1a13p2.W)
      (coeff offer1a13p2.X) (coeff offer1a13p2.Y) (coeff offer1a13p2.m₁) (coeff offer1a13p2.m₂)
      (coeff offer1a13p2.V) (coeff offer1a13p2.F) (coeff offer1a13p2.D) :=
  Offer.by_slabs (p:=offer1a13p2) (by decide +kernel) (by decide +kernel)
    offer1a13p2_grid (by decide +kernel) offer1a13p2_due (by decide +kernel)

theorem offer1a13p2_leaf : PriceTree .middle 0.46 0.45 0.4830 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) (((220:ℝ)/1000)) 0.45 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 483014718477333030)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer1a13p2_verified
  norm_num [offer1a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block1a13_test : BranchTest .middle 0.46 0.45 0.093 0.20 0.4830 := by
  refine ⟨_,_,_,_,?_,?_,?_,block1a13_source,(PriceTree.join offer1a13p0_leaf (PriceTree.join offer1a13p1_leaf offer1a13p2_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster0At13.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def row0a13p0 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,190,210,
    103426175425657378,101959498571090920,65094744645996296,94233249407332562,0,
    0,15063182087022374,50031562558973922,15063182087022374,75264115878461564⟩

theorem row0a13p0_valid : row0a13p0.Valid := by decide +kernel

theorem row0a13p0_flux : row0a13p0.Flux := by decide +kernel

theorem row0a13p0_verified : row0a13p0.claim :=
  BW.Trial.claim_of row0a13p0_valid row0a13p0_flux (by decide +kernel)

theorem row0a13p0_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 0 1 := by
  apply PartitionTest.one
  have h := row0a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p1 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,210,250,
    133602600146345645,92003524968945288,67245966476404303,99330916219361005,30000000000000000,
    10000000000000000,16275152697764085,50970813778640218,20921796393971718,73428269247321717⟩

theorem row0a13p1_valid : row0a13p1.Valid := by decide +kernel

theorem row0a13p1_flux : row0a13p1.Flux := by decide +kernel

theorem row0a13p1_verified : row0a13p1.claim :=
  BW.Trial.claim_of row0a13p1_valid row0a13p1_flux (by decide +kernel)

theorem row0a13p1_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 1 3 := by
  apply PartitionTest.one
  have h := row0a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p2 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,250,290,
    165009890183622364,75251227749048602,64337683255174248,97878302907135430,70000000000000000,
    50000000000000000,15396544882102340,48941138373071908,19875545354055844,72781308463054885⟩

theorem row0a13p2_valid : row0a13p2.Valid := by decide +kernel

theorem row0a13p2_flux : row0a13p2.Flux := by decide +kernel

theorem row0a13p2_verified : row0a13p2.claim :=
  BW.Trial.claim_of row0a13p2_valid row0a13p2_flux (by decide +kernel)

theorem row0a13p2_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 3 5 := by
  apply PartitionTest.one
  have h := row0a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p3 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,290,330,
    197292482481583105,61915250326629856,61861444593257197,97003070462232302,110000000000000000,
    90000000000000000,14568079790993611,47293364802263586,18887298509172550,72588518157046598⟩

theorem row0a13p3_valid : row0a13p3.Valid := by decide +kernel

theorem row0a13p3_flux : row0a13p3.Flux := by decide +kernel

theorem row0a13p3_verified : row0a13p3.claim :=
  BW.Trial.claim_of row0a13p3_valid row0a13p3_flux (by decide +kernel)

theorem row0a13p3_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 5 7 := by
  apply PartitionTest.one
  have h := row0a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p4 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,330,370,
    230195699629287732,51241594290012300,59848124625303896,96769142093475196,150000000000000000,
    130000000000000000,13781354796418717,46066769828885179,17946629630630782,72927691666264456⟩

theorem row0a13p4_valid : row0a13p4.Valid := by decide +kernel

theorem row0a13p4_flux : row0a13p4.Flux := by decide +kernel

theorem row0a13p4_verified : row0a13p4.claim :=
  BW.Trial.claim_of row0a13p4_valid row0a13p4_flux (by decide +kernel)

theorem row0a13p4_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 7 9 := by
  apply PartitionTest.one
  have h := row0a13p4_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p4,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p5 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,370,410,
    263534458101605204,42653915767955482,58308066369502395,97231665639530661,190000000000000000,
    170000000000000000,13030700636260399,45277365733241996,17046524251072719,73864734527352233⟩

theorem row0a13p5_valid : row0a13p5.Valid := by decide +kernel

theorem row0a13p5_flux : row0a13p5.Flux := by decide +kernel

theorem row0a13p5_verified : row0a13p5.claim :=
  BW.Trial.claim_of row0a13p5_valid row0a13p5_flux (by decide +kernel)

theorem row0a13p5_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 9 11 := by
  apply PartitionTest.one
  have h := row0a13p5_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p5,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p6 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,410,450,
    297172542547747383,35709172096461927,57210722115193265,98440588447789091,220000000000000000,
    200000000000000000,14168022708056710,43042699407136555,18358219545527878,72742108560686584⟩

theorem row0a13p6_valid : row0a13p6.Valid := by decide +kernel

theorem row0a13p6_flux : row0a13p6.Flux := by decide +kernel

theorem row0a13p6_verified : row0a13p6.claim :=
  BW.Trial.claim_of row0a13p6_valid row0a13p6_flux (by decide +kernel)

theorem row0a13p6_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 11 13 := by
  apply PartitionTest.one
  have h := row0a13p6_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p6,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p7 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,450,490,
    331008519613579491,30064961014285932,56491116470867304,100346073506507661,260000000000000000,
    240000000000000000,13408942335281846,43082174135585458,17451160956306221,74951922420340577⟩

theorem row0a13p7_valid : row0a13p7.Valid := by decide +kernel

theorem row0a13p7_flux : row0a13p7.Flux := by decide +kernel

theorem row0a13p7_verified : row0a13p7.claim :=
  BW.Trial.claim_of row0a13p7_valid row0a13p7_flux (by decide +kernel)

theorem row0a13p7_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 13 15 := by
  apply PartitionTest.one
  have h := row0a13p7_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p7,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block0a13_source : WideSource .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=1) (by decide) row0a13p0_promoted (PartitionTest.horizontal (y:=3) (by decide) row0a13p1_promoted (PartitionTest.horizontal (y:=5) (by decide) row0a13p2_promoted (PartitionTest.horizontal (y:=7) (by decide) row0a13p3_promoted (PartitionTest.horizontal (y:=9) (by decide) row0a13p4_promoted (PartitionTest.horizontal (y:=11) (by decide) row0a13p5_promoted (PartitionTest.horizontal (y:=13) (by decide) row0a13p6_promoted row0a13p7_promoted)))))))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab0At13.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def offer0a13p0 : Offer := ⟨.middle,460000000000000000,900000000000000000,0,150000000000000000,331008519613579491,101959498571090920,68843645874351476,100501093089698277,4500000000000000000⟩
def offer0a13p0_knots : List ℕ := ((([62,125,156,187,218,234,242,257,273,288,304,319,335,351,367,382,390,398,406,413,421] ++ [429,433,440,448,456,464,472,480,488,496,500,508,517,526,535,543,552,561,565,570,578,582]) ++ ([587,591,596,600,605,613,617,622,626,631,635,640,644,648,652,657,661,666,670,675,679] ++ [683,687,690,694,699,703,708,712,716,720,724,728,732,736,740,745,763,781,816,851,921,991])) ++ (([1062,1202,1272,1343,1413,1448,1484,1501,1514,1521,1525,1533,1538,1542,1547,1551,1560,1568,1577,1586,1593] ++ [1602,1611,1620,1629,1637,1646,1655,1664,1672,1677,1681,1686,1690,1695,1699,1707,1716,1725,1734,1742,1751,1760]) ++ ([1769,1777,1786,1795,1804,1812,1821,1830,1839,1847,1852,1861,1870,1879,1888,1897,1906,1923,1941,1958,1976,1993] ++ [2011,2028,2046,2063,2081,2098,2116,2133,2151,2169,2187,2222,2257,2292,2327,2362,2397,2468,2609,2750,3312,5000])))

theorem offer0a13p0_grid : offer0a13p0.grid 0 offer0a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer0a13p0_due : offer0a13p0.bill 0 offer0a13p0_knots ≤ 103308955986950911970209845367958063282000000000000000 := Offer.from_tally (p:=offer0a13p0) (a:=0) (xs:=offer0a13p0_knots) Tally.offer0a13p0_ready

theorem offer0a13p0_verified :
    coeff 572675519890861842 ≤ debit offer0a13p0.k.start (coeff offer0a13p0.w) (coeff offer0a13p0.W)
      (coeff offer0a13p0.X) (coeff offer0a13p0.Y) (coeff offer0a13p0.m₁) (coeff offer0a13p0.m₂)
      (coeff offer0a13p0.V) (coeff offer0a13p0.F) (coeff offer0a13p0.D) :=
  Offer.by_slabs (p:=offer0a13p0) (by decide +kernel) (by decide +kernel)
    offer0a13p0_grid (by decide +kernel) offer0a13p0_due (by decide +kernel)

theorem offer0a13p0_leaf : AverageTree .middle (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 ((150:ℝ)/1000) ((coeff 572675519890861842)*(((150:ℝ)/1000)-(0))) := by
  refine AverageTree.leaf (m:=(coeff 572675519890861842)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := offer0a13p0_verified
  norm_num [offer0a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer0a13p1 : Offer := ⟨.middle,460000000000000000,900000000000000000,150000000000000000,300000000000000000,331008519613579491,101959498571090920,68843645874351476,100501093089698277,4350000000000000000⟩
def offer0a13p1_knots : List ℕ := (((([62,125,187,218,250,273,288,304,319,335,351,367,382,398,406] ++ [413,421,429,433,440,448,456,464,472,480,488,496,500,508,517,526]) ++ ([535,543,552,556,561,565,570,578,582,587,591,596,600,605,613] ++ [617,622,626,631,635,640,644,648,652,657,661,666,670,673,677,681])) ++ (([685,690,694,699,703,710,718,736,754,772,789,798,807,816,824] ++ [833,842,851,859,868,886,903,921,956,991,1026,1062,1097,1132,1167,1202]) ++ ([1219,1237,1254,1263,1269,1274,1276,1278,1280,1282,1284,1287,1289,1291,1293] ++ [1295,1297,1299,1301,1303,1305,1307,1311,1315,1319,1323,1327,1331,1334,1336,1340]))) ++ ((([1343,1345,1349,1353,1357,1360,1362,1366,1369,1371,1375,1378,1380,1384,1388] ++ [1392,1397,1401,1406,1410,1415,1419,1423,1427,1432,1436,1441,1445,1450,1454,1461]) ++ ([1466,1470,1475,1479,1484,1488,1496,1501,1505,1510,1514,1519,1523,1531,1540] ++ [1549,1558,1566,1575,1584,1593,1602,1611,1620,1629,1637,1646,1655,1664,1672,1681])) ++ (([1690,1699,1707,1716,1725,1734,1742,1751,1760,1769,1777,1786,1795,1804,1812] ++ [1817,1826,1835,1843,1852,1856,1865,1874,1883,1892,1901,1910,1918,1927,1936,1945]) ++ ([1953,1958,1967,1976,1984,1993,2002,2011,2028,2046,2063,2081,2098,2116,2133] ++ [2151,2169,2187,2204,2222,2257,2292,2327,2362,2397,2468,2538,2609,2750,3312,5000]))))

theorem offer0a13p1_grid : offer0a13p1.grid 0 offer0a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer0a13p1_due : offer0a13p1.bill 0 offer0a13p1_knots ≤ 138180198882655320615102871220455137602000000000000000 := Offer.from_tally (p:=offer0a13p1) (a:=0) (xs:=offer0a13p1_knots) Tally.offer0a13p1_ready

theorem offer0a13p1_verified :
    coeff 556939685119435986 ≤ debit offer0a13p1.k.start (coeff offer0a13p1.w) (coeff offer0a13p1.W)
      (coeff offer0a13p1.X) (coeff offer0a13p1.Y) (coeff offer0a13p1.m₁) (coeff offer0a13p1.m₂)
      (coeff offer0a13p1.V) (coeff offer0a13p1.F) (coeff offer0a13p1.D) :=
  Offer.by_slabs (p:=offer0a13p1) (by decide +kernel) (by decide +kernel)
    offer0a13p1_grid (by decide +kernel) offer0a13p1_due (by decide +kernel)

theorem offer0a13p1_leaf : AverageTree .middle (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) ((150:ℝ)/1000) ((300:ℝ)/1000) ((coeff 556939685119435986)*(((300:ℝ)/1000)-(((150:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 556939685119435986)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := offer0a13p1_verified
  norm_num [offer0a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer0a13p2 : Offer := ⟨.middle,460000000000000000,900000000000000000,300000000000000000,450000000000000000,331008519613579491,101959498571090920,68843645874351476,100501093089698277,4200000000000000000⟩
def offer0a13p2_knots : List ℕ := ((((([125,187,218,250,281,304,319,335,351,367,382,398,413] ++ [421,429,433,440,448,456,464,472,480,488,496,500,508,517]) ++ ([526,535,543,552,556,561,565,570,578,582,587,591,596] ++ [600,605,613,617,622,626,631,635,640,644,648,652,657,661])) ++ (([666,670,675,679,683,692,701,710,718,727,736,745,754] ++ [763,767,772,776,781,789,793,798,802,807,811,816,820,824]) ++ ([828,833,837,842,846,851,855,859,863,868,872,877,881] ++ [886,890,894,898,901,905,907,910,914,916,919,923,927,931]))) ++ ((([933,936,940,942,945,949,951,954,958,962,966,968,971] ++ [975,977,980,984,986,989,993,997,1001,1003,1006,1010,1012,1015]) ++ ([1019,1021,1024,1028,1030,1033,1037,1039,1042,1046,1048,1050,1052] ++ [1054,1056,1058,1060,1062,1064,1066,1068,1070,1072,1074,1076,1078,1080])) ++ (([1082,1084,1086,1088,1090,1092,1094,1096,1098,1100,1102,1104,1106] ++ [1108,1110,1112,1114,1116,1118,1120,1122,1124,1126,1128,1130,1132,1134]) ++ ([1136,1138,1140,1142,1144,1146,1148,1150,1152,1154,1156,1158,1160] ++ [1162,1164,1166,1168,1170,1172,1174,1176,1178,1180,1182,1184,1186,1188])))) ++ (((([1190,1192,1194,1196,1198,1200,1202,1204,1206,1208,1210,1212,1216] ++ [1219,1221,1225,1228,1230,1234,1237,1239,1243,1247,1251,1254,1256,1260]) ++ ([1263,1265,1269,1272,1274,1278,1282,1286,1289,1291,1295,1298,1300] ++ [1304,1307,1309,1313,1316,1318,1322,1325,1327,1331,1334,1336,1340,1343])) ++ (([1345,1349,1353,1357,1360,1362,1366,1369,1371,1375,1378,1380,1384] ++ [1388,1392,1397,1401,1406,1410,1415,1419,1423,1427,1432,1436,1441,1445]) ++ ([1450,1454,1459,1463,1468,1472,1477,1481,1486,1490,1494,1498,1503] ++ [1507,1512,1516,1521,1525,1529,1533,1538,1542,1547,1551,1556,1560,1564]))) ++ ((([1568,1573,1577,1582,1586,1591,1595,1600,1604,1609,1613,1618,1622] ++ [1625,1629,1633,1637,1642,1646,1651,1655,1660,1664,1672,1677,1681,1686]) ++ ([1690,1695,1699,1707,1712,1716,1721,1725,1730,1734,1742,1747,1751] ++ [1756,1760,1765,1769,1777,1782,1786,1791,1795,1800,1804,1812,1817,1821])) ++ (([1826,1830,1835,1839,1847,1856,1865,1874,1883,1892,1901,1910,1918] ++ [1927,1936,1945,1953,1962,1971,1980,1988,1997,2006,2015,2023,2032,2041]) ++ ([2050,2058,2063,2072,2081,2089,2098,2107,2116,2133,2151,2169,2187] ++ [2204,2222,2239,2257,2292,2327,2362,2397,2468,2538,2609,2750,3312,5000])))))

theorem offer0a13p2_grid : offer0a13p2.grid 0 offer0a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer0a13p2_due : offer0a13p2.bill 0 offer0a13p2_knots ≤ 323717051449798905172532964526491438612000000000000000 := Offer.from_tally (p:=offer0a13p2) (a:=0) (xs:=offer0a13p2_knots) Tally.offer0a13p2_ready

theorem offer0a13p2_verified :
    coeff 350900609561993953 ≤ debit offer0a13p2.k.start (coeff offer0a13p2.w) (coeff offer0a13p2.W)
      (coeff offer0a13p2.X) (coeff offer0a13p2.Y) (coeff offer0a13p2.m₁) (coeff offer0a13p2.m₂)
      (coeff offer0a13p2.V) (coeff offer0a13p2.F) (coeff offer0a13p2.D) :=
  Offer.by_slabs (p:=offer0a13p2) (by decide +kernel) (by decide +kernel)
    offer0a13p2_grid (by decide +kernel) offer0a13p2_due (by decide +kernel)

theorem offer0a13p2_leaf : AverageTree .middle (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) ((300:ℝ)/1000) 0.45 ((coeff 350900609561993953)*(0.45-(((300:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 350900609561993953)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := offer0a13p2_verified
  norm_num [offer0a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block0a13_test :
    ∃ n₁ n₂ V F v, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
      WideSource .middle 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
      AverageTree .middle n₁ n₂ V F 0 0.45 v ∧ 0.4934*0.45 ≤ v := by
  refine ⟨_,_,_,_,(((coeff 572675519890861842)*(((150:ℝ)/1000)-(0)))+(((coeff 556939685119435986)*(((300:ℝ)/1000)-(((150:ℝ)/1000))))+((coeff 350900609561993953)*(0.45-(((300:ℝ)/1000)))))),?_,?_,?_,?_,block0a13_source,(AverageTree.join offer0a13p0_leaf (AverageTree.join offer0a13p1_leaf offer0a13p2_leaf)),?_⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
theorem middle_checked : Adaptive .middle :=
  ⟨block0a13_test,block1a13_test,block2a13_test,block3a13_test,block4a13_test,block5a13_test,block6a13_test⟩
end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
end

/- Source module: BWJ0A10 -/
@[expose] public section

-- V14StableSlab0At10.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

def half0a10p0 : Offer := ⟨.early,460000000000000000,900000000000000000,0,32000000000000000,280100421839364542,140315564645073032,87337678189365197,114041293465002946,4618000000000000000⟩
def half0a10p0_knots : List ℕ := (([64,128,192,224,256,288,320,352,368,384,400,416,432,448,464,480] ++ [488,500,516,532,548,564,580,596,612,628,636,644,652,660,668,676,692]) ++ ([724,779,836,949,1135,1355,1526,1618,1657,1682,1701,1717,1749,1781,1813,1845,1877] ++ [1909,1941,1973,2005,2037,2069,2133,2198,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem half0a10p0_grid : half0a10p0.grid 0 half0a10p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p0_due : half0a10p0.bill 0 half0a10p0_knots ≤ 69202535387443539031067203279799225564000000000000000 := Offer.from_tally (p:=half0a10p0) (a:=0) (xs:=half0a10p0_knots) Tally.half0a10p0_ready

theorem half0a10p0_verified :
    coeff 563128334480386963 ≤ debit half0a10p0.k.start (coeff half0a10p0.w) (coeff half0a10p0.W)
      (coeff half0a10p0.X) (coeff half0a10p0.Y) (coeff half0a10p0.m₁) (coeff half0a10p0.m₂)
      (coeff half0a10p0.V) (coeff half0a10p0.F) (coeff half0a10p0.D) :=
  Offer.by_slabs (p:=half0a10p0) (by decide +kernel) (by decide +kernel)
    half0a10p0_grid (by decide +kernel) half0a10p0_due (by decide +kernel)

theorem half0a10p0_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 ((32:ℝ)/1000) ((coeff 563128334480386963)*(((32:ℝ)/1000)-(0))) := by
  refine AverageTree.leaf (m:=(coeff 563128334480386963)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p0_verified
  norm_num [half0a10p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p1 : Offer := ⟨.early,460000000000000000,900000000000000000,32000000000000000,64000000000000000,280100421839364542,140315564645073032,87337678189365197,114041293465002946,4586000000000000000⟩
def half0a10p1_knots : List ℕ := (([64,128,192,224,256,288,320,352,368,384,400,416,432,448,464,480,488] ++ [500,516,532,548,564,580,596,612,628,644,660,668,684,716,779,822,908]) ++ ([1056,1252,1432,1546,1601,1624,1650,1666,1682,1698,1714,1730,1762,1794,1826,1858,1890] ++ [1922,1954,1986,2018,2050,2114,2178,2230,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem half0a10p1_grid : half0a10p1.grid 0 half0a10p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p1_due : half0a10p1.bill 0 half0a10p1_knots ≤ 66599672747786772331898960944889521064000000000000000 := Offer.from_tally (p:=half0a10p1) (a:=0) (xs:=half0a10p1_knots) Tally.half0a10p1_ready

theorem half0a10p1_verified :
    coeff 570694274211640657 ≤ debit half0a10p1.k.start (coeff half0a10p1.w) (coeff half0a10p1.W)
      (coeff half0a10p1.X) (coeff half0a10p1.Y) (coeff half0a10p1.m₁) (coeff half0a10p1.m₂)
      (coeff half0a10p1.V) (coeff half0a10p1.F) (coeff half0a10p1.D) :=
  Offer.by_slabs (p:=half0a10p1) (by decide +kernel) (by decide +kernel)
    half0a10p1_grid (by decide +kernel) half0a10p1_due (by decide +kernel)

theorem half0a10p1_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) ((32:ℝ)/1000) ((64:ℝ)/1000) ((coeff 570694274211640657)*(((64:ℝ)/1000)-(((32:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 570694274211640657)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p1_verified
  norm_num [half0a10p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p2 : Offer := ⟨.early,460000000000000000,900000000000000000,64000000000000000,96000000000000000,280100421839364542,140315564645073032,87337678189365197,114041293465002946,4554000000000000000⟩
def half0a10p2_knots : List ℕ := (([64,128,192,224,256,288,320,352,384,400,416,432,448,464,480,500,516] ++ [532,548,564,580,596,612,628,644,656,664,680,712,744,788,827,903,1031,1203]) ++ ([1371,1487,1549,1577,1597,1614,1630,1646,1662,1678,1694,1710,1742,1774,1806,1838,1870] ++ [1902,1934,1966,1998,2030,2062,2094,2158,2222,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem half0a10p2_grid : half0a10p2.grid 0 half0a10p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p2_due : half0a10p2.bill 0 half0a10p2_knots ≤ 66046888312661797423845648140759280456000000000000000 := Offer.from_tally (p:=half0a10p2) (a:=0) (xs:=half0a10p2_knots) Tally.half0a10p2_ready

theorem half0a10p2_verified :
    coeff 576210135738362561 ≤ debit half0a10p2.k.start (coeff half0a10p2.w) (coeff half0a10p2.W)
      (coeff half0a10p2.X) (coeff half0a10p2.Y) (coeff half0a10p2.m₁) (coeff half0a10p2.m₂)
      (coeff half0a10p2.V) (coeff half0a10p2.F) (coeff half0a10p2.D) :=
  Offer.by_slabs (p:=half0a10p2) (by decide +kernel) (by decide +kernel)
    half0a10p2_grid (by decide +kernel) half0a10p2_due (by decide +kernel)

theorem half0a10p2_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) ((64:ℝ)/1000) ((96:ℝ)/1000) ((coeff 576210135738362561)*(((96:ℝ)/1000)-(((64:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 576210135738362561)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p2_verified
  norm_num [half0a10p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p3 : Offer := ⟨.early,460000000000000000,900000000000000000,96000000000000000,128000000000000000,280100421839364542,140315564645073032,87337678189365197,114041293465002946,4522000000000000000⟩
def half0a10p3_knots : List ℕ := (([64,128,192,256,288,320,352,384,400,416,432,448,464,480,500,516,532,548] ++ [564,580,596,612,628,644,657,665,681,713,763,796,830,893,999,1145,1299,1418,1489]) ++ ([1524,1540,1557,1573,1589,1605,1621,1637,1653,1669,1685,1701,1717,1733,1749,1781,1813,1845] ++ [1877,1909,1941,1973,2005,2037,2069,2101,2133,2197,2261,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem half0a10p3_grid : half0a10p3.grid 0 half0a10p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p3_due : half0a10p3.bill 0 half0a10p3_knots ≤ 67633581935131737294385159218681715416000000000000000 := Offer.from_tally (p:=half0a10p3) (a:=0) (xs:=half0a10p3_knots) Tally.half0a10p3_ready

theorem half0a10p3_verified :
    coeff 579586519207489549 ≤ debit half0a10p3.k.start (coeff half0a10p3.w) (coeff half0a10p3.W)
      (coeff half0a10p3.X) (coeff half0a10p3.Y) (coeff half0a10p3.m₁) (coeff half0a10p3.m₂)
      (coeff half0a10p3.V) (coeff half0a10p3.F) (coeff half0a10p3.D) :=
  Offer.by_slabs (p:=half0a10p3) (by decide +kernel) (by decide +kernel)
    half0a10p3_grid (by decide +kernel) half0a10p3_due (by decide +kernel)

theorem half0a10p3_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) ((96:ℝ)/1000) ((128:ℝ)/1000) ((coeff 579586519207489549)*(((128:ℝ)/1000)-(((96:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 579586519207489549)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p3_verified
  norm_num [half0a10p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p4 : Offer := ⟨.early,460000000000000000,900000000000000000,128000000000000000,160000000000000000,280100421839364542,140315564645073032,87337678189365197,114041293465002946,4490000000000000000⟩
def half0a10p4_knots : List ℕ := (([64,128,192,256,288,320,352,384,400,416,432,448,464,480,500,516,532,548,564,580] ++ [596,612,628,644,662,678,710,742,776,808,838,892,981,1104,1239,1353,1428,1469,1489,1507]) ++ ([1521,1529,1545,1561,1577,1593,1609,1625,1641,1657,1673,1689,1705,1721,1737,1753,1769,1785,1801,1817] ++ [1849,1881,1913,1945,1977,2009,2041,2073,2105,2137,2201,2265,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem half0a10p4_grid : half0a10p4.grid 0 half0a10p4_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p4_due : half0a10p4.bill 0 half0a10p4_knots ≤ 71609863208323630644463277772987661752000000000000000 := Offer.from_tally (p:=half0a10p4) (a:=0) (xs:=half0a10p4_knots) Tally.half0a10p4_ready

theorem half0a10p4_verified :
    coeff 580573315025894584 ≤ debit half0a10p4.k.start (coeff half0a10p4.w) (coeff half0a10p4.W)
      (coeff half0a10p4.X) (coeff half0a10p4.Y) (coeff half0a10p4.m₁) (coeff half0a10p4.m₂)
      (coeff half0a10p4.V) (coeff half0a10p4.F) (coeff half0a10p4.D) :=
  Offer.by_slabs (p:=half0a10p4) (by decide +kernel) (by decide +kernel)
    half0a10p4_grid (by decide +kernel) half0a10p4_due (by decide +kernel)

theorem half0a10p4_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) ((128:ℝ)/1000) ((160:ℝ)/1000) ((coeff 580573315025894584)*(((160:ℝ)/1000)-(((128:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 580573315025894584)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p4_verified
  norm_num [half0a10p4,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p5 : Offer := ⟨.early,460000000000000000,900000000000000000,160000000000000000,192000000000000000,280100421839364542,140315564645073032,87337678189365197,114041293465002946,4458000000000000000⟩
def half0a10p5_knots : List ℕ := (([64,128,192,256,288,320,352,384,400,416,432,448,464,480,500,516,532,548,564,580,596,612] ++ [628,647,659,675,707,739,771,790,820,846,891,962,1061,1176,1282,1359,1407,1433,1446,1460,1470,1478]) ++ ([1494,1510,1526,1542,1558,1574,1590,1606,1622,1638,1654,1670,1686,1702,1718,1734,1750,1766,1782,1798,1814,1830] ++ [1846,1862,1878,1910,1942,1974,2006,2038,2070,2102,2134,2166,2198,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem half0a10p5_grid : half0a10p5.grid 0 half0a10p5_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p5_due : half0a10p5.bill 0 half0a10p5_knots ≤ 78457527681432845425526693251016786778000000000000000 := Offer.from_tally (p:=half0a10p5) (a:=0) (xs:=half0a10p5_knots) Tally.half0a10p5_ready

theorem half0a10p5_verified :
    coeff 578688727644382297 ≤ debit half0a10p5.k.start (coeff half0a10p5.w) (coeff half0a10p5.W)
      (coeff half0a10p5.X) (coeff half0a10p5.Y) (coeff half0a10p5.m₁) (coeff half0a10p5.m₂)
      (coeff half0a10p5.V) (coeff half0a10p5.F) (coeff half0a10p5.D) :=
  Offer.by_slabs (p:=half0a10p5) (by decide +kernel) (by decide +kernel)
    half0a10p5_grid (by decide +kernel) half0a10p5_due (by decide +kernel)

theorem half0a10p5_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) ((160:ℝ)/1000) ((192:ℝ)/1000) ((coeff 578688727644382297)*(((192:ℝ)/1000)-(((160:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 578688727644382297)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p5_verified
  norm_num [half0a10p5,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p6 : Offer := ⟨.early,460000000000000000,900000000000000000,192000000000000000,225000000000000000,280100421839364542,140315564645073032,87337678189365197,114041293465002946,4425000000000000000⟩
def half0a10p6_knots : List ℕ := ((([64,128,192,256,288,320,352,384,400,416,432,448] ++ [464,480,500,516,532,548,564,580,596,612,628,644,656]) ++ ([672,704,736,768,807,834,855,889,942,1017,1108,1200] ++ [1277,1332,1366,1386,1396,1407,1414,1422,1430,1438,1446,1454,1462])) ++ (([1470,1478,1486,1494,1502,1510,1518,1534,1550,1566,1582,1598] ++ [1614,1630,1646,1662,1678,1694,1710,1726,1742,1758,1774,1790,1806]) ++ ([1822,1838,1854,1870,1886,1902,1918,1950,1982,2014,2046,2078] ++ [2110,2142,2174,2238,2302,2366,2422,2518,2582,2710,2966,3350,5000])))

theorem half0a10p6_grid : half0a10p6.grid 0 half0a10p6_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p6_due : half0a10p6.bill 0 half0a10p6_knots ≤ 88926689902092142181648857274254489474000000000000000 := Offer.from_tally (p:=half0a10p6) (a:=0) (xs:=half0a10p6_knots) Tally.half0a10p6_ready

theorem half0a10p6_verified :
    coeff 573182642515319929 ≤ debit half0a10p6.k.start (coeff half0a10p6.w) (coeff half0a10p6.W)
      (coeff half0a10p6.X) (coeff half0a10p6.Y) (coeff half0a10p6.m₁) (coeff half0a10p6.m₂)
      (coeff half0a10p6.V) (coeff half0a10p6.F) (coeff half0a10p6.D) :=
  Offer.by_slabs (p:=half0a10p6) (by decide +kernel) (by decide +kernel)
    half0a10p6_grid (by decide +kernel) half0a10p6_due (by decide +kernel)

theorem half0a10p6_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) ((192:ℝ)/1000) 0.225 ((coeff 573182642515319929)*(0.225-(((192:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 573182642515319929)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p6_verified
  norm_num [half0a10p6,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p7 : Offer := ⟨.early,460000000000000000,900000000000000000,225000000000000000,241000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4409000000000000000⟩
def half0a10p7_knots : List ℕ := ((([128,192,256,288,320,352,384,416,432,448,464,480,500] ++ [516,532,548,564,580,596,612,628,636,653,685,717,749]) ++ ([781,816,837,852,877,916,973,1047,1130,1209,1273,1318,1346] ++ [1362,1371,1381,1389,1397,1405,1413,1421,1429,1437,1445,1453,1461])) ++ (([1469,1477,1485,1493,1501,1509,1517,1525,1533,1541,1549,1557,1573] ++ [1589,1605,1621,1637,1653,1669,1685,1701,1717,1733,1749,1765,1781]) ++ ([1797,1813,1829,1845,1861,1877,1893,1909,1925,1957,1989,2021,2053] ++ [2085,2117,2149,2181,2213,2277,2341,2405,2454,2582,2710,2966,3350,5000])))

theorem half0a10p7_grid : half0a10p7.grid 0 half0a10p7_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p7_due : half0a10p7.bill 0 half0a10p7_knots ≤ 94220519172143041270334150752265110100000000000000000 := Offer.from_tally (p:=half0a10p7) (a:=0) (xs:=half0a10p7_knots) Tally.half0a10p7_ready

theorem half0a10p7_verified :
    coeff 527839192145744963 ≤ debit half0a10p7.k.start (coeff half0a10p7.w) (coeff half0a10p7.W)
      (coeff half0a10p7.X) (coeff half0a10p7.Y) (coeff half0a10p7.m₁) (coeff half0a10p7.m₂)
      (coeff half0a10p7.V) (coeff half0a10p7.F) (coeff half0a10p7.D) :=
  Offer.by_slabs (p:=half0a10p7) (by decide +kernel) (by decide +kernel)
    half0a10p7_grid (by decide +kernel) half0a10p7_due (by decide +kernel)

theorem half0a10p7_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0.225 ((241:ℝ)/1000) ((coeff 527839192145744963)*(((241:ℝ)/1000)-(0.225))) := by
  refine AverageTree.leaf (m:=(coeff 527839192145744963)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p7_verified
  norm_num [half0a10p7,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p8 : Offer := ⟨.early,460000000000000000,900000000000000000,241000000000000000,257000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4393000000000000000⟩
def half0a10p8_knots : List ℕ := ((([128,192,256,288,320,352,384,416,432,448,464,480,500,516] ++ [532,548,564,580,596,612,628,646,662,694,726,758,790,822]) ++ ([846,859,880,912,958,1019,1091,1163,1226,1274,1307,1327,1339,1346] ++ [1354,1363,1371,1379,1387,1395,1403,1411,1419,1427,1435,1443,1451,1459])) ++ (([1467,1475,1483,1491,1499,1507,1515,1523,1531,1539,1547,1555,1563,1571] ++ [1579,1587,1603,1619,1635,1651,1667,1683,1699,1715,1731,1747,1763,1779]) ++ ([1795,1811,1827,1843,1859,1875,1891,1907,1923,1939,1955,1971,2003,2035] ++ [2067,2099,2131,2163,2195,2227,2259,2323,2387,2454,2582,2710,2966,3350,5000])))

theorem half0a10p8_grid : half0a10p8.grid 0 half0a10p8_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p8_due : half0a10p8.bill 0 half0a10p8_knots ≤ 101899903553811988403037845225362682346000000000000000 := Offer.from_tally (p:=half0a10p8) (a:=0) (xs:=half0a10p8_knots) Tally.half0a10p8_ready

theorem half0a10p8_verified :
    coeff 517375189335675483 ≤ debit half0a10p8.k.start (coeff half0a10p8.w) (coeff half0a10p8.W)
      (coeff half0a10p8.X) (coeff half0a10p8.Y) (coeff half0a10p8.m₁) (coeff half0a10p8.m₂)
      (coeff half0a10p8.V) (coeff half0a10p8.F) (coeff half0a10p8.D) :=
  Offer.by_slabs (p:=half0a10p8) (by decide +kernel) (by decide +kernel)
    half0a10p8_grid (by decide +kernel) half0a10p8_due (by decide +kernel)

theorem half0a10p8_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((241:ℝ)/1000) ((257:ℝ)/1000) ((coeff 517375189335675483)*(((257:ℝ)/1000)-(((241:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 517375189335675483)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p8_verified
  norm_num [half0a10p8,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p9 : Offer := ⟨.early,460000000000000000,900000000000000000,257000000000000000,273000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4377000000000000000⟩
def half0a10p9_knots : List ℕ := ((([128,192,256,288,320,352,384,400,416,432,448,464,480,500,516] ++ [532,548,564,580,596,612,628,638,650,682,714,746,778,794,810]) ++ ([826,845,871,891,920,961,1014,1075,1138,1195,1240,1272,1293,1307,1315] ++ [1320,1327,1334,1338,1346,1354,1362,1370,1378,1386,1394,1402,1410,1418,1426,1434])) ++ (([1442,1450,1458,1466,1474,1482,1490,1498,1506,1514,1522,1530,1538,1546,1554] ++ [1562,1570,1578,1586,1594,1602,1610,1626,1642,1658,1674,1690,1706,1722,1738,1754]) ++ ([1770,1786,1802,1818,1834,1850,1866,1882,1898,1914,1930,1946,1962,1978,1994] ++ [2026,2058,2090,2122,2154,2186,2218,2282,2346,2410,2470,2582,2710,2966,3350,5000])))

theorem half0a10p9_grid : half0a10p9.grid 0 half0a10p9_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p9_due : half0a10p9.bill 0 half0a10p9_knots ≤ 110792546990350884959156660794178906088000000000000000 := Offer.from_tally (p:=half0a10p9) (a:=0) (xs:=half0a10p9_knots) Tally.half0a10p9_ready

theorem half0a10p9_verified :
    coeff 505697927470736054 ≤ debit half0a10p9.k.start (coeff half0a10p9.w) (coeff half0a10p9.W)
      (coeff half0a10p9.X) (coeff half0a10p9.Y) (coeff half0a10p9.m₁) (coeff half0a10p9.m₂)
      (coeff half0a10p9.V) (coeff half0a10p9.F) (coeff half0a10p9.D) :=
  Offer.by_slabs (p:=half0a10p9) (by decide +kernel) (by decide +kernel)
    half0a10p9_grid (by decide +kernel) half0a10p9_due (by decide +kernel)

theorem half0a10p9_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((257:ℝ)/1000) ((273:ℝ)/1000) ((coeff 505697927470736054)*(((273:ℝ)/1000)-(((257:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 505697927470736054)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p9_verified
  norm_num [half0a10p9,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p10 : Offer := ⟨.early,460000000000000000,900000000000000000,273000000000000000,289000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4361000000000000000⟩
def half0a10p10_knots : List ℕ := ((([64,128,192,256,288,320,352,384,400,416,432,448,464,480,500,516] ++ [532,548,564,580,596,612,628,636,649,681,713,745,761,777,793,809,825]) ++ ([841,858,881,897,920,952,993,1042,1095,1146,1190,1225,1250,1267,1279,1286,1291] ++ [1298,1304,1308,1316,1324,1332,1340,1348,1356,1364,1372,1380,1388,1396,1404,1412,1420])) ++ (([1428,1436,1444,1452,1460,1468,1476,1484,1492,1500,1508,1516,1524,1532,1540,1548,1556] ++ [1564,1572,1580,1588,1596,1604,1612,1620,1628,1636,1644,1652,1660,1676,1692,1708,1724]) ++ ([1740,1756,1772,1788,1804,1820,1836,1852,1868,1884,1900,1916,1932,1948,1964,1980,1996] ++ [2012,2044,2076,2108,2140,2172,2204,2236,2268,2332,2396,2460,2582,2710,2966,3350,5000])))

theorem half0a10p10_grid : half0a10p10.grid 0 half0a10p10_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p10_due : half0a10p10.bill 0 half0a10p10_knots ≤ 121069212476985540802396811359790093864000000000000000 := Offer.from_tally (p:=half0a10p10) (a:=0) (xs:=half0a10p10_knots) Tally.half0a10p10_ready

theorem half0a10p10_verified :
    coeff 492636643555700865 ≤ debit half0a10p10.k.start (coeff half0a10p10.w) (coeff half0a10p10.W)
      (coeff half0a10p10.X) (coeff half0a10p10.Y) (coeff half0a10p10.m₁) (coeff half0a10p10.m₂)
      (coeff half0a10p10.V) (coeff half0a10p10.F) (coeff half0a10p10.D) :=
  Offer.by_slabs (p:=half0a10p10) (by decide +kernel) (by decide +kernel)
    half0a10p10_grid (by decide +kernel) half0a10p10_due (by decide +kernel)

theorem half0a10p10_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((273:ℝ)/1000) ((289:ℝ)/1000) ((coeff 492636643555700865)*(((289:ℝ)/1000)-(((273:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 492636643555700865)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p10_verified
  norm_num [half0a10p10,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p11 : Offer := ⟨.early,460000000000000000,900000000000000000,289000000000000000,305000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4345000000000000000⟩
def half0a10p11_knots : List ℕ := ((([64,128,192,224,256,288,320,352,384,400,416,432,448,464,480,500,516,532] ++ [548,564,580,596,612,628,642,658,690,706,722,738,754,770,786,802,818,834,850]) ++ ([866,877,892,905,923,947,978,1015,1057,1100,1140,1175,1202,1223,1238,1248,1255,1262] ++ [1266,1272,1276,1280,1288,1296,1304,1312,1320,1328,1336,1344,1352,1360,1368,1376,1384,1392,1400])) ++ (([1408,1416,1424,1432,1440,1448,1456,1464,1472,1480,1488,1496,1504,1512,1520,1528,1536,1544] ++ [1552,1560,1568,1576,1584,1592,1600,1608,1616,1624,1632,1640,1648,1656,1664,1672,1680,1688,1696]) ++ ([1704,1712,1728,1744,1760,1776,1792,1808,1824,1840,1856,1872,1888,1904,1920,1936,1952,1968,1984] ++ [2000,2016,2032,2048,2080,2112,2144,2176,2208,2240,2272,2336,2400,2464,2582,2710,2966,3350,5000])))

theorem half0a10p11_grid : half0a10p11.grid 0 half0a10p11_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p11_due : half0a10p11.bill 0 half0a10p11_knots ≤ 133056268143209797510329497560647129174000000000000000 := Offer.from_tally (p:=half0a10p11) (a:=0) (xs:=half0a10p11_knots) Tally.half0a10p11_ready

theorem half0a10p11_verified :
    coeff 477864969461076076 ≤ debit half0a10p11.k.start (coeff half0a10p11.w) (coeff half0a10p11.W)
      (coeff half0a10p11.X) (coeff half0a10p11.Y) (coeff half0a10p11.m₁) (coeff half0a10p11.m₂)
      (coeff half0a10p11.V) (coeff half0a10p11.F) (coeff half0a10p11.D) :=
  Offer.by_slabs (p:=half0a10p11) (by decide +kernel) (by decide +kernel)
    half0a10p11_grid (by decide +kernel) half0a10p11_due (by decide +kernel)

theorem half0a10p11_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((289:ℝ)/1000) ((305:ℝ)/1000) ((coeff 477864969461076076)*(((305:ℝ)/1000)-(((289:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 477864969461076076)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p11_verified
  norm_num [half0a10p11,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p12 : Offer := ⟨.early,460000000000000000,900000000000000000,305000000000000000,321000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4329000000000000000⟩
def half0a10p12_knots : List ℕ := ((([64,128,192,224,256,288,320,352,384,400,416,432,448,464,480,500,516,532,548,564,580] ++ [596,612,628,646,678,694,710,726,742,758,774,790,806,822,838,854,870,889,903,912,924]) ++ ([940,960,985,1014,1046,1079,1111,1139,1163,1182,1197,1208,1216,1221,1225,1229,1233,1237,1241,1245,1249] ++ [1253,1257,1261,1265,1269,1273,1277,1281,1285,1289,1293,1297,1301,1305,1309,1317,1325,1333,1341,1349,1357])) ++ (([1365,1373,1381,1389,1397,1405,1413,1421,1429,1437,1445,1453,1461,1469,1477,1485,1493,1501,1509,1517,1525] ++ [1533,1541,1549,1557,1565,1573,1581,1589,1597,1605,1613,1621,1629,1637,1645,1653,1661,1669,1677,1685,1693]) ++ ([1701,1709,1717,1725,1733,1741,1757,1773,1789,1805,1821,1837,1853,1869,1885,1901,1917,1933,1949,1965,1981] ++ [1997,2013,2029,2045,2061,2077,2109,2141,2173,2205,2237,2269,2301,2365,2429,2493,2550,2646,2838,3350,5000])))

theorem half0a10p12_grid : half0a10p12.grid 0 half0a10p12_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p12_due : half0a10p12.bill 0 half0a10p12_knots ≤ 146890490746784602957924967543221583190000000000000000 := Offer.from_tally (p:=half0a10p12) (a:=0) (xs:=half0a10p12_knots) Tally.half0a10p12_ready

theorem half0a10p12_verified :
    coeff 461246128429100738 ≤ debit half0a10p12.k.start (coeff half0a10p12.w) (coeff half0a10p12.W)
      (coeff half0a10p12.X) (coeff half0a10p12.Y) (coeff half0a10p12.m₁) (coeff half0a10p12.m₂)
      (coeff half0a10p12.V) (coeff half0a10p12.F) (coeff half0a10p12.D) :=
  Offer.by_slabs (p:=half0a10p12) (by decide +kernel) (by decide +kernel)
    half0a10p12_grid (by decide +kernel) half0a10p12_due (by decide +kernel)

theorem half0a10p12_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((305:ℝ)/1000) ((321:ℝ)/1000) ((coeff 461246128429100738)*(((321:ℝ)/1000)-(((305:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 461246128429100738)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p12_verified
  norm_num [half0a10p12,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p13 : Offer := ⟨.early,460000000000000000,900000000000000000,321000000000000000,337000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4313000000000000000⟩
def half0a10p13_knots : List ℕ := ((([64,128,192,224,256,288,320,352,384,400,416,432,448,464,480,500,516,532,548,564,580,596,612] ++ [628,645,661,677,693,709,725,741,757,773,789,805,821,837,853,869,885,901,911,923,939,950,964,980]) ++ ([999,1020,1043,1066,1088,1109,1127,1142,1155,1165,1173,1179,1186,1190,1194,1198,1202,1206,1210,1214,1218,1222,1226] ++ [1231,1235,1239,1243,1247,1251,1255,1259,1263,1267,1271,1275,1279,1283,1287,1291,1295,1299,1303,1307,1311,1315,1319,1323])) ++ (([1327,1331,1335,1339,1343,1347,1351,1355,1363,1371,1379,1387,1395,1403,1411,1419,1427,1435,1443,1451,1459,1467,1475] ++ [1483,1491,1499,1507,1515,1523,1531,1539,1547,1555,1563,1571,1579,1587,1595,1603,1611,1619,1627,1635,1643,1651,1659,1667]) ++ ([1675,1683,1691,1699,1707,1715,1723,1731,1739,1747,1755,1763,1771,1787,1803,1819,1835,1851,1867,1883,1899,1915,1931,1947] ++ [1963,1979,1995,2011,2027,2043,2059,2075,2091,2123,2155,2187,2219,2251,2283,2315,2379,2443,2507,2582,2710,2966,3350,5000])))

theorem half0a10p13_grid : half0a10p13.grid 0 half0a10p13_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p13_due : half0a10p13.bill 0 half0a10p13_knots ≤ 162985684876700249437750061084529182272000000000000000 := Offer.from_tally (p:=half0a10p13) (a:=0) (xs:=half0a10p13_knots) Tally.half0a10p13_ready

theorem half0a10p13_verified :
    coeff 442366315870784559 ≤ debit half0a10p13.k.start (coeff half0a10p13.w) (coeff half0a10p13.W)
      (coeff half0a10p13.X) (coeff half0a10p13.Y) (coeff half0a10p13.m₁) (coeff half0a10p13.m₂)
      (coeff half0a10p13.V) (coeff half0a10p13.F) (coeff half0a10p13.D) :=
  Offer.by_slabs (p:=half0a10p13) (by decide +kernel) (by decide +kernel)
    half0a10p13_grid (by decide +kernel) half0a10p13_due (by decide +kernel)

theorem half0a10p13_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((321:ℝ)/1000) ((337:ℝ)/1000) ((coeff 442366315870784559)*(((337:ℝ)/1000)-(((321:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 442366315870784559)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p13_verified
  norm_num [half0a10p13,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p14 : Offer := ⟨.early,460000000000000000,900000000000000000,337000000000000000,353000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4297000000000000000⟩
def half0a10p14_knots : List ℕ := (((([64,128,192,224,256,288,320,352,368,384,400,416,432] ++ [448,464,480,488,500,516,532,548,564,580,596,612,628,644]) ++ ([660,676,692,708,724,740,756,772,788,804,820,836,852] ++ [868,884,892,900,908,916,924,933,947,956,969,977,986,996])) ++ (([1007,1019,1032,1045,1058,1070,1082,1093,1103,1111,1118,1124,1129] ++ [1133,1139,1143,1147,1151,1155,1159,1163,1167,1171,1175,1179,1183,1187]) ++ ([1191,1195,1199,1203,1207,1211,1215,1221,1226,1230,1234,1238,1242,1246] ++ [1250,1254,1258,1262,1266,1270,1274,1278,1282,1286,1290,1294,1298,1302]))) ++ ((([1306,1310,1314,1318,1322,1326,1330,1334,1338,1342,1346,1350,1354] ++ [1358,1362,1366,1370,1374,1378,1382,1386,1390,1394,1402,1410,1418,1426]) ++ ([1434,1442,1450,1458,1466,1474,1482,1490,1498,1506,1514,1522,1530] ++ [1538,1546,1554,1562,1570,1578,1586,1594,1602,1610,1618,1626,1634,1642])) ++ (([1650,1658,1666,1674,1682,1690,1698,1706,1714,1722,1730,1738,1746] ++ [1754,1762,1770,1778,1786,1794,1802,1810,1826,1842,1858,1874,1890,1906]) ++ ([1922,1938,1954,1970,1986,2002,2018,2034,2050,2066,2082,2098,2114,2146] ++ [2178,2210,2242,2274,2306,2338,2402,2466,2530,2582,2710,2966,3350,5000]))))

theorem half0a10p14_grid : half0a10p14.grid 0 half0a10p14_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p14_due : half0a10p14.bill 0 half0a10p14_knots ≤ 181446442416497210132751839088286931680000000000000000 := Offer.from_tally (p:=half0a10p14) (a:=0) (xs:=half0a10p14_knots) Tally.half0a10p14_ready

theorem half0a10p14_verified :
    coeff 421120939902587066 ≤ debit half0a10p14.k.start (coeff half0a10p14.w) (coeff half0a10p14.W)
      (coeff half0a10p14.X) (coeff half0a10p14.Y) (coeff half0a10p14.m₁) (coeff half0a10p14.m₂)
      (coeff half0a10p14.V) (coeff half0a10p14.F) (coeff half0a10p14.D) :=
  Offer.by_slabs (p:=half0a10p14) (by decide +kernel) (by decide +kernel)
    half0a10p14_grid (by decide +kernel) half0a10p14_due (by decide +kernel)

theorem half0a10p14_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((337:ℝ)/1000) ((353:ℝ)/1000) ((coeff 421120939902587066)*(((353:ℝ)/1000)-(((337:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 421120939902587066)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p14_verified
  norm_num [half0a10p14,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p15 : Offer := ⟨.early,460000000000000000,900000000000000000,353000000000000000,369000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4281000000000000000⟩
def half0a10p15_knots : List ℕ := (((([64,128,192,224,256,288,320,352,368,384,400,416,432,448,464] ++ [480,488,500,516,532,548,564,580,596,612,620,628,637,653,669,685]) ++ ([701,717,733,749,765,781,797,813,829,837,845,853,861,869,877,885] ++ [893,901,909,917,925,933,941,949,957,965,973,981,989,995,1003,1010])) ++ (([1016,1022,1028,1034,1040,1046,1052,1059,1067,1075,1083,1087,1091,1095,1099] ++ [1103,1107,1111,1115,1119,1123,1127,1131,1135,1139,1143,1147,1151,1155,1159,1163]) ++ ([1167,1171,1175,1179,1183,1187,1191,1195,1199,1203,1207,1211,1216,1220,1224,1228] ++ [1232,1236,1240,1244,1248,1252,1256,1260,1264,1268,1272,1276,1280,1284,1288,1292]))) ++ ((([1296,1300,1304,1308,1312,1316,1320,1324,1328,1332,1336,1340,1344,1348,1352] ++ [1356,1360,1364,1368,1372,1376,1380,1384,1388,1392,1396,1400,1404,1408,1412,1416]) ++ ([1420,1424,1428,1432,1436,1440,1444,1448,1452,1456,1460,1464,1468,1476,1484,1492] ++ [1500,1508,1516,1524,1532,1540,1548,1556,1564,1572,1580,1588,1596,1604,1612,1620])) ++ (([1628,1636,1644,1652,1660,1668,1676,1684,1692,1700,1708,1716,1724,1732,1740] ++ [1748,1756,1764,1772,1780,1788,1796,1804,1812,1820,1828,1836,1844,1852,1860,1868]) ++ ([1876,1892,1908,1924,1940,1956,1972,1988,2004,2020,2036,2052,2068,2084,2100,2116] ++ [2132,2164,2196,2228,2260,2292,2324,2356,2388,2452,2516,2582,2710,2966,3350,5000]))))

theorem half0a10p15_grid : half0a10p15.grid 0 half0a10p15_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p15_due : half0a10p15.bill 0 half0a10p15_knots ≤ 202732503858762490351694076792384967626000000000000000 := Offer.from_tally (p:=half0a10p15) (a:=0) (xs:=half0a10p15_knots) Tally.half0a10p15_ready

theorem half0a10p15_verified :
    coeff 397050260031921253 ≤ debit half0a10p15.k.start (coeff half0a10p15.w) (coeff half0a10p15.W)
      (coeff half0a10p15.X) (coeff half0a10p15.Y) (coeff half0a10p15.m₁) (coeff half0a10p15.m₂)
      (coeff half0a10p15.V) (coeff half0a10p15.F) (coeff half0a10p15.D) :=
  Offer.by_slabs (p:=half0a10p15) (by decide +kernel) (by decide +kernel)
    half0a10p15_grid (by decide +kernel) half0a10p15_due (by decide +kernel)

theorem half0a10p15_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((353:ℝ)/1000) ((369:ℝ)/1000) ((coeff 397050260031921253)*(((369:ℝ)/1000)-(((353:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 397050260031921253)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p15_verified
  norm_num [half0a10p15,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p16 : Offer := ⟨.early,460000000000000000,900000000000000000,369000000000000000,385000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4265000000000000000⟩
def half0a10p16_knots : List ℕ := (((([64,128,192,224,256,288,320,336,352,368,384,400,416,432,448,464] ++ [480,488,500,516,532,548,564,580,596,604,612,620,628,636,652,668,684]) ++ ([700,716,732,748,764,780,796,804,812,820,828,836,844,852,860,868] ++ [876,884,892,900,908,916,924,932,940,948,956,964,972,980,988,996,1004])) ++ (([1012,1020,1028,1036,1044,1048,1052,1056,1060,1064,1068,1072,1076,1080,1084,1088] ++ [1092,1096,1100,1104,1108,1112,1116,1120,1124,1128,1132,1136,1140,1144,1148,1152,1156]) ++ ([1160,1164,1168,1172,1176,1180,1184,1188,1192,1196,1200,1204,1207,1211,1215,1219,1223] ++ [1227,1231,1235,1239,1243,1247,1251,1255,1259,1263,1267,1271,1275,1279,1283,1287,1291]))) ++ ((([1295,1299,1303,1307,1311,1315,1319,1323,1327,1331,1335,1339,1343,1347,1351,1355] ++ [1359,1363,1367,1371,1375,1379,1383,1387,1391,1395,1399,1403,1407,1411,1415,1419,1423]) ++ ([1427,1431,1435,1439,1443,1447,1451,1455,1459,1463,1467,1471,1475,1479,1483,1487] ++ [1491,1495,1499,1503,1511,1519,1527,1535,1543,1551,1559,1567,1575,1583,1591,1599,1607])) ++ (([1615,1623,1631,1639,1647,1655,1663,1671,1679,1687,1695,1703,1711,1719,1727,1735] ++ [1743,1751,1759,1767,1775,1783,1791,1799,1807,1815,1823,1831,1839,1847,1855,1863,1871]) ++ ([1879,1887,1903,1919,1935,1951,1967,1983,1999,2015,2031,2047,2063,2079,2095,2111,2127] ++ [2143,2159,2191,2223,2255,2287,2319,2351,2383,2447,2511,2574,2710,2838,2966,3350,5000]))))

theorem half0a10p16_grid : half0a10p16.grid 0 half0a10p16_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p16_due : half0a10p16.bill 0 half0a10p16_knots ≤ 227552096188254334040528997625934387800000000000000000 := Offer.from_tally (p:=half0a10p16) (a:=0) (xs:=half0a10p16_knots) Tally.half0a10p16_ready

theorem half0a10p16_verified :
    coeff 369446049274028876 ≤ debit half0a10p16.k.start (coeff half0a10p16.w) (coeff half0a10p16.W)
      (coeff half0a10p16.X) (coeff half0a10p16.Y) (coeff half0a10p16.m₁) (coeff half0a10p16.m₂)
      (coeff half0a10p16.V) (coeff half0a10p16.F) (coeff half0a10p16.D) :=
  Offer.by_slabs (p:=half0a10p16) (by decide +kernel) (by decide +kernel)
    half0a10p16_grid (by decide +kernel) half0a10p16_due (by decide +kernel)

theorem half0a10p16_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((369:ℝ)/1000) ((385:ℝ)/1000) ((coeff 369446049274028876)*(((385:ℝ)/1000)-(((369:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 369446049274028876)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p16_verified
  norm_num [half0a10p16,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p17 : Offer := ⟨.early,460000000000000000,900000000000000000,385000000000000000,401000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4249000000000000000⟩
def half0a10p17_knots : List ℕ := (((([64,128,192,224,256,288,320,336,352,368,384,400,416,432,448,464,480] ++ [488,500,516,532,548,564,580,596,604,612,620,628,640,656,672,688,704]) ++ ([720,736,752,768,776,784,792,800,808,816,824,832,840,848,856,864,872] ++ [880,888,896,904,912,920,928,936,944,952,960,968,976,984,992,1000,1008,1016])) ++ (([1020,1024,1028,1032,1036,1040,1044,1048,1052,1056,1060,1064,1068,1072,1076,1080,1084] ++ [1088,1092,1096,1100,1104,1108,1112,1116,1120,1124,1128,1132,1136,1140,1144,1148,1152]) ++ ([1156,1160,1164,1168,1172,1176,1180,1184,1188,1192,1196,1199,1201,1205,1209,1213,1217] ++ [1221,1225,1229,1233,1237,1241,1245,1249,1253,1257,1261,1265,1269,1273,1277,1281,1285,1289]))) ++ ((([1293,1297,1301,1305,1309,1313,1317,1321,1325,1329,1333,1337,1341,1345,1349,1353,1357] ++ [1361,1365,1369,1373,1377,1381,1385,1389,1393,1397,1401,1405,1409,1413,1417,1421,1425]) ++ ([1429,1433,1437,1441,1445,1449,1453,1457,1461,1465,1469,1473,1477,1481,1485,1489,1493] ++ [1497,1501,1505,1509,1513,1517,1521,1525,1533,1541,1549,1557,1565,1573,1581,1589,1597,1605])) ++ (([1613,1621,1629,1637,1645,1653,1661,1669,1677,1685,1693,1701,1709,1717,1725,1733,1741] ++ [1749,1757,1765,1773,1781,1789,1797,1805,1813,1821,1829,1837,1845,1853,1861,1869,1877]) ++ ([1885,1893,1901,1909,1925,1941,1957,1973,1989,2005,2021,2037,2053,2069,2085,2101,2117] ++ [2133,2149,2165,2197,2229,2261,2293,2325,2357,2389,2453,2517,2581,2710,2838,2966,3350,5000]))))

theorem half0a10p17_grid : half0a10p17.grid 0 half0a10p17_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p17_due : half0a10p17.bill 0 half0a10p17_knots ≤ 253926234241064579840901188523347367384000000000000000 := Offer.from_tally (p:=half0a10p17) (a:=0) (xs:=half0a10p17_knots) Tally.half0a10p17_ready

theorem half0a10p17_verified :
    coeff 340287292792818098 ≤ debit half0a10p17.k.start (coeff half0a10p17.w) (coeff half0a10p17.W)
      (coeff half0a10p17.X) (coeff half0a10p17.Y) (coeff half0a10p17.m₁) (coeff half0a10p17.m₂)
      (coeff half0a10p17.V) (coeff half0a10p17.F) (coeff half0a10p17.D) :=
  Offer.by_slabs (p:=half0a10p17) (by decide +kernel) (by decide +kernel)
    half0a10p17_grid (by decide +kernel) half0a10p17_due (by decide +kernel)

theorem half0a10p17_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((385:ℝ)/1000) ((401:ℝ)/1000) ((coeff 340287292792818098)*(((401:ℝ)/1000)-(((385:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 340287292792818098)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p17_verified
  norm_num [half0a10p17,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p18 : Offer := ⟨.early,460000000000000000,900000000000000000,401000000000000000,417000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4233000000000000000⟩
def half0a10p18_knots : List ℕ := (((([64,128,192,224,256,288,320,336,352,368,384,400,416,432,448,464,480] ++ [488,500,516,532,548,564,580,588,596,604,612,620,631,639,655,671,687,703]) ++ ([719,735,743,751,759,767,775,783,791,799,807,815,823,831,839,847,855,863] ++ [871,879,887,895,903,911,919,927,935,943,951,959,967,975,983,991,995,999])) ++ (([1003,1007,1011,1015,1019,1023,1027,1031,1035,1039,1043,1047,1051,1055,1059,1063,1067,1071] ++ [1075,1079,1083,1087,1091,1095,1099,1103,1107,1111,1115,1119,1123,1127,1131,1135,1139,1143]) ++ ([1147,1151,1155,1159,1163,1167,1171,1175,1179,1183,1187,1189,1192,1196,1200,1204,1208,1212] ++ [1216,1220,1224,1228,1232,1236,1240,1244,1248,1252,1256,1260,1264,1268,1272,1276,1280,1284]))) ++ ((([1288,1292,1296,1300,1304,1308,1312,1316,1320,1324,1328,1332,1336,1340,1344,1348,1352] ++ [1356,1360,1364,1368,1372,1376,1380,1384,1388,1392,1396,1400,1404,1408,1412,1416,1420,1424]) ++ ([1428,1432,1436,1440,1444,1448,1452,1456,1460,1464,1468,1472,1476,1480,1484,1488,1492,1496] ++ [1500,1504,1508,1512,1516,1520,1524,1528,1532,1536,1540,1544,1552,1560,1568,1576,1584,1592])) ++ (([1600,1608,1616,1624,1632,1640,1648,1656,1664,1672,1680,1688,1696,1704,1712,1720,1728,1736] ++ [1744,1752,1760,1768,1776,1784,1792,1800,1808,1816,1824,1832,1840,1848,1856,1864,1872,1880]) ++ ([1888,1896,1904,1912,1920,1928,1944,1960,1976,1992,2008,2024,2040,2056,2072,2088,2104,2120] ++ [2136,2152,2168,2184,2216,2248,2280,2312,2344,2376,2440,2504,2568,2678,2774,2966,3350,5000]))))

theorem half0a10p18_grid : half0a10p18.grid 0 half0a10p18_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p18_due : half0a10p18.bill 0 half0a10p18_knots ≤ 281593185609867174678908236819162438620000000000000000 := Offer.from_tally (p:=half0a10p18) (a:=0) (xs:=half0a10p18_knots) Tally.half0a10p18_ready

theorem half0a10p18_verified :
    coeff 309835722995614971 ≤ debit half0a10p18.k.start (coeff half0a10p18.w) (coeff half0a10p18.W)
      (coeff half0a10p18.X) (coeff half0a10p18.Y) (coeff half0a10p18.m₁) (coeff half0a10p18.m₂)
      (coeff half0a10p18.V) (coeff half0a10p18.F) (coeff half0a10p18.D) :=
  Offer.by_slabs (p:=half0a10p18) (by decide +kernel) (by decide +kernel)
    half0a10p18_grid (by decide +kernel) half0a10p18_due (by decide +kernel)

theorem half0a10p18_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((401:ℝ)/1000) ((417:ℝ)/1000) ((coeff 309835722995614971)*(((417:ℝ)/1000)-(((401:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 309835722995614971)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p18_verified
  norm_num [half0a10p18,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p19 : Offer := ⟨.early,460000000000000000,900000000000000000,417000000000000000,433000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4217000000000000000⟩
def half0a10p19_knots : List ℕ := (((([64,128,192,224,256,288,320,336,352,368,384,400,416,432,448,464,480,488] ++ [500,516,532,548,564,580,588,596,604,612,620,630,638,654,670,686,702,718,726]) ++ ([734,742,750,758,766,774,782,790,798,806,814,822,830,838,846,854,862,870] ++ [878,886,894,902,910,918,926,934,942,950,958,966,970,974,978,982,986,990,994])) ++ (([998,1002,1006,1010,1014,1018,1022,1026,1030,1034,1038,1042,1046,1050,1054,1058,1062,1066] ++ [1070,1074,1078,1082,1086,1090,1094,1098,1102,1106,1110,1114,1118,1122,1126,1130,1134,1138,1142]) ++ ([1146,1150,1154,1158,1162,1166,1170,1172,1174,1176,1178,1180,1182,1186,1190,1194,1198,1202] ++ [1206,1210,1214,1218,1222,1226,1230,1234,1238,1242,1246,1250,1254,1258,1262,1266,1270,1274,1278]))) ++ ((([1282,1286,1290,1294,1298,1302,1306,1310,1314,1318,1322,1326,1330,1334,1338,1342,1346,1350] ++ [1354,1358,1362,1366,1370,1374,1378,1382,1386,1390,1394,1398,1402,1406,1410,1414,1418,1422,1426]) ++ ([1430,1434,1438,1442,1446,1450,1454,1458,1462,1466,1470,1474,1478,1482,1486,1490,1494,1498] ++ [1502,1506,1510,1514,1518,1522,1526,1530,1534,1538,1542,1546,1550,1554,1558,1562,1566,1570,1578])) ++ (([1586,1594,1602,1610,1618,1626,1634,1642,1650,1658,1666,1674,1682,1690,1698,1706,1714,1722] ++ [1730,1738,1746,1754,1762,1770,1778,1786,1794,1802,1810,1818,1826,1834,1842,1850,1858,1866,1874]) ++ ([1882,1890,1898,1906,1914,1922,1930,1946,1962,1978,1994,2010,2026,2042,2058,2074,2090,2106,2122] ++ [2138,2154,2170,2186,2202,2234,2266,2298,2330,2362,2394,2458,2522,2586,2710,2838,2966,3350,5000]))))

theorem half0a10p19_grid : half0a10p19.grid 0 half0a10p19_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p19_due : half0a10p19.bill 0 half0a10p19_knots ≤ 310581296433825776707957846352942572020000000000000000 := Offer.from_tally (p:=half0a10p19) (a:=0) (xs:=half0a10p19_knots) Tally.half0a10p19_ready

theorem half0a10p19_verified :
    coeff 278062993743255836 ≤ debit half0a10p19.k.start (coeff half0a10p19.w) (coeff half0a10p19.W)
      (coeff half0a10p19.X) (coeff half0a10p19.Y) (coeff half0a10p19.m₁) (coeff half0a10p19.m₂)
      (coeff half0a10p19.V) (coeff half0a10p19.F) (coeff half0a10p19.D) :=
  Offer.by_slabs (p:=half0a10p19) (by decide +kernel) (by decide +kernel)
    half0a10p19_grid (by decide +kernel) half0a10p19_due (by decide +kernel)

theorem half0a10p19_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((417:ℝ)/1000) ((433:ℝ)/1000) ((coeff 278062993743255836)*(((433:ℝ)/1000)-(((417:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 278062993743255836)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p19_verified
  norm_num [half0a10p19,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def half0a10p20 : Offer := ⟨.early,460000000000000000,900000000000000000,433000000000000000,450000000000000000,280100421839364542,140315564645073032,85599501014563787,127969596893406830,4200000000000000000⟩
def half0a10p20_knots : List ℕ := (((([64,128,192,224,256,288,320,336,352,368,384,400,416,432,448,464,480,488,500] ++ [516,532,548,564,580,588,596,604,612,620,629,637,653,669,685,701,709,717,725]) ++ ([733,741,749,757,765,773,781,789,797,805,813,821,829,837,845,853,861,869,877] ++ [885,893,901,909,917,925,933,941,945,949,953,957,961,965,969,973,977,981,985,989])) ++ (([993,997,1001,1005,1009,1013,1017,1021,1025,1029,1033,1037,1041,1045,1049,1053,1057,1061,1065] ++ [1069,1073,1077,1081,1085,1089,1093,1097,1101,1105,1109,1113,1117,1121,1125,1129,1133,1137,1141]) ++ ([1145,1149,1151,1153,1155,1157,1159,1161,1163,1165,1167,1169,1171,1173,1177,1181,1185,1189,1193] ++ [1197,1201,1205,1209,1213,1217,1221,1225,1229,1233,1237,1241,1245,1249,1253,1257,1261,1265,1269,1273]))) ++ ((([1277,1281,1285,1289,1293,1297,1301,1305,1309,1313,1317,1321,1325,1329,1333,1337,1341,1345,1349] ++ [1353,1357,1361,1365,1369,1373,1377,1381,1385,1389,1393,1397,1401,1405,1409,1413,1417,1421,1425]) ++ ([1429,1433,1437,1441,1445,1449,1453,1457,1461,1465,1469,1473,1477,1481,1485,1489,1493,1497,1501] ++ [1505,1509,1513,1517,1521,1525,1529,1533,1537,1541,1545,1549,1553,1557,1561,1565,1569,1573,1577,1581])) ++ (([1585,1593,1601,1609,1617,1625,1633,1641,1649,1657,1665,1673,1681,1689,1697,1705,1713,1721,1729] ++ [1737,1745,1753,1761,1769,1777,1785,1793,1801,1809,1817,1825,1833,1841,1849,1857,1865,1873,1881]) ++ ([1889,1897,1905,1913,1921,1929,1937,1945,1961,1977,1993,2009,2025,2041,2057,2073,2089,2105,2121] ++ [2137,2153,2169,2185,2201,2217,2249,2281,2313,2345,2377,2409,2473,2537,2601,2710,2838,2966,3350,5000]))))

theorem half0a10p20_grid : half0a10p20.grid 0 half0a10p20_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)
theorem half0a10p20_due : half0a10p20.bill 0 half0a10p20_knots ≤ 342916473087146253200131518594388730274000000000000000 := Offer.from_tally (p:=half0a10p20) (a:=0) (xs:=half0a10p20_knots) Tally.half0a10p20_ready

theorem half0a10p20_verified :
    coeff 242769160009759793 ≤ debit half0a10p20.k.start (coeff half0a10p20.w) (coeff half0a10p20.W)
      (coeff half0a10p20.X) (coeff half0a10p20.Y) (coeff half0a10p20.m₁) (coeff half0a10p20.m₂)
      (coeff half0a10p20.V) (coeff half0a10p20.F) (coeff half0a10p20.D) :=
  Offer.by_slabs (p:=half0a10p20) (by decide +kernel) (by decide +kernel)
    half0a10p20_grid (by decide +kernel) half0a10p20_due (by decide +kernel)

theorem half0a10p20_leaf : AverageTree .early (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) ((433:ℝ)/1000) 0.45 ((coeff 242769160009759793)*(0.45-(((433:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 242769160009759793)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := half0a10p20_verified
  norm_num [half0a10p20,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block0a10_test :
    ∃ v w, AverageSegment .early 0 0.225 v ∧ AverageSegment .early 0.225 0.45 w ∧
      0.4934*0.45 ≤ v+w := by
  refine ⟨((((coeff 563128334480386963)*(((32:ℝ)/1000)-(0)))+(((coeff 570694274211640657)*(((64:ℝ)/1000)-(((32:ℝ)/1000))))+((coeff 576210135738362561)*(((96:ℝ)/1000)-(((64:ℝ)/1000))))))+((((coeff 579586519207489549)*(((128:ℝ)/1000)-(((96:ℝ)/1000))))+((coeff 580573315025894584)*(((160:ℝ)/1000)-(((128:ℝ)/1000)))))+(((coeff 578688727644382297)*(((192:ℝ)/1000)-(((160:ℝ)/1000))))+((coeff 573182642515319929)*(0.225-(((192:ℝ)/1000))))))),(((((coeff 527839192145744963)*(((241:ℝ)/1000)-(0.225)))+(((coeff 517375189335675483)*(((257:ℝ)/1000)-(((241:ℝ)/1000))))+((coeff 505697927470736054)*(((273:ℝ)/1000)-(((257:ℝ)/1000))))))+((((coeff 492636643555700865)*(((289:ℝ)/1000)-(((273:ℝ)/1000))))+((coeff 477864969461076076)*(((305:ℝ)/1000)-(((289:ℝ)/1000)))))+(((coeff 461246128429100738)*(((321:ℝ)/1000)-(((305:ℝ)/1000))))+((coeff 442366315870784559)*(((337:ℝ)/1000)-(((321:ℝ)/1000)))))))+((((coeff 421120939902587066)*(((353:ℝ)/1000)-(((337:ℝ)/1000))))+(((coeff 397050260031921253)*(((369:ℝ)/1000)-(((353:ℝ)/1000))))+((coeff 369446049274028876)*(((385:ℝ)/1000)-(((369:ℝ)/1000))))))+((((coeff 340287292792818098)*(((401:ℝ)/1000)-(((385:ℝ)/1000))))+((coeff 309835722995614971)*(((417:ℝ)/1000)-(((401:ℝ)/1000)))))+(((coeff 278062993743255836)*(((433:ℝ)/1000)-(((417:ℝ)/1000))))+((coeff 242769160009759793)*(0.45-(((433:ℝ)/1000)))))))),⟨_,_,_,_,?_,?_,?_,?_,half225_source,(AverageTree.join (AverageTree.join half0a10p0_leaf (AverageTree.join half0a10p1_leaf half0a10p2_leaf)) (AverageTree.join (AverageTree.join half0a10p3_leaf half0a10p4_leaf) (AverageTree.join half0a10p5_leaf half0a10p6_leaf)))⟩,
    ⟨_,_,_,_,?_,?_,?_,?_,block0a10_source,(AverageTree.join (AverageTree.join (AverageTree.join half0a10p7_leaf (AverageTree.join half0a10p8_leaf half0a10p9_leaf)) (AverageTree.join (AverageTree.join half0a10p10_leaf half0a10p11_leaf) (AverageTree.join half0a10p12_leaf half0a10p13_leaf))) (AverageTree.join (AverageTree.join half0a10p14_leaf (AverageTree.join half0a10p15_leaf half0a10p16_leaf)) (AverageTree.join (AverageTree.join half0a10p17_leaf half0a10p18_leaf) (AverageTree.join half0a10p19_leaf half0a10p20_leaf))))⟩,?_⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/- Source module: CP66JointRows -/
@[expose] public section

-- V14StableNumericClosure.lean
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false

theorem all_numeric_rows : Tables classical := by
  intro k i hi j hj
  cases k with
  | early =>
    refine ⟨?_,
      ((block1a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block2a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block3a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block4a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block5a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block6a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num))⟩
    obtain ⟨v,w,hv,hw,he⟩ := block0a10_test
    exact ⟨v+w,.add (hv.sound rfl hi hj) (hw.sound rfl hi hj),he⟩
  | middle => exact (Adaptive.sound (p:=classical) (k:=.middle) ⟨block0a13_test,block1a13_test,block2a13_test,block3a13_test,block4a13_test,block5a13_test,block6a13_test⟩ rfl).corners hi hj
  | late => exact (Adaptive.sound (p:=classical) (k:=.late) ⟨block0a20_test,block1a20_test,block2a20_test,block3a20_test,block4a20_test,block5a20_test,block6a20_test⟩ rfl).corners hi hj

theorem later_from_passage {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) : LaterOnly classical T :=
  later_from_tables ht h all_numeric_rows

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/- Source module: Main95Slope_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Outer.Ranking
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q : ℝ}

/-- The three regimes of interval tests are discharged by the integer tables. -/
theorem slopes95 (hpast : ∀ V ∈ classical.canonical, Passage classical V) :
    ∀ V ∈ classical.canonical, LaterOnly classical V :=
  fun V hv => later_from_passage hv (hpast V hv)

theorem offset_after_central95 (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    let e := p-(μ T a p+μ T p q)/2
    ∃ C ∈ creditRange classical a p p, ∃ D ∈ creditRange classical p q p,
      |0.08*g*e-(paidMean T p q-paidMean T a p+C-D)| < 0.000118 :=
  offset_after_central ht hpast (slopes95 hpast) hw ha hp hq hn hm


theorem small_gap_barrier95 (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hg : μ T p q - μ T a p ∈ Icc (4.2:ℝ) 4.202) :
    p^2 - (max a 0)^2 < 73.9665 :=
  small_gap_barrier ht hpast (slopes95 hpast) hw ha hp hq hn hm hg

theorem exclude_rectangle95 {A P : ℝ} (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (hw : p ≤ 34.5) (hA : a ≤ A) (hP : P ≤ p) (h0 : 0 ≤ P)
    (hb : 73.9665 ≤ P^2 - (max A 0)^2)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    μ T p q - μ T a p ∉ Icc (4.2:ℝ) 4.202 :=
  exclude_rectangle ht hpast (slopes95 hpast) hw hA hP h0 hb ha hp hq hn hm

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

/- Source module: Main103Unified_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Geo.OuterTrial.FineGate.Force.Curved.Screen
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ} {a b r : ℝ}

theorem all_exteriors103 (ht : T ∈ classical.canonical) :
    FirstExterior T (R (classical.fit T)) := by
  have hk : classical.k = 0.2 := by norm_num [classical]
  have hσ : classical.σ = 5 := by norm_num [classical]
  exact first_from_charges ht hσ hk (E5.located ht hk hσ).1 (canonical_main T ht)
    (P1B94.linked_entire hσ) (verified_first_rising ht hσ hk)

theorem all_passages103 : ∀ T ∈ classical.canonical, Passage classical T := by
  intro T ht
  obtain ⟨x,a,b,_,l,r,hx,hj,e,_⟩ := (canonical_main T ht).2.2
  obtain ⟨entered,_,_⟩ := first_identified hx hj e (all_exteriors103 ht)
  exact passage95_of_entry ht (anchor95_of_junction hx hj e) entered
    (fun _ _ hi ha => complete_step ht hi ha)

theorem both_tails103 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    TailCount96 S ∧ TailCount96 (Remote.flipLaw S) :=
  both_counts96 ha ho all_passages103


end Wits.Gaussian.V14.Staircase.Central77
end
set_option pp.fullNames true
end

/- Source module: Main132Cover_T -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Outer.Ranking
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 41000
set_option Elab.async false

theorem later132 : ∀ V ∈ classical.canonical, LaterOnly classical V :=
  slopes95 all_passages103

theorem covered132 : Actual (fun y => ∃ d : Mark, d.tracks y ∧ reduced106 d) :=
  covered106 all_passages103 later132



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
set_option pp.fullNames true
end
