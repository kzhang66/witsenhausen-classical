/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
public import Init
import WitsBenchmark.V14Names
public import WitsBenchmark.V14CP93RowTwo
public import WitsBenchmark.PracPocketRaw_M

public import WitsBenchmark.Main89Reach_T

public import WitsBenchmark.PracInSlope246

public import WitsBenchmark.PracInStop














/- Source module: BWEntryHigh_T -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Sharp
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
theorem rise30_12 : valid chart ⟨5000,1100,30,39⟩ ⟨291,243,193⟩ 12 4190 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_12 : valid chart ⟨5000,1100,39,44⟩ ⟨291,243,193⟩ 12 4400 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise30_13 : valid chart ⟨5000,1100,30,39⟩ ⟨290,587,0⟩ 13 4071 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_13 : valid chart ⟨5000,1100,39,44⟩ ⟨290,587,0⟩ 13 4280 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise30_14 : valid chart ⟨5000,1100,30,39⟩ ⟨314,291,131⟩ 14 4006 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_14 : valid chart ⟨5000,1100,39,44⟩ ⟨314,291,131⟩ 14 4232 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_15 : valid chart ⟨5000,1100,39,44⟩ ⟨324,311,99⟩ 15 4144 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

theorem rise39_16 : valid chart ⟨5000,1100,39,44⟩ ⟨333,338,63⟩ 16 4051 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg12) (W:=BW.Width.W1100) (A:=BW.Width.g12) BW.Width.Hg12_ok BW.Width.W1100_ok (by decide +kernel)

end Wits.Gaussian.Local.Low.Incoming.Sharp
end

/- Source module: CP91First -/
@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low Trace Packet PacketEstimate
open Adjacent.Continuation Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a b x l r : ℝ}

theorem energy_separation {q D V d : ℝ}
    (hd : d ∈ Ioo (0:ℝ) 5.25)
    (hgap : 5.25 < q+D) (hpos : 0 < D)
    (hl : 0.03832*q^2 ≤ V+0.04*D^2)
    (hv : V ≤ 0.03832*(5.25-d)^2-0.04*d^2) :
    d < D := by
  by_contra! hc
  have hq : 5.25-d < q := by linarith only [hgap,hc]
  have hq' : (5.25-d)^2 < q^2 :=
    pow_lt_pow_left₀ hq (sub_nonneg.mpr hd.2.le) (by decide)
  have hD : D^2 ≤ d^2 := pow_le_pow_left₀ hpos.le hc _
  linarith only [hl,hv,hq',hD]

theorem full_displacement {q D V : ℝ} (ht : Saving.EntryTests a q D V)
    (hpos : 0 < D) (hcap : q+D < 8.15) (hn : 0 ≤ V)
    (hl : 0.03832*q^2 ≤ V+0.04*D^2) (hu : V+0.04*D^2 ≤ 0.16+0.04*q^2) :
    D ∈ Ioo (2.0116:ℝ) 4.3204 ∧
    (7.463 ≤ a ∨ 10.702 ≤ a+q → 2.0604 < D ∧ V < 0.22) := by
  obtain ⟨hs,hq,hv,hf⟩ := ht
  have hd := energy_separation (d:=2.0116) (by constructor <;> norm_num) hs hpos hl
    (by linarith only [hv])
  obtain ⟨_,hD,_⟩ := Saving.opening hq hs hcap hv hl hpos (Saving.distance_cap hn hu)
  refine ⟨⟨hd,by linarith only [hD]⟩,?_⟩
  intro ha
  have hw := hf (by rcases ha with h|h <;> linarith only [h,hd,hs])
  exact ⟨energy_separation (by constructor <;> norm_num) hs hpos hl
    (by linarith only [hw]),hw⟩

theorem displacement_at_first (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r)
    (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hc : Saving.EntryTests a (r-a) (T r-r) (R (p.fit T) (T r))) :
    T r-r ∈ Ioo (2.0116:ℝ) 4.3204 ∧
    (7.463 ≤ a ∨ 10.702 ≤ r → 2.0604 < T r-r ∧ R (p.fit T) (T r) < 0.22) := by
  have hK : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨_,hl,hu,_⟩ := Saving.first_input ht hK hj he hr hs
  have hh := full_displacement hc he.positive (by linarith only [he.displacement.2])
    (R_nn _ _) hl hu
  rw [show a+(r-a) = r by ring] at hh
  exact hh


/-- Four restricted rising-derivative bands suffice at the actual first cut. -/
def FirstRising (T f : ℝ → ℝ) : Prop :=
  ∀ r ∈ Ioo (6.45:ℝ) 15.372, T r-r ∈ Ioo (2.0116:ℝ) 4.3204 →
    f (T r) < 0.24 → 5.075 < T r-leftSignal T r →
      Incoming.Rising f r (T r) 0.39438 0.483

theorem join_from_first_rising (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hj : Junction (R (p.fit T)) x a l) (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hc : Saving.EntryTests a (r-a) (T r-r) (R (p.fit T) (T r)))
    (hy : FirstRising T (R (p.fit T))) :
    Saving.JoinOne T (R (p.fit T)) r := by
  have h2 : p.k^2=0.04 := by rw [hk];norm_num
  obtain ⟨hd,_⟩ := displacement_at_first ht hk hj he hr hs hc
  obtain ⟨_,hl,hu,hw,_⟩ := Saving.first_input ht h2 hj he hr hs
  obtain ⟨h₁,h₂,_,_⟩ := Saving.entry_shape he.start.1 he.positive he.displacement.2 hl hu
    (R_nn _ _) hw hc
  intro _ _ hv _
  exact Incoming.rising_join ht h2 (by linarith only [hd.1]) (by linarith only [hv]) trace_rows.1
    (hy r ⟨h₁,by linarith only [he.start.2,he.distance.2]⟩ hd hc.2.2.1 h₂)

theorem locations_from_packet {f : ℝ → ℝ} (hl : Location.Located f)
    (hc : MainAndOuter f T) : Locations f := by
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_⟩ := hc.2.2
  refine ⟨⟨x,a,hj.pair,(abs_le.mp hx).2,he.start⟩,?_,?_⟩
  · exact fun b a hn hb ha => hl.near b a hn ⟨hb,ha⟩
  intro b z hn
  obtain ⟨h₁,h₂,h₃,_⟩ := hl.outside b z hn
  exact ⟨h₁,h₂,h₃⟩

structure FirstResult (T f : ℝ → ℝ) (a b r : ℝ) : Prop where
  switch : Switch T f a (r-a) b
  first : First T f a (r-a) b
  profile : IncomingData T f r b
  table : IncomingTable T f r b
  enters : Saving.Entered f T a b r
  offset : T r-r ∈ Ioo (2.0116:ℝ) 4.3204
  extent : b-r ∈ Ioo (2.0116:ℝ) 4.765402

theorem arrival_of_rising (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hm : Locations (R (p.fit T)))
    (hy : FirstRising T (R (p.fit T)))
    (hj : Junction (R (p.fit T)) x a l) (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hc : Saving.EntryTests a (r-a) (T r-r) (R (p.fit T) (T r))) :
    FirstResult T (R (p.fit T)) a b r := by
  have h2 : p.k^2=0.04 := by rw [hk];norm_num
  have hb : b ∈ Ioo (10.134:ℝ) 19.70 :=
    ⟨OuterTrial.successor_above hm he,by linarith only [he.start.2,he.spacing.2]⟩
  have hv : b < 12.92 → R (p.fit T) b < 0.22 := by
    intro h
    apply (hn.vertex b he.incoming.next.2.1).2.2
    rw [abs_of_pos (by linarith only [hb.1] : 0 < b)]
    exact h.le
  have hen := Saving.arrival ht h2 hj he hr hs hv hc (join_from_first_rising ht hk hj he hr hs hc hy)
  have hi := base_step hen hb.1 hb.2
  obtain ⟨hchart,hout⟩ := first_charts ht h2 hj hr he
  obtain ⟨hd,_⟩ := displacement_at_first ht hk hj he hr hs hc
  have hl : a+(r-a)=r := by ring
  refine ⟨?_,?_,hi,incoming_table ht h2 hi,hen,hd,?_⟩
  · refine ⟨he.incoming.next,?_,?_,?_,hi.risk,?_,hout⟩
    · rw [hl]
      exact ⟨by linarith only [he.distance.1],by linarith only [hd.1,hi.offset.1]⟩
    · rw [hl]
      exact he.unique
    · rw [hl]
      exact trace_pair ht h2 he.two
    intro h'
    linarith only [hb.2,h']
  · simp only [First,hl]
    exact ⟨hen.1,hen.2.1,hen.2.2.1,hen.2.2.2.1,hb,l,by linarith only [hj.right.1],hchart⟩
  exact ⟨by linarith only [hd.1,hi.offset.1],by linarith only [hd.2,hen.2.2.2.2.1]⟩

/-- The charge table and the derivative bands are independent inputs.  All
11963 exceptional rows use the existing residual test. -/
theorem first_from_charges (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hcore : MainAndOuter (R (p.fit T)) T)
    (h₀ : Opening.Entire p) (hy : FirstRising T (R (p.fit T))) :
    FirstExterior T (R (p.fit T)) := by
  have hm := locations_from_packet hn hcore
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_,hr,hs⟩ := hcore.2.2
  have hmin : ∀ y, Center (R (p.fit T)) y → 4 < y → a ≤ y :=
    fun _ hy hw => hj.pair.2.2.2 _ hy ((abs_le.mp hx).2.trans_lt hw)
  have h : FirstResult T (R (p.fit T)) a b r := by
    have h2 : p.k^2=0.04 := by rw [hk];norm_num
    obtain ⟨i,j,t,k,c,cs⟩ := Saving.select_cell ht h2 hj he hr hs hm hn
    apply arrival_of_rising ht hk hn hm hy hj he hr hs
    apply Saving.entry_test c
    intro hs'
    obtain ⟨n,hN,hm'⟩ := Opening.direct_test ht hp hk hj he hr hs h₀ i j t k c cs hs'
    exact Saving.Front.residual_test ht hp h2 he hr hj.cut.2 n hN hm'
  refine ⟨a,he.start,hj.pair.2.1,hmin,(r-a,b),⟨h.switch,h.first,?_⟩,?_⟩
  · change IncomingData _ _ (a+(r-a)) b ∧ IncomingTable _ _ (a+(r-a)) b ∧
      T (a+(r-a))-(a+(r-a)) ∈ Ioo (2.0116:ℝ) 4.3204 ∧
      b-(a+(r-a)) ∈ Ioo (2.0116:ℝ) 4.765402
    rw [show a+(r-a)=r by ring]
    exact ⟨h.profile,h.table,h.offset,h.extent⟩
  rintro ⟨q,c⟩ ⟨hsw,_⟩
  obtain ⟨h₁,h₂⟩ := switch_unique hsw h.switch
  exact Prod.ext h₂ h₁


open OuterTrial.FineGate.Force.Curved.Screen

def NextRising (T f : ℝ → ℝ) : Prop :=
  ∀ r ∈ Icc (12.4:ℝ) 72, T r-r ∈ Icc (1.5:ℝ) 6.1 →
    f (T r) ≤ 0.24 → 4.2 ≤ T r-leftSignal T r →
      Incoming.Rising f r (T r) 0.50850 0.396

theorem start_from_rising (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hx : LocalRows p)
    (hy : NextRising T (R (p.fit T))) : LocalStart T (R (p.fit T)) := by
  apply start_of_local_rows ht hp hk hn hx
  intro r hr hd hv hj
  exact Incoming.rising_join ht (by rw [hk];norm_num) (by linarith only [hd.1])
    (by linarith only [hv]) trace_rows.2.1 (hy r hr hd hv hj)

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
end

open Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
end

/- Source module: BWEntry25_T -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
theorem knot25_0 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-463,258,833⟩ 0 5416 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_1 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-307,216,736⟩ 1 5318 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_2 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-270,216,736⟩ 2 5188 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_3 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-235,216,736⟩ 3 5057 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_4 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-202,216,736⟩ 4 4928 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_5 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-172,216,736⟩ 5 4804 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_6 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-142,216,736⟩ 6 4675 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_7 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-115,216,736⟩ 7 4552 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_8 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-90,216,736⟩ 8 4427 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_9 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-66,216,736⟩ 9 4301 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_10 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-44,216,736⟩ 10 4175 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot25_11 : valid [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ ⟨-23,216,736⟩ 11 4049 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg25) (W:=BW.Width.W1100) (A:=BW.Width.g25) BW.Width.Hg25_ok BW.Width.W1100_ok (by decide +kernel)

end Wits.Gaussian.Local.Low.Incoming

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section

theorem path25 : Route [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] ⟨5000,1100,25,30⟩ 39438 11 ⟨-23,216,736⟩ 4049 104315 := by
  have h0 := start_run (q:=39438) knot25_0 (by decide +kernel)
  have h1 := move_run h0 knot25_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot25_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot25_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot25_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot25_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot25_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot25_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot25_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot25_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot25_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 knot25_11 (by decide +kernel) (by decide +kernel)
  exact h11

theorem slope25 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (6.4:ℝ) 72) (hd : T r-r ∈ Icc (2.5:ℝ) 3.0)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 5 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.39438 0.483 := by
  have ha := use_heights _ (Rise.physical25 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes25.map Rise.Attempt.c = [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102] := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨5000,1100,25,30⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨5000,1100,25,30⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨5000,1100,25,30⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.39438:ℝ) = hurdle 39438 by norm_num [hurdle]]
  exact finish_run path25 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming
end

/- Source module: BWEntry30 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Sharp
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false

open MeasureTheory ProbabilityTheory Set
open Parameters Trace
noncomputable section

theorem quad_mono (a b : ℤ) {x y : ℤ} (hx : 0 ≤ x) (hy : x ≤ y) :
    quad a b y ≤ quad a b x := by
  by_cases h : 0 < a ∧ b < 0 ∧ -b*10000 ≤ 2*a*x
  · have hl : 0 < a ∧ b < 0 ∧ -b*10000 ≤ 2*a*y :=
      ⟨h.1,h.2.1,h.2.2.trans (mul_le_mul_of_nonneg_left hy (by have := h.1; positivity))⟩
    rw [quad,if_pos hl,quad,if_pos h]
  conv_rhs => rw [quad,if_neg h]
  apply le_min
  · have h0 := Incoming.minimum (N:=a) (M:=b) (J₀:=y) (v:=0)
      ⟨le_rfl,by exact_mod_cast (hx.trans hy)⟩
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at h0
    exact_mod_cast h0
  have h0 := Incoming.minimum (N:=a) (M:=b) (J₀:=y) (v:=x)
    ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  rw [mul_right_comm (b:ℝ) 10000] at h0
  exact_mod_cast h0

def old : List ℤ := [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102]

theorem lead_better (i : ℤ) :
    0 ≤ lead chart i ∧ lead chart i ≤ lead old i := by
  have h : (List.range 129).all (fun n =>
      decide (0 ≤ chart[n]?.getD 0 ∧ chart[n]?.getD 0 ≤ old[n]?.getD 0)) = true :=
    by decide +kernel
  unfold lead
  split
  next hi => exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr (by omega)))
  omega

theorem knots_better (b : Region) (c : Tune) (i j a z : ℤ) :
    knotCost b c i j a (lead old i) z ≤ knotCost b c i j a (lead chart i) z := by
  have hs := lead_better i
  unfold knotCost
  exact min_le_min (quad_mono _ _ hs.1 hs.2) le_rfl

theorem costs_better (b : Region) (c : Tune) (j : ℕ) (l : List ℕ) :
    (l.map (area old b c j)).sum ≤ (l.map (area chart b c j)).sum := by
  induction l with
  | nil => exact le_rfl
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (add_le_add (knots_better ..) (knots_better ..)) ih

theorem raise {a d : ℤ} {c : Tune} {j : ℕ} {v w : ℤ}
    (h : valid old ⟨5000,1100,25,30⟩ c j v = true)
    (hr : (w-v)*800 ≤ 64*(min (a*c.eta) (d*c.eta)-min (25*c.eta) (30*c.eta))) :
    valid chart ⟨5000,1100,a,d⟩ c j w = true := by
  have ht : 0 ≤ total := by decide +kernel
  have hs : regionSum old ⟨5000,1100,25,30⟩ c j 560 ≤
      regionSum chart ⟨5000,1100,a,d⟩ c j 560 := costs_better ⟨5000,1100,25,30⟩ c j _
  obtain ⟨h1,h2,h3,h4,h5⟩ := of_decide_eq_true h
  apply decide_eq_true
  refine ⟨h1,h2,h3,h4,?_⟩
  change (v + 1 - 10000)*800*total ≤ 100000*regionSum old ⟨5000,1100,25,30⟩ c j 560 +
    64*min (25*c.eta) (30*c.eta)*total at h5
  change (w + 1 - 10000)*800*total ≤ 100000*regionSum chart ⟨5000,1100,a,d⟩ c j 560 +
    64*min (a*c.eta) (d*c.eta)*total
  linarith only [hs,h5,mul_le_mul_of_nonneg_right hr ht]

end
end Wits.Gaussian.Local.Low.Incoming.Sharp

namespace Wits.Gaussian.Local.Low.Incoming.Sharp
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false

open MeasureTheory ProbabilityTheory Set
open Parameters Trace
noncomputable section

theorem rise30_0 : valid chart ⟨5000,1100,30,39⟩ ⟨-463,258,833⟩ 0 5082 = true :=
  raise knot25_0 (by decide +kernel)

theorem rise30_1 : valid chart ⟨5000,1100,30,39⟩ ⟨-307,216,736⟩ 1 5096 = true :=
  raise knot25_1 (by decide +kernel)

theorem rise30_2 : valid chart ⟨5000,1100,30,39⟩ ⟨-270,216,736⟩ 2 4993 = true :=
  raise knot25_2 (by decide +kernel)

theorem rise30_3 : valid chart ⟨5000,1100,30,39⟩ ⟨-235,216,736⟩ 3 4887 = true :=
  raise knot25_3 (by decide +kernel)

theorem rise30_4 : valid chart ⟨5000,1100,30,39⟩ ⟨-202,216,736⟩ 4 4782 = true :=
  raise knot25_4 (by decide +kernel)

theorem rise30_5 : valid chart ⟨5000,1100,30,39⟩ ⟨-172,216,736⟩ 5 4680 = true :=
  raise knot25_5 (by decide +kernel)

theorem rise30_6 : valid chart ⟨5000,1100,30,39⟩ ⟨-142,216,736⟩ 6 4572 = true :=
  raise knot25_6 (by decide +kernel)

theorem rise30_7 : valid chart ⟨5000,1100,30,39⟩ ⟨-115,216,736⟩ 7 4469 = true :=
  raise knot25_7 (by decide +kernel)

theorem rise30_8 : valid chart ⟨5000,1100,30,39⟩ ⟨-90,216,736⟩ 8 4362 = true :=
  raise knot25_8 (by decide +kernel)

theorem rise30_9 : valid chart ⟨5000,1100,30,39⟩ ⟨-66,216,736⟩ 9 4253 = true :=
  raise knot25_9 (by decide +kernel)

theorem rise30_10 : valid chart ⟨5000,1100,30,39⟩ ⟨-44,216,736⟩ 10 4143 = true :=
  raise knot25_10 (by decide +kernel)

theorem rise30_11 : valid chart ⟨5000,1100,30,39⟩ ⟨-23,216,736⟩ 11 4032 = true :=
  raise knot25_11 (by decide +kernel)

theorem path30 : Route chart ⟨5000,1100,30,39⟩ 39438 14 ⟨314,291,131⟩ 4006 126148 := by
  have h0 := start_run (q:=39438) rise30_0 (by decide +kernel)
  have h1 := move_run h0 rise30_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 rise30_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 rise30_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 rise30_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 rise30_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 rise30_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 rise30_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 rise30_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 rise30_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 rise30_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 rise30_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 rise30_12 (by decide +kernel) (by decide +kernel)
  have h13 := move_run h12 rise30_13 (by decide +kernel) (by decide +kernel)
  have h14 := move_run h13 rise30_14 (by decide +kernel) (by decide +kernel)
  exact h14

theorem slope30 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (6.4:ℝ) 72) (hd : T r-r ∈ Icc (3.0:ℝ) 3.9)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 5 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.39438 0.483 := by
  have ha := use_heights _ (Rise.physical30 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes30.map Rise.Attempt.c = chart := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨5000,1100,30,39⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨5000,1100,30,39⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨5000,1100,30,39⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.39438:ℝ) = hurdle 39438 by norm_num [hurdle]]
  exact finish_run path30 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

theorem rise39_0 : valid chart ⟨5000,1100,39,44⟩ ⟨-463,258,833⟩ 0 4897 = true :=
  raise knot25_0 (by decide +kernel)

theorem rise39_1 : valid chart ⟨5000,1100,39,44⟩ ⟨-307,216,736⟩ 1 4974 = true :=
  raise knot25_1 (by decide +kernel)

theorem rise39_2 : valid chart ⟨5000,1100,39,44⟩ ⟨-270,216,736⟩ 2 4885 = true :=
  raise knot25_2 (by decide +kernel)

theorem rise39_3 : valid chart ⟨5000,1100,39,44⟩ ⟨-235,216,736⟩ 3 4793 = true :=
  raise knot25_3 (by decide +kernel)

theorem rise39_4 : valid chart ⟨5000,1100,39,44⟩ ⟨-202,216,736⟩ 4 4701 = true :=
  raise knot25_4 (by decide +kernel)

theorem rise39_5 : valid chart ⟨5000,1100,39,44⟩ ⟨-172,216,736⟩ 5 4611 = true :=
  raise knot25_5 (by decide +kernel)

theorem rise39_6 : valid chart ⟨5000,1100,39,44⟩ ⟨-142,216,736⟩ 6 4515 = true :=
  raise knot25_6 (by decide +kernel)

theorem rise39_7 : valid chart ⟨5000,1100,39,44⟩ ⟨-115,216,736⟩ 7 4423 = true :=
  raise knot25_7 (by decide +kernel)

theorem rise39_8 : valid chart ⟨5000,1100,39,44⟩ ⟨-90,216,736⟩ 8 4326 = true :=
  raise knot25_8 (by decide +kernel)

theorem rise39_9 : valid chart ⟨5000,1100,39,44⟩ ⟨-66,216,736⟩ 9 4227 = true :=
  raise knot25_9 (by decide +kernel)

theorem rise39_10 : valid chart ⟨5000,1100,39,44⟩ ⟨-44,216,736⟩ 10 4125 = true :=
  raise knot25_10 (by decide +kernel)

theorem rise39_11 : valid chart ⟨5000,1100,39,44⟩ ⟨-23,216,736⟩ 11 4023 = true :=
  raise knot25_11 (by decide +kernel)

theorem path39 : Route chart ⟨5000,1100,39,44⟩ 39438 16 ⟨333,338,63⟩ 4051 142266 := by
  have h0 := start_run (q:=39438) rise39_0 (by decide +kernel)
  have h1 := move_run h0 rise39_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 rise39_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 rise39_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 rise39_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 rise39_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 rise39_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 rise39_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 rise39_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 rise39_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 rise39_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 rise39_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 rise39_12 (by decide +kernel) (by decide +kernel)
  have h13 := move_run h12 rise39_13 (by decide +kernel) (by decide +kernel)
  have h14 := move_run h13 rise39_14 (by decide +kernel) (by decide +kernel)
  have h15 := move_run h14 rise39_15 (by decide +kernel) (by decide +kernel)
  have h16 := move_run h15 rise39_16 (by decide +kernel) (by decide +kernel)
  exact h16

theorem slope39 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (6.4:ℝ) 72) (hd : T r-r ∈ Icc (3.9:ℝ) 4.4)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 5 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.39438 0.483 := by
  have ha := use_heights _ (Rise.physical30 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes30.map Rise.Attempt.c = chart := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨5000,1100,39,44⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨5000,1100,39,44⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨5000,1100,39,44⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.39438:ℝ) = hurdle 39438 by norm_num [hurdle]]
  exact finish_run path39 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Sharp
end

/- Source module: BWEntry20 -/
@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Fast20
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section

theorem knot20_0 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-463,258,833⟩ 0 5386 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_1 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-420,258,833⟩ 1 5240 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_2 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-378,258,833⟩ 2 5086 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_3 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-339,258,833⟩ 3 4938 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_4 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-302,258,833⟩ 4 4788 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_5 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-267,258,833⟩ 5 4638 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_6 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-233,258,833⟩ 6 4485 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_7 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-202,258,833⟩ 7 4339 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_8 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-173,258,833⟩ 8 4192 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_9 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-145,258,833⟩ 9 4043 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem path20 : Route chart20 ⟨5000,1100,20,25⟩ 39438 9 ⟨-145,258,833⟩ 4043 84841 := by
  have h0 := start_run (q:=39438) knot20_0 (by decide +kernel)
  have h1 := move_run h0 knot20_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot20_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot20_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot20_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot20_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot20_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot20_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot20_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot20_9 (by decide +kernel) (by decide +kernel)
  exact h9

theorem slope20 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (6.4:ℝ) 72) (hd : T r-r ∈ Icc (2.0:ℝ) 2.5)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 5 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.39438 0.483 := by
  have ha := use_heights _ (Rise.physical20 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes20.map Rise.Attempt.c = chart20 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨5000,1100,20,25⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨5000,1100,20,25⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨5000,1100,20,25⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.39438:ℝ) = hurdle 39438 by norm_num [hurdle]]
  exact finish_run path20 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end

end Wits.Gaussian.Local.Low.Incoming.Fast20
end

/- Source module: CP94FirstRising -/
@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low Trace Packet PacketEstimate
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}

theorem verified_first_rising (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2) :
    FirstRising T (R (p.fit T)) := by
  have h2 : p.k^2=0.04 := by rw [hk];norm_num
  intro r hr hd hv hj
  have hR : r ∈ Icc (6.4:ℝ) 72 :=
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have hJ : 5 ≤ T r-leftSignal T r := by linarith only [hj]
  rcases le_or_gt (T r-r) 2.5 with h|h
  · exact Incoming.Fast20.slope20 ht hp h2 hR ⟨by linarith only [hd.1],h⟩ hv.le hJ
  rcases le_or_gt (T r-r) 3.0 with h'|h'
  · exact Incoming.slope25 ht hp h2 hR ⟨h.le,h'⟩ hv.le hJ
  rcases le_or_gt (T r-r) 3.9 with h''|h''
  · exact Incoming.Sharp.slope30 ht hp h2 hR ⟨h'.le,h''⟩ hv.le hJ
  exact Incoming.Sharp.slope39 ht hp h2 hR ⟨h''.le,by linarith only [hd.2]⟩ hv.le hJ

theorem first_from_table (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hcore : MainAndOuter (R (p.fit T)) T)
    (h₀ : Opening.Entire p) : FirstExterior T (R (p.fit T)) :=
  first_from_charges ht hp hk hn hcore h₀ (verified_first_rising ht hp hk)

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
end

open Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
end
