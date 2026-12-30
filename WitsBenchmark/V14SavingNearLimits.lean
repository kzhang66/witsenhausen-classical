/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
public import Wits.Benchmark
public import Wits.BoxConclusions
public import Wits.CentralMean
public import Wits.TracePosterior
public import Wits.V11SwapAverage
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBoundCalc
public import WitsBenchmark.PracTraceLength
public import WitsBenchmark.PracVol
public import WitsBenchmark.V14PacketCentral_T
public import WitsBenchmark.V14PacketJoin


public import WitsBenchmark.PracInStop

/- Source module: V14SavingEnergy -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem dot_bound (x y z t : ℝ) (h : z^2+t^2=1) :
    x*z+y*t ≤ Real.sqrt (x^2+y^2) := by
  by_cases hn : x*z+y*t ≤ 0
  · exact hn.trans (Real.sqrt_nonneg _)
  apply (Real.le_sqrt (by linarith) (by positivity)).2
  linarith only [sq_nonneg (x*t-y*z),congrArg (fun a => a*(x^2+y^2)) h]

theorem switch_energy (hf : Forced f) (ho : Wits.Opt 0.04 f r u)
    (hb : Center f b) (hu : u ∈ basin f b) (hw : u < b) :
    b-u < reach ∧
    0.35-Real.sqrt ((0.35-f u)^2+(0.08*(u-r)/freq)^2) ≤ f b ∧
    (0.35-f u)*freq*sin (freq*(b-u)) ≤ 0.08*(u-r)*cos (freq*(b-u)) := by
  have he := Wits.stationary ho (hf.diff u).hasDerivAt
  have h₁ : deriv f u = -0.08*(u-r) := by linarith only [he]
  have h₂ := hf.radius hb hu
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hw)] at h₂
  obtain ⟨h₃,h₄⟩ := hf.ray u (by norm_num : (1:ℝ)^2=1) (sub_pos.mpr hw).le h₂.le
  simp only [one_mul,add_sub_cancel,h₁,hb.2] at h₃ h₄
  refine ⟨h₂,?_,by linarith only [h₄]⟩
  have h₅ := dot_bound (0.35-f u) (0.08*(u-r)/freq) (cos (freq*(b-u)))
    (sin (freq*(b-u))) (Real.cos_sq_add_sin_sq _)
  have h₆ := mul_le_mul_of_nonneg_left h₅ freq_pos.le
  have h₇ := mul_div_cancel₀ (0.08*(u-r)) freq_pos.ne'
  apply le_of_mul_le_mul_left _ freq_pos
  linarith only [h₃,h₆,congrArg (fun a => a*sin (freq*(b-u))) h₇]

theorem first_cost (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hρ : R (p.fit T) a ≤ 0.16) (hl : a ≤ r)
    (hc : ∀ z ∈ Icc a r, CapData (R (p.fit T)) a z)
    (ho : Wits.Opt 0.04 (R (p.fit T)) r u) :
    0.03832*(r-a)^2 ≤ R (p.fit T) u+0.04*(u-r)^2 ∧
    R (p.fit T) u+0.04*(u-r)^2 ≤ 0.16+0.04*(r-a)^2 := by
  have hh := (packet_bill ht ha ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hc).2
  have hs := (hc r ⟨hl,le_rfl⟩).1.1 u
  have h₀ := ho a
  unfold Wits.row at *
  exact ⟨by linarith only [hh,hs],by linarith only [hρ,h₀]⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingStart -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

open Geo PacketEstimate

theorem first_input (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l) :
    a-l ∈ Ioo (2.7:ℝ) 4 ∧
    0.03832*(r-a)^2 ≤ R (p.fit T) (T r)+0.04*(T r-r)^2 ∧
    R (p.fit T) (T r)+0.04*(T r-r)^2 ≤ 0.16+0.04*(r-a)^2 ∧
    T r-leftSignal T r > T r-a-0.175 ∧ b-T r < reach ∧
    0.35-Real.sqrt ((0.35-R (p.fit T) (T r))^2+(0.08*(T r-r)/freq)^2) ≤ R (p.fit T) b ∧
    (0.35-R (p.fit T) (T r))*freq*sin (freq*(b-T r)) ≤
      0.08*(T r-r)*cos (freq*(b-T r)) := by
  have ho := (Remote.canonical_policy ht).opt r
  rw [hk] at ho
  have hy : l ≤ a := hj.cut.2
  have hz : a ≤ r := by linarith only [he.distance.1]
  have hc : ∀ z ∈ Icc a r, CapData (R (p.fit T)) a z := by
    intro z h
    have h₁ := hr z ⟨hy.trans h.1,h.2⟩
    exact ⟨he.outgoing z h,h₁.2.1,h₁.2.2.1⟩
  obtain ⟨h₁,h₂⟩ := first_cost ht he.incoming.next.1 hj.close.2.1.le hz hc ho
  have h₃ := (abs_lt.mp (hr r ⟨hy.trans hz,le_rfl⟩).2.1).2
  rw [he.left] at h₃
  exact ⟨⟨hs.2.2,hj.right.2⟩,h₁,h₂,by linarith only [h₃],
    switch_energy (actual ht) ho he.incoming.next.2.1 he.incoming.member
      (sub_pos.mp he.incoming.length.1)⟩

theorem distance_cap (hV : 0 ≤ V) (h : V+0.04*D^2 ≤ 0.16+0.04*s^2) :
    D^2 ≤ s^2+4 := by linarith

theorem grid_extent (hD : 0 ≤ D) (h₁ : 0 < s) (h₂ : s ≤ 4.15) (hc : D^2 ≤ s^2+4) :
    D < 5 := by nlinarith

theorem opening (hs : 2.45 < s) (hd : 5.25 < s+D) (hd' : s+D < 8.15)
    (hv : V < 0.24) (hl : 0.03832*s^2 ≤ V+0.04*D^2) (hD : 0 < D)
    (hc : D^2 ≤ s^2+4) :
    1.9 < D ∧ D < (8.15^2+4)/(2*8.15) ∧ (8.15^2+4)/(2*8.15) < (4.33:ℝ) := by
  refine ⟨?_,?_,by norm_num⟩
  · by_contra! h
    have hh : 3.35 < s := by linarith
    nlinarith
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2*8.15)]
  nlinarith only [hc,mul_pos (show 0 < 8.15-D-s by linarith) (show 0 < 8.15-D+s by linarith)]

def EntryTests (a q D V : ℝ) : Prop :=
  5.25 < q+D ∧ 2.45 < q ∧ V < 0.24 ∧ (12.92 ≤ a+(q+D)+0.103*D → V < 0.22)

theorem entry_shape (ha : 4 < a) (hd : 0 < u-r) (he : u-a < 8.15)
    (hl : 0.03832*(r-a)^2 ≤ V+0.04*(u-r)^2) (hu : V+0.04*(u-r)^2 ≤ 0.16+0.04*(r-a)^2)
    (hv : 0 ≤ V) (hj : u-a-0.175 < u-l) (ht : EntryTests a (r-a) (u-r) V) :
    6.45 < r ∧ 5.075 < u-l ∧ 1.9 < u-r ∧ u-r < 4.33 := by
  obtain ⟨hd',hq,hv',_⟩ := ht
  obtain ⟨h₁,h₂,h₃⟩ := opening hq hd' (by linarith) hv' hl hd (distance_cap hv hu)
  exact ⟨by linarith,by linarith,h₁,h₂.trans h₃⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingEntryGrid -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

variable {q i j : ℝ}

structure EntryPoint (a q D V : ℝ) : Prop where
  a_mem : a ∈ Ioo (4:ℝ) 11.222
  q_mem : q ∈ Ioo (2.15:ℝ) 4.15
  pos : 0 < D
  dist : q+D ∈ Ioo (4.60:ℝ) 8.15
  risk : V ∈ Ico (0:ℝ) 0.32
  price_low : 0.03832*q^2 ≤ V+0.04*D^2
  price_high : V+0.04*D^2 ≤ 0.16+0.04*q^2

structure EntryGrid (a q D V i j α k : ℝ) : Prop where
  a_index : i ∈ Icc (0:ℝ) 73
  q_index : j ∈ Icc (86:ℝ) 166
  D_index : α ∈ Icc (0:ℝ) 200
  V_index : k ∈ Icc (0:ℝ) 31
  a_mem : 10*(a-4) ∈ Ico i (i+1)
  q_mem : 40*q ∈ Ico j (j+1)
  D_mem : 40*D ∈ Ico α (α+1)
  V_mem : 100*V ∈ Ico k (k+1)

theorem entry_grid (h : EntryPoint a q D V) :
    ∃ i j α k : ℤ, EntryGrid a q D V i j α k := by
  have hD := grid_extent h.pos.le (by linarith [h.q_mem.1]) h.q_mem.2.le
    (distance_cap h.risk.1 h.price_high)
  obtain ⟨ha,hu⟩ := Geo.lower_index (l:=0) (r:=74) (x:=10*(a-4))
    (by norm_num;linarith [h.a_mem.1]) (by norm_num;linarith [h.a_mem.2])
  obtain ⟨hq,hv⟩ := Geo.lower_index (l:=86) (r:=167) (x:=40*q)
    (by norm_num;linarith [h.q_mem.1]) (by norm_num;linarith [h.q_mem.2])
  obtain ⟨hd,hw⟩ := Geo.lower_index (l:=0) (r:=201) (x:=40*D)
    (by norm_num;linarith [h.pos]) (by norm_num;linarith)
  obtain ⟨hr,hx⟩ := Geo.lower_index (l:=0) (r:=32) (x:=100*V)
    (by norm_num;linarith [h.risk.1]) (by norm_num;linarith [h.risk.2])
  norm_num at ha hq hd hr
  refine ⟨⌊10*(a-4)⌋,⌊40*q⌋,⌊40*D⌋,⌊100*V⌋,?_,?_,?_,?_,hu,hv,hw,hx⟩
  · exact ⟨by exact_mod_cast ha.1,ha.2⟩
  · exact ⟨by exact_mod_cast hq.1,hq.2⟩
  · exact ⟨by exact_mod_cast hd.1,hd.2⟩
  · exact ⟨by exact_mod_cast hr.1,hr.2⟩

def retained (j α k : ℝ) : Prop :=
  184 ≤ j+α+2 ∧ j+α ≤ 326 ∧ 958*j^2 ≤ 1000*(400*(k+1)+(α+1)^2) ∧
    400*k+α^2 ≤ 6400+(j+1)^2

theorem entry_retain (h : EntryPoint a q D V) (c : EntryGrid a q D V i j α k) :
    retained j α k := by
  obtain ⟨h₁,h₂⟩ := c.q_mem
  obtain ⟨h₃,h₄⟩ := c.D_mem
  obtain ⟨h₅,h₆⟩ := c.V_mem
  have hq : 0 ≤ j := by linarith only [c.q_index.1]
  have hd := c.D_index.1
  exact ⟨by linarith only [h.dist.1,h₂,h₄],by linarith only [h.dist.2,h₁,h₃],
    by linarith only [pow_le_pow_left₀ hq h₁ 2,pow_le_pow_left₀ (hd.trans h₃) h₄.le 2,
      h₆,h.price_low],
    by linarith only [pow_le_pow_left₀ hd h₃ 2,pow_le_pow_left₀ (hq.trans h₁) h₂.le 2,
      h₅,h.price_high]⟩

def scrutinize (i j α k : ℝ) : Prop :=
  j+α ≤ 210 ∨ j ≤ 98 ∨ 24 ≤ k ∨
    (22 ≤ k ∧ 25840000 ≤ (8200+200*i+50*(j+α+2))*1000+103*50*(α+1))

theorem entry_test {k : ℤ} (c : EntryGrid a q D V i j α k) (h : ¬scrutinize i j α k) :
    EntryTests a q D V := by
  unfold scrutinize at h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hn : (k:ℝ) ≤ 23 := by
    have ht : k < 24 := by exact_mod_cast h₃
    exact_mod_cast (show k ≤ 23 by omega)
  refine ⟨by linarith only [h₁,c.q_mem.1,c.D_mem.1],
    by linarith only [h₂,c.q_mem.1],?_,?_⟩
  · exact lt_of_not_ge (fun hu => by linarith only [hn,hu,c.V_mem.2])
  · intro hu
    by_contra! hh
    have hk : (22:ℝ) ≤ k := by
      have ht : (21:ℝ) < k := by linarith only [hh,c.V_mem.2]
      have hv : 21 < k := by exact_mod_cast ht
      exact_mod_cast (show 22 ≤ k by omega)
    have h₅ := h₄ hk
    linarith only [h₅,hu,c.a_mem.2,c.q_mem.2,c.D_mem.2]

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingEntry -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

open PacketEstimate

def JoinOne (T f : ℝ → ℝ) (r : ℝ) : Prop :=
  r ∈ Icc (6.4:ℝ) 72 → T r-r ∈ Icc (1.5:ℝ) 6.1 →
    f (T r) ≤ 0.24 → 5 ≤ T r-leftSignal T r →
    Incoming.Joins T f r 0.093 0.103 0.483

theorem same_center (hf : Forced f) (hb : Center f b) (hu : u ∈ basin f b)
    (hc : Center f x) (hx : u ∈ basin f x) : x = b := by
  have hz : x ∈ basin f b := by
    unfold basin at *
    rw [connectedComponentIn_eq hu,← connectedComponentIn_eq hx]
    exact mem_connectedComponentIn hc.1
  exact (hf.grad b).injOn hz (mem_connectedComponentIn hb.1) (hc.2.trans hb.2.symm)

def Entered (f T : ℝ → ℝ) (a b r : ℝ) :=
  r-a ∈ Ioo (2.45:ℝ) 4.15 ∧ T r-r ∈ Ioo (1.9:ℝ) 4.33 ∧
    5.075 < T r-leftSignal T r ∧ f (T r) < 0.24 ∧
    b-T r < 0.103*(T r-r) ∧ f b < 0.22 ∧ b-r ∈ Ioo (1.9:ℝ) 4.78 ∧
    TraceProfile f r (T r) b 0.093 0.103

theorem arrival (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Geo.Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : b < 12.92 → R (p.fit T) b < 0.22)
    (hit : EntryTests a (r-a) (T r-r) (R (p.fit T) (T r)))
    (hc : JoinOne T (R (p.fit T)) r) : Entered (R (p.fit T)) T a b r := by
  obtain ⟨_,hl,hu,hw,_⟩ := first_input ht hk hj he hr hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := entry_shape he.start.1 he.positive he.displacement.2 hl hu (R_nn _ _) hw hit
  obtain ⟨_,hq,hv,he'⟩ := hit
  obtain ⟨c,_,hp,_⟩ := hc ⟨by linarith,by linarith only [he.start.2,he.distance.2]⟩
    ⟨by linarith,by linarith⟩ hv.le (by linarith)
  have hcb := same_center (actual ht) he.incoming.next.2.1 he.incoming.member hp.1 hp.2.1
  subst c
  have hw' := (div_lt_iff₀ he.positive).mp hp.2.2.2.2.2.2.2.2
  have hh : R (p.fit T) b < 0.22 := by
    rcases lt_or_ge b 12.92 with h|h
    · exact hm h
    exact he.incoming.lower.trans (he' (by linarith))
  exact ⟨⟨hq,he.distance.2⟩,⟨h₃,h₄⟩,h₂,hv,hw',hh,⟨by linarith only [hp.2.2.1,h₃],
    by linarith only [hw',h₄]⟩,hp⟩

end Wits.Gaussian.V14.Saving
end
end

/- Source module: V14SavingNearLimits -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def maxLength (a : ℝ) :=
  if a ≤ 20 then (4.78:ℝ) else if a ≤ 26 then 5.1 else if a ≤ 34 then 5.65 else 6.1

def minLength (a : ℝ) := if a < 25 then (1.9:ℝ) else 2.5

def boundSlope (a : ℝ) := if a < 20 then (0.093:ℝ) else 0.074

theorem limits_monotone : Monotone maxLength := by
  intro a b hab
  unfold maxLength
  split_ifs <;> linarith

theorem limits (a : ℝ) :
    1.9 ≤ minLength a ∧ maxLength a ≤ 6.1 ∧ boundSlope a ≤ 0.093 ∧ 0 < boundSlope a := by
  unfold minLength maxLength boundSlope
  split_ifs <;> norm_num

structure IncomingData (T f : ℝ → ℝ) (r a : ℝ) : Prop where
  center : Center f a
  first : 10.134 < a
  length : a-r ∈ Icc (minLength a) (maxLength a)
  jump : 4.2 < T r-leftSignal T r
  traceRisk : f (T r) < 0.24
  risk : f a < 0.22
  offset : a-T r ∈ Ioo (0:ℝ) 0.46
  profile : ∃ β, TraceProfile f r (T r) a (boundSlope a) β

theorem base_step (h : Entered f T a b r) (hb : 10.134 < b) (hs : b < 19.70) :
    IncomingData T f r b := by
  obtain ⟨_,hd,hg,hv,hw,hr,hl,hp⟩ := h
  refine ⟨hp.1,hb,?_,by linarith only [hg],hv,hr,
    ⟨by linarith only [hp.2.2.1],by linarith only [hw,hd.2]⟩,0.103,?_⟩
  · simp only [minLength,maxLength,if_pos (show b<25 by linarith),
      if_pos (show b≤20 by linarith)]
    exact Ioo_subset_Icc_self hl
  · rw [boundSlope,if_pos (by linarith)]
    exact hp

structure LastPass (T f : ℝ → ℝ) (r : ℝ) : Prop where
  price : f (T r) < 0.22
  segment : ∃ R D : ℝ, R ≤ r ∧ r ≤ R+0.275 ∧ D ≤ T r-r ∧ T r-r ≤ D+0.025 ∧
    (D < 2.5 → R+D+0.81 < 25) ∧ 1.08*(D+0.025) < maxLength (R+D)

theorem bounds_after (h : LastPass T f r) (hd : T r-r ∈ Ico (1.9:ℝ) 5.85)
    (hp : TraceProfile f r (T r) b 0.074 0.080) :
    f b < 0.22 ∧ b-r ∈ Icc (minLength b) (maxLength b) ∧ (25 ≤ b → 2.5 ≤ T r-r) := by
  obtain ⟨hv,R,D,hR,hR',hD,hD',ht,hb⟩ := h
  obtain ⟨_,_,hu,hp',_,_,_,_,hw⟩ := hp
  rw [div_lt_iff₀ (by linarith only [hd.1] : 0 < T r-r)] at hw
  have hf : 25 ≤ b → 2.5 ≤ T r-r := by
    intro h₀
    by_contra! hn
    linarith only [ht (hD.trans_lt hn),h₀,hD',hw,hR',hn]
  have hm := limits_monotone (show R+D ≤ b by linarith only [hu,hD,hR])
  refine ⟨hp'.trans hv,⟨?_,by linarith only [hw,hD',hb,hm]⟩,hf⟩
  rw [minLength]
  split
  · linarith only [hd.1,hu]
  · rename_i hh
    linarith only [hf (le_of_not_gt hh),hu]

end Near
end Wits.Gaussian.V14.Saving
end
end
