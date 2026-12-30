/- Lean 4.36. Grouped Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PracBend_M







public import WitsBenchmark.PracJets
public import WitsBenchmark.PracBasin

/- Source module: PracFitGrad -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

def probeGrad (z : ℝ) :=
  (0.03811411)*z^0 + (0.47444771)*z^1 + (0.0720212)*z^2 + (-0.04808599)*z^3 + (-0.00391839)*z^4 + (0.00167334)*z^5

def probeGradF0 (z : ℝ) := val0 1.3 (probeGrad z) (1.93-0.73*z) (-0.73) 0
def probeGradM0 : ℝ :=
  (-9072076174001530557/32500000000000000000)

def probeGradF1 (z : ℝ) := val1 1.3 (probeGrad z) (1.93-0.73*z) (-0.73) (z-0.52) (1+0.52*(z-0.52)) (2*0.52+0.52^2*(z-0.52))
def probeGradM1 : ℝ :=
  (91596784018117710896804996874707/61988830566406250000000000000000)

def probeGradF2 (z : ℝ) := val2 1.3 (probeGrad z) (z-0.52) (1+0.52*(z-0.52))
def probeGradM2 : ℝ :=
  (43886723937234582180217822781033/96857547760009765625000000000000)

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracFitGrad0_M -/
@[expose] public section

/-! ### PracFitGrad0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem probeGrad_avg0 :
    Avg (fun z => probeGradF0 z) (probeGradM0) := by
  refine (avg_poly
    ((-56972367853286988439/130000000000000000000))
    ((-4370348163196869051/13000000000000000000))
    ((352905497746922287/2031250000000000000))
    ((11350152406494209693/32500000000000000000))
    ((-12687377095597549/130000000000000000000))
    ((-2588209735931267739/32500000000000000000))
    ((-21612312132694807/130000000000000000000))
    ((138586865654219923/16250000000000000000))
    ((-428748139275209/1250000000000000000))
    ((-29268432320317539/65000000000000000000))
    ((4966543401984039/130000000000000000000))
    ((23501924675793/2500000000000000000))
    ((-37303889351481/32500000000000000000))).congr (fun z => ?_) ?_
  · unfold probeGradF0 val0 probeGrad
    ring
  unfold probeGradM0
  ring

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFitGrad1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem probeGrad_avg1 :
    Avg (fun z => probeGradF1 (0.52+z)) (probeGradM1) := by
  refine (avg_poly
    ((903593903794823503/396728515625000000))
    ((123851140419045315980771612215589/387430191040039062500000000000000))
    ((-23818138423692717324017347521167/15497207641601562500000000000000))
    ((-39143860905003524826338503209/123977661132812500000000000000))
    ((1112112632793293666056028623/2479553222656250000000000000))
    ((47521587998099907696248561/793457031250000000000000000))
    ((-10380744073225796547389521/158691406250000000000000000))
    ((-2249688967687018362359/488281250000000000000000))
    ((254056333839202888613/50781250000000000000000))
    ((331012813380556863/2031250000000000000000))
    ((-15937681320077883/81250000000000000000))
    ((-4578290117127/2031250000000000000))
    ((511012182897/162500000000000000))).congr (fun z => ?_) ?_
  · unfold probeGradF1 val1 probeGrad
    ring
  unfold probeGradM1
  ring

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFitGrad2 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem probeGrad_avg2 :
    Avg (fun z => probeGradF2 (2*0.52+z)) (probeGradM2) := by
  refine (avg_poly
    ((575887766798493100016090933078889/774860382080078125000000000000000))
    ((-1594748744835969366754496800563/3874301910400390625000000000000))
    ((-354989552923763951429089794727/619888305664062500000000000000))
    ((1679737710484393522308818871/4959106445312500000000000000))
    ((61130891229940127203249121/396728515625000000000000000))
    ((-1914441844734612627883573/19836425781250000000000000))
    ((-60731286175557522113663/3173828125000000000000000))
    ((739226648535720760301/63476562500000000000000))
    ((813744543299019181/507812500000000000000))
    ((-1677626057854629/2539062500000000000))
    ((-716428406520831/8125000000000000000))
    ((1182447889929/81250000000000000))
    ((7000166889/3250000000000000))).congr (fun z => ?_) ?_
  · unfold probeGradF2 val2 probeGrad
    ring
  unfold probeGradM2
  ring

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFitGradPos -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem probeGrad_pos : 0.08*(4.15-0.52)+1.93*0.16+0.003 < probeGradM0+probeGradM1-expo (0.52^2)*probeGradM2 := by
  norm_num [probeGradM0,probeGradM1,probeGradM2,expo]

end Wits.Gaussian.Local.Low
end
end
end

/- Source module: PracRise -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem steep (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : deriv (R h) 0=0) (hr : R h 0 < 0.16) :
    0.08*(4.15-0.52)+0.003 < deriv (R h) 0.52 := by
  have hh := three_terms (d := 0.52) (g := probeGradF1) (h := probeGradF2)
    (by unfold probeGradF1 val1 probeGrad;fun_prop)
    (by unfold probeGradF2 val2 probeGrad;fun_prop)
    probeGrad_avg0 probeGrad_avg1 probeGrad_avg2
  have hi := hh.mono (avg_gradLoss hc hb hg) (fun z => by
    refine le_trans (residual (by norm_num : (0:ℝ)<1.3) (grad_floor z) (-0.73) 0 (h z)
      (probeGrad z) (1+0.52*(z-0.52)) (2*0.52+0.52^2*(z-0.52))) (le_of_eq ?_)
    unfold gradLoss tiltDer score
    ring)
  have h2 : 0 ≤ probeGradM2 := by norm_num [probeGradM2]
  have ht := mul_le_mul_of_nonneg_right (expo_le (by norm_num : (0:ℝ) ≤ 0.52^2) (by norm_num)) h2
  linarith only [ha,hr,probeGrad_pos,hi,ht]

end Wits.Gaussian.Local.Low
end
end

/- Source module: PracSlope -/
@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem early_move (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hf : Forced (R h)) (ha : Center (R h) 0) (hr : R h 0 < 0.16)
    (hu : d ∈ basin (R h) 0) (hs : deriv (R h) d ≤ 0.08*(4.15-d)) :
    d < 0.52 := by
  apply lt_of_not_ge
  intro hl
  have h0 : (0:ℝ) ∈ basin (R h) 0 := mem_connectedComponentIn ha.1
  have hm : (0.52:ℝ) ∈ basin (R h) 0 :=
    isPreconnected_connectedComponentIn.ordConnected.out h0 hu ⟨by norm_num,hl⟩
  linarith only [steep hc hb hg ha.2 hr,(hf.grad 0).monotoneOn hm hu hl,hs,hl]

theorem move_tight (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (he : |e|=1) (hu : a+e*d ∈ basin (R h) a)
    (hs : e*deriv (R h) (a+e*d) ≤ 0.08*(4.15-d)) : d < 0.52 := by
  have hf := forced hc hm hb hg
  obtain ⟨hc',hb',hg'⟩ := turn_growth hc hb hg he a
  obtain ⟨hf',ha',hu'⟩ := turn_component hc hf ha he hu
  exact early_move hc' hb' hg' hf' ha' (by rwa [turn_risk hc he,mul_zero,add_zero]) hu'
    (by rwa [(turn_jets hf hc he _ _).1])

end Wits.Gaussian.Local.Low
end
end
